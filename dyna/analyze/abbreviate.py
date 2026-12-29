"""
Implementation of type-based abbreviation transformation.
"""

from itertools import combinations

from arsenal import colors

from dyna.dom import sum_over
from dyna import (
    Rule, PrettyPrinter, TransformedProgram, join_f, Term, term_vars, fresh,
    Subst, snap, is_var
)


def values(t):
    "The type `t` as a set of ground items.  `$free` and `$bound` do not say which ones those are."
    return Rule(t.head, *[c for c in t.body if c.fn not in {'$free', '$bound'}])


def body(x): return x.body if isinstance(x, Rule) else [x]


def freebies(r):
    "Returns the set of $free-typed variables in `r`."
    return {
        snap(x.args[0])
        for x in r.body
        if isinstance(x, Term) and x.fn == '$free'
    }


class Abbreviate(TransformedProgram):

    def __init__(self, program, types, debug=False):

        self.parent = program
        self.types = types

        self.types.chart = self.types.chart.sort()   # for stability in test cases
        del types

        assert self.types._input_type.inputs is not None
        # Nobody picks a type for the facts of an input.  So each has to have one type.
        self.__check_separate([t for t in self.types.chart if self.parent.is_input(t.head)])

        if debug: print(colors.render(colors.light.magenta % self.types))

        def add_rule(r_id, r):
            r = fresh(r)
            r._orig_rule_index = r_id
            new_rules.append(r)

        # recovery rules (can easily be pruned away)
        self._new_names = {}
        new_rules = []
        for i, t in enumerate(self.types.chart):
            t.i = i   # assign type ids

            # Give the abbreviation a familiar name based on the original function symbol
            self._new_names[i] = self.parent._gen_functor(t.head.fn + f'_{i}')

            if self.parent.is_input(t.head):
                # special handling for free and bound
                constraints = [c for c in t.body if c.fn not in {'$free', '$bound'}]
                # The value is the same for every value of a free argument.  Read it at one of them:
                # a variable here would sum over them all.
                one = Subst({v: 'junk' for v in freebies(t)})
                assert freebies(t).isdisjoint(term_vars(constraints)), f'cannot drop the free arguments of `{t}`'
                add_rule(None, Rule(self.__abbrev(t), one(t.head), *constraints))
            else:
                # abbreviation is disallowed for input items
                add_rule(None, Rule(t.head, self.__abbrev(t)))

        for r_id, r in [(i, s) for i, r in enumerate(program) for s in r.solve_equations()]:
            if debug:
                pp = PrettyPrinter()
                print(colors.render(f'\n{colors.render(colors.magenta % pp(r, color=False))}'))

            for t_body in join_f(self.types.chart.lookup, *r.body):

                # constraint closure for the body's type
                frees = [Term('$free', v) for v in term_vars(r.head) - term_vars(r.body)]
                # body constraints before closure
                body_constraints = [b for t_b in t_body for b in body(t_b)]
                # body constraints after closure
                body_closure = self.types.rewrites(Rule(r.head, *body_constraints, *frees))

                if body_closure is None: continue

                for t_head, constraints in self.__head_types(Rule(r.head, *body_closure.body)):

                    # An abbreviated item does not mention its free variables.  The rule still sums
                    # over them, unless they are in the head: there, any value gives the same.
                    new_rule = sum_over(
                        term_vars(r) - term_vars(r.head),
                        self.__abbrev(t_head),
                        *[self.__abbrev(t_y) for t_y in t_body],
                        *constraints,
                    )
                    self.__check_dropped(t_head, new_rule)
                    add_rule(r_id, new_rule)

        super().__init__('specialize', program, new_rules)
        # the user's type parameter are now required as input
        self.set_input_types(self.inputs + self.types._input_type.inputs)

    def __head_types(self, head_type):
        """The type that the rule's items go to.  (See Theorem 4 in `docs/dom.md`.)

        It has to be one type, since several would count the item several times.  And the type has to
        cover the rule's items.  Then it does not matter which one we take, or whether types overlap."""
        copy = fresh(head_type)
        for t in self.types.chart:
            if self.types.rewrites.covers(t, copy):
                t_head = Rule(head_type.head)
                t_head.i = t.i
                yield t_head, ()
                return

        assert self.types.only_useful, f'no type covers `{head_type}`'

        # The usefulness analysis leaves out items that the outputs do not need.  Specialize the rule to the others.
        some = [t for t in self.types.chart if not self.types.rewrites.disjoint(values(copy), values(t))]
        self.__check_separate(some)        # an item with two of these types would be counted twice
        for t in self.types.chart.lookup(head_type.head):          # this unifies the head with the type's
            if t.i not in {s.i for s in some}: continue
            t_head = self.types.rewrites(Rule(head_type.head, *t.body, *head_type.body))
            if t_head is None: continue
            t_head.i = t.i
            yield t_head, set(t_head.body) - set(head_type.body)

    def __check_separate(self, types):
        "Check that no ground item has two of these types."
        for s, t in combinations(types, 2):
            both = self.types.rewrites.intersect(values(s), values(t))
            assert both is None, f'the types `{s}` and `{t}` overlap'

    def __check_dropped(self, t_head, new_rule):
        """The head may drop an argument only if the rule gives the same for each of its values.

        That is so if the argument is a variable of its own, and the new rule does not mention it."""
        t_type = fresh(self.types.chart.rules[t_head.i])
        dropped = [snap(x) for x in Subst().cover(t_type.head, t_head.head)(tuple(freebies(t_type)))]
        assert (
            all(is_var(x) for x in dropped)
            and len(set(dropped)) == len(dropped)
            and term_vars(dropped).isdisjoint(term_vars(new_rule))
        ), f'cannot drop the free arguments of `{t_head.head}` in `{new_rule}`'

    def __abbrev(self, t):
        if self.is_const(t): return t
        assert isinstance(t, Rule), t
        if self.parent.is_builtin(t.head): return t.head
        assert hasattr(t, 'i')
        t_type = fresh(self.types.chart.rules[t.i])      # its variables can occur in `t`, too
        #print(
        #    #colors.orange % 'inst name:',
        #    #colors.orange % 'vars:', term_vars(t),
        #    #colors.orange % 'free:', freebies(t),
        #    colors.orange % 't:', t, '\n',
        #    colors.orange % 't_type:', t_type,
        #)
        return Subst().cover(t_type.head, t.head)(
            Term(self._new_names[t.i], *(term_vars(t_type) - freebies(t_type)))
        )
