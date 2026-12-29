"""
Programs and their associated methods.
"""

import numpy as np
from arsenal import colors
from collections import defaultdict, namedtuple
from functools import cached_property, wraps
from itertools import count, combinations
from semirings import base, Count, Free

from dyna.dom import evaluate_dom, is_dom, is_tidy, sum_over, tidy_dom
from dyna.builtin import (
    Builtins, BuiltinConstraint, NotMatchesConstraint, cmps, is_builtin,
)
from dyna import syntax
from dyna.pretty import PrettyPrinter, pp, html_colors
from dyna.rule import Rule, is_const, to_value
from dyna.star import expand_stars, fold_stars
from dyna.term import (
    fresh, Var, unify, snap, Term, unifies, term_vars, covers, gen_functor,
    is_ground, canonicalize, is_var, Product, flatten_op, FreshCache,
    deref, join_f, NoDupsSet,
    Stream, ResultStream, Constant
)
from dyna.util import FrozenBag, tarjan, instance_cache, GroundingsPrinter
from dyna.util.bucket_queue import BucketQueue
from dyna.util import OrderedSet
from dyna.exceptions import DynaParserException


class CostDegrees(tuple):
    def __mul__(self, other):
        return CostDegrees(tuple(reversed(sorted([*self, *other]))))
    def __repr__(self):
        return '∅' if len(self) == 0 else f'{":".join(map(str, self))}'


inf = float('inf')


# A single firing of a rule against a chart: `rule` is the ground instance of
# source rule `i`, carrying contribution `value`.  The out-of-band carrier for
# grounding provenance/value -- produced by `Program.groundings` and rendered
# by `GroundingsPrinter`, kept off the rule itself rather than bolted onto it.
Grounding = namedtuple('Grounding', 'i, rule, value')


def _parse(rules, inputs=None, outputs=None):
    if rules == '': return [[], inputs, outputs]  # for efficiency, skip call to `parse`.
    assert isinstance(rules, str)
    rules_ = []; inputs_ = []; outputs_ = []
    for r in syntax.parser(rules):
        if isinstance(r.head, Term) and r.head.fn == '$declare':
            [x] = r.head.args
            if x.fn in {'input', 'inputs', 'params', 'param'}:
                [y] = x.args
                inputs_.extend(Rule(z) for z in flatten_op(y, ';') if z is not None)
            elif x.fn in {'output', 'outputs'}:
                [y] = x.args
                outputs_.extend(Rule(z) for z in flatten_op(y, ';') if z is not None)
            else:   # pragma: no cover
                raise ValueError(f'unrecognized declaration: {x.fn}')
        else:
            rules_.append(tidy_dom(r))
    if inputs_ or outputs_:
        if inputs is None: inputs = Program(inputs_)
        if outputs is None: outputs = Program(outputs_)
    return [expand_stars(rules_), inputs, outputs]


def to_collection(f):
    @wraps(f)
    def wrapper(*args, **kwargs):
        return ProgramCollection(list(f(*args, **kwargs)))
    return wrapper


def _subgoal_sort_key(x):
    """Total order on body subgoals, used by `ConstantFolded` to put
    bodies into a canonical order before bucketing (so that rules
    differing only in multiplicative reordering — `*` is commutative —
    merge). Falls back to a string repr when subgoals don't expose a
    structural signature.
    """
    try:
        return ('term', repr(canonicalize(x)) if isinstance(x, Term) else repr(x))
    except TypeError:
        return ('opaque', repr(x))


class Program:

    parent = None   # root programs have no parent; TransformedProgram sets it per-instance
    tolerance = 1e-7   # constant folding drops a rule if its value is this close to zero

    def __init__(self, rules='', inputs=None, outputs=None, semiring=None, has_builtins=True):
        if isinstance(rules, str):
            try:
                rules, inputs, outputs = _parse(rules, inputs, outputs)
            except DynaParserException as e:
                raise DynaParserException(e) from None

        # Without a semiring, the numerals have no meaning yet: they are the generators of the free semiring.
        self.semiring = Free if semiring is None else semiring
        self.rules = [r.lift(self.semiring) for r in rules]
        assert all(isinstance(r, Rule) for r in rules), rules

        self.set_input_types(inputs)
        self.set_output_types(outputs)

        self._caches = {}

        self.has_builtins = has_builtins

        self._cache_f2r = None
        self._buckets = None
        self.root = self

        self._fresh = FreshCache()

    def set_input_types(self, inputs):
        if isinstance(inputs, str): inputs = Program(inputs)
        assert inputs is None or isinstance(inputs, Program), inputs
        self.inputs = inputs
        return self

    def set_output_types(self, outputs):
        if isinstance(outputs, str): outputs = Program(outputs)
        assert outputs is None or isinstance(outputs, Program), outputs
        self.outputs = outputs
        return self

    def spawn(self, rules=''):
        "Create an empty program with the same 'metadata' as this one."
        p = Program(rules = rules,
                    inputs = self.inputs,
                    outputs = self.outputs,
                    semiring = self.semiring,
                    has_builtins = self.has_builtins)
        p.tolerance = self.tolerance
        return p

    #___________________________________________________________________________
    # CACHED STUFF

    @cached_property
    def builtins(self):
        assert self.has_builtins
        return Builtins(self)

    @cached_property
    def signature(self):
        """
        Compute a signature for the entire program based on its rules.

        This signature is invariant to rule re-ordering, and inherits the
        invariances of the `rule_signature`.
        """
        return FrozenBag(r.signature for r in self)

    def just_heads(self):
        return [r.head for r in self]

    #___________________________________________________________________________
    #

#    def tight_repr(self, **kwargs):
#        return self.__repr__(
#            **{**dict(numbered=False, indent='', open_brace='', close_brace=''),
#               **kwargs},
#        )

    def __repr__(self, color=True, numbered=True, sep='\n',
                 indent='  ', open_brace='{', close_brace='}', pp=pp):
        lines = []
        if open_brace is not None: lines.append(open_brace)
        for i, r in enumerate(self):

            #if color:
            #    from dyna.pretty import Escape
            #    r = Rule(r.head, *[
            #        Term(Escape(colors.purple % y.fn), *y.args) if self.is_input(y) else y
            #        for y in r.body
            #    ])

            _r = pp(r, color=color, roles=(self._io_roles(r) if color else None))
            lines.append(f'{indent}{i}: {_r}.' if numbered else f'{indent}{_r}.')
        if close_brace is not None: lines.append(close_brace)
        return sep.join(lines)

    # TODO: this method ought to maintain the input/output annotations.
    # TODO: this method needs a way to serialize semiring values
    # TODO: this method needs to save its semiring
    # TODO: I think our best bet is to use pickle for general serialization, rather than this DIY string representation,
    # but the DIY string representation is fine for common cases, I suppose.
    def plaintext(self):
        lines = [f'{pp(r, color=False)}.' for r in fold_stars(self)]
        if self.inputs:
            lines.append('input: ' + '; '.join(pp(x, color=False) for x in self.inputs) + '.')
        if self.outputs:
            lines.append('output: ' + '; '.join(pp(x, color=False) for x in self.outputs) + '.')
        return '\n'.join(lines)

#    def _repr_html_(self):
#        return '<table>' + '\n'.join(f'<tr><td>{i}</td><td style="text-align: left; font-family: Monospace;">%s.</td></tr>' % pp(r) for i, r in enumerate(self)) + '</table>'

#    def _repr_html_(self):
#        from pygments.formatters import HtmlFormatter
#        from pygments.lexers import PythonLexer
#        from pygments import highlight
#        from IPython.display import HTML
#
#        code = '\n'.join(pp(r, color=False) + '.' for r in self)
#
#        output = HTML(highlight(code, PythonLexer(), HtmlFormatter(full=True, linenos=True))).data
#
#        output = output.replace(
#            '<pre>',
#            '<pre style="text-align:left;">'
#        ).replace(
#            '<td class="linenos">',
#            '<td class="linenos" style="padding-right: 10px; text-align: right; color: #333;">'
#        )
#
#        return output


    # Class-level switch controlling whether `_repr_html_` (the representation
    # Jupyter renders automatically) folds in the input/output declarations.
    # Set `Program.show_types_in_html = False` to suppress them globally, or
    # call `p.to_html(types=False)` for a one-off.
    show_types_in_html = True

    def _repr_html_(self):
        return self.to_html(types=self.show_types_in_html)

    def to_html(self, types=True):
        """Render the program as HTML.

        Input and output items are highlighted inline in the rule bodies (the
        printer colors them by role -- inputs violet, outputs gold -- via
        `_io_roles`; see `dyna.pretty`).  When `types` is true and the program
        carries input and/or output declarations, those are appended in a single
        collapsible `<details>` block (collapsed by default, so it stays out of
        the way until expanded).  Because `inputs`/`outputs` are themselves
        `Program`s -- which may carry rule bodies, delayed constraints, and even
        their own declarations -- each is rendered by recursing into this same
        method, so arbitrarily general declaration programs display correctly.
        """
        html = self._html_code_block()
        if types and (self.inputs or self.outputs):
            html += self._html_types_section()
        return html

    def _io_roles(self, r):
        """Map `id(item) -> 'input'/'output'` for rule `r`'s head and body items.

        Passed to `pp` as `roles` so the pretty-printer colors declared inputs
        and outputs wherever they appear -- the rule head (outputs are typically
        heads, so this is what makes them visible) as well as the body subgoals
        -- by role, without the rule itself being rewritten (see
        `PrettyPrinter.pp_role_term`).  Returns an empty dict when `r` has no
        input or output items.
        """
        roles = {}
        for y in (r.head, *r.body):
            if isinstance(y, Term):
                if   self.is_input(y):  roles[id(y)] = 'input'
                elif self.is_output(y): roles[id(y)] = 'output'
        return roles

    def _html_code_block(self):
        "The line-numbered, syntax-colored block of rules, inputs/outputs highlighted."
        if len(self) == 0:
            return (
                '<div style="font-family: monospace; border: 1px solid #eee;'
                ' font-size: 14px; padding: 5px; color: #999;">(no rules)</div>'
            )
        linenums = '<br>'.join(map(str, range(len(self))))
        code = '<br/>'.join(pp(r, color='html', roles=self._io_roles(r))
                            + '<span style="color: blue;">.</span>' for r in self)
        return f"""\
<div style="display: flex; font-family: monospace; border: 1px solid #eee; font-size: 14px !important; text-align: left !important; overflow-x: auto;">\
<div style="line-height: 1.5em; margin: 0; padding: 5px; text-align: right; user-select: none; padding-right: 10px; color: #b3777f; border-right: 1px solid #eee; margin-right: 10px;">{linenums}</div>\
<pre style="line-height: 1.5em; margin: 0; padding: 5px; overflow-x: auto; white-space: nowrap;">\
{code}</pre></div>\
"""

    def _html_types_section(self):
        """A single collapsed `<details>` holding the input/output declarations.

        Each declaration program is rendered by recursing into `to_html`, so the
        general case -- rule bodies, delayed constraints, nested declarations --
        displays correctly to arbitrary depth.
        """
        parts = []
        for label, prog, color in [('inputs', self.inputs, html_colors.input),
                                   ('outputs', self.outputs, html_colors.output)]:
            if not prog: continue
            parts.append(
                f'<div style="padding: 3px 0;">{color % (label + ":")}</div>'
                f'{prog.to_html(types=True)}'
            )
        return f"""\
<details style="font-family: monospace; font-size: 14px; border: 1px solid #eee; border-top: none;">\
<summary style="cursor: pointer; padding: 5px; color: #b3777f; background: #fafafa; user-select: none;">\
input/output declarations</summary>\
<div style="padding: 5px;">{''.join(parts)}</div></details>\
"""

    #___________________________________________________________________________
    # Cost functions

#    @staticmethod
#    def timelimited_run(p, D, budget, solver=1, kill=True, throw=False):
#        s = p.solver() if solver == 1 else p.solver2()
#        return s(D, budget=budget, kill=kill, throw=throw)

#    @staticmethod
#    def cost_prefix_firings(D='',budget=None,kill=True,**kwargs):
#        def cost(p): return Program.timelimited_run(p,D,budget=budget,kill=kill,**kwargs).prefix_firings
#        return cost

#    def arity(self):
#        """
#        Return the bag of rule arities.  The bag is represented as a sorted tuple.
#        The arity of a rule is the number of subgoals it has.
#        """
#        return tuple(reversed(sorted([len(r.body) for r in self])))

    @cached_property
    def degree(self):
        return max([r.analyzer.degree for r in self], default = 0)

    @instance_cache
    def degrees(self):
        """
        Sorted list of rule degrees, largest first; this metric is better than
        just the max degree.  It favors having fewer high degree rules,
        as well as favoring shorter programs.
        """
        return CostDegrees(tuple(reversed(sorted([r.analyzer.degree for r in self]))))

    #___________________________________________________________________________
    # Semiring-related methods

    @staticmethod
    def is_const(x):
        return is_const(x)

    @property
    def Semiring(self):
        return self.semiring

    def lift_semiring(self, semiring):
        t = TransformedProgram(('lift', semiring), self,
                               [r.lift(semiring) for r in self.rules], semiring=semiring)
        return t

    def booleanize(self):
        from dyna.analyze import remove_constants, Boolean
        q = TransformedProgram('booleanize', self, [
            # create free(X) constraints for each non-range-restricted variable X in the rule.
            remove_constants(self, r) for r in self
        ], semiring=Boolean)
        return q

#    def round(self, precision):
#        import warnings
#        warnings.warn('We are going to retire this method as soon as possible; use metric for comparisons.')
#        if precision is None: return self
#        return TransformedProgram(
#            ('round', precision), self,
#            [r.round(precision) for r in self.rules],
#        )

    #___________________________________________________________________________
    # Add remove/access rules

    def __iter__(self):
        return iter(self.rules)

    def __len__(self):
        return len(self.rules)

    def __add__(self, rs):
        if isinstance(rs, str): rs = Program(rs)
        if isinstance(rs, Rule): rs = [rs]
        return self.spawn(list(self) + list(rs))

    def __sub__(self, rs):
        if isinstance(rs, int): rs = [rs]
        new = list(self)
        for i in reversed(sorted(rs)): new.pop(i)
        return self.spawn(new)

    def _update_bucket(self, r):
        assert self._buckets is not None
        # If the RHS of r is a constant, we will merge it into some buckets
        # If the RHS is not a constant, then we do nothing and return None
        C = self.get_const_rhs(r)
        if C is None: return
        h = canonicalize(r.head)
        i = self._buckets.get(h)
        if i is None:
            r = fresh(r)
            # Implementation note: if rules were mutable we could update the rhs
            # of the rule by reference, but they aren't so we add a new rule.
            self._buckets[h] = i = self._add_rule(r)
            #assert self.rules[i] is r
            return i
        else:
            s = self.rules[i]
            [S] = s.body
            self.rules[i] = Rule(s.head, S + C)
            self._invalidate_caches()   # rules[i] changed in place; keep the if-branch invariant
            return i

    # Warning: this function just creates an index; it does not merge rules; the
    # index created will just point to the last rule with the canonical head.
    # It won't point to all instances.
    def _make_buckets(self):
        "Initialize the constant-folding buckets."
        self._buckets = {}
        for i, r in enumerate(self):
            C = self.get_const_rhs(r)
            if C is not None:
                h = canonicalize(r.head)
                if self._buckets.get(h) is None:   # use existing bucket
                    self._buckets[h] = i

    # XXX: the main thing going on with update is that we call constant_folding_rhs and fresh
    def update(self, head, *body):
        r = self.constant_folding_rhs(Rule(head, *body))
        if r is None: return    # rule is dead
        if self._buckets is None: self._make_buckets()
        if self._update_bucket(r) is None:   # we couldn't merge this rule with an existing rule via buckets, so add it as a new rule
            self._add_rule(fresh(r))
        return self

    def append(self, r):
        return self.update(r.head, *r.body)

    def _invalidate_caches(self):
        """Drop rule-derived caches after a mutation to `self.rules`.

        Clearing a `cached_property` is O(1) (its value is only recomputed on
        the next read), so calling this per-mutation is cheap: in the
        append-heavy hot loops (`step`, `agenda`, `seminaive`, `newton`) none of
        these caches are read between mutations, so nothing is recomputed.

        Note: `_cache_f2r` is maintained incrementally here and in `pop`, and
        `_buckets` is reset in `pop`, so neither is dropped here.  `builtins` and
        `measure` are deliberately excluded -- they aren't derived from
        `self.rules` (the builtin registry, and the transform history of
        `self.root`, respectively).
        """
        for k in ('signature', '_hash_cache', 'syms', 'degree'):
            self.__dict__.pop(k, None)
        # Clear in place rather than reallocating: `_add_rule` calls this on
        # every append, and the append-heavy hot loops (`step`, `agenda`,
        # `seminaive`, `newton`) would otherwise churn a fresh object per rule.
        self._caches.clear()   # degrees, prune*, ...

    def _add_rule(self, r):
        i = len(self.rules)
        self.rules.append(r)
        if self._cache_f2r is not None:
            self._cache_f2r[r.head.fn].append(i)
        self._invalidate_caches()
        return i

    def pop(self, i):
        "Remove rule at index i from the program"
        r = self.rules.pop(i)

        # `_cache_f2r` and `_buckets` both index rules by *position*. Popping
        # position `i` shifts every later rule down by one, so we can't update
        # them incrementally here: the old `self._cache_f2r[r.head.fn].remove(i)`
        # only dropped index `i` and left every index > i stale (pointing at the
        # wrong rule). Both rebuild lazily from `None` (see `f2r` /
        # `_make_buckets`), so we reset them.

        # For constant rhs rules, the bucket data structure maps a canonicalized
        # head to a rule index that corresponds to where the values for this
        # canonical item will be accumulated. It makes accumulation of rules to
        # a common head, e.g., {x+=2. x+=3} ==> {x+=5}, relatively efficient
        # (constant time).

        # The challenge with making the bucketing strategy incremental is that
        # the rules are numbered by their position in a list, which means that
        # deletion of an index changes all of their positions.  It would be
        # better to use a dictionary.

        # maybe the fix is to have an additional index based on rule id and to tweak
        # the bucket strategy to use ids rather than positions?  This is the real
        # fix that would let pop be incremental, but it is coupled to the
        # position-based rule handle `r.i` (used by derivations, unfold, elim,
        # ...), so it belongs with that cleanup rather than here.

        self._cache_f2r = None
        self._buckets = None
        self._invalidate_caches()
        return r

    def fresh(self):
        return TransformedProgram('fresh', self, [fresh(r) for r in self.rules])

    def sort(self, **kwargs):
        return TransformedProgram('sort', self, list(sorted(self, **kwargs)))

    #___________________________________________________________________________
    # Utilities

    def is_input(self, x):
        if self.inputs is None: return False
        return any(unifies(r.head, x) for r in self.inputs)    # XXX: approximate, doesn't check delayed constraints use Program's query methods

    def is_output(self, x):
        if self.outputs is None: return False
        return any(unifies(r.head, x) for r in self.outputs)

    def safe_inline(self, x):
        return (
            not self.is_input(x) and
            #not is_builtin(x) and
            not self.is_const(x)
        )

    def is_exogenous(self, x):
        "item that is defined elsewhere (i.e., constants, builtins, inputs)"
        return self.is_const(x) or self.is_builtin(x) or self.is_input(x)

    def is_item(self, x):
        return any(unifies(r.head, x) for r in self)   # might be crude (e.g., if X += (f(Y)=X) ...)

    # Classification lives in `dyna.builtin` (the single source of truth, shared
    # with the solvers); kept as a staticmethod so the `self.is_builtin(x)` /
    # `Program.is_builtin(x)` callers stay unchanged.
    is_builtin = staticmethod(is_builtin)

    #___________________________________________________________________________
    # Program equality/comparison

    def __eq__(self, other):
        "Program equality modulo variable renaming and subgoal reordering."
        if isinstance(other, str): other = Program(other)
        if self is other: return True
        if len(self) != len(other): return False
        if self._hash_cache != other._hash_cache: return False
        if self.signature != other.signature: return False
        return self._bucket_equal(other)

    same = __eq__

    def _coerce_semirings(self, other):
        """Coerce `other` to a `Program` and lift whichever side lacks a
        semiring so both share one.  Returns the (possibly replaced)
        `(self, other)` pair.  Shared by the semiring-aware comparisons
        (`metric`, `assert_equal`).
        """
        if isinstance(other, (str, list)): other = Program(other)
        if self.semiring is not Free and other.semiring is Free:
            other = other.lift_semiring(self.semiring)
        if other.semiring is not Free and self.semiring is Free:
            self = self.lift_semiring(other.semiring)
        return self, other

    def metric(self, other):
        """Distance between two programs.

        Shapes that get a tolerance-based numerical comparison (the natural
        chart representation):
         - Fully ground programs (every head and body is ground), or
         - Programs whose rules each have a constant-only body but possibly
           nonground heads.

        After `constant_folding` both collapse to "every rule is `head +=
        value`". Heads are aligned modulo variable renaming via
        `canonicalize`. The contribution is the max over heads of
        `Semiring.metric(value_self, value_other)`, with heads present in only
        one program contributing `Semiring.metric(value, zero)`.

        Rules with non-constant bodies (symbolic subgoals — the usual case for
        arbitrary programs) fall back to structural equality: contribution `0`
        if both programs have the exact same multiset of symbolic rules (modulo
        variable renaming and subgoal reordering, via the existing rule
        signature), `inf` otherwise.

        The two contributions are combined via `max`.

        """
        self, other = self._coerce_semirings(other)
        a = self.constant_folding()
        b = other.constant_folding()
        sr = a.Semiring
        A_chart, A_sym = a.chart, a.symbolic
        B_chart, B_sym = b.chart, b.symbolic
        # Numerical part: if both programs have the same chart-key set,
        # max metric across paired values. If the key sets differ, the
        # chart shapes are structurally different — return `inf` so
        # callers using metric for fixpoint convergence keep propagating
        # (matches the old `round(...) == round(...)` semantics where
        # any added/removed rule made the structural `==` false).
        if set(A_chart) != set(B_chart):
            chart_d = float('inf')
        else:
            chart_d = max((sr.metric(A_chart[k], B_chart[k]) for k in A_chart),
                          default=0)
        # Structural part: symbolic rules must match exactly. Use the
        # same bucketing / alignment as `Program.__eq__`.
        sym_d = 0 if Program._symbolic_equal(A_sym, B_sym) else float('inf')
        return max(chart_d, sym_d)

    @staticmethod
    def _symbolic_equal(rules_a, rules_b):
        if len(rules_a) != len(rules_b): return False
        R = defaultdict(list); S = defaultdict(list)
        for r in rules_a: R[r._hash_cache].append(r)
        for s in rules_b: S[s._hash_cache].append(s)
        if R.keys() != S.keys(): return False
        return all(Program._check_bucket(R[b], S[b]) for b in R)

    def _bucket_equal(self, other):
        # For efficiency, we first bucket rules by their signature.  The
        # signature is a hash that is invariant to subgoal reordering and
        # variable renaming. Thus, we only have to align rules that fell into
        # the same bucket.
        R = defaultdict(list); S = defaultdict(list)
#        for r in self:  R[r.signature].append(r)
#        for s in other: S[s.signature].append(s)

        for r in self:  R[r._hash_cache].append(r)
        for s in other: S[s._hash_cache].append(s)

        return (R.keys() == S.keys() and
                all(self._check_bucket(R[b], S[b]) for b in R))

    @staticmethod
    def _check_bucket(Rb, Sb):
        """
        Determine if an alignment of rules in the bucket `Rb` to rules in the bucket
        `Sb` is possible.
        """
        #if len(Rb) != len(Sb): return False   # unnecessary: signature has been checked by this point
        Sb = list(Sb)
        for r in Rb:
            for s in Sb:
                if r.same(s):
                    Sb.remove(s)   # can't match s again
                    break
            else:
                return False
        return True

    @cached_property
    def _hash_cache(self):
        return hash(self.signature)    # XXX: probably much better hash functions

    def __hash__(self):
        return self._hash_cache

    def assert_equal(self, other, precision=5):
        """
        Assert `self` and `other` are equivalent under various superficial
        transformation (subgoal and rule reordering, variable renaming, constant
        folding, and minor variations in numerical precision).

        Warning: `assert_equal` and `__eq__` don't always agree because __eq__ does
        not run `constant_folding` or `rounding`.

        """
        self, other = self._coerce_semirings(other)
        assert self.semiring == other.semiring
        tol = 10 ** (-precision) if precision is not None else 0
        d = self.metric(other)
        assert d <= tol, f'\nmetric={d!r} > tol={tol!r}\n' + self._compare(other)

    def compare(self, other, **kwargs):
        "Compare rules in the program side by side."
        print(self._compare(other, **kwargs))

    # TODO: it's bad that we are ignoring the precision argument here -- what do we want instead?
    def _compare(self, other, precision=None):
        "Compare rules in the program side by side."
        if isinstance(other, str): other = Program(other)
        x = self.constant_folding()
        y = other.constant_folding()
        return x._format_alignment(y, x.align(y))

    def _format_alignment(self, other, alignment):
        if not alignment: return colors.light.cyan % '**both programs are empty**'
        pairs = []
        no_match = colors.light.cyan % '**no match**'
        for i,j in alignment:
            pairs.append([colors.rendering(no_match if i is None else self.rules[i]),
                          colors.rendering(no_match if j is None else other.rules[j])])
        width = max(len(x) for x,_ in pairs)
        lines = []
        for i, (x, y) in enumerate(pairs):
            pad = ' '*(width-len(x))
            idx = colors.light.magenta % f'{i}:'
            lines.append(f'{idx} {x:1s}{pad} │ {y:1s}')
        return '\n'.join(lines)

    def align(self, S):
        """
        Align rules in `self` to those in `S`.  This is used in checking program
        equivalence, which requires a perfect alignment (bijection between
        rules).  Alignment is invariant to variable renaming and subgoal
        reordering.

        """
        Sb = defaultdict(set)
#        for j,s in enumerate(S): Sb[s.signature].add(j)
        for j,s in enumerate(S): Sb[s._hash_cache].add(j)

        unmatched = set(range(len(S)))
        align = []
        for i in range(len(self)):
#            bucket = Sb[self[i].signature]
            bucket = Sb[self.rules[i]._hash_cache]

            for j in bucket:
                if self.rules[i].same(S.rules[j]):   # pragma: no branch
                    align.append((i, j))
                    bucket.remove(j)      # can't match j again
                    unmatched.remove(j)   # can't match j again
                    break
            else:
                align.append((i, None))   # no match found

        for s in unmatched:
            align.append((None, s))

        return align

#    def showdiff(self, other):
#        "Alternative program comparison to compare."
#        if isinstance(other, str): other = Program(other)
#        k = 0; n = 0
#        for i,j in self.align(other):
#            if i is None: print(colors.rendering(colors.green % f'+ {other.rules[j]}'))
#            if j is None: print(colors.rendering(colors.red   % f'- {self.rules[i]}'))
#            if i is not None and j is not None: k += 1
#            n += 1
#        print(colors.yellow % f'similarity: {k}/{n} ({k/n:.1%})')

    def trivial_rename(self, d):
        """
        Experimental kind of equality

        {f1(X,Y) += g(X,Y) * h(Y,Z).}

        {f2([Y',q(X')]) += g(X',Y') * h(Y',Z').

        """
        for ss in self.partial_megafolds(d.fresh(), skip_trivial=False):
            if len(ss) == 1:
                [rr] = ss
                if len(rr.body) == 1 and set(term_vars(rr.head)) == set(term_vars(rr.body)):
                    return ss

    #___________________________________________________________________________
    # Derivations

    def derivations(self, *args, **kwargs):
        # XXX: we use 'naive' instead of 'seminaive' because it it correctly handles builtins.
        #return self.derivations_seminaive(*args, **kwargs)
        return self.derivations_naive(*args, **kwargs)

    def derivations_naive(self, *args, **kwargs):
        return derivations.Naive(self, *args, **kwargs)

    def derivations_seminaive(self, *args, **kwargs):
        return derivations.Seminaive(self, *args, **kwargs)

    def derivations_agenda(self, *args, **kwargs):
        return derivations.agenda(self, *args, **kwargs)

    def sld(self, x):
        if isinstance(x, str): x = syntax.term(x)
        return derivations.sld(self, x)

    def d(self, i):
        "Derivation constructor helper for rule at index `i`."
        # validity of the rule application is checked in Derivation constructor
        if i is None:    # pragma: no cover

            def guess_rule_id(head, *body):
                d = derivations.Derivation(Rule(head, *body), p=self, I=i)
                ii = None
                for iii, r in enumerate(self.rules):
                    if covers(r, d.r):
                        ii = iii
                        break

                if ii is None:
                    print('warning: derivation uses missing rule', d.r)
                    print(' -> derivation:', d)
                    assert 0

                return derivations.Derivation(Rule(head, *body), p=self, I=ii)

            return guess_rule_id

        return (lambda head, *body: derivations.Derivation(Rule(head, *body), p=self, I=i))

    #___________________________________________________________________________
    # Inference

    def __call__(self, data='', budget=None, throw=True, kill=False, solver=None, **kwargs):
        # Only pick a solver when the caller didn't.  solver1 is faster but
        # cannot enumerate unbound head variables, so it is only safe on
        # range-restricted programs; everything else needs solver2.
        s = self._solver_for(solver)(self, **kwargs)
        s(data, budget=budget, throw=throw, kill=kill)
        return s

    # TODO: Solver.sol() and Program.solve() should probably be unified; same
    # for __call__ probably.
    #
    # TODO: this method (and __call__) need dispatching logic so that it is more
    # likely to "do the right thing" on an arbitrary program.  Historically, it
    # is the "best case solver" that only works on the most narrow set of
    # programs (range-restricted, finite-support), but increasingly it has been
    # a stumbling block for new users (mostly Claude, lol).
    def solve(self, *args, **kwargs):
        return self(*args, **kwargs).sol()

    def user_query(self, q):
        "Query the chart for a subset of items matching the query `q`."
        return self.solver2().user_query(q)    # TODO: why doesn't this go thru the usual solver chooser?

    def assert_equal_query(self, query, want, **kwargs):
        "Check that the `query` against `self` is equal to `want`."
        if isinstance(query, str): query = syntax.term(query)
        if isinstance(want, (float, int)): want = Program([Rule(query, want)])
        if isinstance(want, base.Semiring): want = Program([Rule(query, want)], semiring=type(want))
        self.user_query(query).assert_equal(want, **kwargs)

    def series(self, item):
        "The value of `item` without a semiring: a formal power series, computed on demand.  See `Series`."
        from dyna.series import Series
        return Series(self, item)

    def solve_linear(self):
        "Linear solve for linearly recursive programs."
        from dyna.execute.linear import LinearSolve
        return LinearSolve(self)

    def solver(self, **kwargs):
        "Forward chaining for range-restricted, finite-support programs."
        from dyna.execute.solver import Solver
        return Solver(self, **kwargs)

    def solver2(self, **kwargs):
        "Forward chaining for non-range-restricted programs (no other delayed constraints)."
        from dyna.execute.solver2 import Solver
        return Solver(self, **kwargs)

    def is_range_restricted(self):
        "True iff every variable in each rule's head also appears in its body."
        return all(not (term_vars(r.head) - term_vars(r.body)) for r in self.rules)

    def _solver_for(self, solver=None):
        """Pick the solver *constructor* appropriate for this program.

        `solver=1` forces forward chaining (`Program.solver`); `solver=2`
        forces the non-range-restricted solver (`Program.solver2`); `None`
        auto-selects: solver1 is faster but cannot enumerate unbound head
        variables, so it is only safe on range-restricted programs.

        Returns the (unbound) constructor rather than an instance so the
        caller can choose *which* program to instantiate it on -- this can
        differ from `self`, the program used to make the decision (see the
        two passes of `scc_solver`).
        """
        if solver is None:
            return Program.solver if self.is_range_restricted() else Program.solver2
        if solver == 1:
            return Program.solver
        if solver == 2:
            return Program.solver2
        return solver

    # TODO: add the precision option like agenda.
    def fc(self, *, max_iter=None, chart=None, verbose=False, proj=lambda p: p):
        "Naive forward chaining (possibly with delayed constraints)"
        old = Program([], Program([]), Program([]), semiring=self.Semiring) if chart is None else chart
        for m in (range(max_iter) if max_iter is not None else count()):
            if verbose: print('Iter', m, old)
            new = proj(self.step(old))
            if new == old: break
            old = new
        return new

    def _fc(self, old=None, proj=lambda p: p):
        old = Program([], inputs=Program([]), outputs=Program([]), semiring=self.Semiring) if old is None else old
        while True:
            yield old
            new = proj(self.step(old))
            if new == old: break
            old = new
        return new

    def magic_templates(self):
        """
        Textbook magic templates, output-directed, on the Boolean semiring.

        `$magic(x)` says that somebody asks for `x`.  A rule only fires if its
        head is asked for, and it asks for its subgoals from left to right:

            path(I,K) += path(I,J) * edge(J,K).

            path(I,K) += $magic(path(I,K)) * edge(J,K) * path(I,J).
            $magic(path(I,J)) += $magic(path(I,K)) * edge(J,K).

        An output `goal(X) :- want(X)` is a rule for `$magic(goal(X))`.
        """
        magic_fn = self.gen_functor('$magic')
        def magic(x): return Term(magic_fn, x)

        # Ground facts are there from the start, like inputs, so nobody has to ask for them.
        # Facts of an output are not: their guard restricts them to the declared queries.
        def is_given(r):
            return is_ground(r.head) and all(map(self.is_const, r.body)) and not self.is_output(r.head)
        given = [r for r in self if is_given(r)]
        derived = [r for r in self if not is_given(r)]

        heads = [fresh(r.head) for r in derived]    # apart from the subgoals that they are compared to
        def is_demanded(x):
            return not self.is_exogenous(x) and any(unifies(h, x) for h in heads)

        def reorder(body, bound):
            "Order the subgoals greedily: bind early, demand late."
            todo = list(body)
            while todo:
                def cost(x):
                    new = term_vars(x) - bound
                    return (bool(new),                             # filters first,
                            self.is_builtin(x),                    # builtins last, as they need their inputs,
                            is_demanded(x),                        # demand late, or pass 1 may not end,
                            term_vars(x).isdisjoint(bound),        # connected,
                            len(new))                              # most selective
                x = min(todo, key=cost)
                todo.remove(x)
                bound = bound | term_vars(x)
                yield x

        rules = list(given)
        def add(head, guard, body):
            "The rule itself, and one that asks for each of its subgoals once those before it are there."
            body = [*guard, *reorder(body, term_vars(guard))]
            rules.append(Rule(head, *body))
            rules.extend(Rule(magic(x), *body[:i]) for i, x in enumerate(body) if is_demanded(x))
        for r in self.outputs: add(magic(r.head), [], r.body)
        for r in derived: add(r.head, [magic(r.head)], r.body)

        p = TransformedProgram('magic', self, rules).prune_fast()
        p.magic_fn = magic_fn
        return p

    def _separate_data(self, data):
        """Give the data for inputs that also have rules a name of its own.

        The value of such an item is its data plus what its rules derive, so it
        is not a leaf, but `is_exogenous` treats every declared input as one.
        For each such `b`, rename its data to a fresh input `$b_data` and add
        the rule `b(X,Y) += $b_data(X,Y).`, which makes `b` an ordinary item.

        Returns the program and data unchanged if there are no such inputs.
        """
        def sig(x):
            return (x.fn, x.arity) if isinstance(x, Term) else (x, 0)

        defined = {sig(r.head) for r in self}
        names = {}
        for r in self.inputs or ():
            s = sig(r.head)
            if s in defined and s not in names:
                names[s] = self.gen_functor(f'${s[0]}_data')
        if not names:
            return self, data

        def rename(x):
            return Term(names[sig(x)], *(x.args if isinstance(x, Term) else ()))

        rules, inputs = list(self), [r for r in self.inputs if sig(r.head) not in names]
        for (fn, arity), name in names.items():
            xs = [Var(f'X{i}') for i in range(arity)]
            rules.append(Rule(Term(fn, *xs), Term(name, *xs)))
            inputs.append(Rule(Term(name, *xs)))

        p = self.spawn(rules)
        p.set_input_types(Program(inputs))
        return p, data.spawn([
            Rule(rename(r.head), *r.body) if sig(r.head) in names else r
            for r in data
        ])

    def scc_solver(self, *, solver=None, magic=False, data='', budget=None):
        """Goal-directed, two-pass evaluator.

        Pass 1 runs in the Boolean semiring to build an SCC toposort index
        over the output-reachable, derivable hyperedges; pass 2 runs in the
        program's semiring with that index as a `BucketQueue` priority, so
        cyclical subprograms converge before "later" subprograms are pulled.

        With `magic=True`, pass 1 runs on the magic-templates transformation,
        so the index is sound on demand-bounded programs whose bare Boolean
        pass would diverge. Pass-1 interruption is surfaced on the returned
        solver as `.pass1_interrupted`.

        `budget` is applied per pass — passing `budget=t` means each pass
        gets up to `t` seconds, not `t` shared between them.
        """
        if not isinstance(data, Program):
            data = Program(data, semiring=self.Semiring)

        p, data = self._separate_data(data)

        bound_program = p.magic_templates() if magic else p

        # Choose a solver PER PASS, from the program that pass actually runs:
        # pass 1 runs `bound_program` (the magic/boolean program), pass 2 runs
        # `p` (the original, weighted program). These can differ in range-
        # restrictedness -- `magic_templates` adds demand guards that bind head
        # vars, so the magic program is range-restricted even when `p` is not.
        # solver1 cannot enumerate unbound head variables, so it is safe only on
        # a range-restricted program; choosing once from `bound_program` would
        # wrongly pick solver1 for a non-range-restricted `p` in pass 2 (which
        # then raises on the unbound head vars). An explicit `solver=` overrides
        # both passes (see `_solver_for`).
        s1 = bound_program._solver_for(solver)((bound_program + data).booleanize())
        s1(budget=budget, throw=False)

        def deps(x):
            # `x` is canonical, and canonical variables are shared by all canonical
            # items.  Binding one below would also bind it in the chart of `s1`.
            x = fresh(x)
            # Materialize so that lookup's unify scopes close before tarjan
            # reads the result — otherwise transitive bindings on `x` mutate
            # tarjan's dict-key hash mid-walk.
            out = []
            for r in s1.program.lookup(x):
                for _ in s1.ground_out_rule(r):
                    for b in r.body:
                        if not s1.program.is_exogenous(b):
                            out.append(canonicalize(b))
            return out

        outputs = []
        for o in p.outputs:
            for _ in s1.ground_out_rule(o):
                outputs.append(canonicalize(o.head))
        scc = {x: i for i, xs in enumerate(tarjan(deps, outputs)) for x in xs}

        # Direct map for the common case (canonical-key match); falls
        # back to a functor-indexed `Program` with unify-based lookup
        # for nonground producers. Bucket offset by +1 so a real bucket
        # is never the semiring zero.
        support_map = {k: i + 1 for k, i in scc.items()}
        support = Program([Rule(k, Count(i + 1)) for k, i in scc.items()], semiring=Count)

        s2 = p._solver_for(solver)(p + data, AgendaType=BucketQueue)

        def priority(it):
            if not isinstance(it, Term) or p.is_exogenous(it):
                return 0
            hit = support_map.get(it)
            if hit is not None:
                return hit
            it = fresh(it)  # support.lookup may bind vars; protect caller's term
            best = None
            for r in support.lookup(it):
                v = r.body[0].x
                best = v if best is None else min(best, v)
            return best

        s2.priority = priority
        s2(budget=budget, throw=False)
        s2.pass1_interrupted = s1.interrupted
        return s2

    def agenda(self, *, precision=6, max_iter=np.inf):
        "Agenda-based semi-naive evaluation"

        old = Program(semiring=self.Semiring)
        change = self.step(old)
        change.has_builtins = False   # doesn't even matter in this setting because constants and builtins never go on the agenda.
        new = Program(semiring=self.Semiring)

        tol = 10 ** (-precision) if precision is not None else 0

        t = 0
        while len(change) > 0 and t < max_iter:
            t += 1

            # pick an arbitrary rule from the change buffer
            #i = int(np.random.randint(len(change)))
            i = 0    # FIFO
            u = change.pop(i)

            was = new.user_lookup(u.head)
            new.update(u.head, *u.body)
            now = new.user_lookup(u.head)
            if was.metric(now) <= tol: continue

            for r in self:                      # TODO: use indexing here
                for k in range(len(r.body)):
                    for _ in unify(u.head, r.body[k]):
                        change[r.head] = new[r.body[:k]] * Constant(u.body, vs=term_vars(r.body[k])) * old[r.body[k+1:]]

            old.update(u.head, *u.body)

        return new

    def seminaive(self, T=None, verbose=False):
        "semi-naive bottom-up evaluation; equivalent to fc but <= work per iteration."
        t = 0
        m = Program(semiring=self.semiring)
        d = self.step(Program(semiring=self.semiring))   # initialize the chart - will return height 1 derivations
        while True:
            t += 1
            if T is not None and t > T: break
            if verbose: print(colors.light.yellow % f'iter {t}:', f'change {d}')
            old = m
            [m, d] = self.seminaive_update(m, d)
            if len(d) == 0 or old == m: return m
        return m

    def seminaive_update(self, old, d):
        "derive the valuation for derivations of the next height."
        q = Program(semiring=self.semiring, has_builtins=False)
        new = (old + d).constant_folding()

        d.has_builtins = False

        for r in self:
            for k in range(len(r.body)):
                # better to have an outer loop over change to improve the number of "prefix firings"
                for value in d[r.body[k]]:
                    q[r.head] = new[r.body[:k]] * Constant(value, vs=term_vars(r.body[k])) * old[r.body[k+1:]]

        return new, q.constant_folding()

    def newton(self, T=None, verbosity=0, fmt=(lambda x: x.__repr__(numbered=False))):
        """
        Simple implementation of the semiring Newton solver, which is based on
        solving repeated linearization of the program.

        In an ω-continuous semiring (`Semiring.omega_continuous`), this converges to the least solution, which is the
        sum over all derivations.  Everywhere else there is no guarantee, for this and for all solvers that iterate:

          - In `Float`, the real numbers, the method can find a solution that is not the sum, or never stop.
            Give a limit `T` if in doubt.
          - Use `NonNeg` if no weight is negative.  Then a sum without a finite value is infinite.
        """
        before = Program()
        for (t, chart, change_p, change, next_chart) in self._newton():
            if verbosity > 0:
                print(colors.light.yellow % f'iter {t}:')
                print('chart:', fmt(chart))
                print('change_p:', fmt(change_p))
                print('change:', fmt(change))
                print('next_chart:', fmt(next_chart))
            if chart == next_chart or self._is_rounding_error(change, before, chart, next_chart):           # fixpoint test
                if verbosity > 0: print(colors.light.yellow % 'converged')
                return next_chart
            if T is not None and t == T:      # no more iterations
                if verbosity > 0: print(colors.light.yellow % 'stopped early')
                return next_chart
            before = change

    @staticmethod
    def _is_rounding_error(change, before, old, chart):
        """Is what is left of `change` only rounding error?  `before` is the change of the step before, and `old` the chart.

        Then stop, since more steps make it worse.  Take x += 0.25 and x += x*x, with the double root 0.5.  A step
        divides by 1-2x, which goes to zero there.  Near a simple root, the number of right digits doubles with each
        step.  Near a double root, the error only halves, and only half of the digits can be right at all."""
        def values(p): return {canonicalize(r.head): r.body[0] for r in p}
        chart, old, before = values(chart), values(old), values(before)
        def noise(x, c):
            v = chart.get(x)
            if x in old and old[x] == v: return True       # also if both are infinite
            if not (isinstance(c, float) and isinstance(v, float)): return False
            if abs(c) == inf: return False
            return abs(c) <= 1e-14 * abs(v) or abs(c) <= 1e-7 * abs(v) and abs(c) > abs(before.get(x, 0)) / 4
        return all(noise(x, c) for x, c in values(change).items())

    def _newton(self):
        # The next steps can multiply a small number by a large one.  So drop none.
        def empty():
            p = Program(semiring=self.semiring)
            p.tolerance = 0
            return p
        chart = empty()
        # The recursive subgoals.  Constants and built-ins are only coefficients.
        def subgoals(r): return [k for k, y in enumerate(r.body) if not self.is_const(y) and not self.is_builtin(y)]
        # initialize with dim<=1 derivations
        change_p = Program([r for r in self if len(subgoals(r)) <= 1], inputs='', outputs='', semiring=self.semiring)
        t = 0
        while True:
            t += 1
            change = change_p.solve_linear()
            next_chart = (chart + change).constant_folding()
            yield (t, chart, change_p, change, next_chart)
            # Linearized program
            next_change_p = empty()
            for r in self:
                x = r.head; ys = r.body
                # recursive case
                for k in subgoals(r):
                    next_change_p[x] = next_chart[ys[:k]] * Constant(ys[k], ys[k]) * next_chart[ys[k+1:]]
                # base case
                for i,j in combinations(subgoals(r), 2):
                    next_change_p[x] = next_chart[ys[:i]] * change[ys[i]] * chart[ys[i+1:j]] * change[ys[j]] * chart[ys[j+1:]]
            chart = next_chart
            change_p = next_change_p

    sol = seminaive

    #___________________________________________________________________________
    # Coarse-grained graph analysis

    def _coarse_graph(self):
        from dyna.analyze.coarse_graph import CoarseGraph
        return CoarseGraph(self)

    def coarse_nodes(self):
        return self._coarse_graph().nodes

    def coarse_graph(self):
        return self._coarse_graph().g

    def coarse_hypergraph(self):
        return self._coarse_graph().h

    # Experimental
    def draw(self):
        return self._coarse_graph().h

    #___________________________________________________________________________
    # Lower-level inference utilities

    def step(self, chart):
        "Apply consequence operator to `chart` using rules in this program."
        q = Program([],
                    inputs=chart.inputs,
                    outputs=self.outputs,
                    semiring=self.semiring,
                    has_builtins=self.has_builtins or chart.has_builtins)
        for r in self:
            q[r.head] = chart[r.body]
        return q

    def groundings(self, chart=None):
        "Yield a `Grounding(i, rule, value)` for each rule firing against `chart`."
        if chart is None: chart = self.agenda()
        for i, r in enumerate(self.rules):
            with self._fresh(r) as r:
                for v in chart[r.body]:
                    gr, gv = fresh((r, v))
                    gr.i = i   # structural rule-index invariant (every program rule carries `.i`)
                    yield Grounding(i, gr, gv)

    def instantiate(self, chart=None):
        "Instantiate program rules against chart."
        if chart is None: chart = self.agenda()
        G = self.spawn()
        #G.inputs = chart.inputs
        for g in self.groundings(chart):
            G.rules.append(g.rule)
        G.inputs = chart.inputs
        return G

    def show_groundings(self, chart=None):
        "Pretty-print this program's groundings against `chart` (terminal or notebook)."
        return GroundingsPrinter(self, chart)

    def multiple(self, r):
        """
        Check the rule for infinite multiplicities (i.e., nonground subgoals
        with nonzero values).
        """
        if any(is_var(X) for X in term_vars(r.body) - term_vars(r.head)):
            return self.Semiring.multiple(inf)
        else:
            return self.Semiring.one

    def user_lookup(self, x):
        if isinstance(x, str): x = syntax.term(x)
        return Program(
            [fresh(r) for r in self.lookup(x)],
            inputs = self.inputs,
            outputs = Program([Rule(x)]),
            semiring = self.Semiring,
        ).constant_folding()

    #def user_lookup_experimental(self, x):
    #    """
    #    Lookup any valid right-hand side.
    #    (cf. user_lookup allows single subgoals and results are formatted differently)
    #    """
    #    assert isinstance(x, str)
    #    xs = Program(f'tmp += {x}.')[0].body
    #    return Program([fresh(Rule(Term('$lookup', *xs), *r)) for r in self[xs]])

    def __getitem__(self, xs):
        "Lookup method, returns a `ResultStream`."
        if not isinstance(xs, tuple):
            return ResultStream(self.lookup_vals, xs)
        elif len(xs) == 0:
            return Constant(Product())      # like the other streams, a product of factors and not a value
        elif len(xs) == 1:   # special case to avoid extra semiones
            return self[xs[0]]
        else:
            return self[xs[0]] * self[xs[1:]]

    def join(self, *xs):
        yield from join_f(self.lookup_vals, *xs)

    # XXX: Experimental method for adding a rule with potentially delayed
    # subgoals coming from a stream of bodies
    def __setitem__(self, x, ys):
        if not isinstance(ys, Stream): ys = Constant(ys, vs=term_vars(ys))
        variables = term_vars(x) | term_vars(ys)
        for y in ys:                                 # iterate the stream; this binds some of the variables
            if not isinstance(y, tuple): y = (y,)
            self.append(sum_over(variables, x, *y))
        return self

    def lookup_vals(self, q):
        "returns a Product type"
        if is_const(q):
            if self.has_builtins:
                yield Product([q])
        else:
            for r in self.lookup(q):
                yield r.body

    # XXX: This method exists primarily because it tells us which rule was used
    # (if any) to derive the contribution to `q`'s value.  This is done in the
    # `.i` attribute ("i" stand for index) of the rule that was returned.  It is
    # a kludgy as `Rule` do not "formally" have `i` attributes.  I would love to
    # eliminate this method in favor of `lookup_vals`.
    def lookup(self, q):
        """
        Perform a single-step of [partial] backward chaining, which may delay
        certain constraints, such as "immature" built-ins and input relations.
        Returns a stream of rules paired with substitutions (implemented by
        in-place mutation).
        """

        q = snap(q)

        if self.is_const(q):
            if self.has_builtins: yield q
            return

        if isinstance(q, Var):
            for i, r in enumerate(self.fresh()):
                r.i = i
                for _ in unify(r.head, q):
                    yield r
            return

        assert isinstance(q, Term) and not isinstance(q, Rule), q

        # TODO: need to test this more.
        if q.fn == '$lift':
            yield Rule(q, to_value(*q.args[:1], self.Semiring, *q.args[1:]))
            return

        #assert not self.is_const(q), q

        # For the input params, which are abstract relations, we have no choice
        # but to leave as delayed constraints.
        if self.is_input(q):
            r = Rule(q, q)
            r.i = None
            yield r
            # Return rather than fall through: `q` here denotes the item's full
            # value (data plus any rules), so also yielding its rules would
            # double count.
            return

        # ______________________________________________________________________
        # BUILTINS
        if self.has_builtins:

            if is_dom(q):
                r = Rule(q, self.Semiring.one)       # whatever the argument is
                r.i = None
                yield r
                return

            if q.fn in cmps and q.arity == 2:
                x,y = q.args
                x = snap(x)
                y = snap(y)
                if is_ground(x) and is_ground(y):
                    if cmps[q.fn](x, y):
                        r = Rule(q, self.Semiring.one)   # success
                        r.i = None
                        yield r
                    return            # failure
                else:
                    r = Rule(q, q)    # delayed
                    r.i = None
                    yield r

            if q.fn == '=' and q.arity == 2:
                [X,Y] = q.args
                for _ in unify(X,Y):
                    r = Rule(q, self.Semiring.one)
                    r.i = None
                    yield r
                return

            if q.fn == 'is':
                b = self.builtins
                if b.is_ready(q):    # evaluate subgoal if it's ready
                    for _ in b(q):
                        r = Rule(q, self.Semiring.one)
                        r.i = None
                        yield r
                else:
                    r = Rule(q, q)   # leave subgoal delayed if it's not ready
                    r.i = None
                    yield r
                return

            if isinstance(q, BuiltinConstraint):
                yield from q.run(self)
                return

            if q.fn == '$not_matches':
                yield from NotMatchesConstraint(*q.fargs).run(self)
                return

        # END BUILTINS
        # ──────────────────────────────────────────────────────────────────────

        ix = self.f2r(q.fn)

        # Match rules by head
        for i in ix:
            with self._fresh(self.rules[i]) as r:
                r.i = i
                for _ in unify(r.head, q):
                    yield r

    #___________________________________________________________________________
    # Rule indexing

    # Note: We do this indexing lazily (and incrementally) - especially since most programs
    # during transform search won't change the rules very much or even access
    # the index at all.
    def f2r(self, f):
        if self._cache_f2r is None:
            # Rule indexing by head functor
            syms = self.syms
            f2r = defaultdict(list)
            for i, r in enumerate(self):
                if isinstance(r.head,  Term):
                    f2r[r.head.fn].append(i)
                else:
                    # head is a variable
                    assert isinstance(r.head, Var), r
                    for f in syms: f2r[f].append(i)   # every functor uses matches the wild rule.
            self._cache_f2r = f2r
        return self._cache_f2r.get(f, [])

    #___________________________________________________________________________
    # Symbol management

    @cached_property
    def syms(self):
        # track the set of symbols defined in this program to avoid potential
        # errors in gensym; this can happen when I copy a program with a
        # previous batch of gensyms in it!
        syms = set()
        for r in self:
            if isinstance(r.head, Term):
                syms.add(r.head.fn)
            for b in r.body:
                if isinstance(b, Term):
                    syms.add(b.fn)
        return syms

    def gen_functor(self, prefix='$gen'):
        "Generate a fresh item name that does not appear in `self` to avoid collisions"
        # Global counter
        f = gen_functor(prefix)
        assert f not in self.syms
        return f

    def _gen_functor(self, prefix):
        "Generate a functor that does not appear in this program."
        # Local counter
        c = 1
        f = prefix
        while f in self.syms:
            c += 1
            f = f'{prefix}{c}'
        return f

    def share_constants(self):
        "Name the parts that the constants have in common.  See `ShareConstants`."
        from dyna.transform.share import ShareConstants
        return ShareConstants(self)

    #___________________________________________________________________________
    # Constant folding, running builtins, constraint propagation

    def constant_folding(self):
        """Fold constants within each rule's body, drop rules whose
        constant body folds to zero, and merge rules with constant RHSs
        that share a head (up to variable renaming). See
        `ConstantFolded` for the result shape.
        """
        return ConstantFolded(self)

    # XXX: Warning! this implementation assumes multiplication is commutative.
    def constant_folding_rhs(self, r):
        "Folding constants within the rule r, returns None if r goes to zero."
        assert isinstance(r, Rule), r
        C = self.Semiring.one; xs = []
        # `$dom` becomes a number only if no subgoals are left.  Before that, it still says more.
        if all(self.is_const(x) or is_dom(x) for x in r.body):
            r = evaluate_dom(r, self.Semiring)
        for x in r.body:
            if self.is_const(x):
                C *= to_value(x, self.Semiring, r.head)     # a bare variable can be bound to a number
            else:
                xs.append(x)
        # Drop the rule if C is zero, or almost.  But infinitely often, a small number is not small.
        if C == self.Semiring.zero or self.Semiring.metric(C, self.Semiring.zero) <= self.tolerance and not any(map(is_dom, xs)):
            return
        elif C == self.Semiring.one and len(xs) > 0:
            return Rule(r.head, *xs)
        else:
            return Rule(r.head, C, *xs)

    def get_const_rhs(self, r):
        "Return a semiring value if the rhs of r is a constant and None otherwise."
        if len(r.body) == 0:
            return self.Semiring.one
        if len(r.body) == 1:
            x = r.body[0]
            if self.is_const(x):
                return x

    def snap_unifications(self):
        """
        Resolve all unification constraints.

        The dual of this method (`normalize_unification2`) normalizes unifications to a
        collection of shallow equality predicates.
        """
        new = self.spawn()
        for r in self:
            for s in r.solve_equations():
                new.append(s)
        return new

    def run_builtins(self):
        R = self.spawn()
        for r0 in self:
            # run to fixpoint (would be more efficient to use an agenda; maybe
            # we can use constraint-propagation library?  The challenge is if
            # the builints are not semi-deterministic).
            old = r0.to_program()
            while True:
                new = self.spawn()
                for r in old:
                    for ys in self._run_builtins(r.body):
                        new.append(r.derive(r.head, *ys))
                if old == new: break
                old = new
            R = R + old
        return R

    def _run_builtins(self, ys):
        if len(ys) == 0:
            yield Product()
            return
        else:
            if self.is_builtin(ys[0]):
                for v in self.lookup_vals(ys[0]):
                    for vs in self._run_builtins(ys[1:]):
                        yield v * vs
            else:
                for vs in self._run_builtins(ys[1:]):
                    yield ys[:1] * vs      # not `ys[0] * vs`: a semiring value would try to multiply

    #def rewrites(self, rewrites):
    #    "Apply rewrites to the bodies of all rules in this program."
    #    if isinstance(rewrites, str):
    #        from dyna import ConstraintPropagation
    #        rewrites = ConstraintPropagation(rewrites)
    #    rs = []
    #    for r in self:
    #        u = rewrites(r.body)
    #        if u is not None: rs.append(Rule(r.head, *u))
    #    return TransformedProgram('rewrites', self, rs)

    #___________________________________________________________________________
    # Program transformations

    def noop(self):
        "no-op: Identity transformation"
        return self

    def reset_transform_history(self):
        "reset transformation history (i.e., remove parent pointers)"
        return self.spawn(list(self.rules))

    def elim(self, s, **kwargs):
        #try:
        return self.linearize(driver=self.rules[s].head).linear_rule_elimination(s, **kwargs)
        #except AssertionError as e:
        #    import warnings
        #    warnings.warn(str(e))
        #    return self

    def linear_rule_elimination(self, s, **kwargs):
        from dyna.transform.rule_elimination import LinearRuleElimination
        return LinearRuleElimination(self, s, **kwargs)

    def elim_p(self, i, **kwargs):
        "shorthand for `elim(i).prune(**kwargs)`"
        return self.elim(i).prune(**kwargs)

    def unfold(self, i, j, **kwargs):
        "Apply unfolding transformation"
        from dyna.transform.unfold import Unfold
        return Unfold(self, i, j, **kwargs)

    # TODO: add max_iters option
    def unfold_x(self, x, verbosity=0):
        """
        Unfold this program until all of the `x` items are gone.
        Warning: This procedure may not terminate if `x` is recursive.
        """
        if isinstance(x, str): x = syntax.term(x)
        old = self
        while True:
            if verbosity > 0: print('unfold_all:', old)
            new = old._unfold_x(x)
            if new is None or new == old: return old
            old = new

    def _unfold_x(self, x):
        "Unfold the first `x` subgoal in the program; helper for the `unfold_x` method."
        for i, r in enumerate(self):
            for j, y in enumerate(r.body):
                if unifies(x, y):
                    return self.unfold(i, j).prune_fast()

    def manual_fold(self, r, j, S, defs=None):
        "Manually specified fold; safety not guaranteed."
        from dyna.transform.fold import Fold
        if isinstance(r, str): [r] = Program(r)
        return Fold(parent=self, r=r, S=S, j=j, defs=defs)   # might be unsafe!

    def basic_fold(self, r, j, S, defs=None):
        "Manually specified fold; safety checked by reversibility."
        # We conjecture that a new program `q = (p - Rs) + r` is equivalent to `p`
        # We accept the fold if q.unfold(r,i) = p.
        # When defs=None, we use the result program (denoted q below) to unfold wrt.
        new = self.manual_fold(r=r, S=S, j=j, defs=defs)
        if not new.safe_by_rev: raise ValueError('invalid fold')
        return new

    def define(self, defs):
        """
        Augment program with a new definition.
        Warning: we do not check for duplicate definitions.
        """
        if isinstance(defs, str): defs = Program(defs)
        return Define(self, defs)

    def hook(self, i, js):
        """
        Add a new definition based on the "hook trick" where

          i: index of rule of a rule
          js: factor indices in rule i to fold into their own rule

        The new definition is grafted into the new program via fold.

        """
        r = self.rules[i]
        tmp_rule = self.loop_absorption(i, js)
        rev_rule = Rule(r.head, tmp_rule.head, *[f for j,f in enumerate(r.body) if j not in js])
        return self.define([tmp_rule]).basic_fold(rev_rule, j=0, S={i})

    def loop_absorption(self, i, js, name='$gen'):
        """
        Generate a new definition using the loop absorption recipe (aka hook trick).
        """
        return self._loop_absorption(i, js, self.gen_functor(name))

    def _loop_absorption(self, i, js, name):
        "Generate a new definition using the loop absorption recipe"
        assert isinstance(i, int), i
        r = self.rules[i]

        rev_fs = [f for j,f in enumerate(r.body) if j not in js]
        tmp_fs = [r.body[j] for j in js]

        # Which variable are eliminated by the fold?  Variables only appear in `js`,
        # not in `head` or other `remaining_factors`.
        elim_vars = term_vars(r.body) - (term_vars(rev_fs) | term_vars(r.head))
        out_vars = (term_vars(tmp_fs) - elim_vars)

        # Warning: sorting variables can lead to instability
        tmp_rule = Rule(Term(name, *out_vars), *tmp_fs)

        return tmp_rule

    @to_collection
    def unfolds(self, defs=None, heads=None, body=None):
        "Enumerate all available unfold actions"
        for i, r in enumerate(self):
            if heads is not None and not unifies(r.head, heads): continue
            for j, x in enumerate(r.body):
                if body is not None and not unifies(x, body): continue
                if self.safe_inline(x):
                    yield self.unfold(i, j, defs=defs)

    @to_collection
    def partial_megafolds(self, defs=None, Rs=None, skip_trivial=True, skip_zero_width=True):
        """
        Enumerate all the ways to fold together rules in `self` according to the
        folder definitions `defs`.  Warning: fold safety is not checked here.
        """

        if defs is None: defs = self
        if defs is self: defs = defs.fresh()
        if Rs is None: Rs = self.fold_proposals(defs=defs, skip_trivial=skip_trivial, skip_zero_width=skip_zero_width)

        for r in Rs:
            for new in self.folds_by(r=r, js=r.j, defs=defs):
                if new.partially_safe:
                    yield new

    @to_collection
    def reversible_megafolds(self, defs=None, Rs=None, skip_trivial=True, skip_zero_width=True):
        """
        Enumerate all the ways to fold together rules in `self` according to the
        folder definitions `defs`.
        """
        from dyna.transform import fold_r_S, prune_r_S

        if defs is None: defs = self
        if defs is self: defs = defs.fresh()
        if Rs is None: Rs = self.fold_proposals(defs=defs, skip_trivial=skip_trivial, skip_zero_width=skip_zero_width)
        for r in Rs:
            yield from fold_r_S(self, defs, r, prune_r_S(self, r))

    @to_collection
    def megafolds(self, *args, **kwargs):
        "Enumerate safe megafolds"
        # pylint: disable=no-member  # @to_collection returns a ProgramCollection, but @wraps hides it from astroid
        return self.partial_megafolds(*args, **kwargs).filter(lambda x: x.safe_by_smt)

    @to_collection
    def megafolds_unit(self, *args, **kwargs):
        "Enumerate megafolds safe under the concrete unit measure (fast on deep chains)."
        # pylint: disable=no-member
        return self.partial_megafolds(*args, **kwargs).filter(lambda x: x.safe_by_unit)

    @to_collection
    def folds_by(self, r, js=None, defs=None):
        from dyna.transform.fold import Fold
        if isinstance(r, str): [r] = Program(r)
        if defs is None: defs = self
        if isinstance(js, int): js = [js]
        if js is None: js = range(len(r.body))
        for j in js:
            A = self.align(r.unfold(j, defs=defs))
            S = frozenset({i for i,j in A if j is not None})
            if None not in S:
                yield Fold(parent=self, r=r, S=S, defs=defs, j=j)

    def fold_proposals(self, defs, skip_trivial=True, skip_zero_width=True):
        """
        Enumerate folded rules for use in the generalized folding transformation
        based on the definitions `defs`.  Returns a set of rules that *may* be useful
        for generalized folds.
        """
        proposals = NoDupsSet([], Rule.same)
        def propose(u):
            if skip_trivial and len(u.body) == 1 and u.head == u.body[0]: return
            proposals.add(u)

        # Folds with open arguments: a definition does not use them, but another
        # one for the same item might.  Combine these across the definitions.
        partial = NoDupsSet([], lambda s, t: s.close().same(t.close()))

        for i in range(len(defs)):
            opened = []
            d_sig = defs.rules[i]._body_fns
            for j in range(len(self)):
                if skip_zero_width and (len(self.rules[j].body) == 0 or len(defs.rules[i].body) == 0):
                    continue
                p_sig = self.rules[j]._body_fns
                is_sub = all(d_sig[k] <= p_sig[k] for k in d_sig)
                if not is_sub: continue   # skip because it is guaranteed to be unproductive
                for u in self.rules[j].open_folds_by(defs.rules[i]):
                    # Experimental - Disallowing empty matches reduces many of
                    # the crummy fold proposals. This improves efficiency.
                    # However, it looks like this kind of fold is useful for the
                    # evenodd_list example so we shouldn't prune it - we should
                    # somehow give it low priority.
                    propose(u.close())
                    if u.unused: opened.append(u)

            for u in [m for s in partial for t in opened for m in s.merge(t)]:
                propose(u.close())
                if u.unused: opened.append(u)
            for u in opened: partial.add(u)

        return proposals

    def to_collection(self):
        "Convert this program into a (singleton) `ProgramCollection`."
        return ProgramCollection([self])

    def slash(self, x, *args, **kwargs):
        "Apply the speculation transformation"
        from dyna.transform.slash import Slash
        return Slash(self, x, *args, **kwargs)

    def lct(self, *args, **kwargs):
        "Apply the left-corner transformations"
        from dyna.transform.lct import LCT
        return LCT(self, *args, **kwargs)

    #___________________________________________________________________________
    # Measure-based transformation safety checks

    @cached_property
    def measure(self):
        "Build a measure-based safety checker from this program's transformation history."
        from dyna.transform.measure import make_smt_measure
        return make_smt_measure(self.root)

    @cached_property
    def safe_by_smt(self):
        "Check the measure-based safety condition"
        return self.measure(self).is_safe()

    @cached_property
    def unit_measure(self):
        "Concrete unit-measure safety checker (all rule measures = 1): fast on deep transform "
        "chains where the symbolic SMT measure blows up. Sound (a satisfying measure is a proof) "
        "but incomplete (may reject folds that need a non-uniform measure)."
        from dyna.transform.measure import make_smt_measure
        return make_smt_measure(self.root, symbolic=False)

    @cached_property
    def safe_by_unit(self):
        "Measure-safety under the concrete all-ones measure (fast; sound but incomplete)."
        return self.unit_measure(self).is_safe()

    def compute_measure(self, M):
        """Build this program's clause measure against the Measure context `M`.

        Base case: a program with no transformation history `M` can track. The
        measure's reference program gets its initial (fresh-variable) measure
        from `M.add_ref` (pre-cached, so it never reaches here); any other
        program is out of range and gets the all-zero, unsafe measure.
        Transform subclasses override this to derive a measure from their
        parents.
        """
        return M.zero_measure(self)

    #___________________________________________________________________________
    # Program specialization methods

    @instance_cache
    def prune_fast(self, **kwargs):
        "Program specialization: remove dead and useless rules with coarse-grained reachability analysis"
        from dyna.analyze.dead import prune_fast
        return prune_fast(self, **kwargs)

    @instance_cache
    def prune_very_fast(self):
        from dyna.analyze.dead import prune_very_fast
        return prune_very_fast(self)

    @instance_cache
    def prune_bottom_up(self, **kwargs):
        return self.prune(bottom_up_only=True, **kwargs)

    @instance_cache
    def prune(self, specialize=True, bottom_up_only=False, **kwargs):
        """
        Program specialization: remove dead and useless rules with fine-grained reachability analysis,
        and it will specialize rules (including splitting) when static variable assignments are known.
        """
        from dyna.analyze.dead import _prune_specialize, _prune_dead
        if bottom_up_only:
            s = self.type_analysis(input_type=self.inputs, rewrites='', use_insts=False, **kwargs)
        else:
            s = self.usefulness_analysis(**kwargs)
        if specialize:
            return _prune_specialize(self, s.chart)
        else:
            return _prune_dead(self, s.chart)

    # TODO: Should the default behavior for `abbreviate` be to abbreviate with
    # respect to the /useful/ items rather than the /possible/ items?
    def abbreviate(self, *, types=None, **kwargs):
        "Program specialization transformation that will split items based on inferred, disjoint simple types"
        from dyna.analyze.abbreviate import Abbreviate
        if types is None: types = self.type_analysis()
        #if types is None: types = self.usefulness_analysis()
        return Abbreviate(self, types, **kwargs)

    #___________________________________________________________________________
    # Program normalization

    def linearize(self, driver=None):
        """
        Split overlapping body subgoals into fresh copies so every rule is locally linear.
        Note: this should not be confused with the type of linearization done in Newton's
        algorithm or `solve_linear`.
        """
        tmps = OrderedSet()
        for i, s in enumerate(self):
            #print('rule', s)
            for j, x in enumerate(s.body):
                if driver is not None and not unifies(x, driver): continue
                if self.is_const(x): continue
                if self.is_builtin(x): continue
                for k in range(j+1, len(s.body)):
                    y = s.body[k]
                    if unifies(x, y):
                        tmps.add((i,k))

        if not tmps:
            return self

        new_rules = list(self)
        for i, k in tmps:
            r = new_rules[i]
            bs = list(r.body)
            # replace in body
            h = Term(self.gen_functor(), *r.body[k].args)
            bs[k] = h
            new_rules.append(fresh(Rule(h, r.body[k])))
            new_rules[-1].analyzer.linearized = True   # tag the rule's analyzer
            new_rules[i] = fresh(Rule(r.head, *bs))

        return TransformedProgram('linearize-rhs', self, new_rules)

    def normalize_unification2(self):
        """
        Normalize each rule so every body subgoal is either a flat predicate
        call (all args are Vars) or a shallow unification `V = T(V1, ..., Vn)`
        / `V = V'` / `V = constant`. Nested term structure in the head or body
        is lifted into fresh `=` constraints.

        The dual of this method (`snap_unifications`) resolves all
        unifications by inlining.

        Idempotent: calling on an already-normalized program is a no-op
        (modulo the transform-name wrapper). Body subgoals that are already
        in normal form are recognized and passed through unchanged, instead
        of getting re-wrapped with fresh-Var alias chains like
        `$Gen' = $Gen, $Gen = T`.

        >>> p = Program('goal(W) += foo(X), bar([X|Xs], W).')
        >>> n1 = p.normalize_unification2()
        >>> n2 = n1.normalize_unification2()
        >>> str(n1) == str(n2)
        True
        """

        # TODO: We currently have an issue with (S is X' + S') because it is a
        # nested term with outer functor `is`.
        #
        # TODO: If a variable appears twice as an argument to a subgoal, do we
        # need to create a tmp variable and add an equality check?  (this is how
        # we did things in the 2013 compiler's SSA normalization pass.)
        #
        # TODO: We could do another pass to split instances of a repeated
        # variables; the normal form should ensure that every variable is
        # 'assigned' to once (SSA).

        def normalize(x):

            result = []
            def f(x):
                "convert a structured term into a series of flat unifications"
                if isinstance(x, (list, tuple)): return [f(y) for y in x]
                elif isinstance(x, Var): return x
                elif isinstance(x, Term):
                    # replace structured argument with a fresh variable $X
                    # defined by a simple unification constraint (i.e., a
                    # unification constraint with at most one function symbol).
                    z = Var()   # new variable
                    result.append(Term('=', z, Term(x.fn, *f(x.args))))
                    return z
                else:
                    z = Var()   # new variable
                    result.append(Term('=', z, x))
                    return z

            f(x)
            return result

        def is_normal_form(y):
            """A body subgoal is in normal form if it is either a flat call
            `pred(V1, ..., Vn)` (all args are Vars) or a shallow unification
            `V = T(V1, ..., Vn)` / `V = V'` / `V = constant`."""
            if not isinstance(y, Term):
                return False
            if y.fn == '$not_matches': return True       # its first argument is a pattern, and not a value
            if y.fn == '=' and len(y.args) == 2:
                v, rhs = y.args
                if not isinstance(v, Var):
                    return False
                if isinstance(rhs, Var):
                    return True
                if isinstance(rhs, Term):
                    return all(isinstance(a, Var) for a in rhs.args)
                return True  # constant
            return all(isinstance(a, Var) for a in y.args)

        nrs = []
        for r in self:
            [*tmps, [_, _, h]] = normalize(r.head)
            ys = list(tmps)
            for y in r.body:
                if is_normal_form(y):
                    ys.append(y)
                else:
                    [*tmps, [_, _, yy]] = normalize(y)
                    ys.extend(tmps)
                    ys.append(yy)

            nrs.append(Rule(h, *ys))

        return TransformedProgram('normalize-unification', self, nrs)

    #___________________________________________________________________________
    # Analysis

    def type_analysis(self, input_type=None, rewrites='', **kwargs):
        from dyna.analyze import TypeAnalyzer
        if input_type is None: input_type = self.generic_input_type_bindings()
        return TypeAnalyzer(self, input_type, rewrites, **kwargs)

    def usefulness_analysis(self, *, input_type=None, output_type=None, use_insts=True, **kwargs):
        # we don't need to infer binding states in this analysis
        s = self._useful(output_type=output_type).type_analysis(input_type=input_type, use_insts=use_insts, **kwargs)
        # hack the chart to include items that are possible and useful -- i.e.,
        # derived items tagged as $both.
        s.chart = (Program('X += $useful(X).') + s.chart.spawn()).unfold(0,0,defs=s.chart)
        s.only_useful = True
        return s

    def _useful(self, output_type=None):
        "Define the set of useful items for this program given the `output_type`"
        if output_type is None: output_type = self.outputs
        if isinstance(output_type, str): output_type = Program(output_type)

        def u(x): return Term('$useful', x)

        new = []
        def add(*xs): new.append(Rule(*xs))

        # Note: keep the revised rules in their original order in the new
        # program.  All new rules for magic item will go after.
        for r in self:
            add(r.head, *r.body)

        for t in output_type:
            add(u(t.head), t.head, *t.body)    # possible outputs are useful

        for r in self:
            h = r.head; b = r.body
            for k in range(len(b)):
                if self.is_const(b[k]) or self.is_builtin(b[k]): continue
                add(u(b[k]), u(h), *b)

        return TransformedProgram('useful', self, new)

    def generic_input_type_bindings(self, generic='$bound'):
        if self.inputs is None: return self.spawn()
        return Program([
            Rule(t.head, *[Term(generic, v) for v in term_vars(t.head)])
            for t in self.inputs
        ], f'{generic}(_).')

#    def generic_input_type_any(self):
#        if self.inputs is None: return Program()
#        return self.inputs

    # TODO: rename?
    def show_analyzers(self):
        print('Analysis {')
        print(colors.yellow % f'  % degree={self.degree}')
        for i, r in enumerate(self):
            x = r.analyzer
            c = colors.orange if x.degree == self.degree else colors.dark.yellow
            E = {v: x.v2f[v] for v in x.can_elim}
            info = f'\t% degree={x.degree}'
            p = PrettyPrinter()
            if x.can_elim:
                can_elim = p(set(E))
                info = f'{info}, can_elim={can_elim}'
            print(f'  {i}:', p(x.rule), colors.render(c % info))
        print('}')
        return self

    #___________________________________________________________________________
    # Utilities for transformation sequences

    def transforms(self):
        x = self
        while isinstance(x, TransformedProgram):
            yield x
            x = x.parent
        yield x

    def show_transforms(self, show_program=False):
        print()
        print(colors.dark.yellow % '## Transforms')
        for x in reversed(list(self.lineage())):
            if isinstance(x, TransformedProgram):
                print(colors.render(colors.yellow % f'{x.name}'))
            else:
                print(colors.yellow % 'original')
            if show_program: print(x)

    def lineage(self):
        x = self
        while isinstance(x, TransformedProgram):
            yield x
            x = x.parent
        yield x

    #___________________________________________________________________________
    # Optimizers

    def optimizer(self, **kwargs):
        from dyna.search import AgendaBasedSearch
        return AgendaBasedSearch(self, **kwargs)

    def binarize(self):
        """
        McAllester (2002)'s rule binarization transformation (uses left-to-right
        binarization).  For better results, run optimizing binarization.
        """
        q = self
        i = 0
        while i < len(q):
            r = q.rules[i]
            K = len(r.body)
            if K > 2: q = q.hook(i, range(1,K))   # takes the first two subgoals arbitrarily
            i += 1
        return q

    def search_graph(
            self,
            max_depth = 10000,
            TRANSFORMS = ('fold*', 'unfold', 'elim'),
            graph = 2,
            cost = degrees,
            tidy = True,
    ):
        from dyna.search import Graph1, Graph2

        if graph == 1:
            return Graph1(
                src = self,
                max_depth = max_depth,
                TRANSFORMS = TRANSFORMS,
                cost = cost,
                tidy = tidy,
            )

        else:
            return Graph2(
                src = self,
                max_depth = max_depth,
                TRANSFORMS = TRANSFORMS,
                cost = cost,
                tidy = tidy,
            )

    def beam(
            self,
            reps,
            beam_size,
            checkpoint = None,
            max_depth = 10000,
            TRANSFORMS = ('fold*', 'unfold', 'elim'),
            graph = 2,
            cost = degrees,
            tidy = True,
            **kwargs,
    ):
        from dyna.search import BeamSearch
        return BeamSearch(
            G = self.search_graph(
                graph = graph,
                max_depth = max_depth,
                TRANSFORMS = TRANSFORMS,
                tidy = tidy,
                cost = cost,
            ),
            program = self,
            reps = reps,
            beam_size = beam_size,
            checkpoint = checkpoint,
            **kwargs,
        )

#    def mcts(self, reps, checkpoint = None, max_depth = 10000, TRANSFORMS = ('fold*', 'unfold', 'elim'),
#             graph = 2, tidy = True, cost = degrees, **kwargs):
#        from dyna.search import MCTS
#        return MCTS(
#            G = self.search_graph(
#                graph = graph,
#                max_depth = max_depth,
#                TRANSFORMS = TRANSFORMS,
#                cost = cost,
#                tidy = tidy,
#            ),
#            program = self,
#            reps = reps,
#            checkpoint = checkpoint,
#            **kwargs,
#        )

    # XXX: this method has a subtle bug: in order to have a coherent bijection, we
    # require a canonical path between derivations - we cannot mix and match which
    # derivations are mapping on a call-by-call basis!  This should be an easy fix.
    def Transform(self, d, target):
        """
        Derivation mapping. This method will compose derivation mappings in a
        network of strongly equivalent programs
        """

        if isinstance(d, (tuple, list)):
            return d.__class__([self.Transform(y, target) for y in d])

        if derivations.Derivation.base(d): return d
        source = d.p

        assert target.root == source.root

        # We can find a path for source to target by going through their common root node
        # (which exists by assumption).
        if target not in set(source.transforms()) and source not in set(target.transforms()):
            return source.root.Transform(source.Transform(d, source.root), target)

        if source is target:   # exactly the same program
            return d

        elif source == target:  # an equal, but not exact, match (allows superfical differences)

            # simple transform: renames the rules according to the alignment between
            # source and target.
            alignment = dict(source.align(target))
            return target.d(alignment[d.i])(
                d.head,
                *[source.Transform(y, target) for y in d.body]
            )

        elif source in set(target.transforms()):
            if source == target.parent:
                return target.transform(d)
            else:
                return target.parent.Transform(source.Transform(d, target.parent), target)

        else:
            if source.parent == target:
                return source.untransform(d)
            else:
                return source.parent.Transform(source.Transform(d, source.parent), target)


class TransformedProgram(Program):
    def __init__(self, name, parent, program, semiring=None):
        self.name = name
        self.parent = parent
        super().__init__(
            program,
            inputs = parent.inputs,
            outputs = parent.outputs,
            semiring = parent.semiring if semiring is None else semiring,
            has_builtins = parent.has_builtins,
        )
        self.root = parent.root
        self.tolerance = parent.tolerance
        for r in self.rules:
            assert is_tidy(r), f'redundant `$dom` in `{r}` (see `dyna/dom.py`)'

    def compute_measure(self, M):
        # The `fresh`-rename wrapper preserves each rule's measure; delegate to
        # the parent (this is a bare TransformedProgram, not a dedicated class).
        if self.name == 'fresh':  # pragma: no cover
            return M(self.parent)
        # An unknown transform with no measure of its own: treat as unsafe so
        # search/filter pipelines reject it rather than trust an unverified
        # rewrite. Give the transform a `compute_measure(self, M)` to fix this.
        import warnings
        warnings.warn(
            f'No measure for transformation of type {type(self).__name__}; '
            f'treating as unsafe. Give it a `compute_measure(self, M)` method.'
        )
        return M.zero_measure(self)


# TODO: add a check for overlap -- if we add a new rule it needs a distinct name
# space (i.e., a sufficient "fresh" name) or else we run the risk of this
# transformation not being semantics-preserving.  It is more nuanced than this,
# as this has to be the case for *all* programs in a provenance tree.  Note that
# Tim's thesis makes the simplifying assumption that all definitions appear in
# the original program so all transformed programs inherit from it.  We may also
# need to assume that unfold/fold by `defs` need to have related transformation
# histories they can't be unrelated programs as they should have incompatible
# measure (need to check if the measure safety system actually gets that
# right!).
#
class Define(TransformedProgram):
    "Definition introduction transform"
    def __init__(self, parent, defs):
        self._old_ix = range(len(parent))
        self._new_ix = range(len(parent), len(parent) + len(defs))
        self.defs = defs
        super().__init__(f'define({defs})', parent, list(parent) + list(defs))

    def compute_measure(self, M):
        "Fold-unfold safety measure: inherit parent rule measures, give each new rule a fresh var. `M` is the Measure context."
        n = len(self.defs)
        assert len(self.rules[-n:]) == n
        m_parent = M(self.parent)
        safety = list(m_parent._safe)   # copy, because we will append
        m_new = [None] * len(self)
        for i in self._old_ix:
            m_new[i] = m_parent.m[i]   # copy
        for i in self._new_ix:
            x, x_s = M.new_var()
            safety.extend(x_s)
            m_new[i] = M.Interval(x, x)
        return M.safety(m_new, self, safety)


# TODO: move to transform submodule
class ConstantFolded(TransformedProgram):
    """Output of `Program.constant_folding`. Folds per-rule constants,
    drops rules whose constant body folds to zero, and merges rules
    that share a canonical (head, symbolic-body) skeleton — the
    constant coefficients of mergeable rules are accumulated via the
    semiring `+`.

    The skeleton-based merge generalizes the original "single-constant
    body" vertical-fold: rules like

        a(X,Y) += 1.0  * (X<Y).
        a(X,Y) += 0.5  * (X<Y).
        a(X,Y) += 0.25 * (X<Y).

    all share the canonical skeleton `(a(X,Y), [(X<Y)])` and merge
    into a single rules:

        a(X,Y) += 1.75 * (X<Y).

    Cached attributes:

    - `chart`: `{canonical_head: value}` for rules whose folded body is
      a single semiring constant (skeleton has empty symbolic part).
    - `merged`: `{skeleton_key: (head, xs, value)}` for rules with
      a symbolic body — `value` is the accumulated coefficient,
      `xs` the (representative) symbolic subgoals.
    - `symbolic`: list of merged rules emitted from `merged`. Kept
      under the historical name so `Program.metric` can read it.
    """
    def __init__(self, parent):
        sr = parent.Semiring
        # First pass: per-rule fold; drops zero-folded rules.
        intermediate = []
        for r in parent:
            r = parent.constant_folding_rhs(r)
            if r is not None:
                intermediate.append(r)
        # Second pass: bucket rules by canonical (head, symbolic-body)
        # skeleton, accumulating the constant coefficient. Pure-chart
        # rules (empty symbolic) and rules with mergeable symbolic
        # bodies (e.g. `a(X,Y) += c1 * b(X,Y)` and `a(X,Y) += c2 *
        # b(X,Y)` collapsing to `a(X,Y) += (c1+c2) * b(X,Y)`) share
        # this code path.
        #
        # Body subgoals are sorted into a canonical order before the
        # skeleton key is built so that rules differing only in
        # multiplicative reordering (`*` is commutative) merge.
        #
        # Some Term subclasses (e.g. `Derivation`) have non-variadic
        # `__init__`s and don't survive `canonicalize` — those rules
        # fall back to "skeleton key is the rule itself", which keeps
        # them un-merged but doesn't crash.
        merged = {}
        for r in intermediate:
            C, xs = self._split_const_and_symbolic(parent, r)
            # Bucket key uses xs in canonical order (so commutative `*`
            # reorderings merge), but the emitted rule keeps the
            # first-seen rule's xs order — downstream code (e.g.
            # `Program.unfold(rule_i, subgoal_j)`) refers to subgoals
            # by position and would be sensitive to a reorder here.
            xs_sorted = sorted(xs, key=_subgoal_sort_key)
            key = canonicalize(Term('$skel', r.head, *xs_sorted))
            if key in merged:
                head_, xs_, total = merged[key]
                merged[key] = (head_, xs_, total + C)
            else:
                merged[key] = (r.head, xs, C)
        # Emit one rule per merged bucket. Drop the explicit C when
        # it's the multiplicative identity (the same convention as
        # `constant_folding_rhs`).
        chart = sr.chart()
        symbolic = []
        for head, xs, total in merged.values():
            if not xs:
                chart[canonicalize(head)] += total
            elif total == sr.one:
                symbolic.append(Rule(head, *xs))
            else:
                symbolic.append(Rule(head, total, *xs))
        self.chart = chart
        self.merged = merged
        self.symbolic = symbolic
        rules = list(symbolic) + [Rule(x, C) for x, C in chart.items()]
        super().__init__('constant_folding', parent, rules)

    @staticmethod
    def _split_const_and_symbolic(parent, r):
        """Return `(C, xs)` where `C` is the constant coefficient of
        `r` (defaulting to `Semiring.one`) and `xs` is the list of
        non-constant body subgoals. After `constant_folding_rhs`, a
        rule's body is either `[*xs]` (no explicit constant, C=1) or
        `[C, *xs]` (constant in body[0]).
        """
        if r.body and parent.is_const(r.body[0]):
            return to_value(r.body[0], parent.Semiring, r.head), list(r.body[1:])
        return parent.Semiring.one, list(r.body)


from dyna.programs import ProgramCollection
from dyna import derivations
