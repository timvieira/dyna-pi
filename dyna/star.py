"""The star of an item.  `x^*` is short for a new item with two rules:

    goal += (2*f(1) + 3)^* * g.      =>      goal += s * g.     s.     s += 2 * f(1) * s.     s += 3 * s.

`expand_stars` does this when a program is read, and `fold_stars` undoes it when one is printed.  Everything in between
sees only rules.  The expression has no variables: with one, it is not clear whether the sum over its values
is inside the star or outside.  The star of a constant is a constant, and needs no rules."""
from collections import Counter

from semirings import Free
from semirings.polynomial import Generator, Star

from dyna.exceptions import DynaParserException
from dyna.rule import Rule
from dyna.syntax import constant, count
from dyna.term import Term, gen_functor, snap, term_vars

PREFIX = '$star'


def expand_stars(rules):
    "Replace each factor `x^*` of a body by a new item, and add its rules."
    if not any(_is_star(b) for r in rules for b in r.body): return rules
    taken = {x.fn for r in rules for x in r if isinstance(x, Term)}
    out = []

    def body(xs): return [y for x in xs for y in (star(snap(x).args[0]) if _is_star(x) else [x])]

    def star(x):
        c = constant(Term('^*', x))
        if c is not None: return [c]
        if term_vars(x):
            raise DynaParserException(f'the star of `{x}` is not clear, since it has a variable.  Write it as rules: `s.  s += x * s.`')
        f = gen_functor(PREFIX)
        while f in taken: f = gen_functor(PREFIX)
        s = Term(f)
        out.append(Rule(s))
        out.extend(Rule(s, *body(ys), s) for ys in _products(x))
        return [s]

    return [Rule(r.head, *body(r.body)) if any(map(_is_star, r.body)) else r for r in rules] + out


def _is_star(x):
    x = snap(x)
    return isinstance(x, Term) and x.fn == '^*' and len(x.args) == 1


def _products(x):
    "The expression `x` multiplied out: a list of products, each a list of factors."
    c = constant(x)
    if c is not None: return [[c]]
    if x.fn == '+' and x.arity == 2:
        return _products(x.args[0]) + _products(x.args[1])
    if x.fn == '*' and x.arity == 2:
        return [ys + zs for ys in _products(x.args[0]) for zs in _products(x.args[1])]
    if x.fn == '#' and x.arity == 2:
        n = count(x.args[0])
        if n is None: raise DynaParserException(f'the left side of `#` has to be a count, in `{x}`')
        return [[Free.multiple(n), *ys] for ys in _products(x.args[1])]
    return [[x]]


def fold_stars(p):
    "The rules of `p`, with `x^*` for each item that `expand_stars` could have made, if it is used once.  Only for printing."
    rules = list(p)
    named = [r.head.fn for r in rules if _is_star_item(r.head)]
    if not named: return rules
    declared = {r.head.fn for q in (p.inputs, p.outputs) if q is not None for r in q if isinstance(r.head, Term)}
    uses = Counter(b.fn for r in rules for b in r.body if _is_star_item(b) and b != r.head)
    parts = {}                 # item -> what is under the star, as a list of products
    for f in dict.fromkeys(named):
        own = [r for r in rules if isinstance(r.head, Term) and r.head.fn == f]
        s = own[0].head
        loops = [r.body[:-1] for r in own if r.body]
        if (uses[f] == 1 and f not in declared and len(loops) == len(own) - 1 > 0
            and all(r.body[-1] == s for r in own if r.body) and all(loops)
            and s not in [b for xs in loops for b in xs] and not term_vars([b for xs in loops for b in xs])):
            parts[f] = loops

    # If a star is below itself, it is no star.  Each is used once, so following the uses up finds that.
    user = {b.fn: r.head.fn for r in rules if _is_star_item(r.head) for b in r.body if _is_star_item(b) and b != r.head}
    def cyclic(f):
        g = user.get(f)
        for _ in parts:
            if g == f: return True
            g = user.get(g)
        return False
    for f in [f for f in parts if cyclic(f)]: del parts[f]

    def show(b):
        b = snap(b)
        return Term('^*', _join('+', [_join('*', [_expression(show(y)) for y in xs]) for xs in parts[b.fn]])) \
            if _is_star_item(b) and b.fn in parts else b
    return [Rule(r.head, *map(show, r.body)) for r in rules if not (_is_star_item(r.head) and r.head.fn in parts)]


def _is_star_item(x):
    x = snap(x)
    return isinstance(x, Term) and not x.args and isinstance(x.fn, str) and x.fn.startswith(PREFIX)


def _join(op, xs):
    out = xs[0]
    for x in xs[1:]: out = Term(op, out, x)
    return out


def _expression(x):
    "A constant as a term, which the printer knows how to put in parentheses."
    if not isinstance(x, Free): return x
    def factor(y): return y.x if isinstance(y, Generator) else Term('^*', _expression(y.x)) if isinstance(y, Star) else _expression(y.x)
    def product(m, c):
        out = _join('*', [factor(y) for y in m]) if m else Term('()')
        return out if c == 1 else Term('#', c, out)
    return _join('+', [product(m, c) for m, c in x.terms.items()]) if x.terms else Term('#', 0, Term('()'))
