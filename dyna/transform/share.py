"""Name the parts that the constants of a program have in common."""
from collections import Counter
from itertools import count

from semirings import Free
from semirings.polynomial import Generator, Star

from dyna import Rule, Term, TransformedProgram, snap
from dyna.star import PREFIX
from dyna.term import gen_functor


class ShareConstants(TransformedProgram):
    """The same program, with a rule of its own for each part that its constants use more than once.

        x += (2 + 3)*(2 + 3)*4.     =>     x += c1*c1*4.   c1 += 2.   c1 += 3.

    This is "define", for constants.  A solution can use the same part many times, inside others that also occur many
    times.  Written out, it can then be exponentially longer than this.

    A star that has a named part in it is no constant any more.  It becomes recursive rules, which print as `(c1)^*`."""

    def __init__(self, p):
        assert p.semiring is Free, 'only the free semiring keeps the parts of a value'
        def values(r): return [snap(b) for b in r.body if p.is_const(b)]

        # Parts come before what they are a part of.
        parts = {}; uses = Counter()
        for r in p:
            for v in values(r):
                for x in v.factors(): parts[x] = True
        for v in [*(v for r in p for v in values(r)), *(x.x for x in parts)]:
            uses.update(x for m in v.terms for x in m if not isinstance(x, Generator))

        name = {}
        fresh_names = (f for f in map('c{}'.format, count(1)) if f not in p.syms)
        def has_names(v): return any(x in name for m in v.terms for x in m)
        for x in parts:
            if uses[x] > 1 or has_names(x.x): name[x] = Term(next(fresh_names))

        def product(m, c):
            "The factors of one product.  Neighbors without a name stay one constant."
            out = [Free({(): c})] if c != 1 else []
            for x in m:
                if x in name: out.append(name[x])
                elif out and isinstance(out[-1], Free): out[-1] = out[-1] * Free({(x,): 1})
                else: out.append(Free({(x,): 1}))
            return out

        def bodies(v):
            return [product(m, c) for m, c in v.terms.items()] if has_names(v) else [[v]]

        rules = []
        for r in p:
            done = [[]]
            for b in r.body:
                new = bodies(snap(b)) if p.is_const(b) else [[b]]
                done = [xs + ys for xs in done for ys in new]
            rules.extend(r.derive(r.head, *xs) for xs in done)
        for x, s in name.items():
            if isinstance(x, Star) and has_names(x.x):
                t = Term(gen_functor(PREFIX))            # so it prints as `s += (...)^*`, see `dyna/star.py`
                rules += [Rule(s, t), Rule(t), *(Rule(t, *ys, t) for ys in bodies(x.x))]
            elif isinstance(x, Star):
                rules.append(Rule(s, Free({(x,): 1})))
            else:
                rules.extend(Rule(s, *ys) for ys in bodies(x.x))
        super().__init__('share-constants', p, rules)
