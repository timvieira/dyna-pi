"""
A rule is a sum over its variables.  This module makes sure that a step cannot lose one.

    goal += f(A,B).
    f(X,X) += w(1).

Unfolding `f(A,B)` leaves `goal += w(1)`, but there was one such contribution for *every* value of X.
`$dom(X)` is the relation that is one for every value.  It stands in the rule for a variable that is
summed over and mentioned nowhere else:

    goal += w(1) * $dom(X).

`sum_over` is the only place that writes it.  Every step that builds a rule out of others passes the
variables that it started from.  See `docs/dom.md` for the proof that this is correct.
"""
from dyna.term import Term, Product, snap, term_vars

DOM = '$dom'


def is_dom(x):
    x = snap(x)
    return isinstance(x, Term) and x.fn == DOM and x.arity == 1


def sum_over(variables, head, *body):
    """The rule `head += body`, summed over `variables` as well as over its own.

    `variables` can be any terms; what counts are the variables in them, after bindings."""
    from dyna.rule import Rule
    lost = term_vars(variables) - term_vars([head, *body])
    return Rule(head, *body, *(Term(DOM, x) for x in lost))


def without_redundant_dom(head, body):
    """The same factors, with one `$dom(X)` for each variable that nothing else mentions.

    `$dom` is one for every value, so all that it says is which variables there are:

        $dom(X) * f(X)  =  f(X)       $dom(X) * $dom(X)  =  $dom(X)       $dom(g(X,Y))  =  $dom(X) * $dom(Y)
    """
    if not any(map(is_dom, body)): return Product(body)
    rest = [b for b in body if not is_dom(b)]
    return Product(sum_over([b for b in body if is_dom(b)], head, *rest).body)


def evaluate_dom(r, semiring):
    """The rule `r` without `$dom`: the sum of one over all the values of a variable is infinity.

    Some semirings have no such sum, and `multiple` does not end.  Ask only if it is needed."""
    from dyna.rule import Rule
    factors = without_redundant_dom(r.head, r.body)
    rest = [b for b in factors if not is_dom(b)]
    return Rule(r.head, *rest, *([semiring.multiple(float('inf'))] if len(rest) < len(factors) else []))
