"""
A rule is a sum over its variables.  This module makes sure that a step cannot lose one.

    goal += f(A,B).
    f(X,X) += w(1).

Unfolding `f(A,B)` leaves `goal += w(1)`, but there was one such contribution for *every* value of X.
`$dom(X)` is the relation that is one for every value.  It stands in the rule for a variable that is
summed over and mentioned nowhere else:

    goal += w(1) * $dom(X).

`sum_over` is the only place that writes it.  Steps that build a rule out of others use `Rule.derive`,
which passes the variables that they started from.  See `docs/dom.md` for the proof that this is correct.
"""
from dyna.term import Term, snap, term_vars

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


def tidy_dom(r):
    """The rule `r` with one `$dom(X)` for each variable that nothing else mentions, and no others.

    `$dom` is one for every value, so all that it says is which variables there are:

        $dom(X) * f(X)  =  f(X)       $dom(X) * $dom(X)  =  $dom(X)       $dom(g(X,Y))  =  $dom(X) * $dom(Y)

    Only the parser needs this.  What `sum_over` writes is tidy, and every step keeps it so."""
    if not any(map(is_dom, r.body)): return r
    return sum_over([b for b in r.body if is_dom(b)], r.head, *(b for b in r.body if not is_dom(b)))


def is_tidy(r):
    return len(tidy_dom(r).body) == len(r.body)


def evaluate_dom(r, semiring):
    """The rule `r` without `$dom`: the sum of one over all the values of a variable is infinity.

    Some semirings have no such sum, and `multiple` does not end.  Ask only if it is needed."""
    from dyna.rule import Rule
    rest = [b for b in r.body if not is_dom(b)]
    lost = term_vars(r.body) - term_vars([r.head, *rest])
    return Rule(r.head, *rest, *([semiring.multiple(float('inf'))] if lost else []))
