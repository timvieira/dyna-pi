"""
Generic term representation
"""

from contextlib import contextmanager
from dyna.util import OrderedSet


OCCURS_CHECK_ENABLED = True

# we use Ellipsis as a sentinel value since None is a valid value in our Term
# universe.
null_ptr = Ellipsis
#cdef null_ptr = object()    # this does not work with deepcopy or pickle
#cdef class null_ptr: pass    # this version does work with deepcopy and pickle


def gen_functor(prefix='$gen'):
    "Generate a fresh, globally unique functor name (e.g. `$gen1`)."
    gen_functor.i += 1
    return f'{prefix}{gen_functor.i}'
gen_functor.i = 0


def gen_functor_reset():
    "Reset the `gen_functor` counter (mainly to make tests deterministic)."
    gen_functor.i = 0
gen_functor.reset = gen_functor_reset


def gen():
    "Generate a new identifier"
    gen.i += 1
    return f'$Gen{gen.i}'
gen.i = 0


def gen_reset():
    "Reset the `gen` counter (mainly to make tests deterministic)."
    gen.i = 0
gen.reset = gen_reset


def join_f(f, *xs):
    """Take the product of the streams produced by `f(x)` over each `x` in `xs`.

    Yields one `Product` per combination of results -- the `*` it uses is the
    same shared-variable equijoin as `Join`.  An empty `xs` yields the unit
    `Product()`.
    """
    if len(xs) == 0:
        yield Product()
    else:
        for d1 in f(xs[0]):
            for d2 in join_f(f, *xs[1:]):
                yield d1 * d2

#def join(f, xs):
#    assert isinstance(xs, tuple), xs
#    if len(xs) == 0: yield ()
#    else:
#        for d1 in f(xs[0]):
#            for d2 in join(f, xs[1:]):
#                yield (d1, *d2)

#def joinv(f, xs, one):
#    assert isinstance(xs, tuple), xs
#    if len(xs) == 0: yield one
#    else:
#        for d1 in f(xs[0]):
#            for d2 in joinv(f, xs[1:], one):
#                yield d1 * d2

#def explicit_sips(f, x, subst0):     # assumes the function f returns a stream of pairs
#    assert isinstance(x, tuple), x
#    if len(x) == 0:
#        yield (), subst0
#    else:
#        # sideways information passing
#        for V1, subst1 in f(x[0], subst0.copy()):
#            for V2, subst2 in explicit_sips(f, x[1:], subst1.copy()):
#                yield (V1, *V2), subst2


def flatten(x):
    "Flatten the nested conjunctions."
    yield from flatten_op(x, ',')


def flatten_op(x, op):
    "Flatten the nested conjunctions."
    x = snap(x)
    if isinstance(x, Term) and x.fn == op:
        for y in x.args:
            yield from flatten_op(y, op)
    else:
        yield x


class Var:
    """Runtime variable

    A `Var` is a mutable binding cell (union-find style).  It starts out
    unbound (`value is null_ptr`); unification destructively binds it by
    setting `.value`.  Use `is_bound()` to test and `snap(x)` to dereference
    through any chain of bindings to the underlying value (or terminal var).

    Note that the name of the variable is optional and purely cosmetic.  All
    `Var()` instances are fresh, even if they have the same `name` field.

    Caveat: a `Var`'s hash and equality change when it becomes bound.  While
    unbound it uses object identity (`object.__hash__`, `x is y`); once bound
    it delegates to its value (`hash(self.value)`, `snap`-then-compare).  So do
    not place an unbound `Var` in a `set`/`dict` and then bind it -- doing so
    corrupts the container.

    """

    __slots__ = ('name', 'value')

    def __init__(self, name=None):
        assert isinstance(name, str) or name is None
        # the name is optional; only used for pretty-printing
        self.name = name if name is not None else gen()
        self.value = null_ptr

    # experimental
    def __mul__(self, y):
        if not isinstance(y, tuple): y = (y,)
        return Product((self, *y))

    def __rmul__(self, y):
        if not isinstance(y, tuple): y = (y,)
        return Product((*y, self))

    def occurs_check(self, x):
        """
        Return true if variable var occurs anywhere in x
        (or in subst(s, x), if s has a binding for x).
        """
        if OCCURS_CHECK_ENABLED:
            if self is x:
                return True
            elif isinstance(x, Var) and x.is_bound():
                return self.occurs_check(x.value)
            elif isinstance(x, (Term, list, tuple)):
                for e in x:
                    if self.occurs_check(e):
                        return True
                return False
        else:
            return False   # unsafe, but should be significantly faster

    def __repr__(self, **kwargs):
        return pp(self, **kwargs)

    def is_bound(self):
        return self.value is not null_ptr

    def __hash__(self):
        if self.is_bound():
            return hash(self.value)
        else:
            return object.__hash__(self)

    def __eq__(self, other):
        x = snap(self)
        y = snap(other)
        xv = isinstance(x, Var)
        yv = isinstance(y, Var)
        if not xv and not yv:
            return x == y      # two values
        else:
            return x is y      # one or more variables

    def __lt__(self, other):
        return lt(self, other)


class Product(tuple):
    """An ordered, multiplicative collection of factors (e.g., the subgoals on
    the right-hand side of a rule).

    """

    def __mul__(self, other):
        if not isinstance(other, tuple): other = (other,)
        return Product((*self, *other))

    def __rmul__(self, other):
        if not isinstance(other, tuple): other = (other,)
        return Product((*other, *self))

    def __getitem__(self, xs):
        if isinstance(xs, (tuple, dict, list)):
            return Product([super(Product, self).__getitem__(x) for x in xs])
        if isinstance(xs, slice):
            return Product(super(Product, self).__getitem__(xs))
        return super(Product, self).__getitem__(xs)

    def __repr__(self, **kwargs):
        return pp(self, **kwargs)

    def snap_unifications(self):
        if len(self) == 0:
            yield Product()
            return
        x0 = self[0]
        # pylint: disable=no-member  # Product.__getitem__ union defeats isinstance narrowing
        if isinstance(x0, Term) and x0.fn == '=':
            [_,a,b] = x0
            for _ in unify(a,b):
                yield from self[1:].snap_unifications()
        else:
            for ys in self[1:].snap_unifications():
                yield x0 * ys

    def covers(self, ys, s=Ellipsis):
        """
        Lazily enumerate matches from subgoal list `xs` to subgoal list `ys`.
        Each iterate is a tuple (substitution map, index-index alignment, coverage set).

        Substitutions maps θ and alignment are such that

            θ(xs[i]) == ys[j]   for all j,i in alignment.items()
            alignment is a one-to-one function from indices of xs to the indices of ys.

        """
        assert isinstance(self, Product) and isinstance(ys, Product)
        if s is Ellipsis: s = Subst()
        yield from self._covers(ys, i=0, js=set(range(len(ys))), s=s)

    def _covers(
            self, y,
            i: 'cursor into x',
            js: 'available indices in y',
            s: 'current substitution map',
    ):

        if s is FAIL: return FAIL

        if i == len(self):
            yield (s, {}, sorted(js))
            return

        if len(self) - i > len(js): return

        # XXX: Below are some heuristics to short-circuit backtracking sooner.
#        if USE_HEURISTIC:
#            try:
#                xx = Counter([(X.fn, X.arity) for X in x[i:]])
#                yy = Counter([(y[j].fn, y[k].arity) for j in js])
#                for a in xx:
#                    if xx[a] > yy[a]:  # if we don't have enough `a`s in y to cover x, quit now.
#                        #STOP += 1
#                        return
#            except AttributeError:  # had a variable
#                pass

        for j in js:
            for (S, A, R) in self._covers(y, i+1, js - {j}, s.copy().cover(self[i], y[j])):
                yield (S, {**A, j: i}, R)

    # Note: this method is many used to test equality, but subsumption.  For subsumption use covers.
    def match_comm(self, other, i=0, js=None, s=Ellipsis):
        if js is None: js = frozenset(range(len(other)))
        if s is Ellipsis: s = Subst()
        assert (isinstance(other, (tuple, Product)) and isinstance(i, int)
                and isinstance(js, frozenset) and isinstance(s, Subst))
        yield from self._match_comm(ys=other, todo=range(i, len(self)), js=js, s=s)

    def _match_comm(
        self, ys,
        todo: 'indices in x that are left',
        js: 'available indices in y',
        s: 'current substitution map',
    ):
        # The subgoal with the fewest candidates goes first.  From left to right,
        # n subgoals that look alike could take n! attempts.
        if s == FAIL or len(todo) != len(js): return
        if not todo:
            yield s
            return
        best = None
        for i in todo:
            found = [(j, t) for j in sorted(js) if (t := s.copy().cover(self[i], ys[j])) != FAIL]
            if best is None or len(found) < len(best[1]): best = (i, found)
            if len(found) <= 1: break
        i, found = best
        todo = [k for k in todo if k != i]
        for j, t in found:
            yield from self._match_comm(ys, todo, js - {j}, t)

#    def subproduct(self, ys):
#        "enumerate continguous subproducts of `self` (for non-commutative semirings)."
#        xs = self
#        N = len(xs)
#        M = len(ys)
#        for j in range(M - N + 1):
#            s = Subst()
#            fail = False
#            for i in range(N):
#                if s.cover(xs[i], ys[j+i]) is None:
#                    fail = True
#                    break
#            if not fail:
#                yield s, j


class Term:
    """A functor (`fn`) applied to arguments (`args`); `arity` is `len(args)`.

    Arguments may be constants, nested `Term`s, or `Var`s, so a term with
    unbound variables stands for the whole set of its ground instances.
    `unify(x, y)` makes two terms equal by binding their variables (see `Var`);
    `Subst`/`sub` apply a substitution non-destructively, and `fresh` renames a
    term's variables apart so it can be reused without aliasing.

    """

    def __init__(self, *fargs):
        self.fargs = fargs

    # experimental
    def __mul__(self, y):
        if not isinstance(y, tuple): y = (y,)
        return Product((self, *y))
    def __rmul__(self, y):
        if not isinstance(y, tuple): y = (y,)
        return Product((*y, self))
#    def __mul__(self, y):  return Term('*', self, y)
#    def __rmul__(self, y): return Term('*', y, self)
#    def __add__(self, y):  return Sum(self, y)
#    def __radd__(self, y): return Sum(y, self)

    def fresh(self, m):
        y = self.__class__(*[m(a) for a in self.fargs])
        if hasattr(self, 'i'): y.i = self.i    # annoying bookkeeping
        return y

    def sub(self, s):
        y = self.__class__(*s(self.fargs))
        if hasattr(self, 'i'): y.i = self.i    # annoying bookkeeping
        return y

    @property
    def signature(self):
        return (self.fn, self.arity)

    @property
    def fn(self):
        return snap(self.fargs[0])

    @property
    def args(self):
        return self.fargs[1:]

    @property
    def arity(self):
        return len(self)-1

    def __len__(self):
        return len(self.fargs)

    def __repr__(self, **kwargs):
        return pp(self, **kwargs)

    def __iter__(self):
        return iter(self.fargs)

    def __hash__(self):
        return hash(self.fargs)

    def __eq__(self, other):
        other = snap(other)
        return self is other or isinstance(other, Term) and self.fargs == other.fargs

    def __lt__(self, other):
        return lt(self, other)


#_______________________________________________________________________________
# Unification

def unify(x, y):
    """Attempt to unify `x` with `y`: yields once if they unify, with their variables bound.

    No matter what (e.g., an exception) we revert the bindings afterwards.  If this iterator gets
    garbage collected (because there are no references to it) the finally block will run, too."""
    trail = []
    try:
        if bind(x, y, trail): yield
    finally:
        undo(trail)


def unifyN(xs, ys):
    "Attempt to unify two sequences, `xs` and `ys`, assumed to have equal length."
    assert len(xs) == len(ys)
    yield from unify(tuple(xs), tuple(ys))


def undo(trail):
    "Take back the bindings of the variables in `trail`."
    while trail:
        trail[-1].value = null_ptr
        trail.pop()


def bind(x, y, trail):
    """Bind variables such that `x` and `y` are equal.  Returns false if that is impossible.

    The variables that got a value are added to `trail`, also if it fails.  It is the caller's job
    to call `undo(trail)`.  Use `unify` unless speed matters."""
    x = snap(x)
    y = snap(y)
    if x is y: return True

    if isinstance(x, Var) or isinstance(y, Var):
        if not isinstance(x, Var): x, y = y, x
        if x.occurs_check(y): return False
        trail.append(x)       # first, in case that a timeout interrupts us here
        x.value = y
        return True

    if isinstance(x, Term): x = x.fargs
    if isinstance(y, Term): y = y.fargs
    if isinstance(x, (list, tuple)) or isinstance(y, (list, tuple)):
        if not (isinstance(x, (list, tuple)) and isinstance(y, (list, tuple))) or len(x) != len(y): return False
        for a, b in zip(x, y):
            if a is not b and not bind(a, b, trail): return False
        return True

    return x == y


def match_ground(x, y, trail):
    "The same as `bind(x, y, trail)`, but faster.  `y` may not have any variables, not even bound ones."
    while isinstance(x, Var):
        if x.value is null_ptr:
            trail.append(x)
            x.value = y
            return True
        x = x.value

    if isinstance(x, Term) and isinstance(y, Term):
        xs, ys = x.fargs, y.fargs
        if len(xs) != len(ys): return False
        for a, b in zip(xs, ys):
            if a is not b and not match_ground(a, b, trail): return False
        return True

    return bind(x, y, trail)


#______________________________________________________________________________
# Unification algorithms 2.0 -- getting rid of annoying side-effects.
#
# Implementation based on
# https://github.com/aimacode/aima-python/blob/master/logic.py

# TODO: we could have a special nonspecializing substitution class that give a
# unification failure sooner and uses more bookkeeping for faster detection
class Subst(dict):
    """A substitution: a mapping from variables to terms.

    This is the side-effect-free alternative to in-place unification: rather
    than binding `Var`s destructively (via `Var.value`) and undoing them on
    backtracking the way `unify` does, a `Subst` represents bindings explicitly
    and applies them non-destructively -- calling `s(x)` rewrites `x`,
    resolving chains of bindings.  `mgu(x, y)` extends the substitution to a
    most-general unifier (or `FAIL`), while `cover(x, y)` extends it
    one-directionally so that `s(x) == y` (matching/subsumption, leaving `y`
    untouched).

    """

    def __call__(self, x):
        if x in self:
            return self(self[x])
        elif isinstance(x, Var):  # var is not in s.
            return x
        elif isinstance(x, Term):
            return x.sub(self)
        elif isinstance(x, tuple):
            return tuple([self(arg) for arg in x])
        else:
            #assert isinstance(x, (int, float, str)), x
            return x

    #def apply_once(self, x):
    #    if x in self:
    #        return self[x]
    #    elif isinstance(x, Var):  # var is not in s.
    #        return x
    #    elif isinstance(x, Term):
    #        return Term(x.fn, *self.apply_once(x.args))
    #    elif isinstance(x, tuple):
    #        return tuple([self.apply_once(arg) for arg in x])
    #    else:
    #        #assert isinstance(x, (int, float, str)), x
    #        return x

    def is_non_specializing(self):
        "Check that `s` is a variable-to-variable bijection"
        # Can only map to variables
        if not all(isinstance(v, Var) for v in self.values()):
            return False
        # the number of distinct variables must be equal.
        if len(self.keys()) != len(set(self.values())):
            return False
        return True

    def occur_check(self, var, x):
        """Return true if variable `var` occurs anywhere in x
        (or in subst(s, x), if s has a binding for x)."""
        if not OCCURS_CHECK_ENABLED: return False
        if var == x:
            return True
        elif isinstance(x, Var) and x in self:
            return self.occur_check(var, self[x])
        elif isinstance(x, Term):
            return any(self.occur_check(var, y) for y in x.fargs)
        else:
            return False

    def mgu(self, x, y):
        #if self is FAIL: return FAIL
        if x == y: return self
        elif isinstance(x, Var):
            if x in self:
                return self.mgu(self[x], y)
            elif y in self:
                return self.mgu(x, self[y])
            elif self.occur_check(x, y):
                return FAIL
            else:
                self[x] = y
                return self
        elif isinstance(y, Var):
            return self.mgu(y, x)       # pylint: disable=W1114
        elif isinstance(x, Term) and isinstance(y, Term):
            return self.mgu(x.fargs, y.fargs)
        elif isinstance(x, tuple) and isinstance(y, tuple) and len(x) == len(y):
            s = self
            for a, b in zip(x, y):
                s = s.mgu(a, b)
                if s is FAIL: return FAIL
            return s
        else:
            return FAIL

    def cover(self, x, y):
        "Helper method for `covers(x,y)`. Note: calls mutate `s`."
        x = snap(x); y = snap(y)

        if x == y:
            return self

        elif isinstance(x, Var):
            if x in self:
                if self[x] == y:
                    return self
            elif not self.occur_check(x, y):
                self[x] = y            # Note: we do *not* need to copy `s`.
                return self

        elif isinstance(x, Term) and isinstance(y, Term) and x.arity == y.arity:
            s = self
            for a, b in zip(x.fargs, y.fargs):
                s = self.cover(a, b)
                if s is None: return
            return s

    def copy(self):
        return Subst(self)

    def __repr__(self, **kwargs):
        return pp(self, **kwargs)


Subst.FAIL = FAIL = None


#_______________________________________________________________________________
# Covers / Subset

def covers(x, y):
    """
    Check if the set of terms denoted by `x` is a superset of the set of terms
    denoted by `y`.
    """
    return Subst().cover(x, y) is not FAIL

#______________________________________________________________________________
# Fresh variables

class Fresh:
    """Renames the variables of a term apart, consistently.

    Calling a `Fresh` instance maps each distinct input `Var` to a new `Var`,
    memoizing the mapping in `self.m` so repeated occurrences of the same
    variable stay shared in the result.  This is how a stored term (e.g., a
    rule) is copied before unification so its variables don't alias those of
    the query.  See the `fresh` convenience wrapper.

    """

    def __init__(self, nice_name=True, m=Ellipsis):
        self.m = {} if m is Ellipsis else m
        self.nice_name = nice_name

    def __call__(self, x):
        m = self.m
        if isinstance(x, Var) and x.is_bound():
            return self(x.value)
        elif isinstance(x, Var):
            if x not in m:         # already refreshed
                m[x] = Var(x.name if self.nice_name else None)    # use the original name
            return m[x]
        elif isinstance(x, Term):
            return x.fresh(self)
        elif isinstance(x, tuple):
            return tuple(self(a) for a in x)
        else:
            return x    # constants


def fresh(z, nice_name=True):
    "Allocate fresh variables in Terms, sets, etc."
    return Fresh(nice_name)(z)


#______________________________________________________________________________
# Anti-unification

def generalizer(t1, t2, pairs=None):
    """The most specific term that covers both `t1` and `t2` (anti-unification; Plotkin, 1970).

    There is one variable for each pair of subterms that disagree.  Pass a dictionary as `pairs` to
    see them, or to generalize several terms with the same variables."""
    if pairs is None: pairs = {}

    def traverse(x, y):
        if x == y:
            return x
        if isinstance(x, Term) and isinstance(y, Term) and len(x) == len(y) and x.fn == y.fn:
            return Term(*(traverse(a, b) for a, b in zip(x, y)))
        if (x, y) not in pairs:
            pairs[x, y] = Var()
        return pairs[x, y]

    return traverse(t1, t2)

#______________________________________________________________________________
# HELPERS

def is_var(x):
    "True if `x` resolves (after snapping) to an unbound variable."
    return isinstance(snap(x), Var)

#def is_bound(x):
#    return not is_free(x)

#def is_free(x):
#    return is_var(x)

#def is_const(x):
#    return not isinstance(snap(x), (Var, Term))


def lt(x, y):
    """A total order over heterogeneous terms, backing `Term.__lt__`/`Var.__lt__`.

    Lets constants, `Term`s, and `Var`s be sorted together deterministically:
    terms compare componentwise over `fargs` (then by arity), variables sort
    above non-variables and amongst themselves by name, and bare constants fall
    back to native `<` (then to type name for otherwise-incomparable types).
    """
    x = snap(x)
    y = snap(y)

    if x == y:
        return False

    elif isinstance(x, Var):
        # any thing is < a variable except a variable with a < name.
        return isinstance(y, Var) and x.name < y.name

    elif isinstance(x, Term):

        if isinstance(y, Term):
            for i in range(min(x.arity, y.arity)+1):
                if x.fargs[i] == y.fargs[i]:
                    continue
                elif lt(x.fargs[i], y.fargs[i]):
                    return True
                else:
                    return False
            # All common slots are equal, take the lower arity term as the min.
            return (x.arity < y.arity)

        else:
            return lt(x.fn, y)

    elif isinstance(y, (Var, Term)):
        return not (y < x)

    else:

        try:
            return x < y
        except TypeError:
            return type(x).__name__ < type(y).__name__


def is_ground(x):
    "True if `x` contains no unbound variables."
    if isinstance(x, Var):
        return x.value is not null_ptr and is_ground(x.value)
    if isinstance(x, Term): x = x.fargs
    if isinstance(x, (list, tuple)):
        for y in x:
            if not is_ground(y): return False
    return True


def snap(x):
    """Dereference `x` through any chain of bound variables.

    Returns the underlying value or terminal (unbound) variable.  Shallow: it
    does not descend into a `Term`'s arguments (use `deref` for that).
    """
    while isinstance(x, Var) and x.value is not null_ptr:
        x = x.value
    return x


#______________________________________________________________________________
#

def canonicalize(X):
    "canonicalize(x) == canonicalize(y) ⇔ same(x,y)."
    return _canonicalize(X, vs={})


def _canonicalize(x, vs):
    "Rewrite `x`, replacing each distinct variable by a canonical one (`vs` memoizes the mapping by `id`)."
    x = snap(x)

    if isinstance(x, Var):
        y = vs.get(id(x))
        if y is not None:
            return y
        else:
            y = vs[id(x)] = _canonicalize_var(len(vs))
            return y

    elif isinstance(x, Term):
        # Dispatch through `fresh` so Term subclasses with non-variadic
        # `__init__`s (e.g. `Derivation(D, p, I)`, where `fargs` is
        # `(head, *body)` rather than the constructor's own positional
        # arguments) can override `fresh` and stay canonicalizable.
        return x.fresh(lambda y: _canonicalize(y, vs) if isinstance(y, (Var, Term, tuple)) else y)

    elif isinstance(x, tuple):
        return tuple([_canonicalize(a, vs) for a in x])

#    elif isinstance(x, list):
#        return [_canonicalize(a, vs) for a in x]

#    elif isinstance(x, (set, frozenset)):
#        return frozenset([_canonicalize(k, vs) for k in sorted(x)])

    else:
#        assert isinstance(x, (str, int, float)), x
        return x


_cvars = []
def _canonicalize_var(i):
    "Return the `i`-th canonical variable (`$X{i}`), interned so equal indices give the same `Var`."
    for _ in range(len(_cvars), i+1):
        _cvars.append(Var(f'$X{i}'))
    return _cvars[i]


#______________________________________________________________________________
#


def term_vars(x, vs=None):
    "Extract all variables from `x`."
    if vs is None: vs = OrderedSet()

    if isinstance(x, Var):
        if x.value is null_ptr:
            vs.add(x)   # free variable
            return vs
        else:
            return term_vars(x.value, vs)

    elif isinstance(x, (Term, list, tuple, set, OrderedSet)):
        for y in x:
            term_vars(y, vs)

    elif isinstance(x, Stream):
        vs |= x.vars

    return vs


# TODO: we should deprecate this name.
#from arsenal.misc import deprecated
#@deprecated('replace vars(x) -> term_vars(x).')
def vars(x):
    "Deprecated alias for `term_vars`; kept so existing callers keep working."
    return term_vars(x)


def unifies(A, B):
    "Intersection"
    u = False
    for _ in unify(A, B):
        u = True
    return u


def same(x, y):
    "Set equivalence"
#    s = Subst().mgu(x,y)
#    return s is not s.FAIL and s.is_non_specializing()
    return covers(x, y) and covers(y, x)   # pylint: disable=W1114


def intersect(x, y):
    "Create a fresh term that represents the intersection of terms `x` and `y`."
    z = None
    for _ in unify(x, y):
        z = fresh(x)
    return z


def replace_in_expr(expr, target, replacement):
    """
    Replace all occurrences of `target` with `replacement` in `expr`.
    """
    expr = snap(expr)
    target = snap(target)
    replacement = snap(replacement)
    if expr == target:
        return replacement
    elif isinstance(expr, Term):
        return expr.__class__(*replace_in_expr(expr.fargs, target, replacement))
    elif isinstance(expr, tuple):
        return tuple(replace_in_expr(x, target, replacement) for x in expr)
    else:
        return expr


# Implementation note: `deref` is not a method on `Var` and `Term` because we
# might call it on other types such as int and str.
def deref(x):
    "Recursive pointer snapping on variables."
    if isinstance(x, Var):
        return deref(x.value) if x.is_bound() else x
    elif isinstance(x, Term):
        return x.__class__(*deref(x.fargs))   # works with subclasses
    elif isinstance(x, tuple):
        return tuple(deref(y) for y in x)
    else:
        return x


class FreshCache:
    """A pool of reusable fresh copies of objects, keyed by object identity.

    Used as a context manager (`with cache(r) as s: ...`), it hands out a
    freshly renamed copy of `r` and returns it to the pool on exit, so a hot
    loop can reuse copies instead of re-running `fresh` every iteration.  It
    holds a reference to each original to keep its `id()` from being recycled.

    """

    def __init__(self):
        self._cache = {}
        self._objects = []   # keep a reference o/w we might recycle id's!

    @contextmanager
    def __call__(self, r):
        i = id(r)
        if i not in self._cache:
            self._cache[i] = []
            self._objects.append(r)   # keep a reference to r
        cache = self._cache[i]
        s = cache.pop() if cache else fresh(r)
        yield s
        cache.append(s)


class NoDupsSet:
    """A set with a caller-supplied equality test `same` (e.g., term variants).

    Membership is decided by linear scan with `same` rather than `__hash__`/
    `__eq__`, so it can dedup terms up to variable renaming where ordinary
    hashing would not.  See `MostGeneralSet` for the subsumption-based variant.

    """
    def __init__(self, xs, same):
        self.same = same
        self.xs = []
        for x in xs: self.add(x)
    def __len__(self): return len(self.xs)
    def __iter__(self): return iter(self.xs)
    def add(self, r):
        """
        Add r to the collection.
        Returns True if r was subsumed by a more general rule in the program
        Returns False otherwise.
        """
        # This implementation is pretty inefficient as it is based on linear scan
        r = fresh(r)             # set-semantics: rename apart from the stored set (see MostGeneralSet)
        for s in self.xs:
            # branch r is already contained in set
            if self.same(r, s):    # pylint: disable=W1114
                return True
        self.xs.append(r)
        return False
    def find(self, x):
        "Return the node in the set that covers x"
        x = fresh(x)             # rename apart from the stored set
        for i, s in enumerate(self.xs):
            if self.same(s, x):
                return i
        raise KeyError(f'did not find {x} in {self}')
    def root(self, x):
        return self.xs[self.find(x)]
    def __repr__(self):
        return repr(set(self.xs) or {})


class MostGeneralSet:
    """A set that keeps only the most-general elements under a `covers` relation.

    Adding an element that is already subsumed by a member is a no-op; adding
    one that subsumes existing members evicts them.  The result is an antichain
    of maximally general terms -- useful for collapsing a set of rules/types to
    the strongest representatives.  See `NoDupsSet` for the plain-equality
    variant.

    """
    def __init__(self, xs, covers):
        self.covers = covers
        self.xs = []
        for x in xs: self.add(x)
    def __len__(self): return len(self.xs)
    def __iter__(self): return iter(self.xs)
#    def __getitem__(self, *args): return self.xs.__getitem__(*args)
    def add(self, r):
        """
        Add r to the collection.
        Returns True if r was subsumed by a more general rule in the program
        Returns False otherwise.
        """
        # This implementation is pretty inefficient as it is based on linear scan
        r = fresh(r)             # `covers` is a SET relation -> compare r against the stored set with
        rm = []                  # variables taken INDEPENDENTLY; stored entries may share interned
        for i, s in enumerate(self.xs):   # canonical names ($X0...) so without renaming apart a
            # branch r is already subsumed by branch s   # structured position vs a same-named var
            if self.covers(s, r):    # pylint: disable=W1114   # fails to subsume (overlaps left unmerged).
                return True
            # new branch subsumes existing branch, will be deleted in favor of
            # the more general branch.
            if self.covers(r, s):
                rm.append(i)
        for i in reversed(sorted(rm)):
            del self.xs[i]
        self.xs.append(r)
        return False
    def find(self, x):
        "Return the node in the set that covers x"
        x = fresh(x)             # rename apart from the stored set (see `add`)
        for i, s in enumerate(self.xs):
            # branch r is already subsumed by branch s
            if self.covers(s, x):    # pylint: disable=W1114
                return i
        raise KeyError(f'did not find a cover for {x} in {self}')
    def root(self, x):
        return self.xs[self.find(x)]
    def __repr__(self):
        if self.xs:
            return 'MostGeneralSet {\n%s\n}' % ('\n'.join(f'  {x},' for x in self))
        else:
            return 'MostGeneralSet {}'


class DisjointEstimate:
    """
    Maintain a running upper bound on the union of a set of terms; uses
    anti-unification to prevent the sets from getting to complicated.
    """
    def __init__(self, xs=()):
        self.xs = []
        for x in xs: self.add(x)
    def __len__(self): return len(self.xs)
    def __iter__(self): return iter(self.xs)
#    def __getitem__(self, *args): return self.xs.__getitem__(*args)
    def root(self, x): return self.xs[self.find(x)]
    def __repr__(self):
        if self.xs:
            return 'DisjointEstimate {\n%s\n}' % ('\n'.join(f'  {x},' for x in self))
        else:
            return 'DisjointEstimate {}'
    def add(self, r):
        "Add r to the collection while maintaining disjointness."
        # This implementation is pretty inefficient as it is based on linear scan
        # INVARIANT: stored entries are canonical, so they all SHARE interned variable identities
        # ($X0...), and `unifies`/`generalizer` compare vars by identity.  Keep the working term `r`
        # renamed APART from that namespace -- so every `unifies(r, stored)` tests genuine pattern
        # overlap (no spurious occurs-check, e.g. `st($X0,0)` vs `$X0`) and overlapping patterns
        # actually merge.  Two freshenings maintain it: on entry, and after each `generalizer` (which
        # can re-inject the matched entry's vars).  O(#merges), not O(#entries), freshenings per add.
        r = fresh(r)
        i = len(self.xs)
        while i > 0:
            i -= 1
            if unifies(r, self.xs[i]):   # overlaps
                r = fresh(generalizer(r, self.xs[i]))
                del self.xs[i]
                i = len(self.xs)         # `r` covers more now, so entries that we already passed may overlap
        self.xs.append(canonicalize(r))
    def find_all(self, x):
        "Return the unique branch of the partition that x falls into (or throw an error)"
        index = []
        x = fresh(x)                     # freshen the query ONCE apart from the interned stored set (see `add`)
        for i, s in enumerate(self.xs):
            if unifies(x, s):
                index.append(i)
        return index
    def find(self, x):
        index = self.find_all(x)
        if len(index) == 0:
            raise KeyError(f'did not find any type for {x} in {self}')
        elif len(index) == 1:
            return index[0]
        else:
            raise KeyError(f'did not find a unique type for {x} in {self}')
    def roots(self, x):
        "Return the unique branch of the partition that x falls into (or throw an error)"
        return [self.xs[i] for i in self.find_all(x)]
    def to_program(self):
        from dyna import Program, Rule
        return Program([Rule(x) for x in self])



class Stream:
    """A lazy, re-iterable sequence of results, the unit of query evaluation.

    Iterating a stream yields its results; multiplication (`x * y`) builds a
    `Join` -- an equijoin that pairs results only when they agree on shared
    variables.  Each subclass exposes the free variables it ranges over in
    `.vars`.

    """

    def __mul__(self, other):
        assert isinstance(other, Stream), other
        return Join(self, other)
#    def __add__(self, other):
#        return Union(self, other)
#    def __rmatmul__(self, f):
#        return Proj(f, self)
#    @classmethod
#    def sum(cls, elems):
#        y = cls.zero
#        for x in elems:
#            y += x
#        return y
#    @classmethod
#    def product(cls, elems):
#        elems = list(elems)
#        if len(elems) == 0:
#            # empty Product actuals as a neutral element for the (unknown) semiring
#            return Constant(Product())
#        y = elems[0] if isinstance(elems[0], Stream) else Constant(elems[0])
#        for x in elems[1:]:
#            if not isinstance(x, Stream): x = Constant(x)
#            y *= x
#        return y


class ResultStream(Stream):
    "Streams the results of calling `f(*args)` (e.g., a builtin relation)."
    def __init__(self, f, *args):
        self.f = f
        self.args = args
        self.vars = term_vars(self.args)
    def __iter__(self):
        return iter(self.f(*self.args))
    def __repr__(self):
        if len(self.args) == 1:
            return f'${self.f.__name__}({self.args[0]})'
        return f'${self.f.__name__}{self.args}'


class Join(Stream):
    "Equijoin of two streams: each `x` from `xs` paired with each compatible `y` from `ys`, where iterating `xs` binds the variables shared with `ys`."
    def __init__(self, xs, ys):
        assert isinstance(xs, Stream) and isinstance(ys, Stream)
        self.xs = xs
        self.ys = ys
        self.vars = term_vars(xs) | term_vars(ys)
    def __iter__(self):
        for x in self.xs:
            for y in self.ys:
                yield x * y
    def __repr__(self):
        return f'Join({self.xs}, {self.ys})'


#class Union(Stream):
#    def __init__(self, xs, ys):
#        assert isinstance(xs, Stream) and isinstance(ys, Stream)
#        self.xs = xs
#        self.ys = ys
#        self.vars = term_vars(xs) | term_vars(ys)
#    def __iter__(self):
#        yield from self.xs
#        yield from self.ys


#class Proj(Stream):
#    def __init__(self, f, xs):
#        self.f = f
#        self.xs = xs
#        self.vars = term_vars(xs)
#    def __iter__(self):
#        for x in self.xs:
#            yield self.f(x)


#def _z():
#    if 0: yield
#ResultStream.zero = ResultStream(_z)


#def _e(): yield     # FIXME: should be semione, but we don't have a reference to the semiring!
#ResultStream.one = ResultStream(_e)


class I(Stream):
    "An equality guard: yields `v` once if `x` and `y` unify, else nothing."
    def __init__(self, x, y, v):
        self.v = v; self.x = x; self.y = y
        self.vars = term_vars(x) | term_vars(y) | term_vars(v)
    def __repr__(self):
        return f'{self.v}[{self.x}={self.y}]'
    def __iter__(self):
        for _ in unify(self.x, self.y):
            yield self.v


class Constant(Stream):
    "A singleton stream yielding the value `v` once."
    def __init__(self, v, vs=None):
        self.v = v
        self.vars = term_vars(v) if vs is None else vs
    def __repr__(self):
        return f'{self.v}'
    def __iter__(self):
        yield self.v


NIL = Term('$nil')


# This import must go at the bottom of the file.
from dyna.pretty import pp
