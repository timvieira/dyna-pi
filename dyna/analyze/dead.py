"""
Dead rule elimination
"""

from dyna import Derivation, TransformedProgram, Program, Rule
from dyna.term import Term, covers, fresh, Product, DisjointEstimate
from dyna.util.graphs import Hypergraph


#from arsenal import timers
#T = timers()


class Prune(TransformedProgram):
    """
    Remove rules, or replace a rule by some of its instances.

    `origin[i]` is the index in `parent` of the rule that new rule `i` came from, so it has the same measure.

    `exact` means that every item keeps its value, for all data that the input declarations allow.  This is what we
    get from bottom-up analysis.  Then each name still has one meaning, so definitions from before this step are still
    true, and we can go on folding and unfolding.

    Pruning by what the outputs need is not exact.  A name that stays may lose some of its items, so it changes its
    meaning.  That is fine as a last step.  To specialize for one use and go on, define a new name for it instead:
    for example, `g(X) += f(X,0).`, then unfold and fold.
    """

    def __init__(self, name, parent, rules, origin, exact=False):
        super().__init__(name, parent, rules)
        self.origin = list(origin)
        self.exact = exact
        self.copies = {}
        for i, k in enumerate(self.origin):
            self.copies.setdefault(k, []).append(i)

    def transform(self, d):
        return Derivation.map(d, self._transform)

    def _transform(self, n):
        for i in self.copies.get(n.i, ()):
            if covers(Term('$rule', *self.rules[i]), Term('$rule', *n.r)):
                return self.d(i)(n.head, *self.transform(n.body))
        raise ValueError(f'this derivation of `{n.head}` was pruned')

    def untransform(self, d):
        return Derivation.map(d, lambda n: self.parent.d(self.origin[n.i])(n.head, *self.untransform(n.body)))

    def compute_measure(self, M):
        "Fold-unfold safety measure: each rule has the measure of the rule it came from. `M` is the Measure context."
        if not self.exact:
            return M.zero_measure(self)
        m = M(self.parent)
        return M.safety([m.m[k] for k in self.origin], self, m._safe)


def prune_very_fast(program):
    #with T['fast']: fast_result = _prune_fast(program)
    #with T['very fast']: very_fast_result = _hg_prune_very_fast(program)
    #with T['very fast prog']: very_fast_result = _prog_prune_very_fast(program)
    return _hg_prune_very_fast(program)


#def prune_fast(program):
#    #with T['fast']: fast_result = _prune_fast(program)
#    #with T['very fast hg']: very_fast_result = _hg_prune_very_fast(program)
#    #with T['very fast prog']: very_fast_result = _prog_prune_very_fast(program)
#    #with T['slow']: slow_result = program.prune(specialize=False, max_depth=1)
#    #with T['slow-specialize']: slow_result = program.prune(max_depth=1)
#    #have_hg.assert_equal(want)
#    #have_trans.assert_equal(want)
#    #T.compare()
#    #return _hg_prune_very_fast(program)
#    return _prune_fast(program)


# TODO: we should be able to use dyna programs in place of the hypergraph class.
# The algorithm below is equivalent to the prune_very_fast method except that it
# is 60x slower due to overhead in working the programs.  I need to figure out
# why that's the case.
#def _prog_prune_very_fast(program):
#
#    def coarsen(x):
#        if program.is_const(x): return True
#        if program.is_builtin(x): return True
#        return Term(x.fn)
#
#    rs = []
#    for r in program:
#        rs.append(Rule(coarsen(r.head), *tuple(coarsen(b) for b in r.body)))
#    for r in program.inputs:
#        rs.append(Rule(coarsen(r.head)))
#
#    c = Program(rs, semiring=Boolean)
#    c = c + useful(c, output_type=Program(Rule(coarsen(r.head)) for r in program.outputs))
#
#    sol = c()
#
#    def good(x):
#        x = coarsen(x)
#        if x is True: return True
#        return any(sol.lookup_vals(Term('$useful', x)))
#        #return any(sol.lookup_vals(x))
#
#    active_rules = [
#        r
#        for r in program
#        if good(r.head) and all(good(b) for b in r.body)
#    ]
#
#    if len(program) == len(active_rules):
#        return program
#    else:
#        return TransformedProgram('prune-very-fast', program, active_rules)


def _hg_prune_very_fast(program):
    "Prune based on dependencies among the outermost functors."

    assert program.inputs is not None and program.outputs is not None

    inputs = {x.fn for x in program.inputs.just_heads()}
    outputs = {x.fn for x in program.outputs.just_heads()}

    E = [(r.head.fn, i, tuple(b.fn for b in r.body if not program.is_const(b) and not program.is_builtin(b)))
         for i, r in enumerate(program)]

    g = Hypergraph()
    for h,i,bs in E:
        g.add_edge(h,i,*bs)

    T = g.reachability(inputs, outputs)

    return _keep(program, 'prune-very-fast', [i for h,i,bs in E if (h in T) and all((b in T) for b in bs)])


def _keep(program, name, active, **kwargs):
    "Keep the rules at the indices `active`."
    if len(program) == len(active):
        return program
    else:
        return Prune(name, program, [program.rules[i] for i in active], active, **kwargs)


# TODO: unify with `dyna.analysis.CoarseGraph`
class ProgramCoarsening:

    def __init__(self, p):
        self.parent = p

        nodes = DisjointEstimate()
        for x in p.inputs.just_heads():
            nodes.add(x)
        for x, *ys in p:
            nodes.add(x)
            for y in ys:
                if p.is_const(y) or p.is_builtin(y): continue
                nodes.add(y)
        self.nodes = nodes

        # coarse-grained hypergraph
        g = Hypergraph()
        for x in p.inputs.just_heads():
            for [i] in self.f(x):
                g.add_edge(i, None)
        for r in p:
            for [xx] in self.f(r.head):
                for yy in self.f(*r.body):
                    g.add_edge(xx, None, *yy)

        # the useful coarse-grained items
        inputs = {i for x in p.inputs.just_heads() for [i] in self.f(x)}
        outputs = {i for x in p.outputs.just_heads() for [i] in self.f(x)}
        self._useful = g.reachability(inputs, outputs)

    def useful(self, x):
        for vs in self._f(x):
            if all((v in self._useful) for v in vs):
                yield vs

    def _f(self, x):
        assert not isinstance(x, (tuple, list, Product)), x
        if self.parent.is_const(x) or self.parent.is_builtin(x):
            yield ()
        else:
            for v in self.nodes.find_all(x):   # uses integer ids (slightly faster, but harder to debug)
                yield (v,)

    def f(self, *xs):
        if len(xs) == 0: yield ()
        else:
            [x,*xs] = xs
            for v in self._f(x):
                for vs in self.f(*xs):
                    yield (*v, *vs)


def prune_fast(program):
    "Prune based on superficial items in the program"

    assert program.inputs is not None and program.outputs is not None

    c = ProgramCoarsening(program)

    def good(x):
        return any(True for _ in c.useful(x))

    return _keep(program, 'prune-fast', [i for i, r in enumerate(program) if good(r.head) and all(good(b) for b in r.body)])


# TODO: [2022-11-12 Sat] this can be very slow (e.g., dead.py:test_cky0 takes
# ~12s); it's probably to due to insufficient indexing.
#
# TODO: implement the improved version from the dissertation, that version
# supports general types, much like the new abbreviation transformation.
def _prune_specialize(p, analysis, exact=False):
    D = DisjointEstimate([r.head for r in analysis])
    S = Program([Rule(x) for x in D])
    # Note: the code below differs from `Program.instantiate` because the head can drive.
    new = [(i, fresh(r)) for i, r in enumerate(p) for _ in S.join(r.head, *r.body)]
    new = Prune('prune-specialize', p, [r for _, r in new], [i for i, _ in new], exact=exact)
    return p if new == p else new


def _prune_dead(p, analysis, exact=False):
    # Note: differs from `Program.instantiate` as the head can drive.
    active = [i for i, r in enumerate(p) if any(True for _ in analysis.join(r.head, *r.body))]
    return _keep(p, 'prune-dead', active, exact=exact)
