"""
Small programs that probe which transformations a search needs.

`slash` pays off when a variable is carried through a recursion untouched, is nearly independent of the part that
changes, and cannot be summed out by fusion because it is output or its consumer is recursive.  `lct` pays off when
the changing end of a recursion is summed out or fixed, but the carried end is output.  Each control breaks one of
these conditions, so hoisting should gain nothing.  These are rules of thumb, not theorems.

The degrees are the best ones that a search has found.  They are not proved optimal.

Usage: python test/hoist_benchmarks.py [seconds per run]
"""
from collections import namedtuple


class Benchmark(namedtuple('Benchmark', 'src, source, fold_unfold, slash, lct, note')):
    @property
    def define(self):
        "Writing definitions directly should do as well as the best of the others."
        return min(self.fold_unfold, self.slash, self.lct)


benchmarks = {}

benchmarks['growth'] = Benchmark("""
v(P,Y) += d(P) * c(Y).
v(P,Y) += v(P,Z) * r(Z,Y).
inputs: d(_); c(_); r(_,_).
outputs: v(_,_).
""", source=3, fold_unfold=3, slash=2, lct=3, note='the base case has rank one')

benchmarks['user-hmm'] = Benchmark("""
a(U,S,0) += w(U) * init(S).
a(U,T,J) += a(U,S,I) * tr(S,T) * em(T,I,J).
inputs: w(_); init(_); tr(_,_); em(_,_,_).
outputs: a(_,_,_).
""", source=5, fold_unfold=4, slash=3, lct=4, note='users share the dynamics, and the output is per user')

benchmarks['anchored-extension'] = Benchmark("""
r(M,M) += seed(M).
r(M,K2) += r(M,K) * e(K,K2).
b(M,I,K) += r(M,K) * at(M,I).
b(M,I2,K) += b(M,I,K) * f(I,I2).
inputs: seed(_); e(_,_); at(_,_); f(_,_).
outputs: b(_,_,_).
""", source=4, fold_unfold=4, slash=3, lct=3, note='grow right from the anchor M, then left')

benchmarks['two-sided-wrapping'] = Benchmark("""
a(J,K,L) += s(J,K) * at(K,L).
a(J,K,L2) += a(J,K,L) * e(L,L2).
b(I,J,K,L) += a(J,K,L) * bt(J,I).
b(I2,J,K,L) += b(I,J,K,L) * f(I,I2).
inputs: s(_,_); at(_,_); bt(_,_); e(_,_); f(_,_).
outputs: b(_,_,_,_).
""", source=5, fold_unfold=5, slash=4, lct=4, note='grow right, then left, around the gap (J,K)')

benchmarks['recursive-consumer'] = Benchmark("""
r(P,K) += w(P,K).
r(P,K) += r(P,J) * m(P,C) * l(C,J,K).
l(C,C,K) += r(C,K).
l(C,I2,K) += l(C,I,K) * f(I,I2).
goal += r(P,K) * z(P,K).
inputs: w(_,_); m(_,_); f(_,_); z(_,_).
outputs: goal.
""", source=4, fold_unfold=4, slash=3, lct=3, note='a small version of the split-head grammar')

benchmarks['independent-halves'] = Benchmark("""
q(A,B,I,J) += e(A,I) * g(B,J).
q(A,B,I,K) += q(A,B,I,J) * h(J,K).
q(A,C,I,K) += q(A,B,I,K) * u(B,C).
inputs: e(_,_); g(_,_); h(_,_); u(_,_).
outputs: q(_,_,_,_).
""", source=5, fold_unfold=5, slash=4, lct=5, note='(A,I) and (B,J) meet only in the base case')

benchmarks['unary-closure'] = Benchmark("""
p(X,I,K) += pr(X) * seg(I,K).
p(X,I,K) += p(Y,I,K) * u(Y,X).
inputs: pr(_); seg(_,_); u(_,_).
outputs: p(_,_,_).
""", source=4, fold_unfold=4, slash=3, lct=3, note='the base case separates X from the span')

benchmarks['stop-summed'] = Benchmark("""
path(I,I) += 1.
path(I,K) += path(I,J) * edge(J,K).
goal(I) += path(I,K) * stop(K).
inputs: edge(_,_); stop(_).
outputs: goal(_).
""", source=3, fold_unfold=3, slash=3, lct=2, note='the changing end is summed out: run the recursion backward')

benchmarks['stop-finite'] = Benchmark("""
path(I,I) += 1.
path(I,K) += path(I,J) * edge(J,K).
goal(I) += path(I,K) * stop(K).
stop(0) += 0.5.
stop(1) += 0.3.
inputs: edge(_,_).
outputs: goal(_).
""", source=3, fold_unfold=3, slash=3, lct=2, note='the same, with a finite relation at the changing end')

benchmarks['stop-constant'] = Benchmark("""
path(I,I) += 1.
path(I,K) += path(I,J) * edge(J,K).
goal(I) += path(I,0).
inputs: edge(_,_).
outputs: goal(_).
""", source=3, fold_unfold=3, slash=3, lct=2, note='the same, with a constant at the changing end')

benchmarks['hmm-backward'] = Benchmark("""
a(R,I,R,I) += 1.
a(R,I,T,K) += a(R,I,S,J) * tr(S,T) * em(T,J,K).
goal(R,I) += a(R,I,S,N) * fin(S) * len(N).
inputs: tr(_,_); em(_,_,_); fin(_); len(_).
outputs: goal(_,_).
""", source=6, fold_unfold=5, slash=5, lct=3, note='a value for each start state and position')

benchmarks['control-growth-summed'] = Benchmark("""
v(P,Y) += d(P) * c(Y).
v(P,Y) += v(P,Z) * r(Z,Y).
goal += v(P,Y) * f(P) * g(Y).
inputs: d(_); c(_); r(_,_); f(_); g(_).
outputs: goal.
""", source=3, fold_unfold=2, slash=2, lct=2, note='fusion sums out the carried variable')

benchmarks['control-growth-unfactored'] = Benchmark("""
v(P,Y) += b(P,Y).
v(P,Y) += v(P,Z) * r(Z,Y).
inputs: b(_,_); r(_,_).
outputs: v(_,_).
""", source=3, fold_unfold=3, slash=3, lct=3, note='the base case does not factor')

benchmarks['control-anchor-summed'] = Benchmark("""
r(M,M) += seed(M).
r(M,K2) += r(M,K) * e(K,K2).
b(M,I,K) += r(M,K) * at(M,I).
b(M,I2,K) += b(M,I,K) * f(I,I2).
goal(I,K) += b(M,I,K).
inputs: seed(_); e(_,_); at(_,_); f(_,_).
outputs: goal(_,_).
""", source=4, fold_unfold=3, slash=3, lct=3, note='fusion sums out the anchor')

benchmarks['control-start-summed'] = Benchmark("""
path(I,I) += 1.
path(I,K) += path(I,J) * edge(J,K).
goal(K) += start(I) * path(I,K).
inputs: edge(_,_); start(_).
outputs: goal(_).
""", source=3, fold_unfold=2, slash=2, lct=2, note='the carried end is summed out')

benchmarks['control-start-finite'] = Benchmark("""
path(I,I) += 1.
path(I,K) += path(I,J) * edge(J,K).
goal(K) += start(I) * path(I,K).
start(0) += 0.5.
start(1) += 0.3.
inputs: edge(_,_).
outputs: goal(_).
""", source=3, fold_unfold=2, slash=2, lct=2, note='inlining and specialization suffice')

benchmarks['control-start-constant'] = Benchmark("""
path(I,I) += 1.
path(I,K) += path(I,J) * edge(J,K).
goal(K) += path(0,K).
inputs: edge(_,_).
outputs: goal(_).
""", source=3, fold_unfold=2, slash=2, lct=2, note='specialization suffices')

benchmarks['control-stop-right-recursive'] = Benchmark("""
path(I,I) += 1.
path(I,K) += edge(I,J) * path(J,K).
goal(I) += path(I,K) * stop(K).
inputs: edge(_,_); stop(_).
outputs: goal(_).
""", source=3, fold_unfold=2, slash=2, lct=2, note='the recursion already runs the right way')


METHODS = {'fold_unfold': (), 'slash': ('slash',), 'lct': ('lct',), 'define': ('define',)}


def search(p, method, target, seconds, max_pops=float('inf')):
    "Search until the best program, fully pruned, has degree `target`.  Return the best program and the time taken."
    from time import time
    g = p.optimizer(HOIST=METHODS[method], hoist_share=0.5)
    start = time(); seen = None; best = p.prune()
    for _ in g.run_agenda(10**9):
        if g._best is not seen:
            seen = g._best
            best = min(best, seen.prune(), key=lambda q: q.degrees())
        if best.degree <= target or time() - start > seconds or g.pops >= max_pops: break
    return best, time() - start


def main(seconds):
    from dyna import Program
    print('program'.ljust(30), 'source', *(m.rjust(18) for m in METHODS))
    for name, b in benchmarks.items():
        p = Program(b.src); row = []
        for m in METHODS:
            q, t = search(p, m, getattr(b, m), seconds)
            row.append(f'{q.degree} ({t:.1f}s)' + ('' if q.degree == getattr(b, m) else ' !'))
        print(name.ljust(30), str(p.degree).rjust(6), *(x.rjust(18) for x in row), flush=True)


if __name__ == '__main__':
    import sys
    main(float(sys.argv[1]) if len(sys.argv) > 1 else 25)
