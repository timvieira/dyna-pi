import math
import random
from itertools import product

import pytest

from dyna import Program
from .hoist_benchmarks import benchmarks, search


def random_data(p, seed):
    "Small weights, so that the recursions converge."
    rng = random.Random(seed)
    return Program('\n'.join(
        f"{x.fn}({','.join(map(str, args))}) += {rng.choice([.11, .07, .13])}."
        for x in p.inputs.just_heads() for args in product([0, 1], repeat=x.arity)
    ))


def values(p, data, outputs):
    chart = p.spawn(list(p.rules))(data, solver=2).sol()
    table = {}
    for x in outputs.just_heads():
        for r in chart.user_query(x):
            table[str(r.head)] = table.get(str(r.head), 0) + math.prod(float(str(b)) for b in r.body)
    return table


@pytest.mark.parametrize('method', ['slash', 'lct', 'define'])
@pytest.mark.parametrize('name', benchmarks)
def test_reaches_degree(name, method):
    b = benchmarks[name]; p = Program(b.src)
    assert p.degree == b.source
    if getattr(b, method) == b.source: return      # no gain is claimed
    q, _ = search(p, method, getattr(b, method), seconds=60)
    assert q.degree == getattr(b, method)
    data = random_data(p, seed=0)
    want, have = values(p, data, p.outputs), values(q, data, p.outputs)
    assert want and want.keys() == have.keys()
    for k in want:
        assert math.isclose(want[k], have[k], rel_tol=2e-3), (k, want[k], have[k])    # the solver stops early


@pytest.mark.parametrize('name', [k for k, b in benchmarks.items() if min(b.slash, b.lct) < b.fold_unfold])
def test_needs_hoisting(name):
    "Fold and unfold alone get stuck.  (This is evidence from a bounded search, not a proof.)"
    b = benchmarks[name]
    q, _ = search(Program(b.src), 'fold_unfold', b.fold_unfold - 1, seconds=60, max_pops=300)
    assert q.degree >= b.fold_unfold
