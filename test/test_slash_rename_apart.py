"""
Slash and LCT compare each rule's head with the subgoals on the spine, to decide which items need an `$other` version.
The head and a subgoal can come from one rule and share variables, so they have to be renamed apart first.
"""
import pytest

from dyna import Program

# The head pda([X|Rest],K) and the subgoal pda(Rest,J) share `Rest`.  They unify only if they are renamed apart.
STACK = """
pda([],0) += 1.
pda([X|Rest],K) += pda(Rest,J) * shift(X,J,K).
pda([X|Rest],K) += pda([Z,Y|Rest],K) * reduce(X,Y,Z).
goal += pda([s],N) * len(N).
inputs: shift(_,_,_); reduce(_,_,_); len(_).
outputs: goal.
"""

DATA = """
shift(a,0,1) += 2.
shift(b,1,2) += 3.
shift(s,0,2) += 5.
reduce(s,a,b) += 7.
len(2) += 1.
"""


def goal(p):
    return p.spawn(list(p.rules))(DATA, solver=2).sol().user_query('goal')


@pytest.mark.parametrize('transform', [
    lambda p, x, positions: p.slash(x, positions),
    lambda p, x, positions: p.lct(positions, x=x),
], ids=['slash', 'lct'])
def test_head_and_subgoal_share_a_variable(transform):
    p = Program(STACK)
    goal(p).assert_equal('goal += 47.')      # shift s: 5; shift a, shift b, reduce: 2 * 3 * 7
    goal(transform(p, 'reduce(X,Y,Z)', {1: 0, 2: 1})).assert_equal('goal += 47.')
