"""Simple implementation of the Dyna inference algorithm.

The implementation in this module follows Eisner et al (2005).  It does not
support nonground updates or delayed constraints; it throws an exception when
it encounters either.

"""

from dyna import SolverLimitation, is_ground
from dyna.execute import solver2


class Solver(solver2.Solver):
    """
    Dyna1 inference which supports ground updates.
    """

    def update(self, item, Δ):
        if not is_ground(item):
            raise SolverLimitation(f'nonground updates are not supported: {item}')
        super().update(item, Δ)
