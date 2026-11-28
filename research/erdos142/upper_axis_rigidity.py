"""Certify the unique extremal axis and two forbidden patterns in Q(sqrt(2))."""
from fractions import Fraction
from itertools import combinations

from two_arc_capacity import B, C, G, HALF, J, R, V, ZERO, Surd, axes, intervals, overlap


def check_axes():
    # Include 0 as a circle cut. Overlap at a pair sum is affine until two
    # pair sums agree modulo 1: these are exactly the possible endpoint events.
    values = [(ZERO, ZERO)] + list(zip(axes(ZERO), axes(J)))
    knots = {ZERO, J}
    for (a, b), (c, d) in combinations(values, 2):
        for shift in range(-2, 3):
            first, last = a-c-shift, b-d-shift
            if first*last < 0:
                knots.add(J*first/(first-last))
    ordered = sorted(knots)
    samples = knots | {(x+y)/2 for x, y in zip(ordered, ordered[1:])}
    for u in samples:
        mask = intervals(u)
        axis = mask[1][0]
        minimum = overlap(mask, axis)
        for candidate in [ZERO, *axes(u)]:
            observed = overlap(mask, candidate)
            assert observed >= minimum
            if ZERO < u < J and observed == minimum:
                assert any(candidate-axis == z for z in range(-2, 3))
        # At the minimizing reflection, P and the initial part of N have
        # no reflected partner. The reflected N runs from 1-BG to 1.
        start, end = mask[1]
        trunk_end = 1-B*G
        assert C <= axis-C and axis-C <= start
        assert trunk_end == 1+axis-end and start < trunk_end < end
        assert axis/2 >= C and axis/2 < HALF
        assert 0 < start-HALF < C
    return len(ordered)-1


def check_spare_tail():
    first, last = Surd(356)/1000, Surd(357)/1000
    assert J + Surd(1)/4 < first < last < V + Surd(1)/5
    assert G < first < last < R
    assert B*(R-G) < C
    for v in (first, last):
        for u in (ZERO, G):
            a = 2*v-HALF-u
            assert 0 < a < R
            g, k = B*(G-u), B*(R-v)
            width = HALF-B*(R-a)
            assert 2*k+width-g == HALF-C
            assert min(width, 2*k, HALF-C) >= B*G/5
    assert last-first == Surd(1)/1000


def phase_width(u, q, pattern):
    positive, (left, right) = intervals(u)
    trunk_end = 1-B*G
    middle = (trunk_end+right)/2
    arcs = [positive, (left, trunk_end), (middle, right)]
    lower, upper = ZERO, Surd(1)/q
    for i, arc in pattern:
        a, b = arcs[arc]
        lower = max(lower, a-Fraction(i, q))
        upper = min(upper, b-Fraction(i, q))
    return upper-lower


def check_forbidden_patterns():
    for q, lo, hi, pattern in [
        (7, ZERO, J/2, [(0, 0), (1, 0), (2, 0), (5, 1), (6, 2)]),
        (5, J/2, J, [(0, 0), (1, 0), (3, 1), (4, 2)]),
    ]:
        support = {i for i, arc in pattern}
        assert all(any(x != y and (2*y-x) % q in support for x in support)
                   for y in support)
        # Width is a minimum of affine functions minus a maximum of affine
        # functions, hence concave in u and bounded below by endpoint values.
        assert min(phase_width(u, q, pattern) for u in (lo, hi)) > Fraction(1, 100)


if __name__ == '__main__':
    count = check_axes()
    check_spare_tail()
    check_forbidden_patterns()
    print(f"Certified the unique interior axis on {count} primary intervals.")
    print("Certified the spare tail interval and uniform overshoot charge.")
    print("Certified a deletion of at least 1/100 per reversed fibre.")
