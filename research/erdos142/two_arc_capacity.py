"""Check reflection capacities and the tail pairing exactly in Q(sqrt(2))."""
from itertools import combinations, combinations_with_replacement, product

from three_dim.verify_sumset import B, G, HALF, J, R, V, Surd, left_width, right_width

ZERO = Surd(0)
C = right_width(HALF)


def overlap(intervals, axis):
    """Circular overlap with the image under x -> axis-x, for 0 <= axis <= 2."""
    return sum((
        max(ZERO, min(b, axis + j - c) - max(a, axis + j - d))
        for (a, b), (c, d), j in product(intervals, intervals, range(-2, 3))
    ), ZERO)


def intervals(u):
    g = B * (G - u)
    return [(ZERO, C), (HALF + g, HALF + g + B*G)]


def axes(u):
    endpoints = [x for pair in intervals(u) for x in pair]
    return [x+y for x,y in combinations_with_replacement(endpoints, 2)]


def verify_capacity():
    # Relative order of translated endpoint sums determines every overlap
    # formula at every candidate reflection. Each sum is affine in u.
    ends = list(zip(axes(ZERO), axes(J)))
    knots = {ZERO, J}
    for (a,b),(c,d) in combinations(ends, 2):
        for shift in range(-2,3):
            first, last = a-c-shift, b-d-shift
            if first * last < 0:
                knots.add(J * first/(first-last))
    for u in knots:
        mask = intervals(u)
        width = sum((y-x for x,y in mask), ZERO)
        old = HALF - B*(J-u)/2
        values = [width - overlap(mask, c)/2 for c in axes(u)]
        assert max(values) == old
    return len(knots)


def verify_pairing():
    quarter, fifth = Surd(1)/4, Surd(1)/5
    assert G < quarter < J+quarter < V+fifth < G+fifth < R
    for u in (ZERO,J):
        v = u+quarter
        k, g = B*(R-u), B*(G-u)
        assert k >= C and (k-C)+g == 2*B*(R-v)
        assert B*(J-u)/2 <= right_width(u)+left_width(u)
    for u in (V,G):
        v = u+fifth
        a = 2*v-HALF-u
        k, g = B*(R-u), B*(G-u)
        assert 0 < a < R and 0 <= g <= 2*B*(R-v)
        assert HALF-(2*k-g) <= right_width(a)+left_width(a)


if __name__ == "__main__":
    count = verify_capacity()
    verify_pairing()
    print(f"Verified the capacity on {count-1} affine height intervals and both tail pairings.")
