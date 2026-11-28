"""Exact plateau model for the continuous split, glue and digit inequalities.

The synthetic profile f is linear between the displayed knots and has
slope 1/55 thereafter. It equals one throughout [34, 55]. The finite
checks below establish, for all nonnegative real a,b,t and integers w>=1,

    f(a+b) <= f(a)+f(b)
    f(2*max(a,b)+min(a,b)) >= f(a)+f(b)
    f((2*w-1)*t) >= R(w)*f(t),

where R(w) is the 3-AP-free interval maximum. This verifies an abstract
profile obeying these inequalities.
"""

from fractions import Fraction as Q
from itertools import product

KNOTS = (
    (0, 0), (2, 1), (3, 1), (5, 2), (8, 2), (10, 3), (11, 3),
    (13, 4), (21, 4), (23, 5), (24, 5), (26, 6), (29, 6),
    (31, 7), (32, 7), (34, 8), (55, 8), (59, 9), (65, 10),
    (102, 16), (110, 16),
)
DENSITY_FACTOR = Q(55, 16)
SITES = tuple(x for x, _ in KNOTS)
T = SITES[-1]
SLOPE = Q(1, 55)
INTERCEPT = Q(KNOTS[-1][1], 8) - SLOPE*T


def f(t):
    """Interpolate the knots, whose ordinates store eight times f."""
    assert t >= 0
    for (a, u), (b, v) in zip(KNOTS, KNOTS[1:]):
        if t <= b:
            return Q(u, 8) + Q(v-u, 8*(b-a))*(t-a)
    return SLOPE*t + INTERCEPT


def finite_roth(length):
    """Build all free sets on increasing integer sites."""
    free = [()]
    for endpoint in range(length):
        free += [
            points + (endpoint,)
            for points in free
            if all(2*middle-start != endpoint
                   for i, middle in enumerate(points)
                   for start in points[:i])
        ]
    return max(map(len, free))


def split_vertices():
    """Partition [0,T]^2 by x=a, y=b and x+y=c for all knot sites."""
    vertices = set(product(SITES, repeat=2))
    for a, c in product(SITES, repeat=2):
        b = c-a
        if 0 <= b <= T:
            vertices.update(((a,b), (b,a)))
    return vertices


def glue_vertices():
    """Partition the triangle 0<=b<=a<=T by a,b,2a+b at the knots."""
    vertices = {(a,b) for a,b in product(SITES, repeat=2) if b <= a}
    for x, c in product(SITES, repeat=2):
        b = c-2*x
        if 0 <= b <= x:
            vertices.add((x,b))
        a = Q(c-x, 2)
        if x <= a <= T:
            vertices.add((a,x))
    vertices.update((Q(c,3),Q(c,3)) for c in SITES)
    return vertices


def verify():
    assert f(0) == 0 and f(34) == f(55) == 1
    assert all(u <= v for (_,u),(_,v) in zip(KNOTS,KNOTS[1:]))
    # Linear interpolation gives the envelope up to T. On the tail,
    # the lower envelope is equivalent to INTERCEPT >= 0, and the
    # upper one follows from its value at T and the smaller slope.
    assert all(SLOPE*t <= f(t) <= DENSITY_FACTOR*SLOPE*t for t in SITES)
    assert SLOPE > 0 and 0 <= INTERCEPT <= SLOPE*T

    split = split_vertices()
    glue = glue_vertices()
    # Each difference is affine on a cell of the indicated arrangement.
    assert all(f(a+b) <= f(a)+f(b) for a,b in split)
    assert all(f(2*a+b) >= f(a)+f(b) for a,b in glue)

    # For split, if a>=T then f(a+b)-f(a)=SLOPE*b<=f(b).
    # For glue with a>=T>=b, f(2*a+b)-f(a)-f(b) is increasing in a,
    # so the case a=T suffices and was checked on the triangle edge.
    # For a>=b>=T this difference is SLOPE*a-INTERCEPT>=0.

    small = tuple(finite_roth(n) for n in range(15))
    assert small == (0,1,2,2,3,4,4,4,4,5,5,6,6,7,8)
    # For w = 8k+r, the length-eight split gives
    # 2w-1 - (55/16)R(w) >= (9/4)k + (2r-1 - (55/16)R(r)).
    assert 16 - 4*DENSITY_FACTOR == Q(9,4)
    assert min(2*r-1-DENSITY_FACTOR*small[r] for r in range(8)) >= -Q(19,4)
    assert 3*Q(9,4) - Q(19,4) >= 0
    # Thus the envelope proves the digit inequality for w>=24.
    # For 15<=w<=23 the same bound works except at w=21, where
    # R(21) <= R(10)+R(11) by the split inequality for R itself.
    for w in range(15,24):
        k,r = divmod(w,8)
        upper = small[10]+small[11] if w==21 else 4*k+small[r]
        assert 2*w-1 >= DENSITY_FACTOR*upper
    # For w=1 it is equality. In any other remaining case the
    # difference is affine between knots of f(t) and f((2w-1)t).
    # Beyond T it has nonnegative slope because 2w-1 >= R(w).
    digit_checks = 0
    for w in range(2,15):
        factor = 2*w-1
        if factor >= DENSITY_FACTOR*small[w]:
            continue
        assert factor >= small[w]
        vertices = set(SITES) | {Q(t,factor) for t in SITES}
        assert all(f(factor*t) >= small[w]*f(t) for t in vertices)
        digit_checks += len(vertices)

    print("Verified the [34, 55] plateau with density factor 55/16.")
    print(f"Checked {len(split)} split, {len(glue)} glue, and {digit_checks} digit vertices.")


if __name__ == "__main__":
    verify()
