"""Verify the joint angular profile and its three-dimensional block volume.

Run python3 verify_joint.py here. Only the standard library and the adjacent
exact polygon modules are needed. All checks are in Q(sqrt(2)).

At primary height s in (0, 1/2), A has interval (-L/2, W/2).
At height 1/2 + u, A has the two intervals centered at +1/4 and
-1/4, with left/right widths (V, P)/4 and (M, U)/4 respectively.
Cell seams and angular endpoints are omitted.

The two lower/lower inequalities keep the angular difference
t_x + t_z - 2*t_y strictly between successive integers at an upward
primary midpoint. For a positive upper endpoint in a lower/upper
pair, the deviation from the nominal centers lies in (-3/4, 1/4).
For a negative upper endpoint it lies in (-1/4, 3/4). The four
lower/upper inequalities exclude all corresponding integer differences.
Two upper endpoints cannot have an upward primary midpoint.

For the ordinary primary case, trim away small neighborhoods of all
cell seams. When primary endpoints are sufficiently close, all three
points are in one cell. On a lower cell use e = 2*t. The width strictness
makes e_y - (e_x + e_z)/2 an integer in (-1, 1), hence zero, for close
heights. On an upper cell use e = 2*(t - center of its signed arc).
Same-sign endpoints likewise give zero. Opposite-sign endpoints give a
half-integer in (-1, 1). The strict local bound P+U+2*max(V,M)<2
rules out -1/2 at equal heights and, by uniform continuity on each
closed cell, at sufficiently close heights. Thus e_y >= (e_x + e_z)/2
in all close cases. The decreasing energy (e - 2)^2 then gives a
quadratic angular gap. A sufficiently large multiple of s^2 pays for
all remaining ordinary primary cases and downward primary midpoints.

The outer block uses A below 1/2 and the doubling preimage of C between
1/2 and 3/4. Any upward outer midpoint would require an angular sum
from A+A in C. The intersection check uses closed polygon hulls.
An intersection between the actual open sets would have positive area,
so zero area suffices. C lies in an open translated half-square, whose
ordinary lift supports the squared-norm energy on the upper layer.
See ThreeDimensionalBlock.md for combining the two angular energies.
"""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from verify_sumset import Surd, R, V, J, area, hull, clipping, edges, box, possible
from verify_construction import approximate

S = Surd
lo = list(map(S.promote, [0, R, F(12, 25), F(1, 2)]))
up = list(map(S.promote, [0, J, V, F(1, 6)]))
cn = list(map(S.promote, [F(1, 3), F(380315, 10**6), R, S(F(1, 2)) + V, F(5, 6)]))

# Values at the left and right ends of each primary cell, in millionths.
# Lower columns are L, W. Upper columns are P, U, V, M.
lowraw = [
    [185723, 754360, -66039, 206127],
    [754360, 755289, 206127, 244711],
    [834974, 862026, 165026, 137974],
]
uppraw = [
    [-484681, -352604, 628553, 352604, 928064, 1000000, 724051, 1000000],
    [-352604, -278554, 352604, 197891, 1000000, 925950, 1000000, 925950],
    [-278554, -268883, 197891, 177685, 925950, 916279, 925950, 916279],
]
cbottom = [-942931, -942931, -929956, -852658, -796290]
ctop = [-442931, -442931, -470042, -631540, -749309]


def decode(rows):
    # Move each rounded endpoint inward by ten millionths.
    return [[S(F(v, 10**6) - F(1, 100000)) for v in row] for row in rows]


low, upp = decode(lowraw), decode(uppraw)


def width(knots, rows, i, j, x):
    a, b = knots[i : i + 2]
    v, w = rows[i][2 * j : 2 * j + 2]
    return v + (w - v) * (x - a) / (b - a)


def vertices(x0, x1, y0, y1, z0, z1):
    for x, y in product((x0, x1), (y0, y1)):
        if z0 <= x + y <= z1:
            yield x, y
    for z in (z0, z1):
        for x in (x0, x1):
            if y0 <= z - x <= y1:
                yield x, z - x
        for y in (y0, y1):
            if x0 <= z - y <= x1:
                yield z - y, y


def side_data(knots, rows, components):
    for i, (a, b) in enumerate(zip(knots, knots[1:])):
        for l, r, den, xc, shift in components:
            lower0, lower1 = (-rows[i][2 * l + j] / den + xc for j in (0, 1))
            upper0, upper1 = (rows[i][2 * r + j] / den + xc for j in (0, 1))
            poly = hull(
                [
                    (a + shift, lower0),
                    (b + shift, lower1),
                    (a + shift, upper0),
                    (b + shift, upper1),
                ]
            )
            assert lower0 <= upper0 and lower1 <= upper1
            assert area(poly) > 0
            yield poly


def main():
    for i in range(len(low)):
        for x in lo[i : i + 2]:
            assert 0 < sum(width(lo, low, i, j, x) for j in (0, 1)) < 1
    for i in range(len(upp)):
        for x in up[i : i + 2]:
            P, U, Vv, M = [width(up, upp, i, j, x) for j in range(4)]
            assert all(-1 < t < 1 for t in (P, U, Vv, M))
            assert P + Vv > 0 and U + M > 0 and P + U + 2 * max(Vv, M) < 2
    for k, (z0, z1) in enumerate(zip(up, up[1:])):
        for i, (x0, x1) in enumerate(zip(lo, lo[1:])):
            for j, (y0, y1) in enumerate(zip(lo, lo[1:])):
                if x1 + y1 <= 2 * z0 or x0 + y0 >= 2 * z1:
                    continue
                for x, y in vertices(x0, x1, y0, y1, 2 * z0, 2 * z1):
                    z = (x + y) / 2
                    P, U, Vv, M = [width(up, upp, k, w, z) for w in range(4)]
                    for w, cap in [(0, max(P, U)), (1, max(Vv, M))]:
                        assert (
                            width(lo, low, i, w, x) + width(lo, low, j, w, y) + cap <= 1
                        )
            for j, (y0, y1) in enumerate(zip(up, up[1:])):
                if x1 + y1 <= 2 * z0 - F(1, 2) or x0 + y0 >= 2 * z1 - F(1, 2):
                    continue
                for x, y in vertices(
                    x0, x1, y0, y1, 2 * z0 - F(1, 2), 2 * z1 - F(1, 2)
                ):
                    z = (x + y + F(1, 2)) / 2
                    P, U, Vv, M = [width(up, upp, k, w, z) for w in range(4)]
                    Pj, Uj, Vj, Mj = [width(up, upp, j, w, y) for w in range(4)]
                    L, W = [width(lo, low, i, w, x) for w in range(2)]
                    assert Pj + 2 * W + 2 * max(Vv, M) <= 1
                    assert Mj + 2 * L + 2 * max(P, U) <= 1
                    assert Vj + 2 * L + 2 * max(P, U) <= 3
                    assert Uj + 2 * W + 2 * max(Vv, M) <= 3
    cells = [
        *side_data(lo, low, [(0, 1, 2, 0, 0)]),
        *side_data(
            up, upp, [(2, 0, 4, F(1, 4), F(1, 2)), (3, 1, 4, F(-1, 4), F(1, 2))]
        ),
    ]
    # A lives in [0,1) x (-1/2,1/2), hence its lifted sums lie in
    # [0,2) x (-1,1). These four shifts exhaust all possible intersections
    # with the interior of the unit tile where C is tested.
    assert all(0 <= x < 1 and -F(1, 2) < y < F(1, 2) for cell in cells for x, y in cell)
    sum_polygons = []
    for left, right in combinations_with_replacement(cells, 2):
        raw_sum = hull((x + u, y + v) for (x, y), (u, v) in product(left, right))
        for i, j in product((0, 1), repeat=2):
            sum_polygons.append([(x - i, y + j) for x, y in raw_sum])
    bottom = [S(F(v, 10**6) + F(1, 100000)) for v in cbottom]
    top = [S(F(v, 10**6) - F(1, 100000)) for v in ctop]
    assert len(cn) == len(bottom) == len(top)
    assert cn[-1] - cn[0] <= F(1, 2)
    assert max(top) - min(bottom) < F(1, 2)
    assert 0 < cn[0] < cn[-1] < 1
    assert all(-1 < a < b < 0 for a, b in zip(bottom, top))
    cparts = []
    for i, (a, b) in enumerate(zip(cn, cn[1:])):
        cparts.append(
            hull(
                [
                    (a, bottom[i] + 1),
                    (b, bottom[i + 1] + 1),
                    (a, top[i] + 1),
                    (b, top[i + 1] + 1),
                ]
            )
        )
    for summed in sum_polygons:
        for c in cparts:
            if not possible(box(summed), box(c)):
                continue
            overlap = c
            for a, b in edges(summed):
                overlap = clipping(overlap, a, b)
            assert area(overlap) == 0
    ca = sum(map(area, cparts), S(0))
    aa = sum(map(area, cells), S(0))
    volume = aa / 2 + ca / 4
    expected_volume = S(F(1007287571963, 5600000000000), F(-108271, 5600000))
    assert volume == expected_volume
    assert volume > F(15252, 100000)
    print("A=", approximate(aa), "C=", approximate(ca), "volume=", approximate(volume))
    print(volume.rational, volume.radical)


if __name__ == "__main__":
    main()
