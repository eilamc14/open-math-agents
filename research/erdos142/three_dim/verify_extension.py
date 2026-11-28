"""Verify a uniform extension of the joint angular profile in Q(sqrt(2)).

Run python3 verify_extension.py. No third-party packages are needed.

The lower angular set Q is the original A plus two wedges with s > R.
Adding these wedges cannot create an upward angular-primary midpoint:
such a midpoint would be at most 2/3, so its endpoint primary sum would
be at most 1/3. The new points are lower-band points and cannot serve as
the upward midpoint either.

For ordinary primary midpoints with close endpoints in one lower cell,
the old and new fibres lie within a common affine interval of length
1/2. The open interval forces the ordinary angular midpoint. The
published upper-cell argument is unchanged. As in verify_joint.py,
one can trim small neighborhoods of all seams before using the energy.

All areas are computed with closed convex hulls. The actual angular
cells and positive-area gap pieces can be taken open, with no change
to the limiting volume.
"""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product

import verify_joint as seed
from verify_construction import approximate, square_gap_area
from verify_sumset import SQUARE, area, box, hull, possible, subtract

S = seed.S


def original_cells():
    lower = list(seed.side_data(seed.lo, seed.low, [(0, 1, 2, 0, 0)]))
    upper = list(
        seed.side_data(
            seed.up,
            seed.upp,
            [(2, 0, 4, F(1, 4), F(1, 2)), (3, 1, 4, F(-1, 4), F(1, 2))],
        )
    )
    bottom = [1 + S(F(value + 10, 10**6)) for value in seed.cbottom]
    top = [1 + S(F(value - 10, 10**6)) for value in seed.ctop]
    target = [
        hull([(a, bottom[i]), (b, bottom[i + 1]), (a, top[i]), (b, top[i + 1])])
        for i, (a, b) in enumerate(zip(seed.cn, seed.cn[1:]))
    ]
    return lower, upper, target


def wedge(cell, extend_left):
    """The added region up to an affine half-width bound."""
    left, right = min(x for x, _ in cell), max(x for x, _ in cell)
    corners = []
    for x in (left, right):
        ys = [y for sx, y in cell if sx == x]
        low, high = min(ys), max(ys)
        new = (high - F(1, 2), low) if extend_left else (high, low + F(1, 2))
        corners.extend((x, y) for y in new)
    return hull(corners)


def remove_differences(wedges, target, original):
    """Remove C−A on the torus by exact convex polygon subtraction."""
    for c, a in product(target, original):
        raw = hull((x - u, y - v) for (x, y), (u, v) in product(c, a))
        for i, j in product((-1, 0, 1), (-2, -1, 0, 1, 2)):
            translated = [(x + i, y + j) for x, y in raw]
            tb = box(translated)
            wedges = [
                piece
                for w in wedges
                for piece in (subtract(w, translated) if possible(box(w), tb) else [w])
            ]
    return wedges


def signed_sums(cells):
    """All lifts of Q+Q meeting the open unit tile."""
    for a, b in combinations_with_replacement(cells, 2):
        raw = hull((x + u, y + v) for (x, y), (u, v) in product(a, b))
        for i, j in product((0, 1), repeat=2):
            translated = [(x - i, y + j) for x, y in raw]
            x0, x1, y0, y1 = box(translated)
            if x0 < 1 and x1 > 0 and y0 < 1 and y1 > 0:
                yield translated


def main():
    seed.main()
    lower, upper, target = original_cells()
    original = lower + upper
    extras = remove_differences(
        [wedge(lower[1], extend_left=True), wedge(lower[2], extend_left=False)],
        target,
        original,
    )
    # Pairs of extra points also miss the old target by their first coordinate.
    assert extras
    assert all(F(5, 12) < x <= F(1, 2) for p in extras for x, _ in p)
    assert all(
        0 <= x <= F(2, 3) and -F(1, 2) < y < F(1, 2)
        for p in original + extras
        for x, y in p
    )

    lower_area = sum(map(area, original), S(0))
    gain = sum(map(area, extras), S(0))
    original_target_area = sum(map(area, target), S(0))
    uniform_volume = (lower_area + gain) / 2 + original_target_area / 4
    assert uniform_volume > F(1527275, 10**7)

    # Optimize the upper angular layer within this half-square.
    x, y = S(F(1, 3)), S(F(57069, 10**6))
    assert all(
        x <= u <= x + F(1, 2) and y <= v <= y + F(1, 2) for p in target for u, v in p
    )
    sums = list(signed_sums(original + extras))
    upper_area = square_gap_area(sums, x, y)
    volume = (lower_area + gain) / 2 + upper_area / 4
    assert volume == S(
        F(28013255962248284535814566282347, 489286260578517750286960000000000),
        F(297295295805373383805595111808059, 4403576345206659752582640000000000),
    )
    assert volume >= uniform_volume

    # The complement on the full torus bounds every possible upper angular set
    # above this fixed lower section, irrespective of its midpoint energy.
    gap = [SQUARE]
    for polygon in sums:
        polygon_box = box(polygon)
        gap = [
            part
            for piece in gap
            for part in (
                subtract(piece, polygon)
                if possible(box(piece), polygon_box)
                else [piece]
            )
        ]
    unrestricted_area = sum(map(area, gap), S(0))
    ceiling = (lower_area + gain) / 2 + unrestricted_area / 4
    assert volume <= ceiling < F(153283, 10**6)
    print("Fixed lower section volume ceiling:", approximate(ceiling))
    print("Added angular area:", approximate(gain))
    print("Volume with the old upper fibre:", approximate(uniform_volume))
    print("Optimized upper angular area:", approximate(upper_area))
    print("Optimized block volume:", approximate(volume))
    print("Exact optimized volume:", volume.rational, "+", volume.radical, "* sqrt(2)")


if __name__ == "__main__":
    main()
