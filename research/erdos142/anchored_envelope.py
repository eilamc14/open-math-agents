"""Certify a primary-midpoint envelope with the signed lower band and tail fixed.

The assumed anchors are the open lower cells and the two open upper cells
at offsets G < u < R. A candidate is excluded if it can complete an
upward primary midpoint with two anchor points. The calculation only
claims a containment up to area-zero boundaries.
"""

from itertools import combinations_with_replacement, product

from three_dim.verify_sumset import (
    B, G, HALF, R, U, V, Surd, area, box, fibre, hull, left_width,
    right_width, source_pieces, subtract,
)

ZERO = Surd(0)
ONE = Surd(1)
TILE = [(ZERO, -HALF), (ONE, -HALF), (ONE, HALF), (ZERO, HALF)]


def overlaps_in_both_coordinates(left, right):
    return (
        left[0] < right[1] and right[0] < left[1]
        and left[2] < right[3] and right[2] < left[3]
    )


def subtract_all(pieces, cuts):
    for cut in cuts:
        bounds = box(cut)
        pieces = [
            part for piece in pieces
            for part in (subtract(piece, cut)
                         if overlaps_in_both_coordinates(box(piece), bounds)
                         else [piece])
        ]
    return pieces


def primary_cuts(anchors):
    """Minkowski polygons for a candidate center or a candidate endpoint."""
    cuts = set()
    tile_bounds = box(TILE)

    def add(polygon):
        if overlaps_in_both_coordinates(box(polygon), tile_bounds):
            cuts.add(tuple(polygon))

    for first, last in combinations_with_replacement(anchors, 2):
        sums = hull((s + u, t + v)
                    for (s, t), (u, v) in product(first, last))
        for j in (-1, 0, 1):
            add([((s + 1) / 2, (t + j) / 2) for s, t in sums])

    for center, endpoint in product(anchors, repeat=2):
        differences = hull((2 * s - u, 2 * t - v)
                           for (s, t), (u, v) in product(center, endpoint))
        for j in (-1, 0, 1):
            add([(s - 1, t - j) for s, t in differences])

    return sorted(cuts, key=lambda polygon: (area(polygon), polygon), reverse=True)


def upper_envelope():
    """Positive and negative angular components below the anchored upper tail."""
    def positive(u):
        r = right_width(u)
        return r, min(HALF - left_width(u), r + right_width(HALF))

    def negative(u):
        return right_width(u) - HALF + B * (G - u), -left_width(u)

    # The two affine upper bounds of the positive component meet at U.
    assert HALF - left_width(U) == right_width(U) + right_width(HALF)
    return [
        hull((HALF + u, t) for u in (lo, hi) for t in positive(u))
        for lo, hi in ((ZERO, U), (U, G))
    ] + [hull((HALF + u, t) for u in (ZERO, G) for t in negative(u))]


def lower_extra_envelope():
    """Possible extra lower points at heights R < s < 1/2."""
    return hull(
        (s, t) for s in (R, HALF)
        for t in (-left_width(s), right_width(s) - HALF)
    )


def verify():
    pieces = source_pieces()
    anchors = [pieces[i] for i in (0, 1, 6, 11)]
    cuts = primary_cuts(anchors)
    possible_extras = subtract_all([TILE], anchors + cuts)
    upper = upper_envelope()
    lower = lower_extra_envelope()
    assert not subtract_all(possible_extras, upper + [lower])

    # Above V and below G, the two upper envelope components are the
    # original fibres. The identities are affine throughout this band.
    assert U <= V <= G
    for u in (V, G):
        assert fibre(HALF + u, "positive") == (
            right_width(u), HALF - left_width(u)
        )
        assert fibre(HALF + u, "negative") == (
            right_width(u) - HALF + B * (G - u), -left_width(u)
        )

    # The lower anchors already have width 1/2 throughout the only
    # band where geometrical extras are possible. A separate strict
    # angular height cap of 1/2 thus excludes additional area there.
    for s in (R, HALF):
        lo, hi = fibre(s, "lower")
        assert hi - lo == HALF

    print(f"Verified the retained-anchor envelope using {len(cuts)} exact primary cuts.")
    print("Free upper offsets lie below G. Lower extras can occur only above R.")


if __name__ == "__main__":
    verify()
