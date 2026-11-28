"""Verify a parallel-edge modification of the signed torus polygon in Q(sqrt(2)).

Use open polygon cells in coordinates (s,t) with 0 < s < 1 and
-1/2 < t < 1/2. In the upper band fold the negative arc by t -> t+1/2.
The folded angular quantity 2*t_folded-1/2 has no positive midpoint
carry at equal primary heights, or when all three primary heights lie
in one of the nonexceptional upper cells and the primary midpoint is ordinary.
"""

from itertools import combinations_with_replacement, product

from three_dim.verify_sumset import (
    B, G, HALF, J, R, U, V, Surd, area, box, clipping, edges, fibre,
    hull, source_pieces,
)

EXCEPTIONAL = 0
UPPER_KNOTS = (Surd(0), J, U, V, G, R)
MODIFIED = (1, 2)


def upper_fibre(u, segment, sign):
    """Return angular endpoints in the original signed coordinates."""
    lower, upper = fibre(HALF + u, "positive" if sign == 1 else "negative")
    if segment in MODIFIED:
        eta = B * min(u - J, V - u) / 2
        upper += eta
        if (segment, sign) in ((1, -1), (2, 1)):
            lower += 2 * eta
    return lower, upper


def folded_fibre(u, segment, sign):
    lower, upper = upper_fibre(u, segment, sign)
    shift = HALF if sign == -1 else Surd(0)
    return lower + shift, upper + shift


def modified_pieces():
    pieces = source_pieces()[:2]
    for sign in (1, -1):
        for index, (lo, hi) in enumerate(zip(UPPER_KNOTS, UPPER_KNOTS[1:])):
            pieces.append(hull(
                (HALF + u, t) for u in (lo, hi) for t in upper_fibre(u, index, sign)
            ))
    return pieces


def overlaps_in_both_coordinates(a, b):
    return a[0] < b[1] and b[0] < a[1] and a[2] < b[3] and b[2] < a[3]


def check_primary(pieces):
    """Exclude primary carry +1 by clipping each possible midpoint hull."""
    bounds = list(map(box, pieces))
    tested = 0
    for first, last in combinations_with_replacement(pieces, 2):
        for angular_carry in (-1, 0, 1):
            midpoint = hull(
                ((x + z + 1) / 2, (t + w + angular_carry) / 2)
                for (x, t), (z, w) in product(first, last)
            )
            mid_bounds = box(midpoint)
            for center, center_bounds in zip(pieces, bounds):
                if not overlaps_in_both_coordinates(mid_bounds, center_bounds):
                    continue
                overlap = midpoint
                for a, b in edges(center):
                    overlap = clipping(overlap, a, b)
                assert area(overlap) == 0
                tested += 1
    return tested


def check_angular():
    # The lower left boundary is the maximum of two affine functions
    # and the right boundary is affine, so real angular midpoints at
    # ordinary primary midpoints belong to the same fibre as the center.
    # The fibre width at most 1/2 then also excludes either carry.
    for s in (Surd(0), R, HALF):
        lower, upper = fibre(s, "lower")
        assert -HALF <= lower <= upper <= HALF
        assert upper - lower <= HALF

    modified_area = Surd(0)
    for index, (lo, hi) in enumerate(zip(UPPER_KNOTS, UPPER_KNOTS[1:])):
        vertex_intervals = []
        for u in (lo, hi):
            p = folded_fibre(u, index, 1)
            n = folded_fibre(u, index, -1)
            # The original, unfolded arcs keep their prescribed signs.
            assert 0 <= p[0] <= p[1] <= HALF
            assert 0 <= n[0] <= n[1] <= HALF
            # Mixed signs make twice the folded midpoint excess a
            # half-integer. The open-fibre upper estimate below makes
            # its least positive value, 1/2, impossible.
            assert 2 * max(p[1], n[1]) - p[0] - n[0] <= HALF
            vertex_intervals.append((p, n))

        if index != EXCEPTIONAL:
            # With one positive and one negative endpoint, twice the
            # folded midpoint excess is a half-integer. The following
            # affine test on the rectangle of endpoint heights bounds
            # it strictly below 1/2 in the open cells. Same-sign
            # endpoints give an integer in (-1,1) because the whole
            # folded range lies in (0,1/2).
            for x, z in product((lo, hi), repeat=2):
                y = (x + z) / 2
                positive_left = folded_fibre(x, index, 1)[0]
                negative_left = folded_fibre(z, index, -1)[0]
                for sign in (1, -1):
                    center_right = folded_fibre(y, index, sign)[1]
                    assert 2 * center_right - positive_left - negative_left <= HALF

        if index not in MODIFIED:
            continue

        # Equal left-edge increments and a common affine right edge
        # extend the mixed-sign inequality from equal heights to any
        # ordinary primary midpoint wholly inside this segment. For
        # same-sign endpoints the folded defect is integral. All folded
        # values are in the open interval (0,1/2), so it must be zero.
        (p_lo, n_lo), (p_hi, n_hi) = vertex_intervals
        assert p_hi[0] - p_lo[0] == n_hi[0] - n_lo[0]
        for p, n in vertex_intervals:
            assert p[1] == n[1]
            assert (p[1] - p[0]) + (n[1] - n[0]) == HALF
        modified_area += (hi - lo) * HALF
    return modified_area


def verify():
    pieces = modified_pieces()
    assert len(pieces) == 12 and all(area(polygon) > 0 for polygon in pieces)
    total_area = sum(map(area, pieces))
    assert total_area == sum(map(area, source_pieces()))
    assert total_area == Surd(17) / 28 - Surd(0, 3) / 14
    modified_area = check_angular()
    assert modified_area == (V - J) / 2
    assert modified_area == HALF - Surd(0, 1) / 3
    exceptional_area = area(pieces[2]) + area(pieces[7])
    assert exceptional_area == J / 2 - B * J * J / 4
    tested = check_primary(pieces)
    print(f"Verified total area {total_area} and modified-band area {modified_area}.")
    print(f"Verified exceptional-band area {exceptional_area}.")
    print(f"Checked {tested} overlapping upward-carry polygon cases.")


if __name__ == "__main__":
    verify()
