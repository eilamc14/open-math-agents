"""Exactly check the one-new-point upward-primary exclusions for the signed polygon."""

from fractions import Fraction
from itertools import product

from three_dim.verify_sumset import (
    B, G, J, R, V, Surd, area, box, hull, possible, right_width, source_pieces, subtract,
)

HALF = Surd(Fraction(1, 2))
SQUARE = [(Surd(0), -HALF), (Surd(1), -HALF), (Surd(1), HALF), (Surd(0), HALF)]


def cut(pieces, polygon):
    bounds = box(polygon)
    return [
        remainder
        for piece in pieces
        for remainder in (subtract(piece, polygon) if possible(box(piece), bounds) else (piece,))
    ]


def carry_loci(pieces, new_midpoint, carry=1):
    """Points forced by two old points at a specified primary carry."""
    result = set()
    for left, right in product(pieces, repeat=2):
        if new_midpoint:
            base = hull(((s + u + carry) / 2, (t + v) / 2)
                        for (s, t), (u, v) in product(left, right))
        else:
            base = hull((2*s - u - carry, 2*t - v)
                        for (s, t), (u, v) in product(left, right))
        if area(base) <= 0:
            continue
        step = HALF if new_midpoint else Surd(1)
        for k in range(-2, 3):
            shifted = tuple((s, t + k * step) for s, t in base)
            if possible(box(shifted), box(SQUARE)):
                result.add(shifted)
    return sorted(result, key=lambda polygon: (area(polygon), polygon), reverse=True)


def verify():
    pieces = source_pieces()
    assert sum(map(area, pieces), Surd(0)) == Surd(Fraction(17, 28), Fraction(-6, 28))
    remainder = [SQUARE]
    for polygon in pieces + carry_loci(pieces, True) + carry_loci(pieces, False):
        remainder = cut(remainder, polygon)

    lower, positive, negative = [], [], []
    for polygon in remainder:
        if all(s <= HALF for s, _ in polygon):
            assert all(R <= s for s, _ in polygon)
            lower.append(polygon)
            continue
        is_positive = all(t >= 0 for _, t in polygon)
        assert is_positive or all(t <= 0 for _, t in polygon)
        for s, t in polygon:
            u = s - HALF
            assert 0 <= u <= V
            if is_positive:
                assert J <= u
            g = B * (G - u)
            w = 2 * (t - right_width(u)) + (0 if is_positive else 1)
            assert HALF + g <= w <= HALF + 2*g
        (positive if is_positive else negative).append(polygon)

    assert (len(lower), len(positive), len(negative)) == (1, 2, 4)
    lower_area = sum(map(area, lower), Surd(0))
    upper_area = sum(map(area, positive + negative), Surd(0))
    total_area = lower_area + upper_area
    assert lower_area == Surd(Fraction(-3, 98), Fraction(113, 4704))
    assert upper_area == Surd(Fraction(-61, 196), Fraction(353, 1568))
    assert total_area == Surd(Fraction(-67, 196), Fraction(293, 1176))
    print("Verified one lower, two upper-positive, and four upper-negative pieces.")
    for label, result in (("Lower", lower_area), ("Upper", upper_area), ("Total", total_area)):
        print(f"{label} remainder area: {result.rational} + ({result.radical})√2")

    uncovered = [SQUARE]
    for polygon in pieces + carry_loci(pieces, False, carry=0):
        uncovered = cut(uncovered, polygon)
    assert not uncovered
    print("Verified ordinary endpoint coverage outside the original polygon up to zero area.")


if __name__ == "__main__":
    verify()
