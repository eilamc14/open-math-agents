"""Verify exact areas for the three-dimensional two-layer construction.

The lower layer uses a height-truncated copy of Deldor14's oriented
polygon, with the original area profile optimized by CubeJerry. See
verify_sumset.py for the source formulas and exact arithmetic.

The upper angular layer pulls back the part of a translated half-square
outside the lower angular sumset. Doubling preserves measure under
preimages. The slice areas are weighted by vertical lengths 1/2 and 1/4.
Cell and polygon boundaries have zero area, so the clipping calculation
also applies when using only open cells and complements of closed sums.

Run with Python 3. No packages or data files are needed.
"""

from fractions import Fraction
from math import sqrt

from verify_sumset import Surd, area, box, clipping, hull, possible
from verify_sumset import source_pieces, subtract, sums


def truncated_polygon(cutoff):
    """The closed cells of the oriented polygon below a given primary height."""
    a, b = (cutoff, Surd(0)), (cutoff, Surd(1))
    pieces = []
    for cell in source_pieces():
        clipped = hull(clipping(cell, a, b))
        if area(clipped) > 0:
            pieces.append(clipped)
    return pieces


def half_square(x, y):
    """A closed half-square lying inside the chosen fundamental tile."""
    half = Surd(Fraction(1, 2))
    if not (0 <= x <= half and 0 <= y <= half):
        raise ValueError("square must fit in the fundamental tile")
    return [(x, y), (x + half, y), (x + half, y + half), (x, y + half)]


def square_gap_area(sum_polygons, x, y):
    """Area of a half-square after removing the closed angular sumset."""
    remaining = [half_square(x, y)]
    for polygon in sum_polygons:
        polygon_box = box(polygon)
        updated = []
        for piece in remaining:
            if possible(box(piece), polygon_box):
                updated.extend(subtract(piece, polygon))
            else:
                updated.append(piece)
        remaining = updated
        if not remaining:
            break
    return sum(map(area, remaining), Surd(0))


def area_at(cutoff, x, y):
    lower = truncated_polygon(Surd.promote(cutoff))
    low_area = sum(map(area, lower), Surd(0))
    upper_area = square_gap_area(sums(lower), Surd.promote(x), Surd.promote(y))
    return low_area, upper_area, low_area / 2 + upper_area / 4


def approximate(value):
    return float(value.rational) + float(value.radical) * sqrt(2)


def main():
    cutoff, x = Fraction(2, 3), Fraction(1, 3)
    y = Surd(Fraction(-23, 98), Fraction(16, 49))
    low_area, upper_area, volume = area_at(cutoff, x, y)
    expected_volume = Surd(Fraction(131, 392), Fraction(-2419, 18816))
    if volume != expected_volume:
        raise ValueError("unexpected value of the exact clipping calculation")
    planar_product = Surd(Fraction(17, 56), Fraction(-3, 28))
    if volume <= planar_product:
        raise ValueError("the certified volume does not improve the planar product")
    print(f"Cutoff {cutoff}; square begins at ({x}, {y})")
    for label, value in (
        ("lower angular area", low_area),
        ("upper angular area", upper_area),
        ("three-dimensional limiting volume", volume),
        ("gain", volume - planar_product),
    ):
        print(
            f"{label}: {value.rational} + ({value.radical}) sqrt(2) = {approximate(value):.15f}"
        )


if __name__ == "__main__":
    main()
