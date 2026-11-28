"""Verify a directional-cap example and an exact signed-polygon intersection."""

from fractions import Fraction
from itertools import product

from Fiber22 import BLOCK44
from three_dim.verify_sumset import Surd, area, box, clipping, edges, possible, source_pieces

DIGITS = frozenset(divmod(code, 11) for code in BLOCK44)
REMOVED = {(1, 10), (3, 0), (4, 9), (5, 2), (6, 1), (7, 3), (7, 8)}
SHIFT = (Fraction(5, 176), Fraction(1, 44))
EXPECTED = Surd(Fraction(17955813, 8555008), Fraction(-1460421835, 1129261056))


def check_directional_example():
    assert len(DIGITS) == 44 and REMOVED <= DIGITS
    retained = DIGITS - REMOVED
    assert len(retained) == 37
    normals = [(1, b) for b in range(11)] + [(0, 1)]
    counts = [
        sum((a * x + b * y) % 11 == c for x, y in retained)
        for (a, b), c in product(normals, range(11))
    ]
    assert len(counts) == 132 and max(counts) == 5
    assert Surd(Fraction(37, 121)) > Surd(Fraction(17, 28), Fraction(-6, 28))
    print("The 37-cell example meets each affine digit line in at most 5 cells.")


def digit_square(x, y):
    left, right = Surd(Fraction(x, 11)), Surd(Fraction(x + 1, 11))
    lower, upper = Surd(Fraction(y, 11)), Surd(Fraction(y + 1, 11))
    return [(left, lower), (right, lower), (right, upper), (left, upper)]


def polygon_intersection():
    squares = [digit_square(x, y) for x, y in sorted(DIGITS)]
    rectangles = [(square, box(square)) for square in squares]
    result = Surd(0)
    for polygon in source_pieces():
        shifted = [(x + SHIFT[0], y + SHIFT[1]) for x, y in polygon]
        # No other integer translate can meet the open unit square.
        assert all(-1 < x < 2 and -1 < y < 2 for x, y in shifted)
        for i, j in product((-1, 0, 1), repeat=2):
            tile = [(x - i, y - j) for x, y in shifted]
            bounds = box(tile)
            for square, target in rectangles:
                if not possible(bounds, target):
                    continue
                intersection = tile
                for a, b in edges(square):
                    intersection = clipping(intersection, a, b)
                result += area(intersection)
    return result


if __name__ == "__main__":
    check_directional_example()
    value = polygon_intersection()
    assert value == EXPECTED
    assert Surd(Fraction(26992779, 10**8)) < value < Surd(Fraction(26992780, 10**8))
    print(f"Exact intersection area: {value.rational} + ({value.radical})√2")
    print("The area lies strictly between 0.26992779 and 0.26992780.")
