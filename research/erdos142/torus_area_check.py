"""Check the two-cutoff torus area by independent rational polygon clipping."""

from fractions import Fraction


def clipped_area(halfplanes):
    """Intersect the unit square with A*x+B*y >= C and apply the shoelace formula."""
    square = [(0, 0), (1, 0), (1, 1), (0, 1)]
    polygon = [(Fraction(x), Fraction(y)) for x, y in square]
    for a, b, c in halfplanes:
        clipped = []
        for start, end in zip(polygon, polygon[1:] + polygon[:1]):
            left = a * start[0] + b * start[1] - c
            right = a * end[0] + b * end[1] - c
            if left >= 0:
                clipped.append(start)
            if left * right < 0:
                fraction = left / (left - right)
                clipped.append(tuple(x + fraction * (y - x) for x, y in zip(start, end)))
        polygon = clipped
    edges = zip(polygon, polygon[1:] + polygon[:1])
    double_area = sum((x * v - y * u for (x, y), (u, v) in edges), Fraction(0))
    return abs(double_area) / 2


def polygon_area(t, v):
    half = Fraction(1, 2)
    middle = t + half
    upper = (1 + t + v) / 2
    first = [(1, 0, half), (1, 1, t), (-1, -1, -middle)]
    second = [(1, 0, half), (0, -1, -half), (1, 1, middle), (-1, -1, -upper)]
    third = [(-1, 0, -half), (0, 1, half), (2, 1, 3 * half), (1, 1, v), (-1, -1, -upper)]
    return sum(map(clipped_area, [first, second, third]))


def integrated_area(d, h):
    v = 1 + d + h
    upper = min(Fraction(5, 4) + d + h / 2, Fraction(3, 2))

    def decreasing_slice(a, b):
        return ((Fraction(3, 2) - a) ** 2 - (Fraction(3, 2) - b) ** 2) / 2

    low = Fraction(1, 8) + d / 2 - d * d / 2
    left = decreasing_slice(v, upper)
    if v <= Fraction(5, 4):
        rising = (Fraction(1, 4) ** 2 - (v - 1) ** 2) / 2
        left = rising + decreasing_slice(Fraction(5, 4), upper)
    return low + decreasing_slice(1 + d, upper) + left


if __name__ == "__main__":
    pairs = 0
    largest = Fraction(0)
    for i in range(25):
        d = Fraction(i, 96)
        t = Fraction(1, 2) + d
        for j in range(49 - i):
            h = Fraction(j, 96)
            v = 1 + d + h
            area = polygon_area(t, v)
            assert area == integrated_area(d, h), (t, v, area)
            largest = max(largest, area)
            pairs += 1
    assert largest == Fraction(7, 24)
    print(f"{pairs} exact comparisons passed. Largest grid area: {largest}.")
