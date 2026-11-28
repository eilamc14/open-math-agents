"""Compute the possible positive-area additions to the three EHPS polygons.

All polygon vertices and clipping operations use rational arithmetic. Polygons
have counterclockwise vertex order. Pieces of zero area can be discarded
because the theorem bounds planar Lebesgue measure.
"""
from fractions import Fraction as F
from itertools import product


def orientation(a, b, point):
    return ((b[0] - a[0]) * (point[1] - a[1])
            - (b[1] - a[1]) * (point[0] - a[0]))


def convex_hull(points):
    ordered = sorted(set(points))

    def boundary(sequence):
        chain = []
        for point in sequence:
            while len(chain) >= 2 and orientation(chain[-2], chain[-1], point) <= 0:
                chain.pop()
            chain.append(point)
        return chain[:-1]

    return boundary(ordered) + boundary(reversed(ordered))


def edges(polygon):
    return zip(polygon, polygon[1:] + polygon[:1])


def clip(polygon, a, b):
    """Intersect with the half-plane on the left of the oriented line ab."""
    result = []
    for start, end in edges(polygon):
        s, t = orientation(a, b, start), orientation(a, b, end)
        if s >= 0:
            result.append(start)
        if s * t < 0:
            result.append(tuple(x + (y - x) * s / (s - t)
                                for x, y in zip(start, end)))
    return result


def area(polygon):
    return sum((x * v - y * u for (x, y), (u, v) in edges(polygon)), F(0)) / 2


def subtract(polygon, excluded):
    """Yield the pieces cut off successively by the excluded polygon's edges."""
    for a, b in edges(excluded):
        outside = clip(polygon, b, a)
        if area(outside) > 0:
            yield outside
        polygon = clip(polygon, a, b)
        if area(polygon) == 0:
            break


def midpoint_region(left, right, wrap):
    a, b = wrap
    return convex_hull(((x + u + a) / 2, (y + v + b) / 2)
                       for (x, y), (u, v) in product(left, right))


def endpoint_region(center, opposite, wrap):
    a, b = wrap
    return convex_hull((2 * x - u - a, 2 * y - v - b)
                       for (x, y), (u, v) in product(center, opposite))


def main():
    square = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    half = F(1, 2)
    # Each triple (a,b,c) imposes ax+by >= c.
    systems = [
        [(1, 0, half), (1, 1, F(2, 3)), (-1, -1, -F(7, 6))],
        [(1, 0, half), (0, -1, -half), (1, 1, F(7, 6)), (-1, -1, -F(17, 12))],
        [(-1, 0, -half), (0, 1, half), (1, 1, F(7, 6)),
         (-1, -1, -F(17, 12)), (2, 1, F(3, 2))],
    ]
    polygons = []
    for system in systems:
        polygon = square
        for a, b, c in system:
            origin = (c / a, F(0)) if a else (F(0), c / b)
            along = (origin[0] + b, origin[1] - a)
            polygon = clip(polygon, origin, along)
        polygons.append(convex_hull(polygon))
    assert sum(map(area, polygons)) == F(7, 24)

    wraps = [(1, 0), (0, 1), (1, 1)]
    excluded = list(polygons)
    for region, wrap, first, second in product(
            [midpoint_region, endpoint_region], wraps, polygons, polygons):
        excluded.append(region(first, second, wrap))
    remaining = [square]
    for forbidden in excluded:
        remaining = [part for polygon in remaining for part in subtract(polygon, forbidden)]

    assert len(remaining) == 1
    triangle = convex_hull(remaining[0])
    assert set(triangle) == {(F(1, 6), F(1)), (F(1, 4), F(1)), (F(1, 3), F(5, 6))}
    assert area(triangle) == F(1, 144)

    enlarged = polygons + [triangle]
    for wrap, left, center, right in product(wraps, enlarged, enlarged, enlarged):
        possible_midpoints = midpoint_region(left, right, wrap)
        for a, b in edges(center):
            possible_midpoints = clip(possible_midpoints, a, b)
        assert area(possible_midpoints) == 0
    print("Original area 7/24. Only the triangle of area 1/144 survives polygon subtraction.")


if __name__ == "__main__":
    main()
