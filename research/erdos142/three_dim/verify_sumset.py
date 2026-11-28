"""Verify the torus sumset of the oriented polygon with exact arithmetic.

The polygon is from Deldor14's verifica_parametro.py, including the factor
1/2 in the upper-arc trim v, and has the area optimized by CubeJerry:

https://github.com/Deldor14/open-math-agents/blob/7cfb0d9031b6d43fbf110d0b131b65c349b43033/research/erdos142-deterministic-shell/verifica_parametro.py
https://github.com/CubeJerry/open-math-agents/blob/50e0981c35948e12cbb9f77a06b22bf19d5eb27f/research/erdos142-20261128/round2/signed-six-width-continuation.md

Run with Python 3. No packages or data files are needed.

Each source cell is open and full-dimensional. Its sum with another open
cell is the interior of the Minkowski sum of their closures. Removing
the vertical subdivision lines changes the polygon only on a null set,
so it preserves every value of its convolution with itself. For the
original open polygon and for the union of open cells, a torus point has
positive convolution exactly when it belongs to the open sumset.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import total_ordering
from itertools import combinations_with_replacement, product


@total_ordering
@dataclass(frozen=True)
class Surd:
    """A rational linear combination of 1 and sqrt(2)."""

    rational: Fraction = Fraction(0)
    radical: Fraction = Fraction(0)

    def __post_init__(self):
        object.__setattr__(self, "rational", Fraction(self.rational))
        object.__setattr__(self, "radical", Fraction(self.radical))

    @staticmethod
    def promote(value):
        return value if isinstance(value, Surd) else Surd(value)

    def __eq__(self, other):
        rhs = self.promote(other)
        return (self.rational, self.radical) == (rhs.rational, rhs.radical)

    def __hash__(self):
        if not self.radical:
            return hash(self.rational)
        return hash((self.rational, self.radical))

    def __neg__(self):
        return Surd(-self.rational, -self.radical)

    def __add__(self, other):
        rhs = self.promote(other)
        return Surd(self.rational + rhs.rational, self.radical + rhs.radical)

    __radd__ = __add__

    def __sub__(self, other):
        return self + -self.promote(other)

    def __rsub__(self, other):
        return self.promote(other) - self

    def __mul__(self, other):
        rhs = self.promote(other)
        a, b = self.rational, self.radical
        c, d = rhs.rational, rhs.radical
        return Surd(a * c + 2 * b * d, a * d + b * c)

    __rmul__ = __mul__

    def __truediv__(self, other):
        rhs = self.promote(other)
        c, d = rhs.rational, rhs.radical
        norm = c * c - 2 * d * d
        return self * Surd(c / norm, -d / norm)

    def __rtruediv__(self, other):
        return self.promote(other) / self

    def __lt__(self, other):
        delta = self - other
        a, b = delta.rational, delta.radical
        if b == 0:
            return a < 0
        if b < 0:
            return a < 0 or a * a < 2 * b * b
        return a < 0 and a * a > 2 * b * b


HALF = Surd(Fraction(1, 2))
H = Surd(0, Fraction(1, 3))
B = 1 / (2 * H)
R = 2 * (1 + H) / 7
G = R / 2
V = (3 - 4 * H) / 7
J = (10 * H - 4) / 7
U = (J + V) / 2

SQUARE = [
    (Surd(0), Surd(0)),
    (Surd(1), Surd(0)),
    (Surd(1), Surd(1)),
    (Surd(0), Surd(1)),
]


def right_width(s):
    return B * (1 - R) * s


def left_width(s):
    return HALF - B * R + B * R * s


def fibre(s, layer):
    if layer == "lower":
        right = right_width(s)
        return -min(left_width(s), HALF - right), right
    u = s - HALF
    right, left = right_width(u), left_width(u)
    f = B * max(Surd(0), U - u)
    g = B * max(Surd(0), G - u)
    v = B * max(Surd(0), V - u) / 2
    if layer == "positive":
        return right, HALF - left - max(f, v)
    return right - HALF + g, -left - v


def edges(poly):
    return zip(poly, poly[1:] + poly[:1])


def cross(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull(points):
    points = sorted(set(points))
    if len(points) < 2:
        return points

    def walk(sequence):
        chain = []
        for point in sequence:
            while len(chain) >= 2 and cross(chain[-2], chain[-1], point) <= 0:
                chain.pop()
            chain.append(point)
        return chain[:-1]

    return walk(points) + walk(points[::-1])


def interpolate(u, v, t):
    return tuple(a + t * (b - a) for a, b in zip(u, v))


def clipping(poly, a, b):
    result = []
    for u, v in edges(poly):
        lo, hi = cross(a, b, u), cross(a, b, v)
        if lo >= 0:
            result.append(u)
        if lo * hi < 0:
            result.append(interpolate(u, v, lo / (lo - hi)))
    return result


def area(poly):
    return sum((x * v - y * u for (x, y), (u, v) in edges(poly)), Surd(0)) / 2


def subtract(poly, cut):
    """Partition the positive-area remainder into convex pieces."""
    for a, b in edges(cut):
        outside = clipping(poly, b, a)
        if area(outside) > 0:
            yield outside
        poly = clipping(poly, a, b)
        if area(poly) <= 0:
            break


def box(poly):
    xs, ys = zip(*poly)
    return min(xs), max(xs), min(ys), max(ys)


def possible(boxa, boxb):
    return not (
        boxa[0] > boxb[1] or boxb[0] > boxa[1] or boxa[2] > boxb[3] or boxb[2] > boxa[3]
    )


def source_pieces():
    lower = [Surd(0), R, HALF]
    upper = [HALF + u for u in [Surd(0), J, U, V, G, R]]
    pieces = []
    for layer, knots in [("lower", lower), ("positive", upper), ("negative", upper)]:
        for a, b in zip(knots, knots[1:]):
            pieces.append(hull((s, t) for s in (a, b) for t in fibre(s, layer)))
    return pieces


def sums(pieces):
    """All relevant translates of the closed Minkowski polygons."""
    polygons = set()
    for a, b in combinations_with_replacement(pieces, 2):
        raw = hull((x + u, y + v) for (x, y), (u, v) in product(a, b))
        for i, j in product((0, 1), repeat=2):
            translated = tuple((x - i, y + j) for x, y in raw)
            xl, xh, yl, yh = box(translated)
            if xl < 1 and 0 < xh and yl < 1 and 0 < yh:
                polygons.add(translated)
    return sorted(polygons, key=lambda p: (area(p), p), reverse=True)


def parametric_interval(a, b, poly, strict):
    """Return the parameter bounds where a+t(b-a) lies in the polygon."""
    lo, hi = Surd(-1), Surd(2)
    for s, t in edges(poly):
        u, v = cross(s, t, a), cross(s, t, b)
        if u == v:
            if u < 0 or (strict and u == 0):
                return None
            continue
        root = -u / (v - u)
        if u < v:
            lo = max(lo, root)
        else:
            hi = min(hi, root)
        if lo > hi or (strict and lo == hi):
            return None
    return lo, hi


def segment_key(a, b):
    return tuple(sorted((a, b)))


def candidate_segments(polygons):
    """After the area check, every missing point lies on one of these edges."""
    values = {segment_key(a, b) for a, b in edges(SQUARE)}
    for poly in polygons:
        for a, b in edges(poly):
            bounds = parametric_interval(a, b, SQUARE, False)
            if bounds is not None:
                lo, hi = max(Surd(0), bounds[0]), min(Surd(1), bounds[1])
                if lo <= hi:
                    values.add(
                        segment_key(interpolate(a, b, lo), interpolate(a, b, hi))
                    )
    return sorted(values)


def uncovered_along(a, b, boxed_polygons):
    sb = box([a, b])
    coverage = []
    for poly, pb in boxed_polygons:
        if possible(sb, pb):
            limits = parametric_interval(a, b, poly, True)
            if limits is not None and limits[1] > 0 and limits[0] < 1:
                coverage.append(limits)
    merged = []
    for lo, hi in sorted(coverage):
        if merged and lo < merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
        else:
            merged.append((lo, hi))
    open_gaps = []
    points = []
    if a == b:
        if not any(lo < 0 < hi for lo, hi in merged):
            points.append(a)
        return open_gaps, points
    breaks = sorted(
        {Surd(0), Surd(1)} | {t for pair in merged for t in pair if 0 < t < 1}
    )
    for u, v in zip(breaks, breaks[1:]):
        t = (u + v) / 2
        if not any(lo < t < hi for lo, hi in merged):
            open_gaps.append(segment_key(interpolate(a, b, u), interpolate(a, b, v)))
    for t in breaks:
        if not any(lo < t < hi for lo, hi in merged):
            points.append(interpolate(a, b, t))
    return open_gaps, points


def verify():
    pieces = source_pieces()
    if any(area(piece) <= 0 for piece in pieces):
        raise ValueError("source cell has empty interior")
    if sum(map(area, pieces)) != Surd(Fraction(17, 28), Fraction(-3, 14)):
        raise ValueError("incorrect source area")

    polygons = sums(pieces)
    boxed_polygons = [(poly, box(poly)) for poly in polygons]
    print(f"{len(pieces)} source cells, {len(polygons)} translated sum polygons")

    remaining = [SQUARE]
    for polygon, polygon_box in boxed_polygons:
        updated = []
        for piece in remaining:
            if possible(box(piece), polygon_box):
                updated.extend(subtract(piece, polygon))
            else:
                updated.append(piece)
        remaining = updated
        if not remaining:
            break
    if remaining:
        remainder_area = sum(map(area, remaining))
        raise ValueError(f"nonempty positive-area remainder: {remainder_area}")

    segments = candidate_segments(polygons)
    expected_lines = (right_width, lambda s: 2 * B * R - B * R * s)
    expected_segments = [
        segment_key((R, f(R)), (2 * R, f(2 * R))) for f in expected_lines
    ]
    if expected_segments[0][1] != expected_segments[1][1]:
        raise ValueError("the two expected defect segments do not meet")

    def on_expected(point, line):
        s, t = point
        return R <= s <= 2 * R and t == line(s)

    for a, b in segments:
        gaps, points = uncovered_along(a, b, boxed_polygons)
        for p, q in gaps:
            if not any(on_expected(p, f) and on_expected(q, f) for f in expected_lines):
                raise ValueError(f"unexpected uncovered subsegment: {(p, q)}")
        for p in points:
            if not any(on_expected(p, f) for f in expected_lines):
                raise ValueError(f"unexpected uncovered point: {p}")

    for a, b in expected_segments:
        gaps, points = uncovered_along(a, b, boxed_polygons)
        if gaps != [segment_key(a, b)] or set(points) != {a, b}:
            raise ValueError("an expected defect segment intersects the open sumset")

    print(
        f"Verified zero uncovered area and checked {len(segments)} boundary segments."
    )
    print("Exactly the following two closed segments have zero convolution:")
    print("  R <= s <= 2R, t = b*(1-R)*s or t = 2*b*R-b*R*s")


if __name__ == "__main__":
    verify()
