"""Meet-in-the-middle extraction from integer-valued whole-block CRT tables.

Each table is indexed by the index residue modulo its length. An entry is
None for an excluded residue, or (quantized height, active bit, label cost).
The caller supplies the geometry and any required progression certificate.
"""

from dataclasses import dataclass
from itertools import product
from math import gcd, prod

if __package__:
    from .four_term.construct import ranges_in_window
else:
    from four_term.construct import ranges_in_window


@dataclass(frozen=True)
class Extraction:
    """Exact populations and capped one-based indices relative to window_start."""

    period: int
    bin_start: int
    bin_width: int
    bin_population: int
    window_start: int
    window_length: int
    window_population: int
    points: tuple[int, ...]


def _split_tables(tables):
    """Balance the two CRT periods while keeping blocks intact."""
    halves = ([], [])
    periods = [1, 1]
    for index in sorted(range(len(tables)), key=lambda i: (-len(tables[i]), i)):
        side = 0 if periods[0] <= periods[1] else 1
        halves[side].append(index)
        periods[side] *= len(tables[index])
    return halves


def _partial_records(tables, indices, full_period):
    """Group allowed partial products by their three additive statistics."""
    rows = []
    for block in indices:
        table = tables[block]
        modulus = len(table)
        complement = full_period // modulus
        multiplier = complement * pow(complement, -1, modulus)
        records = []
        for index, entry in enumerate(table):
            if entry is not None:
                records.append((*entry, index * multiplier % full_period))
        rows.append(records)

    groups = {}
    for records in product(*rows):
        height = sum(record[0] for record in records)
        active = sum(record[1] for record in records)
        label = sum(record[2] for record in records)
        contribution = sum(record[3] for record in records) % full_period
        groups.setdefault((height, active, label), []).append(contribution)
    for contributions in groups.values():
        contributions.sort()
    return groups


def extract_window(length, tables, width, *, min_active=0, max_label_sum=None,
                   height_range=None, max_points=None):
    """Choose a densest aligned score bin and a dense length-length window.

    Score bins are the half-open intervals [h*width, (h+1)*width). The optional
    height_range further restricts eligible total scores to [low, high).
    The windows start at multiples of length, with the last moved left if
    needed so it still lies in [0, period). Ties choose the earliest bin
    or window. max_points caps only the returned sample, never its counts.

    Return None if no tuple meets the additive restrictions. The one-based
    returned indices refer to the selected window. The original cyclic index
    is window_start + point - 1.
    """
    tables = tuple(tables)
    moduli = tuple(map(len, tables))
    if width < 1 or length < 1:
        raise ValueError("length and width must be positive")
    if min_active < 0 or (max_label_sum is not None and max_label_sum < 0):
        raise ValueError("activity and label limits must be nonnegative")
    if max_points is not None and max_points < 0:
        raise ValueError("max_points must be nonnegative")
    if height_range is not None and height_range[0] > height_range[1]:
        raise ValueError("height_range must be in increasing order")

    period = 1
    for table, modulus in zip(tables, moduli):
        if modulus < 1 or gcd(period, modulus) != 1:
            raise ValueError("table lengths must be positive and pairwise coprime")
        for entry in table:
            if entry is None:
                continue
            height, active, label = entry
            if not all(isinstance(x, int) for x in entry) or active not in (0, 1) or label < 0:
                raise ValueError("expected integer statistics with an active bit and nonnegative label")
        period *= modulus
    if length > period:
        raise ValueError("length must be at most the CRT period")

    indices_a, indices_b = _split_tables(tables)
    side_a = _partial_records(tables, indices_a, period)
    side_b = _partial_records(tables, indices_b, period)

    def bin_for(left, right):
        height = left[0] + right[0]
        if left[1] + right[1] < min_active:
            return None
        if max_label_sum is not None and left[2] + right[2] > max_label_sum:
            return None
        if height_range is not None and not height_range[0] <= height < height_range[1]:
            return None
        return height // width

    # Only distinct statistic keys are paired here. The weighted shell's
    # quantized heights and integer label totals give subpolynomially many keys.
    histogram = {}
    for left, lefts in side_a.items():
        for right, rights in side_b.items():
            bin_index = bin_for(left, right)
            if bin_index is not None:
                histogram[bin_index] = histogram.get(bin_index, 0) + len(lefts) * len(rights)
    if not histogram:
        return None

    chosen = min(histogram, key=lambda index: (-histogram[index], index))
    bin_population = histogram[chosen]
    matched_groups = [
        (lefts, rights)
        for left, lefts in side_a.items()
        for right, rights in side_b.items()
        if bin_for(left, right) == chosen
    ]

    def matching_ranges(start):
        for lefts, rights in matched_groups:
            for left in lefts:
                for lo, hi in ranges_in_window(rights, left, start, length, period):
                    if hi > lo:
                        yield left, rights, lo, hi

    window_start = 0
    window_population = -1
    for boundary in range(0, period, length):
        start = min(boundary, period - length)
        population = sum(hi - lo for _, _, lo, hi in matching_ranges(start))
        if population > window_population:
            window_start, window_population = start, population

    windows = (period + length - 1) // length
    assert window_population * windows >= bin_population
    limit = window_population if max_points is None else min(max_points, window_population)
    points = []
    if limit:
        for left, rights, lo, hi in matching_ranges(window_start):
            for index in range(lo, min(hi, lo + limit - len(points))):
                points.append((left + rights[index]) % period - window_start + 1)
            if len(points) >= limit:
                break
    assert len(points) == limit
    return Extraction(period, chosen * width, width, bin_population, window_start,
                      length, window_population, tuple(sorted(points)))
