"""Construct a four-term-progression-free subset of an interval by CRT and a height shell."""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from itertools import count
from math import isqrt, prod


def short_vectors(dimension, budget):
    if dimension == 0:
        yield ()
        return
    radius = isqrt(budget)
    for value in range(-radius, radius + 1):
        for tail in short_vectors(dimension - 1, budget - value * value):
            yield (value, *tail)


def primes_after(lower, number):
    primes = []
    for candidate in count(max(3, lower) | 1, 2):
        if all(candidate % d for d in range(3, isqrt(candidate) + 1, 2)):
            primes.append(candidate)
            if len(primes) == number:
                return primes


def combine(residue, modulus, next_residue, prime):
    step = (next_residue - residue) * pow(modulus, -1, prime) % prime
    return residue + step * modulus, modulus * prime


def admissible_count(limit, residue, modulus, excluded):
    """Count d in [1,limit] in one CRT class, excluding multiples of listed primes."""
    if not excluded:
        return (limit - residue) // modulus - (-residue) // modulus
    prime = excluded[0]
    divisible, period = combine(residue, modulus, 0, prime)
    return (admissible_count(limit, residue, modulus, excluded[1:])
            - admissible_count(limit, divisible, period, excluded[1:]))


def expectation_numerator(length, primes, prefix, vectors):
    """Use the common denominator product(q-1) over the unassigned primes."""
    total = 0
    for vector in vectors:
        residue, modulus, multiplier = 0, 1, 1
        excluded = []
        for i, (prime, value) in enumerate(zip(primes, vector)):
            if i < len(prefix):
                fixed = value * pow(2 * prefix[i], -1, prime) % prime
                residue, modulus = combine(residue, modulus, fixed, prime)
            elif value == 0:
                residue, modulus = combine(residue, modulus, 0, prime)
                multiplier *= prime - 1
            else:
                excluded.append(prime)
        total += multiplier * admissible_count(length - 1, residue, modulus, excluded)
    return total


def choose_slopes(length, dimension):
    vectors = [t for t in short_vectors(dimension, dimension) if any(t)]
    target = length * len(vectors)
    lo, hi = 1, 2
    while hi ** dimension <= target:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid ** dimension > target:
            hi = mid
        else:
            lo = mid
    primes = primes_after(max(hi + 1, 2 * isqrt(dimension) + 3), dimension)
    slopes = []
    for prime in primes:
        def score(unit):
            return expectation_numerator(length, primes, [*slopes, unit], vectors)
        slopes.append(min(range(1, prime), key=score))
    assert expectation_numerator(length, primes, slopes, vectors) == 0
    return primes, slopes


def digit_table(prime, slope):
    table = []
    for index in range(prime):
        z = index * slope % prime
        if 0 < 9 * z < 2 * prime:
            table.append(4 * z * z)
        elif 4 * prime < 9 * z < 7 * prime:
            table.append((2 * z - prime) ** 2 - 8 * prime ** 2)
        else:
            table.append(None)
    return table


def partial_records(tables, other_period):
    """Group by height and sort each group's CRT contributions modulo the full period."""
    period = prod(map(len, tables))
    if period == 1:
        return {0: [0]}
    inverse = pow(other_period, -1, period)
    groups = {}
    for index in range(period):
        height = 0
        for table in tables:
            digit = table[index % len(table)]
            if digit is None:
                break
            height += digit
        else:
            coordinate = other_period * ((index * inverse) % period)
            groups.setdefault(height, []).append(coordinate)
    for values in groups.values():
        values.sort()
    return groups


def ranges_in_window(values, left, window_start, window_length, period):
    """Sorted-array slices for (left + right) mod period in the requested window."""
    first = (window_start - left) % period
    last = first + window_length
    lo = bisect_left(values, first)
    if last <= period:
        yield lo, bisect_left(values, last)
    else:
        yield lo, len(values)
        yield 0, bisect_left(values, last - period)


def dense_bin(side_a, side_b, width):
    """Use exact pair counts to bisect a Chebyshev window by mass per shell bin."""
    if not side_a or not side_b:
        return None, 0
    mean, variance = Fraction(0), Fraction(0)
    for side in (side_a, side_b):
        total = sum(map(len, side.values()))
        first = Fraction(sum(h * len(group) for h, group in side.items()), total)
        second = Fraction(sum(h * h * len(group) for h, group in side.items()), total)
        mean += first
        variance += second - first * first
    radius = 2 * (isqrt(variance.numerator // variance.denominator) + 1)
    center = mean.numerator // mean.denominator
    low = (center - radius) // width
    high = (center + radius + 1) // width + 1

    heights = sorted(side_b)
    prefix = [0]
    for height in heights:
        prefix.append(prefix[-1] + len(side_b[height]))

    def count_range(lo, hi):
        count = 0
        for h, values in side_a.items():
            start = bisect_left(heights, lo * width - h)
            end = bisect_left(heights, hi * width - h)
            count += len(values) * (prefix[end] - prefix[start])
        return count

    population = count_range(low, high)
    while high - low > 1:
        mid = (low + high) // 2
        left = count_range(low, mid)
        if left * (high - low) >= population * (mid - low):
            high, population = mid, left
        else:
            low, population = mid, population - left
    return low, population


def extract_window(length, tables, max_points=None):
    width = len(tables)
    cut = width // 2
    period_a = prod(map(len, tables[:cut]))
    period_b = prod(map(len, tables[cut:]))
    period = period_a * period_b
    side_a = partial_records(tables[:cut], period_b)
    side_b = partial_records(tables[cut:], period_a)

    chosen, bin_population = dense_bin(side_a, side_b, width)
    if chosen is None:
        return []
    bin_start = chosen * width
    matches = {a: [side_b[b] for b in range(bin_start - a, bin_start - a + width)
                   if b in side_b] for a in side_a}

    def matching_ranges(start, size):
        for a, lefts in side_a.items():
            for rights in matches[a]:
                for left in lefts:
                    for lo, hi in ranges_in_window(rights, left, start, size, period):
                        if hi > lo:
                            yield left, rights, lo, hi

    num_windows = (period + length - 1) // length
    for start in range(0, period, length):
        size = min(length, period - start)
        population = sum(hi - lo for _, _, lo, hi in matching_ranges(start, size))
        if population * num_windows < bin_population:
            continue
        points = ((left + rights[i]) % period - start + 1
                  for left, rights, lo, hi in matching_ranges(start, size)
                  for i in range(lo, hi))
        result = []
        for point in points:
            result.append(point)
            if max_points is not None and len(result) >= max_points:
                break
        return sorted(result)
    raise AssertionError("The average bin population must be attained.")


def construct(length, dimension, bound_size=False):
    if length < 1 or dimension < 1:
        raise ValueError("length and dimension must both be positive")
    primes, slopes = choose_slopes(length, dimension)
    tables = [digit_table(q, slope) for q, slope in zip(primes, slopes)]
    limit = None
    if bound_size:
        allowed = prod(sum(h is not None for h in table) for table in tables)
        numerator = length * allowed * isqrt(dimension)
        denominator = prod(primes) * max(primes) ** 2
        limit = max(1, (numerator + denominator - 1) // denominator)
    return primes, slopes, extract_window(length, tables, limit)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    parser.add_argument("dimension", type=int)
    parser.add_argument("--bound-size", action="store_true",
                        help="cap enumeration at the size scale in the asymptotic proof")
    args = parser.parse_args()
    moduli, units, points = construct(args.length, args.dimension, args.bound_size)
    print("Moduli", moduli, "slopes", units)
    print("Points", len(points), points)
