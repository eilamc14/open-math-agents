"""Construct a four-term-progression-free subset of an interval by CRT and a height shell."""
from argparse import ArgumentParser
from collections import Counter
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


def construct(length, dimension):
    if length < 1 or dimension < 1:
        raise ValueError("length and dimension must both be positive")
    primes, slopes = choose_slopes(length, dimension)
    tables = [digit_table(q, slope) for q, slope in zip(primes, slopes)]
    period = prod(primes)

    def bin_at(index):
        total = 0
        for q, table in zip(primes, tables):
            height = table[index % q]
            if height is None:
                return None
            total += height
        return total // dimension

    counts = Counter()
    for index in range(period):
        bucket = bin_at(index)
        if bucket is not None:
            counts[bucket] += 1
    if not counts:
        return primes, slopes, []
    chosen = max(counts, key=counts.get)
    current = sum(bin_at(i) == chosen for i in range(length))
    maximum, best = current, 0
    for start in range(1, period):
        current += (bin_at(start + length - 1) == chosen) - (bin_at(start - 1) == chosen)
        if current > maximum:
            maximum, best = current, start
    points = [i + 1 for i in range(length) if bin_at(i + best) == chosen]
    assert len(points) == maximum
    return primes, slopes, points


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    parser.add_argument("dimension", type=int)
    args = parser.parse_args()
    moduli, units, points = construct(args.length, args.dimension)
    print("Moduli", moduli, "slopes", units)
    print("Points", len(points), points)
