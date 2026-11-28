"""Verify the explicit ternary type conflicts using exact integer arithmetic."""

import argparse
from itertools import product


def ternary_value(digits):
    value = 0
    for digit in reversed(digits):
        value = 3 * value + digit
    return value


def check(columns, midpoint, expected, length):
    assert len(columns) == length
    rows = tuple(zip(*columns))
    for row, (alphabet, count) in zip(rows, expected):
        assert set(row) <= set(alphabet)
        assert row.count(max(alphabet)) == count
    endpoints = [i for i in range(3) if i != midpoint]
    carry = 0
    for column in columns:
        defect = sum(column[i] for i in endpoints) - 2 * column[midpoint]
        carry, remainder = divmod(carry + defect, 3)
        assert remainder == 0
        assert -1 <= carry <= 1
    assert carry == 0
    values = tuple(map(ternary_value, rows))
    assert values[endpoints[0]] + values[endpoints[1]] == 2 * values[midpoint]
    assert len(set(values)) == 3


def same_index_pair(length, j):
    t = [1] * j + [0] * (length - j)
    return list(zip(t, [2 * x for x in t], [0] + t[:-1]))


def reflected(columns):
    return [tuple(2 - digit for digit in column) for column in columns]


def complementary_pair(length, j):
    return (
        [(1, 2, 0)] + [(0, 2, 0)] * (length - j - 1)
        + [(0, 1, 1)] + [(1, 1, 1)] * (j - 1)
    )


def even_t_pair(length, j, ell):
    positive_open, positive_close = (1, 2, 0), (1, 2, 2)
    negative_open, negative_close = (1, 0, 2), (1, 0, 0)
    columns = [positive_open, positive_close, negative_open, negative_close] * (j // 4)
    if j % 4 == 2:
        columns += [positive_open, (0, 0, 2), negative_close]
    assert columns[-1] == negative_close
    assert ell >= j // 2
    columns[-1:-1] = [(0, 2, 2)] * (ell - j // 2)
    assert len(columns) <= length
    columns += [(0, 0, 0)] * (length - len(columns))
    return columns


def mixed_triple(length, j, ell, h):
    difference, remainder = divmod(j + ell - length, 2)
    assert not remainder
    positive = 1 + max(difference, 0)
    negative = 1 + max(-difference, 0)
    negative_loops = h - positive - negative
    positive_loops = length - h - positive - negative
    t_loops = j - 2 * positive
    c_loops = ell - 2 * positive
    assert min(negative_loops, positive_loops, t_loops, c_loops) >= 0
    labels = [True] * t_loops + [False] * c_loops
    assert len(labels) == negative_loops + positive_loops
    columns = [(0, 1, 2)]
    columns.extend((1, 1, 2) if t else (0, 2, 2) for t in labels[:negative_loops])
    columns += [(0, 1, 0)]
    columns += [(0, 1, 2), (0, 1, 0)] * (negative - 1)
    columns += [(1, 2, 0)]
    columns.extend((1, 1, 0) if t else (0, 2, 0) for t in labels[negative_loops:])
    columns += [(1, 2, 2)]
    columns += [(1, 2, 0), (1, 2, 2)] * (positive - 1)
    return columns


def verify(length):
    t, b, c = (0, 1), (0, 2), (1, 2)
    for j in range(1, length):
        check(same_index_pair(length, j), 1, [(t, j), (b, j), (t, j)], length)
        check(reflected(same_index_pair(length, length - j)), 1,
              [(c, j), (b, j), (c, j)], length)
        check(complementary_pair(length, j), 2, [(t, j), (c, length - j), (t, j)], length)
    central = range((length + 2) // 3 + 2, 2 * length // 3 - 1)
    even = [j for j in central if j % 2 == 0]
    for j, ell in product(even, central):
        check(even_t_pair(length, j, ell), 2, [(t, j), (b, ell), (b, ell)], length)
        check(reflected(even_t_pair(length, j, ell)), 2,
              [(c, length - j), (b, length - ell), (b, length - ell)], length)
    odd_t = [j for j in central if j % 2 == 1]
    odd_c = [ell for ell in central if (length - ell) % 2 == 1]
    for j, ell, h in product(odd_t, odd_c, central):
        check(mixed_triple(length, j, ell, h), 2, [(t, j), (c, ell), (b, h)], length)
    count = 3 * (length - 1) + 2 * len(even) * len(central)
    count += len(odd_t) * len(odd_c) * len(central)
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length", nargs="*", type=int, default=[2, 12, 21, 32, 49, 64, 97])
    arguments = parser.parse_args()
    for length in arguments.length:
        if length < 1:
            parser.error("each length must be a positive integer")
        print(f"m={length}: verified {verify(length)} witnesses")
