"""Exact finite interval checks for the rank-excess bound on r_3."""
from itertools import accumulate


def new_prefix_is_valid(prefix, value):
    end = len(prefix)
    return all(
        prefix[end - 2 * half] + value != 2 * prefix[end - half]
        for half in range(1, end // 2 + 1)
    )


def minimum_word(length, lower_bounds):
    """Compute the minimum total for this length and return an attaining word."""
    def witness(budget):
        prefix = [0]

        def extend():
            remaining = length + 1 - len(prefix)
            if remaining == 0:
                return tuple(b - a for a, b in zip(prefix, prefix[1:]))
            largest = budget - lower_bounds[remaining - 1]
            for value in range(prefix[-1], largest + 1):
                if new_prefix_is_valid(prefix, value):
                    prefix.append(value)
                    result = extend()
                    if result is not None:
                        return result
                    prefix.pop()
            return None

        return extend()

    budget = max((lower_bounds[i] + lower_bounds[length-i] for i in range(1, length)), default=0)
    while True:
        result = witness(budget)
        if result is not None:
            return budget, result
        budget += 1


def verify_word(word):
    prefix = list(accumulate(word, initial=0))
    for i in range(len(word)):
        for half in range(1, (len(word) - i) // 2 + 1):
            assert prefix[i + half] - prefix[i] != prefix[i + 2 * half] - prefix[i + half]


def check_small_intervals(minima):
    # Build all AP-free subsets in increasing order of their largest point.
    maximum = [0] * 23

    def visit(points, start):
        maximum[start - 1] = max(maximum[start - 1], len(points))
        for x in range(start, len(maximum)):
            if all(2*y-x not in points for y in points):
                visit(points | {x}, x + 1)

    visit(set(), 1)
    for n in range(1, len(maximum)):
        maximum[n] = max(maximum[n], maximum[n-1])
    for m in range(1, len(maximum)):
        for t in range(1, len(minima)):
            n = t*m + minima[t]
            if n < len(maximum):
                assert maximum[n] <= t*maximum[m]
    return maximum[-1]


if __name__ == "__main__":
    minima = [0]
    for length in range(1, 63):
        cost, word = minimum_word(length, minima)
        assert sum(word) == cost
        verify_word(word)
        minima.append(cost)
    assert minima[62] == 73
    assert max(73*r - 61*minima[r] for r in range(62)) == 409
    print("E(62) =", minima[62], "with witness", word)
    print("Maximum base-62 remainder loss = 409")
    print("Ordinary r_3 interval checks through 22 passed, r_3(22) =", check_small_intervals(minima))
