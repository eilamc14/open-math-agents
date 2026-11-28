"""Find the earliest interval length for the specified odd-length period.

Theorems central_near_max and effective_odd_period in Incidence.lean bound
the search in the point coordinate and the interval span, respectively.
All arithmetic uses exact Python integers.
"""

from math import lcm


def maximum_incidence(half_length: int, span: int) -> int:
    width = half_length * (half_length + 1)
    center = span // 2
    best = 0
    for point in range(max(0, center - width + 1), center + 1):
        count = 0
        for left_steps in range(2 * half_length + 1):
            right_steps = 2 * half_length - left_steps
            left_bound = point // left_steps if left_steps else span
            right_bound = (span - point) // right_steps if right_steps else span
            count += min(left_bound, right_bound)
        best = max(best, count)
    return best


def period_data(half_length: int) -> tuple[int, int, int]:
    s = half_length
    multiple = lcm(*range(s, 2 * s + 1))
    period = 2 * multiple
    gain = multiple // s + sum(2 * (multiple // b) for b in range(s + 1, 2 * s + 1))
    cutoff = 2 * s * s * (s + 1)
    last_exception = -1
    for span in range(cutoff):
        if maximum_incidence(s, span + period) != maximum_incidence(s, span) + gain:
            last_exception = span
    # Interval length is one greater than its zero-based span.
    return period, gain, last_exception + 2


if __name__ == "__main__":
    print("length  period  gain  first_interval_length")
    for half_length in range(1, 8):
        period, gain, first = period_data(half_length)
        print(2 * half_length + 1, period, gain, first)
