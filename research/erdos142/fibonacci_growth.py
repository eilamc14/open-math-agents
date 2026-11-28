"""Exact digit certificate for r_3(floor(F_107/4)) > 2**52.

The integer set consists of the mixed-radix codes, plus one, of the
digit vectors specified below. Digit i has SIDE[i] choices and radix
2*SIDE[i]-1. A midpoint relation in the codes forces a midpoint relation
in every digit by reduction modulo each radix in turn.

Set t_i = digit_i - SIDE[i]//2 and m_i = max(t_i, -1-t_i). The
triangular norm is Q = sum(t_i*(t_i+1)//2), also the sum of the
triangular numbers of the m_i. The low layer is all of Q=525. The
high layer is Q=526 with the magnitude, color and orientation rules
implemented by high_counts_by_color.

For a digit progression y-d, y, y+d, the second difference of Q is
sum(d_i**2). This is positive for a nonconstant progression, so a
progression using both layers has center in the low layer. If the
squared step is one, a single digit changes. Its triangular value
must be unchanged at the low endpoint, which requires crossing the
two central digits of magnitude zero. The high endpoint then has
magnitude one, which the high-layer rule excludes.

If the squared step is two, both endpoints are high and there are two
changing coordinates. Their contributions to the dot product with
(y_i - SIDE[i]//2 + 1/2) cancel, so the two center magnitudes are
equal. If both are zero, each endpoint has a digit of magnitude one.
Otherwise the two high endpoints exchange magnitudes differing by two.
The sum of i*(m_i//2) changes modulo 3 unless the two coordinate
indices agree modulo 3. When they agree, one endpoint has a forbidden
decrease by two in those coordinates. Thus no nonconstant progression
survives.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

SIDE = (32,)*9 + (35,)*3
LOW = 525
MODULUS = 3
COLOR = 1


def fibonacci(index):
    a, b = 0, 1
    for _ in range(index):
        a, b = b, a + b
    return a


def triangular(magnitude):
    return magnitude*(magnitude+1)//2


def magnitude_counts(side):
    return Counter(max(t, -1-t) for digit in range(side)
                   for t in [digit-side//2])


def low_count():
    counts = {0: 1}
    for side in SIDE:
        next_counts = Counter()
        for magnitude, multiplicity in magnitude_counts(side).items():
            norm = triangular(magnitude)
            for previous, count in counts.items():
                if previous + norm <= LOW:
                    next_counts[previous + norm] += count*multiplicity
        counts = next_counts
    return counts[LOW]


def high_counts_by_color():
    counts = {(0,0): 1}
    for color in range(MODULUS):
        axes = [tuple((m,count) for m,count in magnitude_counts(side).items() if m != 1)
                for side in SIDE[color::MODULUS]]
        group_counts = Counter()
        for values in product(*axes):
            magnitudes, multiplicities = zip(*values)
            if any(a-b == 2 for i,a in enumerate(magnitudes)
                   for b in magnitudes[i+1:]):
                continue
            norm = sum(map(triangular, magnitudes))
            if norm <= LOW+1:
                residue = color*sum(m//2 for m in magnitudes) % MODULUS
                group_counts[norm,residue] += prod(multiplicities)
        next_counts = Counter()
        for (norm,residue), multiplicity in group_counts.items():
            for (previous,color_sum), count in counts.items():
                if previous + norm <= LOW+1:
                    next_counts[previous+norm,(color_sum+residue)%MODULUS] += count*multiplicity
        counts = next_counts
    return tuple(counts[LOW+1,color] for color in range(MODULUS))


def check_short_progressions():
    """Test every possible changing coordinate or pair; other digits cancel."""
    charts = [tuple(max(t, -1-t) for d in range(side) for t in [d-side//2])
              for side in SIDE]
    for i, first in enumerate(charts):
        for x in range(1, len(first)-1):
            for sign in (-1, 1):
                left, center, right = first[x-sign], first[x], first[x+sign]
                if triangular(left) == triangular(center):
                    assert right == 1
            for j in range(i+1, len(charts)):
                second = charts[j]
                for y in range(1, len(second)-1):
                    for sign in (-1, 1):
                        left = first[x-1], second[y-sign]
                        right = first[x+1], second[y+sign]
                        if sum(map(triangular, left)) != sum(map(triangular, right)):
                            continue
                        if 1 in left or 1 in right:
                            continue
                        color_change = (i * (left[0]//2-right[0]//2)
                                        + j * (left[1]//2-right[1]//2))
                        if color_change % MODULUS == 0:
                            assert i % MODULUS == j % MODULUS
                            assert left[0]-left[1] == 2 or right[0]-right[1] == 2


def check_growth_constants(span, count):
    """Verify every finite scale, including both roundings into integer intervals."""
    depth = 52
    left, right = fibonacci(107), fibonacci(108)
    minimum_length = 10**47
    left_trim = Fraction(0)
    right_trim = Fraction(left, minimum_length)
    step_counts = []
    for i in range(depth):
        index = 107 - 2*i
        a = fibonacci(index) + left_trim
        b = fibonacci(index + 1) - right_trim
        lower, upper = 2*a-b, b-a
        margin = (left_trim + right_trim) / 16
        left_trim, right_trim = (2*left_trim + right_trim + margin,
                                 left_trim + right_trim + margin)
        x = fibonacci(index - 2) + left_trim
        y = fibonacci(index - 1) - right_trim
        assert 0 <= a <= b <= 2*a
        assert lower < x <= a/2 <= y < upper

        pivot = (2*lower + upper)/3
        count_steps = 0
        while x < y:
            if x < pivot:
                next_x = min(2*x-lower, pivot, y)
            else:
                next_x = min((upper+x)/2, y)
            step = next_x-x
            assert 0 < step <= x-lower and 2*step <= upper-x
            x = next_x
            count_steps += 1
        assert count_steps > 0
        step_counts.append(count_steps)
    final_a = fibonacci(3) + left_trim
    # 2*span*ceil(n*final_a/left) <= n for every n >= minimum_length.
    slack = 1 - 2*span*final_a/left
    assert slack > 0 and minimum_length * slack >= 2*span
    gain = (Fraction(1, 2**depth) - Fraction(1, count)) / (2 * prod(step_counts))
    assert gain > Fraction(1, 10**131)
    print(f"Dilation {right}/{left}, {sum(step_counts)} short steps, gain > 10^-131.")


if __name__ == "__main__":
    q = fibonacci(107)//4
    span = (prod(2*side-1 for side in SIDE)+1)//2
    check_short_progressions()
    low = low_count()
    high = high_counts_by_color()[COLOR]
    assert span <= q
    assert low + high == 4_530_983_496_035_328 > 2**52
    assert fibonacci(108)*fibonacci(113) < fibonacci(114)*fibonacci(107)
    assert fibonacci(108)**2-fibonacci(108)*fibonacci(107)-fibonacci(107)**2 == -1
    print("Mixed-radix span", span, "low layer", low, "upper layer", high)
    check_growth_constants(span, low+high)
