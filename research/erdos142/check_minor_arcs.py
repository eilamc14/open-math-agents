"""Independent finite checks of the balanced Fourier and local-window inequalities."""

from math import isqrt, pi
import numpy as np


def prime_above(x):
    return next(
        p for p in range(x + 1, 2 * x) if all(p % d for d in range(2, isqrt(p) + 1))
    )


def binary_support(mask, n):
    return [i + 1 for i in range(n) if mask >> i & 1]


def free_supports(n):
    triples = [
        sum(1 << (a + i * d) for i in range(3))
        for a in range(n)
        for d in range(1, (n - a + 1) // 2)
    ]
    return [
        binary_support(mask, n)
        for mask in range(1 << n)
        if all(mask & edge != edge for edge in triples)
    ]


def check(n, support, maxima, windows):
    p = prime_above(2 * n)
    x = np.arange(p)
    a = np.zeros(p)
    a[support] = 1
    alpha = len(support) / n
    g = np.zeros(p)
    g[1 : n + 1] = alpha
    f = a - g
    ah, gh, fh = [np.fft.fft(h) / p for h in (a, g, f)]
    negate_double = (-2 * x) % p
    ap_a = np.sum(ah**2 * ah[negate_double])
    ap_g = np.sum(gh**2 * gh[negate_double])
    opposite_parity = n // 2
    same_parity = opposite_parity**2 + (n - opposite_parity) ** 2
    assert abs(ap_a - len(support) / p**2) < 3e-12
    assert abs(ap_g - alpha**3 * same_parity / p**2) < 3e-12
    if n < 15:
        midpoint = ((x[:, None] + x) * ((p + 1) // 2)) % p
        direct_ap_a = np.sum(a[:, None] * a * a[midpoint]) / p**2
        assert abs(direct_ap_a - ap_a) < 3e-12
    total = np.sum(abs(fh) ** 3)
    norm = np.cbrt(total)
    assert (
        abs(ap_a - ap_g) <= 3 * alpha**2 * norm + 3 * alpha * norm**2 + norm**3 + 3e-12
    )
    if alpha**2 * n >= 16:
        assert total >= alpha**3 / 8_000_000
    for m, d in windows:
        beta = maxima[m] / m
        bound, gap = max(alpha, beta), max(0, beta - alpha)
        local = sum(np.roll(f, -j * d) for j in range(m)) / m
        assert np.max(abs(local)) <= bound + 3e-12
        local_positive_allowance = gap + 2 * bound * m * d / p
        assert np.mean(np.maximum(local, 0)) <= local_positive_allowance + 3e-12
        arc = (x != 0) & (2 * m * np.minimum(x * d % p, -x * d % p) <= p)
        if np.any(arc):
            t = (x[arc] * d % p) / p
            mult = abs(np.sin(pi * m * t) / (m * np.sin(pi * t)))
            assert np.min(mult) >= 2 / pi - 3e-12
        assert (
            np.sum(abs(fh[arc]) ** 3)
            <= 4 * (pi / 2) ** 3 * bound * local_positive_allowance**2 + 3e-12
        )


families = {n: free_supports(n) for n in range(1, 11)}
maxima = {n: max(map(len, family)) for n, family in families.items()}
small_sets = small_window_checks = 0
for n, family in families.items():
    windows = [(m, d) for m in range(1, n + 1) for d in range(1, n // m + 1)]
    for support in family:
        check(n, support, maxima, windows)
    small_sets += len(family)
    small_window_checks += len(family) * len(windows)

digits = np.array([0])
for ell in range(10):
    digits = np.concatenate((digits, digits + 3**ell))
n = 3**10
windows = [(m, d) for m in range(1, 11) for d in (1, 2, 100)]
check(n, digits + 1, maxima, windows)
print("Exact small extremal sizes:", maxima)
print(
    "Checked",
    small_sets,
    "small 3-AP-free sets and",
    small_window_checks,
    "window inequalities; also n =",
    n,
    "and",
    len(windows),
    "large-example window checks",
)
