"""Independent integer tests for the close-return seam dichotomy."""

from math import gcd, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def modulus(B, k):
    q = 1
    for ell in range(2, 4 * B + 1):
        if prime(ell):
            power = ell
            while power < k:
                power *= ell
            q *= power
    return q


def check(p, k, B, start, step, q, counts):
    H = 8 * B
    M = p // B
    xs = [(start + i * step) % p for i in range(k)]
    if len({y - x for x, y in zip(xs, xs[1:])}) < 2:
        return
    hits = sum(x < M or x >= p - M for x in xs)
    bins = [x * H // p for x in xs]
    for i in range(k):
        for j in range(i + 1, k):
            if bins[i] != bins[j]:
                continue
            diff = xs[j] - xs[i]
            t = j - i
            assert (t * step - diff) % p == 0
            numerator = (t * step - diff) // p
            b = t // gcd(t, numerator)
            if b == 1:
                assert 8 * p * hits >= k * M
                counts[0] += 1
            elif b > 4 * B:
                assert 4 * B * hits >= k
                counts[1] += 1
            if diff % q == 0:
                assert b == 1 or b > 4 * B
                counts[2 if b == 1 else 3] += 1


counts = [0] * 4
for p in range(11, 68):
    if not prime(p):
        continue
    for k in range(9, min(18, p) + 1):
        for B in range(2, min(isqrt(k), (p - 1) // 4) + 1):
            q = modulus(B, k)
            for start in range(p):
                for step in range(1, p):
                    check(p, k, B, start, step, q, counts)
print("Exhaustive close returns / collisions [b=1, b>4B]:", counts)

# Small primes cannot collide modulo Q because their full spatial bins are
# shorter than Q. Force both branches at a larger prime.
B, k = 3, 17
Q = modulus(B, k)
H = 8 * B
p = 3 * H * Q + 1
while not prime(p):
    p += 2
b = 13
a = (-Q * pow(p, -1, b)) % b
assert a and b > 4 * B
step = (a * p + Q) // b
targeted = [0] * 4
check(p, k, B, 0, step, Q, targeted)
check(p, k, B, p - 2 * Q, Q, Q, targeted)
assert targeted[2] and targeted[3]
print("Constructed collision cases at p =", p, ":", targeted)
