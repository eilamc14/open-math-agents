"""Exhaust the finite alternating-step cases of the five-term parity mask."""

from math import isqrt


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def check(max_prime=149):
    count = 0
    for p in range(5, max_prime + 1, 2):
        if not is_prime(p):
            continue
        cutoff = (2 * p - 1) // 3
        # Reverse if necessary. For smaller positive steps both lifts
        # cannot occur within this interval.
        for step in range(p - cutoff, p // 2 + 1):
            for start in range(cutoff + 1):
                path = [(start + i * step) % p for i in range(5)]
                increments = {y - x for x, y in zip(path, path[1:])}
                if max(path) > cutoff or len(increments) < 2:
                    continue
                added_parities = {x % 2 for x in path if 2 * x > p}
                assert added_parities == {0, 1}, (p, path)
                count += 1
    return count


if __name__ == "__main__":
    print(f"Verified both added-band parities in {check()} wrapped five-term paths.")
