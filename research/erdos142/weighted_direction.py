"""Choose a CRT direction avoiding a finite union of weighted squared-norm balls."""
from fractions import Fraction
from math import isqrt, prod

if __package__:
    from .four_term.construct import expectation_numerator
else:
    from four_term.construct import expectation_numerator


def centered_vectors(primes, squared_weights, budget):
    """Enumerate centered residues with sum weight_i*(residue_i/prime_i)^2 ≤ budget."""
    if len(primes) != len(squared_weights) or any(w <= 0 for w in squared_weights):
        raise ValueError("each coordinate needs a positive squared weight")
    factors = [Fraction(w, p*p) for p, w in zip(primes, squared_weights)]

    def walk(i, remaining, prefix):
        if i == len(primes):
            yield tuple(prefix)
            return
        radius = min((primes[i]-1)//2, isqrt(remaining // factors[i]))
        for entry in range(-radius, radius+1):
            prefix.append(entry)
            yield from walk(i+1, remaining - entry*entry*factors[i], prefix)
            prefix.pop()

    if budget >= 0:
        yield from walk(0, Fraction(budget), [])


def avoiding_direction(length, primes, squared_weight_lists, budget):
    """Return units for the physical (undoubled) orbit, or None if the count test fails.

    Coordinates alternate primary and angular. The metric doubles the angular
    displacement. Supply distinct odd primes in the same order.
    """
    if length < 2 or not primes or len(primes) % 2 or len(set(primes)) != len(primes):
        raise ValueError("expected a nonempty list of distinct prime pairs and length ≥ 2")
    if any(p < 3 or p % 2 == 0 for p in primes):
        raise ValueError("expected odd primes")
    vectors = set()
    for weights in squared_weight_lists:
        vectors.update(centered_vectors(primes, weights, budget))
    # The reused conditional counter tests 2*unit in every coordinate.
    units = []
    if expectation_numerator(length, primes, units, vectors) >= prod(p-1 for p in primes):
        return None
    for prime in primes:
        best = min(range(1, prime), key=lambda u: expectation_numerator(
            length, primes, units+[u], vectors))
        units.append(best)
    return tuple((2*u if i % 2 == 0 else u) % p
                 for i, (u,p) in enumerate(zip(units,primes)))
