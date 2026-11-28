"""Check the fixed-orientation six-width profile bound with exact arithmetic.

Run python3 verify.py from this directory, or give a different certificate path.
The solver is not needed to verify the certificate.
"""

import argparse
from fractions import Fraction
import gzip
import json
from pathlib import Path


def model(n, q, mode):
    if n < 2 or n % 2 or not 0 <= q <= n or mode not in ("A", "any"):
        raise ValueError("n must be positive and even and 0 <= q <= n")
    def L(i): return i
    def W(i): return n+i
    def P(i): return 2*n+i
    def U(i): return 2*n+q+i
    def V(i): return 2*n+2*q+i
    def M(i): return 2*n+3*q+i

    rows = []
    for i in range(n):
        rows.extend([(1, ((L(i), 1), (W(i), 1))),
                     (0, ((L(i), -1), (W(i), -1)))])
    for i in range(q):
        rows.extend([(0, ((P(i), -1), (V(i), -1))),
                     (0, ((M(i), -1), (U(i), -1)))])
        if mode == "A":
            for side in (V, M):
                rows.append((2, ((P(i), 1), (U(i), 1), (side(i), 2))))
        else:
            rows.append((2, ((P(i), 1), (U(i), 1), (V(i), 1), (M(i), 1))))

    for l in range(q):
        # LL: center indices i+j=2*l. The half-step terms cancel.
        for i in range(max(0, 2*l-(n-1)), min(l, n-1)+1):
            j = 2*l-i
            for side in (P, U):
                rows.append((1, ((L(i), 1), (L(j), 1), (side(l), 1))))
            for side in (V, M):
                rows.append((1, ((W(i), 1), (W(j), 1), (side(l), 1))))
        # LH: center indices i+j+n=2*l, with i lower and j upper.
        for i in range(max(0, 2*l-n-(q-1)), min(n-1, 2*l-n)+1):
            j = 2*l-n-i
            for side in (V, M):
                rows.append((1, ((P(j), 1), (W(i), 2), (side(l), 2))))
            for side in (P, U):
                rows.append((1, ((M(j), 1), (L(i), 2), (side(l), 2))))
    return [2]*(2*n)+[1]*(4*q), rows


def dual_check(cost, rows, denominator, sparse_multipliers):
    """Exact upper bound for max c*x over A*x<=b and -1<=x<=1."""
    residual = [c*denominator for c in cost]
    bound = 0
    previous = -1
    for i, num in sparse_multipliers:
        if not previous < i < len(rows) or num <= 0:
            raise ValueError("expected sparse nonnegative multipliers with distinct sorted row IDs")
        previous = i
        rhs, coefficients = rows[i]
        bound += rhs*num
        for j, coeff in coefficients:
            residual[j] -= coeff*num
    return bound+sum(map(abs, residual))


def verify(bundle, heights=()):
    n, mode, denominator = bundle["n"], bundle["mode"], bundle["denominator"]
    if not isinstance(denominator, int) or denominator <= 0:
        raise ValueError("expected positive integer denominator")
    worst = tail_worst = None
    bounds = []
    for entry in bundle["prefixes"]:
        q = entry["q"]
        cost, rows = model(n, q, mode)
        if any(not isinstance(x, int) for term in entry["dual"] for x in term):
            raise ValueError("expected integer dual")
        certified = dual_check(cost, rows, denominator, entry["dual"])
        if certified != entry["certified"]:
            raise ValueError(f"incorrect certified numerator for prefix {q}")
        area = Fraction(certified, denominator*8*n)
        bounds.append(area)
        worst = max((area, q), worst) if worst is not None else (area, q)
        with_tail = area + (Fraction(1, 4*n) if q<n else 0)
        tail_worst = max((with_tail, q), tail_worst) if tail_worst is not None else (with_tail, q)
    if [entry["q"] for entry in bundle["prefixes"]] != list(range(n+1)):
        raise ValueError("certificate does not cover every prefix")
    print(f"VERIFIED n={n} mode={mode} uniform area <= {worst[0]} "
          f"({float(worst[0]):.12f}), worst prefix {worst[1]}")
    print(f"Separate leftover bound <= {tail_worst[0]} "
          f"({float(tail_worst[0]):.12f}), worst prefix {tail_worst[1]}")
    for height in heights:
        if not 0 <= height <= Fraction(1, 2):
            raise ValueError("height must be between zero and one half")
        cell_pos = 2*n*height
        q = int(cell_pos)
        part = cell_pos-q
        bound = bounds[q]
        if part:
            bound = (1-part)*bound + part*bounds[q+1]
        print(f"VERIFIED H={height} area <= {bound} ({float(bound):.12f})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path,
                        default=Path(__file__).with_name("mode-a-n128.json.gz"))
    parser.add_argument("--height", nargs="+", type=Fraction, default=[])
    opts = parser.parse_args()
    with gzip.open(opts.certificate, "rt") as source:
        verify(json.load(source), opts.height)


if __name__ == "__main__":
    main()
