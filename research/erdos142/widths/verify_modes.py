"""Check a branching dual certificate covering four local angular modes."""

import gzip
import json
from fractions import Fraction
from pathlib import Path

from verify import dual_check, model


def mode_rows(n, prefix, index):
    positive_right, negative_right, positive_left, negative_left = (
        2*n + j*prefix + index for j in range(4)
    )
    p, u, v, m = positive_right, negative_right, positive_left, negative_left
    return (
        [(2, ((p, 1), (u, 1), (v, 2))), (2, ((p, 1), (u, 1), (m, 2)))],
        [(2, ((v, 1), (m, 1), (p, 2))), (2, ((v, 1), (m, 1), (u, 2)))],
        [(0, ((p, 1), (m, 1)))],
        [(0, ((u, 1), (v, 1)))],
    )


def verify_branch(node, n, prefix, cost, rows, available):
    if isinstance(node, list):
        if any(type(x) is not int for pair in node for x in pair):
            raise ValueError("expected integer dual multipliers")
        numerator = dual_check(cost, rows, 1_000_000, node)
        return Fraction(numerator, 8*n*1_000_000)
    index, children = node["index"], node["children"]
    if index not in available or len(children) != 4:
        raise ValueError("branch must cover all four modes at a fresh height")
    return max(
        verify_branch(child, n, prefix, cost, rows + extra, available - {index})
        for child, extra in zip(children, mode_rows(n, prefix, index), strict=True)
    )


def main():
    with gzip.open(Path(__file__).with_name("four-modes-n16.json.gz"), "rt") as source:
        certificate = json.load(source)
    n = certificate["n"]
    prefixes = certificate["prefixes"]
    if n != 16 or [item["q"] for item in prefixes] != list(range(n+1)):
        raise ValueError("missing height prefixes")
    bounds = []
    for item in prefixes:
        prefix = item["q"]
        cost, rows = model(n, prefix, "any")
        bounds.append(verify_branch(item["tree"], n, prefix, cost, rows, set(range(prefix))))
    bound = max(bounds)
    print(f"All four-mode assignments and {n+1} support prefixes: area <= {bound} ({float(bound):.12f})")


if __name__ == "__main__":
    main()
