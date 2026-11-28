"""Exact 35-position certificate for universal five-term rectification masks.

Take a prime p>34 and choose q nearest to p/4, so 4q=p+sigma
with sigma in {-1,+1}. The window at x consists of the least
nonnegative representatives of x+i*q for 0<=i<=34. Its positions are
distinct because q is invertible modulo p.

For a fixed j in {0,1,2,3}, take the indices i=j+4t. Their representatives
are those of x+j*q+sigma*t, an integer unit-step walk reduced modulo p.
As x varies, at most floor((34-j)/4) offsets cross the residue cut on
this walk. Thus at most E=31 offsets have a cut in any of the four walks.

For every other x and an index 5AP i,i+d,...,i+4*d, the first and last
points belong to the same unit-step walk, with t-indices differing by
d. Their difference as integer representatives is exactly sigma*d.
If 4 does not divide d, this is incompatible with four equal integer
increments in the cyclic ordering.

This edge is bad even if one permits reordering of its representatives.
If they form an ordinary 5AP, label them 0,...,4 in the ordinary order
and let h be their positive ordinary step. Divide each cyclic
difference by h modulo p. The integer label differences are in [-4,4]
and have distinct residues modulo p, so the cyclic ordering uses one
constant integer label increment. Its magnitude must be 1 to traverse
five distinct labels. This would make the original representative
differences constant, a contradiction.

The checker proves that a good window contains at most 24 occupied
positions and gives an exact 24-position witness for this local model.
Averaging over all translates gives
35*|S| <= 24*(p-E)+35*E, hence |S| <= (24*p+341)/35.
"""

from functools import cache


def main():
    length = 35
    edges = [
        tuple(start+step*j for j in range(5))
        for step in range(1, (length-1)//4+1)
        if step % 4
        for start in range(length-4*step)
    ]
    assert len(edges) == 114
    incidence = [
        sum(1 << k for k, edge in enumerate(edges) if v in edge)
        for v in range(length)
    ]
    emasks = [sum(1 << v for v in edge) for edge in edges]
    nodes = 0

    @cache
    def cover(uncovered, budget):
        nonlocal nodes
        nodes += 1
        if not uncovered:
            return True
        if budget == 0:
            return False
        # Even the largest incident-edge counts overestimate the possible coverage.
        degrees = [(uncovered & inc).bit_count() for inc in incidence]
        if sum(sorted(degrees, reverse=True)[:budget]) < uncovered.bit_count():
            return False
        # Each pairwise disjoint uncovered edge costs a separate omission.
        occupied = count = 0
        branch = None
        branch_score = 5*len(edges)+1
        pending = uncovered
        while pending:
            bit = pending & -pending
            pending -= bit
            k = bit.bit_length()-1
            if not (emasks[k] & occupied):
                occupied |= emasks[k]
                count += 1
                if count > budget:
                    return False
            score = sum(degrees[v] for v in edges[k])
            if score < branch_score:
                branch_score = score
                branch = edges[k]
        # Every successful cover must omit at least one point of this edge.
        return any(
            cover(uncovered & ~incidence[v], budget-1)
            for v in sorted(branch, key=degrees.__getitem__, reverse=True)
        )

    assert not cover((1 << len(edges))-1, 10)
    witness = {0, 1, 2, 3, 5, 8, 9, 11, 12, 13, 15, 16,
               18, 19, 20, 24, 25, 26, 27, 29, 30, 31, 32, 34}
    assert len(witness) == 24
    assert all(not witness.issuperset(edge) for edge in edges)
    assert sum((length-1-j)//4 for j in range(4)) == 31
    print(f"Checked {nodes} states against {len(edges)} edges. Maximum exactly 24.")


if __name__ == "__main__":
    main()
