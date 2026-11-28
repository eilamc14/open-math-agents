from pathlib import Path
import sys

def encode(k, n, budget):
    # A main variable i is true precisely when site i is omitted.
    clauses = [
        [start + j * gap for j in range(k)]
        for gap in range(1, (n - 1) // (k - 1) + 1)
        for start in range(1, n - (k - 1) * gap + 1)
    ]
    # reached(i,j) means the first i sites have reached at least j holes.
    # Only the forward implications are needed for an upper bound.
    reached = {}
    for i in range(1, n + 1):
        for j in range(1, min(i, budget + 1) + 1):
            reached[i, j] = n + len(reached) + 1
            dest = reached[i, j]
            if j == 1:
                clauses.append([-i, dest])
            else:
                clauses.append([-i, -reached[i - 1, j - 1], dest])
            if (i - 1, j) in reached:
                clauses.append([-reached[i - 1, j], dest])
    clauses.append([-reached[n, budget + 1]])
    return n + len(reached), clauses

if __name__ == '__main__':
    k, n, budget = map(int, sys.argv[1:])
    variables, clauses = encode(k, n, budget)
    out = Path(__file__).parent / f'k{k}-n{n}-b{budget}.cnf'
    out.write_text(f'p cnf {variables} {len(clauses)}\n' +
                   ''.join(' '.join(map(str, row)) + ' 0\n' for row in clauses))
