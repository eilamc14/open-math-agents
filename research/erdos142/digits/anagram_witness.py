"""Build integer APs with identical radix digit counts for oversized alphabets."""
from collections import Counter
from itertools import combinations, product


def tree_weight(root, component, neighbors):
    """Number of directed spanning trees leading to the given root."""
    others = sorted(component - {root})
    count = 0
    for choices in product(*(neighbors[y] for y in others)):
        parent = dict(zip(others, choices))
        reached = {root}
        for _ in others:
            reached.update(y for y in others if parent[y] in reached)
        count += reached == component
    return count


def modular_columns(base, digits):
    neighbors = {}
    for y in sorted(digits):
        neighbors[y] = next((a, c) for a, c in combinations(sorted(digits), 2)
                            if (a + c - 2*y) % base == 0)

    def reachable(y):
        seen = {y}
        for _ in digits:
            seen |= {z for v in seen for z in neighbors[v]}
        return seen

    component = min((reachable(y) for y in digits), key=len)
    weight = {y: tree_weight(y, component, neighbors) for y in component}
    assert all(weight.values())
    for y in component:
        assert 2*weight[y] == sum(weight[z] for z in component if y in neighbors[z])
    for y, count in weight.items():
        a, c = neighbors[y]
        for _ in range(count):
            yield a, y, c
            yield c, y, a


def witness(base, alphabet):
    digits = set(alphabet)
    assert digits <= set(range(base)) and len(digits) > (base + 1)//2
    c = next(i for i in range(base-1) if {i, i+1} <= digits)
    if base % 2:
        columns = modular_columns(base, digits)
    else:
        a = next(i for i in range(base//2) if {i, i+base//2} <= digits)
        d = a + base//2
        columns = [(a,d,a), (d,a,d)]

    corrections = {-1: (c+1,c,c), 0: (c,c,c), 1: (c,c+1,c+1)}
    rows = [[], [], []]
    for low in columns:
        carry, remainder = divmod(low[0]+low[2]-2*low[1], base)
        assert remainder == 0
        high = corrections[carry]
        assert high[0]+high[2]-2*high[1] == -carry
        for row, u, v in zip(rows, low, high):
            row.extend([u,v])

    def value(row):
        n = 0
        for digit in reversed(row):
            n = base*n + digit
        return n

    x, y, z = map(value, rows)
    assert x != z and x+z == 2*y
    assert Counter(rows[0]) == Counter(rows[1]) == Counter(rows[2])
    return rows


if __name__ == "__main__":
    for b in range(2, 12):
        size = (b+1)//2+1
        lengths = [len(witness(b, ds)[0]) for ds in combinations(range(b), size)]
        print(f"base {b}: {len(lengths)} minimal oversized alphabets, "
              f"longest constructed witness {max(lengths)} digits")
