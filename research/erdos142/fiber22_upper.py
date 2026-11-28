"""Certify a deletion lower bound from an ordered prefix and disjoint lines."""
from collections import Counter
from functools import lru_cache
from itertools import product

from Fiber22 import BLOCK44

POINTS = tuple(sorted(
    (2*x+a, 2*y+b) for d in BLOCK44 for x,y in [divmod(d,11)]
    for a,b in product(range(2), repeat=2)
))
POSITIONS = {p:i for i,p in enumerate(POINTS)}
PROJECTIONS = tuple((x % 11, y % 11) for x,y in POINTS)
GROUPS = tuple(sorted(set(PROJECTIONS)))
GROUP_IDS = tuple(GROUPS.index(p) for p in PROJECTIONS)
ALL = frozenset(range(len(POINTS)))


def midpoint_pairs(center):
    x,y = center
    return tuple(
        (i,j) for i,(a,b) in enumerate(POINTS)
        if (j := POSITIONS.get(((2*x-a)%22, (2*y-b)%22), -1)) > i
    )


GROUP_EDGES = tuple(midpoint_pairs(g) for g in GROUPS)
LINES = tuple(
    tuple(frozenset(i for i,(x,y) in enumerate(PROJECTIONS)
                    if (y-slope*x if slope<11 else x)%11 == level)
          for level in range(11))
    for slope in range(12)
)


def midpoint_core(points):
    while points:
        counts = {u:sum(v in points and w in points for v,w in GROUP_EDGES[GROUP_IDS[u]])
                  for u in points}
        bound = min(counts.values())
        if bound:
            return points, bound
        points = frozenset(u for u in points if counts[u])
    return points, 0


def bitmask(points):
    return sum(1<<i for i in points)


LINE_CORES = tuple(
    tuple((core, bitmask(core), bound) for line in partition
          for core, bound in [midpoint_core(line)] if bound)
    for partition in LINES
)


@lru_cache(maxsize=65536)
def residual_line_bound(core, removed):
    return midpoint_core(frozenset(u for u in core if not (removed >> u) & 1))[1]


def cover_at_most(adjacency, budget):
    """Test whether an undirected graph has a vertex cover of size at most budget."""
    if budget < 0:
        return False
    # A degree-one leaf can be covered optimally by choosing its neighbor.
    while adjacency:
        leaf = next((u for u,es in adjacency.items() if len(es)==1), None)
        if leaf is None:
            break
        if budget == 0:
            return False
        adjacency = remove_vertices(adjacency, adjacency[leaf])
        budget -= 1
    if not adjacency:
        return True
    if budget <= 0:
        return False
    free = set(adjacency)
    for u in adjacency:
        if u not in free:
            continue
        v = next(iter(adjacency[u] & free), None)
        if v is not None:
            free.difference_update((u,v))
            if (len(adjacency) - len(free)) // 2 > budget:
                return False
    u = max(adjacency,key=lambda v:len(adjacency[v]))
    neighbors = adjacency[u]
    return (cover_at_most(remove_vertices(adjacency, {u}), budget-1) or
            (len(neighbors)<=budget and
             cover_at_most(remove_vertices(adjacency, neighbors), budget-len(neighbors))))


def remove_vertices(adjacency, removed):
    return {u:es-removed for u,es in adjacency.items()
            if u not in removed and es-removed}


def search(budget, depth):
    assert 0 <= budget < len(GROUPS)
    assert 1 <= depth <= len(GROUPS) - budget
    counts = Counter()
    visited = set()

    def possible(prefix, edges):
        counts[len(prefix)] += 1
        state = (frozenset(prefix), frozenset(edges))
        if state in visited:
            return False
        if len(visited) < 200000:
            visited.add(state)
        adjacency = {}
        for v,w in edges:
            adjacency.setdefault(v,set()).add(w)
            adjacency.setdefault(w,set()).add(v)
        if not cover_at_most(adjacency,budget):
            return False
        # Every point in these residual lines is disjoint from the
        # endpoint set of the prefix graph, so the deletion bounds add.
        removed = bitmask(adjacency)
        maximum_extra = 0
        for partition in LINE_CORES:
            extra = sum(residual_line_bound(core, mask & removed)
                        if mask & removed else bound
                        for core, mask, bound in partition)
            if extra > maximum_extra:
                maximum_extra = extra
                if not cover_at_most(adjacency,budget-extra):
                    return False
        if len(prefix) == depth:
            print('surviving prefix',tuple(GROUPS[g] for g in prefix),flush=True)
            return True
        for g, match in enumerate(GROUP_EDGES):
            if g in prefix:
                continue
            new_edges = tuple((v,w) for v,w in match
                              if GROUP_IDS[v] not in prefix and GROUP_IDS[w] not in prefix)
            if len(new_edges)<=budget and possible(prefix+(g,),edges+new_edges):
                return True
        return False

    for g, match in enumerate(GROUP_EDGES):
        if len(match)<=budget and possible((g,),match):
            print('not certified', sorted(counts.items()))
            return False
    print(f'Verified at most {len(POINTS)-budget-1} points', sorted(counts.items()),flush=True)
    return True


if __name__ == "__main__":
    if not search(budget=19, depth=20):
        raise SystemExit("A prefix survived. The upper bound was not certified.")
