"""Check whether equality in four 22-grid parity cosets can occur on a 44-grid."""
from collections import Counter
from functools import cache
from itertools import product

from fiber22_upper import (
    GROUP_EDGES, GROUP_IDS, GROUPS, LINE_CORES, POINTS, bitmask,
    cover_at_most, residual_line_bound,
)

PARITIES = tuple(product(range(2), repeat=2))
PROJECTIONS = {
    e: tuple(((2*x+e[0])%22,(2*y+e[1])%22) for x,y in POINTS)
    for e in PARITIES
}
CENTERS = tuple(sorted(set().union(*map(set,PROJECTIONS.values()))))
POSITION = {p:i for i,p in enumerate(POINTS)}
GROUP_ID = {g:i for i,g in enumerate(GROUPS)}


class SearchCap(Exception):
    pass

def excludes_prefix(budget, depth, initial, limit, first):
    """Exclude a 22-grid subset with the prescribed edges and order."""
    calls = 0
    assert 0 <= budget < len(GROUPS)
    assert 1 <= depth <= len(GROUPS) - budget
    visited = set()

    def possible(prefix, edges):
        nonlocal calls
        calls += 1
        if calls > limit:
            raise SearchCap
        state = (frozenset(prefix), frozenset(edges))
        if state in visited:
            return False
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
            return True
        options = (first[len(prefix)],) if len(prefix) < len(first) else range(len(GROUPS))
        for g in options:
            match = GROUP_EDGES[g]
            if g in prefix:
                continue
            new_edges = tuple((v,w) for v,w in match
                              if GROUP_IDS[v] not in prefix and GROUP_IDS[w] not in prefix)
            if len(new_edges)<=budget and possible(prefix+(g,),edges+new_edges):
                return True
        return False

    for g in ((first[0],) if first else range(len(GROUPS))):
        match = GROUP_EDGES[g]
        if len(match)<=budget and possible((g,),initial+match):
            return False
    return True


@cache
def matching(g, e):
    x,y = g
    a,b = e
    return tuple((i,j) for i,(u,v) in enumerate(POINTS)
                 if (j:=POSITION.get(((x-a-u)%22,(y-b-v)%22),-1)) > i)


def constraints(prefix, e):
    projected = PROJECTIONS[e]
    edges = set()
    earlier = set()
    forced = []
    for x,y in prefix:
        g=x,y
        edges.update((i,j) for i,j in matching(g,e)
                     if projected[i] not in earlier and projected[j] not in earlier)
        earlier.add(g)
        if (x%2,y%2)==e:
            forced.append(GROUP_ID[((x-e[0])//2,(y-e[1])//2)])
    return tuple(sorted(edges)), tuple(forced)


def possible_cover(edges):
    graph = {}
    for a,b in edges:
        graph.setdefault(a,set()).add(b)
        graph.setdefault(b,set()).add(a)
    return cover_at_most(graph,20)


@cache
def impossible(edges, forced, cap):
    try:
        return excludes_prefix(20,21,edges,cap,forced)
    except SearchCap:
        return False


def ruled_out(prefix):
    choices = [constraints(prefix,e) for e in PARITIES]
    if any(not possible_cover(edges) for edges,_ in choices):
        return True
    choices.sort(key=lambda choice:len(choice[0]),reverse=True)
    cap = {1: 10000, 2: 5000}.get(len(prefix), 3200)
    return any(impossible(edges,forced,cap) for edges,forced in choices)


def verify():
    visits=Counter()
    def descend(prefix):
        visits[len(prefix)]+=1
        if ruled_out(prefix):
            return
        if len(prefix)==7:
            raise AssertionError(f"Unexcluded prefix: {prefix}")
        for g in CENTERS:
            if g not in prefix:
                descend(prefix+(g,))
    for g in CENTERS:
        descend((g,))
    print("Excluded 624 points on the 44-grid", sorted(visits.items()), flush=True)

if __name__ == '__main__':
    verify()
