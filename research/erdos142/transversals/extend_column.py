"""Check the finite column-extension cases in the prime plateau proof."""
from functools import cache
from itertools import combinations_with_replacement
from math import isqrt, lcm


def maximal_masks(masks):
    """Retain only sets maximal for inclusion in this single slot."""
    best = []
    for mask in sorted(set(masks), key=int.bit_count, reverse=True):
        if all(mask & other != mask for other in best):
            best.append(mask)
    return best


def can_cover(choices, required):
    choices = sorted(choices, key=len)

    def visit(index, missing):
        if not missing:
            return True
        if index == len(choices):
            return False
        return any(visit(index + 1, missing & ~mask) for mask in choices[index])

    return visit(0, required)


def generic_extension(p, h):
    """Exclude three blockers of endpoint progressions, one in the current row."""
    if lcm(*range(1,h+1)) > (p*h)**3:
        return True

    def mask(distance):
        return sum(1 << (d-1) for d in range(1,h+1)
                   if distance % d == 0 and distance <= (p-1)*d)

    near = maximal_masks(mask(delta) for delta in range(1,p))
    any_row = maximal_masks(mask(delta) for delta in range(1,(p-1)*h+1) if delta%p)
    return not can_cover([near, any_row, any_row], (1<<h)-1)


@cache
def may_miss(p, column, old_rows, slots):
    """Try every available off-column hole against every listed AP through x.

    Known rows occupy [-old_rows*p, 0), the candidate row is [0,p), and
    x=column. A slot offset k designates row [-k*p, (1-k)*p).
    """
    aps = []
    for d in range(1, min(old_rows+2,p)):
        # j counts steps to the right of x. Both endpoints must fit.
        first = max(0, p-1-(old_rows*p+column)//d)
        last = min(p-1, (p-1-column)//d)
        for j in range(first, last+1):
            aps.append((column-(p-1-j)*d, d))

    choices = []
    for row in slots:
        masks = []
        for col in range(p):
            if col == column:
                continue
            pos = col-row*p
            mask = sum(1<<i for i,(a,d) in enumerate(aps)
                       if a <= pos <= a+(p-1)*d and (pos-a)%d == 0)
            masks.append(mask)
        choices.append(maximal_masks(masks))
    return can_cover(choices, (1<<len(aps))-1)


def longest_singleton_run(counts):
    left = right = start = 0
    for i, count in enumerate([*counts, 0]):
        if count != 1:
            if i-start > right-left:
                left, right = start, i
            start = i+1
    return left, right


def check_small(p, target):
    checked = 0
    # Pad the hypothetical hitting set to exactly p+1 holes. The last
    # index is the partial row, which has no obligatory first hole.
    for u,v in combinations_with_replacement(range(p), 2):
        counts = [1]*(p-1)+[0]
        counts[u] += 1
        counts[v] += 1
        start,end = longest_singleton_run(counts[:-1])
        assert end-start >= (p-1)//3
        for column in range(p):
            left,right = start,end
            while right-left < target:
                h = right-left
                if right < p-1:
                    slots = [0]*counts[right]
                    for k in range(1,h+1):
                        slots += [k]*(counts[right-k]-1)
                    if not may_miss(p,column,h,tuple(slots)):
                        right += 1
                        continue
                if left > 0:
                    slots = [0]*counts[left-1]
                    for k in range(1,h+1):
                        slots += [k]*(counts[left-1+k]-1)
                    if not may_miss(p,p-1-column,h,tuple(slots)):
                        left -= 1
                        continue
                raise AssertionError((p, u, v, column, left, right))
            checked += 1
    return checked


if __name__ == "__main__":
    for p in range(29,251):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        seed = (p-1)//3
        target = max(seed,13)
        assert generic_extension(p,target), (p,target)
        count = check_small(p,target) if target>seed else 0
        print(p, seed, target, count, flush=True)
