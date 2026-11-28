"""Replay integer four-term height certificates for the two-dimensional support."""
from collections import Counter
from itertools import product
from json import loads
from pathlib import Path


def old_site(x, y, q):
    return all(v < 2 * q // 9 or 4 * q // 9 <= v < 7 * q // 9 for v in (x, y))


def check_exclusions():
    q = 27
    certificates = loads(Path(__file__).with_name("planar_grid_27.json").read_text())
    excluded = set()
    for data in certificates:
        point = tuple(data["point"])
        assert not old_site(*point, q)
        balance = Counter()
        assert data["walks"]
        for x, y, dx, dy, weight in data["walks"]:
            assert all(type(v) is int for v in (x, y, dx, dy, weight))
            assert weight > 0 and (dx % q or dy % q)
            for i, sign in enumerate((1, -1, -1, 1)):
                site = ((x + i * dx) % q, (y + i * dy) % q)
                assert site == point or old_site(*site, q)
                balance[site] += sign * weight
        assert point in balance and all(v == 0 for v in balance.values())
        excluded.add(point)
    assert excluded == set(product(range(6, 9), range(9, 11)))
    return len(excluded)


def check_nine_grid():
    # Rows are x coordinates. An omitted entry lies outside the chosen support.
    sparse_rows = {
        0: {0: 0, 1: -10, 4: 9, 5: -2, 6: 0},
        1: {0: 0, 1: -1, 4: 3, 5: 0, 6: 0},
        2: {3: 0, 7: -2},
        4: {0: 0, 1: 9, 4: 11, 5: -9, 6: 1},
        5: {0: -9, 1: 1, 4: 4, 5: -21, 6: 0},
        6: {0: 2, 1: 20, 4: -1, 5: -18, 6: 1},
        7: {8: 0},
    }
    height = {(x, y): h for x, row in sparse_rows.items() for y, h in row.items()}
    base = {(x, y) for x, y in product(range(9), repeat=2) if old_site(x, y, 9)}
    assert set(height) == base | {(2, 3), (2, 7), (7, 8)}
    count = 0
    for x, y in height:
        for dx, dy in product(range(9), repeat=2):
            if dx == dy == 0:
                continue
            values = [height.get(((x+i*dx) % 9, (y+i*dy) % 9)) for i in range(4)]
            if None not in values:
                a, b, c, d = values
                assert a+d-b-c >= 1
                count += 1
    return len(height), count


if __name__ == "__main__":
    print("Certified excluded cells modulo 27:", check_exclusions())
    print("Occupied sites and directed progressions modulo 9:", check_nine_grid())
