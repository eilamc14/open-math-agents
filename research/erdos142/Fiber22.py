"""A 156-point height witness inside the doubled Block44 digit set.

The ambient equation is x + z = 2y in (Z/22Z)^2. On the displayed
set, 2h(y) < h(x) + h(z) for distinct endpoints x and z. For x = z
the equation gives h(x) = h(y), including when y differs from x by
2-torsion. Thus the witness gives a non-strict midpoint inequality
for every solution, with equality precisely in the diagonal case.
"""

from collections import Counter
from itertools import combinations_with_replacement, product


# Each integer d encodes the Block44 coordinate divmod(d, 11).
BLOCK44 = (
    21, 22, 23, 29, 31, 32, 33, 34, 40, 41, 42, 43, 44, 45, 46,
    52, 53, 54, 55, 56, 57, 58, 64, 65, 67, 68, 69, 70, 74, 75, 79,
    80, 81, 84, 85, 86, 89, 90, 91, 95, 96, 101, 102, 107,
)

# Each integer p encodes the torus coordinate divmod(p, 22).
WITNESS = (
    64, 65, 86, 87, 88, 89, 106, 107, 108, 109, 110, 111, 112, 113, 124, 125,
    129, 130, 131, 132, 133, 134, 135, 146, 147, 148, 149, 150, 151, 152, 153,
    154, 155, 156, 157, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179,
    180, 181, 192, 193, 195, 196, 197, 198, 199, 200, 201, 202, 203, 216, 217,
    218, 219, 220, 221, 222, 223, 224, 225, 226, 239, 240, 241, 242, 243, 244,
    245, 246, 247, 248, 249, 260, 261, 262, 263, 266, 267, 268, 269, 270, 271,
    272, 281, 282, 283, 289, 290, 291, 292, 293, 294, 295, 302, 303, 304, 305,
    312, 313, 314, 315, 316, 317, 323, 324, 325, 326, 327, 334, 335, 336, 337,
    338, 339, 345, 346, 347, 348, 349, 355, 356, 357, 358, 359, 366, 367, 368,
    369, 377, 378, 379, 380, 381, 388, 389, 390, 391, 400, 401, 402, 403, 412,
    413, 423, 424, 434, 435,
)


def project(point):
    x, y = point
    return x % 11, y % 11


def midpoint_projection(left, right):
    """Return the mod-11 projection shared by every midpoint, if any."""
    x_sum = left[0] + right[0]
    y_sum = left[1] + right[1]
    if x_sum % 2 or y_sum % 2:
        return None
    return (x_sum // 2) % 11, (y_sum // 2) % 11


def verify():
    digits = {divmod(code, 11) for code in BLOCK44}
    ambient = {
        ((2*x+a) % 22, (2*y+b) % 22)
        for x, y in digits
        for a, b in product(range(2), repeat=2)
    }
    points = {divmod(code, 22) for code in WITNESS}
    assert len(digits) == 44 and len(ambient) == 176
    assert len(WITNESS) == len(points) == 156 and points <= ambient

    # All centers with the same mod-11 projection have the same
    # endpoint pairs, so remove every point in a free projection at once.
    remaining = points.copy()
    order = []
    while remaining:
        occupied = {project(point) for point in remaining}
        midpoints = {
            midpoint_projection(left, right)
            for left in remaining
            for right in remaining
            if left < right
        }
        free = occupied - midpoints
        assert free, "The remaining subset has no free projection."
        order.extend(sorted(free))
        remaining = {point for point in remaining if project(point) not in free}

    # An endpoint removed before its center has at least triple its height.
    heights = {
        projection: 3**(len(order)-rank-1)
        for rank, projection in enumerate(order)
    }
    projection_sizes = Counter(map(project, points))
    strict = diagonal = 0
    for left, right in combinations_with_replacement(sorted(points), 2):
        midpoint = midpoint_projection(left, right)
        if midpoint not in heights:
            continue
        endpoint_height = heights[project(left)] + heights[project(right)]
        center_height = 2*heights[midpoint]
        if left == right:
            assert endpoint_height == center_height
            diagonal += projection_sizes[midpoint]
        else:
            assert endpoint_height > center_height
            strict += projection_sizes[midpoint]

    print(f"Verified {len(points)} points in {len(order)} mod-11 projections.")
    print(f"Checked {strict} distinct-endpoint and {diagonal} diagonal midpoint relations.")


if __name__ == "__main__":
    verify()
