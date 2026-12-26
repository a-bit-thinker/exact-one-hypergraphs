"""Construct extremal hypergraphs for 1 through 20 and replay all selections.

Python 3.10 or later. With --edges N, print comma-separated sets of vertices.
"""

import argparse
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable assertions")

# The entries are (inner capacities, outer vertex masks).
# See the checked constructions in ExactOne/Assemble.lean and ExactOne/Table.lean.
BLOCKS = {
    2: ([1, 1], [3]),
    3: ([1, 2], [3]),
    4: ([2, 2], [3, 3]),
    5: ([2, 3], [3, 3]),
    6: ([2, 2, 2], [3, 5, 6, 7, 7]),
    7: ([3, 4], [3, 3, 3]),
    8: ([4, 4], [3, 3, 3, 3]),
    9: ([2, 2, 2, 3], [3, 5, 6, 11, 13, 14, 14, 15, 15]),
    10: ([2, 2, 2, 4], [3, 5, 6, 7, 11, 13, 14, 15, 15, 15]),
    11: ([5, 6], [3, 3, 3, 3, 3]),
    12: (
        [2, 2, 2, 2, 2, 2],
        [3, 5, 6, 24, 27, 29, 30, 40, 43, 45, 46, 48, 51, 53, 54, 63, 63],
    ),
    13: ([1, 12], [3]),
    14: ([4, 4, 6], [3, 3, 3, 5, 6, 7, 7, 7, 7, 7, 7]),
    15: (
        [2, 2, 2, 2, 2, 2, 3],
        [
            6,
            10,
            12,
            17,
            31,
            33,
            39,
            48,
            57,
            62,
            77,
            83,
            86,
            89,
            103,
            105,
            106,
            116,
            120,
            127,
            127,
            127,
        ],
    ),
    16: (
        [2, 2, 2, 2, 2, 2, 2, 2],
        [
            15,
            17,
            24,
            36,
            43,
            54,
            66,
            76,
            87,
            97,
            122,
            125,
            130,
            133,
            158,
            168,
            179,
            189,
            201,
            212,
            219,
            231,
            238,
            240,
            255,
            255,
        ],
    ),
    17: (
        [2, 2, 2, 3, 4, 4],
        [
            3,
            5,
            6,
            11,
            13,
            14,
            21,
            25,
            30,
            35,
            42,
            45,
            52,
            52,
            55,
            55,
            59,
            59,
            61,
            62,
            63,
            63,
        ],
    ),
    18: (
        [2, 2, 2, 2, 2, 2, 2, 2, 2],
        [
            9,
            18,
            36,
            59,
            68,
            86,
            96,
            125,
            129,
            136,
            172,
            183,
            211,
            223,
            234,
            258,
            272,
            285,
            295,
            335,
            361,
            378,
            398,
            433,
            446,
            453,
            472,
            483,
            500,
            511,
            511,
        ],
    ),
    19: (
        [2, 2, 2, 3, 4, 6],
        [
            3,
            5,
            6,
            11,
            13,
            14,
            19,
            23,
            25,
            26,
            28,
            31,
            46,
            47,
            47,
            49,
            50,
            55,
            58,
            61,
            61,
            63,
            63,
            63,
        ],
    ),
    20: (
        [4] * 5,
        [sum(1 << k for k in t) for t in combinations(range(5), 2)]
        + [31 ^ (1 << i) for i in range(5) for _ in range(3)],
    ),
}


def divisor(n):
    return sum(n // k for k in range(1, n + 1))


def supports(n):
    if n == 1:
        return [1]
    caps, outer = BLOCKS[n]
    assert all(1 <= t < n for t in caps) and sum(caps) == n
    assert all(0 < x < (1 << len(caps)) for x in outer)
    for mask in range(1 << len(caps)):
        score = sum((mask & row).bit_count() == 1 for row in outer)
        cost = sum(t for i, t in enumerate(caps) if (mask >> i) & 1)
        assert cost + score <= n
    inner_rows = []
    zones = []
    offset = 0
    for t in caps:
        inner_rows.extend(x << offset for x in supports(t))
        zones.append(((1 << t) - 1) << offset)
        offset += t
    rows = inner_rows + [
        sum(zone for i, zone in enumerate(zones) if (x >> i) & 1) for x in outer
    ]
    assert len(rows) == divisor(n) - (n == 20)
    assert all(0 < x < 1 << n for x in rows)
    return rows


def transposed(n, rows):
    return [sum(1 << v for v, x in enumerate(rows) if x >> i & 1) for i in range(n)]


def verify(n):
    rows = supports(n)
    edges = transposed(n, rows)
    assert len(set(edges)) == n and all(edges)
    hist = [0] * (n + 1)

    def scan(first, covered, once):
        score = once.bit_count()
        assert score <= n
        hist[score] += 1
        for i in range(first, n):
            e = edges[i]
            scan(i + 1, covered | e, (once & ~e) | (e & ~covered))

    scan(0, 0, 0)
    assert sum(hist) == 1 << n and hist[n] > 0
    return n, divisor(n), len(rows), sum(hist), hist[n]


def family(n):
    rows = supports(n)
    return ",".join(
        "{" + ",".join(str(j + 1) for j in range(len(rows)) if (e >> j) & 1) + "}"
        for e in transposed(n, rows)
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edges", type=int, choices=range(1, 21))
    args = parser.parse_args()
    if args.edges:
        verify(args.edges)
        print(family(args.edges))
    else:
        print("limit divisor vertices selections attaining")
        for b in range(1, 21):
            print(*verify(b))
