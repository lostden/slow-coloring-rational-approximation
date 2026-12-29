"""Independent checks of the exact sum-color cost on complete bipartite graphs.
Run with Python 3.10 or later. No third-party packages are needed.
"""

import csv
from math import isqrt, sqrt
import sys
from pathlib import Path


def excess_table(limit):
    """Find the best b for each a at the crossing of two monotone functions.

    When a grows, F(r-a,s) falls weakly and a+F(r,s-b) rises.
    Thus the last b at which the first branch is smaller can only grow.
    This gives O(limit**3) operations for the table.
    """
    f = [[0] * (limit + 1) for _ in range(limit + 1)]
    for r in range(1, limit + 1):
        for s in range(1, r + 1):
            b, best = 0, 0
            for a in range(1, r + 1):
                x = f[r - a][s]
                while b < s and x + b + 1 <= a + f[r][s - b - 1]:
                    b += 1
                if b:
                    best = max(best, x + b)
                if b == s:
                    break
                best = max(best, a + f[r][s - b - 1])
            f[r][s] = f[s][r] = best
    return f


def direct(f, r, s):
    return max(min(b + f[r - a][s], a + f[r][s - b])
               for a in range(1, r + 1) for b in range(1, s + 1))


def inverse_triangle(n):
    return (isqrt(8*n + 1) - 1) // 2


def by_threshold(f, r, s, goal):
    a = 1
    while a <= r:
        b = max(1, goal - f[r - a][s])
        if b > s:
            return False
        needed = goal - f[r][s - b]
        if needed <= a:
            return True
        a = needed
    return False


def profile(path):
    with Path(path).open(encoding="ascii", newline="") as src:
        data = list(csv.DictReader(src))
    assert len(data) == 19201
    values = {}
    r = 6400
    for s, row in enumerate(data, start=r):
        assert (int(row["r"]), int(row["s"])) == (r, s)
        e = int(row["excess"])
        assert inverse_triangle(r) * inverse_triangle(s) <= e
        assert e*e <= 4*r*s
        if s > r:
            assert values[s-1] <= e
        values[s] = e
    return values


def main():
    limit = 200
    f = excess_table(limit)
    for r in range(1, limit+1):
        for s in range(1, limit+1):
            z = f[r][s]
            assert by_threshold(f, r, s, z)
            assert not by_threshold(f, r, s, z+1)
            if max(r, s) <= 40:
                assert direct(f, r, s) == z
    print("40,000 crossing and threshold checks, 1,600 unrestricted checks.")
    row = profile(Path(__file__).with_name("profile.csv"))
    for name in sys.argv[1:]:
        assert profile(name) == row, name
        print(name, "agrees at every position")
    print("Excess and gap for the plotted 81 square sizes")
    for i in range(80, 161):
        print(i*i, row[i*i], 160*i-row[i*i])
    for s in [6400, 12800, 14400, 25600]:
        print("s", s, "score", 6400+s+row[s], "gap", round(2*sqrt(6400*s)-row[s], 5))


if __name__ == "__main__":
    main()
