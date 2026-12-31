"""Checks the formula and the sorting procedure in nonadjacent.py.

usage: python check.py [n up to which everything is searched, default 8] [file with values printed by Lean]

1. Breadth first search from the sorted row over all n! rows: the true distance equals the formula (n = 5 up to the first argument), n = 4 lists the exceptions.
2. The sorting procedure, for all rows with n = 5 to 7 and for random rows with n up to 60: every swap is allowed,
   the row ends sorted, the number of swaps equals the formula.
3. Optional: values that lean/NonadjacentSwaps/Values.lean prints from the definitions of the Lean theorem.
"""
import random
import re
import sys
from itertools import permutations

from nonadjacent import distance, far, shortest


def search(n):
    swaps = [(i, j) for i in range(n) for j in range(i + 2, n)]
    level = [tuple(range(n))]
    dist = {level[0]: 0}
    while level:
        new = []
        for p in level:
            for i, j in swaps:
                q = list(p)
                q[i], q[j] = q[j], q[i]
                q = tuple(q)
                if q not in dist:
                    dist[q] = dist[p] + 1
                    new.append(q)
        level = new
    return dist


def sorts(p):
    row, moves = list(p), shortest(p)
    for i, j in moves:
        assert far(i, j) and 0 <= min(i, j) and max(i, j) < len(p), ("forbidden swap", p, i, j)
        row[i], row[j] = row[j], row[i]
    assert row == sorted(row) and len(moves) == distance(p), ("wrong sequence", p, moves)


def random_row(n):
    """Blocks of positions: shifts by one up or down, or points of a common pool that is shuffled. Plain random rows have few bad cycles."""
    p, pool, s = list(range(n)), [], 0
    while s < n:
        block = list(range(s, min(n, s + random.randint(1, random.choice((2, 4, 9))))))
        kind = random.randrange(4)
        if kind < 2:
            for k, x in enumerate(block):
                p[x] = block[(k + (1 if kind else -1)) % len(block)]
        elif kind == 2:
            pool += block
        s = block[-1] + 1
    for x, y in zip(pool, random.sample(pool, len(pool))):
        p[x] = y
    return p


top = int(sys.argv[1]) if len(sys.argv) > 1 else 8
if top < (6 if len(sys.argv) > 2 else 5):
    sys.exit("The first argument must be at least 5, with a file of values at least 6.")
true = {n: search(n) for n in range(4, top + 1)}
for n, dist in true.items():
    wrong = {p: d for p, d in dist.items() if d != distance(p)}
    if n == 4:
        print("n=4, exceptions (row, true, formula):", [(" ".join(str(x + 1) for x in p), d, distance(p)) for p, d in wrong.items()])
        continue
    longest = max(dist.values())
    print(f"n={n} rows={len(dist)} deviations={len(wrong)} largest distance={longest} reached by {sum(d == longest for d in dist.values())} rows", flush=True)
    assert not wrong and longest == n + 1

for n in range(5, 8):
    for p in permutations(range(n)):
        sorts(p)
    print(f"n={n} sorting procedure correct for all rows", flush=True)
random.seed(1)
for n in (8, 9, 10, 12, 15, 20, 30, 60):
    for k in range(1000):
        sorts(random_row(n) if k % 3 else random.sample(range(n), n))
    print(f"n={n} sorting procedure correct for 1000 random rows", flush=True)

if len(sys.argv) > 2:
    values = {}
    for line in open(sys.argv[2], encoding="utf-8"):
        m = re.search(r"V \[(.*)\] (\d+)", line)
        if m:
            values[tuple(int(x) for x in m[1].split(","))] = int(m[2])
    assert len(values) == 840 and all(true[len(p)][p] == v for p, v in values.items())
    print("Lean definitions give the true distance for all", len(values), "rows with n = 5 and 6")
print("all checks passed")
