"""Sort a row of distinct numbers with the least number of swaps, where neighbours may never be swapped.

usage: python nonadjacent.py 2 1 3 4 5

Prints the least number of swaps (formula of the note) and a shortest sequence of swaps (its proof, cases 1 to 4).
In this file positions count from 0, in the output from 1. A row is a permutation p: the entry p[i] stands at position i.
"""
import sys


def cycles(p):
    seen, out = [False] * len(p), []
    for i in range(len(p)):
        c = []
        while not seen[i]:
            seen[i] = True
            c.append(i)
            i = p[i]
        if c:
            out.append(c)
    return out


def shift(c):
    """1 if the cycle c is an up shift on an interval, -1 for a down shift, 0 if c is good. Pairs of neighbours give 1."""
    n = len(c)
    if n < 2:
        return 0
    steps = [c[(k + 1) % n] - c[k] for k in range(n)]
    return 1 if steps.count(1) == n - 1 else -1 if steps.count(-1) == n - 1 else 0


def distance(p):
    """n - c + 2 * ceil(b / 2), valid for n >= 5."""
    cs = cycles(p)
    return len(p) - len(cs) + 2 * ((sum(1 for c in cs if shift(c)) + 1) // 2)


def far(a, b):
    return abs(a - b) >= 2


def strike_from(c):
    """Lemma of case 1: a point v of the good cycle c and a neighbour of v in c at distance at least 2, so that c without v is good."""
    n = len(c)
    if n == 2:
        return c[1], c[0]
    k = next(k for k in range(n) if far(c[k], c[(k + 1) % n]))
    x = c[(k + 1) % n]
    rest = [y for y in c if y != x]
    if not shift(rest):
        return x, c[k]
    m, M = min(rest), max(rest)
    i = c.index(x)
    if n == 3 or {c[i - 1], c[(i + 1) % n]} == {m, M}:
        return m, x
    return (M, m) if x > M else (m, M)


def partner(m, M, n):
    """Case 3 for an up shift on m..M: a in the block and a fixed point x whose join is good."""
    if m >= 2:
        return M, 0
    if M <= n - 3:
        return m, n - 1
    return (m, M + 1) if M + 1 < n else (m + 1, m - 1)


def shortest(p):
    """Swaps of positions, in the order in which they are carried out."""
    p, n = list(p), len(p)
    first, last = [], []

    def right(i, j):  # p -> p (i j), the swap comes next in the row
        p[i], p[j] = p[j], p[i]
        first.append((i, j))

    def left(a, b):  # p -> (a b) p, the swap comes at the end
        i, j = p.index(a), p.index(b)
        p[i], p[j] = p[j], p[i]
        last.append((a, b))

    while True:
        cs = [c for c in cycles(p) if len(c) > 1]
        if not cs:
            return first + last[::-1]
        good = next((c for c in cs if not shift(c)), None)
        if good:  # case 1
            v, w = strike_from(good)
            right(w, v) if p[w] == v else left(v, w)
        elif len(cs) > 1:  # case 2
            right(min(cs[0] + cs[1]), max(cs[0] + cs[1]))
        elif len(cs[0]) < n:  # case 3
            m, M = min(cs[0]), max(cs[0])
            if shift(cs[0]) == 1:
                right(*partner(m, M, n))
            else:
                a, x = partner(n - 1 - M, n - 1 - m, n)
                right(n - 1 - a, n - 1 - x)
        elif shift(cs[0]) == 1:  # case 4
            right(0, 2)
        else:
            left(0, 2)


if __name__ == "__main__":
    try:
        row = [int(s) for s in sys.argv[1:]]
    except ValueError:
        row = []
    if len(row) < 5 or len(set(row)) < len(row):
        sys.exit("Give at least 5 different whole numbers.")
    order = sorted(row)
    p = [order.index(x) for x in row]
    print("least number of swaps:", distance(p))
    print("start     ", *row)
    for i, j in shortest(p):
        row[i], row[j] = row[j], row[i]
        print(f"swap {min(i, j) + 1} {max(i, j) + 1}  ", *row)
