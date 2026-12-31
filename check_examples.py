#!/usr/bin/env python3
"""Builds every example block cell by cell and checks it directly: the number of cells, and no filled box.
Uses only the Python standard library. It does not use Lean.

It also builds the blocks of the many-layers theorem from points and lines, for small prime q."""
import json, os
from itertools import combinations

def block(a, b, c, tables):
    """One table for each pair of layers; all other places are filled in layer 0 only."""
    layers = [[set() for _ in range(b)] for _ in range(a)]          # layers[i][row] = filled columns
    used = {}
    for (i, j), t in zip(combinations(range(a), 2), tables, strict=True):
        for r in range(b):
            for x in t[r]:
                assert 0 <= x < c and (r, x) not in used, "two tables share a place"
                used[r, x] = 1
                layers[i][r].add(x)
                layers[j][r].add(x)
    for r in range(b):
        for x in range(c):
            if (r, x) not in used:
                layers[0][r].add(x)
    return layers

def cells(layers):
    return sum(len(row) for layer in layers for row in layer)

def has_box(layers):
    for A, B in combinations(layers, 2):
        both = [x & y for x, y in zip(A, B)]
        for s, t in combinations(both, 2):
            if len(s & t) >= 2:
                return True
    return False

def lines(q):
    """The q tables with q^2+q+1 rows and q^2+q columns (q prime)."""
    out = []
    for k in range(q):
        t = [{d * q + (y - d * x - k) % q for d in range(q)} | {q * q + (x - k) % q} for x in range(q) for y in range(q)]
        t += [{((r + k) % (q + 1)) * q + b for b in range(q)} for r in range(q + 1)]
        out.append(t)
    return out

ok = True
def report(name, layers, want):
    global ok
    good = cells(layers) == want and not has_box(layers)
    ok &= good
    print(f"{name}: {cells(layers)} cells, {'no filled box' if not has_box(layers) else 'HAS A BOX'}: {'OK' if good else 'WRONG'}")

here = os.path.dirname(os.path.abspath(__file__))
for e in json.load(open(os.path.join(here, "examples.json"))):
    a, q, n = e["layers"], e["q"], e["n"]
    assert n == q * q + q + 1
    t = e["sets"] if e["kind"] == "rows" else [[{(r + d) % n for d in s} for r in range(n)] for s in e["sets"]]
    t = [[set(row) for row in x] for x in t]
    report(f"{a} x {n} x {n}", block(a, n, n, t), n * n + a * (a - 1) // 2 * n * (q + 1))
for q in (2, 3, 5, 7, 11, 13):
    t = lines(q)
    for a in range(1, 7):
        p = a * (a - 1) // 2
        if p <= q:
            b, c = q * q + q + 1, q * q + q
            report(f"{a} x {b} x {c}", block(a, b, c, t[:p]), b * c + p * c * (q + 1))
print("ALL OK" if ok else "SOMETHING IS WRONG")
raise SystemExit(0 if ok else 1)
