#!/usr/bin/env python3
"""Recompute the examples from the distance matrices, using integers and fractions."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def metric(d):
    n = len(d)
    for i, row in enumerate(d):
        assert len(row) == n and row[i] == 0
        for j, a in enumerate(row):
            assert a == d[j][i] and (i == j or a > 0)
            for h in range(n):
                assert a <= d[i][h] + d[h][j], (i, j, h)
    return n**3


def capture(d, agents, k):
    """All legal center choices and boundary subsets, including both centers of a pair.

    For these particular metrics, every tie choice induces the same conditional
    lottery. Require this by induction at each node, separately after each draw.
    """
    assert len(agents) % k == 0
    b = len(agents) // k

    def visit(r, old_radius):
        if not r:
            return Counter({(): F(1)}), 1
        radius = min(sorted(d[i][j] for j in r)[b - 1] for i in r)
        assert radius >= old_radius
        laws, leaves = [], 0
        for i in r:
            interior = tuple(j for j in r if d[i][j] < radius)
            boundary = tuple(j for j in r if d[i][j] == radius)
            for added in combinations(boundary, b - len(interior)):
                s = interior + added
                assert i in s
                law = Counter()
                tail, count = visit(tuple(j for j in r if j not in s), radius)
                leaves += b * count
                for j in s:
                    for p, mass in tail.items():
                        law[tuple(sorted((j,) + p))] += mass / b
                assert sum(law.values()) == 1
                laws.append(law)
        assert laws and all(law == laws[0] for law in laws)
        return laws[0], leaves

    law, histories = visit(agents, 0)
    assert all(sum(t for p, t in law.items() if i in p) == F(k, len(agents)) for i in agents)
    return law, histories


def test(name, d, n, k, options):
    triangles = metric(d)
    agents = tuple(range(n))
    trans, histories = capture(d, agents, k)
    panels = list(combinations(agents, k))
    assert len(panels) == comb(n, k)

    def costs(p):
        return tuple(sum(d[i][a] for i in p) for a in options)

    def unique(c):
        assert c.count(min(c)) == 1
        return c.index(min(c))

    social = costs(agents)
    best = unique(social)
    w = {p: unique(costs(p)) for p in panels}
    opt = social[best]
    u = F(sum(social[a] for a in w.values()), opt * len(panels))
    f = sum(t * social[w[p]] for p, t in trans.items()) / opt
    assert f > u
    print(f"{name}: n={n}, k={k}, m={len(options)}")
    print(f"  {triangles} ordered metric triples, {histories} legal draw histories")
    print(f"  distinct FGC panels={len(trans)}, uniform panels={len(w)}, all minimizers unique")
    if n == 6:
        print(f"  costs={social}, minimizer={best}")
        print("  winner indices in lexicographic panel order:", *w.values())
    print(f"  FGC={f}, uniform={u}, excess={f-u}")
    return f, u, trans, w, social


def block_example(b, k, scale):
    # Use the transversals themselves as labels, with a separate optimum.
    n = k * b
    labels = [frozenset(p) for p in product(*(range(i*b, (i+1)*b) for i in range(k)))]
    size = n + 1 + len(labels)

    def dist(i, j):
        if i > j:
            return dist(j, i)
        if i == j:
            return 0
        if j < n:
            return 2*scale - (i//b == j//b)
        if i >= n:
            return 2*scale
        if j == n:
            return scale + 1
        return scale if i in labels[j-n-1] else 3*scale - 1

    d = [[dist(i, j) for j in range(size)] for i in range(size)]
    f, u, trans, w, social = test("Block metric", d, n, k, tuple(range(n, size)))
    assert set(map(frozenset, trans)) == set(labels)
    assert set(trans.values()) == {F(1, b**k)}
    assert all(a == (1 + labels.index(frozenset(p)) if p in trans else 0) for p, a in w.items())
    assert f == F(k*scale + (n-k)*(3*scale-1), n*(scale+1))
    assert u == 1 + (f-1)*F(b**k, comb(n, k))
    return f, u


def conditional_swap(n, k):
    # Verify the incidence laws behind both conditional averages in the paper.
    # Fix h=0. All other choices of h are relabelings.
    source, target = Counter(), Counter()
    for tail in combinations(range(1, n), k-1):
        p = (0,) + tail
        for i, j in permutations(tail, 2):
            for l in range(1, n):
                if l in p:
                    continue
                q = tuple(sorted((set(p) - {j}) | {l}))
                source[p, i, j] += 1
                target[q, i, j] += 1
    t = comb(n-1, k-1)
    assert set(source.values()) == {n-k} and len(source) == t*(k-1)*(k-2)
    assert set(target.values()) == {k-2} and len(target) == t*(k-1)*(n-k)


def main():
    f, u = block_example(2, 3, 2499)
    assert (f, u) == (F(1999, 1000), F(3499, 2500))
    A = F(5*5, 4*2*3)
    rho = F(20-9+1, 20)
    ceiling = 2 - 1/(6*(A + 1/rho))
    formal = F(1919, 960)
    assert ceiling == F(126, 65) < formal < f
    print(f"  uniform ceilings: paper={ceiling}, Lean={formal}, formal margin={f-formal}")
    for b, k in [(2, 4), (3, 3), (2, 5)]:
        block_example(b, k, 2499)

    coords = [(20,19), (22,19), (4,12), (9,12), (8,26), (19,6)]
    d = [[abs(x-u) + abs(y-v) for u,v in coords] for x,y in coords]
    f, u, law, w, social = test("Manhattan agents as alternatives", d, 6, 3, tuple(range(6)))
    assert (f, u, f-u) == (F(187,148), F(206,185), F(3,20))
    assert sum(social[w[p]] for p in law) == 748 and sum(social[i] for i in w.values()) == 1648
    for n in range(4, 11):
        for k in range(3, n):
            conditional_swap(n, k)
    print("Conditional swap counts verified for every 3 <= k < n <= 10")
    print("PASS")


if __name__ == "__main__":
    main()
