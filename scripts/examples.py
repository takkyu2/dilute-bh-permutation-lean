#!/usr/bin/env python3
"""Exhaustive small examples and rational enclosures, with no Lean imports."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial, prod
import sys


def subsets(s):
    for k in range(len(s) + 1):
        for selected in combinations(s, k):
            yield frozenset(selected)


def cycles(p):
    todo = set(range(len(p)))
    result = []
    while todo:
        i = min(todo)
        cycle = []
        while i in todo:
            cycle.append(i)
            todo.remove(i)
            i = p[i]
        assert i == cycle[0]
        result.append(cycle)
    return result


def induced(p, tags):
    sigma = []
    for i in tags:
        j = p[i]
        while j not in tags:
            j = p[j]
        sigma.append(tags.index(j))
    return tuple(sigma)


def sampling(n):
    # Compare the variance separately on EVERY conjugacy class.  Unseen
    # cycles contribute the square of their true mass.
    group = list(permutations(range(n)))
    orbits = {p: cycles(p) for p in group}
    shape = {p: tuple(sorted(map(len, cs))) for p, cs in orbits.items()}
    classes = Counter(shape.values())
    for lengths, size in classes.items():
        assert size * prod(j**m * factorial(m) for j, m in Counter(lengths).items()) == factorial(n)
    for j in range(1, n + 1):
        assert sum(v.count(j) for v in shape.values()) * j == factorial(n)
    count = 0
    for s in subsets(range(n)):
        tags = sorted(s, reverse=True)
        k = len(tags)
        law = Counter()
        error = Counter()
        for p, cs in orbits.items():
            sigma = induced(p, tags)
            law[sigma] += 1
            direct = [[tags[i] for i in block] for block in cycles(sigma)]
            assert {frozenset(x) for x in direct} == {s.intersection(x) for x in cs if s.intersection(x)}
            error[shape[p]] += sum((n * len(s.intersection(x)) - k * len(x))**2 for x in cs)
            count += 1
        assert len(law) == factorial(k) and set(law.values()) == {factorial(n) // factorial(k)}
        if k:
            for lengths, size in classes.items():
                pair = Q(sum(x * (x - 1) for x in lengths), n * (n - 1))
                assert Q(error[lengths], size * (k*n)**2) == (1-pair) * (Q(1,k) - Q(1,n))
    print(f"Deletion n={n}, all {count} permutation/subset pairs, {len(classes)} classes."
          " Uniformity, class weights, cycle counts and variance exact.")


@lru_cache(None)
def determinant(rows):
    if not rows:
        return Q(1)
    return sum((-1)**j * x * determinant(tuple(r[:j]+r[j+1:] for r in rows[1:]))
               for j, x in enumerate(rows[0]) if x)


def killed(p, d, color):
    # Nonactive rows are identity rows, so the determinant is a principal minor.
    face = sorted(d)
    rows = []
    for i in face:
        dest = {p[j] for j in face if color[j] == color[i]}
        rows.append(tuple(Q(i == j) - Q(j in dest, len(dest)) for j in face))
    return determinant(tuple(rows))


def routing(color, m):
    # Condition on every orbit of allowed within-color row permutations.
    # Inside each orbit w is constant, so these tests include arbitrary
    # invariant mixtures.  Test each exact missed set, including singular cases.
    n = len(color)
    slots = frozenset(range(m))
    groups = defaultdict(list)
    for p in permutations(range(n)):
        images = tuple(sorted((color[i], p[i]) for i in slots))
        groups[images, p[m:]].append(p)
    positive = zero = fractional = 0
    for perms in groups.values():
        actual = Counter()
        predicted = Counter()
        for p in perms:
            cs = cycles(p)
            loss = frozenset(i for c in cs if slots.issuperset(c) for i in c)
            actual[loss] += 1
            for k in subsets(slots):
                if {p[i] for i in k} != k:
                    continue
                det = killed(p, slots-k, color)
                assert 0 <= det <= 1
                predicted[k] += det
                positive += int(det > 0)
                zero += int(det == 0)
                fractional += int(0 < det < 1)
        for k in subsets(slots):
            assert actual[k] == predicted[k]
        assert sum(predicted.values()) == len(perms)
    print(f"Missed sets n={n} S=range({m}) colors={color} orbits={len(groups)}"
          f" identities={len(groups)*2**m} zero={zero} positive={positive} fractional={fractional}.")
    return zero, fractional


def exp_bounds(x, m):
    """Positive Taylor series, then a geometric upper bound on its tail."""
    assert 0 <= x < m + 2
    term = Q(1)
    value = term
    for j in range(1, m + 1):
        term = term*x/j
        value += term
    return value, value + term*x/(m+1)/(1-x/(m+2))


def interval_string(lo, hi, digits=16):
    scale = 10**digits
    low = (lo*scale).__floor__()
    high = (hi*scale).__ceil__()
    assert 0 <= low <= high < scale
    return f"[0.{low:0{digits}d}, 0.{high:0{digits}d}]"


def microscopic(g, beta, m):
    """3^3 sites, N=2, hopping one. Use unnormalized integer powers of
    K = (12+g)I-H. The factor exp(-beta*(12+g)) cancels between traces.
    Translation and signed axis permutations reduce the rows to four.
    """
    sites = list(product(range(3), repeat=3))
    space = list(product(sites, repeat=2))
    ix = {X: i for i, X in enumerate(space)}
    hopping = []
    for x, y in space:
        row = []
        for a in range(3):
            for d in (-1, 1):
                def move(z):
                    return z[:a] + ((z[a]+d) % 3,) + z[a+1:]
                row.extend((ix[move(x), y], ix[x, move(y)]))
        row += [ix[x,y]] * (g * int(x != y))
        hopping.append(row)
    assert len(space) == 729 and max(map(len, hopping)) == 12+g
    ident = Q(0)
    swap = Q(0)
    for r in range(4):
        x, y = (0,0,0), (1,)*r + (0,)*(3-r)
        i, j = ix[x,y], ix[y,x]
        v = [0] * len(space)
        v[i] = 1
        factor = Q(27 * comb(3, r) * 2**r)
        for a in range(m+1):
            ident += factor*v[i]
            swap += factor*v[j]
            if a < m:
                v = [sum(v[b] for b in row) for row in hopping]
                factor = factor*beta/(a+1)
    # The row-sum majorant also bounds every matrix entry.
    low, high = exp_bounds(beta*(12+g), m)
    tail = len(space)*(high-low)
    lo = swap/(ident+swap+tail)
    hi = (swap+tail)/(ident+swap+tail)
    assert 0 < lo <= hi < 1 and hi-lo < Q(1,10**20)
    if g == 0:
        # Independent Fourier calculation: the side-three eigenvalues
        # on the circle are 0,3,3. Use interval arithmetic throughout.
        a, b = exp_bounds(3*beta, m)
        zmin, zmax = (1+2/b)**3, (1+2/a)**3
        wmin, wmax = (1+2/b**2)**3, (1+2/a**2)**3
        fmin = wmin/(wmin+zmax**2)
        fmax = wmax/(wmax+zmin**2)
        assert fmax-fmin < Q(1,10**20) and max(lo,fmin) <= min(hi,fmax)
    print(f"Microscopic trace side=3 N=2 g={g} beta={beta} order={m}"
          f" P2 in {interval_string(lo, hi)}" + (" (Fourier overlap)" if not g else ""))


def main():
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit("Run python3 -B scripts/examples.py with assertions enabled")
    sampling(6)
    for m in (0, 4, 5, 6):
        z, f = routing((0,0,1,1,2,2), m)
        if m in (4,5):
            assert z and f
    for g in (0, 1):
        microscopic(g, Q(1,2), 76)
        microscopic(g, Q(9), 320)
    print("All finite examples passed. No random input.")


if __name__ == "__main__":
    main()
