#!/usr/bin/env python3
"""Local checks of the manuscript. No packages, network access or random inputs."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import ceil, exp, factorial, isclose, log, log1p, sqrt


def parameters():
    # Rational certificates for rounding and the trivial range.
    lo, hi = Q(271828, 100000), Q(271829, 100000)
    partial = sum(Q(1, factorial(k)) for k in range(11))
    assert lo < partial < partial + Q(2, factorial(11)) < hi
    assert 126000**4 < lo**47 < hi**47 < 127000**4
    assert 2800 * 47 > 127000 and 64 * 40 * 47 < 126000
    assert 2800 * 48 < 160000 < lo**12
    assert 70 * (2/3)**2 > 2 and 70 * 40**2 > hi**10
    assert 32 * 5 * 6 < 1600 * Q(2, 3)
    assert 64 + .25 + 1 + .25 + 3.25 + .25 + .25 < 70
    count = 0
    # Test both the rounded radius and a conservative log envelope. Work
    # with log r, log A, log g. At huge g use the proved bound L <= r^-20.
    for x in [47, 47.01, 47.15, 48, 60, 128, 512, 2500, 10000]:
        le = log(40*x) - x/4
        ld = x + log1p(exp(-x))
        assert le < -log(64) and x+le > log(4)
        assert (1+ld)/(40*x) < .25
        assert x + 4*le >= log(16) and 2*x+6*le >= log(1024)
        assert .75*x + 3*le >= log(32)
        lr = log(4) + x/4
        if lr < 32:
            lr = log(ceil(exp(lr)))
        assert lr + log(ld) <= log(5*x) + x/4
        assert x + 3*le + log(log(2)) > log(64) + lr + log(ld)
        earlier = 0.0
        for i in range(1, 13):
            la = lr + log(ld)
            lg = le + lr - log(8*i*i)
            assert lg >= log(40*lr) and lg <= la
            assert la >= i*log(4) and lg >= log(log(16))
            if i == 1:
                ll = 0.0
            else:
                assert la <= 3*prev and i <= exp(min(prev, 30))
                if i >= 3:
                    assert lg_prev - prev/2 >= log(5*x) - 1e-10
                    assert log(2.2*x)+prev/2 <= lg_prev-log(2)
                if lg_prev < 500:
                    ll = earlier - exp(lg_prev)
                    assert ll <= -20*prev
                else:
                    ll = -20*prev
            # Equations (2)-(3), then the cap/seed comparison at m=i.
            assert (log(32*i*i) + ll + 2*la + log1p(2*exp(-la))
                    <= x + 2*le + log(log(2)))
            assert (log(8) + ll - le + i*log(2) + la + log1p(exp(-la))
                    <= le + x - (i+2)*log(2))
            ratio = (log(4096) + 4*log(i+1) + 2*(2*lr + log(ld))
                     - 2*x - 6*le - 2*log(log(2)))
            assert ratio < 12*lr and lg > log(12*lr)
            if i > 1 and lg < 500:
                earlier += exp(prev + log(ld))
            prev, lg_prev, lr = lr, lg, 2*lr
            count += 1
    print("Parameters: rational endpoint checks and", count, "scale checks")


def subsets(items):
    for size in range(1, len(items)+1):
        yield from combinations(items, size)


def conductances(edges, p):
    return {(a, b): min(p[a], p[b]) for a, b in edges}


def voltage(n, c, edge):
    """Exact unit voltage by elimination on the connected test graphs."""
    u, v = edge
    unknown = [x for x in range(n) if x not in edge]
    lap = [[Q(0) for _ in range(n)] for _ in range(n)]
    for (a, b), w in c.items():
        lap[a][a] += w
        lap[b][b] += w
        lap[a][b] -= w
        lap[b][a] -= w
    rows = [[lap[i][j] for j in unknown] + [-lap[i][u]] for i in unknown]
    for k, row in enumerate(rows):
        pivot = row[k]
        assert pivot > 0
        row[:] = [x/pivot for x in row]
        for r in rows:
            if r is not row:
                r[:] = [x-r[k]*y for x, y in zip(r, row)]
    z = {u: Q(1), v: Q(0)}
    z.update((i, row[-1]) for i, row in zip(unknown, rows))
    energy = sum(w*(z[a]-z[b])**2 for (a, b), w in c.items())
    assert energy == sum(lap[u][j]*z[j] for j in z)
    assert all(0 <= x <= 1 for x in z.values()) and energy >= c[edge]
    return z, 1/energy


def det(matrix):
    if not matrix:
        return 1
    return sum((-1)**i * x * det([r[:i]+r[i+1:] for r in matrix[1:]])
               for i, x in enumerate(matrix[0]))


def resistance():
    # Rational unit factors (1-s^2, 2s)/(1+s^2) test the pair-first
    # determinant comparison in every subset, including unequal prices.
    tests = 0
    for n in range(2, 6):
        full = tuple(combinations(range(n), 2))
        path = tuple((i, i+1) for i in range(n-1))
        for edges in sorted({full, path, tuple(sorted(set(path + ((0, n-1),))))}):
            for p in ([1]*n, [1, 5, 3, 2, 8][:n]):
                c = conductances(edges, p)
                for e in edges:
                    z, R = voltage(n, c, e)
                    if edges == path:
                        assert R*c[e] == 1
                    if edges == full and max(p) == 1:
                        assert R == Q(2, n)
                    s = [z[i]/4 for i in range(n)]
                    b = [((1-x*x)/(1+x*x), 2*x/(1+x*x)) for x in s]
                    def corr(i, j):
                        return sum(x*y for x, y in zip(b[i], b[j]))
                    for subset in subsets(range(n)):
                        q = Q(2, 3)
                        new = det([[1 if a == b_ else q*corr(a, b_)
                                    for b_ in subset] for a in subset])
                        k = len(subset)
                        old = (1-q)**(k-1)*(1+(k-1)*q)
                        ratio = (1-q*q*corr(*e)**2)/(1-q*q) if set(e) <= set(subset) else 1
                        assert new >= old*ratio
                        tests += 1
    # On unit-price forests B = |F| log 4. Root each tree and correlate
    # each child by 1/sqrt(2) with its parent, using a fresh perpendicular
    # residual. In that order det <= product(1-q_e^2), with equality here.
    # On a unit triangle make all correlations positive (det increases),
    # then average over permutations (concavity of log det and log).
    # Maximizing q^6 (1-q)^2 (1+2q) gives 3q^2 = 1+q.
    q = (1+sqrt(13))/6
    tri = -log(q**6*(1-q)**2*(1+2*q))
    for before, after, R in [(tri, 2*log(4), 2/3), (2*log(4), log(4), 1),
                             (log(4), 0, 1)]:
        assert before - after >= R/2
    assert q*q/(1-q*q) <= 1.5 and -log(q*q) >= 1/3
    print("Resistance:", tests, "exact determinant comparisons and 3 charge drops")


def parts(vertices):
    if not vertices:
        yield ()
        return
    a, *rest = vertices
    for sub in parts(rest):
        yield ((a,),)+sub
        for k, cell in enumerate(sub):
            yield sub[:k]+((a,)+cell,)+sub[k+1:]


def toy_budget(edges, p):
    """Finite menu for the partition minimum on a fixed original K3.

    Artificial scales keep several choices competitive. At depth one
    U is all ones and G=1. Terminal fractions and ratios are fixed
    independently of prices. This exercises the maximum and reoptimization.
    """
    cells = {}
    for C in subsets(range(3)):
        mass = sum(p[i] for i in C)
        inside = [e for e in edges if all(i in C for i in e)]
        best = None
        for m in (0, 1):
            size = .06*mass*((len(C) > 1) + m + log(len(C))/(4*(m+1)**2*log(3)))
            for frac in product((.25, .5, 1.), repeat=len(C)):
                t = dict(zip(C, (x*mass for x in frac)))
                term = (.24 if not m else .06)*sum(t[v]-p[v]*log(x)
                                                   for v, x in zip(C, frac))
                for s in (product((1, 2, 4, 8), repeat=len(C)) if m else [()]):
                    cost = .07*sum(p[v]*log(r) + mass/r for v, r in zip(C, s))
                    z = {v: sum(t.values())/r for v, r in zip(C, s)} if m else t
                    offers = {e: z[e[0]]+z[e[1]] for e in inside}
                    price = size+term+cost+max(offers.values(), default=0)
                    if best is None or price < best[0]:
                        best = price, offers, m
        cells[C] = best
    winner = None
    for pi in parts(tuple(range(3))):
        owner = {v: C for C in pi for v in C}
        value = sum(cells[C][0] for C in pi) + sum(
            min(p[i], p[j]) for i, j in edges if owner[i] != owner[j])
        if winner is None or value < winner[0]:
            winner = value, owner, cells
    return winner


def budgets():
    full = tuple(combinations(range(3), 2))
    p, q = (1, 3, 1), (5, 1, 2)
    w = tuple(a+b for a, b in zip(p, q))
    cases = [p, q, w, tuple(2*a for a in p), (1, 1, 1)]
    branches = set()
    drops = 0
    for F in [()]+list(subsets(full)):
        for a in cases:
            v, owner, cells = toy_budget(F, a)
            if a == p:
                vp = v
            if a == q:
                vq = v
            if a == w:
                assert v >= vp+vq-1e-10
            if a == cases[3]:
                assert isclose(v, 2*vp)
            for e in F:
                i, j = e
                after = toy_budget(tuple(f for f in F if f != e), a)[0]
                if owner[i] != owner[j]:
                    need = min(a[i], a[j])
                    branches.add("cut")
                else:
                    _, z, m = cells[owner[i]]
                    need = z[e]-max((z[f] for f in z if f != e), default=0)
                    branches.add(m)
                assert v-after >= max(0, need)-1e-10
                drops += 1
    assert "cut" in branches and 1 in branches
    # With the actual parameters and at most four vertices, splitting off
    # all singletons wins. Each nonsingleton pays epsilon*d times its mass,
    # exceeding its new singletons' a1 times mass plus all internal cuts.
    # Use monotone prices along a path. In every subforest, root each
    # component at the higher-index end. A price layer then contains
    # the ancestors of each of its vertices. In root-first order each
    # distance squared is <= 1-q_edge^2, and fresh orthogonal residuals
    # attain equality in every layer. Thus B = log(4) times total
    # conductance. This equality need not hold for arbitrary prices.
    d = 2**72
    x = log(d)
    eps = 40*x/d**.25
    a1 = 4/eps
    assert eps*d > a1+3/2
    def value(F, p):
        c = conductances(F, p)
        live = sum(p[i] for i in range(4) if any(i in e for e in F))
        return (64*eps*sum(p[i]+p[j] for i, j in F)+live
                + eps*sum(entropy(p[i], p[j]) for i, j in F)
                + d**.75*log(4)*sum(c.values()) + a1*sum(p)+sum(c.values()))
    real = 0
    for p in product((1, 2, 5), repeat=4):
        if tuple(sorted(p)) != p:
            continue
        for F in subsets(((0, 1), (1, 2), (2, 3))):
            v = value(F, p)
            assert 0 < v <= 70*eps*d*sum(p)
            for e in F:
                after = value(tuple(f for f in F if f != e), p)
                assert v > after
                real += 1
    print("Budget:", drops, "finite-menu drops,", real, "forest drops at log d =", round(x, 3))


def entropy(a, b):
    return (a+b)*log(a+b)-a*log(a)-b*log(b)


def energy_checks():
    count = 0
    n = 5
    for edges in ([(0, 1), (1, 2), (2, 3), (3, 4)],
                  [(0, 1), (1, 2), (0, 2), (2, 3), (3, 4)],
                  [(0, j) for j in range(1, n)], list(combinations(range(n), 2))):
        d = max(sum(i in e for e in edges) for i in range(n))
        for p in ((1, 1, 1, 1, 1), (9, 1, 2, 25, 3), (4, 5, 20, 3, 1)):
            c = conductances(edges, p)
            def cut(S):
                return sum(c[e] for e in edges if (e[0] in S) != (e[1] in S))
            # Minimum over every subset, by size. hd is h times d.
            hd = {k: min(Q(cut(S), sum(p[v] for v in S))
                         for S in subsets(range(n)) if len(S) <= k)
                  for k in range(1, n+1)}
            for u in product((0, 1, 3), repeat=n):
                if sum(x > 0 for x in u) not in (1, 2):
                    continue
                E = sum(c[i, j]*(u[i]-u[j])**2 for i, j in edges)
                def mass(S):
                    return sum(p[v]*u[v]**2 for v in S)
                T = mass(range(n))
                assert hd[n//2]**2*T <= 4*d*E
                for v in range(n):
                    B = {v}
                    while len(B) < n:
                        old = mass(B)
                        B = B | {j for e in edges if B.intersection(e) for j in e}
                        T = mass(B)
                        assert hd[1]*p[v]*u[v]**2 <= 2*E+2*T
                        # Square only the positive part after removing the shell.
                        assert max(0, hd[len(B)]*T-d*(T-old))**2 <= 4*d*E*T
                        count += 1
    pairs = 0
    for a, b, c, d in product((.01, .25, .5, 1, 3, 11), repeat=4):
        w, z = a+c, b+d
        gap = entropy(w, z)-entropy(a, b)-entropy(c, d)
        assert gap+1e-11 >= min(w, z)*(a/w-b/z)**2
        p, q = Q(str(a))/(Q(str(a))+Q(str(b))), Q(str(c))/(Q(str(c))+Q(str(d)))
        w, z = p+q, 2-p-q
        assert w*z*abs(p/w-(1-p)/z) == abs(p-q)
        pairs += 1
    for eps in (.0001, .005, .014):
        for p, q in product((.0001, .04, .25, .5, 1, 5, 100), repeat=2):
            if min(1, p)*abs(p/(p+q)-.5) <= 4*eps:
                assert q >= min(1, p)-16*eps
        for need in (eps, .5*(1-64*eps), 1-64*eps):
            for a, b in product((0, .25, .5, .9, 1, 2), repeat=2):
                if a+b >= need+62*eps:
                    assert min(1, a)+min(1, b)-32*eps >= need+eps
    print("Voltage:", count, "ball checks and", pairs, "two-price checks")


def game(n, edges):
    # Each objective has its own minimax. Observe leads only at round
    # boundaries and the last unpaired move, never midway through a pair.
    masks = [sum(1 << k for k, e in enumerate(edges) if v in e) for v in range(n)]
    full = (1 << len(edges))-1

    count = [bin(i).count("1") for i in range(full+1)]

    def bits(mask):
        while mask:
            yield mask & -mask
            mask &= mask-1

    @lru_cache(None)
    def solve(maker, breaker):
        free = full ^ (maker | breaker)
        lead = max(count[maker & m]-count[breaker & m] for m in masks)
        if not free:
            return lead, max(count[maker & m] for m in masks)
        best, final = lead, 0
        for e in bits(free):
            left = free ^ e
            replies = [solve(maker | e, breaker | f) for f in bits(left)]
            if not left:
                replies = [solve(maker | e, breaker)]
            best = max(best, min(x for x, _ in replies))
            final = max(final, min(y for _, y in replies))
        return best, final

    answer = solve(0, 0)
    solve.cache_clear()
    return answer


def games():
    triangle = list(combinations(range(3), 2))
    boards = [
        ("empty", 3, []),
        ("last edge", 2, [(0, 1)]),
        ("triangle", 3, triangle),
        ("two triangles", 6, triangle+[(a+3, b+3) for a, b in triangle]),
        ("star", 5, [(0, j) for j in range(1, 5)]),
        ("path", 6, [(i, i+1) for i in range(5)]),
        ("K4", 4, list(combinations(range(4), 2))),
        ("K5", 5, list(combinations(range(5), 2))),
        ("K3,3", 6, list(product(range(3), range(3, 6)))),
        ("cube", 8, [(a, a ^ b) for a in range(8) for b in (1, 2, 4) if not a & b]),
    ]
    expected = [(0, 0), (1, 1), (2, 2), (2, 2), (1, 2),
                (2, 2), (1, 2), (2, 3), (1, 2), (1, 2)]
    assert len(boards) == len(expected)
    print("Exact games (peak round lead, final maximum Maker degree):")
    for (name, n, edges), reference in zip(boards, expected):
        answer = game(n, edges)
        assert answer == reference, (name, answer, reference)
        degrees = [sum(v in e for e in edges) for v in range(n)]
        d = max(2, max(degrees))
        assert answer[0] <= 2800*d**.75*log(d)
        if len(set(degrees)) == 1:
            assert answer[1] >= degrees[0]/2
        print(" ", name, answer)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please run without -O to keep the assertions enabled.")
    parameters()
    resistance()
    budgets()
    energy_checks()
    games()
    print("All checks passed.")
