#!/usr/bin/env python3
"""Computer checks for paper.tex. Standard library only, about a minute.
Each block names the statement it tests. The program does not prove the theorems."""
import random
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, erf, exp, floor, isqrt, log, pi, sqrt

def bits(x):
    return bin(x).count("1")

random.seed(2027)
def say(tag, *a): print(f"[{tag}]", *a, flush=True)

# ---------- the bounds of Theorems 1 and 2 ----------
def bound(d, r=None):
    """r = None is the bound for simple graphs, otherwise the bound for rank at most r."""
    L = log(((r or 2) - 1) * d + 1)
    a, b = (10.75, 73.5) if r is None else (22.05, 285.25)
    return min(d, a * sqrt(d * L) + b * L)

def first(r, part):
    """Least d with bound(d) < part * d. The quotient of the two terms by d decreases."""
    hi = 2
    while bound(hi, r) >= part * hi: hi *= 2
    lo = hi // 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if bound(mid, r) < part * mid: hi = mid
        else: lo = mid
    return hi

def check_bounds():
    for r in (None, 2, 3, 10):
        for d in [*range(2, 3000), *(int(10 ** (e / 7)) for e in range(24, 700))]:
            n = ((r or 2) - 1) * d
            assert bound(d, r) <= (15.5 if r is None else 31.2) * sqrt(d * log(n))
        name = "simple graphs" if r is None else f"rank {r}, repeated edges allowed"
        say("Theorems 1, 2", f"{name}: the lead is below d from d = {first(r, 1)}, below d/2 from "
            f"{first(r, .5)}, below d/3 from {first(r, 1/3)}")
    for d in (10 ** 4, 10 ** 5, 10 ** 6):
        lo, hi = isqrt(4 * d // 25) + 1, floor(bound(d))
        lo += (d - lo) % 2
        hi -= (d - hi) % 2
        if d == 10000: assert (lo, hi) == (42, 3938)
        say("Theorem 1", f"d = {d}: final regular lead at most {hi}, at least {lo}")

# ---------- the game on small graphs ----------
def cycle(n): return [(i, (i + 1) % n) for i in range(n)]
def complete(n): return list(combinations(range(n), 2))
def bipartite(n): return [(i, n + j) for i in range(n) for j in range(n)]
CUBE = [(v, v | b) for v in range(8) for b in (1, 2, 4) if not v & b]

def play(edges, vertices=None):
    """Exact values by exhaustion: (largest final degree Maker can force, largest degree
    Breaker can guarantee everywhere, least w such that Breaker keeps every lead at most w)."""
    needed = 1 + max((v for e in edges for v in e), default=-1)
    n = needed if vertices is None else vertices
    if n < max(1, needed):
        raise ValueError("Degree extrema require a nonempty vertex set containing every endpoint")
    full = (1 << len(edges)) - 1
    star = [sum(1 << i for i, e in enumerate(edges) if v in e) for v in range(n)]
    deg = lambda m, f: f(bits(m & s) for s in star)
    lead = lambda m, b: max(bits(m & s) - bits(b & s) for s in star)
    def solve(value, final_only):
        @lru_cache(None)
        def go(m, b):                       # Maker to move, all earlier rounds are finished
            free = full & ~(m | b)
            now = value(m, b) if not (final_only and free) else -99
            best = -99
            for i in range(len(edges)):
                if free >> i & 1:
                    m2, rest = m | 1 << i, free & ~(1 << i)
                    r = min((go(m2, b | 1 << j) for j in range(len(edges)) if rest >> j & 1),
                            default=None)
                    best = max(best, value(m2, b) if r is None else r)
            return max(now, best)
        return go(0, 0)
    return (solve(lambda m, b: deg(m, max), True), -solve(lambda m, b: -deg(b, min), True),
            solve(lead, False))

def check_game():
    for name, E, d in (("K4", complete(4), 3), ("K5", complete(5), 4), ("K3,3", bipartite(3), 3),
                       ("8-cycle", cycle(8), 2), ("cube", CUBE, 3)):
        M, B, w = play(E)
        assert M + B == d and .4 * sqrt(d) < 2 * M - d <= w <= d
        if name in ("K4", "K3,3", "cube"): assert B == 1    # Gyorffy, Lemma 6 and Observation 9
        say("game", f"{name}: Maker forces degree {M} of {d}, Breaker guarantees {B}, lead at most {w}")
    assert play([(0, 1)]) == (1, 0, 1)
    assert play([], vertices=1) == (0, 0, 0)
    assert play([()], vertices=1) == (0, 0, 0)
    assert play([(0, 1)] * 2) == (1, 1, 0)
    assert play([(0, 1)] * 3) == (2, 1, 1)
    assert play([(0, 1), (), (0, 1)]) == (1, 1, 0)
    say("game", "no moves, empty edges, parallel edges and an unanswered move checked")
    say("game", "single edge: Breaker gets 0, so d/2 - c sqrt(d log d) = 1/2 is false for d = 1")
    # Theorem 2, the example of large rank: the edges are the pairs (coordinate, bit)
    for d in (1, 2, 3, 4):
        E = [tuple(x for x in range(2 ** d) if x >> i & 1 == b) for i in range(d) for b in (0, 1)]
        assert all(len(e) == 2 ** (d - 1) for e in E) and play(E)[0] == d
    say("Theorem 2", "binary strings of length 1 to 4: Maker takes all d edges at some vertex")

# ---------- the region of good vectors, Lemmas 5 and 6 ----------
def poly(S, z, nb):
    @lru_cache(None)
    def q(T):
        if not T: return 1.0
        i = min(T)
        return q(T - {i}) - z[i] * q(T - nb[i])
    return q(frozenset(S))

def components(C, nb):
    C = set(C); out = []
    while C:
        U = {C.pop()}; grow = True
        while grow:
            new = {j for j in C if nb[j] & U}; grow = bool(new); U |= new; C -= new
        out.append(frozenset(U))
    return out

def minimizer(C, x, nb, cliques):
    """Block optimization along cliques, with the closed form from the proof of Lemma 6."""
    z = {i: 1 / (4 * len(nb)) for i in nb}
    for U in components(C, nb):
        B = [K for K in cliques if K <= U and (len(K) > 1 or len(U) == 1)]
        for _ in range(4000):
            move = 0
            for K in B:
                q = poly(U - K, z, nb); X = sum(x[i] for i in K)
                new = {i: x[i] / X * q / poly(U - nb[i], z, nb) for i in K}
                move = max([move] + [abs(new[i] - z[i]) for i in K]); z.update(new)
            if move < 1e-13: break
    return z

def cost(C, p, z): return sum(p[i] * -log(z[i]) for i in C)

def check_region():
    worst, tests, good = 1e9, 0, 0
    for _ in range(60):
        n = random.randint(3, 6); V = range(n)
        nb = {i: {i} for i in V}
        for i, j in combinations(V, 2):
            if random.random() < .55: nb[i].add(j); nb[j].add(i)
        nb = {i: frozenset(nb[i]) for i in V}
        cl = [frozenset(K) for r in range(1, n + 1) for K in combinations(V, r)
              if all(j in nb[i] for i, j in combinations(K, 2))]
        rnd = lambda: {i: random.expovariate(1) + .02 for i in V}
        S = frozenset(V); y = rnd(); z = minimizer(S, y, nb, cl)
        for r in range(n + 1):
            for T in combinations(V, r): assert poly(T, z, nb) > -1e-9; good += 1
        N = max(map(len, nb.values()))
        assert -1e-9 <= cost(S, y, z) <= sum(y.values()) * log(4 * N) + 1e-9     # Lemma 5
        for _ in range(12):
            p = rnd(); C = frozenset(i for i in V if random.random() < .8) or S
            LC = cost(C, p, minimizer(C, p, nb, cl)); q = rnd()
            s = {i: p[i] + q[i] for i in V}
            assert cost(C, s, minimizer(C, s, nb, cl)) >= LC + cost(C, q, minimizer(C, q, nb, cl)) - 1e-7
            for B in cl:
                if not B <= C: continue
                A = [i for i in B if random.random() < .5] or [min(B)]
                pA, pB = sum(p[i] for i in A), sum(p[i] for i in B)
                gap = pA - sum(y[i] for i in A) / sum(y[i] for i in B) * pB
                for t, c in ((.03, .5), (.3, .5), (2, .5), (.03, .6), (1 / 6, .6), (-.03, .6), (-1 / 6, .6)):
                    slack = cost(C, p, z) - LC - (t * gap - c * t * t * pA)
                    worst = min(worst, slack); tests += 1
                    assert slack > -1e-7
    say("Lemmas 5, 6", f"{good} signs, {tests} random comparisons, smallest slack {worst:.2e}")

# ---------- the numbers of Section 4 and of Lemma 10 ----------
def check_numbers():
    low = {}
    for graph in (True, False):
        best = 1e9
        for r in ((2,) if graph else (2, 3, 10, 10 ** 6)):
            for e in range(30, 900):
                d = 10 ** (e / 10); N = (r - 1) * d + 1; L = log(N); x = sqrt(d / L); eps = 1 + 1e-9
                a, b = (10.75, 73.5) if graph else (22.05, 285.25)
                W = a * sqrt(d * L) + b * L
                if W >= d: continue
                if graph:
                    assert x > 15.45 and L >= 7.2
                    eta, top, tau, sig = 8 / (x + 11.25), 14 / 3, 11 / 20, 1 / 20; K = 4 * L / eta
                    rad = lambda i: 1 if i == 0 else 23 * 6 ** (i - 1)
                    step = lambda i: 0 if i == 0 else 21 * 4 ** (i - 1)
                    assert eta <= .3 and (top - 2) * K >= 256
                else:
                    assert x > 31 and L >= 6
                    eta, top, tau, sig = 16 / (x + 12), 6, 3 / 8, 1 / 40; K = 15 * L / eta
                    rad = lambda i: 5 * 9 ** i
                    step = lambda i: 4 if i == 0 else 28 * 9 ** (i - 1)
                    assert eta <= 3 / 8
                assert sig * K >= 3
                h = lambda i: 0 if i == 0 else top - 6 / 3 ** i
                alpha = lambda i: 1 / (eta * 32 ** i)
                assert sum(alpha(i) * (log(4) + 2 * rad(i) * L) for i in range(40)) <= K        # (6)
                for i in range(25):
                    assert abs(alpha(i) * eta / 4 ** i * 128 ** i - 1) < 1e-9
                    assert alpha(i) * (1 + rad(i) * L) <= tau / 3 ** i * K                       # (7)
                    assert h(i) + tau / 3 ** i <= top * eps
                    start = 1 if i == 0 else rad(i - 1)
                    assert start + step(i) <= rad(i)
                    if i: assert 2 * start + step(i) <= rad(i)
                    if graph and i == 0: continue
                    assert h(i + 1) - h(i) >= 4 / 3 ** i - 1e-12
                    c = (tau + sig) / 3 ** i; lo, hi = h(i) + c, 1 + h(i) + c; inc = 4 / 3 ** i - c
                    if i == 0: grow = (lo + inc) / hi * (1 + inc / hi) ** 3
                    else:
                        # Check the Bernoulli lower bound even at the largest scales.
                        blocks, base = (21, 4) if graph else (28, 9)
                        assert step(i) == blocks * base ** (i - 1)
                        assert base ** (i - 1) * inc / hi >= (.29 if graph else .21)
                        grow = (1.29 if graph else 1.21) ** blocks * lo / hi
                    assert grow > 128
                slack = (1 - .675 * eta) * W - ((6 + top) * K + 2 + .675 * eta * d)
                assert slack >= -1e-12 * W              # exact version below
                if d < 1e12: best = min(best, slack / W)
        low["graphs" if graph else "boards"] = f"{best:.1e}"
    assert 121 ** 28 >= 200 * 100 ** 28 and 129 ** 21 >= 200 * 100 ** 21
    # the last step of Section 7 as polynomials in x, exactly
    for A, B, C, D, E, F, G, x0 in ((Q(45, 4), 12, Q(1, 3), Q(54, 5), Q(6, 5), Q(2205, 100), Q(28525, 100), 31),
                                    (Q(16, 3), Q(45, 4), Q(2, 7), Q(27, 5), Q(117, 20), Q(1075, 100), Q(735, 10), Q(1545, 100))):
        c2 = F - A - D; c1 = G + E * F - 2 * A * B - C; c0 = E * G - A * B * B - C * B
        assert c2 >= 0 and 2 * c2 * x0 + c1 >= 0 and c2 * x0 ** 2 + c1 * x0 + c0 >= 0
    say("Section 4, Lemma 10", f"all inequalities hold on a grid of d up to 1e90, relative slack up to 1e12: {low}")

# ---------- restriction and transfer, Lemmas 9 and 12 ----------
def check_restriction():
    """Lemma 9(a) for one charge whose dependency graph is complete. There L(C,p) is the entropy
    sum p_i log(p(C)/p_i) and the minimizer at y on S is y_i / y(S)."""
    worst = 1e9
    for _ in range(40000):
        n = random.randint(2, 8); V = range(n)
        p, y = ([random.expovariate(1) ** 2 + 1e-4 for _ in V] for _ in "py")
        S0 = [i for i in V if random.random() < .85] or [0]          # the superset
        C = [i for i in S0 if random.random() < .85] or S0[:1]
        S = [i for i in C if random.random() < .5]; R = [i for i in C if i not in S]
        F = [[i for i in V if random.random() < .4] for _ in range(4)]
        alpha, al, fee = random.expovariate(1), random.expovariate(1), random.expovariate(1)
        def part(A):
            P = sum(p[i] for i in A); Y = sum(y[i] for i in S0)
            peak = max([0] + [sum(y[i] for i in f) for f in F if set(f) <= set(A)])
            return (fee * P + alpha * sum(p[i] * log(Y / y[i]) for i in A)
                    + al * sum(y[i] - p[i] * log(y[i] / P) for i in A) + peak)
        PS = sum(p[i] for i in S)
        H = alpha * sum(p[i] * log(PS / p[i]) for i in S)
        slack = part(C) - part(R) - fee * PS - H
        worst = min(worst, slack); assert slack > -1e-9
    say("Lemma 9", f"40000 random restrictions, smallest slack {worst:.1e}")

def check_transfer():
    """Lemma 12 for one charge, complete dependency graph, chains e, C and f, C.
    Random starts, then a search downhill for a counterexample."""
    H = lambda p: sum(a * log(sum(p) / a) for a in p)
    def slack(p, q, r, f, eta):
        s, u = sum(p[:r]), sum(q[:r])
        p = [a / s for a in p]; q = [a / u for a in q]               # e = {0..r-1} costs 1 at both
        g = (100 * (H([a + b / 100 for a, b in zip(p, q)]) - H(p)) - H(q)) / eta
        assert g > -1e-6
        a = min(1, sum(p[i] for i in f))
        first = min(q[v] - p[v] for v in range(r)) + .67 * eta + 5 * g
        return min(first, sum(q[i] for i in f) - (a - .67 * eta - 5 * g))
    worst = 1e9
    for _ in range(1500):
        n = random.randint(3, 8); r = random.randint(2, n); eta = random.uniform(.01, .375)
        f = random.sample(range(n), random.randint(1, r))
        p = [random.expovariate(1) ** 2 + 1e-3 for _ in range(n)]
        q = [a * exp(random.gauss(0, .3)) for a in p]
        now = slack(p, q, r, f, eta)
        for _ in range(60):
            i = random.randrange(n); w = exp(random.gauss(0, .3)); P, R = p[:], q[:]
            if random.random() < .5: P[i] *= w
            else: R[i] *= w
            new = slack(P, R, r, f, eta)
            if new < now: now, p, q = new, P, R
        worst = min(worst, now / eta); assert now >= 0
    say("Lemma 12", f"90000 steps of a search for a counterexample, smallest slack {worst:.3f} eta")

# ---------- Maker's side, Section 8 ----------
def excess(n):
    """2^n U(n, b) for b = 0, 1, 2, ... by counting sign sequences"""
    counts = [(2 * j - n, comb(n, j)) for j in range(n + 1)]
    return lambda b: sum(c * (s - b) ** 2 for s, c in counts if s > b)

def check_walk():
    margin = 9
    for n in [*range(1, 400), 2000, 5000]:
        U = excess(n); e = n % 2; mu = Q(comb(n, (n + e) // 2), 2 ** n)
        k = (n + e) // 2
        central = lambda i: (2 * i + Q(1, 2)) * Q(comb(2 * i, i), 4 ** i) ** 2
        assert central(k) == (n + Q(1, 2) + e) * mu ** 2 < Q(16, 25)
        assert central(k + 1) / central(k) == 1 + Q(1, (4*k + 1) * (2*k + 2)**2)
        assert sum(abs(2 * j - n) * comb(n, j) for j in range(n + 1)) == (n + e) * mu * 2 ** n
        for b in range(isqrt(4 * n // 25) + 1):
            lattice = sum((b - abs(j))**2 for j in range(-b, b+1) if j % 2 == e)
            assert 3 * lattice == b**3 + (2 - 3*e) * b
            # g(b) >= 0 before taking square roots.
            assert (Q(n, 2) + b*b)**2 * (n + e + Q(1, 2)) >= (
                Q(4, 5) * b * (2*n + e + Q(b*b+2, 3)))**2
            low = (n + b * b - mu * b * (2 * n + e + Q(b * b + 2, 3))) / 2
            exact = Q(U(b), 2 ** n)
            assert low <= exact and 4 * low > n
            margin = min(margin, float(4 * exact / n))
    say("Lemma 15", f"exact for n < 400, 2000 and 5000, least value of 4U(n,b)/n: {margin:.4f}")
    G = lambda b: .5 * (1 + b * b) * (1 - erf(b / sqrt(2))) - b * exp(-b * b / 2) / sqrt(2 * pi)
    lo, hi = 0, 1
    for _ in range(60):
        mid = (lo + hi) / 2
        if 4 * G(mid) > 1: lo = mid
        else: hi = mid
    say("Proposition 16", f"for large d the potentials reach a lead of {lo:.4f} sqrt(d)")

def maker_wins(edges, breaker):
    """Play the strategy of Lemma 13 with the potential of Lemma 14 and follow the potential."""
    n = 1 + max(map(max, edges)); inc = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges): inc[u].append(i); inc[v].append(i)
    deg = [len(a) for a in inc]; used = [v for v in range(n) if deg[v]]
    top = max(deg)
    d = sum(deg) // n; b = isqrt(4 * d // 25)
    U = [{y: float(max(-y, 0)) ** 2 for y in range(b - 2 * top - 3, b + 2 * top + 4)}]
    for t in range(top): U.append({y: (U[t][y - 1] + U[t][y + 1]) / 2 for y in U[t] if y - 1 in U[t] and y + 1 in U[t]})
    c = sum(deg) / sum(U[deg[v]][b] for v in range(n)); assert c < 4
    P = lambda x, t: c * U[t][b - x] - t
    x, t, free = [0] * n, deg[:], set(range(len(edges)))
    weight = lambda v: P(x[v] + 1, t[v] - 1) - P(x[v], t[v]) - 1
    total = sum(P(0, t[v]) for v in used); assert abs(total) < 1e-6
    while free:
        won = [v for v in range(n) if x[v] > b]
        hot = [i for v in won for i in inc[v] if i in free]
        e = hot[0] if hot else max(free, key=lambda i: weight(edges[i][0]) + weight(edges[i][1]))
        before = x[:], t[:]; free.discard(e)
        f = breaker(edges, free, x, t, e, inc, weight if not won else None) if free else None
        for v in edges[e]: x[v] += 1; t[v] -= 1
        if f is not None:
            free.discard(f)
            for v in edges[f]: x[v] -= 1; t[v] -= 1
        if won: assert all(x[v] >= before[0][v] for v in won[:1] if hot or not t[v])
        elif f is not None:
            new = sum(P(x[v], t[v]) for v in used); assert new > total; total = new   # Lemma 13
    assert max(x) >= b + 1
    return d, b + 1, max(x)

def check_maker():
    def rand(E, free, x, t, e, inc, w): return random.choice(tuple(free))
    def near(E, free, x, t, e, inc, w):                 # answer at the end with the larger lead
        for v in sorted(E[e], key=lambda v: -x[v]):
            here = [i for i in inc[v] if i in free]
            if here: return max(here, key=lambda i: sum(x[u] for u in E[i]))
        return max(free, key=lambda i: sum(x[u] for u in E[i]))
    def greedy(E, free, x, t, e, inc, w):               # take what Maker would take next
        if w is None: return near(E, free, x, t, e, inc, w)
        return max(free, key=lambda i: w(E[i][0]) + w(E[i][1]))
    circ = lambda n, k: [(i, (i + j) % n) for i in range(n) for j in range(1, k + 1)]
    sparse = [e for e in complete(60) if random.random() < (.9 if max(e) < 30 else .3)]
    for name, E in (("K8", complete(8)), ("K27", complete(27)), ("K12,12", bipartite(12)),
                    ("circulant graph, 90 vertices", circ(90, 13)), ("circulant graph, 130 vertices", circ(130, 29)),
                    ("irregular graph, 60 vertices", sparse)):
        got = [maker_wins(E, B) for B in (rand, near, greedy)]
        say("Theorem 3", f"{name}, floor of average degree {got[0][0]}: Theorem 3 promises a lead of {got[0][1]}, "
            f"played against three opponents: {', '.join(str(g[2]) for g in got)}")

# ---------- large rank, Theorem 17 ----------
def beck(d, r, k, eps):
    """The right side in the proof of Theorem 17(a), with the exponent (d-k)/2 rounded down."""
    return (1 + eps) ** k * (eps * eps * d / (2 * r) + (1 - eps * eps) ** ((d - k) // 2))

def plane_play(q, k, eps, breaker):
    """Maker's weights on the affine plane of prime order q. Returns the largest lead after a round."""
    points = [(x, y) for x in range(q) for y in range(q)]
    lines = lambda x, y: [m * q + (y - m * x) % q for m in range(q)] + [q * q + x]
    on = {a: lines(*a) for a in points}; pts = [[] for _ in range(q * q + q)]
    for a in points:
        for l in on[a]: pts[l].append(a)
    assert all(len(p) == q for p in pts)
    w, lead = [1.0] * len(pts), [0] * len(pts)
    weight, free, top, total = {a: q + 1.0 for a in points}, set(points), 0, float(len(pts))
    def take(a, sign):
        free.discard(a)
        for l in on[a]:
            step = sign * eps * w[l]; w[l] += step; lead[l] += sign
            for b in pts[l]: weight[b] += step
    while free:
        e = max(sorted(free), key=weight.get); before = w[:]; take(e, 1)
        if free:
            f = breaker(sorted(free), e, lead, on); take(f, -1)
            both = set(on[e]) & set(on[f]); assert len(both) == 1
            new = sum(w); assert new >= total - eps * eps * before[both.pop()] - 1e-6
            total = new
        top = max(top, max(lead))
    return top

def check_plane():
    worst = 0
    for i in range(0, 200):
        r = 200000 * 10 ** (i / 4); L = log(r)
        for d in (100 * L, 1000 * L, r, r * r):
            d = floor(d) + 1; eps = sqrt(L / d); k = floor(sqrt(d * L) / 4)
            assert eps <= .1 and k <= d / 40 and (d - k) / 2 >= .48 * d
            last = r ** .25 * (L / (2 * r) + r ** -.48)
            if d < 1e12: worst = max(worst, beck(d, r, k, eps)); assert beck(d, r, k, eps) < .11
            assert last < .1
    say("Theorem 17", f"the condition holds on a grid of r from 200000 and d, largest value {worst:.3f}")
    ratio = 31.2 * sqrt(2) * 4
    say("Theorem 17", f"on affine planes the two bounds differ by a factor {ratio:.1f}")
    def rand(free, e, lead, on): return random.choice(free)
    def near(free, e, lead, on): return max(free, key=lambda a: sum(3.0 ** lead[l] for l in on[a]))
    for q in (7, 13, 23):
        k, eps = max((k, -i) for k in range(q) for i in range(1, 100) if beck(q, q + 1, k, i / 100) < 1)
        got = [plane_play(q, k, -eps / 100, b) for b in (rand, near)]
        assert min(got) > k
        say("Theorem 17", f"affine plane of order {q}: the proof gives a lead of {k + 1}, "
            f"played against two opponents: {got[0]}, {got[1]}")

# ---------- infinite graphs, Section 10 ----------
def check_infinite():
    # the second bound in Theorem 18(c), as 8s - w(d)/2 - 1 >= 0 with s = sqrt(d log d)
    least = min(8 * sqrt(d * log(d)) - bound(d) / 2 - 1
                for d in [*range(2, 10 ** 5), *(10 ** k for k in range(5, 60))])
    assert least > 0
    say("Theorem 18(c)", f"the constant 8 holds on a range of d, least slack {least:.2f}")
    # one copy of K4 in Theorem 18(d), by exhaustion
    E = complete(4); star = [sum(1 << i for i, e in enumerate(E) if v in e) for v in range(4)]
    def left(M, B): return [i for i in range(6) if not (M | B) >> i & 1]
    @lru_cache(None)
    def full(M, B):     # Breaker answers in the copy and ends with an edge at every vertex
        free = left(M, B)
        return all(any(full(M | 1 << e, B | 1 << f) for f in free if f != e) for e in free) if free \
            else all(B & s for s in star)
    @lru_cache(None)
    def short(M, B):    # Maker, to move, gets all edges at a vertex even if Breaker may pass
        return any(M & s == s for s in star) or any(
            all(short(M | 1 << e, B | b) for b in [0] + [1 << f for f in left(M, B) if f != e]) for e in left(M, B))
    assert full(0, 0) and short(1, 0) and not short(0, 0)
    say("Theorem 18(d)", "K4: Breaker holds a copy if he always answers in it. "
        "Maker wins a copy where she has one edge, he has none and she is to move")
    # the pairs in the rooted tree, on a finite piece of depth 3
    for d in (3, 4, 9, 12, 13):
        edges, level, n, mate = [], [0], 1, {}
        for _ in range(3):
            new = []
            for p in level:
                kids = []
                for _ in range(d - (p > 0)):
                    kids.append(len(edges)); edges.append((p, n)); new.append(n); n += 1
                for a, b in zip(kids[::2], kids[1::2]): mate[a], mate[b] = b, a
            level = new
        x, m, free = [0] * n, [0] * n, set(range(len(edges)))
        while free:
            some = random.sample(sorted(free), min(30, len(free)))
            e = max(some, key=lambda i: max(x[v] for v in edges[i])); free.remove(e)
            for v in edges[e]: x[v] += 1; m[v] += 1
            if free:
                f = mate.get(e)
                if f not in free: f = random.choice(sorted(free))
                free.remove(f)
                for v in edges[f]: x[v] -= 1
            assert max(x[v] for v in edges[e]) <= 2 and max(m[v] for v in edges[e]) <= d // 2 + 1
    say("Section 10", "tree: with the pairs the lead stays at most 2 and Maker has at most d/2 + 1 edges at a vertex")

if __name__ == "__main__":
    check_bounds(); check_numbers(); check_region(); check_restriction(); check_transfer()
    check_walk(); check_maker(); check_game(); check_plane(); check_infinite()
    print("all checks pass")
