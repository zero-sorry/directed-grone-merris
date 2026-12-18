#!/usr/bin/env python3
"""Exact checks of Proposition 11.4 of SUPPLEMENT_PART_II.md (terminal-cluster recursion), of the
single-sink obstruction that follows it, and of the n = 7 accounting of Section 11.4.  Python
standard library only; exact arithmetic.  Parts are cited in SUPPLEMENT_PART_II.md as [T1]-[T4].

Convention (SUPPLEMENT_PART_II.md, Section 11): for a support on m vertices with weights a, b >= 0,
    c^(j)_delta = prod_{|I| = j} (s(a) + delta - sum_{i in I} lambda~_i),
so c^(0)_delta = s(a) + delta, c^(m-1)_delta = t(b) + delta, and c^(j)_delta = 1 for j < 0 or
j > m - 1 (empty product).

[T1] Proposition 11.4(a): for random supports with a terminal cluster T (several sinks; a
     terminal 2-cycle; an acyclic tail of non-terminal vertices ending in sinks; mixtures),
         c^(k)_delta[U] = prod_{J subset {1..p-1}} c^(k-|J|)_{delta + s_T - alpha_J + beta_J}[U/T]
     as an exact rational identity for every 0 <= k <= n-1 (n = 5, 6, 7), including the
     endpoint conventions above for U/T; and s_T - alpha_J >= 0 for every J, so each shift is
     delta plus a nonnegative linear form (Proposition 11.4(b)).
[T2] The single-sink obstruction: for the 3-cycle 0->1->2->0 with the extra arc 1->3 and unit
     weights, det(delta I + L~(b)) = delta^3 + 4 delta^2 + 5 delta + 1 has no rational root,
     hence is irreducible over Q.  The tied-weight example: a reciprocal 2-cycle of weight w
     with equal exits c to a sink has the linear nontrivial eigenvalues c and c + 2w.
[T3] Burnside counts of isomorphism classes of source-free supports on 7 vertices with q arcs,
     split by the number of sinks (q = 7..20).  The totals reproduce 100 and 1,270 (Theorem 8 / Section 11.3)
     and 9,868 and 55,283 (Sections 11.3-11.4).  Supports with at least two sinks are settled by
     Proposition 11.4 and the n <= 6 certificates (Corollary 11.5).
[T4] Corollary B'(2) on source-free, sink-free supports at n = 7, 8: c_0^(k) >= 0 and
     c_delta^(k) > 0 for delta > 0 at exact rational points.
"""
import os
import random
import sys
import time

sys.dont_write_bytecode = True
os.environ["CUDA_VISIBLE_DEVICES"] = ""
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr  # noqa: E402
from itertools import combinations  # noqa: E402
from math import comb, factorial, gcd  # noqa: E402

from sturm_exact import quotient, compound_charpoly, charpoly, peval, poly_from_roots  # noqa: E402
from hull_frame_exact import laplacian  # noqa: E402

rng = random.Random(4242)


def c_delta(a, b, k, delta):
    """c^(k)_delta for weights (a, b) on m vertices, with the endpoint conventions."""
    m = len(a)
    s = sum(sum(r) for r in a)
    t = sum(sum(r) for r in b)
    if k < 0 or k > m - 1:
        return Fr(1)
    if k == 0:
        return s + delta
    if k == m - 1:
        return t + delta
    W = [[a[u][v] - b[u][v] for v in range(m)] for u in range(m)]
    return peval(compound_charpoly(quotient(W), k), s + delta)


def random_cluster_instance(n):
    """Support with a terminal cluster T = {m, ..., n-1} of the allowed type; S = {0..m-1}."""
    kind = rng.choice(["sinks", "twocycle", "tail", "mixed"])
    if kind == "sinks":
        tcomp = [("sink",)] * rng.randint(2, 3)
    elif kind == "twocycle":
        tcomp = [("cyc",)]
    elif kind == "tail":
        tcomp = [("sink",), ("single",)] + ([("single",)] if rng.random() < 0.5 else [])
    else:
        tcomp = [("sink",), ("cyc",)] + ([("single",)] if rng.random() < 0.4 else [])
    tsize = sum(2 if c[0] == "cyc" else 1 for c in tcomp)
    m = n - tsize
    if m < 2:
        return None
    a = [[Fr(0)] * n for _ in range(n)]
    b = [[Fr(0)] * n for _ in range(n)]

    def put(u, v, force=False):
        if force or rng.random() < 0.55:
            a[u][v] = Fr(rng.randint(0, 6), rng.randint(1, 3))
            b[u][v] = Fr(rng.randint(0, 6), rng.randint(1, 3))
            if a[u][v] == 0 and b[u][v] == 0:
                a[u][v] = Fr(1)
    for u in range(m):                                  # arcs inside S and from S into T
        for v in range(n):
            if v != u:
                put(u, v)
    verts = list(range(m, n))
    pos = 0
    sinks, singles, cycles = [], [], []
    for c in tcomp:
        if c[0] == "sink":
            sinks.append(verts[pos])
            pos += 1
        elif c[0] == "single":
            singles.append(verts[pos])
            pos += 1
        else:
            cycles.append((verts[pos], verts[pos + 1]))
            pos += 2
    for (x, y) in cycles:
        put(x, y, True)
        put(y, x, True)
    terminal = sinks + [x for c in cycles for x in c]
    for i, x in enumerate(singles):                     # acyclic tail inside T
        targets = singles[i + 1:] + terminal
        put(x, rng.choice(targets), True)
        for y in targets:
            put(x, y)
    forms = [(sum(a[x]), sum(b[x])) for x in singles]   # (alpha_j, beta_j)
    forms += [(a[x][y] + a[y][x], b[x][y] + b[y][x]) for (x, y) in cycles]
    forms += [(Fr(0), Fr(0))] * (len(sinks) + len(cycles) - 1)
    assert len(forms) == tsize - 1
    return a, b, m, forms


def check_cluster(target):
    done = 0
    while done < target:
        n = rng.choice([5, 6, 6, 7])
        inst = random_cluster_instance(n)
        if inst is None:
            continue
        a, b, m, forms = inst
        T = range(m, n)
        assert all(a[u][v] == 0 and b[u][v] == 0 for u in T for v in range(m)), "no arc leaves T"
        sT = sum(a[u][v] for u in T for v in T)
        qa = [[Fr(0)] * (m + 1) for _ in range(m + 1)]     # U/T: T merged into one sink
        qb = [[Fr(0)] * (m + 1) for _ in range(m + 1)]
        for u in range(m):
            for v in range(m):
                qa[u][v], qb[u][v] = a[u][v], b[u][v]
            qa[u][m] = sum(a[u][v] for v in T)
            qb[u][m] = sum(b[u][v] for v in T)
        delta = Fr(rng.randint(0, 5), rng.randint(1, 4))
        p1 = len(forms)
        for k in range(0, n):
            rhs = Fr(1)
            for size in range(p1 + 1):
                for J in combinations(range(p1), size):
                    al = sum(forms[j][0] for j in J)
                    be = sum(forms[j][1] for j in J)
                    assert sT - al >= 0
                    rhs *= c_delta(qa, qb, k - size, delta + sT - al + be)
            assert c_delta(a, b, k, delta) == rhs, ("terminal-cluster recursion", n, k)
        done += 1
    return done


def obstruction():
    b = [[Fr(0)] * 4 for _ in range(4)]
    for (u, v) in ((0, 1), (1, 2), (2, 0), (1, 3)):
        b[u][v] = Fr(1)
    cp = compound_charpoly(quotient([[-x for x in row] for row in b]), 1)   # det(x I + L~(b))
    assert cp == [Fr(1), Fr(5), Fr(4), Fr(1)]
    assert all(peval(cp, Fr(r)) != 0 for r in (1, -1))                     # rational root test
    for w, c in ((Fr(1), Fr(1)), (Fr(2, 3), Fr(5)), (Fr(7), Fr(1, 2))):
        W = [[Fr(0)] * 3 for _ in range(3)]
        W[0][1] = W[1][0] = w
        W[0][2] = W[1][2] = c
        assert charpoly(laplacian(W)) == poly_from_roots([Fr(0), c, c + 2 * w])
    return True


# ----------------------------------------------------------------------------- Burnside
def partitions(n, mx=None):
    mx = mx or n
    if n == 0:
        yield []
        return
    for first in range(min(n, mx), 0, -1):
        for rest in partitions(n - first, first):
            yield [first] + rest


def burnside(n, qmax):
    """Isomorphism classes of source-free digraphs on n vertices with q arcs, q <= qmax:
    all of them, those with no sink, and those with exactly one sink."""
    tot = {key: [0] * (qmax + 1) for key in (0, 1, "all")}
    for lam in partitions(n):
        r = len(lam)
        mult = factorial(n)
        for L in set(lam):
            c = lam.count(L)
            mult //= (L ** c) * factorial(c)
        orbits = []                                        # arc orbits: (tail cycle, head cycle, size)
        for i in range(r):
            for j in range(r):
                if i == j:
                    orbits += [(i, i, lam[i])] * (lam[i] - 1)
                else:
                    g = gcd(lam[i], lam[j])
                    orbits += [(i, j, lam[i] * lam[j] // g)] * g
        cache = {}
        for Z in range(1 << r):                            # Z: cycles forced to have no in-arc
            for Y in range(1 << r):                        # Y: cycles forced to have no out-arc
                p = [1] + [0] * qmax
                for (ti, hj, size) in orbits:
                    if (Z >> hj) & 1 or (Y >> ti) & 1:
                        continue
                    if size <= qmax:
                        p = [p[i] + (p[i - size] if i >= size else 0) for i in range(qmax + 1)]
                cache[(Z, Y)] = p

        def exact_sinkset(Y0):
            acc = [0] * (qmax + 1)
            for Z in range(1 << r):
                sz = -1 if bin(Z).count("1") % 2 else 1
                for Y in range(1 << r):
                    if Y & Y0 != Y0:
                        continue
                    sy = -1 if bin(Y ^ Y0).count("1") % 2 else 1
                    for q in range(qmax + 1):
                        acc[q] += sz * sy * cache[(Z, Y)][q]
            return acc
        no_sink = exact_sinkset(0)
        one_sink = [0] * (qmax + 1)
        for i in range(r):
            if lam[i] == 1:
                one_sink = [x + y for x, y in zip(one_sink, exact_sinkset(1 << i))]
        allsf = [0] * (qmax + 1)
        for Z in range(1 << r):
            sz = -1 if bin(Z).count("1") % 2 else 1
            for q in range(qmax + 1):
                allsf[q] += sz * cache[(Z, 0)][q]
        for q in range(qmax + 1):
            tot[0][q] += mult * no_sink[q]
            tot[1][q] += mult * one_sink[q]
            tot["all"][q] += mult * allsf[q]
    f = factorial(n)
    for key in tot:
        assert all(x % f == 0 for x in tot[key])
        tot[key] = [x // f for x in tot[key]]
    return tot


def positivity():
    cnt = 0
    for n in (7, 8):
        for _ in range(4 if n == 7 else 2):
            a = [[Fr(0)] * n for _ in range(n)]
            b = [[Fr(0)] * n for _ in range(n)]
            perm = list(range(n))
            rng.shuffle(perm)
            for i in range(n):                             # Hamiltonian cycle: no source, no sink
                u, v = perm[i], perm[(i + 1) % n]
                (a if rng.random() < 0.5 else b)[u][v] = Fr(rng.randint(1, 9), rng.randint(1, 3))
            for _ in range(rng.randint(2, 8)):
                u, v = rng.sample(range(n), 2)
                (a if rng.random() < 0.5 else b)[u][v] += Fr(rng.randint(1, 40), rng.randint(1, 3))
            for k in range(1, n - 1):
                if comb(n - 1, k) > 35:
                    continue
                assert c_delta(a, b, k, Fr(0)) >= 0 and c_delta(a, b, k, Fr(1, 7)) > 0
                cnt += 1
    return cnt


def main():
    t0 = time.time()
    full = "--full" in sys.argv
    print("[T1] Proposition 11.4, terminal-cluster recursion with endpoint conventions: %d random supports"
          " (n = 5..7, every k), exact" % check_cluster(150 if full else 60))
    obstruction()
    print("[T2] single-sink obstruction: delta^3 + 4 delta^2 + 5 delta + 1 has no rational root; tied weights"
          " (w, c) give the linear eigenvalues c, c + 2w")
    cnt = burnside(7, 20)
    assert cnt["all"][6] == 0 and cnt["all"][7] == 100 and cnt["all"][8] == 1270
    assert cnt["all"][9] == 9868 and cnt["all"][10] == 55283
    print("[T3] source-free supports on 7 vertices (isomorphism classes, Burnside):")
    print("       q      all   no sink   one sink   >= 2 sinks (settled by Corollary 11.5)")
    for q in range(7, 21):
        a, z0, z1 = cnt["all"][q], cnt[0][q], cnt[1][q]
        print("     %3d %9d %9d %10d %12d" % (q, a, z0, z1, a - z0 - z1))
    assert (cnt[0][9], cnt[1][9]) == (767, 3562) and (cnt[0][8], cnt[1][8]) == (43, 301)
    print("[T4] Corollary B'(2) on source-free, sink-free supports, n = 7, 8: %d exact evaluations" % positivity())
    print("verify_terminal_cluster: PASS (%.1f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
