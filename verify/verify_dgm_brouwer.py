#!/usr/bin/env python3
"""Independent exact checks of Theorems B and D of PAPER.md and of their corollaries.
Python standard library only; exact rational arithmetic and Sturm counts.  NOTHING here uses
the hull frame: every verdict comes from characteristic polynomials of additive compounds.
Parts are cited in PAPER.md as [B1]-[B3] and [D1]-[D6].

Notation.  For a rational zero-diagonal W, S_k(W) is the sum of the k largest real parts of the
nontrivial eigenvalues of L(W), Sigma_k(W) = sum_v T_k((W_uv)_{u != v}) (Theorem B) and
Br_k(W) = sum_{u<v} max(W_uv, W_vu, 0) + T_{C(k+1,2)}(min(W_uv^+, W_vu^+)) (Theorem D).

[B1] Theorem B.  For every order j: no real eigenvalue of L~(W)^[j] exceeds Sigma_j(W).  By
     Proposition 7.4 (SUPPLEMENT_PART_II.md) and the concavity of j -> Sigma_j this is equivalent to S_k <= Sigma_k for
     all k.  Families: all 4,096 labelled digraphs on 4 vertices; structured non-balanced
     digraphs on 7 and 8 vertices, unweighted and with heavy mixed-sign weights; random
     heavy-tailed signed matrices on 5..8 vertices.
[B2] Corollary B'(4): random rational square matrices M bordered by a sink, for W and -W.
[B3] Corollary B'(2): c_delta^(k)(a, b) > 0 for delta > 0 and c_0^(k)(a, b) >= 0 at random
     rational a, b >= 0 with overlapping supports (n = 4..7, all 1 <= k <= n-2).
[D1] Theorem D for every top-k sum, closed or split, by the spectral-abscissa polynomial
     prod_{I,J}(x - sigma_I - sigma_J) (no case analysis): all 4,096 labelled digraphs on 4
     vertices and random signed weighted matrices on 4, 5 and 6 vertices.
[D2] Theorem D (and Theorem B) on 108 random signed matrices and digraphs with 2-cycles on 6, 7 and
     8 vertices, by the neighbouring-order certificate of sturm_exact.certify_top_sums: the
     closed case uses order k, the split case orders k-1 and k+1, with cutoffs tightened by
     exact Sturm bisection where Br_{k-1} + Br_{k+1} > 2 Br_k.  The certificate is cross-checked
     against [D1]'s abscissa test on the 6-vertex instances.
[D3] Corollary D'(1) (Brouwer's inequality): all labelled graphs on at most 5 vertices and
     random graphs on 6 and 7 vertices.
[D4] Corollary D'(3) (Bahmani's Conjecture 4.5, signed): random signed symmetric rational
     matrices on 4..7 vertices; and the shift identity behind the second proof.
[D5] Corollary D'(5): Kothari-Tudose Lemma 3.2 is (3.3) for the nonsymmetric zero-row-sum
     matrix L(A_H - C(1_K)): identities and the inequality on all labelled split patterns with
     at most 6 vertices.
[D6] Remark 6.2 (average-cost and fixed-order budget facts): the out-star; the constructions
     attaining the trace value; the reciprocal K_3 at (k, h, n) = (2, 3, 3); a four-vertex
     digraph whose top conjugate pair has real part > 18/5, certified by an exact cubic
     (f(13/20) = 18317/250000 > 0, negative discriminant); the K_4 + sink equality family.
"""
import os
import random
import sys
import time

sys.dont_write_bytecode = True
os.environ["CUDA_VISIBLE_DEVICES"] = ""
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr  # noqa: E402
from itertools import product  # noqa: E402
from math import comb, ceil  # noqa: E402
from multiprocessing import Pool  # noqa: E402

from hull_frame_exact import (sigma_bound, brouwer_bound, top_k, s_plus, t_minus, laplacian)  # noqa: E402
from sturm_exact import (quotient, compound_charpoly, charpoly, peval, poly_from_roots, RootCounter,  # noqa: E402
                         check_closed_orders, certify_top_sums, compound_counters, abscissa_count)

FULL = "--full" in sys.argv


def _procs():
    for i, a in enumerate(sys.argv):
        if a == "--procs" and i + 1 < len(sys.argv):
            return max(1, int(sys.argv[i + 1]))
    return max(1, min(16, (os.cpu_count() or 2) - 1))


PROCS = _procs()


def mat(n):
    return [[Fr(0)] * n for _ in range(n)]


# ----------------------------------------------------------------------------- workers
def job_theorem_B(W):
    return sum(c for _, c in check_closed_orders(W, sigma_bound))


def job_abscissa_D(W):
    X = quotient(W)
    return sum(abscissa_count(X, j, brouwer_bound(W, j)) for j in range(1, len(W) - 1))


def job_certify(W):
    cnt = compound_counters(W)
    fd, td = certify_top_sums(W, brouwer_bound, cnt)
    fb, tb = certify_top_sums(W, sigma_bound, cnt)
    return fd, td, fb, tb


def job_brouwer(A):
    n = len(A)
    e = sum(A[u][v] for u in range(n) for v in range(u + 1, n))
    X = quotient([[Fr(x) for x in r] for r in A])
    # symmetric: all eigenvalues real, so S_k is the largest real eigenvalue of the k-th compound
    bad = sum(RootCounter(compound_charpoly(X, j)).above(e + comb(j + 1, 2)) for j in range(1, n - 1))
    assert 2 * e <= e + comb(n, 2)                         # k = n - 1 and k = n: trace
    return bad


def bahmani_rhs(W, k):
    n = len(W)
    w = [Fr(W[u][v]) for u in range(n) for v in range(u + 1, n)]
    q = comb(k + 1, 2)
    return top_k(w, q) + top_k(w, n * k - q)


def job_bahmani(W):
    n = len(W)
    X = quotient(W)
    bad = sum(RootCounter(compound_charpoly(X, j)).above(bahmani_rhs(W, j)) for j in range(1, n - 1))
    # k = n - 1: S_{n-1} = tr = 2 sum w; RHS = T_q(w) + T_{C(n,2)}(w) >= ... checked directly
    w = [Fr(W[u][v]) for u in range(n) for v in range(u + 1, n)]
    assert 2 * sum(w) <= bahmani_rhs(W, n - 1)
    for k in range(1, n):                                   # second proof: shifted Theorem D
        q = comb(k + 1, 2)
        t = sorted(w, reverse=True)[n * k - q - 1]          # t = w_(nk - q)
        Wt = [[(W[u][v] - t if u != v else Fr(0)) for v in range(n)] for u in range(n)]
        assert k * n * t + brouwer_bound(Wt, k) == bahmani_rhs(W, k), "shift identity"
        if all(x >= 0 for x in w):                          # Conjecture 4.1 from 4.5
            assert bahmani_rhs(W, k) <= sum(w) + top_k(w, q)
    return bad


def job_split(args):
    n, r, A = args
    E = sum(A[i][j] for i in range(r) for j in range(r, n))
    Wp = [[(Fr(A[u][v] - (1 if v < r else 0)) if u != v else Fr(0)) for v in range(n)] for u in range(n)]
    assert s_plus(Wp) == E and t_minus(Wp) == r * (n - r) - E
    XA, XW = quotient([[Fr(x) for x in row] for row in A]), quotient(Wp)
    assert all(XW[i][j] == XA[i][j] - (r if i == j else 0) for i in range(n - 1) for j in range(n - 1))
    # (star) for W' and for -W' via closed orders against s(W') and t(W') (Theorem 2(d) logic):
    bad = sum(c for _, c in check_closed_orders(Wp, lambda W, j: s_plus(W)))
    bad += sum(c for _, c in check_closed_orders([[-x for x in r_] for r_ in Wp], lambda W, j: s_plus(W)))
    return bad


# ----------------------------------------------------------------------------- families
def all_digraphs4():
    arcs = [(u, v) for u in range(4) for v in range(4) if u != v]
    for bits in range(1 << 12):
        W = mat(4)
        for i, (u, v) in enumerate(arcs):
            if bits >> i & 1:
                W[u][v] = Fr(1)
        yield W


def structured(n, rng):
    """Non-balanced extreme supports on n vertices (0/1 matrices)."""
    Z = lambda: [[0] * n for _ in range(n)]
    out = []
    for fb in (1, 2, 3):                                   # transitive tournament + feedback arcs
        A = Z()
        for u in range(n):
            for v in range(u + 1, n):
                A[u][v] = 1
        for _ in range(fb):
            u, v = sorted(rng.sample(range(n), 2))
            A[v][u] = 1
        out.append(A)
    for _ in range(2):                                     # random tournaments
        A = Z()
        for u in range(n):
            for v in range(u + 1, n):
                if rng.random() < 0.5:
                    A[u][v] = 1
                else:
                    A[v][u] = 1
        out.append(A)
    for ch in (1, 3, 6):                                   # directed cycle + chords
        A = Z()
        for u in range(n):
            A[u][(u + 1) % n] = 1
        for _ in range(ch):
            u, v = rng.sample(range(n), 2)
            A[u][v] = 1
        out.append(A)
    A = Z()                                                # hub with all in-arcs + path
    for u in range(1, n):
        A[u][0] = 1
    A[0][1] = 1
    for u in range(1, n - 1):
        A[u][u + 1] = 1
    out.append(A)
    A = Z()                                                # one-way K_{2 -> n-2} + back arcs
    for u in range(2):
        for v in range(2, n):
            A[u][v] = 1
    for _ in range(2):
        A[rng.randrange(2, n)][rng.randrange(2)] = 1
    out.append(A)
    A = Z()                                                # reciprocal K_4 + sinks
    for u in range(4):
        for v in range(n):
            if u != v:
                A[u][v] = 1
    out.append(A)
    return out


def family_B1(rng):
    fam = list(all_digraphs4())
    sizes = (7, 8) if FULL else (7,)
    for n in sizes:
        for A in structured(n, rng):
            fam.append([[Fr(x) for x in r] for r in A])
            W = mat(n)
            for u in range(n):
                for v in range(n):
                    if A[u][v]:
                        W[u][v] = Fr(rng.choice([1, 1, 2, 50, 100, -1, -30, 7]))
            fam.append(W)
    for n, reps in ((5, 30), (6, 20), (7, 8 if not FULL else 16), (8, 0 if not FULL else 8)):
        for _ in range(reps):
            dens = rng.choice([0.25, 0.5, 0.9])
            W = mat(n)
            for u in range(n):
                for v in range(n):
                    if u != v and rng.random() < dens:
                        W[u][v] = Fr(rng.choice([-100, -9, -3, -1, -1, 1, 1, 2, 5, 40, 100]), rng.choice([1, 1, 1, 2, 3]))
            fam.append(W)
    return fam


def rand_signed(rng, n, recip):
    W = mat(n)
    for u in range(n):
        for v in range(u + 1, n):
            t = rng.random()
            wa = Fr(rng.choice([-3, -1, 1, 1, 2, 5, 9]), rng.choice([1, 1, 2, 3]))
            wb = Fr(rng.choice([-3, -1, 1, 1, 2, 5, 9]), rng.choice([1, 1, 2, 3]))
            if t < recip:
                W[u][v], W[v][u] = wa, wb
            elif t < recip + (1 - recip) / 2:
                W[u][v] = wa
            else:
                W[v][u] = wb
    return W


def two_cycle_digraph(rng, n):
    W = mat(n)
    for u in range(n):
        for v in range(u + 1, n):
            t = rng.random()
            if t < 0.4:
                W[u][v] = W[v][u] = Fr(1)
            elif t < 0.6:
                W[u][v] = Fr(1)
            elif t < 0.8:
                W[v][u] = Fr(1)
    return W


# ----------------------------------------------------------------------------- [D6]
def budget_facts():
    facts = 0
    # out-star with three arcs, k = 1: Re lambda_1 = 3 > average cost 3/2 + C(2,2)
    W = mat(4)
    for v in (1, 2, 3):
        W[0][v] = Fr(1)
    assert charpoly(laplacian(W)) == poly_from_roots([Fr(3), Fr(0), Fr(0), Fr(0)])
    assert Fr(3) > Fr(3, 2) + 1 and brouwer_bound(W, 1) == 3          # Theorem D is attained
    facts += 1
    # trace value attained: k sources each sending h to r >= h sinks (weights h/r <= 1)
    for k, h, r in ((2, Fr(7, 2), 4), (3, Fr(4695, 1000), 5), (1, Fr(5, 2), 3), (2, Fr(18, 5), 4), (3, Fr(4695, 1000), 12)):
        n = k + r
        W = mat(n)
        for u in range(k):
            for j in range(r):
                W[u][k + j] = h / r
        assert all(0 <= x <= 1 for row in W for x in row)
        assert charpoly(laplacian(W)) == poly_from_roots([h] * k + [Fr(0)] * r)
        assert sum(sum(row) for row in W) / 2 == k * h / 2
        assert max(abs(W[u][v] - W[v][u]) / 2 for u in range(n) for v in range(n)) == h / (2 * r)
        if r == ceil(h):
            assert n == k + ceil(h)                                     # n_min(k, h) for h > k + 1
        facts += 1
    assert Fr(3) * Fr(4695, 1000) / 2 == Fr(70425, 10000)              # 3 h / 2 at h = 4.695
    # reciprocal K_{k+1} of weight h/(k+1): attains k h / 2 with n = k + 1 when h <= k + 1
    for k, h in ((2, Fr(3)), (1, Fr(2)), (3, Fr(7, 2)), (4, Fr(5))):
        n = k + 1
        W = [[(h / (k + 1) if u != v else Fr(0)) for v in range(n)] for u in range(n)]
        assert all(x <= 1 for row in W for x in row)
        assert charpoly(laplacian(W)) == poly_from_roots([h] * k + [Fr(0)])
        assert sum(sum(row) for row in W) / 2 == k * h / 2
        facts += 1
    # four-vertex digraph (edge order 01, 02, 03, 12, 13, 23), weights in [0, 1]
    fwd = [Fr(1), Fr(1), Fr(54, 100), Fr(98, 100), Fr(68, 100), Fr(71, 100)]
    rev = [Fr(1), Fr(1), Fr(0), Fr(94, 100), Fr(0), Fr(0)]
    W = mat(4)
    for (u, v), a, b in zip([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], fwd, rev):
        W[u][v], W[v][u] = a, b
    assert all(0 <= x <= 1 for row in W for x in row)
    assert sum(sum(row) for row in W) / 2 == Fr(157, 40)
    cp = charpoly(laplacian(W))
    assert cp == [Fr(0), -Fr(2083653, 250000), Fr(22019, 1250), -Fr(157, 20), Fr(1)]
    f = cp[1:]                                              # x^3 - (157/20) x^2 + ... (nontrivial part)
    a3, a2, a1, a0 = f[3], f[2], f[1], f[0]
    disc = 18 * a3 * a2 * a1 * a0 - 4 * a2 ** 3 * a0 + a2 ** 2 * a1 ** 2 - 4 * a3 * a1 ** 3 - 27 * a3 ** 2 * a0 ** 2
    assert peval(f, Fr(0)) < 0 and peval(f, Fr(13, 20)) == Fr(18317, 250000) > 0
    assert disc == -Fr(1818627, 312500000) < 0
    # one real root r in (0, 13/20) and a conjugate pair with sum 157/20 - r > 7.2
    assert Fr(157, 20) - Fr(13, 20) == Fr(72, 10)
    assert job_theorem_B(W) == 0 and job_abscissa_D(W) == 0
    facts += 1
    # K_4 + sink: spectrum {0, q, h, h, h}, h = 4 + q; equality in (1) at k = 3
    for q in (Fr(1, 3), Fr(139, 200), Fr(1)):
        h = 4 + q
        W = mat(5)
        for u in range(4):
            for v in range(4):
                if u != v:
                    W[u][v] = Fr(1)
            W[u][4] = q
        assert charpoly(laplacian(W)) == poly_from_roots([Fr(0), q, h, h, h])
        assert sigma_bound(W, 3) == 3 * h                                   # S_3 = 3h: equality in Theorem B
        assert 3 * h > sum(sum(row) for row in W) / 2 + 6                   # average-cost Brouwer line fails (h > 4)
        facts += 1
    return facts


def main():
    t0 = time.time()
    rng = random.Random(1217)
    print("verify_dgm_brouwer: %d worker processes%s" % (PROCS, " (FULL)" if FULL else ""))
    with Pool(PROCS) as pool:
        fam = family_B1(rng)
        bad = sum(pool.imap_unordered(job_theorem_B, fam, chunksize=8))
        print("[B1] Theorem B, real compound eigenvalues above Sigma_j: %d matrices (4,096 digraphs on 4 vertices,"
              " structured non-balanced, random signed); violations: %d" % (len(fam), bad))
        assert bad == 0
        b2 = []
        r2 = random.Random(55)
        for m in (3, 4, 5, 6):
            for _ in range(10 if not FULL else 20):
                Mx = [[Fr(r2.randint(-9, 9), r2.choice([1, 1, 2])) for _ in range(m)] for _ in range(m)]
                rs = [sum(row) for row in Mx]
                Wb = mat(m + 1)
                for i in range(m):
                    for j in range(m):
                        if i != j:
                            Wb[i][j] = -Mx[i][j]
                    Wb[i][m] = rs[i]
                assert laplacian(Wb) == [Mx[i] + [-rs[i]] for i in range(m)] + [[Fr(0)] * (m + 1)]
                assert s_plus(Wb) + t_minus(Wb) == sum(abs(Mx[i][j]) for i in range(m) for j in range(m) if i != j) + sum(abs(x) for x in rs)
                b2 += [Wb, [[-x for x in row] for row in Wb]]
        bad = sum(pool.imap_unordered(job_theorem_B, b2, chunksize=4))
        print("[B2] Corollary B'(4), bordered general matrices (W and -W): %d; violations: %d" % (len(b2), bad))
        assert bad == 0
        ev = 0
        r3 = random.Random(33)
        for n in (4, 5, 6, 7):
            for _ in range(6):
                a, b = mat(n), mat(n)
                for u in range(n):
                    for v in range(n):
                        if u != v:
                            if r3.random() < 0.5:
                                a[u][v] = Fr(r3.randint(0, 9), r3.randint(1, 3))
                            if r3.random() < 0.5:
                                b[u][v] = Fr(r3.randint(0, 40), r3.randint(1, 3))
                X = quotient([[a[u][v] - b[u][v] for v in range(n)] for u in range(n)])
                sa = sum(sum(r) for r in a)
                for k in range(1, n - 1):
                    if comb(n - 1, k) > 20:
                        continue
                    cp = compound_charpoly(X, k)
                    assert peval(cp, sa) >= 0 and peval(cp, sa + Fr(1, 9)) > 0
                    ev += 1
        print("[B3] Corollary B'(2), c_0 >= 0 and c_delta > 0 (delta = 1/9): %d exact evaluations" % ev)
        rD = random.Random(77)
        ab = list(all_digraphs4())
        n4 = len(ab)
        for n, reps in ((4, 200), (5, 120), (6, 6)):
            for _ in range(reps if not FULL else 2 * reps):
                ab.append(rand_signed(rD, n, rD.choice([0.2, 0.5, 0.9])))
        bad = sum(pool.imap_unordered(job_abscissa_D, ab, chunksize=8))
        print("[D1] Theorem D, every top-k sum (spectral abscissa): %d digraphs on 4 vertices + %d signed weighted"
              " on 4-6 vertices; violations: %d" % (n4, len(ab) - n4, bad))
        assert bad == 0
        cl = []
        for n, reps in ((6, 40), (7, 24), (8, 8)):
            for _ in range(reps):
                cl.append(rand_signed(rD, n, rD.choice([0.3, 0.6, 1.0])))
            for _ in range(reps // 2):
                cl.append(two_cycle_digraph(rD, n))
        assert len(cl) == 108
        res = list(pool.imap(job_certify, cl, chunksize=1))
        fd = sum(r[0] for r in res)
        td = sum(r[1] for r in res)
        fb = sum(r[2] for r in res)
        print("[D2] Theorems D and B, neighbouring-order certificates on %d matrices (6-8 vertices): "
              "failures %d and %d; Theorem D split cutoffs tightened by bisection: %d" % (len(cl), fd, fb, td))
        assert fd == 0 and fb == 0
        six = [W for W in cl if len(W) == 6][: (6 if not FULL else 60)]
        bad = sum(pool.imap_unordered(job_abscissa_D, six, chunksize=1))
        print("     cross-check by the abscissa test on %d of the 6-vertex matrices: violations %d" % (len(six), bad))
        assert bad == 0
        rB = random.Random(91)
        gl = []
        for n in (2, 3, 4, 5):
            pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
            for bits in range(1 << len(pairs)):
                A = [[0] * n for _ in range(n)]
                for i, (u, v) in enumerate(pairs):
                    if bits >> i & 1:
                        A[u][v] = A[v][u] = 1
                gl.append(A)
        for n, reps in ((6, 60), (7, 30)):
            for _ in range(reps):
                p = rB.choice([0.3, 0.5, 0.8])
                A = [[0] * n for _ in range(n)]
                for u in range(n):
                    for v in range(u + 1, n):
                        if rB.random() < p:
                            A[u][v] = A[v][u] = 1
                gl.append(A)
        bad = sum(pool.imap_unordered(job_brouwer, gl, chunksize=16))
        print("[D3] Corollary D'(1), Brouwer's inequality: %d graphs (all labelled n <= 5, random n = 6, 7);"
              " violations: %d" % (len(gl), bad))
        assert bad == 0
        bh = []
        for n, reps in ((4, 300), (5, 150), (6, 40), (7, 10)):
            for _ in range(reps if not FULL else 3 * reps):
                W = mat(n)
                nonneg = rB.random() < 0.3
                for u in range(n):
                    for v in range(u + 1, n):
                        x = Fr(rB.choice([-9, -3, -1, 0, 1, 2, 5, 9]), rB.choice([1, 2, 3]))
                        W[u][v] = W[v][u] = abs(x) if nonneg else x
                bh.append(W)
        bad = sum(pool.imap_unordered(job_bahmani, bh, chunksize=8))
        print("[D4] Corollary D'(3), Bahmani's signed Conjecture 4.5 (and 4.1 for nonnegative weights): %d symmetric"
              " matrices on 4-7 vertices; violations: %d; shift identity holds for every k" % (len(bh), bad))
        assert bad == 0
        sp = []
        for n in range(2, 7):
            for r in range(1, n):
                s = n - r
                for bits in product((0, 1), repeat=r * s):
                    A = [[0] * n for _ in range(n)]
                    for i in range(r):
                        for j in range(i + 1, r):
                            A[i][j] = A[j][i] = 1
                    for i in range(r):
                        for j in range(s):
                            if bits[i * s + j]:
                                A[i][r + j] = A[r + j][i] = 1
                    sp.append((n, r, A))
        bad = sum(pool.imap_unordered(job_split, sp, chunksize=16))
        print("[D5] Corollary D'(5), Kothari-Tudose Lemma 3.2 as (3.3) for L(A_H - C(1_K)): %d labelled split patterns"
              " (n <= 6); identities hold; violations: %d" % (len(sp), bad))
        assert bad == 0
    print("[D6] Remark 6.2, budget facts and witnesses verified: %d" % budget_facts())
    print("verify_dgm_brouwer: PASS (%.1f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
