#!/usr/bin/env python3
"""Exact checks of Part I of PAPER.md: Lemma 1, Theorem A and its remarks, Lemma 2, Theorem C,
and the bounds of Theorems B(a) and D on designed spectra.  Python standard library only; all
arithmetic is exact (fractions.Fraction).  Parts are cited in PAPER.md as [H1]-[H8].

[H1] Theorem A and Lemma 1(b)(c) on rational configurations (generic, integer-grid with repeated
     points, collinear and coplanar boundary points and non-simplicial facets, cubes,
     cross-polytope, prism, hexagon):
       (F1) sum_u beta_u = 0                 (F2) sum_u beta_u p_u^T = I_k   (dual frame)
       (F3) 0 <= Theta_uv <= 1, Theta_vv = 0  (F4) every column of Theta sums to k
       (F5) for every apex p_v the pyramid volumes over the boundary simplices are >= 0 and
            add up to Vol K (this is the formula for Theta in Theorem A)
       (F6) det(x I - Theta) = x^(n-k-1) (x - k) (x + 1)^k    (Lemma 1(c); includes the
            n-k-1 isolated vertices)
       (F7) sum_{u<v} Theta_uv Theta_vu = C(k+1, 2); with c = Theta_uv Theta_vu and
            d = Theta_uv + Theta_vu - c: 0 <= c, d <= 1, sum d = nk - C(k+1, 2), and
            sum_{u<v} (Theta_uv + Theta_vu - 1)_+ <= C(k+1, 2)
[H2] Lemma 1(a) and Theorem B(a): for rational signed W built so that L(W) Phi = Phi M + 1 gamma,
     tr M = sum_{u != v} W_uv Theta_uv and sum_v B_k(col v) <= tr M <= sum_v T_k(col v).
[H3] Lemma 1(d) on nested configurations (coordinate prefixes), and the split certificate of
     Theorem C: the average of the frames of dimensions k-1 and k+1 (the zero matrix when
     k - 1 = 0) has column sums k, entries in [0,1] and pair sum C(k+1, 2) - 1/4.
[H4] Natural instances: all 56 nonempty threshold graphs on 3..6 vertices (rational spectra; for a
     selected top-k eigenspace basis at equality in Grone-Merris, the certificate columns attain T_k), and acyclic signed digraphs.
[H5] Lemma 2 and Theorems B, C, D on designed real Jordan forms: defective real Jordan blocks,
     defective complex Jordan blocks (real form [[C, I], [0, C]]), real-part ties between a
     real eigenvalue and a conjugate pair (both admissible orders), and a split at k = 1.
     For every k: the invariant flag, tr = S_k, Theorem C (i)-(iii) with pair sums C(k+1,2) or
     C(k+1,2) - 1/4, nesting via Lemma 1(d), and S_k <= Sigma_k(W), S_k <= Theorem D bound.
[H6] The worked example of Section 5 (triangle plus sink, k = 2): Theta is computed exactly
     and attains (1) with equality.
[H7] Witnesses for the remarks after Theorem A: Theta depends on the boundary dissection (unit
     cube: two face-diagonal dissections, and the coordinate reflection with the standard
     pulling dissection); a non-vertex boundary point used as a simplex vertex gets a nonzero
     row; splitting a repeated corner between two labels breaks the J - I pattern of a simplex;
     at a repeated extreme point the zero row of the unused label is not a one-sided volume
     derivative (k = 1); affine invariance with a transported dissection.
[H8] Negative controls, asserted to fail: (N1) the max-volume-simplex frame has an entry 2;
     (N2) zero row sums are needed: the matrices of Remark 3.3 with m = 8, eps = 1/2 are
     instantiated and their positive real parts sum to 5 > tr M_1 = 3, and M = I_3 violates the
     unbordered form of (3.3); (N3) a mis-oriented normal breaks the dual-frame identity.
"""
import os
import random
import sys
import time

sys.dont_write_bytecode = True
os.environ["CUDA_VISIBLE_DEVICES"] = ""
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr  # noqa: E402
from itertools import combinations, product  # noqa: E402
from math import comb  # noqa: E402

from hull_frame_exact import (det, rank, solve, inverse, matmul, dot, sub, spans, hull_frame,  # noqa: E402
                              frame_from_dissection, laplacian, top_k, bottom_k, column,
                              sigma_bound, brouwer_bound, pair_sum)
from sturm_exact import charpoly, poly_from_roots, poly_mul, certify_top_sums  # noqa: E402

FULL = "--full" in sys.argv
rng = random.Random(20261217)
STATS = {"configs": 0, "degenerate": 0, "W_pairs": 0, "flags": 0, "splits": 0, "threshold": 0,
         "threshold_eq": 0, "acyclic": 0, "designed_W": 0, "designed_k": 0, "designed_split": 0,
         "designed_sturm": 0, "theta_min": Fr(1), "theta_max": Fr(0), "pair_attained": 0}


# ----------------------------------------------------------------------------- [H1]
def check_frame(P, frame=None):
    n, k = len(P), len(P[0])
    kfv, beta, theta, bs = frame if frame is not None else hull_frame(P)
    for j in range(k):                                                     # (F1)
        assert sum(beta[u][j] for u in range(n)) == 0, "F1"
    for i in range(k):                                                     # (F2)
        for j in range(k):
            assert sum(beta[u][i] * P[u][j] for u in range(n)) == (1 if i == j else 0), "F2"
    for v in range(n):                                                     # (F3), (F4)
        assert theta[v][v] == 0
        col = [theta[u][v] for u in range(n)]
        assert all(0 <= x <= 1 for x in col), "F3"
        assert sum(col) == k, "F4"
        STATS["theta_min"] = min(STATS["theta_min"], min(col))
        STATS["theta_max"] = max(STATS["theta_max"], max(col))
    for v in range(n):                                                     # (F5)
        pyr = [dot(nt, sub(P[s[0]], P[v])) for s, nt in bs]
        assert all(x >= 0 for x in pyr) and sum(pyr) == kfv, "F5"
        for u in range(n):
            assert theta[u][v] == sum(x for (s, _), x in zip(bs, pyr) if u in s) / kfv, "F5 formula"
    target = poly_mul(poly_from_roots([Fr(0)] * (n - k - 1) + [Fr(k)]), poly_from_roots([Fr(-1)] * k))
    assert charpoly(theta) == target, "F6"                                 # (F6)
    q = comb(k + 1, 2)
    assert pair_sum(theta) == q, "F7"                                      # (F7)
    dsum = Fr(0)
    for u in range(n):
        for v in range(u + 1, n):
            c = theta[u][v] * theta[v][u]
            d = theta[u][v] + theta[v][u] - c
            assert 0 <= c <= 1 and 0 <= d <= 1
            dsum += d
    assert dsum == n * k - q
    g = sum(max(theta[u][v] + theta[v][u] - 1, 0) for u in range(n) for v in range(u + 1, n))
    assert g <= q
    STATS["pair_attained"] += (g == q)
    STATS["configs"] += 1
    return kfv, beta, theta, bs


def gen_configs():
    for k in (1, 2, 3, 4):                                                 # generic rational
        for n in range(k + 1, (k + 7) if k < 4 else (k + 5)):
            for _ in range((12 if k < 4 else 4) * (3 if FULL else 1)):
                P = [tuple(Fr(rng.randint(-20, 20), rng.randint(1, 5)) for _ in range(k)) for _ in range(n)]
                if spans(P):
                    yield P, False
    for k in (1, 2, 3, 4):                                                 # integer grid: degenerate
        for n in range(k + 2, (k + 8) if k < 4 else (k + 5)):
            for _ in range((14 if k < 4 else 4) * (3 if FULL else 1)):
                P = [tuple(Fr(rng.randint(0, 2)) for _ in range(k)) for _ in range(n)]
                if spans(P):
                    yield P, True
    cube3 = [tuple(Fr(x) for x in v) for v in product((0, 1), repeat=3)]
    yield cube3, True
    yield cube3 + [(Fr(1, 2), Fr(1, 2), Fr(1, 2)), (Fr(1, 2), Fr(1, 2), Fr(0)), (Fr(1), Fr(1), Fr(1))], True
    cube4 = [tuple(Fr(x) for x in v) for v in product((0, 1), repeat=4)]
    yield cube4[:11] + [cube4[15]], True
    octa = []
    for i in range(3):
        for s in (1, -1):
            v = [Fr(0)] * 3
            v[i] = Fr(s)
            octa.append(tuple(v))
    yield octa + [(Fr(0), Fr(0), Fr(0))], True
    yield [(Fr(0), Fr(0), Fr(0)), (Fr(2), Fr(0), Fr(0)), (Fr(0), Fr(2), Fr(0)), (Fr(0), Fr(0), Fr(3)),
           (Fr(2), Fr(0), Fr(3)), (Fr(0), Fr(2), Fr(3)), (Fr(1), Fr(1), Fr(3))], True
    yield [(Fr(2), Fr(0)), (Fr(1), Fr(2)), (Fr(-1), Fr(2)), (Fr(-2), Fr(0)), (Fr(-1), Fr(-2)), (Fr(1), Fr(-2))], False


# ----------------------------------------------------------------------------- [H2]
def random_W_for(P, sparse=False):
    """Random rational M, gamma and a signed zero-diagonal W with L(W) Phi = Phi M + 1 gamma."""
    n, k = len(P), len(P[0])
    M = [[Fr(rng.randint(-6, 6), rng.randint(1, 4)) for _ in range(k)] for _ in range(k)]
    gam = [Fr(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(k)]
    W = [[Fr(0)] * n for _ in range(n)]
    for u in range(n):
        target = [sum(P[u][i] * M[i][j] for i in range(k)) + gam[j] for j in range(k)]
        others = [v for v in range(n) if v != u]
        rng.shuffle(others)
        piv = next(c for c in combinations(others, k)
                   if det([[P[u][j] - P[v][j] for v in c] for j in range(k)]) != 0)
        rhs = list(target)
        for v in others:
            if v in piv:
                continue
            w = Fr(0) if (sparse and rng.random() < 0.6) else Fr(rng.randint(-7, 7), rng.randint(1, 3))
            W[u][v] = w
            for j in range(k):
                rhs[j] -= w * (P[u][j] - P[v][j])
        for v, w in zip(piv, solve([[P[u][j] - P[v][j] for v in piv] for j in range(k)], rhs)):
            W[u][v] = w
    return W, M, gam


def check_trace_identity(P, W, M, gam, theta):
    n, k = len(P), len(P[0])
    L = laplacian(W)
    for u in range(n):
        for j in range(k):
            assert sum(L[u][v] * P[v][j] for v in range(n)) == sum(P[u][i] * M[i][j] for i in range(k)) + gam[j]
    tr = sum(M[i][i] for i in range(k))
    assert tr == sum(W[u][v] * theta[u][v] for u in range(n) for v in range(n) if u != v), "Lemma 1(a)"
    lo = sum(bottom_k(column(W, v), k) for v in range(n))
    assert lo <= tr <= sigma_bound(W, k), "Theorem B(a)"
    STATS["W_pairs"] += 1


# ----------------------------------------------------------------------------- [H3]
def check_flags(P):
    n, k = len(P), len(P[0])
    theta = hull_frame(P)[2]
    frames = {0: [[Fr(0)] * n for _ in range(n)], k: theta}
    for k1 in range(1, k):
        th1 = hull_frame([p[:k1] for p in P])[2]
        frames[k1] = th1
        assert sum(th1[u][v] * theta[v][u] for u in range(n) for v in range(n) if u != v) == k1 * (k + 1), "Lemma 1(d)"
        STATS["flags"] += 1
    for kk in range(1, k):                    # split certificate for the pair (kk-1, kk+1) <= k
        lo, hi = frames[kk - 1], frames[kk + 1]
        avg = [[(lo[u][v] + hi[u][v]) / 2 for v in range(n)] for u in range(n)]
        assert all(sum(avg[u][v] for u in range(n)) == kk for v in range(n))
        assert all(0 <= avg[u][v] <= 1 for u in range(n) for v in range(n))
        assert pair_sum(avg) == comb(kk + 1, 2) - Fr(1, 4), "Theorem C split pair sum"
        STATS["splits"] += 1


# ----------------------------------------------------------------------------- [H4]
def nullspace(A):
    rows, cols = len(A), len(A[0])
    M = [list(r) for r in A]
    piv, r = [], 0
    for c in range(cols):
        p = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == rows:
            break
    basis = []
    for fcol in (c for c in range(cols) if c not in piv):
        v = [Fr(0)] * cols
        v[fcol] = Fr(1)
        for i, pc in enumerate(piv):
            v[pc] = -M[i][fcol]
        basis.append(v)
    return basis


def natural_instances():
    for n in (3, 4, 5, 6):                         # threshold graphs (creation sequences)
        for seq in product((0, 1), repeat=n - 1):
            A = [[0] * n for _ in range(n)]
            for i, bit in enumerate(seq, start=1):
                if bit:
                    for j in range(i):
                        A[i][j] = A[j][i] = 1
            deg = [sum(r) for r in A]
            if sum(deg) == 0:
                continue
            W = [[Fr(x) for x in r] for r in A]
            L = laplacian(W)
            conj = [sum(1 for d in deg if d >= j) for j in range(1, n + 1)]
            vecs = []
            for lam in sorted(set(conj), reverse=True):
                ns = nullspace([[L[i][j] - (lam if i == j else 0) for j in range(n)] for i in range(n)])
                assert len(ns) == conj.count(lam)          # Laplacian spectrum = conjugate degrees
                vecs += [(lam, v) for v in ns]
            STATS["threshold"] += 1
            for k in range(1, n):
                chosen, lam_sum = [], 0
                for lam, v in vecs:
                    if len(chosen) == k:
                        break
                    if rank([list(c) for c in chosen + [v]] + [[Fr(1)] * n]) == len(chosen) + 2:
                        chosen.append(v)
                        lam_sum += lam
                if len(chosen) < k:
                    continue
                P = [tuple(chosen[j][u] for j in range(k)) for u in range(n)]
                theta = check_frame(P)[2]
                assert sum(W[u][v] * theta[u][v] for u in range(n) for v in range(n) if u != v) == lam_sum
                gm = sum(min(d, k) for d in deg)
                assert lam_sum <= gm and lam_sum <= sum(W[u][v] for u in range(n) for v in range(u + 1, n)) + comb(k + 1, 2)
                if lam_sum == gm:                          # equality forces column v to attain T_k
                    for v in range(n):
                        assert sum(theta[u][v] for u in range(n) if A[u][v]) == min(deg[v], k)
                    STATS["threshold_eq"] += 1
    for n in (4, 5, 6, 7):                         # acyclic signed digraphs
        for _ in range(12):
            W = [[Fr(0)] * n for _ in range(n)]
            for u in range(n):
                for v in range(u + 1, n):
                    if rng.random() < 0.6:
                        W[u][v] = Fr(rng.randint(-5, 9), rng.randint(1, 3))
            L = laplacian(W)
            d = [L[u][u] for u in range(n)]
            if len(set(d)) < n:
                continue
            order = sorted(range(n - 1), key=lambda u: -d[u])
            vec = {}
            for u in range(n - 1):
                ns = nullspace([[L[i][j] - (d[u] if i == j else 0) for j in range(n)] for i in range(n)])
                assert len(ns) == 1
                vec[u] = ns[0]
            for k in range(1, n - 1):
                P = [tuple(vec[u][x] for u in order[:k]) for x in range(n)]
                if not spans(P):
                    continue
                theta = check_frame(P)[2]
                val = sum(W[u][v] * theta[u][v] for u in range(n) for v in range(n) if u != v)
                assert val == sum(d[u] for u in order[:k]) and val <= sigma_bound(W, k)
                STATS["acyclic"] += 1


# ----------------------------------------------------------------------------- [H5]
def designed_instance(chunks, couple, seed):
    """Real Jordan form with the given chunk sequence.  A chunk is ('r', lam) (dimension 1) or
    ('c', a, b) (dimension 2, eigenvalues a +- ib).  Consecutive equal chunks form a Jordan block.
    couple(i, j) says whether chunk i may be coupled to a later chunk j (block upper triangular).
    Returns X = S J S^-1 (on V = Q^m), the zero-diagonal W with L(W) = [[X, -X1], [0, 0]], S, J."""
    r = random.Random(seed)
    dims = [1 if c[0] == "r" else 2 for c in chunks]
    starts = [sum(dims[:i]) for i in range(len(chunks))]
    m = sum(dims)
    J = [[Fr(0)] * m for _ in range(m)]
    for i, c in enumerate(chunks):
        s = starts[i]
        if c[0] == "r":
            J[s][s] = Fr(c[1])
        else:
            J[s][s] = J[s + 1][s + 1] = Fr(c[1])
            J[s][s + 1], J[s + 1][s] = Fr(c[2]), -Fr(c[2])
        if i > 0 and chunks[i - 1] == c:                  # Jordan coupling: identity block
            for t in range(dims[i]):
                J[starts[i - 1] + t][s + t] = Fr(1)
    for i in range(len(chunks)):
        for j in range(i + 1, len(chunks)):
            if couple(i, j) and not (j == i + 1 and chunks[i] == chunks[j]):
                for a in range(dims[i]):
                    for b in range(dims[j]):
                        J[starts[i] + a][starts[j] + b] = Fr(r.randint(-2, 2))
    while True:
        S = [[Fr(r.randint(-3, 3)) for _ in range(m)] for _ in range(m)]
        if det(S) != 0:
            break
    X = matmul(matmul(S, J), inverse(S))
    n = m + 1
    M = [[Fr(0)] * n for _ in range(n)]
    for i in range(m):
        for j in range(m):
            M[i][j] = X[i][j]
        M[i][m] = -sum(X[i])
    W = [[(-M[u][v] if u != v else Fr(0)) for v in range(n)] for u in range(n)]
    assert laplacian(W) == M
    return X, W, S, J, dims


def check_designed(chunks, S, J, W, dims, sturm=False):
    """Lemma 2 flag from the columns of S, and Theorems B, C, D for every k."""
    m = len(S)
    n = m + 1
    L = laplacian(W)
    closed = [0]
    for d in dims:
        closed.append(closed[-1] + d)
    re = []                                                # real parts in the admissible order
    for c in chunks:
        re += [Fr(c[1])] * (1 if c[0] == "r" else 2)
    assert all(re[i] >= re[i + 1] for i in range(m - 1)), "order must be nonincreasing in real part"
    S_ = [Fr(0)]
    for x in re:
        S_.append(S_[-1] + x)
    frames = {0: [[Fr(0)] * n for _ in range(n)]}
    for j in closed[1:]:
        Phi = [[S[u][c] for c in range(j)] for u in range(m)] + [[Fr(0)] * j]
        LPhi = matmul(L, Phi)
        Jjj = [[J[a][b] for b in range(j)] for a in range(j)]
        assert LPhi == matmul(Phi, Jjj), "E_j is invariant (Lemma 2)"
        assert all(J[a][b] == 0 for a in range(j, m) for b in range(j)), "flag is block triangular"
        P = [tuple(row) for row in Phi]
        theta = check_frame(P)[2]
        assert sum(Jjj[a][a] for a in range(j)) == S_[j]
        assert sum(W[u][v] * theta[u][v] for u in range(n) for v in range(n) if u != v) == S_[j], "C(i) closed"
        assert pair_sum(theta) == comb(j + 1, 2), "C(iii) closed"
        frames[j] = theta
    for a, b in zip(closed, closed[1:]):                   # nesting, Lemma 1(d)
        if a > 0:
            cross = sum(frames[a][u][v] * frames[b][v][u] for u in range(n) for v in range(n) if u != v)
            assert cross == a * (b + 1), "Lemma 1(d) on the flag"
    for k in range(1, m + 1):
        if k in closed:
            theta = frames[k]
            target_pair = comb(k + 1, 2)
        else:
            assert k - 1 in closed and k + 1 in closed and re[k - 1] == re[k]
            theta = [[(frames[k - 1][u][v] + frames[k + 1][u][v]) / 2 for v in range(n)] for u in range(n)]
            target_pair = comb(k + 1, 2) - Fr(1, 4)
            STATS["designed_split"] += 1
        assert all(0 <= x <= 1 for row in theta for x in row)
        assert all(sum(theta[u][v] for u in range(n)) == k for v in range(n)), "C(ii)"
        assert sum(W[u][v] * theta[u][v] for u in range(n) for v in range(n) if u != v) == S_[k], "C(i)"
        assert pair_sum(theta) == target_pair, "C(iii)"
        assert S_[k] <= sigma_bound(W, k), "Theorem B"
        assert S_[k] <= brouwer_bound(W, k), "Theorem D"
        STATS["designed_k"] += 1
    if sturm:                                              # independent: Sturm certificates
        fails, _ = certify_top_sums(W, sigma_bound)
        assert fails == 0
        fails, _ = certify_top_sums(W, brouwer_bound)
        assert fails == 0
        STATS["designed_sturm"] += 1
    STATS["designed_W"] += 1


def designed_family():
    # (a) complex Jordan block of size 2 tied with a real eigenvalue, then a defective real block.
    cA = ("c", 4, 1)
    chunks = [cA, cA, ("r", 4), ("r", 1), ("r", 1)]
    no_tie_coupling = lambda i, j: not (i <= 1 and j == 2)          # chunks 0-1 and 2 decoupled
    for seed in range(3 if not FULL else 8):
        X, W, S, J, dims = designed_instance(chunks, no_tie_coupling, 100 + seed)
        check_designed(chunks, S, J, W, dims, sturm=(seed == 0))
        # the other admissible order of the tie: real eigenvalue first (same X, permuted basis)
        perm = [4, 0, 1, 2, 3, 5, 6]
        S2 = [[S[u][p] for p in perm] for u in range(len(S))]
        J2 = matmul(matmul(inverse(S2), X), S2)
        chunks2 = [("r", 4), cA, cA, ("r", 1), ("r", 1)]
        check_designed(chunks2, S2, J2, W, [1, 2, 2, 1, 1], sturm=False)
    # (b) the top pair splits at k = 1; a defective real Jordan block; a pair with negative real part
    chunks = [("c", 3, 2), ("r", 2), ("r", 2), ("c", -1, 1)]
    for seed in range(2 if not FULL else 6):
        X, W, S, J, dims = designed_instance(chunks, lambda i, j: True, 200 + seed)
        check_designed(chunks, S, J, W, dims, sturm=(seed == 0))
    # (c) two conjugate pairs with equal real part and a real eigenvalue below
    chunks = [("c", 2, 1), ("c", 2, 3), ("r", 0)]
    for seed in range(2 if not FULL else 6):
        X, W, S, J, dims = designed_instance(chunks, lambda i, j: True, 300 + seed)
        check_designed(chunks, S, J, W, dims, sturm=True)


# ----------------------------------------------------------------------------- [H6]
def worked_example():
    A = [[0, 1, 0, 1], [0, 0, 1, 1], [1, 0, 0, 1], [0, 0, 0, 0]]
    W = [[Fr(x) for x in r] for r in A]
    P = [(Fr(1), Fr(0)), (Fr(-1, 2), Fr(1)), (Fr(-1, 2), Fr(-1)), (Fr(0), Fr(0))]
    L = laplacian(W)
    LP = matmul(L, [list(p) for p in P])
    cols = [solve([[P[0][0], P[0][1]], [P[1][0], P[1][1]]], [LP[0][j], LP[1][j]]) for j in range(2)]
    M = [[cols[j][i] for j in range(2)] for i in range(2)]
    assert LP == matmul([list(p) for p in P], M)
    assert M[0][0] + M[1][1] == 5 and det(M) == 7                  # eigenvalues (5 +- i sqrt 3)/2
    theta = check_frame(P)[2]
    assert theta == [[0, 1, 1, Fr(2, 3)], [1, 0, 1, Fr(2, 3)], [1, 1, 0, Fr(2, 3)], [0, 0, 0, 0]]
    assert sum(W[u][v] * theta[u][v] for u in range(4) for v in range(4)) == 5 == sigma_bound(W, 2)
    assert pair_sum(theta) == 3 and brouwer_bound(W, 2) == 6


# ----------------------------------------------------------------------------- [H7]
def remark_witnesses():
    out = {}
    cube = [tuple(Fr(x) for x in v) for v in product((0, 1), repeat=3)]     # index = 4x + 2y + z
    idx = {tuple(int(c) for c in p): i for i, p in enumerate(cube)}
    faces = []                                                            # each face in cyclic order
    for axis in range(3):
        for val in (0, 1):
            others = [a for a in range(3) if a != axis]
            cyc = []
            for (s, t) in ((0, 0), (1, 0), (1, 1), (0, 1)):
                v = [0, 0, 0]
                v[axis], v[others[0]], v[others[1]] = val, s, t
                cyc.append(idx[tuple(v)])
            faces.append(cyc)
    D1 = [t for a, b, c, d in faces for t in ((a, b, c), (a, c, d))]     # diagonals through (s,t)=(0,0)
    D2 = [t for a, b, c, d in faces for t in ((a, b, d), (b, c, d))]     # the other diagonals
    th1 = check_frame(cube, frame_from_dissection(cube, D1))[2]
    th2 = check_frame(cube, frame_from_dissection(cube, D2))[2]
    assert th1 != th2
    out["cube_max"] = (max(max(r) for r in th1), max(max(r) for r in th2))
    out["cube_maxdiff"] = max(abs(th1[u][v] - th2[u][v]) for u in range(8) for v in range(8))
    refl = [(1 - p[0], p[1], p[2]) for p in cube]                         # reflect coordinate 1
    th_std = check_frame(cube)[2]
    th_ref = check_frame(refl)[2]
    out["cube_reflect_07"] = (th_std[0][7], th_ref[0][7])
    assert th_std != th_ref
    # affine invariance with a transported dissection
    P = [(Fr(0), Fr(0), Fr(0)), (Fr(3), Fr(1), Fr(0)), (Fr(0), Fr(2), Fr(1)), (Fr(1), Fr(0), Fr(4)),
         (Fr(2), Fr(2), Fr(2)), (Fr(1), Fr(1), Fr(1))]
    base = check_frame(P)
    Rm = [[Fr(2), Fr(1), Fr(0)], [Fr(-1), Fr(1), Fr(3)], [Fr(0), Fr(1, 2), Fr(2)]]
    assert det(Rm) != 0
    Q = [tuple(sum(p[i] * Rm[i][j] for i in range(3)) + Fr(j + 1, 3) for j in range(3)) for p in P]
    moved = frame_from_dissection(Q, [s for s, _ in base[3]])
    assert check_frame(Q, moved)[2] == base[2]
    # non-vertex boundary point used as a simplex vertex
    T = [(Fr(0), Fr(0)), (Fr(2), Fr(0)), (Fr(0), Fr(2)), (Fr(1), Fr(0))]
    fr = check_frame(T, frame_from_dissection(T, [(0, 3), (3, 1), (1, 2), (2, 0)]))
    assert fr[1][3] == (Fr(0), Fr(-1, 2)) and any(x != 0 for x in fr[2][3])
    out["midpoint_beta"] = fr[1][3]
    # repeated corner split between two labels: the simplex pattern J - I is lost
    T2 = [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(1)), (Fr(0), Fr(0))]
    th = check_frame(T2, frame_from_dissection(T2, [(0, 1), (1, 2), (2, 3)]))[2]
    sub3 = [[th[u][v] for v in range(3)] for u in range(3)]
    assert sub3 != [[0, 1, 1], [1, 0, 1], [1, 1, 0]] and any(x != 0 for x in th[3])
    std = check_frame(T2)[2]
    assert [[std[u][v] for v in range(3)] for u in range(3)] == [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
    assert all(x == 0 for x in std[3])
    # k = 1, repeated extreme point: p = (0, 1, 1); the standard frame uses label 1 for the maximum
    P1 = [(Fr(0),), (Fr(1),), (Fr(1),)]
    th = check_frame(P1)[2]
    assert all(x == 0 for x in th[2]) and th[1][0] == 1
    # moving p_2 = 1 to 1 + t (t > 0) away from p_0 lengthens K at rate 1 = d/dt log Vol at t = 0+,
    # while Theta_{2,0} = 0: the zero row is not a one-sided volume derivative at a repeated point
    length = lambda t: max(Fr(1), 1 + t) - 0
    t = Fr(1, 1000)
    assert (length(t) - length(0)) / t == 1 != th[2][0]
    return out


# ----------------------------------------------------------------------------- [H8]
def negative_controls():
    # (N1) max-volume simplex certificate Theta^sigma_uv = 1 - lambda^sigma_u(p_v) on the unit square
    P = [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(0), Fr(1)), (Fr(1), Fr(1))]
    sig = (0, 1, 2)
    th = [[Fr(0)] * 4 for _ in range(4)]
    for v in range(4):
        lam = solve([[P[i][c] if c < 2 else Fr(1) for i in sig] for c in range(3)], [P[v][0], P[v][1], Fr(1)])
        for a, u in enumerate(sig):
            th[u][v] = 1 - lam[a]
    assert all(sum(th[u][v] for u in range(4)) == 2 for v in range(4))
    W, M, gam = random_W_for(P)
    assert sum(M[i][i] for i in range(2)) == sum(W[u][v] * th[u][v] for u in range(4) for v in range(4) if u != v)
    assert max(max(r) for r in th) == 2, "N1"
    # (N2) Remark 3.3 with m = 8, eps = 1/2: M1 = I - E20, M2 = eps I - m (E01 + E12)
    m, eps = Fr(8), Fr(1, 2)
    E = lambda i, j: [[Fr(1) if (a, b) == (i, j) else Fr(0) for b in range(3)] for a in range(3)]
    I3 = [[Fr(1) if a == b else Fr(0) for b in range(3)] for a in range(3)]
    M1 = [[I3[a][b] - E(2, 0)[a][b] for b in range(3)] for a in range(3)]
    M2 = [[eps * I3[a][b] - m * (E(0, 1)[a][b] + E(1, 2)[a][b]) for b in range(3)] for a in range(3)]
    for Mx in (M1, M2):                                    # nonsingular M-matrices
        assert all(Mx[a][b] <= 0 for a in range(3) for b in range(3) if a != b)
        assert all(det([[Mx[a][b] for b in range(t)] for a in range(t)]) > 0 for t in (1, 2, 3))
    D = [[M1[a][b] - M2[a][b] for b in range(3)] for a in range(3)]
    # det(xI - D) = (x - 1/2)^3 + m^2 = (y + 4)(y^2 - 4y + 16), y = x - 1/2
    assert charpoly(D) == poly_mul(poly_from_roots([eps - 4]), [Fr(16) + 4 * eps + eps * eps, -4 - 2 * eps, Fr(1)])
    re_complex = eps + 2                                   # real part of the two complex roots
    pos_sum = 2 * re_complex                               # the real root eps - 4 < 0
    trM1 = sum(M1[a][a] for a in range(3))
    assert pos_sum == 5 and trM1 == 3 and pos_sum > trM1, "N2"
    # unbordered (3.3) needs zero row sums: M = I_3 has sum |Re lambda| = 3 > sum_{i != j} |M_ij| = 0
    assert sum(I3[a][a] for a in range(3)) == 3 and sum(abs(I3[a][b]) for a in range(3) for b in range(3) if a != b) == 0
    # (N3) a mis-oriented normal breaks the dual-frame identity
    P = [(Fr(0), Fr(0)), (Fr(3), Fr(0)), (Fr(0), Fr(2)), (Fr(1), Fr(1, 2))]
    kfv, beta, theta, bs = hull_frame(P)
    simp, nt = bs[0]
    bad = [list(b) for b in beta]
    for u in simp:
        for j in range(2):
            bad[u][j] -= 2 * nt[j] / kfv
    assert [[sum(bad[u][i] * P[u][j] for u in range(4)) for j in range(2)] for i in range(2)] != [[1, 0], [0, 1]], "N3"
    return 3


def main():
    t0 = time.time()
    for P, degenerate in gen_configs():
        check_frame(P)
        check_flags(P)
        STATS["degenerate"] += degenerate
        for sparse in (False, True):
            W, M, gam = random_W_for(P, sparse)
            check_trace_identity(P, W, M, gam, hull_frame(P)[2])
    print("[H1] Theorem A, Lemma 1(b)(c): %d configurations (%d degenerate); F1-F7 hold" % (STATS["configs"], STATS["degenerate"]))
    print("[H2] Lemma 1(a), Theorem B(a): %d pairs (W, E) with signed rational W" % STATS["W_pairs"])
    print("[H3] Lemma 1(d): %d nested pairs; Theorem C split certificates (incl. k = 1, Theta^- = 0): %d"
          % (STATS["flags"], STATS["splits"]))
    natural_instances()
    print("[H4] threshold graphs n = 3..6: %d (Grone-Merris equality with forced Theta: %d); acyclic: %d"
          % (STATS["threshold"], STATS["threshold_eq"], STATS["acyclic"]))
    designed_family()
    print("[H5] Lemma 2 + Theorems B, C, D on designed real Jordan forms (defective real and complex blocks,"
          " ties): %d matrices, %d values of k (%d split), %d independent Sturm certificates"
          % (STATS["designed_W"], STATS["designed_k"], STATS["designed_split"], STATS["designed_sturm"]))
    worked_example()
    print("[H6] worked example: Theta exact, <A, Theta> = S_2 = Sigma_2 = 5, pair sum 3")
    out = remark_witnesses()
    print("[H7] remarks: unit cube, face-diagonal dissections: max Theta %s vs %s (largest entry difference %s);"
          % (out["cube_max"][0], out["cube_max"][1], out["cube_maxdiff"]))
    print("     standard dissection of the cube and of its reflection: Theta_{0,7} = %s vs %s;"
          % out["cube_reflect_07"])
    print("     non-vertex boundary point: beta = (%s, %s); repeated corner; k = 1 tie; affine invariance" % out["midpoint_beta"])
    print("[H8] negative controls behaving as predicted: %d" % negative_controls())
    assert STATS["theta_min"] == 0 and STATS["theta_max"] == 1
    print("     configurations checked in total: %d; Theta range [%s, %s]; pair inequality attained %d times"
          % (STATS["configs"], STATS["theta_min"], STATS["theta_max"], STATS["pair_attained"]))
    print("verify_hull_frame: PASS (%.1f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
