#!/usr/bin/env python3
"""Exact checks of the identities, worked examples and arithmetic bounds used in PAPER.md and SUPPLEMENT_PART_II.md.

Python standard library only (exact rational arithmetic via fractions.Fraction); writes no files.
Every check raises CheckFailed (exit code 1) if it does not hold. Part [1] refers to PAPER.md (Sections 2-3) and parts [2]-[8] to SUPPLEMENT_PART_II.md (Sections 7-10).

  [1] Column-shift invariance (2.1) (Section 2) and the fixed-k decomposition of Theorem 1.
  [2] The shifted identity s I - L~(W) = L~(B), B >= 0, of Theorem 2(a).
  [3] Lemma 7.1: delta-absorption, complementary duality c0^(k)(a,b) = c0^(n-1-k)(b,a),
      idempotent cone form, and independence of the quotient basis.
  [4] Worked example at n = 4 (Section 8).
  [5] Weighted strongly connected equality witness at n = 5 (Section 9.4).
  [6] The analytic witness of Theorem 5 (n = 3, k = 1 Ky Fan obstruction).
  [7] Complete a priori bounds for the 64-bit and 128-bit arithmetic of Engines I and II at n = 6 (Section 9.3).
  [8] The n = 5 identity of Remark 9.1 at random integer points (not used in any proof).

Deterministic: all random instances come from a fixed seed.
"""

import math
import random
import sys
from fractions import Fraction as F
from itertools import combinations

sys.dont_write_bytecode = True
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))

from exact_linear_algebra import (  # noqa: E402
    CheckFailed, additive_compound, arc_idempotents, c0, charpoly, column_shift, det, identity,
    in_column_topk, laplacian, mat_add, mat_scale, mat_sub, poly_mul, quotient, require,
    strongly_connected, zeros,
)

RNG = random.Random(20261217)


def rand_rational(lo=-4, hi=4, dens=(1, 2, 3, 5)):
    return F(RNG.randint(lo * 6, hi * 6), RNG.choice(dens) * 6)


def random_weights(n, lo=0, hi=5, p_zero=0.3, rational=True):
    w = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j and RNG.random() > p_zero:
                w[i][j] = F(RNG.randint(lo, hi), RNG.choice((1, 2, 3)) if rational else 1)
    return w


def check_1_column_shift_and_theorem1():
    count = 0
    for n in range(2, 8):
        for _ in range(4):
            tau = [rand_rational() for _ in range(n)]
            for elim in {0, n - 1}:
                q = quotient(laplacian(column_shift(tau)), elim)
                require(q == mat_scale(sum(tau), identity(n - 1)), f"column shift fails n={n}")
            count += 1
    # fixed-k decomposition: S_k(v; A) = k tau_v + sum_u (W_uv)_+ and L~(A) = (sum tau) I + L~(W)
    inst = 0
    for n in range(3, 7):
        for _ in range(6):
            a = random_weights(n, 0, 6)
            for k in range(1, n):
                tau = []
                for v in range(n):
                    col = sorted((a[u][v] for u in range(n) if u != v), reverse=True)
                    tau.append(col[k - 1])
                c = column_shift(tau)
                w = [[a[i][j] - c[i][j] for j in range(n)] for i in range(n)]
                for v in range(n):
                    lhs = in_column_topk(a, v, k)
                    rhs = k * tau[v] + sum(max(w[u][v], 0) for u in range(n) if u != v)
                    require(lhs == rhs, f"S_k decomposition fails n={n} k={k}")
                qa = quotient(laplacian(a), n - 1)
                qw = quotient(laplacian(w), n - 1)
                require(qa == mat_add(mat_scale(sum(tau), identity(n - 1)), qw), "L~(A) shift fails")
                # reverse direction: A' = C(tau') + W >= 0 and S_k(v; A') <= k tau'_v + sum (W_uv)_+
                ws = [[rand_rational() if i != j else F(0) for j in range(n)] for i in range(n)]
                tp = [max([F(0)] + [-ws[u][v] for u in range(n) if u != v]) for v in range(n)]
                ap = [[(tp[j] + ws[i][j]) if i != j else F(0) for j in range(n)] for i in range(n)]
                require(all(x >= 0 for row in ap for x in row), "reverse shift not nonnegative")
                for v in range(n):
                    require(in_column_topk(ap, v, k) <= k * tp[v] + sum(max(ws[u][v], 0) for u in range(n) if u != v),
                            "reverse top-k bound fails")
                inst += 1
    print(f"  [1] column-shift identity on {count} instances (n = 2..7, both quotient bases); "
          f"Theorem 1 decomposition on {inst} (A, k) instances (n = 3..6): PASS")


def check_2_shifted_identity():
    inst = 0
    for n in range(2, 8):
        for _ in range(5):
            a = random_weights(n, 0, 5)
            b = random_weights(n, 0, 5)  # independent: supports may overlap
            s = sum(a[i][j] for i in range(n) for j in range(n) if i != j)
            bmat = [[F(0)] * n for _ in range(n)]
            for u in range(n):
                for v in range(n):
                    if u != v:
                        bmat[u][v] = sum(a[w][v] for w in range(n) if w not in (u, v)) + b[u][v]
                        require(bmat[u][v] >= 0, "B not nonnegative")
            wmat = [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]
            for elim in {0, n - 1}:
                lhs = mat_sub(mat_scale(s, identity(n - 1)), quotient(laplacian(wmat), elim))
                require(lhs == quotient(laplacian(bmat), elim), f"s I - L~(W) != L~(B) at n={n}")
            inst += 1
    print(f"  [2] Theorem 2(a): s I - L~(W) = L~(B) with B >= 0 on {inst} instances (n = 2..7): PASS")


def check_3_lemma():
    # duality and delta-absorption on random integer instances
    dual = 0
    for n in (4, 5, 6):
        for _ in range(3 if n < 6 else 2):
            a = random_weights(n, 0, 4, rational=False)
            b = random_weights(n, 0, 4, rational=False)
            for k in range(1, n - 1):
                lhs = c0(a, b, k, n - 1)
                rhs = c0(b, a, n - 1 - k, 0)
                require(lhs == rhs, f"duality fails n={n} k={k}")
                require(c0(a, b, k, 0) == lhs, "quotient-basis dependence")
                dual += 1
    absorb = 0
    for n in (5, 6):
        a = random_weights(n, 0, 3, rational=False)
        b = random_weights(n, 0, 3, rational=False)
        s = sum(a[i][j] for i in range(n) for j in range(n) if i != j)
        w = [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]
        comp = additive_compound(quotient(laplacian(w), n - 1), 2)
        for (u, v) in [(0, 1), (n - 1, 2), (3, 0)]:
            for delta in (F(1, 3), F(2), F(7, 2)):
                lhs = det(mat_sub(mat_scale(s + delta, identity(len(comp))), comp))
                a2 = [row[:] for row in a]
                b2 = [row[:] for row in b]
                a2[u][v] += delta
                b2[u][v] += delta
                require(lhs == c0(a2, b2, 2, n - 1), "delta-absorption fails")
                absorb += 1
    # idempotents and cone form
    cone = 0
    for n, k in ((5, 2), (6, 2), (6, 3)):
        pis, qs = arc_idempotents(n, k, n - 1)
        rank_pi = math.comb(n - 2, k - 1)
        for e, p in pis.items():
            pp = [[sum(p[i][t] * p[t][j] for t in range(len(p))) for j in range(len(p))] for i in range(len(p))]
            require(pp == p, f"Pi_e not idempotent n={n} k={k}")
            require(sum(p[i][i] for i in range(len(p))) == rank_pi, "trace of Pi_e")
        a = random_weights(n, 0, 3, rational=False)
        b = random_weights(n, 0, 3, rational=False)
        s = sum(a[i][j] for i in range(n) for j in range(n) if i != j)
        w = [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]
        comp = additive_compound(quotient(laplacian(w), n - 1), k)
        lhs = mat_sub(mat_scale(s, identity(len(comp))), comp)
        rhs = zeros(len(comp), len(comp))
        for (u, v) in pis:
            rhs = mat_add(rhs, mat_add(mat_scale(a[u][v], qs[(u, v)]), mat_scale(b[u][v], pis[(u, v)])))
        require(lhs == rhs, f"cone identity fails n={n} k={k}")
        cone += 1
    print(f"  [3] Lemma 7.1: duality + basis independence on {dual} (n, k) instances; delta-absorption on "
          f"{absorb} instances; idempotent cone form for (n, k) in {{(5,2), (6,2), (6,3)}}: PASS")


def check_4_worked_example_n4():
    # directed 3-cycle 0 -> 1 -> 2 -> 0 plus arcs i -> 3, all weights 1
    n = 4
    a = [[F(0)] * n for _ in range(n)]
    for (u, v) in [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]:
        a[u][v] = F(1)
    lap = laplacian(a)
    cp = charpoly(lap)
    expected = poly_mul(poly_mul([F(1), F(0)], [F(1), F(-1)]), [F(1), F(-5), F(7)])
    require(cp == expected, f"n=4 charpoly {cp}")
    require(F(5) ** 2 - 4 * 7 < 0, "pair not complex")
    # real parts of the spectrum: 5/2, 5/2, 1, 0
    re_parts = [F(5, 2), F(5, 2), F(1), F(0)]
    rhs = {k: sum(in_column_topk(a, v, k) for v in range(n)) for k in (1, 2, 3)}
    lhs = {k: sum(re_parts[:k]) for k in (1, 2, 3)}
    require(lhs == {1: F(5, 2), 2: F(5), 3: F(6)} and rhs == {1: F(4), 2: F(5), 3: F(6)}, "n=4 sums")
    # column shift for k = 2: tau = (0, 0, 0, 1), W = A - C(tau) is the bare 3-cycle
    tau = [F(0), F(0), F(0), F(1)]
    c = column_shift(tau)
    w = [[a[i][j] - c[i][j] for j in range(n)] for i in range(n)]
    cyc = [[F(0)] * n for _ in range(n)]
    for (u, v) in [(0, 1), (1, 2), (2, 0)]:
        cyc[u][v] = F(1)
    require(w == cyc, "W is not the 3-cycle")
    qw = quotient(laplacian(w), n - 1)
    require(charpoly(qw) == poly_mul([F(1), F(0)], [F(1), F(-3), F(3)]), "L~(W) charpoly")
    require(quotient(lap, n - 1) == mat_add(mat_scale(F(1), identity(3)), qw), "L~(A) = I + L~(W)")
    # (star): positive real parts of L~(W) are 3/2, 3/2 -> sum 3 = s(W) = 3 (equality)
    s_w = sum(max(w[i][j], 0) for i in range(n) for j in range(n) if i != j)
    require(s_w == 3, "s(W)")
    # c0^(2) at the canonical split vanishes (s is an eigenvalue of L~(W)^[2])
    wp = [[max(x, 0) for x in row] for row in w]
    wm = [[max(-x, 0) for x in row] for row in w]
    require(c0(wp, wm, 2, n - 1) == 0, "c0 at equality should vanish")
    # and in general at n = 4: c0^(2)(a, b) = det(t I + L~(a - b)) = c0^(1)(b, a)
    for _ in range(3):
        ar = random_weights(4, 0, 4)
        br = random_weights(4, 0, 4)
        t = sum(br[i][j] for i in range(4) for j in range(4) if i != j)
        wr = [[ar[i][j] - br[i][j] for j in range(4)] for i in range(4)]
        require(c0(ar, br, 2, 3) == det(mat_add(mat_scale(t, identity(3)), quotient(laplacian(wr), 3))),
                "n=4 reduction of c0^(2)")
    print("  [4] worked example n = 4: charpoly x(x-1)(x^2-5x+7); top-2 real-part sum 5 = sum S_2^in = 5; "
          "column shift to the 3-cycle; c0^(2) = 0 at equality; c0^(2)(a,b) = det(tI + L~(W)) at n = 4: PASS")


def check_5_weighted_equality_witness():
    n = 5
    a = [[F(0)] * n for _ in range(n)]
    entries = {(0, 1): F(1, 5), (0, 2): F(1, 5), (1, 2): F(3, 5), (2, 0): F(1), (2, 1): F(1, 100),
               (3, 2): F(1, 20), (3, 4): F(99, 100), (4, 3): F(1, 4)}
    for i in range(3):
        entries[(i, 3)] = F(1)
        entries[(i, 4)] = F(1)
    for (u, v), x in entries.items():
        a[u][v] = x
    cp = charpoly(laplacian(a))
    q1 = [F(400), F(-1316), F(1017)]
    q2 = [F(500), F(-3005), F(4532)]
    expected = [x / 200000 for x in poly_mul(poly_mul([F(1), F(0)], q1), q2)]
    require(cp == expected, "n=5 witness charpoly")
    disc1 = F(1316) ** 2 - 4 * 400 * 1017
    require(disc1 == 104656 and disc1 > 0, "first quadratic: real roots")
    disc2 = F(3005) ** 2 - 4 * 500 * 4532
    require(disc2 < 0 and disc2 / (500 ** 2) == F(-1359, 10000), "discriminant")
    pair_sum = F(3005, 500)
    require(pair_sum == F(601, 100), "pair sum")
    # both real roots of q1 lie below the common real part 601/200 of the complex pair
    x0 = F(601, 200)
    require(F(1316, 800) < x0 and 400 * x0 ** 2 - 1316 * x0 + 1017 > 0, "real roots not below pair")
    rhs = sum(in_column_topk(a, v, 2) for v in range(n))
    require(rhs == F(601, 100), "RHS")
    require(strongly_connected(a), "not strongly connected")
    # family hypotheses: feedback arcs bounded by the smaller internal in-weight of their target
    for p in (3, 4):
        for q in (0, 1, 2):
            require(a[p][q] <= min(a[u][q] for u in (0, 1, 2) if u != q), "feedback hypothesis")
    print("  [5] n = 5 witness: charpoly = x(400x^2-1316x+1017)(500x^2-3005x+4532)/200000, first quadratic real-rooted "
          "(disc 104656) below 601/200, complex top pair with sum 601/100 = sum S_2^in, strongly connected, family "
          "hypotheses hold: PASS")


def check_6_kyfan_witness():
    # A = K_3 minus the arc 2 -> 1 (vertices 0, 1, 2)
    a = [[F(0), F(1), F(1)], [F(1), F(0), F(1)], [F(1), F(0), F(0)]]
    lap = laplacian(a)
    require(charpoly(lap) == poly_mul(poly_mul([F(1), F(0)], [F(1), F(-2)]), [F(1), F(-3)]), "spectrum 0,2,3")
    require(sum(in_column_topk(a, v, 1) for v in range(3)) == 3, "RHS = 3")

    def s_matrix(x, y):
        d = [F(1), x, y]
        m = [[lap[i][j] * d[j] / d[i] for j in range(3)] for i in range(3)]
        sym = [[(m[i][j] + m[j][i]) / 2 for j in range(3)] for i in range(3)]
        return [[(3 if i == j else 0) - sym[i][j] for j in range(3)] for i in range(3)]

    ys = [F(1, 97), F(1, 7), F(1, 2), F(1), F(3, 2), F(5), F(41), F(1000)]
    for y in ys:
        s1 = s_matrix(F(1), y)
        u = [F(1), F(-1), -1 / (4 * y)]
        val = sum(u[i] * s1[i][j] * u[j] for i in range(3) for j in range(3))
        require(val == F(-1, 8) / (y * y), f"u^T S u at y={y}")
    for x in [F(1, 9), F(1, 2), F(1), F(2), F(13)]:
        for y in (F(1, 3), F(4)):
            s = s_matrix(x, y)
            minor = s[0][0] * s[1][1] - s[0][1] * s[1][0]
            require(minor == -((x - 1 / x) ** 2) / 4, "(0,1) principal minor identity")

    # Numerical illustration only (floating point, NOT part of the proof): grid minimum of
    # lambda_max(Sym(D^-1 L D)) over D = diag(1, x, y).
    def lam_max(x, y):
        s = s_matrix(F(x), F(y))
        sym = [[float((3 if i == j else 0) - s[i][j]) for j in range(3)] for i in range(3)]
        p1 = sym[0][1] ** 2 + sym[0][2] ** 2 + sym[1][2] ** 2
        q = (sym[0][0] + sym[1][1] + sym[2][2]) / 3
        p2 = sum((sym[i][i] - q) ** 2 for i in range(3)) + 2 * p1
        p = math.sqrt(p2 / 6)
        bm = [[(sym[i][j] - (q if i == j else 0)) / p for j in range(3)] for i in range(3)]
        r = (bm[0][0] * (bm[1][1] * bm[2][2] - bm[1][2] * bm[2][1])
             - bm[0][1] * (bm[1][0] * bm[2][2] - bm[1][2] * bm[2][0])
             + bm[0][2] * (bm[1][0] * bm[2][1] - bm[1][1] * bm[2][0])) / 2
        phi = math.acos(max(-1.0, min(1.0, r))) / 3
        return q + 2 * p * math.cos(phi)

    best = min((lam_max(math.exp(i / 40), math.exp(j / 40)), i, j)
               for i in range(-40, 41, 2) for j in range(-120, 41, 2))
    print(f"  [6] Theorem 5 witness: spectrum {{0,2,3}}, RHS 3; u^T S(1,y) u = -1/(8y^2) at {len(ys)} rational y; "
          f"(0,1)-minor = -(x-1/x)^2/4: PASS  [numerical grid min of lambda_max ~ {best[0]:.6f}, illustration only]")


def check_7_overflow_bounds():
    """A priori bounds for every machine-integer quantity of Engines I and II at n = 6 (k = 2, N = 10, 30 arcs).

    Basic fact used throughout: expanding det(sum_e a_e Q_e + b_e Pi_e) (Lemma 7.1(d)) monomial by monomial, the
    sum over ALL labelled monomials of |coefficient| is at most per(sum_e |Q_e| + |Pi_e|) <= prod_r R_r, where
    R_r is row r's sum of sum_e (|Q_e| + |Pi_e|) in the chosen quotient basis.
    """
    dim, n_arcs = 10, 30
    # ---- Engine I: quotient by vertex 0, R(sigma, w) = det(sigma I - sum_e w_e Pi_e).
    pis, qs0 = arc_idempotents(6, 2, 0)
    arcs = list(pis)
    row_l1 = [1 + sum(abs(pis[e][r][c]) for e in arcs for c in range(dim)) for r in range(dim)]
    dp_bound = 1
    for x in row_l1:
        dp_bound *= x
    sub_bound = 1
    for r in range(dim):
        per_arc = sorted((sum(abs(pis[e][r][c]) for c in range(dim)) for e in arcs), reverse=True)
        sub_bound *= dim + 2 * sum(per_arc[:dim])
    # orbit-weighted bidegree sums: |sum over labelled monomials of coefficients| <= prod_r R_r
    cone0 = [sum(abs(qs0[e][r][c]) + abs(pis[e][r][c]) for e in arcs for c in range(dim)) for r in range(dim)]
    orbit_bound = 1
    for x in cone0:
        orbit_bound *= x
    require(dp_bound < 2 ** 63 and sub_bound < 2 ** 63, "Engine I 64-bit bound (DP and extraction)")
    require(max(cone0) == 54 and orbit_bound <= 54 ** 10 < 2 ** 58, "Engine I orbit-weighted sums bound")
    # ---- Engine II: quotient by vertex n-1, A(v) = sum_r v_r Q_r over the lattice points v with |v| <= N = 10.
    pis5, qs = arc_idempotents(6, 2, 5)
    q_row = max(sum(abs(q[r][c]) for c in range(dim)) for q in qs.values() for r in range(dim))
    alpha = dim * q_row      # max row l1-norm of A(v); bounds |eigenvalues| of A(v)
    require(alpha == 30, "Engine II row-norm bound")
    pow5 = alpha ** 5        # bounds every entry of A^2..A^5 and every partial sum in the 64-bit mat_mul
    p_max = dim * alpha ** dim                       # |p_j| = |tr A^j| <= N alpha^j
    e_max = math.comb(dim, dim // 2) * alpha ** dim   # |e_k| <= C(N, k) alpha^k
    newton = dim * math.comb(dim, dim // 2) * alpha ** dim  # |e_(k-j) p_j| <= C(N, k-j) alpha^(k-j) N alpha^j
    newton_acc = dim * newton                         # |k e_k| is a signed sum of at most N such products
    diff_max = 2 ** dim * e_max                       # q-fold forward differences of order |gamma| <= N
    box_max = diff_max * math.factorial(dim)          # times the multinomial weight (N - |gamma|)! / prod (d_r - gamma_r)!
    pascal_max = box_max * 2 ** (dim + dim)           # separable Pascal transforms: factor prod_r C(d_r + 1, j_r + 1) <= 2^(N + q)
    cone5 = [sum(abs(qs[e][r][c]) + abs(pis5[e][r][c]) for e in qs for c in range(dim)) for r in range(dim)]
    bideg_max = 1
    for x in cone5:
        bideg_max *= x                                # orbit-weighted bidegree sums, as for Engine I
    total_ii = max(newton_acc, pascal_max, bideg_max)
    require(pow5 < 2 ** 63, "Engine II 64-bit matrix powers")
    require(pascal_max <= 2 ** 40 * 30 ** 10 * math.factorial(10) < 2 ** 115, "Engine II 128-bit envelope")
    require(max(cone5) == 54 and bideg_max <= 54 ** 10, "Engine II orbit-weighted sums bound")
    require(total_ii < 2 ** 115 < 2 ** 127, "Engine II 128-bit bound")
    print(f"  [7] Engine I: DP intermediates <= {dp_bound:.3e}, extraction sums <= {sub_bound:.3e} (< 2^63 = 9.22e18), "
          f"orbit-weighted bidegree sums <= prod of cone row sums <= 54^10 = {54 ** 10:.3e} < 2^58; "
          f"Engine II: |(A^j)_ik| <= {pow5:.3e} < 2^63 for j <= 5, |p_j| <= {p_max:.3e}, Newton products <= "
          f"{newton:.3e}, every 128-bit intermediate (differences, weights, Pascal transforms) <= {pascal_max:.3e} "
          f"<= 2^40 * 30^10 * 10! < 2^115: PASS")


def check_8_remark_identity():
    n, trials = 5, 8
    for _ in range(trials):
        a = random_weights(n, 0, 4, p_zero=0.3, rational=False)
        b = random_weights(n, 0, 4, p_zero=0.3, rational=False)
        s = sum(a[i][j] for i in range(n) for j in range(n) if i != j)
        t = sum(b[i][j] for i in range(n) for j in range(n) if i != j)
        w = [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]
        cp = charpoly(laplacian(w))
        e1, e2, e3, e4 = -cp[1], cp[2], -cp[3], cp[4]
        require(cp[5] == 0 and e1 == s - t, "charpoly normalization")
        delta = e2 + s * t
        require(c0(a, b, 2, n - 1) == (s * delta - e3) * (t * delta + e3) - (s + t) ** 2 * e4, "Remark 9.1 identity")
    print(f"  [8] Remark 9.1: c0^(2) = (s*Delta - e3)(t*Delta + e3) - (s+t)^2 e4 at {trials} random points (n = 5): PASS")


def main():
    print("=== Exact identity, worked-example and bound checks (standard library only) ===")
    try:
        check_1_column_shift_and_theorem1()
        check_2_shifted_identity()
        check_3_lemma()
        check_4_worked_example_n4()
        check_5_weighted_equality_witness()
        check_6_kyfan_witness()
        check_7_overflow_bounds()
        check_8_remark_identity()
    except CheckFailed as exc:
        print(f"CHECK FAILED: {exc}", file=sys.stderr)
        return 1
    print("ALL EXACT IDENTITY CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
