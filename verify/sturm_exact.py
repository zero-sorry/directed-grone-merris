#!/usr/bin/env python3
"""Exact spectral tools for the independent checks of Theorems B and D (PAPER.md, Sections 5-6).

Python standard library only; rational arithmetic throughout.  Nothing in this file uses the
hull frame, so the checks built on it are independent of the proofs in Sections 4-6.

  quotient(W)             matrix of L~(W) in the basis {[e_i] : i != n-1}
  compound_charpoly(X,j)  det(x I - X^[j]) from the power traces tr(X^r) by two Newton
                          recursions (the N x N compound is never formed)
  compound_matrix(X,j)    the j-th additive compound itself (only for self-tests)
  charpoly(M)             Faddeev-LeVerrier characteristic polynomial
  RootCounter(p)          Sturm chain of the square-free part of p, built once; .above(a)
                          is the exact number of distinct real roots of p in (a, +infinity),
                          also when p(a) = 0; .upper_bound(...) tightens a rational upper bound
                          on the largest real root by exact bisection
  check_closed_orders     for every order j: no real eigenvalue of L~(W)^[j] exceeds bound(W, j)
  certify_top_sums        S_k(W) <= bound(W, k) for every k, closed or split, using only the real
                          roots of the compounds of orders k-1, k, k+1 (PAPER.md, Theorem D and Appendix A.2, part [D2])
  abscissa_count          number of real roots > 2B of prod_{I,J}(x - sigma_I - sigma_J); it is 0
                          iff every eigenvalue of X^[j] has real part <= B (no case analysis)

Polynomials are lists of Fractions, lowest degree first.
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, gcd


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(m)) for j in range(p)] for i in range(n)]


def quotient(W):
    """L~(W) in the basis {[e_i] : i != r}, r = n-1: entries L_ij - L_rj."""
    n = len(W)
    r = n - 1
    L = [[(sum(Fr(W[u][x]) for x in range(n) if x != u) if u == v else -Fr(W[u][v])) for v in range(n)]
         for u in range(n)]
    return [[L[i][j] - L[r][j] for j in range(r)] for i in range(r)]


def power_traces(X, N):
    m = len(X)
    out = [Fr(m)]
    P = [row[:] for row in X]
    for r in range(1, N + 1):
        out.append(sum(P[i][i] for i in range(m)))
        if r < N:
            P = matmul(P, X)
    return out


def series_mul(a, b, N):
    out = [Fr(0)] * (N + 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j in range(0, N + 1 - i):
            y = b[j]
            if y != 0:
                out[i + j] += x * y
    return out


def newton_elementary(power_sums, N):
    """e_0..e_N from the power sums p_1..p_N (power_sums[q] = p_q)."""
    e = [Fr(1)]
    for i in range(1, N + 1):
        s = Fr(0)
        for q in range(1, i + 1):
            s += (-1) ** (q - 1) * e[i - q] * power_sums[q]
        e.append(s / i)
    return e


def _subset_sum_series(X, j, D):
    """Exponential generating series sum_I exp(t sigma_I) truncated at degree D, as the list of
    coefficients e_j(t) (the j-th elementary symmetric function of exp(t lambda_i))."""
    p = power_traces(X, D)
    fact = [Fr(1)]
    for r in range(1, D + 1):
        fact.append(fact[-1] * r)
    P = [None] + [[Fr(q) ** r * p[r] / fact[r] for r in range(D + 1)] for q in range(1, j + 1)]
    e = [[Fr(1)] + [Fr(0)] * D]
    for i in range(1, j + 1):
        acc = [Fr(0)] * (D + 1)
        for q in range(1, i + 1):
            term = series_mul(e[i - q], P[q], D)
            sgn = (-1) ** (q - 1)
            for r in range(D + 1):
                acc[r] += sgn * term[r]
        e.append([x / i for x in acc])
    return e[j], fact


def _poly_from_power_sums(pi, N):
    eps = newton_elementary(pi, N)
    coeffs = [Fr(0)] * (N + 1)
    for i in range(N + 1):
        coeffs[N - i] = (-1) ** i * eps[i]
    return coeffs


def compound_charpoly(X, j):
    """det(x I - X^[j]), lowest degree first."""
    N = comb(len(X), j)
    ej, fact = _subset_sum_series(X, j, N)
    pi = [ej[r] * fact[r] for r in range(N + 1)]             # pi[r] = sum_I sigma_I^r
    assert pi[0] == N
    return _poly_from_power_sums(pi, N)


def compound_matrix(X, j):
    m = len(X)
    subs = list(combinations(range(m), j))
    index = {s: i for i, s in enumerate(subs)}
    N = len(subs)
    C = [[Fr(0)] * N for _ in range(N)]
    for S in subs:
        C[index[S]][index[S]] = sum(X[i][i] for i in S)
    for I in subs:
        for p, i in enumerate(I):
            rest = I[:p] + I[p + 1:]
            for jj in range(m):
                if jj in I:
                    continue
                J = tuple(sorted(rest + (jj,)))
                q = J.index(jj)
                C[index[I]][index[J]] += (-1) ** (p + q) * X[i][jj]
    return C


def charpoly(M):
    """Faddeev-LeVerrier: det(x I - M), lowest degree first."""
    n = len(M)
    c = [Fr(0)] * (n + 1)
    c[n] = Fr(1)
    B = [[Fr(1) if i == j else Fr(0) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        MB = matmul(M, B)
        ck = -sum(MB[i][i] for i in range(n)) / k
        c[n - k] = ck
        B = [[MB[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return c


def poly_from_roots(roots):
    p = [Fr(1)]
    for r in roots:
        q = [Fr(0)] * (len(p) + 1)
        for i, c in enumerate(p):
            q[i + 1] += c
            q[i] -= r * c
        p = q
    return p


def poly_mul(a, b):
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


# ----------------------------------------------------------------------------- univariate polynomials
def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def primitive(p):
    """Positive rescaling to a primitive integer polynomial (signs preserved)."""
    p = trim(p)
    if all(x == 0 for x in p):
        return [0]
    den = 1
    for x in p:
        d = Fr(x).denominator
        den = den * d // gcd(den, d)
    ints = [int(Fr(x) * den) for x in p]
    g = 0
    for x in ints:
        g = gcd(g, abs(x))
    return [x // g for x in ints]


def polyrem(a, b):
    a = [Fr(x) for x in a]
    b = trim(b)
    db = len(b) - 1
    lb = Fr(b[-1])
    while len(a) - 1 >= db and any(x != 0 for x in a):
        a = trim(a)
        if len(a) - 1 < db:
            break
        f = a[-1] / lb
        sh = len(a) - 1 - db
        for i in range(db + 1):
            a[sh + i] -= f * b[i]
        a = trim(a[:-1]) if a[-1] == 0 else a
    return trim(a)


def polydivexact(a, b):
    a = [Fr(x) for x in trim(a)]
    b = trim(b)
    db = len(b) - 1
    q = [Fr(0)] * (len(a) - db)
    while len(a) - 1 >= db and any(x != 0 for x in a):
        f = a[-1] / Fr(b[-1])
        sh = len(a) - 1 - db
        q[sh] = f
        for i in range(db + 1):
            a[sh + i] -= f * b[i]
        a = a[:-1]
        a = trim(a) if a else [Fr(0)]
        if a == [0]:
            break
    assert all(x == 0 for x in a), "inexact division"
    return trim(q)


def polygcd(a, b):
    a, b = primitive(a), primitive(b)
    while not (len(b) == 1 and b[0] == 0):
        r = primitive(polyrem(a, b))
        a, b = b, r
    return a


def deriv(p):
    return trim([i * p[i] for i in range(1, len(p))]) if len(p) > 1 else [0]


def peval(p, x):
    acc = Fr(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def _variations(vals):
    s = [v for v in vals if v != 0]
    return sum(1 for i in range(len(s) - 1) if (s[i] > 0) != (s[i + 1] > 0))


class RootCounter:
    """Exact count of distinct real roots above a rational point (Sturm's theorem)."""

    def __init__(self, p):
        p = primitive(p)
        self.const = len(p) == 1
        if self.const:
            return
        g = polygcd(p, deriv(p))
        self.sf = primitive(polydivexact(p, g)) if len(g) > 1 else p      # square-free part
        self.chain = self._chain(self.sf)
        self.v_inf = _variations([q[-1] for q in self.chain])
        # Cauchy bound: every real root lies in [-R, R]
        lead = abs(Fr(self.sf[-1]))
        self.R = 1 + max(abs(Fr(c)) for c in self.sf[:-1]) / lead if len(self.sf) > 1 else Fr(1)

    @staticmethod
    def _chain(p):
        chain = [primitive(p), primitive(deriv(p))]
        while len(chain[-1]) > 1:
            r = polyrem(chain[-2], chain[-1])
            if all(x == 0 for x in r):
                break
            chain.append(primitive([-x for x in r]))
        return chain

    def above(self, a):
        """Number of distinct real roots in (a, +infinity)."""
        if self.const:
            return 0
        a = Fr(a)
        if peval(self.sf, a) == 0:                       # a is a root: divide it out
            q = primitive(polydivexact(self.sf, [-a, Fr(1)]))
            return 0 if len(q) == 1 else RootCounter(q).above(a)
        return _variations([peval(q, a) for q in self.chain]) - self.v_inf

    def has_real_root(self):
        return (not self.const) and self.above(-self.R - 1) > 0

    def upper_bound(self, hi, target, max_iter=200):
        """Given hi with above(hi) == 0, bisect towards the largest real root and return the
        first certified bound U <= target (above(U) == 0), or the best bound found."""
        assert self.above(hi) == 0
        if self.const or not self.has_real_root():
            return Fr(-10**18)                            # no real root: any bound is valid
        target = Fr(target)
        if target < hi and self.above(target) == 0:       # the target itself is a valid bound
            return target
        lo = -self.R - 1
        hi = Fr(hi)
        for _ in range(max_iter):
            if hi <= target:
                break
            mid = (lo + hi) / 2
            if self.above(mid) == 0:
                hi = mid
            else:
                lo = mid
        return hi


def roots_above(p, a):
    return RootCounter(p).above(a)


# ----------------------------------------------------------------------------- certificates
def check_closed_orders(W, bound, orders=None):
    """For each order j (default 1..n-2): number of real eigenvalues of L~(W)^[j] above
    bound(W, j).  All counts 0 means: every top-j sum that is closed under conjugation is at
    most bound(W, j)."""
    n = len(W)
    X = quotient(W)
    return [(j, RootCounter(compound_charpoly(X, j)).above(bound(W, j)))
            for j in (orders or range(1, n - 1))]


def compound_counters(W):
    """RootCounter for det(x I - L~(W)^[j]), j = 1..n-2 (shared by several certificates)."""
    X = quotient(W)
    return {j: RootCounter(compound_charpoly(X, j)) for j in range(1, len(W) - 1)}


def certify_top_sums(W, bound, counters=None):
    """Exact proof that S_k(W) <= bound(W, k) for every 1 <= k <= n-1, closed or split.

    Let r_j be the largest real root of det(x I - L~(W)^[j]).  If the top-k set is closed,
    S_k = r_k (it is a real eigenvalue and no eigenvalue has larger real part).  If it splits a
    conjugate pair, k-1 and k+1 are closed and S_k = (r_{k-1} + r_{k+1}) / 2, with r_0 := 0
    and r_{n-1} = tr L~(W).  So it suffices that r_k <= bound(k) and that certified upper bounds
    U_{k-1} >= r_{k-1}, U_{k+1} >= r_{k+1} satisfy U_{k-1} + U_{k+1} <= 2 bound(k).  The
    U_j start at bound(j) and are tightened by exact Sturm bisection when needed.
    Returns (failures, number of tightened cutoffs)."""
    n = len(W)
    X = quotient(W)
    tr = sum(X[i][i] for i in range(n - 1))
    B = {k: Fr(bound(W, k)) for k in range(0, n)}
    cnt = counters if counters is not None else compound_counters(W)
    fails = 0
    tightened = 0
    U = {0: Fr(0), n - 1: tr}
    for j in range(1, n - 1):
        if cnt[j].above(B[j]) != 0:                       # closed case at order j fails
            fails += 1
            U[j] = None
        else:
            U[j] = B[j]
    if tr > B[n - 1]:
        fails += 1
    for k in range(1, n - 1):
        lo_j, hi_j = k - 1, k + 1
        if U[lo_j] is None or U[hi_j] is None:
            fails += 1
            continue
        if U[lo_j] + U[hi_j] <= 2 * B[k]:
            continue
        tightened += 1
        a, b = U[lo_j], U[hi_j]
        for _ in range(4):
            if lo_j in cnt:
                a = cnt[lo_j].upper_bound(a, 2 * B[k] - b, max_iter=60)
            if hi_j in cnt:
                b = cnt[hi_j].upper_bound(b, 2 * B[k] - a, max_iter=60)
            if a + b <= 2 * B[k]:
                break
        if a + b > 2 * B[k]:
            fails += 1
    return fails, tightened


def abscissa_count(X, j, B):
    """Number of distinct real roots > 2B of prod_{I,J} (x - sigma_I - sigma_J) over pairs of
    j-subsets.  It is 0 iff every eigenvalue of X^[j] has real part <= B."""
    N = comb(len(X), j)
    D = N * N
    ej, fact = _subset_sum_series(X, j, D)
    sq = series_mul(ej, ej, D)                    # EGF of the pair sums sigma_I + sigma_J
    Pi = [sq[r] * fact[r] for r in range(D + 1)]
    return RootCounter(_poly_from_power_sums(Pi, D)).above(2 * B)


if __name__ == "__main__":
    import random
    rng = random.Random(5)
    for n in (4, 5, 6):
        for _ in range(4):
            W = [[Fr(0) if u == v else Fr(rng.randint(-4, 5)) for v in range(n)] for u in range(n)]
            X = quotient(W)
            for j in range(1, n - 1):
                assert compound_charpoly(X, j) == charpoly(compound_matrix(X, j))
    # Sturm counts on (x-1)^2 (x-3) (x^2+1)
    p = poly_mul(poly_mul(poly_mul([Fr(-1), Fr(1)], [Fr(-1), Fr(1)]), [Fr(-3), Fr(1)]), [Fr(1), Fr(0), Fr(1)])
    rc = RootCounter(p)
    assert rc.above(0) == 2 and rc.above(1) == 1 and rc.above(2) == 1
    assert rc.above(3) == 0 and rc.above(Fr(5, 2)) == 1 and rc.above(4) == 0
    assert rc.upper_bound(Fr(4), Fr(3)) == 3 and rc.upper_bound(Fr(4), Fr(2)) > 3
    q = poly_mul([Fr(-2), Fr(0), Fr(1)], [Fr(1), Fr(0), Fr(1)])       # (x^2 - 2)(x^2 + 1)
    rq = RootCounter(q)
    assert rq.upper_bound(Fr(2), Fr(141422, 100000)) == Fr(141422, 100000)
    ub = rq.upper_bound(Fr(2), Fr(14142, 10000))            # sqrt 2 > 1.4142: target unreachable
    assert rq.above(ub) == 0 and Fr(14142135, 10**7) < ub < Fr(14142137, 10**7)
    print("sturm_exact self-test ok")
