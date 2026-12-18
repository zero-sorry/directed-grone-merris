#!/usr/bin/env python3
"""Exact checks for Proposition 7.4, Section 11 (all-n families and the reduction to source-free supports) and
Section 12 (three obstructions to natural proof strategies) of SUPPLEMENT_PART_II.md.

Python standard library only; integer and rational arithmetic unless a line says "float". Writes no files.
Every check raises CheckFailed (exit code 1) if it does not hold. Deterministic (fixed seed).

  [A] Theorem 6(a), source recursion with a shift delta, on random instances, n = 4..7, all k.
  [B] Theorem 6(b) bookkeeping: survivors of source peeling = vertices reachable from a directed cycle;
      Burnside counts of source-free supports at n = 7 and the rank-box monomial counts of Section 11.3;
      primality of the two Engine III moduli and an a priori CRT envelope for the three Section 11.3 n = 7 scan layers.
  [C] Theorem 6(c), the acyclic product formula, n = 4..7, all k, overlapping supports.
  [D] Theorem 6(d), one-signed supports with a sink, n = 4..7, every k: the dominance structure for ALL
      weights (per-arc check + disjoint off-diagonal supports) and the termwise functional-digraph expansion.
  [E] Theorem 7, the two mixed star families, n = 4..7, every k: row (resp. column) dominance for ALL
      weights, the diagonal form of the a-part, and (float, illustration) the top-k bound on random instances.
  [F] Proposition 7.4 (averaging): the Section 8 spectrum recomputed exactly and the averaging identity on
      it; (float, illustration) split conjugate pairs on random instances.
  [G] Proposition 12.1: real stability (zero-inclusive convention, zero-restrictions) and the Lorentzian
      property fail at n = 3, k = 1 (exact census of all zero-restrictions to 1..4 variables); the cycle-line
      closed form in floating point for n = 3..12 (illustration of the written proof) and exactly at (4,1).
  [H] Proposition 12.2: the Cauchy-Binet expansion through Lambda^{k+1} and Lambda^{k-1} in the
      vertex-0-eliminated basis has terms of both signs at (n,k) = (4,1), (4,2) and none of negative
      sign at (3,1).  With --full, also the 4-arc path at (5,2).
  [I] Proposition 12.3: the n = 5, k = 2 witness against diagonal dominance in every vertex-eliminated basis.
"""

import cmath
import math
import random
import sys
from fractions import Fraction as F
from itertools import combinations, permutations, product

sys.dont_write_bytecode = True

FULL = "--full" in sys.argv[1:]
RNG = random.Random(20261217)


class CheckFailed(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise CheckFailed(msg)


# ----------------------------------------------------------------------------- exact integer linear algebra
def det_int(m):
    """Fraction-free Bareiss determinant of an integer matrix."""
    a = [row[:] for row in m]
    n = len(a)
    if n == 0:
        return 1
    sign, prev = 1, 1
    for i in range(n - 1):
        if a[i][i] == 0:
            sw = next((r for r in range(i + 1, n) if a[r][i] != 0), None)
            if sw is None:
                return 0
            a[i], a[sw] = a[sw], a[i]
            sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                a[r][c] = (a[r][c] * a[i][i] - a[r][i] * a[i][c]) // prev
        prev = a[i][i]
    return sign * a[n - 1][n - 1]


def charpoly_frac(a):
    """[1, c1, ..., cN] with det(xI - A) = x^N + c1 x^(N-1) + ... (Faddeev-LeVerrier, exact)."""
    n = len(a)
    a = [[F(x) for x in row] for row in a]
    coeffs = [F(1)]
    m = [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        am = [[sum(a[i][t] * m[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        m = [[am[i][j] + (coeffs[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        am = [[sum(a[i][t] * m[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        coeffs.append(-sum(am[i][i] for i in range(n)) / k)
    return coeffs


def positive_roots_symmetric(a):
    """Number of positive eigenvalues of a real symmetric matrix (all roots real, so Descartes is exact)."""
    nz = [c for c in charpoly_frac(a) if c != 0]
    return sum(1 for x, y in zip(nz, nz[1:]) if x * y < 0)


def laplacian(n, w):
    """L(W) = diag(W 1) - W for a dict {(u, v): weight}."""
    lap = [[0] * n for _ in range(n)]
    for (u, v), x in w.items():
        lap[u][u] += x
        lap[u][v] -= x
    return lap


def quotient(lap, r):
    keep = [i for i in range(len(lap)) if i != r]
    return [[lap[i][j] - lap[r][j] for j in keep] for i in keep]


def compound(m, k):
    """k-th additive compound in the basis of increasing k-subsets (Section 2)."""
    n = len(m)
    subs = list(combinations(range(n), k))
    idx = {s: i for i, s in enumerate(subs)}
    out = [[0] * len(subs) for _ in subs]
    for col, J in enumerate(subs):
        for pj, j in enumerate(J):
            rest = J[:pj] + J[pj + 1:]
            for i in range(n):
                x = m[i][j]
                if x == 0:
                    continue
                if i == j:
                    out[col][col] += x
                elif i not in rest:
                    I = tuple(sorted(rest + (i,)))
                    out[idx[I]][col] += (-1) ** (I.index(i) + pj) * x
    return out


def ltk(n, w, k, r):
    """L~(W)^{[k]} in the vertex-r-eliminated basis."""
    return compound(quotient(laplacian(n, w), r), k)


def shifted_c(n, k, a, b, delta=0, r=None):
    """det((s(a) + delta) I - L~(a - b)^{[k]}), with the conventions c^(0) = s + delta and
    c^(n-1) = t + delta (the empty k-subset and the full set of nontrivial eigenvalues)."""
    s = sum(a.values())
    if k == 0:
        return s + delta
    if k == n - 1:
        return sum(b.values()) + delta
    w = {}
    for e, x in a.items():
        w[e] = w.get(e, 0) + x
    for e, x in b.items():
        w[e] = w.get(e, 0) - x
    m = ltk(n, w, k, n - 1 if r is None else r)
    return det_int([[(s + delta if i == j else 0) - m[i][j] for j in range(len(m))] for i in range(len(m))])


def arcs(n):
    return [(u, v) for u in range(n) for v in range(n) if u != v]


# ----------------------------------------------------------------------------- [A] source recursion
def check_A():
    cnt = 0
    for n in (4, 5, 6, 7):
        for k in range(1, n - 1):
            reps = 3 if n < 7 else 1
            for _ in range(reps):
                r = RNG.randrange(n)  # the source
                sup = [e for e in arcs(n) if e[1] != r and RNG.random() < 0.6]
                a = {e: RNG.randint(0, 4) for e in sup}
                b = {e: RNG.randint(0, 4) for e in sup}  # overlapping supports allowed
                delta = RNG.choice([0, RNG.randint(1, 5)])
                s_r = sum(x for e, x in a.items() if e[0] == r)
                t_r = sum(x for e, x in b.items() if e[0] == r)
                relabel = {v: i for i, v in enumerate(x for x in range(n) if x != r)}
                a1 = {(relabel[u], relabel[v]): x for (u, v), x in a.items() if r not in (u, v)}
                b1 = {(relabel[u], relabel[v]): x for (u, v), x in b.items() if r not in (u, v)}
                lhs = shifted_c(n, k, a, b, delta, r=RNG.randrange(n))
                rhs = shifted_c(n - 1, k, a1, b1, delta + s_r) * shifted_c(n - 1, k - 1, a1, b1, delta + t_r)
                require(lhs == rhs, f"source recursion fails n={n} k={k}")
                cnt += 1
    print(f"  [A] Theorem 6(a) source recursion with shift: {cnt} exact instances (n = 4..7, every k, random source,"
          f" random quotient basis, overlapping supports): PASS")


# ----------------------------------------------------------------------------- [B] peeling bookkeeping
def peel_survivors(n, sup):
    alive = set(range(n))
    while True:
        src = [v for v in alive if not any(u in alive and (u, v) in sup for u in alive)]
        if not src:
            return alive
        alive -= set(src)


def reachable_from_cycle(n, sup):
    reach = [[False] * n for _ in range(n)]
    for (u, v) in sup:
        reach[u][v] = True
    for m in range(n):
        for i in range(n):
            if reach[i][m]:
                for j in range(n):
                    if reach[m][j]:
                        reach[i][j] = True
    on_cycle = [v for v in range(n) if reach[v][v]]
    return {v for v in range(n) if any(reach[c][v] for c in on_cycle) or v in on_cycle}


def burnside_source_free(n, q):
    """Number of isomorphism classes of q-arc digraphs on n vertices with every in-degree >= 1 (Burnside)."""
    total = 0
    for ctype in partitions(n):
        perm = []
        start = 0
        for length in ctype:
            block = list(range(start, start + length))
            perm += block[1:] + block[:1]
            start += length
        size = math.factorial(n)
        for length in set(ctype):
            mult = ctype.count(length)
            size //= length ** mult * math.factorial(mult)
        # arc cycles of the induced permutation
        seen, cycles = set(), []
        for e in arcs(n):
            if e in seen:
                continue
            cyc, x = [], e
            while x not in seen:
                seen.add(x)
                cyc.append(x)
                x = (perm[x[0]], perm[x[1]])
            cycles.append(cyc)
        full = (1 << n) - 1
        dp = {(0, 0): 1}
        for cyc in cycles:
            heads = 0
            for (_, v) in cyc:
                heads |= 1 << v
            new = dict(dp)
            for (sz, mask), c in dp.items():
                if sz + len(cyc) <= q:
                    key = (sz + len(cyc), mask | heads)
                    new[key] = new.get(key, 0) + c
            dp = new
        total += size * dp.get((q, full), 0)
    require(total % math.factorial(n) == 0, "Burnside sum not divisible")
    return total // math.factorial(n)


def partitions(n, maxpart=None):
    maxpart = n if maxpart is None else maxpart
    if n == 0:
        yield ()
        return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def box_monomials(q, n_deg, rank_b, rank_a):
    """Full-support monomials of degree n_deg on q arcs with deg b_e <= rank_b and deg a_e <= rank_a."""
    per = [0] * (n_deg + 1)
    for x in range(rank_a + 1):
        for y in range(rank_b + 1):
            if 1 <= x + y <= n_deg:
                per[x + y] += 1
    poly = [1] + [0] * n_deg
    for _ in range(q):
        new = [0] * (n_deg + 1)
        for i, c in enumerate(poly):
            if c:
                for j, d in enumerate(per):
                    if i + j <= n_deg:
                        new[i + j] += c * d
        poly = new
    return poly[n_deg]


def is_prime(m):
    """Deterministic Miller-Rabin for m < 3.3e24 (first 13 prime bases)."""
    if m < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in small:
        if m % p == 0:
            return m == p
    d, r = m - 1, 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for a in small:
        x = pow(a, d, m)
        if x in (1, m - 1):
            continue
        for _ in range(r - 1):
            x = x * x % m
            if x == m - 1:
                break
        else:
            return False
    return True


def check_B():
    cnt = 0
    for _ in range(300):
        n = RNG.randint(3, 8)
        sup = {e for e in arcs(n) if RNG.random() < RNG.choice((0.1, 0.2, 0.35))}
        require(peel_survivors(n, sup) == reachable_from_cycle(n, sup), "peeling survivors")
        cnt += 1
    c7 = burnside_source_free(7, 7)
    c8 = burnside_source_free(7, 8)
    require((c7, c8) == (100, 1270), f"Burnside counts {c7}, {c8}")
    require(burnside_source_free(7, 6) == 0, "a 6-arc support on 7 vertices always has a source")
    labelled7 = 6 ** 7
    labelled8 = 7 * math.comb(6, 2) * 6 ** 6
    m72, m82, m73 = box_monomials(7, 15, 5, 10), box_monomials(8, 15, 5, 10), box_monomials(7, 20, 10, 10)
    require((m72, m82, m73) == (5241040, 9697776, 161252476), "rank-box monomial counts")
    require((100 * m72, 1270 * m82, 100 * m73) == (524104000, 12316175520, 16125247600), "layer totals")
    # Engine III moduli and an a priori envelope for its CRT bound on the three Section 11.3 n = 7 scan layers: every
    # coefficient is at most prod_r (row sum r of sum_{e in U} (|Q_e| + |Pi_e|)) <= (q * R)^N, where R is the
    # largest row sum of |Q_e| + |Pi_e| over all arcs e (vertex-6 basis, as in Engine III).
    p1, p2 = 2 ** 62 - 57, 2 ** 62 - 87
    require(is_prime(p1) and is_prime(p2), "Engine III moduli are not prime")
    env = []
    for k, q in ((2, 7), (2, 8), (3, 7)):
        pis = {e: unit(7, e, k, 6) for e in arcs(7)}
        N = math.comb(6, k)
        R = max(sum(abs((i == j) - p[i][j]) + abs(p[i][j]) for j in range(N)) for p in pis.values() for i in range(N))
        env.append((k, q, R, (q * R) ** N))
    require(all(b < (p1 * p2) // 4 for (_, _, _, b) in env), "CRT envelope")
    envs = ", ".join(f"(k={k}, {q} arcs) ({q}*{R})^{math.comb(6, k)} < 2^{math.ceil(math.log2(b))}" for k, q, R, b in env)
    print(f"  [B] peeling survivors = vertices reachable from a cycle on {cnt} random digraphs (n = 3..8);"
          f" n = 7 source-free classes: {c7} with 7 arcs ({labelled7} labelled), {c8} with 8 arcs ({labelled8} labelled),"
          f" none with 6; rank-box monomials per class 5,241,040 / 9,697,776 (k = 2) and 161,252,476 (k = 3);"
          f" Engine III moduli 2^62-57 and 2^62-87 prime; CRT envelopes {envs} < p1 p2 / 4: PASS")


# ----------------------------------------------------------------------------- [C] acyclic product formula
def check_C():
    cnt = 0
    for n in (4, 5, 6, 7):
        for k in range(1, n - 1):
            order = list(range(n))
            RNG.shuffle(order)
            pos = {v: i for i, v in enumerate(order)}
            sup = [(u, v) for (u, v) in arcs(n) if pos[u] < pos[v] and RNG.random() < 0.5]
            a = {e: RNG.randint(0, 5) for e in sup}
            b = {e: RNG.randint(0, 5) for e in sup}
            sinks = [v for v in range(n) if not any(e[0] == v for e in sup)]
            r = RNG.choice(sinks)
            prod_ = 1
            for S in combinations([v for v in range(n) if v != r], k):
                prod_ *= sum(x for e, x in a.items() if e[0] not in S) + sum(x for e, x in b.items() if e[0] in S)
            require(shifted_c(n, k, a, b) == prod_, f"acyclic formula fails n={n} k={k}")
            cnt += 1
    print(f"  [C] Theorem 6(c) acyclic product formula: {cnt} exact instances (n = 4..7, every k, random sink): PASS")


# ----------------------------------------------------------------------------- [D] one-signed with a sink
def unit(n, e, k, r):
    return ltk(n, {e: 1}, k, r)


def dominance_for_all_weights(mats, by_row=True):
    """Each matrix has nonnegative diagonal and is row- (column-) dominant, and the off-diagonal supports
    are pairwise disjoint.  Per-matrix dominance alone gives dominance of every nonnegative combination (triangle
    inequality); disjointness makes every off-diagonal entry of the combination a single signed weight, which is
    the form used by the functional-digraph expansion of Theorem 6(d)."""
    used = set()
    for m in mats:
        N = len(m)
        mm = m if by_row else [list(col) for col in zip(*m)]
        for i in range(N):
            off = sum(abs(mm[i][j]) for j in range(N) if j != i)
            if mm[i][i] < off:
                return False
        supp = {(i, j) for i in range(N) for j in range(N) if i != j and m[i][j] != 0}
        if supp & used:
            return False
        used |= supp
    return True


def functional_expansion(m):
    """det of a row-dominant matrix as a sum over functional digraphs on its rows; returns (sum, terms, min term)."""
    N = len(m)
    exc = [m[i][i] - sum(abs(m[i][j]) for j in range(N) if j != i) for i in range(N)]
    require(all(x >= 0 for x in exc), "not row dominant")
    opts = [[(None, exc[i], 0)] + [(j, abs(m[i][j]), 1 if m[i][j] < 0 else -1)
                                   for j in range(N) if j != i and m[i][j] != 0] for i in range(N)]
    total, terms, worst = 0, 0, None
    for choice in product(*opts):
        wgt = 1
        for c in choice:
            wgt *= c[1]
        if wgt == 0:
            continue
        f = [c[0] for c in choice]
        gain = [c[2] for c in choice]
        state = [0] * N
        factor = 1
        for st in range(N):
            path, x = [], st
            while x is not None and state[x] == 0:
                state[x] = 1
                path.append(x)
                x = f[x]
            if x is not None and state[x] == 1:
                g = 1
                for y in path[path.index(x):]:
                    g *= gain[y]
                factor *= 1 - g
            for y in path:
                state[y] = 2
        term = wgt * factor
        worst = term if worst is None else min(worst, term)
        total += term
        terms += 1
    return total, terms, worst


def check_D():
    structural = 0
    for n in (4, 5, 6, 7):
        for k in range(1, n - 1):
            r = n - 1 if n % 2 else 0
            mats = [unit(n, e, k, r) for e in arcs(n) if e[0] != r]  # every arc not leaving the sink r
            require(dominance_for_all_weights(mats, by_row=True), f"sink structure fails n={n} k={k}")
            structural += 1
    exp_cnt, exp_terms = 0, 0
    cases = [(4, 2, None), (5, 2, [(1, 2), (2, 3), (3, 1), (1, 0), (3, 4), (4, 2), (2, 0)]),
             (5, 2, [(1, 2), (2, 1), (2, 3), (3, 4), (4, 1), (4, 0), (1, 3)])]
    for n, k, sup in cases:
        sup = sup or [e for e in arcs(n) if e[0] != 0]  # vertex 0 is the sink and the eliminated vertex
        b = {e: RNG.randint(1, 5) for e in sup}
        for delta in (0, 3):
            m = ltk(n, {e: -x for e, x in b.items()}, k, 0)
            m = [[-m[i][j] + (delta if i == j else 0) for j in range(len(m))] for i in range(len(m))]  # delta I + L~(b)^[k]
            total, terms, worst = functional_expansion(m)
            require(total == det_int(m) == shifted_c(n, k, {}, b, delta), "functional-digraph expansion")
            require(worst >= 0, "negative term")
            exp_cnt += 1
            exp_terms += terms
    print(f"  [D] Theorem 6(d): for {structural} (n,k) with n = 4..7, every arc not leaving the sink gives a row-dominant"
          f" compound with disjoint off-diagonal supports (dominance for all weights); termwise expansion on {exp_cnt}"
          f" instances ({exp_terms} terms, all >= 0, sum = det): PASS")


# ----------------------------------------------------------------------------- float eigenvalues (stdlib only)
def poly_roots(coeffs):
    """Roots of a monic polynomial (Durand-Kerner, float)."""
    c = [complex(x) for x in coeffs]
    n = len(c) - 1
    if n == 0:
        return []
    scale = 1 + max(abs(x) for x in c[1:])
    z = [scale * cmath.exp(2j * math.pi * (i + 0.25) / n) for i in range(n)]
    last = math.inf
    for _ in range(2000):
        last = 0.0
        for i in range(n):
            num = 0j
            for x in c:
                num = num * z[i] + x
            den = 1
            for j in range(n):
                if j != i:
                    den *= z[i] - z[j]
            step = num / den
            z[i] -= step
            last = max(last, abs(step) / (1 + abs(z[i])))
        if last <= 1e-14:
            break
    # convergence check: the last sweep moved every root by a negligible relative amount (repeated roots
    # converge only linearly, so this threshold is looser than the stopping rule above)
    require(last < 1e-9, f"Durand-Kerner root finder did not converge (last relative step {last:.1e})")
    return z


def nontrivial_eigs(n, w):
    return poly_roots(charpoly_frac(quotient(laplacian(n, w), n - 1)))


def topk_real_sums(eigs):
    re = sorted((z.real for z in eigs), reverse=True)
    out, acc = [], 0.0
    for x in re:
        acc += x
        out.append(acc)
    return out


# ----------------------------------------------------------------------------- [E] mixed star families
def check_E():
    structural = 0
    for n in (4, 5, 6, 7):
        for k in range(1, n - 1):
            r = 0
            N = math.comb(n - 1, k)
            ident = [[int(i == j) for j in range(N)] for i in range(N)]
            in_star = [e for e in arcs(n) if e[1] == r]
            not_leaving = [e for e in arcs(n) if e[0] != r]
            # a-part of the in-star: L~(E_(u,r))^[k] is diagonal with entries [u in S]
            for e in in_star:
                p = unit(n, e, k, r)
                require(all(p[i][j] == 0 for i in range(N) for j in range(N) if i != j), "in-star not diagonal")
            q_in = [[[ident[i][j] - p_ for j, p_ in enumerate(row)] for i, row in enumerate(unit(n, e, k, r))] for e in in_star]
            pi_not_leaving = [unit(n, e, k, r) for e in not_leaving]
            q_not_leaving = [[[ident[i][j] - x for j, x in enumerate(row)] for i, row in enumerate(p)] for p in pi_not_leaving]
            pi_in = [unit(n, e, k, r) for e in in_star]
            # Theorem 7(a): s I - L~(W)^[k] = sum_in-star a_e Q_e + sum_not-leaving b_e Pi_e is row-dominant for all weights
            require(dominance_for_all_weights(q_in + pi_not_leaving, by_row=True), f"Theorem 7(a) fails n={n} k={k}")
            # Theorem 7(b): sum_not-leaving a_e Q_e + sum_in-star b_e Pi_e is column-dominant for all weights
            require(dominance_for_all_weights(q_not_leaving + pi_in, by_row=False), f"Theorem 7(b) fails n={n} k={k}")
            structural += 1
    worst = -1e9
    trials = 0
    for n in (5, 6, 7):
        for t in range(40):
            prime = t % 2 == 1
            pos = {(u, 0): RNG.uniform(0, 3) for u in range(1, n) if RNG.random() < 0.8}
            neg = {e: RNG.uniform(0, 3) for e in arcs(n) if e[0] != 0 and e[1] != 0 and RNG.random() < 0.5}
            neg.update({(u, 0): RNG.uniform(0, 1) for u in range(1, n) if RNG.random() < 0.3 and (u, 0) not in pos})
            if not prime:
                w = dict(pos)
                for e, x in neg.items():
                    w[e] = w.get(e, 0) - x
                s = sum(x for x in w.values() if x > 0)
                topa = sorted(pos.values(), reverse=True)
                bound = [sum(topa[:k]) for k in range(1, n)]
            else:
                w = {e: -x for e, x in pos.items()}
                for e, x in neg.items():
                    w[e] = w.get(e, 0) + x
                s = sum(x for x in w.values() if x > 0)
                bound = [s] * (n - 1)
            sums = topk_real_sums(nontrivial_eigs(n, {e: F(x) for e, x in w.items()}))
            scale = sum(abs(x) for x in w.values()) + 1e-12
            worst = max(worst, max((sk - bk) / scale for sk, bk in zip(sums, bound)))
            require(all(bk <= s + 1e-12 for bk in bound), "top-k bound exceeds s")
            trials += 1
    require(worst < 1e-9, f"star family float check {worst}")
    print(f"  [E] Theorem 7: (a) row-dominant and (b) column-dominant for ALL weights at {structural} (n,k), n = 4..7;"
          f" (float, illustration) S_k <= top-k bound on {trials} random instances, worst normalised excess {worst:.1e}: PASS")


# ----------------------------------------------------------------------------- [F] averaging proposition
def check_F():
    # Section 8 example, recomputed exactly: directed triangle 0 -> 1 -> 2 -> 0 plus the arcs 0, 1, 2 -> 3.
    w5 = {e: 1 for e in [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]}
    cp = charpoly_frac(quotient(laplacian(4, w5), 3))  # nontrivial eigenvalues: det(xI - L~)
    quad, lin = [1, -5, 7], [1, -1]                     # (x^2 - 5x + 7)(x - 1)
    prod_ = [sum(quad[i] * lin[j - i] for i in range(3) if 0 <= j - i < 2) for j in range(4)]
    require(cp == prod_, f"Section 8 nontrivial characteristic polynomial {cp}")
    require(quad[1] ** 2 - 4 * quad[0] * quad[2] < 0, "Section 8 pair is not complex")
    pair_re = F(-quad[1], 2)                            # common real part 5/2 of the conjugate pair
    require(pair_re > 1, "the conjugate pair does not lead")
    re_sorted = [pair_re, pair_re, F(1)]                # real parts by nonincreasing order, pair adjacent
    s0, s1, s2 = F(0), re_sorted[0], re_sorted[0] + re_sorted[1]
    require((s1, s2) == (F(5, 2), F(5)), "Section 8 partial sums")
    require(s1 == (s0 + s2) / 2, "averaging on the Section 8 example")
    split, worst, cnt = 0, 0.0, 0
    for n in (5, 6, 7):
        for _ in range(60):
            w = {e: F(RNG.randint(-60, 60), RNG.choice((7, 11, 13))) for e in arcs(n) if RNG.random() < 0.9}
            eigs = nontrivial_eigs(n, w)
            eigs.sort(key=lambda z: (-round(z.real, 9), round(abs(z.imag), 9), z.imag))
            sums = [0.0]
            for z in eigs:
                sums.append(sums[-1] + z.real)
            for k in range(1, n - 1):
                if abs(sum(eigs[:k]).imag) > 1e-7 * (1 + max(abs(z) for z in eigs)):
                    split += 1
                    worst = max(worst, abs(sums[k] - (sums[k - 1] + sums[k + 1]) / 2))
            cnt += 1
    require(worst < 1e-7, "averaging identity (float)")
    print(f"  [F] Proposition 7.4: Section 8 spectrum recomputed exactly (det(xI - L~) = (x - 1)(x^2 - 5x + 7)),"
          f" S_1 = 5/2 = (S_0 + S_2)/2 with the top-1 set splitting the pair; (float, illustration: conjugate partners"
          f" are listed adjacently, so this only exercises the bookkeeping) {split} split pairs in {cnt} random signed"
          f" matrices (n = 5..7), max |S_k - (S_(k-1) + S_(k+1))/2| = {worst:.1e}: PASS")


# ----------------------------------------------------------------------------- [G] real stability / Lorentzian
def check_G():
    n, k = 3, 1
    A = arcs(n)
    names = [f"a{u}{v}" for (u, v) in A] + [f"b{u}{v}" for (u, v) in A]

    def f(x):
        a = {e: x[i] for i, e in enumerate(A)}
        b = {e: x[i + 6] for i, e in enumerate(A)}
        return shifted_c(n, k, a, b)

    e = [[int(i == j) for j in range(12)] for i in range(12)]
    require(all(f(e[i]) == 0 for i in range(12)), "c_0 is not multiaffine")
    C = [[0] * 12 for _ in range(12)]
    for i in range(12):
        for j in range(i + 1, 12):
            C[i][j] = C[j][i] = f([e[i][t] + e[j][t] for t in range(12)])
    mons = [(i, j) for i in range(12) for j in range(i + 1, 12) if C[i][j]]
    require(len(mons) == 36 and all(C[i][j] > 0 for i, j in mons), "36 positive monomials")
    # f is the quadratic form x^T (C/2) x; its Hessian is C
    require(positive_roots_symmetric(C) == 2, "Hessian inertia")

    def line(x, v):
        vals = [f([x[i] + t * v[i] for i in range(12)]) for t in (0, 1, 2)]
        c0_, c1_, c2_ = vals[0], (4 * vals[1] - vals[2] - 3 * vals[0]) // 2, (vals[2] - 2 * vals[1] + vals[0]) // 2
        return c2_, c1_, c0_

    x_cyc = [0] * 6 + [1 if (u, v) in {(0, 1), (1, 2), (2, 0)} else 0 for (u, v) in A]
    q2, q1, q0 = line(x_cyc, [1] * 12)
    require((q2, q1, q0) == (36, 18, 3) and q1 * q1 - 4 * q2 * q0 == -108, "cycle line")
    sub = [names.index(s) for s in ("a01", "a02", "a10", "a12")]
    restricted = {(names[i], names[j]): C[i][j] for i, j in combinations(sub, 2) if C[i][j]}
    require(restricted == {("a01", "a12"): 1, ("a02", "a10"): 1, ("a02", "a12"): 1}, "restricted polynomial")
    base, dirn = [-2, -2, -2, -2], [1, 2, 2, 1]
    x = [0] * 12
    v = [0] * 12
    for p, i in enumerate(sub):
        x[i], v[i] = base[p], dirn[p]
    q2, q1, q0 = line(x, v)
    require((q2, q1, q0) == (7, -18, 12) and q1 * q1 - 4 * q2 * q0 == -12, "minimal witness line")
    # Zero-restrictions (every variable outside S set to 0).  The zero-restriction of f = sum_{i<j} C_ij x_i x_j
    # to S is the quadratic form of the principal submatrix C[S, S]; it vanishes identically iff C[S, S] = 0.
    # Real stability uses Wagner's zero-inclusive convention (the zero polynomial is stable).  A nonzero quadratic
    # form with nonnegative coefficients is stable iff its Hessian has at most one positive eigenvalue.
    census = {}
    for size in (1, 2, 3, 4):
        zero = stable = unstable = 0
        for S in combinations(range(12), size):
            sub = [[C[i][j] for j in S] for i in S]
            if all(x == 0 for row in sub for x in row):
                zero += 1
            elif positive_roots_symmetric(sub) <= 1:
                stable += 1
            else:
                unstable += 1
        census[size] = (zero, stable, unstable)
    require(census == {1: (12, 0, 0), 2: (30, 36, 0), 3: (24, 196, 0), 4: (6, 297, 192)},
            f"zero-restriction census {census}")
    failing4 = census[4][2]
    require(failing4 == 192, "number of unstable four-variable zero-restrictions")
    # Persistence of instability under a nonzero real specialization: setting a12 = 1 in the already-unstable
    # four-variable witness leaves a01 + a02 (1 + a10), which vanishes at (1 + i, -1 + i, -1 + i) in the open
    # upper half-plane (exact Gaussian-integer arithmetic), whereas all three-variable zero-restrictions are stable.
    pt = {"a01": complex(1, 1), "a02": complex(-1, 1), "a10": complex(-1, 1), "a12": complex(1, 0)}
    val = sum(C[names.index(x)][names.index(y)] * pt[x] * pt[y] for x, y in combinations(("a01", "a02", "a10", "a12"), 2))
    require(val == 0 and all(pt[x].imag > 0 for x in ("a01", "a02", "a10")), "nonzero-specialization witness")
    # M-convexity of the support fails: alpha = a10 b01, beta = a12 a20, index a10
    supp = {frozenset((names[i], names[j])) for i, j in mons}
    alpha, beta = frozenset(("a10", "b01")), frozenset(("a12", "a20"))
    require(alpha in supp and beta in supp, "exchange pair in support")
    require(not any(frozenset(("b01", j)) in supp for j in beta - alpha), "M-convex exchange unexpectedly holds")
    # (float, illustration of the closed form proved in the text) every n >= 3, 1 <= k <= n-2: a k-fold sum of
    # nontrivial eigenvalues 1 - w^j of the directed n-cycle is non-real
    lines = 0
    for nn in range(3, 13):
        w0 = cmath.exp(2j * math.pi / nn)
        for kk in range(1, nn - 1):
            im = sum((1 - w0 ** j) for j in range(1, kk + 1)).imag
            closed = math.sin(math.pi * kk / nn) * math.sin(math.pi * (kk + 1) / nn) / math.sin(math.pi / nn)
            require(abs(-im - closed) < 1e-9 and closed > 1e-6, "cycle sum is real")
            lines += 1
    # exact cross-check of the line polynomial at (n, k) = (4, 1): det(L~(C_4) + 12 t I) has a negative cubic discriminant
    cyc4 = {(i, (i + 1) % 4): 1 for i in range(4)}
    m = ltk(4, cyc4, 1, 3)
    cp = charpoly_frac([[F(-x, 12) for x in row] for row in m])  # roots t = -lambda/12
    a3, b3, c3, d3 = cp
    disc = 18 * a3 * b3 * c3 * d3 - 4 * b3 ** 3 * d3 + b3 ** 2 * c3 ** 2 - 4 * a3 * c3 ** 3 - 27 * a3 ** 2 * d3 ** 2
    require(disc < 0, "cubic discriminant at n = 4")
    print(f"  [G] Proposition 12.1: n = 3, k = 1: c_0 multiaffine, 36 positive monomials, Hessian has 2 positive"
          f" eigenvalues (exact); line (a = 0, b = 3-cycle) + t 1 gives 36t^2 + 18t + 3 (disc -108); zero-restriction"
          f" a01 a12 + a02 a10 + a02 a12 with line 7t^2 - 18t + 12 (disc -12); zero-restrictions to 1/2/3/4 variables:"
          f" {census[1][0]}/{census[2][0]}/{census[3][0]}/{census[4][0]} identically zero, all others to <= 3 variables"
          f" stable, {failing4} of 495 four-variable ones unstable; nonzero-specialization witness a12 = 1 exact;"
          f" M-convexity fails; cycle-line closed form (float) for {lines} (n,k), n = 3..12, exact cubic discriminant"
          f" at (4,1): PASS")


# ----------------------------------------------------------------------------- [H] Cauchy-Binet sign structure
def wedge_maps(n, k, r=0):
    """eps_u : Lambda^j V -> Lambda^{j+1} V and iota_phi : Lambda^{j+1} V -> Lambda^j V, V = C^n / span(1),
    in the basis induced by {[e_i] : i != r}."""
    keep = [i for i in range(n) if i != r]
    m = n - 1

    def vec(u):  # coordinates of [e_u]
        return [int(keep[i] == u) for i in range(m)] if u != r else [-1] * m

    def covec(u, v):  # phi(x) = x_u - x_v evaluated on the basis vectors
        return [int(keep[i] == u) - int(keep[i] == v) for i in range(m)]

    def eps(u, j):
        src, dst = list(combinations(range(m), j)), list(combinations(range(m), j + 1))
        di = {s: i for i, s in enumerate(dst)}
        out = [[0] * len(src) for _ in dst]
        x = vec(u)
        for c, T in enumerate(src):
            for i in range(m):
                if x[i] and i not in T:
                    S = tuple(sorted(T + (i,)))
                    out[di[S]][c] += (-1) ** S.index(i) * x[i]
        return out

    def iota(u, v, j):
        src, dst = list(combinations(range(m), j + 1)), list(combinations(range(m), j))
        di = {s: i for i, s in enumerate(dst)}
        out = [[0] * len(src) for _ in dst]
        ph = covec(u, v)
        for c, S in enumerate(src):
            for p, i in enumerate(S):
                if ph[i]:
                    out[di[S[:p] + S[p + 1:]]][c] += (-1) ** p * ph[i]
        return out

    return eps, iota


def matmul(a, b):
    return [[sum(a[i][t] * b[t][j] for t in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]


def cauchy_binet_signs(n, k, sup):
    eps, iota = wedge_maps(n, k)
    N = math.comb(n - 1, k)
    cols, rows = [], []
    for (u, v) in sup:
        p = ltk(n, {(u, v): 1}, k, 0)
        require(matmul(eps(u, k - 1), iota(u, v, k - 1)) == p, "Pi_e = eps iota")
        q = [[int(i == j) - p[i][j] for j in range(N)] for i in range(N)]
        require(matmul(iota(u, v, k), eps(u, k)) == q, "I - Pi_e = iota eps")
        ia, ea = iota(u, v, k), eps(u, k)          # a-part through Lambda^{k+1}
        for c in range(len(ea)):
            cols.append([ia[t][c] for t in range(N)])
            rows.append(ea[c])
        eb, ib = eps(u, k - 1), iota(u, v, k - 1)  # b-part through Lambda^{k-1}
        for c in range(len(ib)):
            cols.append([eb[t][c] for t in range(N)])
            rows.append(ib[c])
    pos = neg = 0
    for S in combinations(range(len(cols)), N):
        dl = det_int([[cols[c][t] for c in S] for t in range(N)])
        if dl == 0:
            continue
        dr = det_int([rows[c] for c in S])
        if dl * dr > 0:
            pos += 1
        elif dl * dr < 0:
            neg += 1
    return len(cols), pos, neg


def check_H():
    res = []
    plan = [(3, 1, None, (36, 0)), (4, 1, None, (1753, 27)), (4, 2, None, (1753, 27))]
    if FULL:
        plan.append((5, 2, [(0, 1), (1, 2), (2, 3), (3, 4)], (4688, 640)))
    for n, k, sup, expect in plan:
        ncol, pos, neg = cauchy_binet_signs(n, k, sup or arcs(n))
        require((pos, neg) == expect, f"Cauchy-Binet counts at ({n},{k}): {pos}, {neg}")
        res.append(f"({n},{k}) {pos}+/{neg}-")
    extra = "" if FULL else " (the (5,2) path count 4688+/640- runs with --full, i.e. under FULL=1)"
    print(f"  [H] Proposition 12.2: Pi_e = eps iota and I - Pi_e = iota eps verified; Cauchy-Binet terms {', '.join(res)}{extra}: PASS")


# ----------------------------------------------------------------------------- [I] diagonal-dominance witness
def check_I():
    n, k = 5, 2
    a = {(3, 0): 40, (3, 4): 5}
    b = {(0, 2): 38, (2, 1): 35, (2, 3): 9}
    value = shifted_c(n, k, a, b)
    require(value == 2717723520, "c_0 at the witness")
    w = dict(a)
    for e, x in b.items():
        w[e] = w.get(e, 0) - x
    s = sum(a.values())
    expected = {0: ((0, 1), -342), 1: ((2, 4, 5), -13680), 2: ((2, 4, 5), -7785), 3: ((0, 2, 4, 5), -12160), 4: ((0, 3, 4), -13680)}
    for r in range(n):
        m = ltk(n, w, k, r)
        mat = [[(s if i == j else 0) - m[i][j] for j in range(6)] for i in range(6)]
        require(shifted_c(n, k, a, b, r=r) == value, "basis independence")
        comp = [[abs(mat[i][j]) if i == j else -abs(mat[i][j]) for j in range(6)] for i in range(6)]
        first = None
        for size in range(1, 7):
            for S in combinations(range(6), size):
                d = det_int([[comp[i][j] for j in S] for i in S])
                if d < 0:
                    first = (S, d)
                    break
            if first:
                break
        require(first == expected[r], f"negative principal minor for r={r}: {first}")
    print("  [I] Proposition 12.3: at a = {3>0: 40, 3>4: 5}, b = {0>2: 38, 2>1: 35, 2>3: 9} (n = 5, k = 2),"
          " c_0 = 2,717,723,520 > 0, and for each eliminated vertex r = 0..4 the comparison matrix has a negative"
          " principal minor (-342, -13680, -7785, -12160, -13680): PASS")


def main():
    print("Proposition 7.4 and Sections 11-12 checks (verify_all_n_and_obstructions.py)" + (" --full" if FULL else ""))
    try:
        for fn in (check_A, check_B, check_C, check_D, check_E, check_F, check_G, check_H, check_I):
            fn()
    except CheckFailed as exc:
        print(f"CHECK FAILED: {exc}")
        return 1
    print("  all Proposition 7.4 and Section 11-12 checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())
