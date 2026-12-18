"""Small exact linear-algebra toolkit over the rationals (Python standard library only).

Used by check_exact_identities.py and cross_check_slices.py. All arithmetic is exact
(fractions.Fraction or int); nothing here uses floating point.
"""

from fractions import Fraction
from itertools import combinations


class CheckFailed(Exception):
    """Raised when an exact check does not hold."""


def require(condition, message):
    if not condition:
        raise CheckFailed(message)


def zeros(r, c):
    return [[Fraction(0)] * c for _ in range(r)]


def identity(n):
    m = zeros(n, n)
    for i in range(n):
        m[i][i] = Fraction(1)
    return m


def mat_add(a, b):
    return [[x + y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def mat_sub(a, b):
    return [[x - y for x, y in zip(ra, rb)] for ra, rb in zip(a, b)]


def mat_scale(c, a):
    return [[c * x for x in row] for row in a]


def mat_mul(a, b):
    n, k, m = len(a), len(b), len(b[0])
    out = zeros(n, m)
    for i in range(n):
        for t in range(k):
            ait = a[i][t]
            if ait:
                bt = b[t]
                oi = out[i]
                for j in range(m):
                    oi[j] += ait * bt[j]
    return out


def det(a):
    """Exact determinant by Gaussian elimination over Q."""
    m = [list(map(Fraction, row)) for row in a]
    n = len(m)
    sign = 1
    result = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if m[r][col] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            sign = -sign
        p = m[col][col]
        result *= p
        for r in range(col + 1, n):
            f = m[r][col] / p
            if f:
                mr, mc = m[r], m[col]
                for c in range(col, n):
                    mr[c] -= f * mc[c]
    return sign * result


def charpoly(a):
    """Coefficients [1, c1, ..., cN] of det(x I - A) = x^N + c1 x^(N-1) + ... (Faddeev-LeVerrier)."""
    n = len(a)
    coeffs = [Fraction(1)]
    m = zeros(n, n)
    eye = identity(n)
    for k in range(1, n + 1):
        m = mat_add(mat_mul(a, m), mat_scale(coeffs[-1], eye))
        am = mat_mul(a, m)
        tr = sum(am[i][i] for i in range(n))
        coeffs.append(-tr / k)
    return coeffs


def poly_mul(p, q):
    """Multiply polynomials given as coefficient lists, highest degree first."""
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return out


def laplacian(w):
    """Out-degree Laplacian L(W) = diag(W 1) - W of a zero-diagonal matrix W."""
    n = len(w)
    lap = zeros(n, n)
    for i in range(n):
        for j in range(n):
            if i != j:
                lap[i][j] = -Fraction(w[i][j])
                lap[i][i] += Fraction(w[i][j])
    return lap


def quotient(lap, elim):
    """Matrix of the operator induced by L on C^n / span(1) in the basis {[e_i] : i != elim}."""
    keep = [i for i in range(len(lap)) if i != elim]
    return [[lap[i][j] - lap[elim][j] for j in keep] for i in keep]


def additive_compound(m, k):
    """k-th additive compound M^[k] on the basis e_I, I a k-subset in lexicographic order."""
    n = len(m)
    subsets = list(combinations(range(n), k))
    index = {s: i for i, s in enumerate(subsets)}
    out = zeros(len(subsets), len(subsets))
    for col, jset in enumerate(subsets):
        for pos_j, j in enumerate(jset):
            rest = jset[:pos_j] + jset[pos_j + 1:]
            for i in range(n):
                entry = m[i][j]
                if entry == 0:
                    continue
                if i == j:
                    out[col][col] += entry
                    continue
                if i in rest:
                    continue
                iset = tuple(sorted(rest + (i,)))
                pos_i = iset.index(i)
                sign = -1 if (pos_i + pos_j) % 2 else 1
                out[index[iset]][col] += sign * entry
    return out


def column_shift(tau):
    """C(tau): zero-diagonal matrix with C_uv = tau_v for u != v."""
    n = len(tau)
    return [[Fraction(0) if u == v else Fraction(tau[v]) for v in range(n)] for u in range(n)]


def top_k_sum(values, k):
    return sum(sorted(values, reverse=True)[:k])


def in_column_topk(a, v, k):
    """S_k^in(v; A): sum of the k largest off-diagonal entries of column v."""
    col = [Fraction(a[u][v]) for u in range(len(a)) if u != v]
    return top_k_sum(col, k)


def c0(a, b, k, elim):
    """c_0^{(k)}(a, b) = det(s(a) I - L~(a - b)^[k]) for weight matrices a, b >= 0."""
    n = len(a)
    w = [[Fraction(a[i][j]) - Fraction(b[i][j]) for j in range(n)] for i in range(n)]
    s = sum(Fraction(a[i][j]) for i in range(n) for j in range(n) if i != j)
    comp = additive_compound(quotient(laplacian(w), elim), k)
    return det(mat_sub(mat_scale(s, identity(len(comp))), comp))


def arc_idempotents(n, k, elim):
    """Pi_e = L~(E_e)^[k] and Q_e = I - Pi_e for every arc e = (u, v) of K_n."""
    pis, qs = {}, {}
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            e = [[0] * n for _ in range(n)]
            e[u][v] = 1
            p = additive_compound(quotient(laplacian(e), elim), k)
            pis[(u, v)] = p
            qs[(u, v)] = mat_sub(identity(len(p)), p)
    return pis, qs


def strongly_connected(adj):
    n = len(adj)

    def reach(start, forward):
        seen = {start}
        stack = [start]
        while stack:
            x = stack.pop()
            for y in range(n):
                edge = adj[x][y] if forward else adj[y][x]
                if edge and y not in seen:
                    seen.add(y)
                    stack.append(y)
        return seen

    return len(reach(0, True)) == n and len(reach(0, False)) == n
