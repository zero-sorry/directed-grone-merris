#!/usr/bin/env python3
"""Exact (rational) convex-hull geometry and the hull dual frame of PAPER.md, Section 4.

Python standard library only; every quantity is a fractions.Fraction (no floating point).

Conventions (PAPER.md, Sections 2 and 4)
----------------------------------------
A configuration is a list P of n points p_u in Q^k (tuples of Fractions) whose affine hull
is Q^k; equivalently the n x k matrix Phi with rows p_u satisfies rank [Phi 1] = k + 1.
Points are column vectors in the paper; here they are plain tuples.

A boundary dissection of K = conv(P) is a list of (k-1)-simplices, each given by a k-tuple of
DISTINCT point indices, that tile the boundary of K (disjoint relative interiors).  The
standard hull frame of the paper uses only extreme points of K, one fixed representative
index per extreme point.  For each boundary simplex D the vector n~_D returned below is the
outward normal of the facet containing D, scaled so that |n~_D| = (k-1)! * vol_{k-1}(D).
For k = 1 the boundary simplices are the two endpoints, with n~ = +1 and -1.

The hull frame (PAPER.md, (4.3)) is
    beta_u      = (1 / (k! Vol K)) * sum_{D containing u} n~_D
                = (1 / (k Vol K))  * sum_{D containing u} |D| n_D,
    Theta[u][v] = <beta_u, p_u - p_v>.

Functions
---------
det, rank, solve       exact linear algebra
facets, triangulate    brute-force facet enumeration and a pulling triangulation that uses
                       only vertices of each facet (the representative of a repeated point is
                       its least index)
boundary_simplices     standard vertex-only boundary dissection of conv(P)
hull_frame             (k! Vol K, beta, Theta, dissection) for the standard dissection
frame_from_dissection  the same for a user-supplied dissection (used for the remarks of
                       Section 4: non-uniqueness, non-vertex supports, repeated points)
laplacian, top_k, bottom_k, sigma_bound, brouwer_bound, pair_sum
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import comb


# ----------------------------------------------------------------------------- linear algebra
def det(M):
    """Exact determinant of a square matrix of Fractions (Gaussian elimination)."""
    n = len(M)
    if n == 0:
        return Fr(1)
    A = [[Fr(x) for x in r] for r in M]
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        inv = 1 / A[c][c]
        for r in range(c + 1, n):
            if A[r][c] != 0:
                f = A[r][c] * inv
                Ar, Ac = A[r], A[c]
                for j in range(c, n):
                    Ar[j] -= f * Ac[j]
    return d


def rank(M):
    A = [[Fr(x) for x in r] for r in M]
    if not A:
        return 0
    rows, cols = len(A), len(A[0])
    rk = 0
    for c in range(cols):
        p = next((r for r in range(rk, rows) if A[r][c] != 0), None)
        if p is None:
            continue
        A[rk], A[p] = A[p], A[rk]
        inv = 1 / A[rk][c]
        for r in range(rk + 1, rows):
            if A[r][c] != 0:
                f = A[r][c] * inv
                for j in range(c, cols):
                    A[r][j] -= f * A[rk][j]
        rk += 1
        if rk == rows:
            break
    return rk


def solve(Amat, b):
    """Solve the square system A x = b exactly; A must be invertible."""
    n = len(Amat)
    A = [[Fr(x) for x in Amat[i]] + [Fr(b[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        inv = 1 / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[i][n] for i in range(n)]


def matmul(A, B):
    return [[sum(A[i][t] * B[t][j] for t in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def inverse(A):
    n = len(A)
    cols = [solve(A, [Fr(1) if i == j else Fr(0) for i in range(n)]) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(vectors, dim):
    """Generalised cross product of dim-1 vectors in Q^dim (cofactor expansion).
    Orthogonal to all of them; Euclidean length = (dim-1)-volume of their parallelotope."""
    if dim == 1:
        return (Fr(1),)
    out = []
    for i in range(dim):
        minor = [[v[j] for j in range(dim) if j != i] for v in vectors]
        out.append((-1) ** i * det(minor))
    return tuple(out)


def spans(P):
    """rank [Phi 1] = k + 1, i.e. the points affinely span Q^k."""
    k = len(P[0])
    return rank([list(p) + [Fr(1)] for p in P]) == k + 1


# ----------------------------------------------------------------------------- hull geometry
def facets(points, idx, dim):
    """Facets of conv{points[i] : i in idx} (full-dimensional in Q^dim).
    Returns (normal, offset, on): normal.x <= offset on the hull, `on` = indices on the facet."""
    seen = {}
    if dim == 1:
        vals = [points[i][0] for i in idx]
        lo, hi = min(vals), max(vals)
        return [((Fr(1),), hi, tuple(i for i in idx if points[i][0] == hi)),
                ((Fr(-1),), -lo, tuple(i for i in idx if points[i][0] == lo))]
    for sub_idx in combinations(idx, dim):
        p0 = points[sub_idx[0]]
        nrm = cross([sub(points[i], p0) for i in sub_idx[1:]], dim)
        if all(x == 0 for x in nrm):
            continue
        off = dot(nrm, p0)
        side = [dot(nrm, points[i]) - off for i in idx]
        if all(s <= 0 for s in side):
            pass
        elif all(s >= 0 for s in side):
            nrm = tuple(-x for x in nrm)
            off = -off
            side = [-s for s in side]
        else:
            continue
        on = tuple(i for i, s in zip(idx, side) if s == 0)
        key = frozenset(on)
        if key not in seen:
            seen[key] = (nrm, off, on)
    return list(seen.values())


def triangulate(points, idx, dim):
    """Pulling triangulation of conv{points[i] : i in idx} (full-dimensional in Q^dim) into
    dim-simplices whose vertices are vertices of the polytope (one index per vertex: the least)."""
    if dim == 0:
        return [(min(idx),)]
    if dim == 1:
        lo = min(idx, key=lambda i: (points[i][0], i))
        hi = max(idx, key=lambda i: (points[i][0], -i))
        return [(lo, hi)]
    apex = min(idx, key=lambda i: (points[i], i))          # lexicographically least point: a vertex
    out = []
    for nrm, off, on in facets(points, idx, dim):
        if dot(nrm, points[apex]) == off:
            continue
        drop = next(j for j in range(dim) if nrm[j] != 0)
        proj = {i: tuple(points[i][j] for j in range(dim) if j != drop) for i in on}
        for simp in triangulate(proj, list(on), dim - 1):
            out.append(simp + (apex,))
    return out


def boundary_simplices(points):
    """Standard vertex-only boundary dissection: list of (index k-tuple, outward n~)."""
    n, k = len(points), len(points[0])
    out = []
    for nrm, off, on in facets(points, list(range(n)), k):
        if k == 1:
            out.append(((min(on),), nrm))
            continue
        drop = next(j for j in range(k) if nrm[j] != 0)
        proj = {i: tuple(points[i][j] for j in range(k) if j != drop) for i in on}
        for simp in triangulate(proj, list(on), k - 1):
            nt = cross([sub(points[i], points[simp[0]]) for i in simp[1:]], k)
            if dot(nt, nrm) < 0:
                nt = tuple(-x for x in nt)
            assert dot(nt, nrm) > 0
            out.append((simp, nt))
    return out


def _frame(points, bs):
    n, k = len(points), len(points[0])
    z0 = points[0]
    kfv = sum(dot(nt, sub(points[s[0]], z0)) for s, nt in bs)      # k! Vol K (pyramid formula)
    assert kfv > 0, "configuration does not span Q^k"
    beta = [[Fr(0)] * k for _ in range(n)]
    for s, nt in bs:
        assert len(set(s)) == len(s) == k, "boundary simplex labels must be k distinct indices"
        for u in s:
            for j in range(k):
                beta[u][j] += nt[j]
    beta = [tuple(x / kfv for x in b) for b in beta]
    theta = [[dot(beta[u], sub(points[u], points[v])) for v in range(n)] for u in range(n)]
    return kfv, beta, theta, bs


def hull_frame(points):
    """(k! Vol K, beta, Theta, dissection) for the standard vertex-only dissection."""
    return _frame(points, boundary_simplices(points))


def frame_from_dissection(points, simplices):
    """Hull frame for a supplied boundary dissection (list of index k-tuples).

    Normals are oriented away from the centroid of all points (an interior point of K).
    The function checks that every simplex lies in a supporting hyperplane of K and that
    the pyramid volumes over the simplices from the centroid add up to k! Vol K computed
    from the standard dissection; it does not otherwise certify the tiling."""
    n, k = len(points), len(points[0])
    c = tuple(sum(p[j] for p in points) / n for j in range(k))
    bs = []
    for s in simplices:
        nt = cross([sub(points[i], points[s[0]]) for i in s[1:]], k)
        h = dot(nt, sub(points[s[0]], c))
        assert h != 0
        if h < 0:
            nt = tuple(-x for x in nt)
        assert all(dot(nt, sub(points[w], points[s[0]])) <= 0 for w in range(n)), "not on a supporting hyperplane"
        bs.append((tuple(s), nt))
    ref = hull_frame(points)[0]
    tot = sum(dot(nt, sub(points[s[0]], c)) for s, nt in bs)
    assert tot == ref, "supplied simplices do not have the volume of a boundary dissection"
    return _frame(points, bs)


# ----------------------------------------------------------------------------- graph quantities
def laplacian(W):
    n = len(W)
    return [[(sum(W[u][x] for x in range(n) if x != u) if u == v else -W[u][v]) for v in range(n)]
            for u in range(n)]


def top_k(vals, k):
    """T_k: sum of the k largest entries (0 for k = 0)."""
    return sum(sorted(vals, reverse=True)[:k]) if k > 0 else Fr(0)


def bottom_k(vals, k):
    """B_k: sum of the k smallest entries."""
    return sum(sorted(vals)[:k]) if k > 0 else Fr(0)


def column(W, v):
    return [Fr(W[u][v]) for u in range(len(W)) if u != v]


def sigma_bound(W, k):
    """Sigma_k(W) = sum_v T_k((W_uv)_{u != v}): the right-hand side of Theorem B."""
    return sum(top_k(column(W, v), k) for v in range(len(W)))


def brouwer_bound(W, k):
    """Right-hand side of Theorem D: sum_{u<v} max(W_uv, W_vu, 0) + T_q(min(W_uv^+, W_vu^+)),
    q = C(k+1, 2)."""
    n = len(W)
    mx = Fr(0)
    mins = []
    for u in range(n):
        for v in range(u + 1, n):
            a, b = Fr(W[u][v]), Fr(W[v][u])
            mx += max(a, b, Fr(0))
            mins.append(min(max(a, Fr(0)), max(b, Fr(0))))
    return mx + top_k(mins, comb(k + 1, 2))


def s_plus(W):
    return sum(max(Fr(W[u][v]), Fr(0)) for u in range(len(W)) for v in range(len(W)) if u != v)


def t_minus(W):
    return sum(max(-Fr(W[u][v]), Fr(0)) for u in range(len(W)) for v in range(len(W)) if u != v)


def pair_sum(theta):
    n = len(theta)
    return sum(theta[u][v] * theta[v][u] for u in range(n) for v in range(u + 1, n))


if __name__ == "__main__":
    # self-test: unit square with its centre, k = 2
    P = [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(1), Fr(1)), (Fr(0), Fr(1)), (Fr(1, 2), Fr(1, 2))]
    kfv, beta, theta, bs = hull_frame(P)
    assert kfv == 2 and len(bs) == 4
    assert all(sum(theta[u][v] for u in range(5)) == 2 for v in range(5))
    assert pair_sum(theta) == 3
    print("hull_frame_exact self-test ok")
