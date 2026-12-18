#!/usr/bin/env python3
"""Exact cross-checks of the c_0 certificate engines (Python standard library only; writes no files).

Usage:  python3 cross_check_slices.py /path/to/c0_engine_newton

Part A (exact rational, n = 6). On 12 fixed-seed weighted instances (dense with overlapping
  supports of a and b, sparse, a reducible case with a sink and a source, and non-integer rational
  weights) it checks that
    det(s I - L~(W)^[2]) computed in the vertex-5 quotient basis, in the vertex-0 quotient basis, and
    as det(sum_e a_e Q_e + b_e Pi_e) (idempotent cone form) all coincide and are >= 0;
    every coefficient of the polynomial delta -> det((s + delta) I - L~(W)^[2]) is >= 0;
    delta-absorption (Lemma 7.1(a)) holds for two arcs, compared at 11 distinct values of delta
    (both sides are polynomials of degree <= 10 in delta, so agreement at 11 points is equality).

Part B (direct slices, n = 5 and n = 6). For eleven fixed arc subsets U with 3 to 5 arcs it expands
  c_0 restricted to U directly as a polynomial in Z[a_e, b_e : e in U] from the cone form in the vertex-0
  quotient basis (no change of variables, no orbit symmetry, no Newton identities) and compares every
  full-support coefficient with the output of `c0_engine_newton --slice` (which uses the vertex-(n-1)
  basis).  Every monomial listed by the engine must have full support on U, appear once, and have degree
  N; together with the count check this means the engine lists exactly the full-support monomials.
"""

import os
import random
import subprocess
import sys
import time
from fractions import Fraction as F

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from exact_linear_algebra import (  # noqa: E402
    CheckFailed, additive_compound, arc_idempotents, charpoly, det, identity, laplacian, mat_add,
    mat_scale, mat_sub, quotient, require, zeros,
)


def part_a():
    t0 = time.perf_counter()
    n, k, dim = 6, 2, 10
    arcs = [(u, v) for u in range(n) for v in range(n) if u != v]
    pis5, qs5 = arc_idempotents(n, k, n - 1)
    rng = random.Random(20261217)
    kinds = []
    for idx in range(12):
        a = {e: F(0) for e in arcs}
        b = {e: F(0) for e in arcs}
        if idx < 6:
            kind = "dense_overlapping_integer"
            for e in arcs:
                a[e], b[e] = F(rng.randint(0, 7)), F(rng.randint(0, 7))
        elif idx < 10:
            kind = "sparse_integer"
            for e in rng.sample(arcs, rng.randint(5, 10)):
                a[e] = F(rng.randint(1, 9))
            for e in rng.sample(arcs, rng.randint(5, 10)):
                b[e] = F(rng.randint(1, 9))
        elif idx == 10:
            kind = "reducible_sink_and_source"
            for (u, v) in arcs:
                if u != 5 and v != 0:
                    a[(u, v)], b[(u, v)] = F(rng.randint(0, 4)), F(rng.randint(0, 4))
        else:
            kind = "non_integer_rational"
            for e in arcs:
                a[e] = F(rng.randint(0, 5), rng.choice((1, 2, 3)))
                b[e] = F(rng.randint(0, 5), rng.choice((1, 2, 5)))
        kinds.append(kind)
        w = [[F(0)] * n for _ in range(n)]
        for (u, v) in arcs:
            w[u][v] = a[(u, v)] - b[(u, v)]
        s = sum(a.values())
        lap = laplacian(w)
        c5 = additive_compound(quotient(lap, n - 1), k)
        c0b = additive_compound(quotient(lap, 0), k)
        cone = zeros(dim, dim)
        for e in arcs:
            if a[e]:
                cone = mat_add(cone, mat_scale(a[e], qs5[e]))
            if b[e]:
                cone = mat_add(cone, mat_scale(b[e], pis5[e]))
        x5 = mat_sub(mat_scale(s, identity(dim)), c5)
        d5, d0, dc = det(x5), det(mat_sub(mat_scale(s, identity(dim)), c0b)), det(cone)
        require(d5 == d0 == dc, f"case {idx}: basis/cone mismatch {d5} {d0} {dc}")
        require(d5 >= 0, f"case {idx}: negative value of c_0")
        # det(delta I + X) = sum_j e_j(X) delta^(N-j), e_j = (-1)^j c_j with charpoly(X) = sum c_j x^(N-j)
        cp = charpoly(x5)
        ej = [(-1) ** j * c for j, c in enumerate(cp)]
        require(all(x >= 0 for x in ej), f"case {idx}: negative delta-coefficient {ej}")
        for e in [(0, 1), (5, 2)]:
            for delta in range(1, 12):
                lhs = det(mat_sub(mat_scale(s + delta, identity(dim)), c5))
                rhs = det(mat_add(cone, mat_scale(F(delta), mat_add(qs5[e], pis5[e]))))
                require(lhs == rhs, f"case {idx}: delta-absorption fails at arc {e}, delta {delta}")
    return len(kinds), time.perf_counter() - t0


def sparse_det(mpoly, nvars):
    """Determinant of a matrix of linear forms over Z[x_0..x_{nvars-1}] by row expansion over
    column subsets. Entries are dicts {variable index: integer coefficient}."""
    dim = len(mpoly)
    dp = {0: {(0,) * nvars: 1}}
    for r in range(dim):
        new = {}
        nz = [(c, mpoly[r][c]) for c in range(dim) if mpoly[r][c]]
        for mask, poly in dp.items():
            for c, form in nz:
                bit = 1 << c
                if mask & bit:
                    continue
                sign = -1 if bin(mask >> (c + 1)).count("1") % 2 else 1
                dst = new.setdefault(mask | bit, {})
                for var, coef in form.items():
                    vc = sign * coef
                    for exps, val in poly.items():
                        key = exps[:var] + (exps[var] + 1,) + exps[var + 1:]
                        nv = dst.get(key, 0) + val * vc
                        if nv:
                            dst[key] = nv
                        else:
                            dst.pop(key, None)
        dp = {m: p for m, p in new.items() if p}
    return dp.get((1 << dim) - 1, {})


def full_support_count(q, dim):
    """Number of (alpha, beta) in Z_{>=0}^{2q} with alpha_i + beta_i >= 1 for all i and total degree dim:
    the coefficient of x^dim in (sum_{d >= 1} (d + 1) x^d)^q."""
    poly = [1] + [0] * dim
    for _ in range(q):
        nxt = [0] * (dim + 1)
        for deg, val in enumerate(poly):
            if val:
                for d in range(1, dim - deg + 1):
                    nxt[deg + d] += val * (d + 1)
        poly = nxt
    return poly[dim]


SLICES = {
    6: [
        ("directed 3-cycle 0-1-2", [(0, 1), (1, 2), (2, 0)]),
        ("path 0->4->5->3 through the eliminated vertex", [(0, 4), (4, 5), (5, 3)]),
        ("out-star from vertex 5", [(5, 0), (5, 1), (5, 2), (5, 3)]),
        ("directed 4-cycle 0->5->1->2->0", [(0, 5), (5, 1), (1, 2), (2, 0)]),
        ("2-cycle 0<->1 plus path 1->2->3", [(0, 1), (1, 0), (1, 2), (2, 3)]),
        ("directed 4-cycle 0-1-2-3 plus chord 0->2", [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]),
        ("in-star to 0 plus 2-cycle 3<->4", [(1, 0), (2, 0), (3, 0), (3, 4), (4, 3)]),
    ],
    5: [
        ("directed 3-cycle 0-1-2", [(0, 1), (1, 2), (2, 0)]),
        ("directed 4-cycle 0->4->1->2->0", [(0, 4), (4, 1), (1, 2), (2, 0)]),
        ("2-cycle 0<->1 plus out-star from 4", [(0, 1), (1, 0), (4, 2), (4, 3)]),
        ("transitive tournament on 0,1,2 plus 2->3", [(0, 1), (0, 2), (1, 2), (2, 3)]),
    ],
}


def part_b(engine):
    t0 = time.perf_counter()
    checked = nonzero = 0
    for n, slices in SLICES.items():
        pis0, qs0 = arc_idempotents(n, 2, 0)
        dim = (n - 1) * (n - 2) // 2
        for name, arc_list in slices:
            arcs = sorted(arc_list)
            q = len(arcs)
            mpoly = [[{} for _ in range(dim)] for _ in range(dim)]
            for i, e in enumerate(arcs):
                for r in range(dim):
                    for c in range(dim):
                        if qs0[e][r][c]:
                            mpoly[r][c][i] = mpoly[r][c].get(i, 0) + int(qs0[e][r][c])
                        if pis0[e][r][c]:
                            mpoly[r][c][q + i] = mpoly[r][c].get(q + i, 0) + int(pis0[e][r][c])
            direct = sparse_det(mpoly, 2 * q)
            spec = ",".join(f"{u}:{v}" for (u, v) in arcs)
            proc = subprocess.run([engine, "--n", str(n), "--slice", spec], capture_output=True, text=True,
                                  env={**os.environ, "CUDA_VISIBLE_DEVICES": ""})
            require(proc.returncode == 0, f"engine --slice failed on {name}: {proc.stderr.strip()}")
            lines = [ln.split() for ln in proc.stdout.splitlines() if ln.strip()]
            require(lines and lines[0][0] == "ARCS", f"bad engine header on {name}")
            require(lines[0][1:] == [f"{u}:{v}" for (u, v) in arcs], f"arc order mismatch on {name}")
            engine_coeffs = {}
            for parts in lines[1:]:
                require(len(parts) == 3, f"malformed engine line on {name}: {parts}")
                key = tuple(int(x) for x in parts[0].split(",")) + tuple(int(x) for x in parts[1].split(","))
                require(key not in engine_coeffs, f"duplicate monomial on {name}")
                engine_coeffs[key] = int(parts[2])
            full_support = {key: val for key, val in direct.items()
                            if all(key[i] + key[q + i] >= 1 for i in range(q))}
            # the engine lists every full-support monomial of degree dim exactly once (zeros included)
            require(len(engine_coeffs) == full_support_count(q, dim),
                    f"engine listed {len(engine_coeffs)} monomials on {name}, expected {full_support_count(q, dim)}")
            for key, val in engine_coeffs.items():
                require(sum(key) == dim, f"wrong degree on {name}")
                require(len(key) == 2 * q and min(key) >= 0 and all(key[i] + key[q + i] >= 1 for i in range(q)),
                        f"engine listed a monomial without full support on {name}: {key}")
                require(val == full_support.get(key, 0), f"coefficient mismatch on {name} at {key}")
                require(val >= 0, f"negative coefficient on {name}")
            for key, val in full_support.items():
                require(engine_coeffs.get(key) == val, f"engine missed monomial {key} on {name}")
            checked += len(engine_coeffs)
            nonzero += sum(1 for v in engine_coeffs.values() if v)
    return sum(len(v) for v in SLICES.values()), checked, nonzero, time.perf_counter() - t0


def main():
    if len(sys.argv) != 2 or not os.path.isfile(sys.argv[1]):
        print("usage: cross_check_slices.py /path/to/c0_engine_newton", file=sys.stderr)
        return 2
    print("=== Exact rational and direct-slice cross-checks (standard library only) ===")
    try:
        cases, ta = part_a()
        print(f"  [A] n = 6: {cases} exact instances: vertex-5 basis = vertex-0 basis = cone form, value >= 0, "
              f"all delta-coefficients >= 0, delta-absorption at 2 arcs x 11 points: PASS ({ta:.1f}s)")
        slices, checked, nonzero, tb = part_b(sys.argv[1])
        print(f"  [B] {slices} slices (n = 5 and n = 6): {checked} full-support coefficients ({nonzero} nonzero), "
              f"direct vertex-0 expansion = Engine II --slice output, 0 mismatches, 0 negative: PASS ({tb:.1f}s)")
    except CheckFailed as exc:
        print(f"CHECK FAILED: {exc}", file=sys.stderr)
        return 1
    print("ALL CROSS-CHECKS PASSED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
