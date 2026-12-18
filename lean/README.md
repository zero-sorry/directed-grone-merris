# Lean 4 formalization: directed Grone–Merris and directed Brouwer via the convex-hull dual frame

This folder is a standalone Lean 4 package that machine-checks the algebraic and combinatorial core of Part I of [`../PAPER.md`](../PAPER.md). The section "What is verified in Lean" says exactly which statements are covered, and "What is not verified in Lean" says which are not.

- **Toolchain:** `leanprover/lean4:v4.37.0` (stable release), Mathlib tag `v4.37.0` (pinned in `lake-manifest.json`).
- **Hygiene:** `0 sorry`, `0 admit`, no custom axioms, no `native_decide`, no `unsafe`, no `set_option`, no `nolint`, no bare `import Mathlib`. Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. Every declaration has at most 200 code lines.
- **Size:** 10 files, 2,659 lines (1,900 code lines), 139 theorems and 49 definitions or structures in the source. The kernel-level axiom audit inspects 277 declarations, including generated auxiliary declarations.

## Build and check

```bash
cd lean
lake exe cache get        # download the Mathlib build cache for v4.37.0
bash scripts/gate.sh      # four stages; prints GATE: PASS on success
```

`scripts/gate.sh` exits with status `0` only if all four stages pass:

1. **Source hygiene and style** (`scripts/style_check.py`, Python standard library only). It rejects the forbidden constructs listed above, more than 200 code lines in any declaration, and more than 10,000 code lines in any file.
2. **Build** with `lake build --wfail`: every module compiles, and any warning fails the build.
3. **Axiom audit** (`scripts/AxiomAudit.lean`). Every theorem, definition, axiom and opaque declaration of the library, private ones included, may depend only on the three standard axioms. `sorryAx` and the axioms behind `native_decide` count as violations. The audit fails if it inspects no declaration.
4. **Fresh-kernel replay** with `leanchecker`, which re-checks every compiled module in a separate kernel process.

Measured runs are recorded in [`../verification_receipts.md`](../verification_receipts.md).

## Two layers

The written argument has two halves, and the formalization follows them.

**Layer 1 (combinatorial).** Every inequality is proved from the axioms of a certificate, for every `n`, every `k` and every real (signed) `W`. A certificate is a matrix `Θ ∈ [0,1]^{n×n}` with zero diagonal and column sums `k`, and for Theorem D also with pair sum `∑_{u<v} Θ_uv Θ_vu` equal to, or at most, `k(k+1)/2`. The link to the spectrum is one explicit hypothesis, the trace representation `S = ∑_{u,v} W_uv Θ_uv` (Lemma 1(a)).

**Layer 2 (linear algebra and geometry).** It builds the certificate.

- Lemma 1(a)–(d), including the full characteristic polynomial, is proved for every dual frame.
- Theorem A, the existence of a dual frame `B` whose associated matrix `Θ` (with `Θ_uv = ∑_i B_ui (Φ_ui - Φ_vi)`) has entries in `[0,1]` and satisfies the pyramid-volume formula, is proved from an explicit algebraic structure, `SimplicialHullTriangulation`. Its three fields are the identities that the paper derives from the divergence theorem. Pyramid volumes are written as `(k+1)×(k+1)` determinants, so no measure theory is used.
- The structure itself is **constructed in Lean** for every configuration with `k = 1`, for every configuration whose convex hull is a single `k`-simplex spanned by `k + 1` of its points (every `k`), and for every convex-polygon configuration with `k = 2` given its counter-clockwise hull cycle.

## Module map

| File | Content |
|---|---|
| `DirectedGroneMerris.lean` | Root module; imports everything. |
| `DirectedGroneMerris/TopK.lean` | `topKOn s k c`, the sum `T_k` of the `k` largest values. Inequality (2.3) (`topK_weighted_bound`, lower bound `botK_weighted_bound`, nonnegative variant `topK_weighted_bound_le`) and auxiliary bounds. |
| `DirectedGroneMerris/Certificate.lean` | Unordered pairs `pairs n` and the pair/diagonal split. Structures `ColumnCertificate`, `HullFrameCertificate`, `FractionalCliqueCertificate`. Compiled witnesses `witness_3_1`, `witness_4_2` (the matrix of Example 5.3), `simplexCertificate k` (`J - I` on `k + 1` points, every `k`) and `zeroCertificate`. |
| `DirectedGroneMerris/GroneMerris.lean` | Theorem B from a certificate (upper and lower bounds). Grone–Merris–Bai for simple graphs in conjugate-degree form. Algebraic core of (3.3) and of Corollary B′(4), including the bordering identity `-L(W̃) = [[M, -M1],[0,0]]` entrywise. |
| `DirectedGroneMerris/Brouwer.lean` | Inequality (6.2) (`bilinear_unit_box_bound`). Theorem D for hull-frame and fractional-clique certificates. Brouwer's inequality by the three-line argument of Corollary D′(1), and the form `e + min(e, C(k+1,2))`. Bahmani's Conjecture 4.5 (Corollary D′(3)) by both proofs of the paper. Theorem C in the split case. |
| `DirectedGroneMerris/DualFrame.lean` | Lemma 1(a) `trace_identity`; 1(b) `frameTheta_diag`, `frameTheta_col_sum`; 1(c) `frameTheta_trace_sq`, `frameTheta_pair_sum`, `frameTheta_charpoly`; 1(d) `nested_cross_trace`. Split certificates from nested frames. |
| `DirectedGroneMerris/HullFrameExistence.lean` | Pyramid determinants `pyrDet` (affine in the apex, zero at the vertices). `SimplicialHullTriangulation`, `hull_frame_theorem_A`, `hullCertificate`, end-to-end Theorems B and D. The case `k = 1` (`intervalTriangulation`). Concrete `k = 2` cases: Example 5.3 and the unit square. |
| `DirectedGroneMerris/HullFrameSimplex.lean` | Theorem A for configurations whose convex hull is a single `k`-simplex (every dimension `k`; not general simplicial polytopes), by Cramer's rule (`simplexTriangulation`); end-to-end Theorems B and D; `Θ = J - I` on the simplex vertices (Remark 4.3). |
| `DirectedGroneMerris/HullFramePolygon.lean` | Theorem A for every convex-polygon hull (`k = 2`) given its counter-clockwise hull cycle; end-to-end Theorems B and D; the unit square as an instance. |
| `DirectedGroneMerris/WorkedExample.lean` | Example 5.3 end to end: explicit `M = [[3,-1],[1,2]]` and `γ = (-4/3, -1/3)` with `L(A)Φ = ΦM + 1γ`, and `tr M = 5 = Σ_2(A)` (equality in (1)). |

## Claim-to-declaration map

Numbers refer to [`../PAPER.md`](../PAPER.md).

| Statement in the paper | Lean declaration(s) | Scope in Lean |
|---|---|---|
| (2.3) | `topK_weighted_bound`, `botK_weighted_bound`, `topK_weighted_bound_le` | All finite index sets, all real `c`, `0 ≤ θ ≤ 1`, `∑θ = k` (or `∑θ ≤ k` when `c ≥ 0` and `k ≤ |s|`). |
| Lemma 1(a) | `DualFrame.trace_identity` | Every dual frame, every real `W`, `M`, `γ` with `L(W)Φ = ΦM + 1γ`. |
| Lemma 1(b) | `frameTheta_diag`, `DualFrame.frameTheta_col_sum` | Every dual frame. |
| Lemma 1(c) | `DualFrame.frameTheta_trace_sq`, `frameTheta_pair_sum`, `frameTheta_charpoly`, `succ_le` | Every dual frame. Characteristic polynomial exactly `X^{n-k-1}(X-k)(X+1)^k`; `k + 1 ≤ n`. |
| Lemma 1(d) | `nested_cross_trace` | Columns of `Φ'` in `span(Φ) + span(1)`. |
| Theorem A | `SimplicialHullTriangulation.hull_frame_theorem_A`, `hullCertificate` | Every configuration that carries a `SimplicialHullTriangulation` (see the boundary below). |
| Theorem A, `k = 1` (Remark 4.4) | `intervalTriangulation`, `directed_grone_merris_k_one`, `directed_grone_merris_lower_k_one`, `directed_brouwer_k_one` | Every real `W` and every nonconstant real `φ` with `L(W)φ = μφ + γ1`. No further hypothesis. |
| Theorem A, configurations whose convex hull is a simplex | `simplexTriangulation`, `simplex_hull_certificate`, `directed_grone_merris_of_simplex_hull`, `directed_brouwer_of_simplex_hull`, `simplexTriangulation_theta_vertices` | Every `k`: `k + 1` affinely independent configuration points whose single `k`-simplex convex hull contains all points (not general simplicial polytopes). |
| Theorem A, convex polygons | `convexPolygonTriangulation`, `directed_grone_merris_of_convex_polygon`, `directed_brouwer_of_convex_polygon` | `k = 2`, given an injective counter-clockwise hull cycle with every point weakly left of every edge and positive area. |
| Theorem B | `directed_grone_merris_from_hull_frame`, `directed_grone_merris_lower_from_hull_frame`, `directed_grone_merris_of_column`, and the end-to-end forms `directed_grone_merris_of_triangulation`, `_of_simplex_hull`, `_of_convex_polygon`, `_k_one` | All `n`, `k`, real `W`, given the trace representation (Layer 1), or given the invariant-subspace equation and a triangulation (end to end). |
| Theorem C, closed case | `HullFrameCertificate` with `DualFrame.toCertificate` | Every dual frame `B` whose associated matrix `Θ` (`Θ_uv = ∑_i B_ui (Φ_ui - Φ_vi)`) has entries in `[0,1]` gives the certificate (i)–(iii). |
| Theorem C, split case and `Θ⁻ := 0` at `k = 1` | `nested_split_pair_bound`, `split_certificate_of_nested_frames`, `splitCertificate`, `nested_split_k_one`, `split_trace_average`, `directed_grone_merris_split_case`, `directed_brouwer_split_case` | Pair sum `C(k+1,2) - 1/4` (and `3/4` at `k = 1`) from Lemma 1(d). |
| Theorem D and (6.2) | `bilinear_unit_box_bound`, `directed_brouwer_from_hull_frame`, `directed_brouwer_of_fractional`, `directed_brouwer_of_box`, `directed_brouwer_of_triangulation` | All `n`, `k`, real `W`. |
| Corollary B′(1), core of (3.3) | `abs_real_part_bound_from_certificates` | `⟨W,Θ⁺⟩ + ⟨-W,Θ⁻⟩ ≤ ∑_{u≠v}|W_uv|` for `[0,1]`-valued zero-diagonal `Θ^±`. |
| Corollary B′(3), Grone–Merris–Bai | `grone_merris_bai_from_hull_frame` | Every simple graph on `Fin n`; conclusion `S ≤ ∑_{j<k} #{v : d_v > j}`. |
| Corollary B′(4), core | `bordered_matrix_real_part_bound`, `negLaplacian_bordered_cc`, `negLaplacian_bordered_cl`, `negLaplacian_bordered_l`, `sum_abs_borderedW` | Every real `m×m` matrix `M`. |
| Corollary D′(1), Brouwer | `brouwer_three_line_matrix`, `brouwer_conjecture_three_line_from_hull_frame`, `brouwer_min_form_from_hull_frame` | Every simple graph: `S ≤ e + C(k+1,2)` and `S ≤ e + min(e, C(k+1,2))`. |
| Corollary D′(3), Bahmani's Conjecture 4.5 | `bahmani_signed_conjecture_4_5_direct` (first proof), `bahmani_signed_conjecture_4_5_from_hull_frame` (second proof, scalar shift) | Every real symmetric `W`: `S ≤ T_q(w) + T_{nk-q}(w)`, `q = C(k+1,2)`. |
| Example 5.3 | `witness_4_2`, `triangleCentroidTriangulation`, `triangleCentroid_certificate_eq`, `worked_invariant`, `worked_example_tight`, `worked_example_brouwer` | Exact. |

## What is verified in Lean

1. **Every inequality of Layer 1.** Theorems B, C (split case) and D, and the corollaries listed above, for every `n`, every `k` and every real `W`. The input is a certificate together with the trace representation `S = ⟨W, Θ⟩`, stated as the explicit hypothesis `tr_eq`.
2. **Lemma 1(a)–(d) for every dual frame.** This includes the characteristic polynomial `X^{n-k-1}(X-k)(X+1)^k` (through Sylvester's determinant identity) and `k + 1 ≤ n`. Consequently every dual frame `B` whose associated matrix `Θ` (`Θ_uv = ∑_i B_ui (Φ_ui - Φ_vi)`) has entries in `[0,1]` yields a hull-frame certificate (`DualFrame.toCertificate`), and nested dual frames whose associated matrices `Θ⁻, Θ⁺` have entries in `[0,1]` give the split certificate (`split_certificate_of_nested_frames`).
3. **Theorem A from a `SimplicialHullTriangulation`.** The hull vectors `β_u = V⁻¹ ∑_{Δ∋u}(-∇ pyrDet_Δ)` form a dual frame. The pyramid-volume formula `Θ_uv = V⁻¹ ∑_{Δ∋u} pyrDet_Δ(Φ_v)` holds, and `0 ≤ Θ ≤ 1`. The structure has three algebraic fields:
   - `volume_cancellation`: the signed pyramid volumes over all boundary simplices add up to `V` for every apex;
   - `outward`: every pyramid with apex at a configuration point has nonnegative signed volume;
   - `first_moment`: the first-moment identity, the algebraic form of the second identity in (4.4).
4. **The structure is constructed, with no extra assumption, in three cases.**
   - `k = 1`: every configuration with `min < max`.
   - Every `k`: every configuration whose hull is the simplex spanned by `k + 1` of its points (Cramer's rule).
   - `k = 2`: every configuration presented by a counter-clockwise convex hull cycle, with all points weakly left of every edge and positive area.

   Concrete instances are Example 5.3, whose certificate equals the matrix of the paper entrywise, and the unit square.
5. **End-to-end chain.** In each case of item 4, Theorems B and D hold for every real `W` and every real solution `(Φ, M, γ)` of `L(W)Φ = ΦM + 1γ`, with conclusion `tr M ≤ bound`. Example 5.3 shows that the chain is non-vacuous and tight (`tr M = 5 = Σ_2(A)`).

## What is not verified in Lean

1. **Theorem A for an arbitrary configuration.** Not covered: dimension `k ≥ 3` when the convex hull is not a single `k`-simplex (including non-simplex simplicial polytopes such as the octahedron), and `k = 2` when no hull cycle is supplied. The missing pieces are:
   - convex-hull facet enumeration and a vertex-only triangulation of the facets;
   - for `k = 2`, the planar convex-hull ordering;
   - the derivation of `volume_cancellation` and `first_moment` for such a triangulation (in the paper: the divergence theorem (4.4)).
2. **The spectral link.** None of the following is formalized; the Lean statements take them as explicit hypotheses (`tr_eq`, `hinv`, `nesting`, `hk`).
   - That a real `k`-dimensional invariant subspace of `L̃(W)` is the same as a solution `(Φ, M, γ)` of (4.1) with `rank[Φ 1] = k + 1`.
   - That `tr M` is the sum of the corresponding eigenvalues.
   - Lemma 2 (real invariant flags), which gives the invariant subspace for the top `k` eigenvalues and the nesting `E_{k-1} ⊂ E_{k+1}` in the split case.
   - `S_k = (S_{k-1} + S_{k+1})/2` when `k` is split.
   - For symmetric `W`, that `S` is the sum of the `k` largest Laplacian eigenvalues.

   This is classical real linear algebra, proved in the paper.
3. **Spectral content of Corollary B′(4).** The statement `spec([[M,-M1],[0,0]]) = spec(M) ∪ {0}` is not formalized; the bordering identity is.
4. **Other statements.** Corollaries B′(2), B′(5), B′(6) and D′(5); Remarks 4.1, 4.2, 4.5, 5.1, 5.2, 6.1 and 6.2; Theorem 1 and all of the Part II supplement ([`../SUPPLEMENT_PART_II.md`](../SUPPLEMENT_PART_II.md), Sections 7–12, including Theorems 3, 4 and 8, Proposition 11.4 and Corollary 11.5). Corollaries D′(2) and D′(4) are direct specializations of Theorem D, but they have no separate Lean statement.
5. **Prior work and priority.** The Lean files check the convex-hull route only and make no priority claim. Sections 1.2 and 7.1 of [`../PAPER.md`](../PAPER.md) credit the known results: the symmetric case of Theorem B ([Bai11], [Bah18]), the case `k = 1` ([MH19]), Brouwer's inequality ([KT26]) and Bahmani's Conjectures 4.1 and 4.5 ([KT26] with [Bah18, Rem. 4.6]).

## Faithfulness notes

- `topKOn s k c` is the maximum of `∑_{u∈t} c u` over `k`-subsets `t ⊆ s`. It takes the value `0` when `k > |s|`. Every theorem derives or assumes `k ≤ |s|` before using it.
- Theorem B uses the columns `u ≠ v` (`univ.erase v`), as in `T_k((W_uv)_{u≠v})`. The diagonal of `W` never enters, because `Θ v v = 0`.
- Theorem D sums over `pairs n = {(u,v) : u < v}` with budget `(k + 1).choose 2`. `HullFrameCertificate.pair_sum` is stated as `k(k+1)/2` in `ℝ`, and `choose_two_succ_real` links the two.
- At `k = 1` in the split case, the lower frame is `zeroCertificate n` (order `0`), so `Θ = Θ⁺/2` with pair sum `3/4` (`nested_split_k_one`).
- Bahmani's Conjecture 4.5 is stated for symmetric real `W`, with weights `w_uv = W u v` on pairs `u < v` and `q = C(k+1,2)`. The budget `nk - q` is natural-number subtraction, and `q ≤ nk` is derived from the certificate.
- `pyrDet σ p z = σ · det[[1,1,…,1],[z,p_1,…,p_k]] = σ · k! · (signed volume of conv(Δ ∪ {z}))`, and `V = k! · Vol(K)`.
- Example 5.3 uses the configuration `(0,0), (1,0), (0,1), (1/3,1/3)`. This is an affine image of the coordinates used in the paper, so the hull frame is the same matrix (Remark 4.2), and `M` has the same trace `5` and determinant `7`.
