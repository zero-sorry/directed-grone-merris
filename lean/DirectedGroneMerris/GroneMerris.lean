module

public import DirectedGroneMerris.Certificate
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Theorem B: directed Grone–Merris from a hull-frame certificate (all `n`, all `k`)

Layer 1 (algebraic/combinatorial half) of Theorem B of the paper (Section 5).  If a real number
`S` (in the application: the sum of the `k` largest real parts of the nontrivial Laplacian
eigenvalues, or `tr(L̃(W)|_E)` for a `k`-dimensional invariant subspace `E`) is represented as
`S = ∑_{u,v} W u v Θ u v` by a column certificate `Θ` of order `k`, then

`S ≤ Σ_k(W) := ∑_v T_k((W u v)_{u ≠ v})`  and  `∑_v B_k((W u v)_{u ≠ v}) ≤ S`,

for **every** `n`, **every** `k` and **every** real matrix `W` (signed weights allowed; the diagonal
of `W` is irrelevant because `Θ v v = 0`).

Corollaries:
* `grone_merris_bai_from_hull_frame`: for a simple graph, `S ≤ ∑_v min(d_v, k)
  = ∑_{j < k} #{v : d_v > j}` (the conjugate-degree form of Grone–Merris–Bai);
* `abs_real_part_bound_from_certificates`: the algebraic core of (3.3),
  `⟨W, Θ⁺⟩ + ⟨-W, Θ⁻⟩ ≤ ∑_{u ≠ v} |W u v|`;
* `bordered_matrix_real_part_bound`: the bordered general-matrix version
  `≤ ∑_{i ≠ j} |M i j| + ∑_i |∑_j M i j|`, with the bordering identity
  `-L(W̃) = [[M, -M1], [0, 0]]` proved entrywise.
-/

open Finset

@[expose] public section

namespace DirectedGroneMerris

variable {n k : ℕ}

/-- Directed Grone–Merris right-hand side `Σ_k(W) = ∑_v T_k((W u v)_{u ≠ v})`. -/
noncomputable def gmBound (k : ℕ) (W : Fin n → Fin n → ℝ) : ℝ :=
  ∑ v, topKOn (univ.erase v) k (fun u => W u v)

/-- Column-wise hypersimplex bound for a column certificate. -/
theorem ColumnCertificate.column_le (C : ColumnCertificate n k) (W : Fin n → Fin n → ℝ)
    (v : Fin n) : ∑ u, W u v * C.Θ u v ≤ topKOn (univ.erase v) k (fun u => W u v) := by
  have hz : W v v * C.Θ v v = 0 := by rw [C.diag_zero v, mul_zero]
  rw [← sum_erase univ (f := fun u => W u v * C.Θ u v) hz]
  refine topK_weighted_bound (fun u => W u v) (fun u => C.Θ u v)
    (fun u _ => C.nonneg u v) (fun u _ => C.le_one u v) ?_
  rw [sum_erase univ (f := fun u => C.Θ u v) (C.diag_zero v)]
  exact C.col_sum v

/-- Column-wise lower bound `B_k ≤ ∑_u W u v Θ u v`. -/
theorem ColumnCertificate.column_ge (C : ColumnCertificate n k) (W : Fin n → Fin n → ℝ)
    (v : Fin n) : -topKOn (univ.erase v) k (fun u => -W u v) ≤ ∑ u, W u v * C.Θ u v := by
  have hz : W v v * C.Θ v v = 0 := by rw [C.diag_zero v, mul_zero]
  rw [← sum_erase univ (f := fun u => W u v * C.Θ u v) hz]
  refine botK_weighted_bound (fun u => W u v) (fun u => C.Θ u v)
    (fun u _ => C.nonneg u v) (fun u _ => C.le_one u v) ?_
  rw [sum_erase univ (f := fun u => C.Θ u v) (C.diag_zero v)]
  exact C.col_sum v

/-- Theorem B for any column certificate (covers the closed and the split case of Theorem C). -/
theorem directed_grone_merris_of_column (C : ColumnCertificate n k) (W : Fin n → Fin n → ℝ) :
    ∑ u, ∑ v, W u v * C.Θ u v ≤ gmBound k W := by
  rw [sum_comm]
  exact sum_le_sum fun v _ => C.column_le W v

/-- **Theorem B (directed Grone–Merris, all `n`, all `k`).**  If `S = ∑_{u,v} W u v Θ u v` for a
hull-frame certificate `Θ` of order `k`, then `S ≤ ∑_v T_k((W u v)_{u ≠ v})`. -/
theorem directed_grone_merris_from_hull_frame (C : HullFrameCertificate n k)
    (W : Fin n → Fin n → ℝ) (S : ℝ) (tr_eq : S = ∑ u, ∑ v, W u v * C.Θ u v) :
    S ≤ ∑ v, topKOn (univ.erase v) k (fun u => W u v) := by
  rw [tr_eq]
  exact directed_grone_merris_of_column C.toColumnCertificate W

/-- **Theorem B(a), lower half.**  `∑_v B_k((W u v)_{u ≠ v}) ≤ S`. -/
theorem directed_grone_merris_lower_from_hull_frame (C : HullFrameCertificate n k)
    (W : Fin n → Fin n → ℝ) (S : ℝ) (tr_eq : S = ∑ u, ∑ v, W u v * C.Θ u v) :
    ∑ v, -topKOn (univ.erase v) k (fun u => -W u v) ≤ S := by
  rw [tr_eq, sum_comm]
  exact sum_le_sum fun v _ => C.column_ge W v

/-! ## Symmetric Grone–Merris–Bai -/

/-- For a `0/1` weight vector, `T_k ≤ min(k, number of ones)`. -/
theorem topKOn_le_min_of_zero_one {ι : Type*} {s : Finset ι} {k : ℕ} (c : ι → ℝ)
    (h01 : ∀ u ∈ s, c u = 0 ∨ c u = 1) (hk : k ≤ s.card) :
    topKOn s k c ≤ min (k : ℝ) (∑ u ∈ s, c u) := by
  apply le_min
  · exact topKOn_le_card_of_le_one c hk fun u hu => by rcases h01 u hu with h | h <;> simp [h]
  · have h := topKOn_le_sum_pos s k c
    have hpos : ∀ u ∈ s, max (c u) 0 = c u := fun u hu => by
      rcases h01 u hu with h | h <;> rw [h] <;> norm_num
    rwa [sum_congr rfl hpos] at h

/-- Conjugate-degree identity: `∑_v min(k, d_v) = ∑_{j < k} #{v : j < d_v}` (natural numbers). -/
theorem sum_min_eq_sum_conjugate {α : Type*} (s : Finset α) (k : ℕ) (d : α → ℕ) :
    ∑ v ∈ s, min k (d v) = ∑ j ∈ range k, (s.filter (fun v => j < d v)).card := by
  have h : ∀ v, min k (d v) = ∑ j ∈ range k, if j < d v then 1 else 0 := by
    intro v
    rw [sum_boole]
    have : (range k).filter (fun j => j < d v) = range (min k (d v)) := by
      ext j; simp only [mem_filter, mem_range]; omega
    simp [this]
  simp only [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_boole]
  simp

/-- **Grone–Merris–Bai from a hull-frame certificate.**  Let `G` be a simple graph on `Fin n`
with adjacency matrix `A` (`A u v = 1` iff `u ~ v`).  If `S = ∑_{u,v} A u v Θ u v` for a hull-frame
certificate of order `k` (in the application `S` is the sum of the `k` largest Laplacian
eigenvalues), then `S ≤ ∑_{j < k} d*_j`, where `d*_j = #{v : d_v > j}` is the conjugate degree
sequence. -/
theorem grone_merris_bai_from_hull_frame (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : HullFrameCertificate n k) (S : ℝ)
    (tr_eq : S = ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * C.Θ u v) :
    S ≤ ∑ j ∈ range k, ((univ.filter (fun v => j < G.degree v)).card : ℝ) := by
  have hB := directed_grone_merris_from_hull_frame C (fun u v => if G.Adj u v then (1 : ℝ) else 0)
    S tr_eq
  have hcol : ∀ v, topKOn (univ.erase v) k (fun u => if G.Adj u v then (1 : ℝ) else 0)
      ≤ (min k (G.degree v) : ℕ) := by
    intro v
    have hk : k ≤ (univ.erase v).card := by
      have := C.succ_le v
      rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      omega
    refine (topKOn_le_min_of_zero_one _ (fun u _ => by split_ifs <;> simp) hk).trans ?_
    have hdeg : ∑ u ∈ univ.erase v, (if G.Adj u v then (1 : ℝ) else 0) = G.degree v := by
      rw [sum_erase univ (f := fun u => if G.Adj u v then (1 : ℝ) else 0) (by simp), sum_boole]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      congr 2
      ext u
      simp [G.adj_comm]
    rw [hdeg]
    rcases le_total k (G.degree v) with h | h
    · rw [Nat.min_eq_left h]; exact min_le_left _ _
    · rw [Nat.min_eq_right h]; exact min_le_right _ _
  calc S ≤ _ := hB
    _ ≤ ∑ v, ((min k (G.degree v) : ℕ) : ℝ) := sum_le_sum fun v _ => hcol v
    _ = ∑ j ∈ range k, ((univ.filter (fun v => j < G.degree v)).card : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum, sum_min_eq_sum_conjugate]

/-! ## Real parts: (3.3) and the bordered general-matrix bound -/

/-- Algebraic core of (3.3) / Corollary B′(1).  If `Θ⁺, Θ⁻` are `[0,1]`-valued with zero
diagonal (e.g. the certificates of the positive-real-part invariant subspaces of `W` and of
`-W`), then `⟨W, Θ⁺⟩ + ⟨-W, Θ⁻⟩ ≤ ∑_{u ≠ v} |W u v|`. -/
theorem abs_real_part_bound_from_certificates (W Θp Θm : Fin n → Fin n → ℝ)
    (hp0 : ∀ u v, 0 ≤ Θp u v) (hp1 : ∀ u v, Θp u v ≤ 1) (hpd : ∀ v, Θp v v = 0)
    (hm0 : ∀ u v, 0 ≤ Θm u v) (hm1 : ∀ u v, Θm u v ≤ 1) (hmd : ∀ v, Θm v v = 0) :
    ∑ u, ∑ v, W u v * Θp u v + ∑ u, ∑ v, (-W u v) * Θm u v ≤
      ∑ u, ∑ v ∈ univ.erase u, |W u v| := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← sum_add_distrib, ← add_sum_erase univ _ (mem_univ u)]
  simp only [hpd, hmd, mul_zero, zero_add]
  apply sum_le_sum
  intro v _
  have a := hp0 u v; have b := hp1 u v; have c := hm0 u v; have d := hm1 u v
  rcases le_total 0 (W u v) with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

/-- The bordered matrix `W̃` on `Fin (m+1)` of a real `m × m` matrix `M`: off-diagonal entries
`M i j` on the top-left block, last column `-(M1)_i`, last row zero, zero diagonal. -/
noncomputable def borderedW {m : ℕ} (M : Fin m → Fin m → ℝ) : Fin (m + 1) → Fin (m + 1) → ℝ :=
  fun u v => Fin.lastCases (motive := fun _ => ℝ) 0
    (fun i => Fin.lastCases (motive := fun _ => ℝ) (-(∑ j, M i j))
      (fun j => if i = j then 0 else M i j) v) u

section bordered

variable {m : ℕ} (M : Fin m → Fin m → ℝ)

@[simp] theorem borderedW_cc (i j : Fin m) :
    borderedW M i.castSucc j.castSucc = if i = j then 0 else M i j := by
  simp [borderedW]

@[simp] theorem borderedW_cl (i : Fin m) : borderedW M i.castSucc (Fin.last m) = -(∑ j, M i j) := by
  simp [borderedW]

@[simp] theorem borderedW_l (v : Fin (m + 1)) : borderedW M (Fin.last m) v = 0 := by
  simp [borderedW]

theorem borderedW_diag (u : Fin (m + 1)) : borderedW M u u = 0 := by
  induction u using Fin.lastCases with
  | last => simp
  | cast i => simp

/-- `-L(W) = W - diag(W 1)` (the zero-row-sum matrix with off-diagonal part `W`). -/
noncomputable def negLaplacian {N : ℕ} (W : Fin N → Fin N → ℝ) : Fin N → Fin N → ℝ :=
  fun u v => W u v - if u = v then ∑ w, W u w else 0

/-- Bordering identity, top-left block: `-L(W̃)` restricted to the first `m` indices is `M`
(including the diagonal). -/
theorem negLaplacian_bordered_cc (i j : Fin m) :
    negLaplacian (borderedW M) i.castSucc j.castSucc = M i j := by
  unfold negLaplacian
  rw [borderedW_cc]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, Fin.sum_univ_castSucc, borderedW_cc, borderedW_cl]
    have : ∑ x : Fin m, (if i = x then (0 : ℝ) else M i x) = ∑ x, M i x - M i i := by
      rw [← sum_erase_eq_sub (mem_univ i),
        ← sum_erase univ (f := fun x => if i = x then (0:ℝ) else M i x) (a := i) (by simp)]
      apply sum_congr rfl
      intro x hx
      rw [ite_eq_right (Ne.symm (ne_of_mem_erase hx))]
    rw [this]
    ring
  · have : (i.castSucc = j.castSucc) ↔ i = j := Fin.castSucc_inj
    simp [hij, this]

/-- Bordering identity, last column: `-L(W̃) (i, last) = -(M 1)_i`. -/
theorem negLaplacian_bordered_cl (i : Fin m) :
    negLaplacian (borderedW M) i.castSucc (Fin.last m) = -(∑ j, M i j) := by
  unfold negLaplacian
  rw [borderedW_cl, ite_eq_right (Fin.castSucc_ne_last i)]
  ring

/-- Bordering identity, last row: `-L(W̃) (last, v) = 0`. -/
theorem negLaplacian_bordered_l (v : Fin (m + 1)) : negLaplacian (borderedW M) (Fin.last m) v = 0 := by
  unfold negLaplacian
  simp

/-- `∑_{u ≠ v} |W̃ u v| = ∑_{i ≠ j} |M i j| + ∑_i |∑_j M i j|`. -/
theorem sum_abs_borderedW :
    ∑ u, ∑ v ∈ univ.erase u, |borderedW M u v| =
      ∑ i, ∑ j ∈ univ.erase i, |M i j| + ∑ i, |∑ j, M i j| := by
  have hrow : ∀ u, ∑ v ∈ univ.erase u, |borderedW M u v| = ∑ v, |borderedW M u v| := fun u =>
    sum_erase univ (f := fun v => |borderedW M u v|) (by simp [borderedW_diag])
  simp only [hrow]
  rw [Fin.sum_univ_castSucc]
  simp only [borderedW_l, abs_zero, sum_const_zero, add_zero, Fin.sum_univ_castSucc,
    borderedW_cc, borderedW_cl, abs_neg, sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sum_erase univ (f := fun j => |if i = j then (0 : ℝ) else M i j|) (a := i) (by simp)]
  apply sum_congr rfl
  intro j hj
  rw [ite_eq_right (Ne.symm (ne_of_mem_erase hj))]

/-- **Corollary B′(4), bordered general-matrix real-part bound (algebraic core).**  For every real
`m × m` matrix `M` and `[0,1]`-valued zero-diagonal `Θ⁺, Θ⁻` on `Fin (m+1)`,
`⟨W̃, Θ⁺⟩ + ⟨-W̃, Θ⁻⟩ ≤ ∑_{i ≠ j} |M i j| + ∑_i |∑_j M i j|`.  With `Θ^±` the certificates of the
positive-real-part invariant subspaces of `±W̃`, the left side is `∑_j |Re λ_j(M)|` because
`-L(W̃) = [[M, -M1],[0,0]]` (`negLaplacian_bordered_*`). -/
theorem bordered_matrix_real_part_bound (Θp Θm : Fin (m + 1) → Fin (m + 1) → ℝ)
    (hp0 : ∀ u v, 0 ≤ Θp u v) (hp1 : ∀ u v, Θp u v ≤ 1) (hpd : ∀ v, Θp v v = 0)
    (hm0 : ∀ u v, 0 ≤ Θm u v) (hm1 : ∀ u v, Θm u v ≤ 1) (hmd : ∀ v, Θm v v = 0) :
    ∑ u, ∑ v, borderedW M u v * Θp u v + ∑ u, ∑ v, (-borderedW M u v) * Θm u v ≤
      ∑ i, ∑ j ∈ univ.erase i, |M i j| + ∑ i, |∑ j, M i j| := by
  rw [← sum_abs_borderedW]
  exact abs_real_part_bound_from_certificates _ Θp Θm hp0 hp1 hpd hm0 hm1 hmd

end bordered

end DirectedGroneMerris
