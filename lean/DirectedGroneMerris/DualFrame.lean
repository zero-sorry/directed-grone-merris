module

public import DirectedGroneMerris.Brouwer
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Lemma 1 of the paper: dual frames (pure linear algebra)

A configuration is `Φ : Fin n → Fin k → ℝ` (row `Φ u ∈ ℝ^k` for each vertex `u`).  A **dual
frame** of `Φ` is `B : Fin n → Fin k → ℝ` with `Bᵀ 1 = 0` and `Bᵀ Φ = I_k`; it defines
`Θ_uv := ⟨β_u, Φ_u - Φ_v⟩` (`frameTheta`).  Everything in this file is unconditional:

* **Lemma 1(a)** `trace_identity`: if `L(W) Φ = Φ M + 1 γ` (i.e. `∑_v W_uv (Φ_u - Φ_v) = Φ_u M + γ`),
  then `tr M = ∑_{u,v} W_uv Θ_uv`;
* **Lemma 1(b)** `frameTheta_diag`, `frameTheta_col_sum`: `Θ_vv = 0`, `∑_u Θ_uv = k`;
* **Lemma 1(c)** `frameTheta_trace_sq`: `tr Θ² = k (k+1)` (hence the pair identity
  `∑_{u<v} Θ_uv Θ_vu = C(k+1,2)`), and `frameTheta_charpoly`:
  `det(X I - Θ) = X^{n-k-1} (X - k) (X + 1)^k` (by Sylvester's identity
  `charpoly (U Vᵀ) = X^{n-k-1} charpoly (Vᵀ U)` with `Θ = U Vᵀ`, `U = [d, -B]`, `V = [1, Φ]`, and
  `Vᵀ U` triangular with diagonal `(k, -1, …, -1)`); `DualFrame.succ_le`: `k + 1 ≤ n` for `k ≥ 1`;
* **Lemma 1(d)** `nested_cross_trace`: if the columns of `Φ'` (dimension `k'`) lie in
  `span(columns of Φ) + span(1)`, then `∑_{u,v} Θ'_uv Θ_vu = k' (k + 1)`.

Consequences: `DualFrame.toCertificate` (a dual frame `B` whose associated matrix `Θ` has entries
in `[0,1]` gives a `HullFrameCertificate`) and `split_certificate_of_nested_frames` (Theorem C,
split case, from nested dual frames `B` of `k - 1 ⊂ k + 1` whose matrices `Θ` have entries in `[0,1]`).
-/

open Finset Matrix Polynomial

@[expose] public section

namespace DirectedGroneMerris

variable {n k : ℕ}

/-- A **dual frame** of a configuration `Φ`: `Bᵀ 1 = 0` and `Bᵀ Φ = I_k`. -/
structure DualFrame (Φ : Fin n → Fin k → ℝ) where
  /-- The rows `β_u` of the dual frame. -/
  B : Fin n → Fin k → ℝ
  sum_zero : ∀ i, ∑ u, B u i = 0
  biorth : ∀ i j, ∑ u, B u i * Φ u j = if i = j then 1 else 0

/-- `Θ_uv := ⟨β_u, Φ_u - Φ_v⟩`. -/
def frameTheta (Φ B : Fin n → Fin k → ℝ) (u v : Fin n) : ℝ := ∑ i, B u i * (Φ u i - Φ v i)

/-- `Q := B Φᵀ`, so `Q_uv = ⟨β_u, Φ_v⟩` and `Θ = diag(Q) 1ᵀ - Q`. -/
def frameQ (Φ B : Fin n → Fin k → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of B * (Matrix.of Φ)ᵀ

theorem frameQ_apply (Φ B : Fin n → Fin k → ℝ) (u v : Fin n) :
    frameQ Φ B u v = ∑ i, B u i * Φ v i := by
  simp [frameQ, Matrix.mul_apply]

theorem frameTheta_eq_Q (Φ B : Fin n → Fin k → ℝ) (u v : Fin n) :
    frameTheta Φ B u v = frameQ Φ B u u - frameQ Φ B u v := by
  simp only [frameTheta, frameQ_apply, mul_sub, sum_sub_distrib]

/-! ## Lemma 1(b) -/

theorem frameTheta_diag (Φ B : Fin n → Fin k → ℝ) (v : Fin n) : frameTheta Φ B v v = 0 := by
  simp [frameTheta]

variable {Φ : Fin n → Fin k → ℝ}

namespace DualFrame

variable (D : DualFrame Φ)

/-- `Bᵀ Φ = 1` as matrices. -/
theorem BtΦ : (Matrix.of D.B)ᵀ * Matrix.of Φ = 1 := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, D.biorth]

/-- `Φᵀ B = 1` as matrices. -/
theorem ΦtB : (Matrix.of Φ)ᵀ * Matrix.of D.B = 1 := by
  have h := congrArg Matrix.transpose D.BtΦ
  rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h

/-- Column sums of `Q` vanish: `1ᵀ Q = 0`. -/
theorem Q_col_sum (v : Fin n) : ∑ u, frameQ Φ D.B u v = 0 := by
  simp only [frameQ_apply]
  rw [sum_comm]
  simp [← sum_mul, D.sum_zero]

/-- `Q` is idempotent. -/
theorem Q_idem : frameQ Φ D.B * frameQ Φ D.B = frameQ Φ D.B := by
  unfold frameQ
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of Φ)ᵀ, D.ΦtB, Matrix.one_mul]

/-- `tr Q = k`. -/
theorem Q_trace : Matrix.trace (frameQ Φ D.B) = k := by
  unfold frameQ
  rw [Matrix.trace_mul_comm, D.ΦtB, Matrix.trace_one, Fintype.card_fin]

theorem Q_diag_sum : ∑ u, frameQ Φ D.B u u = k := D.Q_trace

/-- `∑_{u,v} Q_uv Q_vu = tr Q² = k`. -/
theorem Q_trace_sq : ∑ u, ∑ v, frameQ Φ D.B u v * frameQ Φ D.B v u = k := by
  have h : ∑ u, ∑ v, frameQ Φ D.B u v * frameQ Φ D.B v u
      = Matrix.trace (frameQ Φ D.B * frameQ Φ D.B) := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h, D.Q_idem, D.Q_trace]

/-- **Lemma 1(b)**: column sums of `Θ` equal `k`. -/
theorem frameTheta_col_sum (v : Fin n) : ∑ u, frameTheta Φ D.B u v = k := by
  simp only [frameTheta_eq_Q, sum_sub_distrib, D.Q_diag_sum, D.Q_col_sum, sub_zero]

/-! ## Lemma 1(a) -/

/-- **Lemma 1(a) (trace identity).**  If `L(W) Φ = Φ M + 1 γ`, i.e.
`∑_v W_uv (Φ_ui - Φ_vi) = ∑_j Φ_uj M_ji + γ_i` for all `u, i`, then
`tr M = ∑_{u,v} W_uv Θ_uv`. -/
theorem trace_identity (W : Fin n → Fin n → ℝ) (M : Fin k → Fin k → ℝ) (γ : Fin k → ℝ)
    (hinv : ∀ u i, ∑ v, W u v * (Φ u i - Φ v i) = ∑ j, Φ u j * M j i + γ i) :
    ∑ i, M i i = ∑ u, ∑ v, W u v * frameTheta Φ D.B u v := by
  have step1 : ∀ u, ∑ v, W u v * frameTheta Φ D.B u v
      = ∑ i, D.B u i * (∑ j, Φ u j * M j i + γ i) := by
    intro u
    simp only [frameTheta, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← hinv u i, mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  rw [sum_congr rfl (fun u _ => step1 u)]
  have hA : ∑ u, ∑ i, D.B u i * ∑ j, Φ u j * M j i = ∑ i, M i i := by
    calc ∑ u, ∑ i, D.B u i * ∑ j, Φ u j * M j i
        = ∑ i, ∑ j, (∑ u, D.B u i * Φ u j) * M j i := by
          rw [sum_comm]
          apply sum_congr rfl; intro i _
          simp only [mul_sum, sum_mul]
          rw [sum_comm]
          apply sum_congr rfl; intro j _
          apply sum_congr rfl; intro u _
          ring
      _ = ∑ i, M i i := by
          apply sum_congr rfl; intro i _
          simp [D.biorth]
  have hB : ∑ u, ∑ i, D.B u i * γ i = 0 := by
    rw [sum_comm]
    simp [← sum_mul, D.sum_zero]
  simp only [mul_add, sum_add_distrib, hA, hB, add_zero]

/-! ## Lemma 1(c) -/

/-- **Lemma 1(c), trace form**: `tr Θ² = ∑_{u,v} Θ_uv Θ_vu = k (k + 1)`. -/
theorem frameTheta_trace_sq :
    ∑ u, ∑ v, frameTheta Φ D.B u v * frameTheta Φ D.B v u = (k * (k + 1) : ℝ) := by
  simp only [frameTheta_eq_Q]
  have e : ∀ u v : Fin n, (frameQ Φ D.B u u - frameQ Φ D.B u v) * (frameQ Φ D.B v v -
      frameQ Φ D.B v u) = frameQ Φ D.B u u * frameQ Φ D.B v v
        - frameQ Φ D.B u u * frameQ Φ D.B v u - frameQ Φ D.B v v * frameQ Φ D.B u v
        + frameQ Φ D.B u v * frameQ Φ D.B v u := fun u v => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ u, ∑ v, frameQ Φ D.B u u * frameQ Φ D.B v v = (k * k : ℝ) := by
    rw [← sum_mul_sum, D.Q_diag_sum]
  have h2 : ∑ u, ∑ v, frameQ Φ D.B u u * frameQ Φ D.B v u = 0 := by
    simp [← mul_sum, D.Q_col_sum]
  have h3 : ∑ u, ∑ v, frameQ Φ D.B v v * frameQ Φ D.B u v = 0 := by
    rw [sum_comm]
    simp [← mul_sum, D.Q_col_sum]
  rw [h1, h2, h3, D.Q_trace_sq]
  ring

/-- **Lemma 1(c), pair form**: `∑_{u<v} Θ_uv Θ_vu = k (k + 1) / 2`. -/
theorem frameTheta_pair_sum :
    ∑ p ∈ pairs n, frameTheta Φ D.B p.1 p.2 * frameTheta Φ D.B p.2 p.1 = (k * (k + 1) : ℝ) / 2 := by
  have h := two_mul_pairSum (frameTheta Φ D.B) (frameTheta_diag Φ D.B)
  rw [D.frameTheta_trace_sq] at h
  linarith

/-- The `n × (k+1)` factor `U = [d, -B]` (`d_u = Q_uu`). -/
noncomputable def factorU : Matrix (Fin n) (Fin (k + 1)) ℝ :=
  Matrix.of fun u a => Matrix.vecCons (frameQ Φ D.B u u) (fun i => -D.B u i) a

/-- The `n × (k+1)` factor `V = [1, Φ]`. -/
noncomputable def factorV (Φ : Fin n → Fin k → ℝ) : Matrix (Fin n) (Fin (k + 1)) ℝ :=
  Matrix.of fun u a => Matrix.vecCons 1 (fun i => Φ u i) a

/-- `Θ = U Vᵀ`. -/
theorem theta_factor : Matrix.of (frameTheta Φ D.B) = D.factorU * (factorV Φ)ᵀ := by
  ext u v
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, factorU, factorV,
    Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one, frameTheta_eq_Q,
    frameQ_apply, neg_mul, sum_neg_distrib, sub_eq_add_neg]

/-- `Vᵀ U` entries. -/
theorem VtU_zero_zero : ((factorV Φ)ᵀ * D.factorU) 0 0 = k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, factorU, factorV, Matrix.of_apply,
    Matrix.cons_val_zero, one_mul]
  exact D.Q_diag_sum

theorem VtU_zero_succ (j : Fin k) : ((factorV Φ)ᵀ * D.factorU) 0 j.succ = 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, factorU, factorV, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_succ, one_mul, sum_neg_distrib, D.sum_zero, neg_zero]

theorem VtU_succ_succ (i j : Fin k) :
    ((factorV Φ)ᵀ * D.factorU) i.succ j.succ = -(if j = i then 1 else 0) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, factorU, factorV, Matrix.of_apply,
    Matrix.cons_val_succ, mul_neg, sum_neg_distrib]
  rw [← D.biorth j i]
  congr 1
  apply sum_congr rfl
  intro u _
  ring

/-- `(Vᵀ U)ᵀ` is upper triangular. -/
theorem VtU_transpose_upper : ((factorV Φ)ᵀ * D.factorU)ᵀ.IsUpperTriangular := by
  intro a b hab
  simp only [Matrix.transpose_apply]
  -- need `(VᵀU) b a = 0` for `b < a`
  induction a using Fin.cases with
  | zero => exact absurd hab (Fin.not_lt_zero b)
  | succ j =>
    induction b using Fin.cases with
    | zero => exact D.VtU_zero_succ j
    | succ i =>
      rw [D.VtU_succ_succ]
      have : j ≠ i := fun h => by subst h; exact lt_irrefl _ hab
      simp [this]

/-- `charpoly (Vᵀ U) = (X - k) (X + 1)^k`. -/
theorem VtU_charpoly :
    ((factorV Φ)ᵀ * D.factorU).charpoly = (X - C (k : ℝ)) * (X + 1) ^ k := by
  rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ D.VtU_transpose_upper,
    Fin.prod_univ_succ]
  simp only [Matrix.transpose_apply, D.VtU_zero_zero, D.VtU_succ_succ, ite_true]
  congr 1
  rw [prod_const, card_univ, Fintype.card_fin]
  congr 1
  rw [map_neg, map_one, sub_neg_eq_add]

/-- Sylvester's identity for `Θ = U Vᵀ`: `X^{k+1} charpoly Θ = X^n (X - k) (X + 1)^k`. -/
theorem frameTheta_charpoly_mul :
    X ^ (k + 1) * (Matrix.of (frameTheta Φ D.B)).charpoly
      = X ^ n * ((X - C (k : ℝ)) * (X + 1) ^ k) := by
  have h := Matrix.charpoly_mul_comm' D.factorU (factorV Φ)ᵀ
  simp only [Fintype.card_fin] at h
  rw [D.theta_factor, h, D.VtU_charpoly]

/-- A dual frame of a configuration of dimension `k ≥ 1` needs at least `k + 1` points. -/
theorem succ_le (D : DualFrame Φ) (hk : 1 ≤ k) : k + 1 ≤ n := by
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ : ∃ m, k + 1 = n + m := ⟨k + 1 - n, by omega⟩
  have h := D.frameTheta_charpoly_mul
  have hpow : (X : ℝ[X]) ^ (k + 1) = X ^ n * X ^ m := by rw [hm, pow_add]
  rw [hpow, mul_assoc] at h
  have h' := mul_left_cancel₀ (pow_ne_zero n X_ne_zero) h
  have hev := congrArg (Polynomial.eval 0) h'
  have hm1 : 1 ≤ m := by omega
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C, eval_add, eval_one, zero_add,
    one_pow, mul_one, zero_sub] at hev
  rw [zero_pow (by omega)] at hev
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  linarith

/-- **Lemma 1(c), characteristic polynomial**: `det(X I - Θ) = X^{n-k-1} (X - k) (X + 1)^k`
(for `k + 1 ≤ n`, automatic when `k ≥ 1` by `succ_le`). -/
theorem frameTheta_charpoly (hn : k + 1 ≤ n) :
    (Matrix.of (frameTheta Φ D.B)).charpoly = X ^ (n - k - 1) * (X - C (k : ℝ)) * (X + 1) ^ k := by
  have h := D.frameTheta_charpoly_mul
  obtain ⟨m, hm⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
  have hnk : n - k - 1 = m := by omega
  rw [hnk, mul_assoc]
  have hpow : (X : ℝ[X]) ^ n = X ^ (k + 1) * X ^ m := by rw [hm, pow_add]
  rw [hpow, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero (k + 1) X_ne_zero) h

/-- A dual frame `B` whose associated matrix `Θ` (`Θ_uv = ∑_i B_ui (Φ_ui - Φ_vi)`) has entries in `[0,1]` gives a `HullFrameCertificate`. -/
noncomputable def toCertificate (h0 : ∀ u v, 0 ≤ frameTheta Φ D.B u v)
    (h1 : ∀ u v, frameTheta Φ D.B u v ≤ 1) : HullFrameCertificate n k where
  Θ := frameTheta Φ D.B
  nonneg := h0
  le_one := h1
  diag_zero := frameTheta_diag Φ D.B
  col_sum := D.frameTheta_col_sum
  pair_sum := D.frameTheta_pair_sum

end DualFrame

/-! ## Lemma 1(d) -/

/-- **Lemma 1(d) (nested frames).**  Let `D` be a dual frame of `Φ` (dimension `k`) and `D'` a dual
frame of `Φ'` (dimension `k'`), where every column of `Φ'` lies in `span(columns of Φ) + span(1)`:
`Φ'_ua = ∑_j Φ_uj R_ja + c_a`.  Then `∑_{u,v} Θ'_uv Θ_vu = k' (k + 1)`. -/
theorem nested_cross_trace {k' : ℕ} (D : DualFrame Φ) {Φ' : Fin n → Fin k' → ℝ}
    (D' : DualFrame Φ') (R : Fin k → Fin k' → ℝ) (c : Fin k' → ℝ)
    (hΦ' : ∀ u a, Φ' u a = ∑ j, Φ u j * R j a + c a) :
    ∑ u, ∑ v, frameTheta Φ' D'.B u v * frameTheta Φ D.B v u = (k' * (k + 1) : ℝ) := by
  -- `Φ'ᵀ B = Rᵀ`
  have hA : (Matrix.of Φ')ᵀ * Matrix.of D.B = (Matrix.of R)ᵀ := by
    ext a i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hΦ']
    have e : ∀ u, (∑ j, Φ u j * R j a + c a) * D.B u i
        = ∑ j, R j a * (D.B u i * Φ u j) + c a * D.B u i := by
      intro u
      rw [add_mul, sum_mul]
      congr 1
      apply sum_congr rfl; intro j _; ring
    rw [sum_congr rfl (fun u _ => e u), sum_add_distrib, sum_comm, ← mul_sum, D.sum_zero,
      mul_zero, add_zero]
    simp only [← mul_sum, D.biorth, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  -- `(Φ R)ᵀ B' = 1`
  have hB : (Matrix.of Φ * Matrix.of R)ᵀ * Matrix.of D'.B = 1 := by
    ext a b
    have e : ∀ u, (Matrix.of Φ * Matrix.of R) u a = Φ' u a - c a := fun u => by
      rw [hΦ']; simp [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, e, sub_mul, sum_sub_distrib]
    simp only [Matrix.of_apply, ← mul_sum, D'.sum_zero, mul_zero, sub_zero, Matrix.one_apply]
    rw [sum_congr rfl (fun x _ => mul_comm (Φ' x a) (D'.B x b)), D'.biorth b a]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  -- `tr(Q' Q) = k'`
  have htr : ∑ u, ∑ v, frameQ Φ' D'.B u v * frameQ Φ D.B v u = k' := by
    have : ∑ u, ∑ v, frameQ Φ' D'.B u v * frameQ Φ D.B v u
        = Matrix.trace (frameQ Φ' D'.B * frameQ Φ D.B) := by
      simp [Matrix.trace, Matrix.mul_apply]
    rw [this]
    unfold frameQ
    rw [show Matrix.of D'.B * (Matrix.of Φ')ᵀ * (Matrix.of D.B * (Matrix.of Φ)ᵀ)
        = Matrix.of D'.B * ((Matrix.of Φ')ᵀ * Matrix.of D.B) * (Matrix.of Φ)ᵀ by
          simp only [Matrix.mul_assoc]]
    rw [hA, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.transpose_mul, hB,
      Matrix.trace_one, Fintype.card_fin]
  simp only [frameTheta_eq_Q]
  have e : ∀ u v : Fin n, (frameQ Φ' D'.B u u - frameQ Φ' D'.B u v) * (frameQ Φ D.B v v -
      frameQ Φ D.B v u) = frameQ Φ' D'.B u u * frameQ Φ D.B v v
        - frameQ Φ' D'.B u u * frameQ Φ D.B v u - frameQ Φ D.B v v * frameQ Φ' D'.B u v
        + frameQ Φ' D'.B u v * frameQ Φ D.B v u := fun u v => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ u, ∑ v, frameQ Φ' D'.B u u * frameQ Φ D.B v v = (k' * k : ℝ) := by
    rw [← sum_mul_sum, D'.Q_diag_sum, D.Q_diag_sum]
  have h2 : ∑ u, ∑ v, frameQ Φ' D'.B u u * frameQ Φ D.B v u = 0 := by
    simp [← mul_sum, D.Q_col_sum]
  have h3 : ∑ u, ∑ v, frameQ Φ D.B v v * frameQ Φ' D'.B u v = 0 := by
    rw [sum_comm]
    simp [← mul_sum, D'.Q_col_sum]
  rw [h1, h2, h3, htr]
  ring

/-- **Theorem C (split case) from nested dual frames whose associated matrices have entries in `[0,1]`.**
If `Φ⁺` has dimension `j + 2` and `Φ⁻` (dimension `j`) has columns in `span(Φ⁺) + span(1)`, and both
dual frames `Dp, Dm` have associated matrices `Θ⁺, Θ⁻` (`Θ_uv = ∑_i B_ui (Φ_ui - Φ_vi)`) with entries in
`[0,1]`, then `(Θ⁻ + Θ⁺)/2` is a fractional-clique certificate of order `j + 1` with pair sum `C(j+2, 2) - 1/4`. -/
theorem split_certificate_of_nested_frames {j : ℕ} {Φp : Fin n → Fin (j + 2) → ℝ}
    (Dp : DualFrame Φp) {Φm : Fin n → Fin j → ℝ} (Dm : DualFrame Φm)
    (R : Fin (j + 2) → Fin j → ℝ) (c : Fin j → ℝ)
    (hΦm : ∀ u a, Φm u a = ∑ i, Φp u i * R i a + c a)
    (hp0 : ∀ u v, 0 ≤ frameTheta Φp Dp.B u v) (hp1 : ∀ u v, frameTheta Φp Dp.B u v ≤ 1)
    (hm0 : ∀ u v, 0 ≤ frameTheta Φm Dm.B u v) (hm1 : ∀ u v, frameTheta Φm Dm.B u v ≤ 1) :
    (∀ v, ∑ u, (frameTheta Φm Dm.B u v + frameTheta Φp Dp.B u v) / 2 = ((j + 1 : ℕ) : ℝ)) ∧
      pairSum (fun u v => (frameTheta Φm Dm.B u v + frameTheta Φp Dp.B u v) / 2) =
        (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) + 1)) / 2 - 1 / 4 := by
  have hnest := nested_cross_trace Dp Dm R c hΦm
  refine nested_split_pair_bound (Dm.toCertificate hm0 hm1) (Dp.toCertificate hp0 hp1) ?_
  simp only [DualFrame.toCertificate]
  rw [hnest]
  push_cast
  ring

end DirectedGroneMerris
