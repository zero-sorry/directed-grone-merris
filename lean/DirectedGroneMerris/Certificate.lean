module

public import DirectedGroneMerris.TopK
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Hull-frame (fractional-clique) certificates

`Θ : Fin n → Fin n → ℝ` is a **column certificate of order `k`** if `0 ≤ Θ ≤ 1`, `Θ v v = 0` and
every column sums to `k`.  It is a **hull-frame certificate** if in addition the
fractional-clique pair identity `∑_{u<v} Θ u v * Θ v u = k (k+1) / 2` holds (Lemma 1(c) of the
paper: `Θ` is cospectral with `K_{k+1} ⊔ (n-k-1) K_1`).
A **fractional-clique certificate** only asks `∑_{u<v} Θ u v Θ v u ≤ k (k+1)/2`; it covers both
the closed case (equality) and the split case of Theorem C (`k (k+1)/2 - 1/4`).

This file also contains

* the pair-sum bookkeeping `∑_u ∑_v f u v = ∑_{u<v} (f u v + f v u) + ∑_v f v v`;
* `card (pairs n) = n (n-1)/2`;
* compiled **non-vacuity witnesses**: explicit certificates for `(n, k) = (3, 1)` (the
  `k = 1` Dobrushin frame of the points `0, 2, 1`), `(4, 2)` (Example 5.3 of the paper: a
  triangle with a sink at its centroid), and the simplex certificate `J - I` on
  `Fin (k+1)` for **every** `k`.
-/

open Finset

@[expose] public section

namespace DirectedGroneMerris

/-- Ordered pairs `(u, v)` with `u < v`: the index set of unordered pairs `{u, v}`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)

theorem mem_pairs {n : ℕ} {p : Fin n × Fin n} : p ∈ pairs n ↔ p.1 < p.2 := by
  simp [pairs]

/-- A sum over `pairs n` as a double sum with an indicator. -/
theorem sum_pairs_eq (n : ℕ) (g : Fin n → Fin n → ℝ) :
    ∑ p ∈ pairs n, g p.1 p.2 = ∑ u, ∑ v, if u < v then g u v else 0 := by
  unfold pairs
  rw [sum_filter, Fintype.sum_prod_type]

/-- Splitting a double sum into unordered pairs and the diagonal. -/
theorem sum_sum_eq_pairs (n : ℕ) (f : Fin n → Fin n → ℝ) :
    ∑ u, ∑ v, f u v = ∑ p ∈ pairs n, (f p.1 p.2 + f p.2 p.1) + ∑ v, f v v := by
  have hpt : ∀ u v : Fin n, f u v = (if u < v then f u v else 0) + (if v < u then f u v else 0)
      + (if u = v then f u v else 0) := by
    intro u v
    rcases lt_trichotomy u v with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le]
  have hdiag : ∑ u, ∑ v, (if u = v then f u v else 0) = ∑ v, f v v := by
    apply sum_congr rfl
    intro u _
    rw [sum_ite_eq]
    simp
  have hswap : ∑ u, ∑ v, (if v < u then f u v else 0) = ∑ u, ∑ v, (if u < v then f v u else 0) :=
    sum_comm
  rw [sum_pairs_eq n (fun a b => f a b + f b a)]
  calc ∑ u, ∑ v, f u v
      = ∑ u, ∑ v, ((if u < v then f u v else 0) + (if v < u then f u v else 0)
          + (if u = v then f u v else 0)) := by
        apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _; exact hpt u v
    _ = ∑ u, ∑ v, (if u < v then f u v else 0) + ∑ u, ∑ v, (if v < u then f u v else 0)
          + ∑ u, ∑ v, (if u = v then f u v else 0) := by
        simp only [sum_add_distrib]
    _ = ∑ u, ∑ v, (if u < v then f u v + f v u else 0) + ∑ v, f v v := by
        rw [hdiag, hswap, ← sum_add_distrib]
        congr 1
        apply sum_congr rfl; intro u _
        rw [← sum_add_distrib]
        apply sum_congr rfl; intro v _
        split_ifs <;> ring

/-- `2 · ∑_{u<v} Θ u v Θ v u = ∑_{u,v} Θ u v Θ v u = tr(Θ²)` when the diagonal vanishes. -/
theorem two_mul_pairSum {n : ℕ} (Θ : Fin n → Fin n → ℝ) (hdiag : ∀ v, Θ v v = 0) :
    2 * ∑ p ∈ pairs n, Θ p.1 p.2 * Θ p.2 p.1 = ∑ u, ∑ v, Θ u v * Θ v u := by
  rw [sum_sum_eq_pairs n (fun u v => Θ u v * Θ v u), mul_sum]
  simp only [hdiag, mul_zero, sum_const_zero, add_zero]
  apply sum_congr rfl
  intro p _
  ring

/-- The number of unordered pairs: `card (pairs n) = n (n - 1) / 2`. -/
theorem card_pairs_real (n : ℕ) : ((pairs n).card : ℝ) = n * (n - 1) / 2 := by
  have h := sum_sum_eq_pairs n (fun u v => if u = v then (0 : ℝ) else 1)
  have hrow : ∀ u : Fin n, ∑ v, (if u = v then (0 : ℝ) else 1) = n - 1 := by
    intro u
    have : ∀ v : Fin n, (if u = v then (0 : ℝ) else 1) = 1 - if u = v then 1 else 0 := by
      intro v; split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  simp only [hrow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ite_true] at h
  have hp : ∀ p ∈ pairs n, ((if p.1 = p.2 then (0 : ℝ) else 1) + if p.2 = p.1 then 0 else 1) = 2 := by
    intro p hp
    rw [mem_pairs] at hp
    simp [hp.ne, hp.ne']
    norm_num
  rw [sum_congr rfl hp] at h
  simp only [sum_const, nsmul_eq_mul] at h
  linarith

/-- `C(k+1, 2) = k (k+1) / 2` in `ℝ`. -/
theorem choose_two_succ_real (k : ℕ) : (((k + 1).choose 2 : ℕ) : ℝ) = (k * (k + 1) : ℝ) / 2 := by
  rw [Nat.cast_choose_two]
  push_cast
  ring

/-- The pair sum `∑_{u<v} Θ u v Θ v u`. -/
def pairSum {n : ℕ} (Θ : Fin n → Fin n → ℝ) : ℝ := ∑ p ∈ pairs n, Θ p.1 p.2 * Θ p.2 p.1

/-- Box/diagonal/column-sum part of a hull-frame certificate: everything needed for the directed
Grone–Merris bound (Theorem B). -/
structure ColumnCertificate (n k : ℕ) where
  /-- The certificate matrix. -/
  Θ : Fin n → Fin n → ℝ
  nonneg : ∀ u v, 0 ≤ Θ u v
  le_one : ∀ u v, Θ u v ≤ 1
  diag_zero : ∀ v, Θ v v = 0
  col_sum : ∀ v, ∑ u, Θ u v = k

/-- **Hull-frame certificate** (Theorem A with Lemma 1(b),(c)): `0 ≤ Θ ≤ 1`, zero diagonal,
column sums `k`, and the fractional-clique pair identity `∑_{u<v} Θ_{uv} Θ_{vu} = k(k+1)/2`. -/
structure HullFrameCertificate (n k : ℕ) extends ColumnCertificate n k where
  pair_sum : ∑ p ∈ pairs n, Θ p.1 p.2 * Θ p.2 p.1 = (k * (k + 1) : ℝ) / 2

/-- **Fractional-clique certificate** (Theorem C, both cases): column certificate with
`∑_{u<v} Θ_{uv} Θ_{vu} ≤ k(k+1)/2`. -/
structure FractionalCliqueCertificate (n k : ℕ) extends ColumnCertificate n k where
  pair_sum_le : ∑ p ∈ pairs n, Θ p.1 p.2 * Θ p.2 p.1 ≤ (k * (k + 1) : ℝ) / 2

/-- Every hull-frame certificate is a fractional-clique certificate. -/
def HullFrameCertificate.toFractional {n k : ℕ} (C : HullFrameCertificate n k) :
    FractionalCliqueCertificate n k :=
  { C.toColumnCertificate with pair_sum_le := le_of_eq C.pair_sum }

namespace ColumnCertificate

variable {n k : ℕ} (C : ColumnCertificate n k)

/-- Total mass: `∑_{u,v} Θ u v = n k`. -/
theorem total_sum : ∑ u, ∑ v, C.Θ u v = (n * k : ℝ) := by
  rw [sum_comm]
  simp [C.col_sum]

/-- The column constraint forces `k ≤ n - 1` whenever `n ≥ 1`; in particular `k + 1 ≤ n`. -/
theorem succ_le (C : ColumnCertificate n k) (v : Fin n) : k + 1 ≤ n := by
  have h := C.col_sum v
  rw [← sum_erase univ (f := fun u => C.Θ u v) (C.diag_zero v)] at h
  have := card_ge_of_sum_eq (fun u => C.Θ u v) (fun u _ => C.le_one u v) h
  rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at this
  have : 0 < n := Fin.pos v
  omega

/-- The pair products `Θ u v Θ v u` lie in `[0, 1]`. -/
theorem pair_prod_nonneg (u v : Fin n) : 0 ≤ C.Θ u v * C.Θ v u :=
  mul_nonneg (C.nonneg u v) (C.nonneg v u)

theorem pair_prod_le_one (u v : Fin n) : C.Θ u v * C.Θ v u ≤ 1 := by
  have := mul_le_mul (C.le_one u v) (C.le_one v u) (C.nonneg v u) zero_le_one
  simpa using this

end ColumnCertificate

/-! ## Compiled non-vacuity witnesses -/

/-- The `(n, k) = (3, 1)` witness: the `k = 1` hull frame (Dobrushin oscillation frame) of the
points `p = (0, 2, 1)` on a line: row `argmax = 1` is `(max - p_v)/(max - min)`, row
`argmin = 0` is `(p_v - min)/(max - min)`, the interior point has a zero row. -/
noncomputable def witness_3_1 : HullFrameCertificate 3 1 where
  Θ := ![![0, 1, 1/2], ![1, 0, 1/2], ![0, 0, 0]]
  nonneg := by intro u v; fin_cases u <;> fin_cases v <;> norm_num
  le_one := by intro u v; fin_cases u <;> fin_cases v <;> norm_num
  diag_zero := by intro v; fin_cases v <;> norm_num
  col_sum := by intro v; fin_cases v <;> norm_num [Fin.sum_univ_three]
  pair_sum := by
    unfold pairs
    rw [sum_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_three]

/-- The `(n, k) = (4, 2)` witness: Example 5.3 of the paper (directed
triangle `0 → 1 → 2 → 0` plus arcs into the sink `3`; the top eigen-plane places the triangle's
vertices at a triangle and the sink at its centroid).  Triangle arcs get weight `1`, arcs into the
sink `2/3`. -/
noncomputable def witness_4_2 : HullFrameCertificate 4 2 where
  Θ := ![![0, 1, 1, 2/3], ![1, 0, 1, 2/3], ![1, 1, 0, 2/3], ![0, 0, 0, 0]]
  nonneg := by intro u v; fin_cases u <;> fin_cases v <;> norm_num
  le_one := by intro u v; fin_cases u <;> fin_cases v <;> norm_num
  diag_zero := by intro v; fin_cases v <;> norm_num
  col_sum := by intro v; fin_cases v <;> norm_num [Fin.sum_univ_four]
  pair_sum := by
    unfold pairs
    rw [sum_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_four]
    norm_num

/-- The simplex certificate `Θ = J - I` on `Fin (k + 1)` (the adjacency matrix of `K_{k+1}`):
a hull-frame certificate of order `k` for **every** `k`. -/
noncomputable def simplexCertificate (k : ℕ) : HullFrameCertificate (k + 1) k where
  Θ := fun u v => if u = v then 0 else 1
  nonneg := by intro u v; split_ifs <;> norm_num
  le_one := by intro u v; split_ifs <;> norm_num
  diag_zero := by intro v; simp
  col_sum := by
    intro v
    have : ∀ u : Fin (k + 1), (if u = v then (0 : ℝ) else 1) = 1 - if u = v then 1 else 0 := by
      intro u; split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  pair_sum := by
    have hp : ∀ p ∈ pairs (k + 1),
        (if p.1 = p.2 then (0 : ℝ) else 1) * (if p.2 = p.1 then 0 else 1) = 1 := by
      intro p hp
      rw [mem_pairs] at hp
      simp [hp.ne, hp.ne']
    rw [sum_congr rfl hp, sum_const, nsmul_eq_mul, mul_one, card_pairs_real]
    push_cast
    ring

theorem nonempty_hullFrameCertificate_3_1 : Nonempty (HullFrameCertificate 3 1) := ⟨witness_3_1⟩
theorem nonempty_hullFrameCertificate_4_2 : Nonempty (HullFrameCertificate 4 2) := ⟨witness_4_2⟩
theorem nonempty_hullFrameCertificate_simplex (k : ℕ) :
    Nonempty (HullFrameCertificate (k + 1) k) := ⟨simplexCertificate k⟩

/-- The zero matrix is the (degenerate) order-`0` certificate; it is the `Θ⁻ := 0` convention of
Theorem C at `k = 1`. -/
noncomputable def zeroCertificate (n : ℕ) : HullFrameCertificate n 0 where
  Θ := fun _ _ => 0
  nonneg := fun _ _ => le_refl 0
  le_one := fun _ _ => zero_le_one
  diag_zero := fun _ => rfl
  col_sum := fun _ => by simp
  pair_sum := by simp

end DirectedGroneMerris
