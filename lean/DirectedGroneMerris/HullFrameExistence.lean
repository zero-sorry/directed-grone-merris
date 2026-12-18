module

public import DirectedGroneMerris.DualFrame
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Theorem A (hull frame) by oriented-simplex determinants

Layer 2 of the formalization.  The hull frame of a configuration `Φ : Fin n → Fin k → ℝ` is built
from a triangulation of the boundary of `K = conv{Φ_u}` into oriented `(k-1)`-simplices.  Instead
of the divergence theorem we use **homogeneous pyramid determinants**: for a boundary simplex with
vertex coordinates `p_1, …, p_k` and an apex `z ∈ ℝ^k`,

`pyrDet σ p z = σ · det [[1, 1, …, 1], [z, p_1, …, p_k]]`

is `σ · k!` times the signed volume of the pyramid `conv(Δ ∪ {z})`.  By Laplace expansion along
the apex column it is an affine function of `z` (`pyrDet_affine`), and it vanishes when the apex is
a vertex of the simplex (`pyrDet_vertex`, equal columns).

`SimplicialHullTriangulation Φ` records a finite family of oriented boundary simplices with three
algebraic properties, each a classical consequence of the divergence theorem on `K`
(`∫_{∂K} n dS = 0`, `∫_{∂K} n zᵀ dS = Vol(K) I`) and of the cone decomposition of `K`:

* `volume_cancellation`: `∑_Δ pyrDet_Δ(z) = V` for **every** apex `z` (signed-volume
  cancellation; `V = k! Vol K > 0`);
* `outward`: `pyrDet_Δ(Φ_v) ≥ 0` for every boundary simplex and every configuration point
  (outward orientation + convexity);
* `first_moment`: `∑_Δ (-∇pyrDet_Δ)_i ∑_{u ∈ Δ} (Φ_u)_j = V δ_ij` (first-moment identity).

From these fields alone, `hull_frame_theorem_A` proves **unconditionally in Lean**: the hull
vectors `β_u = V⁻¹ ∑_{Δ ∋ u} (-∇pyrDet_Δ)` form a dual frame of `Φ`, `Θ_uv = ⟨β_u, Φ_u - Φ_v⟩`
equals `V⁻¹ ∑_{Δ ∋ u} pyrDet_Δ(Φ_v)` (the pyramid-volume formula), and `0 ≤ Θ ≤ 1`.  Hence
(`hullCertificate`) a `HullFrameCertificate`, and with Lemma 1(a) the end-to-end bounds
`directed_grone_merris_of_triangulation` / `directed_brouwer_of_triangulation` for every real
invariant-subspace equation `L(W) Φ = Φ M + 1 γ`.

**Unconditional instances** (the structure is proved, not assumed):
* `intervalTriangulation`: `k = 1`, **every** configuration of `n` points on a line with
  `min < max` (two oriented endpoints).  Consequently `directed_grone_merris_k_one` and
  `directed_brouwer_k_one` hold with no hypothesis beyond the eigen-equation;
* `triangleCentroidTriangulation`: `k = 2`, Example 5.3 of the paper (triangle with a
  centroid sink); its certificate is shown to equal `witness_4_2` entrywise;
* `unitSquareTriangulation`: `k = 2`, the unit square (non-simplex hull, four edges).

Configurations whose convex hull is a `k`-simplex (every `k`) are in `HullFrameSimplex.lean`.  What is **not** formalized: the
existence of a `SimplicialHullTriangulation` for an arbitrary configuration in general dimension
`k ≥ 3` with a non-simplex hull (convex-hull facet enumeration, facet triangulation and the
chain-level cycle condition).  See `README.md`.
-/

open Finset Matrix

@[expose] public section

namespace DirectedGroneMerris

variable {n k : ℕ}

/-! ## Homogeneous pyramid determinants -/

/-- The `(k+1) × (k+1)` homogeneous pyramid matrix: column `0` is `(1, z)`, column `l + 1` is
`(1, p l)`. -/
def pyramidMatrix (p : Fin k → Fin k → ℝ) (z : Fin k → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r c => Matrix.vecCons (Matrix.vecCons 1 z) (fun l => Matrix.vecCons 1 (p l)) c r

/-- Oriented pyramid determinant `σ · det [[1, 1…1], [z, p_1…p_k]]`. -/
noncomputable def pyrDet (σ : ℝ) (p : Fin k → Fin k → ℝ) (z : Fin k → ℝ) : ℝ :=
  σ * (pyramidMatrix p z).det

/-- Gradient of the (affine) pyramid determinant: `pyrDet(e_j) - pyrDet(0)`. -/
noncomputable def pyrGrad (σ : ℝ) (p : Fin k → Fin k → ℝ) (j : Fin k) : ℝ :=
  pyrDet σ p (Pi.single j 1) - pyrDet σ p 0

/-- Minors of the pyramid matrix along the apex column do not depend on the apex. -/
theorem pyramidMatrix_minor (p : Fin k → Fin k → ℝ) (z : Fin k → ℝ) (i : Fin (k + 1)) :
    (pyramidMatrix p z).submatrix i.succAbove Fin.succ =
      (pyramidMatrix p 0).submatrix i.succAbove Fin.succ := by
  ext r c
  simp [pyramidMatrix]

/-- Laplace expansion along the apex column: `det` is affine in the apex. -/
theorem pyramid_det_affine_form (p : Fin k → Fin k → ℝ) :
    ∃ (a : ℝ) (g : Fin k → ℝ), ∀ z, (pyramidMatrix p z).det = a + ∑ j, z j * g j := by
  refine ⟨((pyramidMatrix p 0).submatrix (0 : Fin (k + 1)).succAbove Fin.succ).det,
    fun j => (-1) ^ ((j : ℕ) + 1) * ((pyramidMatrix p 0).submatrix j.succ.succAbove Fin.succ).det,
    fun z => ?_⟩
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [pyramidMatrix_minor p z]
  congr 1
  · simp [pyramidMatrix]
  · apply sum_congr rfl
    intro j _
    simp only [pyramidMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.val_succ]
    ring

/-- `pyrDet σ p z = pyrDet σ p 0 + ∑_j z_j ∇_j`. -/
theorem pyrDet_affine (σ : ℝ) (p : Fin k → Fin k → ℝ) (z : Fin k → ℝ) :
    pyrDet σ p z = pyrDet σ p 0 + ∑ j, z j * pyrGrad σ p j := by
  obtain ⟨a, g, hg⟩ := pyramid_det_affine_form p
  have hsingle : ∀ j, ∑ i, (Pi.single j (1 : ℝ) : Fin k → ℝ) i * g i = g j := by
    intro j
    rw [sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  simp only [pyrGrad, pyrDet, hg, hsingle, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  rw [mul_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

/-- The pyramid determinant vanishes when the apex is a vertex of the simplex. -/
theorem pyrDet_vertex (σ : ℝ) (p : Fin k → Fin k → ℝ) (l : Fin k) : pyrDet σ p (p l) = 0 := by
  unfold pyrDet
  rw [Matrix.det_zero_of_column_eq (Fin.succ_ne_zero l).symm, mul_zero]
  intro r
  simp [pyramidMatrix]

/-! ## Simplicial hull triangulations -/

/-- A triangulation of the boundary of the hull of `Φ` into oriented `(k-1)`-simplices, recorded
through the three algebraic identities used in Theorem A (see the module docstring). -/
structure SimplicialHullTriangulation (Φ : Fin n → Fin k → ℝ) (m : ℕ) where
  /-- Vertex labels of each boundary simplex (`k` labels). -/
  vert : Fin m → Fin k → Fin n
  vert_inj : ∀ f, Function.Injective (vert f)
  /-- Orientation sign of each boundary simplex. -/
  sign : Fin m → ℝ
  sign_pm : ∀ f, sign f = 1 ∨ sign f = -1
  /-- `V = k! · Vol(K)`. -/
  V : ℝ
  V_pos : 0 < V
  volume_cancellation : ∀ z : Fin k → ℝ, ∑ f, pyrDet (sign f) (fun l => Φ (vert f l)) z = V
  outward : ∀ f v, 0 ≤ pyrDet (sign f) (fun l => Φ (vert f l)) (Φ v)
  first_moment : ∀ i j, ∑ f, (-pyrGrad (sign f) (fun l => Φ (vert f l)) i) *
      ∑ l, Φ (vert f l) j = if i = j then V else 0

namespace SimplicialHullTriangulation

variable {Φ : Fin n → Fin k → ℝ} {m : ℕ} (T : SimplicialHullTriangulation Φ m)

/-- Vertex coordinates of a boundary simplex. -/
def simplex (f : Fin m) : Fin k → Fin k → ℝ := fun l => Φ (T.vert f l)

/-- Incidence `#{l : vert f l = u}` (`0` or `1`). -/
def incid (f : Fin m) (u : Fin n) : ℝ := ∑ l, if T.vert f l = u then 1 else 0

/-- Pyramid determinant of boundary simplex `f` with apex `z`. -/
noncomputable def pd (f : Fin m) (z : Fin k → ℝ) : ℝ := pyrDet (T.sign f) (T.simplex f) z

/-- Gradient of the pyramid determinant of boundary simplex `f`. -/
noncomputable def grad (f : Fin m) (i : Fin k) : ℝ := pyrGrad (T.sign f) (T.simplex f) i

theorem incid_nonneg (f : Fin m) (u : Fin n) : 0 ≤ T.incid f u :=
  sum_nonneg fun l _ => by split_ifs <;> norm_num

theorem incid_le_one (f : Fin m) (u : Fin n) : T.incid f u ≤ 1 := by
  unfold incid
  rw [sum_boole]
  have : (univ.filter (fun l => T.vert f l = u)).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact T.vert_inj f (ha.trans hb.symm)
  exact_mod_cast this

theorem sum_incid (f : Fin m) : ∑ u, T.incid f u = k := by
  unfold incid
  rw [sum_comm]
  simp

theorem sum_incid_mul (f : Fin m) (x : Fin n → ℝ) :
    ∑ u, T.incid f u * x u = ∑ l, x (T.vert f l) := by
  unfold incid
  simp only [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_ite_eq]
  simp

theorem incid_pd_vertex (f : Fin m) (u : Fin n) : T.incid f u * T.pd f (Φ u) = 0 := by
  by_cases h : ∃ l, T.vert f l = u
  · obtain ⟨l, hl⟩ := h
    have : T.pd f (Φ u) = 0 := by
      unfold pd simplex
      rw [← hl]
      exact pyrDet_vertex _ _ l
    rw [this, mul_zero]
  · push Not at h
    have : T.incid f u = 0 := by
      unfold incid
      exact sum_eq_zero fun l _ => by rw [ite_eq_right (h l)]
    rw [this, zero_mul]

theorem pd_sum (z : Fin k → ℝ) : ∑ f, T.pd f z = T.V := T.volume_cancellation z

theorem pd_nonneg (f : Fin m) (v : Fin n) : 0 ≤ T.pd f (Φ v) := T.outward f v

theorem grad_first_moment (i j : Fin k) :
    ∑ f, -T.grad f i * ∑ l, Φ (T.vert f l) j = if i = j then T.V else 0 := T.first_moment i j

theorem grad_eq (f : Fin m) (i : Fin k) : T.grad f i = T.pd f (Pi.single i 1) - T.pd f 0 := rfl

/-- `∑_Δ ∇pyrDet_Δ = 0` (from signed-volume cancellation). -/
theorem sum_grad (i : Fin k) : ∑ f, T.grad f i = 0 := by
  simp only [grad_eq, sum_sub_distrib, T.pd_sum, sub_self]

/-- The hull vectors `β_u = V⁻¹ ∑_{Δ ∋ u} (-∇pyrDet_Δ)`. -/
noncomputable def hullB (u : Fin n) (i : Fin k) : ℝ :=
  (1 / T.V) * ∑ f, T.incid f u * (-T.grad f i)

/-- The hull vectors form a dual frame of `Φ` (`Bᵀ 1 = 0`, `Bᵀ Φ = I`). -/
noncomputable def hullDualFrame : DualFrame Φ where
  B := T.hullB
  sum_zero := by
    intro i
    unfold hullB
    have e : ∀ f, ∑ u, T.incid f u * -T.grad f i = -(k * T.grad f i) := fun f => by
      rw [← sum_mul, T.sum_incid]; ring
    rw [← mul_sum, sum_comm, sum_congr rfl (fun f _ => e f), sum_neg_distrib, ← mul_sum,
      T.sum_grad]
    ring
  biorth := by
    intro i j
    unfold hullB
    have e : ∀ f, ∑ u, 1 / T.V * (T.incid f u * -T.grad f i * Φ u j)
        = 1 / T.V * (-T.grad f i * ∑ l, Φ (T.vert f l) j) := by
      intro f
      rw [← T.sum_incid_mul f (fun u => Φ u j), mul_sum, mul_sum]
      apply sum_congr rfl; intro u _; ring
    have h1 : ∀ u, 1 / T.V * (∑ f, T.incid f u * -T.grad f i) * Φ u j
        = ∑ f, 1 / T.V * (T.incid f u * -T.grad f i * Φ u j) := fun u => by
      rw [mul_sum, sum_mul]; apply sum_congr rfl; intro f _; ring
    rw [sum_congr rfl (fun u _ => h1 u), sum_comm, sum_congr rfl (fun f _ => e f), ← mul_sum]
    rw [T.grad_first_moment i j]
    have hV := T.V_pos.ne'
    split_ifs
    · field_simp
    · simp

/-- **Pyramid-volume formula**: `Θ_uv = V⁻¹ ∑_{Δ ∋ u} pyrDet_Δ(Φ_v)`. -/
theorem hullTheta_eq (u v : Fin n) :
    frameTheta Φ T.hullB u v = (1 / T.V) * ∑ f, T.incid f u * T.pd f (Φ v) := by
  unfold frameTheta hullB
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  have hv := pyrDet_affine (T.sign f) (T.simplex f) (Φ v)
  have hu := pyrDet_affine (T.sign f) (T.simplex f) (Φ u)
  have h0 := T.incid_pd_vertex f u
  unfold pd at h0 ⊢
  rw [hv]
  rw [hu] at h0
  unfold grad
  have e : ∑ x, 1 / T.V * (T.incid f u * -pyrGrad (T.sign f) (T.simplex f) x) * (Φ u x - Φ v x)
      = 1 / T.V * (T.incid f u * (∑ x, Φ v x * pyrGrad (T.sign f) (T.simplex f) x
          - ∑ x, Φ u x * pyrGrad (T.sign f) (T.simplex f) x)) := by
    rw [← sum_sub_distrib, mul_sum, mul_sum]
    apply sum_congr rfl; intro x _; ring
  rw [e]
  have h0' : T.incid f u * pyrDet (T.sign f) (T.simplex f) 0 =
      -(T.incid f u * ∑ x, Φ u x * pyrGrad (T.sign f) (T.simplex f) x) := by
    rw [mul_add] at h0; linarith
  rw [mul_sub, mul_add, h0']
  ring

theorem hullTheta_nonneg (u v : Fin n) : 0 ≤ frameTheta Φ T.hullB u v := by
  rw [T.hullTheta_eq]
  have hV := T.V_pos
  apply mul_nonneg (by positivity)
  exact sum_nonneg fun f _ => mul_nonneg (T.incid_nonneg f u) (T.pd_nonneg f v)

theorem hullTheta_le_one (u v : Fin n) : frameTheta Φ T.hullB u v ≤ 1 := by
  rw [T.hullTheta_eq]
  have hV := T.V_pos
  have hsum : ∑ f, T.incid f u * T.pd f (Φ v) ≤ T.V := by
    calc ∑ f, T.incid f u * T.pd f (Φ v) ≤ ∑ f, T.pd f (Φ v) :=
          sum_le_sum fun f _ => by
            have := T.incid_le_one f u
            have := T.pd_nonneg f v
            nlinarith
      _ = T.V := T.pd_sum (Φ v)
  calc 1 / T.V * ∑ f, T.incid f u * T.pd f (Φ v) ≤ 1 / T.V * T.V :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

/-- **Theorem A (hull frame), conditional on a `SimplicialHullTriangulation`.**  The hull vectors
form a dual frame of `Φ`, `0 ≤ Θ ≤ 1`, and `Θ` is given by the pyramid-volume formula. -/
theorem hull_frame_theorem_A :
    ∃ D : DualFrame Φ, (∀ u v, 0 ≤ frameTheta Φ D.B u v ∧ frameTheta Φ D.B u v ≤ 1) ∧
      ∀ u v, frameTheta Φ D.B u v = (1 / T.V) * ∑ f, T.incid f u * T.pd f (Φ v) :=
  ⟨T.hullDualFrame, fun u v => ⟨T.hullTheta_nonneg u v, T.hullTheta_le_one u v⟩, T.hullTheta_eq⟩

/-- The hull-frame certificate of a triangulated configuration (Theorem A with Lemma 1(c)). -/
noncomputable def hullCertificate : HullFrameCertificate n k :=
  T.hullDualFrame.toCertificate T.hullTheta_nonneg T.hullTheta_le_one

theorem hullCertificate_Θ : T.hullCertificate.Θ = frameTheta Φ T.hullB := rfl

/-- **Theorem B, end to end (conditional on the triangulation).**  For every real `W` and every
real `k`-dimensional solution of `L(W) Φ = Φ M + 1 γ` whose configuration carries a simplicial hull
triangulation: `tr M ≤ ∑_v T_k((W u v)_{u ≠ v})`. -/
theorem directed_grone_merris_of_triangulation (T : SimplicialHullTriangulation Φ m) (W : Fin n → Fin n → ℝ) (M : Fin k → Fin k → ℝ)
    (γ : Fin k → ℝ) (hinv : ∀ u i, ∑ v, W u v * (Φ u i - Φ v i) = ∑ j, Φ u j * M j i + γ i) :
    ∑ i, M i i ≤ ∑ v, topKOn (univ.erase v) k (fun u => W u v) :=
  directed_grone_merris_from_hull_frame T.hullCertificate W _
    (T.hullDualFrame.trace_identity W M γ hinv)

/-- **Theorem B(a) lower half, end to end.** -/
theorem directed_grone_merris_lower_of_triangulation (T : SimplicialHullTriangulation Φ m) (W : Fin n → Fin n → ℝ)
    (M : Fin k → Fin k → ℝ) (γ : Fin k → ℝ)
    (hinv : ∀ u i, ∑ v, W u v * (Φ u i - Φ v i) = ∑ j, Φ u j * M j i + γ i) :
    ∑ v, -topKOn (univ.erase v) k (fun u => -W u v) ≤ ∑ i, M i i :=
  directed_grone_merris_lower_from_hull_frame T.hullCertificate W _
    (T.hullDualFrame.trace_identity W M γ hinv)

/-- **Theorem D, end to end (conditional on the triangulation).** -/
theorem directed_brouwer_of_triangulation (T : SimplicialHullTriangulation Φ m) (W : Fin n → Fin n → ℝ) (M : Fin k → Fin k → ℝ)
    (γ : Fin k → ℝ) (hinv : ∀ u i, ∑ v, W u v * (Φ u i - Φ v i) = ∑ j, Φ u j * M j i + γ i) :
    ∑ i, M i i ≤ ∑ p ∈ pairs n, max (max (W p.1 p.2) (W p.2 p.1)) 0 +
      topKOn (pairs n) ((k + 1).choose 2)
        (fun p => min (max (W p.1 p.2) 0) (max (W p.2 p.1) 0)) :=
  directed_brouwer_from_hull_frame T.hullCertificate W _
    (T.hullDualFrame.trace_identity W M γ hinv)

end SimplicialHullTriangulation

/-! ## `k = 1`: every configuration on a line (unconditional) -/

/-- For `k = 1`: `pyrDet σ p z = σ (p_0 - z)`. -/
theorem pyrDet_one (σ : ℝ) (p : Fin 1 → Fin 1 → ℝ) (z : Fin 1 → ℝ) :
    pyrDet σ p z = σ * (p 0 0 - z 0) := by
  simp [pyrDet, pyramidMatrix, Matrix.det_fin_two]

/-- The `k = 1` hull triangulation: the two oriented endpoints `max` (`+1`) and `min` (`-1`) of
any configuration of points on a line with `min < max`. -/
noncomputable def intervalTriangulation (Φ : Fin n → Fin 1 → ℝ) (a b : Fin n)
    (hab : Φ a 0 < Φ b 0) (hmin : ∀ v, Φ a 0 ≤ Φ v 0) (hmax : ∀ v, Φ v 0 ≤ Φ b 0) :
    SimplicialHullTriangulation Φ 2 where
  vert := ![fun _ => b, fun _ => a]
  vert_inj := fun f x y _ => Subsingleton.elim x y
  sign := ![1, -1]
  sign_pm := fun f => by fin_cases f <;> simp
  V := Φ b 0 - Φ a 0
  V_pos := by linarith
  volume_cancellation := fun z => by
    simp [Fin.sum_univ_two, pyrDet_one]
  outward := fun f v => by
    fin_cases f
    · simp [pyrDet_one, hmax v]
    · simp [pyrDet_one, hmin v]
  first_moment := fun i j => by
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    simp [Fin.sum_univ_two, pyrGrad, pyrDet_one]
    ring

/-- **Directed Grone–Merris for `k = 1`, unconditional.**  For every real `W`, every real `μ, γ`
and every nonconstant `φ : Fin n → ℝ` with `L(W) φ = μ φ + γ 1` (i.e. `μ` is a real eigenvalue of
the quotient operator `L̃(W)` with real eigenvector `φ mod 1`):
`μ ≤ ∑_v max_{u ≠ v} W_uv` (`T_1`). -/
theorem directed_grone_merris_k_one (W : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) (μ γ : ℝ)
    (hφ : ∃ a b, φ a ≠ φ b) (hinv : ∀ u, ∑ v, W u v * (φ u - φ v) = μ * φ u + γ) :
    μ ≤ ∑ v, topKOn (univ.erase v) 1 (fun u => W u v) := by
  obtain ⟨a0, b0, hne⟩ := hφ
  have hne' : (univ : Finset (Fin n)).Nonempty := ⟨a0, mem_univ _⟩
  obtain ⟨a, -, ha⟩ := exists_min_image univ φ hne'
  obtain ⟨b, -, hb⟩ := exists_max_image univ φ hne'
  have hab : φ a < φ b := by
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [ha a0 (mem_univ _), hb b0 (mem_univ _)]
    · linarith [ha b0 (mem_univ _), hb a0 (mem_univ _)]
  let Φ : Fin n → Fin 1 → ℝ := fun u _ => φ u
  let T := intervalTriangulation Φ a b hab (fun v => ha v (mem_univ v)) (fun v => hb v (mem_univ v))
  have h := T.directed_grone_merris_of_triangulation W (fun _ _ => μ) (fun _ => γ)
    (fun u i => by simp [Φ, hinv u]; ring)
  simpa using h

/-- **Directed Grone–Merris lower bound for `k = 1`, unconditional**:
`∑_v min_{u ≠ v} W_uv ≤ μ`. -/
theorem directed_grone_merris_lower_k_one (W : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) (μ γ : ℝ)
    (hφ : ∃ a b, φ a ≠ φ b) (hinv : ∀ u, ∑ v, W u v * (φ u - φ v) = μ * φ u + γ) :
    ∑ v, -topKOn (univ.erase v) 1 (fun u => -W u v) ≤ μ := by
  obtain ⟨a0, b0, hne⟩ := hφ
  have hne' : (univ : Finset (Fin n)).Nonempty := ⟨a0, mem_univ _⟩
  obtain ⟨a, -, ha⟩ := exists_min_image univ φ hne'
  obtain ⟨b, -, hb⟩ := exists_max_image univ φ hne'
  have hab : φ a < φ b := by
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [ha a0 (mem_univ _), hb b0 (mem_univ _)]
    · linarith [ha b0 (mem_univ _), hb a0 (mem_univ _)]
  let Φ : Fin n → Fin 1 → ℝ := fun u _ => φ u
  let T := intervalTriangulation Φ a b hab (fun v => ha v (mem_univ v)) (fun v => hb v (mem_univ v))
  have h := T.directed_grone_merris_lower_of_triangulation W (fun _ _ => μ) (fun _ => γ)
    (fun u i => by simp [Φ, hinv u]; ring)
  simpa using h

/-- **Directed Brouwer for `k = 1`, unconditional**:
`μ ≤ ∑_{u<v} max(W_uv, W_vu, 0) + max_{u<v} min(W_uv⁺, W_vu⁺)`. -/
theorem directed_brouwer_k_one (W : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) (μ γ : ℝ)
    (hφ : ∃ a b, φ a ≠ φ b) (hinv : ∀ u, ∑ v, W u v * (φ u - φ v) = μ * φ u + γ) :
    μ ≤ ∑ p ∈ pairs n, max (max (W p.1 p.2) (W p.2 p.1)) 0 +
      topKOn (pairs n) 1 (fun p => min (max (W p.1 p.2) 0) (max (W p.2 p.1) 0)) := by
  obtain ⟨a0, b0, hne⟩ := hφ
  have hne' : (univ : Finset (Fin n)).Nonempty := ⟨a0, mem_univ _⟩
  obtain ⟨a, -, ha⟩ := exists_min_image univ φ hne'
  obtain ⟨b, -, hb⟩ := exists_max_image univ φ hne'
  have hab : φ a < φ b := by
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [ha a0 (mem_univ _), hb b0 (mem_univ _)]
    · linarith [ha b0 (mem_univ _), hb a0 (mem_univ _)]
  let Φ : Fin n → Fin 1 → ℝ := fun u _ => φ u
  let T := intervalTriangulation Φ a b hab (fun v => ha v (mem_univ v)) (fun v => hb v (mem_univ v))
  have h := T.directed_brouwer_of_triangulation W (fun _ _ => μ) (fun _ => γ)
    (fun u i => by simp [Φ, hinv u]; ring)
  simpa using h

/-! ## `k = 2`: concrete polygons (unconditional) -/

/-- For `k = 2`: `pyrDet σ p z = σ · det [[1,1,1],[z, p_0, p_1]]` expanded. -/
theorem pyrDet_two (σ : ℝ) (p : Fin 2 → Fin 2 → ℝ) (z : Fin 2 → ℝ) :
    pyrDet σ p z = σ * ((p 0 0 - z 0) * (p 1 1 - z 1) - (p 1 0 - z 0) * (p 0 1 - z 1)) := by
  rw [pyrDet]
  congr 1
  rw [Matrix.det_fin_three]
  simp [pyramidMatrix]
  ring

/-- Configuration of Example 5.3 of the paper, in affinely equivalent coordinates (the hull frame is
affinely invariant, Remark 4.2): triangle `(0,0), (1,0), (0,1)` and the sink at the centroid
`(1/3, 1/3)`. -/
noncomputable def triangleCentroidConfig : Fin 4 → Fin 2 → ℝ :=
  ![![0, 0], ![1, 0], ![0, 1], ![1/3, 1/3]]

/-- Its hull triangulation: the three counter-clockwise edges. -/
noncomputable def triangleCentroidTriangulation :
    SimplicialHullTriangulation triangleCentroidConfig 3 where
  vert := ![![0, 1], ![1, 2], ![2, 0]]
  vert_inj := fun f => by
    intro x y h
    fin_cases f <;> fin_cases x <;> fin_cases y <;> simp_all
  sign := fun _ => 1
  sign_pm := fun _ => Or.inl rfl
  V := 1
  V_pos := one_pos
  volume_cancellation := fun z => by
    simp [Fin.sum_univ_three, pyrDet_two, triangleCentroidConfig]
    ring
  outward := fun f v => by
    fin_cases f <;> fin_cases v <;> norm_num [pyrDet_two, triangleCentroidConfig]
  first_moment := fun i j => by
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_three, Fin.sum_univ_two, pyrGrad, pyrDet_two, triangleCentroidConfig]

/-- The hull-frame certificate of the worked example equals the explicit witness `witness_4_2`
(triangle arcs `1`, arcs into the sink `2/3`). -/
theorem triangleCentroid_certificate_eq (u v : Fin 4) :
    triangleCentroidTriangulation.hullCertificate.Θ u v = witness_4_2.Θ u v := by
  rw [SimplicialHullTriangulation.hullCertificate_Θ, SimplicialHullTriangulation.hullTheta_eq]
  simp only [SimplicialHullTriangulation.incid, SimplicialHullTriangulation.pd,
    SimplicialHullTriangulation.simplex, Fin.sum_univ_three, Fin.sum_univ_two, pyrDet_two]
  fin_cases u <;> fin_cases v <;>
    norm_num [triangleCentroidTriangulation, triangleCentroidConfig, witness_4_2]

/-- The unit square `(0,0), (1,0), (1,1), (0,1)` (a non-simplex hull). -/
noncomputable def unitSquareConfig : Fin 4 → Fin 2 → ℝ :=
  ![![0, 0], ![1, 0], ![1, 1], ![0, 1]]

/-- Its hull triangulation: the four counter-clockwise edges (`V = 2 · area = 2`). -/
noncomputable def unitSquareTriangulation : SimplicialHullTriangulation unitSquareConfig 4 where
  vert := ![![0, 1], ![1, 2], ![2, 3], ![3, 0]]
  vert_inj := fun f => by
    intro x y h
    fin_cases f <;> fin_cases x <;> fin_cases y <;> simp_all
  sign := fun _ => 1
  sign_pm := fun _ => Or.inl rfl
  V := 2
  V_pos := two_pos
  volume_cancellation := fun z => by
    simp [Fin.sum_univ_four, pyrDet_two, unitSquareConfig]
    ring
  outward := fun f v => by
    fin_cases f <;> fin_cases v <;> norm_num [pyrDet_two, unitSquareConfig]
  first_moment := fun i j => by
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_four, Fin.sum_univ_two, pyrGrad, pyrDet_two, unitSquareConfig]

/-- The unit-square hull-frame certificate (order `2`, `n = 4`). -/
noncomputable def unitSquareCertificate : HullFrameCertificate 4 2 :=
  unitSquareTriangulation.hullCertificate

end DirectedGroneMerris
