module

public import DirectedGroneMerris.HullFrameExistence
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem A for configurations whose convex hull is a simplex, every `k` (Cramer's rule)

If `k + 1` labelled points `Φ_{s 0}, …, Φ_{s k}` are affinely independent (the homogeneous vertex
matrix `A`, column `l = (1, Φ_{s l})`, has `det A ≠ 0`) and **every** configuration point lies in
their single `k`-simplex convex hull (barycentric coordinates `w ≥ 0` with `A w = (1, Φ_v)`; not a
general simplicial polytope), then the `k + 1` facets of the simplex, oriented by `sign(det A) · (-1)^l`,
form a `SimplicialHullTriangulation` (`simplexTriangulation`).  All three structure fields follow:

* the facet pyramid determinant is `(-1)^l · det(A.updateCol l (1, z)) = (-1)^l · cramer A (1, z) l`
  (`pyrDet_simplex_facet`, a cyclic column permutation of sign `(-1)^l`);
* signed-volume cancellation is the first row of `A · cramer A b = det A · b`
  (`∑_l cramer A (1, z) l = det A`);
* outward orientation is `cramer A (A w) = det A · w` with `w ≥ 0`;
* the first-moment identity is the remaining rows of `A · cramer A b = det A · b`.

Consequently Theorem A, Theorems B and D hold **unconditionally** for every configuration whose
convex hull is a `k`-simplex spanned by `k + 1` of its points, in every dimension `k`
(`simplex_hull_certificate`, `directed_grone_merris_of_simplex_hull`,
`directed_brouwer_of_simplex_hull`), and on the simplex vertices the certificate is exactly `J - I`
(`simplexTriangulation_theta_vertices`).
-/

open Finset Matrix Equiv

@[expose] public section

namespace DirectedGroneMerris

variable {n k : ℕ}

/-- Homogeneous vertex matrix of a labelled simplex: column `l` is `(1, Φ_{s l})`. -/
def vertexMatrix (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun r c => Matrix.vecCons 1 (Φ (s c)) r

/-- The facet-`l` pyramid matrix is a column permutation of `A.updateCol l (1, z)`. -/
theorem pyramidMatrix_simplex_facet (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n)
    (l : Fin (k + 1)) (z : Fin k → ℝ) :
    pyramidMatrix (fun c => Φ (s (l.succAbove c))) z =
      ((vertexMatrix Φ s).updateCol l (Matrix.vecCons 1 z)).submatrix id l.cycleRange.symm := by
  ext r c
  induction c using Fin.cases with
  | zero => simp [pyramidMatrix, vertexMatrix]
  | succ c =>
    simp [pyramidMatrix, vertexMatrix, Fin.succAbove_ne l c]

/-- Facet pyramid determinant via Cramer: `det(pyramid) = (-1)^l · cramer A (1, z) l`. -/
theorem det_pyramid_simplex_facet (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n)
    (l : Fin (k + 1)) (z : Fin k → ℝ) :
    (pyramidMatrix (fun c => Φ (s (l.succAbove c))) z).det =
      (-1) ^ (l : ℕ) * cramer (vertexMatrix Φ s) (Matrix.vecCons 1 z) l := by
  rw [pyramidMatrix_simplex_facet, det_permute', cramer_apply, Perm.sign_symm,
    Fin.sign_cycleRange]
  push_cast
  ring

/-- `cramer A (A x) = det A • x`. -/
theorem cramer_mulVec_self {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    cramer A (A *ᵥ x) = A.det • x := by
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

/-- Row `0` of `A · cramer A b = det A · b`: `∑_l cramer A b l = det A · b 0`. -/
theorem sum_cramer_vertexMatrix (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n)
    (b : Fin (k + 1) → ℝ) : ∑ l, cramer (vertexMatrix Φ s) b l = (vertexMatrix Φ s).det * b 0 := by
  have h := congrFun (mulVec_cramer (vertexMatrix Φ s) b) 0
  simpa [Matrix.mulVec, dotProduct, vertexMatrix] using h

/-- Row `j + 1` of `A · cramer A b = det A · b`. -/
theorem sum_cramer_mul_vertexMatrix (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n)
    (b : Fin (k + 1) → ℝ) (j : Fin k) :
    ∑ l, Φ (s l) j * cramer (vertexMatrix Φ s) b l = (vertexMatrix Φ s).det * b j.succ := by
  have h := congrFun (mulVec_cramer (vertexMatrix Φ s) b) j.succ
  simpa [Matrix.mulVec, dotProduct, vertexMatrix] using h

/-- Orientation constant `ε = sign(det A) ∈ {±1}`. -/
noncomputable def simplexOrient (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n) : ℝ :=
  if 0 < (vertexMatrix Φ s).det then 1 else -1

theorem simplexOrient_mul_det (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n) :
    simplexOrient Φ s * (vertexMatrix Φ s).det = |(vertexMatrix Φ s).det| := by
  unfold simplexOrient
  split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · push Not at h
    rw [abs_of_nonpos h]
    ring

theorem neg_one_pow_mul_self' (l : ℕ) : ((-1 : ℝ) ^ l) * ((-1) ^ l) = 1 := by
  rw [← mul_pow]; norm_num

/-- Oriented facet pyramid determinant: `pyrDet (ε (-1)^l) facet_l z = ε · cramer A (1, z) l`. -/
theorem pyrDet_simplex_facet (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n)
    (l : Fin (k + 1)) (z : Fin k → ℝ) :
    pyrDet (simplexOrient Φ s * (-1) ^ (l : ℕ)) (fun c => Φ (s (l.succAbove c))) z =
      simplexOrient Φ s * cramer (vertexMatrix Φ s) (Matrix.vecCons 1 z) l := by
  unfold pyrDet
  rw [det_pyramid_simplex_facet]
  have := neg_one_pow_mul_self' (l : ℕ)
  calc simplexOrient Φ s * (-1) ^ (l : ℕ) *
        ((-1) ^ (l : ℕ) * cramer (vertexMatrix Φ s) (Matrix.vecCons 1 z) l)
      = simplexOrient Φ s * ((-1) ^ (l : ℕ) * (-1) ^ (l : ℕ)) *
          cramer (vertexMatrix Φ s) (Matrix.vecCons 1 z) l := by ring
    _ = _ := by rw [this, mul_one]

theorem vecCons_one_sub (x y : Fin k → ℝ) :
    Matrix.vecCons (1 : ℝ) x - Matrix.vecCons 1 y = Matrix.vecCons 0 (x - y) := by
  ext r
  induction r using Fin.cases with
  | zero => simp
  | succ r => simp

/-- **The simplex triangulation.**  For `k + 1` affinely independent labelled points containing
every configuration point in their convex hull, the `k + 1` oriented facets form a
`SimplicialHullTriangulation` with `V = |det A|`. -/
noncomputable def simplexTriangulation (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n)
    (hs : Function.Injective s) (hdet : (vertexMatrix Φ s).det ≠ 0)
    (hconv : ∀ v, ∃ w : Fin (k + 1) → ℝ, (∀ l, 0 ≤ w l) ∧
      vertexMatrix Φ s *ᵥ w = Matrix.vecCons 1 (Φ v)) :
    SimplicialHullTriangulation Φ (k + 1) where
  vert := fun l c => s (l.succAbove c)
  vert_inj := fun l => hs.comp (Fin.succAbove_right_injective (p := l))
  sign := fun l => simplexOrient Φ s * (-1) ^ (l : ℕ)
  sign_pm := fun l => by
    unfold simplexOrient
    rcases neg_one_pow_eq_or ℝ (l : ℕ) with h | h <;> split_ifs <;> simp [h]
  V := |(vertexMatrix Φ s).det|
  V_pos := abs_pos.mpr hdet
  volume_cancellation := fun z => by
    simp only [pyrDet_simplex_facet, ← mul_sum, sum_cramer_vertexMatrix, Matrix.cons_val_zero,
      mul_one]
    exact simplexOrient_mul_det Φ s
  outward := fun l v => by
    rw [pyrDet_simplex_facet]
    obtain ⟨w, hw0, hw⟩ := hconv v
    rw [← hw, cramer_mulVec_self, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      simplexOrient_mul_det]
    exact mul_nonneg (abs_nonneg _) (hw0 l)
  first_moment := fun i j => by
    have hgrad : ∀ l : Fin (k + 1), pyrGrad (simplexOrient Φ s * (-1) ^ (l : ℕ))
        (fun c => Φ (s (l.succAbove c))) i =
          simplexOrient Φ s * cramer (vertexMatrix Φ s)
            (Matrix.vecCons 0 (Pi.single i 1)) l := by
      intro l
      unfold pyrGrad
      rw [pyrDet_simplex_facet, pyrDet_simplex_facet, ← mul_sub]
      congr 1
      rw [← Pi.sub_apply (cramer _ _) (cramer _ _) l, ← map_sub, vecCons_one_sub, sub_zero]
    have hface : ∀ l : Fin (k + 1), ∑ c, Φ (s (l.succAbove c)) j
        = ∑ l', Φ (s l') j - Φ (s l) j := by
      intro l
      rw [Fin.sum_univ_succAbove (fun l' => Φ (s l') j) l]
      ring
    simp only [hgrad, hface]
    have e : ∀ l : Fin (k + 1),
        -(simplexOrient Φ s * cramer (vertexMatrix Φ s) (Matrix.vecCons 0 (Pi.single i 1)) l) *
          (∑ l', Φ (s l') j - Φ (s l) j)
        = -(simplexOrient Φ s * (∑ l', Φ (s l') j)) *
            cramer (vertexMatrix Φ s) (Matrix.vecCons 0 (Pi.single i 1)) l
          + simplexOrient Φ s * (Φ (s l) j *
            cramer (vertexMatrix Φ s) (Matrix.vecCons 0 (Pi.single i 1)) l) := by
      intro l; ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_cramer_vertexMatrix,
      sum_cramer_mul_vertexMatrix, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_zero, zero_add]
    rw [← mul_assoc, simplexOrient_mul_det, Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

/-- **Theorem A for configurations whose convex hull is a `k`-simplex, every `k`.** -/
noncomputable def simplex_hull_certificate (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n)
    (hs : Function.Injective s) (hdet : (vertexMatrix Φ s).det ≠ 0)
    (hconv : ∀ v, ∃ w : Fin (k + 1) → ℝ, (∀ l, 0 ≤ w l) ∧
      vertexMatrix Φ s *ᵥ w = Matrix.vecCons 1 (Φ v)) : HullFrameCertificate n k :=
  (simplexTriangulation Φ s hs hdet hconv).hullCertificate

/-- **Theorem B, end to end, for eigen-configurations whose convex hull is a `k`-simplex.** -/
theorem directed_grone_merris_of_simplex_hull (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n)
    (hs : Function.Injective s) (hdet : (vertexMatrix Φ s).det ≠ 0)
    (hconv : ∀ v, ∃ w : Fin (k + 1) → ℝ, (∀ l, 0 ≤ w l) ∧
      vertexMatrix Φ s *ᵥ w = Matrix.vecCons 1 (Φ v))
    (W : Fin n → Fin n → ℝ) (M : Fin k → Fin k → ℝ) (γ : Fin k → ℝ)
    (hinv : ∀ u i, ∑ v, W u v * (Φ u i - Φ v i) = ∑ j, Φ u j * M j i + γ i) :
    ∑ i, M i i ≤ ∑ v, topKOn (univ.erase v) k (fun u => W u v) :=
  SimplicialHullTriangulation.directed_grone_merris_of_triangulation
    (simplexTriangulation Φ s hs hdet hconv) W M γ hinv

/-- **Theorem D, end to end, for eigen-configurations whose convex hull is a `k`-simplex.** -/
theorem directed_brouwer_of_simplex_hull (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n)
    (hs : Function.Injective s) (hdet : (vertexMatrix Φ s).det ≠ 0)
    (hconv : ∀ v, ∃ w : Fin (k + 1) → ℝ, (∀ l, 0 ≤ w l) ∧
      vertexMatrix Φ s *ᵥ w = Matrix.vecCons 1 (Φ v))
    (W : Fin n → Fin n → ℝ) (M : Fin k → Fin k → ℝ) (γ : Fin k → ℝ)
    (hinv : ∀ u i, ∑ v, W u v * (Φ u i - Φ v i) = ∑ j, Φ u j * M j i + γ i) :
    ∑ i, M i i ≤ ∑ p ∈ pairs n, max (max (W p.1 p.2) (W p.2 p.1)) 0 +
      topKOn (pairs n) ((k + 1).choose 2)
        (fun p => min (max (W p.1 p.2) 0) (max (W p.2 p.1) 0)) :=
  SimplicialHullTriangulation.directed_brouwer_of_triangulation
    (simplexTriangulation Φ s hs hdet hconv) W M γ hinv

/-- On the simplex vertices the hull frame is `J - I`, the adjacency matrix of `K_{k+1}`
(Remark 4.3 of the paper). -/
theorem simplexTriangulation_theta_vertices (Φ : Fin n → Fin k → ℝ) (s : Fin (k + 1) → Fin n)
    (hs : Function.Injective s) (hdet : (vertexMatrix Φ s).det ≠ 0)
    (hconv : ∀ v, ∃ w : Fin (k + 1) → ℝ, (∀ l, 0 ≤ w l) ∧
      vertexMatrix Φ s *ᵥ w = Matrix.vecCons 1 (Φ v)) (a b : Fin (k + 1)) :
    (simplex_hull_certificate Φ s hs hdet hconv).Θ (s a) (s b) = if a = b then 0 else 1 := by
  have hcol : vertexMatrix Φ s *ᵥ Pi.single b 1 = Matrix.vecCons 1 (Φ (s b)) := by
    ext r
    simp [Matrix.mulVec, dotProduct, vertexMatrix, Pi.single_apply]
  have hpd : ∀ l, (simplexTriangulation Φ s hs hdet hconv).pd l (Φ (s b)) =
      |(vertexMatrix Φ s).det| * if l = b then 1 else 0 := by
    intro l
    have h : (simplexTriangulation Φ s hs hdet hconv).pd l (Φ (s b)) =
        simplexOrient Φ s * cramer (vertexMatrix Φ s) (Matrix.vecCons 1 (Φ (s b))) l :=
      pyrDet_simplex_facet Φ s l (Φ (s b))
    rw [h, ← hcol, cramer_mulVec_self, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      simplexOrient_mul_det, Pi.single_apply]
  have hinc : ∀ l, (simplexTriangulation Φ s hs hdet hconv).incid l (s a) =
      if l = a then 0 else 1 := by
    intro l
    have h : (simplexTriangulation Φ s hs hdet hconv).incid l (s a) =
        ∑ c, if s (l.succAbove c) = s a then (1 : ℝ) else 0 := rfl
    rw [h]
    simp only [hs.eq_iff]
    by_cases hla : l = a
    · subst hla
      simp [Fin.succAbove_ne]
    · obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (Ne.symm hla)
      rw [ite_eq_right hla, sum_eq_single c]
      · simp [hc]
      · intro c' _ hc'
        rw [ite_eq_right]
        intro h
        exact hc' (Fin.succAbove_right_injective (h.trans hc.symm))
      · simp
  have hV : (simplexTriangulation Φ s hs hdet hconv).V = |(vertexMatrix Φ s).det| := rfl
  have hV0 : |(vertexMatrix Φ s).det| ≠ 0 := abs_ne_zero.mpr hdet
  show frameTheta Φ (simplexTriangulation Φ s hs hdet hconv).hullB (s a) (s b) = _
  rw [SimplicialHullTriangulation.hullTheta_eq, hV]
  simp only [hpd, hinc]
  rw [sum_eq_single b]
  · by_cases hab : a = b
    · subst hab
      simp
    · rw [ite_eq_right (Ne.symm hab), ite_eq_right hab]
      simp only [ite_true, one_mul, mul_one]
      field_simp
  · intro l _ hlb
    simp [hlb]
  · simp

end DirectedGroneMerris
