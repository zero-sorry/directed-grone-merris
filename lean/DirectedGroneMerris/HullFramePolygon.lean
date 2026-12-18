module

public import DirectedGroneMerris.HullFrameExistence
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Theorem A for every convex polygon hull (`k = 2`)

Let the hull vertices of a planar configuration `Φ : Fin n → Fin 2 → ℝ` be listed counter-clockwise
by an injective cyclic sequence `c : Fin (p + 2) → Fin n` (edges `c f → c (f + 1)`), such that every
configuration point lies weakly to the left of every directed edge (`hleft`), with positive shoelace
sum `V = ∑_f (Φ_{c f} × Φ_{c (f+1)}) = 2 · area`.  Then the edges form a
`SimplicialHullTriangulation` (`convexPolygonTriangulation`): signed-volume cancellation and the
first-moment identity reduce to cyclic telescoping sums (`sum_rotate_sub`), and outward orientation
is `hleft`.  Hence Theorem A, B and D hold for every eigen-configuration of dimension `2` whose
hull is a convex polygon presented by its counter-clockwise hull cycle.

The hypothesis kept here is the presentation of the hull itself (the cyclic order of the extreme
points and the left-turn condition); producing that order from an arbitrary finite planar point set
(a planar convex-hull algorithm) is not formalized.
-/

open Finset

@[expose] public section

namespace DirectedGroneMerris

variable {n : ℕ}

/-- `(a - z) × (b - z)`: twice the signed area of the triangle `(z, a, b)`. -/
def cross2 (a b z : Fin 2 → ℝ) : ℝ := (a 0 - z 0) * (b 1 - z 1) - (b 0 - z 0) * (a 1 - z 1)

/-- Cyclic telescoping: `∑_f (B (f + 1) - B f) = 0`. -/
theorem sum_rotate_sub {m : ℕ} (B : Fin m → ℝ) : ∑ f, (B (finRotate m f) - B f) = 0 := by
  rw [sum_sub_distrib, Equiv.sum_comp (finRotate m) B, sub_self]

theorem finRotate_ne_self {p : ℕ} (f : Fin (p + 2)) : finRotate (p + 2) f ≠ f := by
  rw [finRotate_apply]
  intro h
  have h' := congrArg (fun x => x - f) h
  simp at h'

/-- **Convex-polygon hull triangulation (`k = 2`).** -/
noncomputable def convexPolygonTriangulation {p : ℕ} (Φ : Fin n → Fin 2 → ℝ)
    (c : Fin (p + 2) → Fin n) (hc : Function.Injective c)
    (hleft : ∀ f v, 0 ≤ cross2 (Φ (c f)) (Φ (c (finRotate (p + 2) f))) (Φ v))
    (hV : 0 < ∑ f, cross2 (Φ (c f)) (Φ (c (finRotate (p + 2) f))) 0) :
    SimplicialHullTriangulation Φ (p + 2) where
  vert := fun f => ![c f, c (finRotate (p + 2) f)]
  vert_inj := fun f => by
    intro x y hxy
    have hne : c f ≠ c (finRotate (p + 2) f) := fun h => finRotate_ne_self f (hc h).symm
    fin_cases x <;> fin_cases y <;> simp_all
  sign := fun _ => 1
  sign_pm := fun _ => Or.inl rfl
  V := ∑ f, cross2 (Φ (c f)) (Φ (c (finRotate (p + 2) f))) 0
  V_pos := hV
  volume_cancellation := fun z => by
    have e : ∀ f, pyrDet 1 (fun l => Φ (![c f, c (finRotate (p + 2) f)] l)) z =
        cross2 (Φ (c f)) (Φ (c (finRotate (p + 2) f))) 0 +
          ((Φ (c (finRotate (p + 2) f)) 0 * z 1 - Φ (c (finRotate (p + 2) f)) 1 * z 0) -
            (Φ (c f) 0 * z 1 - Φ (c f) 1 * z 0)) := by
      intro f
      rw [pyrDet_two]
      simp [cross2]
      ring
    simp only [e, sum_add_distrib]
    rw [sum_rotate_sub (fun f => Φ (c f) 0 * z 1 - Φ (c f) 1 * z 0), add_zero]
  outward := fun f v => by
    rw [pyrDet_two]
    have := hleft f v
    simp only [cross2] at this
    simpa using this
  first_moment := fun i j => by
    -- the gradient of the edge pyramid determinant is `(-(q₁ - p₁), q₀ - p₀)`
    have hg : ∀ f, -pyrGrad 1 (fun l => Φ (![c f, c (finRotate (p + 2) f)] l)) i =
        (if i = 0 then Φ (c (finRotate (p + 2) f)) 1 - Φ (c f) 1
          else -(Φ (c (finRotate (p + 2) f)) 0 - Φ (c f) 0)) := by
      intro f
      unfold pyrGrad
      rw [pyrDet_two, pyrDet_two]
      fin_cases i <;> simp <;> ring
    simp only [hg, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    set P : Fin (p + 2) → Fin 2 → ℝ := fun f => Φ (c f) with hP
    set Q : Fin (p + 2) → Fin 2 → ℝ := fun f => Φ (c (finRotate (p + 2) f)) with hQ
    have hcr : ∀ f, cross2 (Φ (c f)) (Φ (c (finRotate (p + 2) f))) 0
        = P f 0 * Q f 1 - Q f 0 * P f 1 := fun f => by simp [cross2, hP, hQ]
    simp only [hcr]
    fin_cases i <;> fin_cases j
    · -- (0,0): ∑ (q₁ - p₁)(p₀ + q₀) = V
      have ht := sum_rotate_sub (fun f => P f 0 * P f 1)
      simp only [hQ, hP] at ht ⊢
      simp only [Fin.zero_eta, Fin.isValue, ite_true]
      rw [← sub_eq_zero, ← sum_sub_distrib, ← ht]
      apply sum_congr rfl; intro f _; ring
    · -- (0,1): ∑ (q₁ - p₁)(p₁ + q₁) = 0
      have ht := sum_rotate_sub (fun f => P f 1 * P f 1)
      simp only [hQ, hP] at ht ⊢
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, ite_true, zero_ne_one, ite_false]
      rw [← ht]
      apply sum_congr rfl; intro f _; ring
    · -- (1,0): ∑ -(q₀ - p₀)(p₀ + q₀) = 0
      have ht := sum_rotate_sub (fun f => P f 0 * P f 0)
      simp only [hQ, hP] at ht ⊢
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, one_ne_zero, ite_false]
      rw [← neg_eq_zero, ← sum_neg_distrib, ← ht]
      apply sum_congr rfl; intro f _; ring
    · -- (1,1): ∑ -(q₀ - p₀)(p₁ + q₁) = V
      have ht := sum_rotate_sub (fun f => P f 0 * P f 1)
      simp only [hQ, hP] at ht ⊢
      simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ite_false, ite_true]
      rw [← sub_eq_zero, ← sum_sub_distrib, ← neg_eq_zero, ← sum_neg_distrib, ← ht]
      apply sum_congr rfl; intro f _; ring

/-- **Theorem B, end to end, for every convex-polygon eigen-configuration (`k = 2`).** -/
theorem directed_grone_merris_of_convex_polygon {p : ℕ} (Φ : Fin n → Fin 2 → ℝ)
    (c : Fin (p + 2) → Fin n) (hc : Function.Injective c)
    (hleft : ∀ f v, 0 ≤ cross2 (Φ (c f)) (Φ (c (finRotate (p + 2) f))) (Φ v))
    (hV : 0 < ∑ f, cross2 (Φ (c f)) (Φ (c (finRotate (p + 2) f))) 0)
    (W : Fin n → Fin n → ℝ) (M : Fin 2 → Fin 2 → ℝ) (γ : Fin 2 → ℝ)
    (hinv : ∀ u i, ∑ v, W u v * (Φ u i - Φ v i) = ∑ j, Φ u j * M j i + γ i) :
    ∑ i, M i i ≤ ∑ v, topKOn (univ.erase v) 2 (fun u => W u v) :=
  SimplicialHullTriangulation.directed_grone_merris_of_triangulation
    (convexPolygonTriangulation Φ c hc hleft hV) W M γ hinv

/-- **Theorem D, end to end, for every convex-polygon eigen-configuration (`k = 2`).** -/
theorem directed_brouwer_of_convex_polygon {p : ℕ} (Φ : Fin n → Fin 2 → ℝ)
    (c : Fin (p + 2) → Fin n) (hc : Function.Injective c)
    (hleft : ∀ f v, 0 ≤ cross2 (Φ (c f)) (Φ (c (finRotate (p + 2) f))) (Φ v))
    (hV : 0 < ∑ f, cross2 (Φ (c f)) (Φ (c (finRotate (p + 2) f))) 0)
    (W : Fin n → Fin n → ℝ) (M : Fin 2 → Fin 2 → ℝ) (γ : Fin 2 → ℝ)
    (hinv : ∀ u i, ∑ v, W u v * (Φ u i - Φ v i) = ∑ j, Φ u j * M j i + γ i) :
    ∑ i, M i i ≤ ∑ p ∈ pairs n, max (max (W p.1 p.2) (W p.2 p.1)) 0 +
      topKOn (pairs n) ((2 + 1).choose 2)
        (fun p => min (max (W p.1 p.2) 0) (max (W p.2 p.1) 0)) :=
  SimplicialHullTriangulation.directed_brouwer_of_triangulation
    (convexPolygonTriangulation Φ c hc hleft hV) W M γ hinv

/-- Non-vacuity of the convex-polygon hypotheses: the unit square presented by its
counter-clockwise hull cycle `0 → 1 → 2 → 3 → 0`. -/
noncomputable def unitSquarePolygonTriangulation : SimplicialHullTriangulation unitSquareConfig 4 :=
  convexPolygonTriangulation (p := 2) unitSquareConfig id Function.injective_id
    (fun f v => by
      fin_cases f <;> fin_cases v <;> norm_num [cross2, unitSquareConfig, finRotate_apply])
    (by rw [Fin.sum_univ_four]; norm_num [cross2, unitSquareConfig, finRotate_apply])

end DirectedGroneMerris
