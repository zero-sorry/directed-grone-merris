module

public import DirectedGroneMerris.HullFrameExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# End-to-end non-vacuity: Example 5.3 of the paper

The digraph `0 → 1 → 2 → 0` plus the arcs `0, 1, 2 → 3`, with `k = 2`.  The top eigenvalue pair
`(5 ± i√3)/2` spans a real invariant plane; in coordinates (an affine image of the coordinates
used in the paper) the triangle vertices sit at `(0,0), (1,0), (0,1)` and the sink at the centroid
`(1/3, 1/3)` (`triangleCentroidConfig`).

We exhibit `M = [[3, -1], [1, 2]]` (characteristic polynomial `X² - 5X + 7`, roots `(5 ± i√3)/2`)
and `γ = (-4/3, -1/3)` with `L(A) Φ = Φ M + 1 γ` (`worked_invariant`), so the **end-to-end**
Theorem B of `HullFrameExistence.lean` applies to an actual eigen-configuration, and it is
**tight** here: `tr M = 5 = ∑_v T_2((A_uv)_{u ≠ v})` (`worked_example_tight`).
-/

open Finset

@[expose] public section

namespace DirectedGroneMerris

/-- Adjacency of the worked-example digraph (`A u v = 1` for the arc `u → v`). -/
noncomputable def workedA : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 0, 1], ![0, 0, 1, 1], ![1, 0, 0, 1], ![0, 0, 0, 0]]

/-- The restriction of the Laplacian to the top invariant plane, in the coordinates `Φ`. -/
noncomputable def workedM : Fin 2 → Fin 2 → ℝ := ![![3, -1], ![1, 2]]

noncomputable def workedγ : Fin 2 → ℝ := ![-4/3, -1/3]

/-- `L(A) Φ = Φ M + 1 γ` for the triangle-with-centroid configuration. -/
theorem worked_invariant (u : Fin 4) (i : Fin 2) :
    ∑ v, workedA u v * (triangleCentroidConfig u i - triangleCentroidConfig v i) =
      ∑ j, triangleCentroidConfig u j * workedM j i + workedγ i := by
  fin_cases u <;> fin_cases i <;>
    norm_num [Fin.sum_univ_four, Fin.sum_univ_two, workedA, triangleCentroidConfig, workedM,
      workedγ]

/-- `tr M = 5 = S_2`. -/
theorem worked_trace : ∑ i, workedM i i = 5 := by
  norm_num [Fin.sum_univ_two, workedM]

/-- `det(X I - M)` evaluated: `tr M = 5`, `det M = 7` (so the spectrum is `(5 ± i√3)/2`). -/
theorem worked_det : workedM 0 0 * workedM 1 1 - workedM 0 1 * workedM 1 0 = 7 := by
  norm_num [workedM]

/-- The end-to-end directed Grone–Merris bound applied to the worked example. -/
theorem worked_example_grone_merris :
    (5 : ℝ) ≤ ∑ v, topKOn (univ.erase v) 2 (fun u => workedA u v) := by
  have h := triangleCentroidTriangulation.directed_grone_merris_of_triangulation workedA workedM
    workedγ worked_invariant
  rwa [worked_trace] at h

/-- The bound is attained: `∑_v T_2((A_uv)_{u ≠ v}) = 5 = tr M` (an equality case of (1)). -/
theorem worked_example_tight :
    ∑ v, topKOn (univ.erase v) 2 (fun u => workedA u v) = 5 := by
  refine le_antisymm ?_ worked_example_grone_merris
  have hcol : ∀ v : Fin 4, topKOn (univ.erase v) 2 (fun u => workedA u v) ≤
      min (2 : ℝ) (∑ u ∈ univ.erase v, workedA u v) := by
    intro v
    apply topKOn_le_min_of_zero_one
    · intro u _
      fin_cases u <;> fin_cases v <;> norm_num [workedA]
    · rw [card_erase_of_mem (mem_univ v)]
      simp
  have hsum : ∑ v : Fin 4, min (2 : ℝ) (∑ u ∈ univ.erase v, workedA u v) = 5 := by
    simp only [sum_erase_eq_sub (mem_univ _), Fin.sum_univ_four]
    norm_num [workedA]
  calc ∑ v, topKOn (univ.erase v) 2 (fun u => workedA u v)
      ≤ ∑ v : Fin 4, min (2 : ℝ) (∑ u ∈ univ.erase v, workedA u v) := sum_le_sum fun v _ => hcol v
    _ = 5 := hsum

/-- The end-to-end directed Brouwer bound applied to the worked example (an oriented graph: the
bound is the number of adjacent pairs, `6`). -/
theorem worked_example_brouwer :
    (5 : ℝ) ≤ ∑ p ∈ pairs 4, max (max (workedA p.1 p.2) (workedA p.2 p.1)) 0 +
      topKOn (pairs 4) ((2 + 1).choose 2)
        (fun p => min (max (workedA p.1 p.2) 0) (max (workedA p.2 p.1) 0)) := by
  have h := triangleCentroidTriangulation.directed_brouwer_of_triangulation workedA workedM
    workedγ worked_invariant
  rwa [worked_trace] at h

end DirectedGroneMerris
