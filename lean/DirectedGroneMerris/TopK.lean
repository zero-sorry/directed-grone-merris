module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Top-`k` sums and the fractional top-`k` bound

For a finite index set `s` and real weights `c`, `topKOn s k c` is the sum of the `k`
largest values of `c` on `s` (written `T_k(c)` in the paper), formulated as the
maximum of `∑ u ∈ t, c u` over the `k`-element subsets `t ⊆ s`.

The main result, `topK_weighted_bound`, is the hypersimplex bound used column by column in the
directed Grone–Merris theorem: for `0 ≤ θ ≤ 1` on `s` with `∑ θ = k`,
`∑ u ∈ s, c u * θ u ≤ T_k(c)`, for arbitrary (signed) real weights `c`.

The proof is a threshold/exchange argument: a maximizing `k`-subset `t` dominates its
complement pointwise, so with `τ = min_{u ∈ t} c u` every term can be compared against `τ`.

All declarations are `0 sorry`, standard axioms only.
-/

open Finset

@[expose] public section

namespace DirectedGroneMerris

variable {ι : Type*}

/-- `topKOn s k c`: the sum of the `k` largest values of `c` on `s`, i.e. the maximum of
`∑ u ∈ t, c u` over `k`-element subsets `t ⊆ s`.  When `k > s.card` there is no such subset and
the value is the junk value `0`; every theorem below that uses `topKOn` either assumes or
derives `k ≤ s.card`. -/
noncomputable def topKOn (s : Finset ι) (k : ℕ) (c : ι → ℝ) : ℝ :=
  if h : (s.powersetCard k).Nonempty then (s.powersetCard k).sup' h (fun t => ∑ u ∈ t, c u)
  else 0

/-- Every `k`-subset sum is at most `topKOn`. -/
theorem sum_le_topKOn {s t : Finset ι} {k : ℕ} (c : ι → ℝ) (hts : t ⊆ s) (htk : t.card = k) :
    ∑ u ∈ t, c u ≤ topKOn s k c := by
  have hmem : t ∈ s.powersetCard k := mem_powersetCard.2 ⟨hts, htk⟩
  unfold topKOn
  rw [dite_eq_left ⟨t, hmem⟩]
  exact le_sup' (fun t => ∑ u ∈ t, c u) hmem

/-- `topKOn` is attained by some `k`-subset when `k ≤ s.card`. -/
theorem exists_topKOn_eq {s : Finset ι} {k : ℕ} (c : ι → ℝ) (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ ∑ u ∈ t, c u = topKOn s k c := by
  have hne : (s.powersetCard k).Nonempty := powersetCard_nonempty.2 hk
  obtain ⟨t, ht, hmax⟩ := exists_max_image (s.powersetCard k) (fun t => ∑ u ∈ t, c u) hne
  rw [mem_powersetCard] at ht
  refine ⟨t, ht.1, ht.2, le_antisymm (sum_le_topKOn c ht.1 ht.2) ?_⟩
  unfold topKOn
  rw [dite_eq_left hne]
  exact sup'_le hne _ hmax

/-- `topKOn` is bounded above by any bound on all `k`-subset sums (when `k ≤ s.card`). -/
theorem topKOn_le_of_forall {s : Finset ι} {k : ℕ} (c : ι → ℝ) (hk : k ≤ s.card) {B : ℝ}
    (hB : ∀ t ⊆ s, t.card = k → ∑ u ∈ t, c u ≤ B) : topKOn s k c ≤ B := by
  obtain ⟨t, hts, htk, heq⟩ := exists_topKOn_eq c hk
  rw [← heq]
  exact hB t hts htk

/-- `T_0 = 0`. -/
@[simp] theorem topKOn_zero (s : Finset ι) (c : ι → ℝ) : topKOn s 0 c = 0 := by
  obtain ⟨t, -, ht0, heq⟩ := exists_topKOn_eq (s := s) c (Nat.zero_le _)
  rw [← heq, card_eq_zero.mp ht0, sum_empty]

/-- Exchange property of a maximizing `k`-subset: it dominates its complement pointwise. -/
theorem exists_threshold [DecidableEq ι] {s : Finset ι} {k : ℕ} (c : ι → ℝ) (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ ∑ u ∈ t, c u = topKOn s k c ∧
      ∀ a ∈ t, ∀ b ∈ s, b ∉ t → c b ≤ c a := by
  obtain ⟨t, hts, htk, heq⟩ := exists_topKOn_eq c hk
  refine ⟨t, hts, htk, heq, fun a ha b hb hbt => ?_⟩
  by_contra hle
  have hlt := lt_of_not_ge hle
  have hbt' : b ∉ t.erase a := fun h => hbt (mem_of_mem_erase h)
  have hpos : 0 < t.card := card_pos.mpr ⟨a, ha⟩
  have hsub : insert b (t.erase a) ⊆ s := insert_subset hb ((erase_subset a t).trans hts)
  have hcard : (insert b (t.erase a)).card = k := by
    rw [card_insert_of_notMem hbt', card_erase_of_mem ha]
    omega
  have hsum : ∑ u ∈ insert b (t.erase a), c u = ∑ u ∈ t, c u - c a + c b := by
    rw [sum_insert hbt', ← add_sum_erase t c ha]
    ring
  have := sum_le_topKOn c hsub hcard
  linarith

/-- Core threshold estimate: for `1 ≤ k ≤ s.card` and `0 ≤ θ ≤ 1` on `s` there is a value
`τ = c a` (`a ∈ s`) with `∑ c θ ≤ T_k(c) + τ (∑ θ - k)`. -/
theorem weighted_sum_le_topKOn_add [DecidableEq ι] {s : Finset ι} {k : ℕ} (c θ : ι → ℝ) (hk : 1 ≤ k)
    (hks : k ≤ s.card) (h0 : ∀ u ∈ s, 0 ≤ θ u) (h1 : ∀ u ∈ s, θ u ≤ 1) :
    ∃ a ∈ s, ∑ u ∈ s, c u * θ u ≤ topKOn s k c + c a * (∑ u ∈ s, θ u - k) := by
  obtain ⟨t, hts, htk, heq, hexch⟩ := exists_threshold c hks
  have htne : t.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, hamin⟩ := exists_min_image t c htne
  refine ⟨a, hts ha, ?_⟩
  have hsplit : ∀ f : ι → ℝ, ∑ u ∈ s, f u = ∑ u ∈ t, f u + ∑ u ∈ s \ t, f u := fun f => by
    rw [add_comm, sum_sdiff hts]
  have hT : ∑ u ∈ t, c u * θ u ≤ ∑ u ∈ t, c u - c a * ∑ u ∈ t, (1 - θ u) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro u hu
    have h1u := h1 u (hts hu)
    have hcu := hamin u hu
    nlinarith
  have hS : ∑ u ∈ s \ t, c u * θ u ≤ c a * ∑ u ∈ s \ t, θ u := by
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    rw [mem_sdiff] at hu
    have hcu := hexch a ha u hu.1 hu.2
    have h0u := h0 u hu.1
    nlinarith
  have h1t : ∑ u ∈ t, (1 - θ u) = k - ∑ u ∈ t, θ u := by
    rw [sum_sub_distrib, sum_const, htk]
    simp
  rw [h1t] at hT
  rw [hsplit (fun u => c u * θ u), hsplit θ, ← heq]
  have hexp : c a * (∑ u ∈ t, θ u + ∑ u ∈ s \ t, θ u - k)
      = c a * ∑ u ∈ t, θ u + c a * ∑ u ∈ s \ t, θ u - c a * k := by ring
  have hexp2 : c a * (k - ∑ u ∈ t, θ u) = c a * k - c a * ∑ u ∈ t, θ u := by ring
  linarith

/-- A fractional weight vector with `0 ≤ θ ≤ 1` and `∑ θ = k` forces `k ≤ s.card`. -/
theorem card_ge_of_sum_eq {s : Finset ι} {k : ℕ} (θ : ι → ℝ) (h1 : ∀ u ∈ s, θ u ≤ 1)
    (hsum : ∑ u ∈ s, θ u = k) : k ≤ s.card := by
  have : (k : ℝ) ≤ s.card := by
    rw [← hsum]
    calc ∑ u ∈ s, θ u ≤ ∑ _u ∈ s, (1 : ℝ) := sum_le_sum h1
      _ = s.card := by simp
  exact_mod_cast this

/-- If `0 ≤ θ` on `s` and `∑ θ ≤ 0`, then `θ = 0` on `s`. -/
theorem eq_zero_of_sum_nonpos {s : Finset ι} (θ : ι → ℝ) (h0 : ∀ u ∈ s, 0 ≤ θ u)
    (hsum : ∑ u ∈ s, θ u ≤ 0) : ∀ u ∈ s, θ u = 0 := by
  have h : ∑ u ∈ s, θ u = 0 := le_antisymm hsum (sum_nonneg h0)
  exact (sum_eq_zero_iff_of_nonneg h0).1 h

/-- **Top-`k` fractional sum inequality** (hypersimplex bound).  For arbitrary real weights
`c`, and `0 ≤ θ ≤ 1` on `s` with `∑ θ = k`: `∑ u ∈ s, c u * θ u ≤ T_k(c)`. -/
theorem topK_weighted_bound [DecidableEq ι] {s : Finset ι} {k : ℕ} (c θ : ι → ℝ)
    (h0 : ∀ u ∈ s, 0 ≤ θ u) (h1 : ∀ u ∈ s, θ u ≤ 1) (hsum : ∑ u ∈ s, θ u = k) :
    ∑ u ∈ s, c u * θ u ≤ topKOn s k c := by
  have hks := card_ge_of_sum_eq θ h1 hsum
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hz := eq_zero_of_sum_nonpos θ h0 (by rw [hsum]; simp)
    rw [topKOn_zero, sum_eq_zero]
    intro u hu
    rw [hz u hu, mul_zero]
  · obtain ⟨a, -, ha⟩ := weighted_sum_le_topKOn_add c θ hk hks h0 h1
    rw [hsum, sub_self, mul_zero, add_zero] at ha
    exact ha

/-- Variant for nonnegative weights and a budget `∑ θ ≤ k` (with `k ≤ s.card`). -/
theorem topK_weighted_bound_le [DecidableEq ι] {s : Finset ι} {k : ℕ} (c θ : ι → ℝ) (hc : ∀ u ∈ s, 0 ≤ c u)
    (h0 : ∀ u ∈ s, 0 ≤ θ u) (h1 : ∀ u ∈ s, θ u ≤ 1) (hsum : ∑ u ∈ s, θ u ≤ k)
    (hks : k ≤ s.card) :
    ∑ u ∈ s, c u * θ u ≤ topKOn s k c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hz := eq_zero_of_sum_nonpos θ h0 (by simpa using hsum)
    rw [topKOn_zero, sum_eq_zero]
    intro u hu
    rw [hz u hu, mul_zero]
  · obtain ⟨a, has, ha⟩ := weighted_sum_le_topKOn_add c θ hk hks h0 h1
    have hca := hc a has
    have : c a * (∑ u ∈ s, θ u - k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hca (by linarith)
    linarith

/-- Lower companion: with `B_k(c) := -T_k(-c)` (sum of the `k` smallest values),
`B_k(c) ≤ ∑ c θ`. -/
theorem botK_weighted_bound [DecidableEq ι] {s : Finset ι} {k : ℕ} (c θ : ι → ℝ)
    (h0 : ∀ u ∈ s, 0 ≤ θ u) (h1 : ∀ u ∈ s, θ u ≤ 1) (hsum : ∑ u ∈ s, θ u = k) :
    -topKOn s k (fun u => -c u) ≤ ∑ u ∈ s, c u * θ u := by
  have h := topK_weighted_bound (fun u => -c u) θ h0 h1 hsum
  simp only [neg_mul, sum_neg_distrib] at h
  linarith

/-- `T_k(c)` is at most the sum of the positive parts of `c` on `s` (for every `k`). -/
theorem topKOn_le_sum_pos (s : Finset ι) (k : ℕ) (c : ι → ℝ) :
    topKOn s k c ≤ ∑ u ∈ s, max (c u) 0 := by
  by_cases hk : k ≤ s.card
  · apply topKOn_le_of_forall c hk
    intro t hts _
    calc ∑ u ∈ t, c u ≤ ∑ u ∈ t, max (c u) 0 := sum_le_sum fun u _ => le_max_left _ _
      _ ≤ ∑ u ∈ s, max (c u) 0 :=
        sum_le_sum_of_subset_of_nonneg hts fun u _ _ => le_max_right _ _
  · have hne : ¬ (s.powersetCard k).Nonempty := by
      rw [powersetCard_nonempty]; exact hk
    unfold topKOn
    rw [dite_eq_right hne]
    exact sum_nonneg fun u _ => le_max_right _ _

/-- If `c ≤ 1` on `s` and `k ≤ s.card` then `T_k(c) ≤ k`. -/
theorem topKOn_le_card_of_le_one {s : Finset ι} {k : ℕ} (c : ι → ℝ) (hk : k ≤ s.card)
    (hc : ∀ u ∈ s, c u ≤ 1) : topKOn s k c ≤ k := by
  apply topKOn_le_of_forall c hk
  intro t hts htk
  calc ∑ u ∈ t, c u ≤ ∑ _u ∈ t, (1 : ℝ) := sum_le_sum fun u hu => hc u (hts hu)
    _ = k := by simp [htk]

/-- Monotonicity of `topKOn` in the weights. -/
theorem topKOn_mono {s : Finset ι} {k : ℕ} {c d : ι → ℝ} (hk : k ≤ s.card)
    (hcd : ∀ u ∈ s, c u ≤ d u) : topKOn s k c ≤ topKOn s k d := by
  apply topKOn_le_of_forall c hk
  intro t hts htk
  exact (sum_le_sum fun u hu => hcd u (hts hu)).trans (sum_le_topKOn d hts htk)

end DirectedGroneMerris
