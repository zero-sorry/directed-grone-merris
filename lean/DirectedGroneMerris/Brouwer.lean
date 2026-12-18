module

public import DirectedGroneMerris.GroneMerris
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Theorems C and D: directed Brouwer from the fractional-clique certificate

Layer 1 (algebraic/combinatorial half) of Theorems C and D of the paper (Section 6).

* `bilinear_unit_box_bound`: `a x + b y ≤ max(a, b, 0) + min(a⁺, b⁺) x y` on `[0,1]²`.
* `directed_brouwer_from_hull_frame` (**Theorem D**): if `S = ⟨W, Θ⟩` for a hull-frame certificate
  of order `k`, then for every real `W`, every `n` and every `k`
  `S ≤ ∑_{u<v} max(W_uv, W_vu, 0) + T_{C(k+1,2)}({min(W_uv⁺, W_vu⁺)}_{u<v})`.
  The same holds for every fractional-clique certificate (`directed_brouwer_of_fractional`),
  so it covers the split case of Theorem C.
* `brouwer_conjecture_three_line_from_hull_frame`: the three-line, Bai-free proof of Brouwer's
  inequality `S ≤ e(G) + C(k+1,2)` for simple graphs (Corollary D′(1)), and
  `brouwer_min_form_from_hull_frame`
  (`S ≤ e + min(e, C(k+1,2))`).
* `bahmani_signed_conjecture_4_5_from_hull_frame` (Corollary D′(3)): Bahmani's signed weighted bound
  `S ≤ T_q(w) + T_{nk-q}(w)` (`q = C(k+1,2)`) **derived from Theorem D by the scalar-shift trick**
  `w_e ↦ w_e - τ` with `τ` the `(nk-q)`-th largest weight (second proof in the paper), together
  with an independent direct proof `bahmani_signed_conjecture_4_5_direct` (first proof in the paper)
  (`x + y = xy + (x + y - xy)`).
* `nested_split_pair_bound` (**Theorem C, split case**): the average `Θ = (Θ⁻ + Θ⁺)/2` of nested
  frames of orders `k - 1` and `k + 1` has column sums `k` and pair sum `C(k+1,2) - 1/4`, given
  the nesting cross-trace identity of Lemma 1(d) (proved algebraically in `DualFrame.lean`);
  `nested_split_k_one` is the `k = 1` convention `Θ⁻ := 0` of Theorem C, with pair sum `3/4`;
  `split_trace_average` is the convex-combination identity `S_k = (S_{k-1} + S_{k+1})/2`.

Interpretation of the hypothesis `S = ⟨W, Θ⟩` (the spectral half) is in `HullFrameExistence.lean`
and in `README.md`.
-/

open Finset

@[expose] public section

namespace DirectedGroneMerris

variable {n k : ℕ}

/-! ## The bilinear pair lemma -/

/-- **Elementary bilinear pair lemma.**  For all reals `a, b` and `x, y ∈ [0,1]`:
`a x + b y ≤ max(max a b, 0) + min(a⁺, b⁺) · (x y)`. -/
theorem bilinear_unit_box_bound (a b x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    a * x + b * y ≤ max (max a b) 0 + min (max a 0) (max b 0) * (x * y) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rcases le_total a b with hab | hab
    · have e1 : max (max a b) 0 = b := by rw [max_eq_right hab, max_eq_left hb]
      have e2 : min (max a 0) (max b 0) = a := by
        rw [max_eq_left ha, max_eq_left hb, min_eq_left hab]
      rw [e1, e2]
      nlinarith [mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hab),
        mul_nonneg (sub_nonneg.2 hy1) (mul_nonneg ha (sub_nonneg.2 hx1))]
    · have e1 : max (max a b) 0 = a := by rw [max_eq_left hab, max_eq_left ha]
      have e2 : min (max a 0) (max b 0) = b := by
        rw [max_eq_left ha, max_eq_left hb, min_eq_right hab]
      rw [e1, e2]
      nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hab),
        mul_nonneg (sub_nonneg.2 hx1) (mul_nonneg hb (sub_nonneg.2 hy1))]
  · have e1 : max (max a b) 0 = a := by rw [max_eq_left (hb.trans ha), max_eq_left ha]
    have e2 : min (max a 0) (max b 0) = 0 := by
      rw [max_eq_left ha, max_eq_right hb, min_eq_right ha]
    rw [e1, e2]
    nlinarith [mul_nonneg ha (sub_nonneg.2 hx1), mul_nonneg (neg_nonneg.2 hb) hy0]
  · have e1 : max (max a b) 0 = b := by rw [max_eq_right (ha.trans hb), max_eq_left hb]
    have e2 : min (max a 0) (max b 0) = 0 := by
      rw [max_eq_right ha, max_eq_left hb, min_eq_left hb]
    rw [e1, e2]
    nlinarith [mul_nonneg hb (sub_nonneg.2 hy1), mul_nonneg (neg_nonneg.2 ha) hx0]
  · have e1 : max (max a b) 0 = 0 := by
      rw [max_eq_right (max_le ha hb)]
    have e2 : min (max a 0) (max b 0) = 0 := by
      rw [max_eq_right ha, max_eq_right hb, min_self]
    rw [e1, e2]
    nlinarith [mul_nonneg (neg_nonneg.2 ha) hx0, mul_nonneg (neg_nonneg.2 hb) hy0]

/-! ## Theorem D -/

/-- Right-hand side of the directed Brouwer inequality with pair budget `q`:
`∑_{u<v} max(W_uv, W_vu, 0) + T_q({min(W_uv⁺, W_vu⁺)}_{u<v})`. -/
noncomputable def brouwerBound (n q : ℕ) (W : Fin n → Fin n → ℝ) : ℝ :=
  ∑ p ∈ pairs n, max (max (W p.1 p.2) (W p.2 p.1)) 0 +
    topKOn (pairs n) q (fun p => min (max (W p.1 p.2) 0) (max (W p.2 p.1) 0))

theorem topKOn_nonneg_of_nonneg {ι : Type*} (s : Finset ι) (q : ℕ) (c : ι → ℝ)
    (hc : ∀ u ∈ s, 0 ≤ c u) : 0 ≤ topKOn s q c := by
  by_cases hq : q ≤ s.card
  · obtain ⟨t, hts, _, heq⟩ := exists_topKOn_eq c hq
    rw [← heq]
    exact sum_nonneg fun u hu => hc u (hts hu)
  · unfold topKOn
    rw [dite_eq_right (by rw [powersetCard_nonempty]; exact hq)]

/-- Theorem D for any `[0,1]`-valued zero-diagonal `Θ` with pair sum at most `q ≤ #pairs`. -/
theorem directed_brouwer_of_box (Θ : Fin n → Fin n → ℝ) (h0 : ∀ u v, 0 ≤ Θ u v)
    (h1 : ∀ u v, Θ u v ≤ 1) (hdiag : ∀ v, Θ v v = 0) (q : ℕ)
    (hq : ∑ p ∈ pairs n, Θ p.1 p.2 * Θ p.2 p.1 ≤ q) (hqc : q ≤ (pairs n).card)
    (W : Fin n → Fin n → ℝ) :
    ∑ u, ∑ v, W u v * Θ u v ≤ brouwerBound n q W := by
  rw [sum_sum_eq_pairs n (fun u v => W u v * Θ u v)]
  simp only [hdiag, mul_zero, sum_const_zero, add_zero]
  unfold brouwerBound
  have hprod1 : ∀ p : Fin n × Fin n, Θ p.1 p.2 * Θ p.2 p.1 ≤ 1 := fun p => by
    have := mul_le_mul (h1 p.1 p.2) (h1 p.2 p.1) (h0 p.2 p.1) zero_le_one
    simpa using this
  calc ∑ p ∈ pairs n, (W p.1 p.2 * Θ p.1 p.2 + W p.2 p.1 * Θ p.2 p.1)
      ≤ ∑ p ∈ pairs n, (max (max (W p.1 p.2) (W p.2 p.1)) 0 +
          min (max (W p.1 p.2) 0) (max (W p.2 p.1) 0) * (Θ p.1 p.2 * Θ p.2 p.1)) :=
        sum_le_sum fun p _ =>
          bilinear_unit_box_bound _ _ _ _ (h0 _ _) (h1 _ _) (h0 _ _) (h1 _ _)
    _ = ∑ p ∈ pairs n, max (max (W p.1 p.2) (W p.2 p.1)) 0 +
          ∑ p ∈ pairs n, min (max (W p.1 p.2) 0) (max (W p.2 p.1) 0) *
            (Θ p.1 p.2 * Θ p.2 p.1) := sum_add_distrib
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        exact topK_weighted_bound_le (s := pairs n)
          (fun p => min (max (W p.1 p.2) 0) (max (W p.2 p.1) 0))
          (fun p => Θ p.1 p.2 * Θ p.2 p.1)
          (fun p _ => le_min (le_max_right _ _) (le_max_right _ _))
          (fun p _ => mul_nonneg (h0 _ _) (h0 _ _)) (fun p _ => hprod1 p) hq hqc

/-- `C(k+1, 2) ≤ #pairs` whenever `k + 1 ≤ n`. -/
theorem choose_two_le_card_pairs (h : k + 1 ≤ n) : (k + 1).choose 2 ≤ (pairs n).card := by
  have h1 := choose_two_succ_real k
  have h2 := card_pairs_real n
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : (((k + 1).choose 2 : ℕ) : ℝ) ≤ (pairs n).card := by
    rw [h1, h2]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n + k) (by linarith : (0 : ℝ) ≤ n - k - 1)]
  exact_mod_cast this

/-- **Theorem D for fractional-clique certificates** (closed and split cases of Theorem C). -/
theorem directed_brouwer_of_fractional (C : FractionalCliqueCertificate n k)
    (W : Fin n → Fin n → ℝ) :
    ∑ u, ∑ v, W u v * C.Θ u v ≤ brouwerBound n ((k + 1).choose 2) W := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [univ_eq_empty, sum_empty, brouwerBound]
    have : pairs 0 = ∅ := by ext p; exact p.1.elim0
    rw [this, sum_empty, zero_add]
    exact topKOn_nonneg_of_nonneg _ _ _ (fun p hp => by simp at hp)
  · have hk := C.succ_le ⟨0, hn⟩
    refine directed_brouwer_of_box C.Θ C.nonneg C.le_one C.diag_zero _ ?_
      (choose_two_le_card_pairs hk) W
    rw [choose_two_succ_real]
    exact C.pair_sum_le

/-- **Theorem D (directed Brouwer, all `n`, all `k`).**  If `S = ∑_{u,v} W u v Θ u v` for a
hull-frame certificate of order `k`, then
`S ≤ ∑_{u<v} max(W_uv, W_vu, 0) + T_{C(k+1,2)}({min(W_uv⁺, W_vu⁺)}_{u<v})`. -/
theorem directed_brouwer_from_hull_frame (C : HullFrameCertificate n k)
    (W : Fin n → Fin n → ℝ) (S : ℝ) (tr_eq : S = ∑ u, ∑ v, W u v * C.Θ u v) :
    S ≤ ∑ p ∈ pairs n, max (max (W p.1 p.2) (W p.2 p.1)) 0 +
      topKOn (pairs n) ((k + 1).choose 2)
        (fun p => min (max (W p.1 p.2) 0) (max (W p.2 p.1) 0)) := by
  rw [tr_eq]
  exact directed_brouwer_of_fractional C.toFractional W

/-! ## Brouwer's inequality (three lines, no Bai) -/

/-- **Three-line Bai-free proof of Brouwer's inequality** (matrix form).  For a symmetric `0/1`
matrix `A` and a hull-frame certificate of order `k` with `S = ⟨A, Θ⟩`:
`S ≤ ∑_{u<v} A_uv + C(k+1, 2)`.

Line 1: `S = ∑_{u<v} A_uv (Θ_uv + Θ_vu)`; line 2: `A (x + y) ≤ A + x y` on `[0,1]²`;
line 3: the pair identity `∑_{u<v} Θ_uv Θ_vu = C(k+1,2)`. -/
theorem brouwer_three_line_matrix (C : HullFrameCertificate n k) (A : Fin n → Fin n → ℝ)
    (h01 : ∀ u v, A u v = 0 ∨ A u v = 1) (hsymm : ∀ u v, A u v = A v u) (S : ℝ)
    (tr_eq : S = ∑ u, ∑ v, A u v * C.Θ u v) :
    S ≤ ∑ p ∈ pairs n, A p.1 p.2 + ((k + 1).choose 2 : ℝ) := by
  -- line 1
  have line1 : S = ∑ p ∈ pairs n, A p.1 p.2 * (C.Θ p.1 p.2 + C.Θ p.2 p.1) := by
    rw [tr_eq, sum_sum_eq_pairs n (fun u v => A u v * C.Θ u v)]
    simp only [C.diag_zero, mul_zero, sum_const_zero, add_zero]
    apply sum_congr rfl
    intro p _
    rw [hsymm p.2 p.1]
    ring
  -- line 2
  have line2 : ∀ p ∈ pairs n, A p.1 p.2 * (C.Θ p.1 p.2 + C.Θ p.2 p.1)
      ≤ A p.1 p.2 + C.Θ p.1 p.2 * C.Θ p.2 p.1 := by
    intro p _
    have hx1 := C.le_one p.1 p.2
    have hy1 := C.le_one p.2 p.1
    have hx0 := C.nonneg p.1 p.2
    have hy0 := C.nonneg p.2 p.1
    rcases h01 p.1 p.2 with h | h <;> rw [h]
    · nlinarith [mul_nonneg hx0 hy0]
    · nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hy1)]
  -- line 3
  rw [line1]
  calc _ ≤ ∑ p ∈ pairs n, (A p.1 p.2 + C.Θ p.1 p.2 * C.Θ p.2 p.1) := sum_le_sum line2
    _ = _ := by rw [sum_add_distrib, C.pair_sum, choose_two_succ_real]

/-- For a simple graph, `∑_{u<v} A_uv = |E(G)|` (via the handshake lemma). -/
theorem sum_pairs_adj_eq_card_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ p ∈ pairs n, (if G.Adj p.1 p.2 then (1 : ℝ) else 0) = G.edgeFinset.card := by
  have h := sum_sum_eq_pairs n (fun u v => if G.Adj u v then (1 : ℝ) else 0)
  have hrow : ∀ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) = G.degree u := by
    intro u
    rw [sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  simp only [hrow, SimpleGraph.irrefl, ite_false, sum_const_zero, add_zero] at h
  have hsym : ∀ p ∈ pairs n, ((if G.Adj p.1 p.2 then (1 : ℝ) else 0) +
      if G.Adj p.2 p.1 then 1 else 0) = 2 * if G.Adj p.1 p.2 then (1 : ℝ) else 0 := by
    intro p _
    simp only [G.adj_comm p.2 p.1]
    ring
  rw [sum_congr rfl hsym, ← mul_sum, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
    at h
  push_cast at h
  linarith

/-- **Brouwer's inequality from a hull-frame certificate (three-line, Bai-free proof).**
For a simple graph `G` on `Fin n` with adjacency matrix `A` and a hull-frame certificate `Θ` of
order `k` with `S = ⟨A, Θ⟩` (in the application `S` is the sum of the `k` largest Laplacian
eigenvalues): `S ≤ |E(G)| + C(k+1, 2)`. -/
theorem brouwer_conjecture_three_line_from_hull_frame (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (C : HullFrameCertificate n k) (S : ℝ)
    (tr_eq : S = ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * C.Θ u v) :
    S ≤ G.edgeFinset.card + ((k + 1).choose 2 : ℝ) := by
  have h := brouwer_three_line_matrix C (fun u v => if G.Adj u v then (1 : ℝ) else 0)
    (fun u v => by split_ifs <;> simp) (fun u v => by simp only [G.adj_comm u v]) S tr_eq
  rwa [sum_pairs_adj_eq_card_edges] at h

/-- Stronger form via Theorem D: `S ≤ e + min(e, C(k+1,2))` for a simple graph with `e` edges. -/
theorem brouwer_min_form_from_hull_frame (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (C : HullFrameCertificate n k) (S : ℝ)
    (tr_eq : S = ∑ u, ∑ v, (if G.Adj u v then (1 : ℝ) else 0) * C.Θ u v) :
    S ≤ G.edgeFinset.card + min (G.edgeFinset.card : ℝ) ((k + 1).choose 2 : ℝ) := by
  have hD := directed_brouwer_from_hull_frame C (fun u v => if G.Adj u v then (1 : ℝ) else 0)
    S tr_eq
  have hmax : ∀ p : Fin n × Fin n, max (max (if G.Adj p.1 p.2 then (1 : ℝ) else 0)
      (if G.Adj p.2 p.1 then (1 : ℝ) else 0)) 0 = if G.Adj p.1 p.2 then (1 : ℝ) else 0 := by
    intro p
    simp only [G.adj_comm p.2 p.1, max_self]
    split_ifs <;> norm_num
  have hmin : ∀ p : Fin n × Fin n, min (max (if G.Adj p.1 p.2 then (1 : ℝ) else 0) 0)
      (max (if G.Adj p.2 p.1 then (1 : ℝ) else 0) 0) = if G.Adj p.1 p.2 then (1 : ℝ) else 0 := by
    intro p
    simp only [G.adj_comm p.2 p.1, min_self]
    split_ifs <;> norm_num
  simp only [hmax, hmin] at hD
  rw [sum_pairs_adj_eq_card_edges] at hD
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hS : S = 0 := by rw [tr_eq]; simp
    rw [hS]
    positivity
  have hk := C.succ_le ⟨0, hn⟩
  have hqc := choose_two_le_card_pairs hk
  have h01 : ∀ p ∈ pairs n, (if G.Adj p.1 p.2 then (1 : ℝ) else 0) = 0 ∨
      (if G.Adj p.1 p.2 then (1 : ℝ) else 0) = 1 := fun p _ => by
    split_ifs <;> simp
  have hT := topKOn_le_min_of_zero_one (s := pairs n)
    (fun p => if G.Adj p.1 p.2 then (1 : ℝ) else 0) h01 hqc
  rw [sum_pairs_adj_eq_card_edges] at hT
  rw [min_comm]
  linarith

/-! ## Bahmani's signed Conjecture 4.5 -/

/-- Facts about the pair decomposition `x + y = xy + (x + y - xy)` of a hull-frame certificate. -/
theorem HullFrameCertificate.pair_mass (C : HullFrameCertificate n k) :
    ∑ p ∈ pairs n, (C.Θ p.1 p.2 + C.Θ p.2 p.1) = (n * k : ℝ) := by
  have h := sum_sum_eq_pairs n C.Θ
  simp only [C.diag_zero, sum_const_zero, add_zero] at h
  rw [← h]
  exact C.toColumnCertificate.total_sum

/-- **Bahmani's signed Conjecture 4.5, direct proof.**  For a symmetric real `W` (weights
`w_{uv} = W u v` on unordered pairs) and a hull-frame certificate of order `k` with `S = ⟨W, Θ⟩`:
`S ≤ T_q(w) + T_{nk-q}(w)` with `q = C(k+1,2)`. -/
theorem bahmani_signed_conjecture_4_5_direct (C : HullFrameCertificate n k)
    (W : Fin n → Fin n → ℝ) (hsymm : ∀ u v, W u v = W v u) (S : ℝ)
    (tr_eq : S = ∑ u, ∑ v, W u v * C.Θ u v) :
    S ≤ topKOn (pairs n) ((k + 1).choose 2) (fun p => W p.1 p.2) +
      topKOn (pairs n) (n * k - (k + 1).choose 2) (fun p => W p.1 p.2) := by
  set x : Fin n × Fin n → ℝ := fun p => C.Θ p.1 p.2 with hx
  set y : Fin n × Fin n → ℝ := fun p => C.Θ p.2 p.1 with hy
  have hS : S = ∑ p ∈ pairs n, W p.1 p.2 * (x p * y p) +
      ∑ p ∈ pairs n, W p.1 p.2 * (x p + y p - x p * y p) := by
    rw [tr_eq, sum_sum_eq_pairs n (fun u v => W u v * C.Θ u v), ← sum_add_distrib]
    simp only [C.diag_zero, mul_zero, sum_const_zero, add_zero]
    apply sum_congr rfl
    intro p _
    rw [hsymm p.2 p.1]
    ring
  have hc : ∑ p ∈ pairs n, x p * y p = (((k + 1).choose 2 : ℕ) : ℝ) := by
    rw [choose_two_succ_real]; exact C.pair_sum
  have hmass := C.pair_mass
  have hd : ∑ p ∈ pairs n, (x p + y p - x p * y p) = (n * k : ℝ) - ((k + 1).choose 2 : ℕ) := by
    rw [sum_sub_distrib, hc, hmass]
  have hd0 : ∀ p ∈ pairs n, 0 ≤ x p + y p - x p * y p := fun p _ => by
    have := C.nonneg p.1 p.2; have := C.nonneg p.2 p.1; have := C.le_one p.2 p.1
    simp only [hx, hy]; nlinarith
  have hd1 : ∀ p ∈ pairs n, x p + y p - x p * y p ≤ 1 := fun p _ => by
    have := C.le_one p.1 p.2; have := C.le_one p.2 p.1
    simp only [hx, hy]; nlinarith
  have hqle : (k + 1).choose 2 ≤ n * k := by
    have : (((k + 1).choose 2 : ℕ) : ℝ) ≤ ((n * k : ℕ) : ℝ) := by
      push_cast; linarith [sum_nonneg hd0]
    exact_mod_cast this
  have hd' : ∑ p ∈ pairs n, (x p + y p - x p * y p) = ((n * k - (k + 1).choose 2 : ℕ) : ℝ) := by
    rw [hd, Nat.cast_sub hqle]; push_cast; ring
  rw [hS]
  apply add_le_add
  · exact topK_weighted_bound (fun p => W p.1 p.2) (fun p => x p * y p)
      (fun p _ => mul_nonneg (C.nonneg _ _) (C.nonneg _ _))
      (fun p _ => by
        have := mul_le_mul (C.le_one p.1 p.2) (C.le_one p.2 p.1) (C.nonneg _ _) zero_le_one
        simpa using this) hc
  · exact topK_weighted_bound (fun p => W p.1 p.2) (fun p => x p + y p - x p * y p) hd0 hd1 hd'

/-- **Bahmani's signed Conjecture 4.5 from Theorem D by the scalar-shift trick** (Corollary
D′(3) of the paper, second proof).  Apply Theorem D to the shifted symmetric weights `w_e - τ`,
where `τ` is the `(nk - q)`-th largest weight; the total mass `∑ Θ = nk = q + (nk - q)` turns the
shift back into `T_q(w) + T_{nk-q}(w)`. -/
theorem bahmani_signed_conjecture_4_5_from_hull_frame (C : HullFrameCertificate n k)
    (W : Fin n → Fin n → ℝ) (hsymm : ∀ u v, W u v = W v u) (S : ℝ)
    (tr_eq : S = ∑ u, ∑ v, W u v * C.Θ u v) :
    S ≤ topKOn (pairs n) ((k + 1).choose 2) (fun p => W p.1 p.2) +
      topKOn (pairs n) (n * k - (k + 1).choose 2) (fun p => W p.1 p.2) := by
  set q := (k + 1).choose 2 with hqdef
  set r := n * k - q with hrdef
  set w : Fin n × Fin n → ℝ := fun p => W p.1 p.2 with hw
  -- bookkeeping: q ≤ r ≤ #pairs and q + r = n k
  have hc : ∑ p ∈ pairs n, C.Θ p.1 p.2 * C.Θ p.2 p.1 = (q : ℝ) := by
    rw [hqdef, choose_two_succ_real]; exact C.pair_sum
  have hmass := C.pair_mass
  have hdiff0 : ∀ p ∈ pairs n,
      0 ≤ (C.Θ p.1 p.2 + C.Θ p.2 p.1 - C.Θ p.1 p.2 * C.Θ p.2 p.1)
        - C.Θ p.1 p.2 * C.Θ p.2 p.1 := fun p _ => by
    have := C.nonneg p.1 p.2; have := C.nonneg p.2 p.1
    have := C.le_one p.1 p.2; have := C.le_one p.2 p.1
    nlinarith
  have hd1 : ∀ p ∈ pairs n, C.Θ p.1 p.2 + C.Θ p.2 p.1 - C.Θ p.1 p.2 * C.Θ p.2 p.1 ≤ 1 :=
    fun p _ => by
      have := C.le_one p.1 p.2; have := C.le_one p.2 p.1
      have := C.nonneg p.1 p.2; have := C.nonneg p.2 p.1
      nlinarith
  have hdsum : ∑ p ∈ pairs n, (C.Θ p.1 p.2 + C.Θ p.2 p.1 - C.Θ p.1 p.2 * C.Θ p.2 p.1)
      = (n * k : ℝ) - q := by rw [sum_sub_distrib, hc, hmass]
  have hqr_real : (q : ℝ) ≤ (n * k : ℝ) - q := by
    have := sum_nonneg hdiff0
    rw [sum_sub_distrib, hdsum, hc] at this
    linarith
  have hq_nk : q ≤ n * k := by
    have : (q : ℝ) ≤ ((n * k : ℕ) : ℝ) := by
      push_cast; have := Nat.cast_nonneg (α := ℝ) q; linarith
    exact_mod_cast this
  have hr_real : (r : ℝ) = (n * k : ℝ) - q := by
    rw [hrdef, Nat.cast_sub hq_nk]; push_cast; ring
  have hqr : q ≤ r := by
    have : (q : ℝ) ≤ r := by rw [hr_real]; exact hqr_real
    exact_mod_cast this
  have hrc : r ≤ (pairs n).card :=
    card_ge_of_sum_eq _ hd1 (by rw [hdsum, hr_real])
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · -- degenerate case `r = 0`: then `q = 0`, so `k = 0` and `Θ = 0`
    have hq0 : q = 0 := by omega
    have hk0 : k = 0 := by
      have : (k + 1).choose 2 = 0 := hq0
      rw [Nat.choose_eq_zero_iff] at this
      omega
    have hΘ : ∀ u v, C.Θ u v = 0 := by
      intro u v
      have h := C.col_sum v
      rw [show (k : ℝ) = 0 by exact_mod_cast hk0] at h
      exact eq_zero_of_sum_nonpos (s := univ) (fun u => C.Θ u v) (fun u _ => C.nonneg u v)
        (le_of_eq h) u (mem_univ u)
    rw [tr_eq, hr0, hq0]
    simp [hΘ]
  -- threshold set `U` of the `r` largest weights and threshold value `τ`
  obtain ⟨U, hUs, hUc, hUsum, hexch⟩ := exists_threshold w hrc
  obtain ⟨a, haU, hamin⟩ := exists_min_image U w (card_pos.mp (by omega))
  set τ := w a with hτ
  have hin : ∀ p ∈ U, τ ≤ w p := fun p hp => hamin p hp
  have hout : ∀ p ∈ pairs n, p ∉ U → w p ≤ τ := fun p hp hpU => hexch a haU p hp hpU
  -- Theorem D applied to the shifted weights
  set W' : Fin n → Fin n → ℝ := fun u v => W u v - τ with hW'
  have hD := directed_brouwer_from_hull_frame C W' (∑ u, ∑ v, W' u v * C.Θ u v) rfl
  have hshift : ∑ u, ∑ v, W' u v * C.Θ u v = S - τ * (n * k) := by
    rw [tr_eq, ← C.toColumnCertificate.total_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro u _
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro v _
    simp only [hW']; ring
  have hpos : ∀ p : Fin n × Fin n,
      max (max (W' p.1 p.2) (W' p.2 p.1)) 0 = max (w p - τ) 0 := by
    intro p; simp only [hW', hw, hsymm p.2 p.1, max_self]
  have hposm : ∀ p : Fin n × Fin n,
      min (max (W' p.1 p.2) 0) (max (W' p.2 p.1) 0) = max (w p - τ) 0 := by
    intro p; simp only [hW', hw, hsymm p.2 p.1, min_self]
  simp only [hpos, hposm, hshift] at hD
  -- (1) the shifted positive mass equals `T_r(w) - r τ`
  have h1 : ∑ p ∈ pairs n, max (w p - τ) 0 = topKOn (pairs n) r w - r * τ := by
    rw [← sum_subset hUs (fun p hp hpU => max_eq_right (by linarith [hout p hp hpU]))]
    rw [sum_congr rfl (fun p hp => max_eq_left (by linarith [hin p hp])), sum_sub_distrib,
      sum_const, hUc, hUsum, nsmul_eq_mul]
  -- (2) the shifted top-`q` term is at most `T_q(w) - q τ`
  have h2 : topKOn (pairs n) q (fun p => max (w p - τ) 0) ≤ topKOn (pairs n) q w - q * τ := by
    apply topKOn_le_of_forall _ (hqr.trans hrc)
    intro t hts htk
    have hcardtU : (t ∩ U).card ≤ q := htk ▸ card_le_card inter_subset_left
    obtain ⟨t', htU', ht'U, ht'c⟩ := exists_subsuperset_card_eq (inter_subset_right (s₁ := t))
      hcardtU (by rw [hUc]; exact hqr)
    calc ∑ p ∈ t, max (w p - τ) 0 = ∑ p ∈ t ∩ U, max (w p - τ) 0 := by
          refine (sum_subset inter_subset_left ?_).symm
          intro p hpt hpn
          have hpU : p ∉ U := fun h => hpn (mem_inter.2 ⟨hpt, h⟩)
          exact max_eq_right (by linarith [hout p (hts hpt) hpU])
      _ ≤ ∑ p ∈ t', max (w p - τ) 0 :=
          sum_le_sum_of_subset_of_nonneg htU' (fun p _ _ => le_max_right _ _)
      _ = ∑ p ∈ t', w p - q * τ := by
          rw [sum_congr rfl (fun p hp => max_eq_left (by linarith [hin p (ht'U hp)])),
            sum_sub_distrib, sum_const, ht'c, nsmul_eq_mul]
      _ ≤ topKOn (pairs n) q w - q * τ := by
          linarith [sum_le_topKOn w (ht'U.trans hUs) ht'c]
  -- combine: `S - τ n k ≤ (T_r - r τ) + (T_q - q τ)` and `n k = q + r`
  rw [h1] at hD
  have hnk : (n * k : ℝ) = q + r := by rw [hr_real]; ring
  rw [hnk] at hD
  linarith

/-! ## Theorem C: the split case and the `k = 1` convention -/

/-- Pair sum of an average: `pairSum ((A + B)/2) = (pairSum A + pairSum B + tr(A B))/4`
for zero-diagonal `A, B`. -/
theorem pairSum_average (A B : Fin n → Fin n → ℝ) (hA : ∀ v, A v v = 0) :
    pairSum (fun u v => (A u v + B u v) / 2) =
      (pairSum A + pairSum B + ∑ u, ∑ v, A u v * B v u) / 4 := by
  have h := sum_sum_eq_pairs n (fun u v => A u v * B v u)
  simp only [hA, zero_mul, sum_const_zero, add_zero] at h
  rw [h]
  unfold pairSum
  rw [← sum_add_distrib, ← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro p _
  ring

/-- **Theorem C, split case (`nested_split_pair_bound`).**  Let `Θ⁻` be a hull-frame certificate of
order `j = k - 1` and `Θ⁺` one of order `j + 2 = k + 1`, coming from **nested** invariant
subspaces, so that the Lemma 1(d) cross-trace identity `∑_{u,v} Θ⁻_uv Θ⁺_vu = (k-1)(k+2)` holds.
Then `Θ = (Θ⁻ + Θ⁺)/2` is a column certificate of order `k = j + 1` with
`∑_{u<v} Θ_uv Θ_vu = C(k+1, 2) - 1/4`. -/
theorem nested_split_pair_bound {j : ℕ} (Cm : HullFrameCertificate n j)
    (Cp : HullFrameCertificate n (j + 2))
    (nesting : ∑ u, ∑ v, Cm.Θ u v * Cp.Θ v u = (j : ℝ) * (j + 3)) :
    (∀ v, ∑ u, (Cm.Θ u v + Cp.Θ u v) / 2 = ((j + 1 : ℕ) : ℝ)) ∧
      pairSum (fun u v => (Cm.Θ u v + Cp.Θ u v) / 2) =
        (((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) + 1)) / 2 - 1 / 4 := by
  refine ⟨fun v => ?_, ?_⟩
  · rw [← sum_div, sum_add_distrib, Cm.col_sum v, Cp.col_sum v]
    push_cast; ring
  · rw [pairSum_average _ _ Cm.diag_zero, nesting]
    unfold pairSum
    rw [Cm.pair_sum, Cp.pair_sum]
    push_cast; ring

/-- The split-case averaged certificate as a fractional-clique certificate of order `j + 1`. -/
noncomputable def splitCertificate {j : ℕ} (Cm : HullFrameCertificate n j)
    (Cp : HullFrameCertificate n (j + 2))
    (nesting : ∑ u, ∑ v, Cm.Θ u v * Cp.Θ v u = (j : ℝ) * (j + 3)) :
    FractionalCliqueCertificate n (j + 1) where
  Θ := fun u v => (Cm.Θ u v + Cp.Θ u v) / 2
  nonneg := fun u v => by have := Cm.nonneg u v; have := Cp.nonneg u v; linarith
  le_one := fun u v => by have := Cm.le_one u v; have := Cp.le_one u v; linarith
  diag_zero := fun v => by rw [Cm.diag_zero, Cp.diag_zero]; norm_num
  col_sum := (nested_split_pair_bound Cm Cp nesting).1
  pair_sum_le := by
    have h := (nested_split_pair_bound Cm Cp nesting).2
    unfold pairSum at h
    rw [h]
    linarith

/-- **Theorem C, `k = 1` convention.**  In the split case at `k = 1` the lower frame is
`Θ⁻ := 0` (the order-`0` zero certificate), so `Θ = Θ⁺/2`: column sums `1` and pair sum
`3/4 = C(2,2) - 1/4`. -/
theorem nested_split_k_one (Cp : HullFrameCertificate n 2) :
    (∀ v, ∑ u, Cp.Θ u v / 2 = 1) ∧ pairSum (fun u v => Cp.Θ u v / 2) = 3 / 4 := by
  have h := nested_split_pair_bound (zeroCertificate n) Cp (by simp [zeroCertificate])
  simp only [zeroCertificate, zero_add] at h
  refine ⟨fun v => by rw [h.1 v]; norm_num, ?_⟩
  rw [h.2]
  norm_num

/-- Convex-combination identity for conjugate-pair splitting: if `S_k = (S_{k-1} + S_{k+1})/2`
with `S_{k∓1} = ⟨W, Θ^∓⟩`, then `S_k = ⟨W, (Θ⁻ + Θ⁺)/2⟩`. -/
theorem split_trace_average (W Θm Θp : Fin n → Fin n → ℝ) (Sm Sp Sk : ℝ)
    (hm : Sm = ∑ u, ∑ v, W u v * Θm u v) (hp : Sp = ∑ u, ∑ v, W u v * Θp u v)
    (hk : Sk = (Sm + Sp) / 2) :
    Sk = ∑ u, ∑ v, W u v * ((Θm u v + Θp u v) / 2) := by
  rw [hk, hm, hp, ← sum_add_distrib, sum_div]
  apply sum_congr rfl; intro u _
  rw [← sum_add_distrib, sum_div]
  apply sum_congr rfl; intro v _
  ring

/-- Theorem B in the split case. -/
theorem directed_grone_merris_split_case {j : ℕ} (Cm : HullFrameCertificate n j)
    (Cp : HullFrameCertificate n (j + 2))
    (nesting : ∑ u, ∑ v, Cm.Θ u v * Cp.Θ v u = (j : ℝ) * (j + 3))
    (W : Fin n → Fin n → ℝ) (Sk : ℝ)
    (hk : Sk = ((∑ u, ∑ v, W u v * Cm.Θ u v) + ∑ u, ∑ v, W u v * Cp.Θ u v) / 2) :
    Sk ≤ gmBound (j + 1) W := by
  rw [split_trace_average W Cm.Θ Cp.Θ _ _ Sk rfl rfl hk]
  exact directed_grone_merris_of_column (splitCertificate Cm Cp nesting).toColumnCertificate W

/-- Theorem D in the split case (nothing is lost by averaging: pair sum `C(k+1,2) - 1/4`). -/
theorem directed_brouwer_split_case {j : ℕ} (Cm : HullFrameCertificate n j)
    (Cp : HullFrameCertificate n (j + 2))
    (nesting : ∑ u, ∑ v, Cm.Θ u v * Cp.Θ v u = (j : ℝ) * (j + 3))
    (W : Fin n → Fin n → ℝ) (Sk : ℝ)
    (hk : Sk = ((∑ u, ∑ v, W u v * Cm.Θ u v) + ∑ u, ∑ v, W u v * Cp.Θ u v) / 2) :
    Sk ≤ brouwerBound n ((j + 1 + 1).choose 2) W := by
  rw [split_trace_average W Cm.Θ Cp.Θ _ _ Sk rfl rfl hk]
  exact directed_brouwer_of_fractional (splitCertificate Cm Cp nesting) W

end DirectedGroneMerris
