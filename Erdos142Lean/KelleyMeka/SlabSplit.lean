/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.WeightedStep

/-!
# Slab increments and the one-sided loss split (`BIGJUMP_GENERAL.md` §87)

**Slab increments for linear components.**
* `slab_tail_mass`, `slab_gain`: if a statistic `φ ≤ R` has mean `≥ m > 0` under `w` and
  tail `ν(φ ≥ m/2) ≤ e^{-m²/8}` under the window, then `w(φ ≥ m/2) ≥ m/(2R)` and the density ratio
  on the slab `{φ ≥ m/2}` is `≥ (m/(2R)) e^{m²/8}`.
* `exists_piece_ratio`: cutting a set into pieces keeps the ratio on some piece, so the slab
  can be cut to any width without losing gain.
* `paid_of_gain_ge_inv`: a gain `G ≥ max 1 (1/θ)` pays a radius ratio `θ` in the paid clause
  (`λ G^{-C₀} ≤ θ` for `λ ≤ 1`, `C₀ ≥ 1`).

**Effective degree of superpositions.**
* `eff_degree_split`: `Σ p_k k x^k ≤ T Σ p_k x^k + Σ_{k ≥ T} k x^k` for weights `0 ≤ p_k ≤ 1`.
  With `x = 1/2` the coupling-weighted degree of a superposition exceeds its coupling degree by at
  most the tail `Σ_{k≥T} k 2^{-k}`.

**The one-sided loss split.** For a symmetric pair kernel `J` and level function `g` with density
`e^g`, the threshold-averaged one-sided loss is controlled by the Dirichlet energy of a clipped `g`
plus the mass of large jumps of `g`.
* `pair_symm_identity`: `Σ J F(y)(H y - H y') = ½ Σ J (F y - F y')(H y - H y')`.
* `abs_exp_sub_exp_le`, `clip_*`: elementary facts.
* `pair_split_pointwise`, `onesided_split`:
  `Σ J e^{g y}(h(g y) - h(g y')) ≤ ½ e^{τ₁+1} Σ J (ĝ(g y) - ĝ(g y'))² +
    (τ₁-τ₀) Σ J e^{g y} 1[|g y - g y'| ≥ 1, h(g y) ≠ h(g y')]`,
  with `h` the clip to `[τ₀, τ₁]` and `ĝ` the clip to `[τ₀-1, τ₁+1]`.
-/

open Finset Real

namespace Erdos142Lean.KelleyMeka

section Slab

variable {X : Type*} [Fintype X]

theorem slab_tail_mass (w φ : X → ℝ) (R m : ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hφR : ∀ x, φ x ≤ R) (hm : 0 < m) (hmean : m ≤ ∑ x, w x * φ x) :
    m / 2 ≤ R * ∑ x ∈ univ.filter (fun x => m / 2 ≤ φ x), w x := by
  classical
  set P := univ.filter (fun x => m / 2 ≤ φ x)
  set Q := univ.filter (fun x => ¬ m / 2 ≤ φ x)
  have hsplit : ∑ x, w x * φ x = ∑ x ∈ P, w x * φ x + ∑ x ∈ Q, w x * φ x :=
    (Finset.sum_filter_add_sum_filter_not univ _ _).symm
  have hP : ∑ x ∈ P, w x * φ x ≤ R * ∑ x ∈ P, w x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by nlinarith [hw x, hφR x]
  have hQ : ∑ x ∈ Q, w x * φ x ≤ m / 2 * ∑ x ∈ Q, w x := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have : φ x < m / 2 := lt_of_not_ge (Finset.mem_filter.1 hx).2
    nlinarith [hw x]
  have hQ1 : ∑ x ∈ Q, w x ≤ 1 := by
    rw [← hw1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hw x
  have : m / 2 * ∑ x ∈ Q, w x ≤ m / 2 := by nlinarith
  linarith

theorem slab_gain (w ν φ : X → ℝ) (R m : ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hφR : ∀ x, φ x ≤ R) (hm : 0 < m) (hmean : m ≤ ∑ x, w x * φ x)
    (htail : ∑ x ∈ univ.filter (fun x => m / 2 ≤ φ x), ν x ≤ exp (-(m ^ 2 / 8))) :
    0 < R ∧ m / (2 * R) * exp (m ^ 2 / 8) * ∑ x ∈ univ.filter (fun x => m / 2 ≤ φ x), ν x ≤
      ∑ x ∈ univ.filter (fun x => m / 2 ≤ φ x), w x := by
  have hmass := slab_tail_mass w φ R m hw hw1 hφR hm hmean
  set W := ∑ x ∈ univ.filter (fun x => m / 2 ≤ φ x), w x
  have hR : 0 < R := by
    by_contra h
    push Not at h
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun x _ => hw x
    nlinarith
  refine ⟨hR, ?_⟩
  have hW : m / (2 * R) ≤ W := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have he : exp (m ^ 2 / 8) * exp (-(m ^ 2 / 8)) = 1 := by rw [← exp_add]; simp
  calc m / (2 * R) * exp (m ^ 2 / 8) * ∑ x ∈ univ.filter (fun x => m / 2 ≤ φ x), ν x
      ≤ m / (2 * R) * exp (m ^ 2 / 8) * exp (-(m ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = m / (2 * R) := by rw [mul_assoc, he, mul_one]
    _ ≤ W := hW

omit [Fintype X] in
theorem exists_piece_ratio {ι : Type*} [DecidableEq ι] (w ν : X → ℝ) (hν : ∀ x, 0 < ν x)
    (S : Finset X) (p : X → ι) (r : ℝ) (hpos : 0 < ∑ x ∈ S, ν x)
    (h : r * ∑ x ∈ S, ν x ≤ ∑ x ∈ S, w x) :
    ∃ i ∈ S.image p, 0 < ∑ x ∈ S.filter (fun x => p x = i), ν x ∧
      r * ∑ x ∈ S.filter (fun x => p x = i), ν x ≤ ∑ x ∈ S.filter (fun x => p x = i), w x := by
  have hfib : ∀ f : X → ℝ, ∑ x ∈ S, f x =
      ∑ i ∈ S.image p, ∑ x ∈ S.filter (fun x => p x = i), f x := fun f =>
    (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem p hx) f).symm
  rw [hfib ν] at hpos h
  rw [hfib w] at h
  have hpos' : 0 < ∑ i ∈ S.image p, 1 * ∑ x ∈ S.filter (fun x => p x = i), ν x := by
    simpa using hpos
  have h' : r * ∑ i ∈ S.image p, 1 * ∑ x ∈ S.filter (fun x => p x = i), ν x ≤
      ∑ i ∈ S.image p, 1 * ∑ x ∈ S.filter (fun x => p x = i), w x := by simpa using h
  obtain ⟨i, hi, -, hri⟩ := exists_of_weighted_sum_le (S.image p) (fun _ => 1)
    (fun i => ∑ x ∈ S.filter (fun x => p x = i), ν x)
    (fun i => ∑ x ∈ S.filter (fun x => p x = i), w x) (fun _ _ => zero_le_one) hpos' h'
  refine ⟨i, hi, ?_, hri⟩
  obtain ⟨a, ha, hai⟩ := Finset.mem_image.1 hi
  exact Finset.sum_pos (fun x _ => hν x) ⟨a, Finset.mem_filter.2 ⟨ha, hai⟩⟩

theorem paid_of_gain_ge_inv (lam G θ : ℝ) (C₀ : ℕ) (hθ : 0 < θ)
    (hlam1 : lam ≤ 1) (hC : 1 ≤ C₀) (hG1 : 1 ≤ G) (hG : 1 / θ ≤ G) :
    lam * (1 / G) ^ C₀ ≤ θ := by
  have hG0 : 0 < G := lt_of_lt_of_le one_pos hG1
  have hinv : 1 / G ≤ θ := by
    rw [div_le_iff₀ hG0]; rw [div_le_iff₀ hθ] at hG; linarith
  have h1 : 1 / G ≤ 1 := by rw [div_le_one hG0]; exact hG1
  calc lam * (1 / G) ^ C₀ ≤ 1 * (1 / G) ^ 1 :=
        mul_le_mul hlam1 (pow_le_pow_of_le_one (by positivity) h1 hC) (by positivity)
          zero_le_one
    _ ≤ θ := by simpa using hinv

end Slab

theorem eff_degree_split (n T : ℕ) (p : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) :
    ∑ k ∈ range n, p k * k * x ^ k ≤
      T * ∑ k ∈ range n, p k * x ^ k +
        ∑ k ∈ (range n).filter (fun k => T ≤ k), (k : ℝ) * x ^ k := by
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (range n) (fun k => T ≤ k)]
  rw [← Finset.sum_filter_add_sum_filter_not (range n) (fun k => T ≤ k)
    (fun k => (T : ℝ) * (p k * x ^ k))]
  have h1 : ∑ k ∈ (range n).filter (fun k => T ≤ k), p k * k * x ^ k ≤
      ∑ k ∈ (range n).filter (fun k => T ≤ k), (k : ℝ) * x ^ k :=
    Finset.sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hp1 k)
        (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hx k) : (0 : ℝ) ≤ k * x ^ k)
      nlinarith
  have h2 : ∑ k ∈ (range n).filter (fun k => ¬ T ≤ k), p k * k * x ^ k ≤
      ∑ k ∈ (range n).filter (fun k => ¬ T ≤ k), (T : ℝ) * (p k * x ^ k) :=
    Finset.sum_le_sum fun k hk => by
      have hk' : (k : ℝ) ≤ T := by
        exact_mod_cast (lt_of_not_ge (Finset.mem_filter.1 hk).2).le
      have := mul_le_mul_of_nonneg_left hk' (mul_nonneg (hp0 k) (pow_nonneg hx k))
      nlinarith
  have h3 : 0 ≤ ∑ k ∈ (range n).filter (fun k => T ≤ k), (T : ℝ) * (p k * x ^ k) :=
    Finset.sum_nonneg fun k _ =>
      mul_nonneg (Nat.cast_nonneg T) (mul_nonneg (hp0 k) (pow_nonneg hx k))
  linarith

section Split

variable {Y : Type*} [Fintype Y]

theorem pair_symm_identity (J : Y → Y → ℝ) (hsymm : ∀ y y', J y y' = J y' y) (F H : Y → ℝ) :
    ∑ y, ∑ y', J y y' * F y * (H y - H y') =
      (1 / 2) * ∑ y, ∑ y', J y y' * (F y - F y') * (H y - H y') := by
  have hswap : ∑ y, ∑ y', J y y' * F y * (H y - H y') =
      ∑ y, ∑ y', J y y' * F y' * (H y' - H y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [hsymm]
  have hexp : ∑ y, ∑ y', J y y' * (F y - F y') * (H y - H y') =
      ∑ y, ∑ y', J y y' * F y * (H y - H y') + ∑ y, ∑ y', J y y' * F y' * (H y' - H y) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y' _ => ?_
    ring
  rw [hexp, ← hswap]; ring

end Split

/-- Clip to `[lo, hi]`. -/
noncomputable def clip (lo hi x : ℝ) : ℝ := max lo (min x hi)

theorem clip_sub_abs_le (lo hi a b : ℝ) : |clip lo hi a - clip lo hi b| ≤ |a - b| := by
  unfold clip
  rw [max_comm lo, max_comm lo]
  exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa using abs_min_sub_min_le_max a hi b hi)

theorem clip_bounds (lo hi a : ℝ) (h : lo ≤ hi) : lo ≤ clip lo hi a ∧ clip lo hi a ≤ hi := by
  unfold clip
  exact ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clip_of_mem (lo hi a : ℝ) (h1 : lo ≤ a) (h2 : a ≤ hi) : clip lo hi a = a := by
  unfold clip; rw [min_eq_left h2, max_eq_right h1]

theorem abs_exp_sub_exp_le (a b M : ℝ) (ha : a ≤ M) (hb : b ≤ M) :
    |exp a - exp b| ≤ exp M * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this b a hb ha (le_of_not_ge hab)
  have h1 : exp a - exp b = exp a * (1 - exp (b - a)) := by
    rw [mul_sub, mul_one, ← exp_add]; ring_nf
  have h2 : 1 - exp (b - a) ≤ a - b := by have := add_one_le_exp (b - a); linarith
  have h3 : 0 ≤ 1 - exp (b - a) := by
    have : exp (b - a) ≤ 1 := exp_le_one_iff.2 (by linarith)
    linarith
  rw [h1, abs_of_nonneg (mul_nonneg (exp_pos a).le h3), abs_of_nonneg (by linarith)]
  calc exp a * (1 - exp (b - a)) ≤ exp M * (a - b) :=
      mul_le_mul (exp_le_exp.2 ha) h2 h3 (exp_pos M).le

theorem pair_split_pointwise (a b τ₀ τ₁ : ℝ) (hτ : τ₀ ≤ τ₁) :
    (exp a - exp b) * (clip τ₀ τ₁ a - clip τ₀ τ₁ b) ≤
      exp (τ₁ + 1) * (clip (τ₀ - 1) (τ₁ + 1) a - clip (τ₀ - 1) (τ₁ + 1) b) ^ 2 +
        (τ₁ - τ₀) * (exp a + exp b) *
          (if 1 ≤ |a - b| ∧ clip τ₀ τ₁ a ≠ clip τ₀ τ₁ b then 1 else 0) := by
  have hsq : 0 ≤ exp (τ₁ + 1) * (clip (τ₀ - 1) (τ₁ + 1) a - clip (τ₀ - 1) (τ₁ + 1) b) ^ 2 := by
    positivity
  have hh := clip_sub_abs_le τ₀ τ₁ a b
  have hab := clip_bounds τ₀ τ₁ a hτ
  have hbb := clip_bounds τ₀ τ₁ b hτ
  have hhΔ : |clip τ₀ τ₁ a - clip τ₀ τ₁ b| ≤ τ₁ - τ₀ := by
    rw [abs_le]; constructor <;> linarith
  by_cases heq0 : clip τ₀ τ₁ a = clip τ₀ τ₁ b
  · rw [heq0, sub_self, mul_zero]
    have : 0 ≤ (τ₁ - τ₀) * (exp a + exp b) *
        (if 1 ≤ |a - b| ∧ clip τ₀ τ₁ b ≠ clip τ₀ τ₁ b then 1 else 0) := by
      have : (0 : ℝ) ≤ if 1 ≤ |a - b| ∧ clip τ₀ τ₁ b ≠ clip τ₀ τ₁ b then 1 else 0 := by
        split_ifs <;> norm_num
      have := exp_pos a; have := exp_pos b
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by assumption)
    linarith
  by_cases hbig : 1 ≤ |a - b|
  · rw [if_pos ⟨hbig, heq0⟩, mul_one]
    have he : |exp a - exp b| ≤ exp a + exp b := by
      rw [abs_le]; constructor <;> linarith [exp_pos a, exp_pos b]
    have : (exp a - exp b) * (clip τ₀ τ₁ a - clip τ₀ τ₁ b) ≤ (exp a + exp b) * (τ₁ - τ₀) := by
      calc (exp a - exp b) * (clip τ₀ τ₁ a - clip τ₀ τ₁ b)
          ≤ |exp a - exp b| * |clip τ₀ τ₁ a - clip τ₀ τ₁ b| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ (exp a + exp b) * (τ₁ - τ₀) :=
            mul_le_mul he hhΔ (abs_nonneg _) (by positivity)
    nlinarith
  · rw [if_neg (fun h => hbig h.1), mul_zero, add_zero]
    have hlt : |a - b| < 1 := lt_of_not_ge hbig
    by_cases heq : clip τ₀ τ₁ a = clip τ₀ τ₁ b
    · rw [heq, sub_self, mul_zero]; exact hsq
    · -- both points lie in `(τ₀ - 1, τ₁ + 1)`
      have hlo : τ₀ < a ∨ τ₀ < b := by
        by_contra hc
        push Not at hc
        apply heq
        unfold clip
        rw [min_eq_left (hc.1.trans hτ), min_eq_left (hc.2.trans hτ), max_eq_left hc.1,
          max_eq_left hc.2]
      have hhi : a < τ₁ ∨ b < τ₁ := by
        by_contra hc
        push Not at hc
        apply heq
        unfold clip
        rw [min_eq_right hc.1, min_eq_right hc.2]
      rw [abs_lt] at hlt
      have ha1 : τ₀ - 1 ≤ a := by rcases hlo with h | h <;> linarith
      have hb1 : τ₀ - 1 ≤ b := by rcases hlo with h | h <;> linarith
      have ha2 : a ≤ τ₁ + 1 := by rcases hhi with h | h <;> linarith
      have hb2 : b ≤ τ₁ + 1 := by rcases hhi with h | h <;> linarith
      rw [clip_of_mem _ _ a ha1 ha2, clip_of_mem _ _ b hb1 hb2]
      have he := abs_exp_sub_exp_le a b (τ₁ + 1) ha2 hb2
      calc (exp a - exp b) * (clip τ₀ τ₁ a - clip τ₀ τ₁ b)
          ≤ |exp a - exp b| * |clip τ₀ τ₁ a - clip τ₀ τ₁ b| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ (exp (τ₁ + 1) * |a - b|) * |a - b| :=
            mul_le_mul he hh (abs_nonneg _) (by positivity)
        _ = exp (τ₁ + 1) * (a - b) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

section Split2

variable {Y : Type*} [Fintype Y]

theorem onesided_split (J : Y → Y → ℝ) (hJ : ∀ y y', 0 ≤ J y y')
    (hsymm : ∀ y y', J y y' = J y' y) (g : Y → ℝ) (τ₀ τ₁ : ℝ) (hτ : τ₀ ≤ τ₁) :
    ∑ y, ∑ y', J y y' * exp (g y) * (clip τ₀ τ₁ (g y) - clip τ₀ τ₁ (g y')) ≤
      exp (τ₁ + 1) / 2 *
          ∑ y, ∑ y', J y y' * (clip (τ₀ - 1) (τ₁ + 1) (g y) - clip (τ₀ - 1) (τ₁ + 1) (g y')) ^ 2 +
        (τ₁ - τ₀) * ∑ y, ∑ y', J y y' * exp (g y) *
          (if 1 ≤ |g y - g y'| ∧ clip τ₀ τ₁ (g y) ≠ clip τ₀ τ₁ (g y') then 1 else 0) := by
  rw [pair_symm_identity J hsymm (fun y => exp (g y)) (fun y => clip τ₀ τ₁ (g y))]
  set I : Y → Y → ℝ := fun y y' =>
    if 1 ≤ |g y - g y'| ∧ clip τ₀ τ₁ (g y) ≠ clip τ₀ τ₁ (g y') then 1 else 0 with hI
  have hIs : ∀ y y', I y y' = I y' y := fun y y' => by
    simp only [hI]; rw [abs_sub_comm]; simp only [ne_comm]
  have hpt : ∀ y y', J y y' * (exp (g y) - exp (g y')) * (clip τ₀ τ₁ (g y) - clip τ₀ τ₁ (g y')) ≤
      exp (τ₁ + 1) * (J y y' * (clip (τ₀ - 1) (τ₁ + 1) (g y) -
        clip (τ₀ - 1) (τ₁ + 1) (g y')) ^ 2) +
      (τ₁ - τ₀) * (J y y' * exp (g y) * I y y' + J y y' * exp (g y') * I y y') := fun y y' => by
    have := mul_le_mul_of_nonneg_left (pair_split_pointwise (g y) (g y') τ₀ τ₁ hτ) (hJ y y')
    simp only [hI]
    nlinarith [this]
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ univ) =>
    Finset.sum_le_sum fun y' (_ : y' ∈ univ) => hpt y y'
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hswap : ∑ y, ∑ y', J y y' * exp (g y') * I y y' =
      ∑ y, ∑ y', J y y' * exp (g y) * I y y' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
    rw [hsymm, hIs]
  rw [hswap] at hsum
  have e : (1 : ℝ) / 2 * ∑ y, ∑ y', J y y' * (exp (g y) - exp (g y')) *
      (clip τ₀ τ₁ (g y) - clip τ₀ τ₁ (g y')) ≤
      1 / 2 * (exp (τ₁ + 1) * ∑ y, ∑ y', J y y' * (clip (τ₀ - 1) (τ₁ + 1) (g y) -
        clip (τ₀ - 1) (τ₁ + 1) (g y')) ^ 2 +
        (τ₁ - τ₀) * (∑ y, ∑ y', J y y' * exp (g y) * I y y' +
          ∑ y, ∑ y', J y y' * exp (g y) * I y y')) :=
    mul_le_mul_of_nonneg_left hsum (by norm_num)
  have e2 : 1 / 2 * (exp (τ₁ + 1) * ∑ y, ∑ y', J y y' * (clip (τ₀ - 1) (τ₁ + 1) (g y) -
        clip (τ₀ - 1) (τ₁ + 1) (g y')) ^ 2 +
        (τ₁ - τ₀) * (∑ y, ∑ y', J y y' * exp (g y) * I y y' +
          ∑ y, ∑ y', J y y' * exp (g y) * I y y')) =
      exp (τ₁ + 1) / 2 * ∑ y, ∑ y', J y y' * (clip (τ₀ - 1) (τ₁ + 1) (g y) -
        clip (τ₀ - 1) (τ₁ + 1) (g y')) ^ 2 +
        (τ₁ - τ₀) * ∑ y, ∑ y', J y y' * exp (g y) * I y y' := by ring
  linarith

end Split2

end Erdos142Lean.KelleyMeka
