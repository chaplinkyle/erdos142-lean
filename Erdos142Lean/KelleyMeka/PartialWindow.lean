/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.WeightedLedger
import Erdos142Lean.KelleyMeka.SlabSplit

/-!
# Partial Mehler kernels and the `η`-margin one-sided split (`BIGJUMP_GENERAL.md` §88)

Round 28, `(G0-in″)`: resample only part of the window.

* `partialJ σ κo κn = mehlerJ (σ ∗ κo) κn` keeps the centre `X` *and* the `κo`-component and
  resamples only the `κn`-component. `partialJ_symm`, `partialJ_marginal`, `partialJ_stationary`:
  it is symmetric with both marginals `σ ∗ (κo ∗ κn)` (when `Σ κn = 1`), so the window
  `σ ∗ κo ∗ κn` is exactly invariant. `partialJ_moved`: the moved measure is rows of `κn` only.
* `prodK_stationary`: on a product `X × Y`, the tensor product of two stationary kernels is
  stationary for the product weight (the "old × new" decomposition; take the identity kernel on
  the old factor for a kernel that never moves old coordinates).
* `idK_stationary`: the identity kernel is stationary for every weight.
* `loss_zero_of_fixed`: if a kernel never changes a coordinate `p` and the test function depends
  only on `p`, the pairing loss vanishes. Structure living only in unmoved (old) directions costs
  nothing; it also gains nothing (§88).
* `pair_split_pointwise_eta`, `onesided_split_eta`: `SlabSplit.onesided_split` with the margin
  `1` replaced by any `η`; with `η < τ₀` the clipped band excludes the typical region `g ≈ 0`.
* `ring_paid`: a ring increment of gain `ε / (C d η)` at width ratio `η` is paid with `C₀ = 2`
  once `η ≤ ε² / (lam C² d²)`.
-/

open Finset Real

namespace Erdos142Lean.KelleyMeka

section Partial

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The partial Mehler kernel: keep `X` and the `κo`-component, resample the `κn`-component. -/
def partialJ (σ κo κn : G → ℝ) (z z' : G) : ℝ := mehlerJ (convW σ κo) κn z z'

theorem partialJ_symm (σ κo κn : G → ℝ) (z z' : G) :
    partialJ σ κo κn z z' = partialJ σ κo κn z' z :=
  mehlerJ_symm _ _ z z'

theorem partialJ_marginal (σ κo κn : G → ℝ) (hn : ∑ z, κn z = 1) (z : G) :
    ∑ z', partialJ σ κo κn z z' = convW σ (convW κo κn) z := by
  unfold partialJ
  rw [mehlerJ_marginal _ _ hn, convW_assoc]

theorem partialJ_stationary (σ κo κn : G → ℝ) (hn : ∑ z, κn z = 1) (z' : G) :
    ∑ z, partialJ σ κo κn z z' = convW σ (convW κo κn) z' := by
  unfold partialJ
  rw [mehlerJ_stationary _ _ hn, convW_assoc]

theorem partialJ_moved (σ κo κn F : G → ℝ) (z' : G) :
    ∑ z, F z * partialJ σ κo κn z z' =
      ∑ X, (convW σ κo X * ∑ z, F z * κn (z - X)) * κn (z' - X) :=
  moved_measure_eq _ _ F z'

end Partial

section Product

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem prodK_stationary (w₁ : X → ℝ) (w₂ : Y → ℝ) (K₁ : X → X → ℝ) (K₂ : Y → Y → ℝ)
    (h₁ : ∀ x', ∑ x, w₁ x * K₁ x x' = w₁ x') (h₂ : ∀ y', ∑ y, w₂ y * K₂ y y' = w₂ y')
    (z' : X × Y) :
    ∑ z : X × Y, w₁ z.1 * w₂ z.2 * (K₁ z.1 z'.1 * K₂ z.2 z'.2) = w₁ z'.1 * w₂ z'.2 := by
  rw [Fintype.sum_prod_type, ← h₁ z'.1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← h₂ z'.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem idK_stationary [DecidableEq X] (w : X → ℝ) (x' : X) :
    ∑ x, w x * (if x = x' then 1 else 0) = w x' := by
  simp

theorem loss_zero_of_fixed {Z P : Type*} [Fintype Z] (J : Z → Z → ℝ) (p : Z → P)
    (hfix : ∀ z z', J z z' ≠ 0 → p z = p z') (F : Z → ℝ) (ψ : P → ℝ) :
    ∑ z, ∑ z', F z * J z z' * (ψ (p z) - ψ (p z')) = 0 := by
  refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => ?_
  by_cases h : J z z' = 0
  · rw [h]; ring
  · rw [hfix z z' h, sub_self, mul_zero]

end Product

theorem ring_paid (lam C d ε η : ℝ) (hlam : 0 < lam) (hC : 0 < C) (hd : 0 < d) (hε : 0 < ε)
    (hη : 0 < η) (hsmall : η ≤ ε ^ 2 / (lam * C ^ 2 * d ^ 2)) :
    lam * ((C * d * η) / ε) ^ 2 ≤ η := by
  have hpos : 0 < lam * C ^ 2 * d ^ 2 := by positivity
  rw [le_div_iff₀ hpos] at hsmall
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [hη]


section EtaSplit

variable {Y : Type*} [Fintype Y]

theorem pair_split_pointwise_eta (a b τ₀ τ₁ η : ℝ) (hτ : τ₀ ≤ τ₁) :
    (exp a - exp b) * (clip τ₀ τ₁ a - clip τ₀ τ₁ b) ≤
      exp (τ₁ + η) * (clip (τ₀ - η) (τ₁ + η) a - clip (τ₀ - η) (τ₁ + η) b) ^ 2 +
        (τ₁ - τ₀) * (exp a + exp b) *
          (if η ≤ |a - b| ∧ clip τ₀ τ₁ a ≠ clip τ₀ τ₁ b then 1 else 0) := by
  have hsq : 0 ≤ exp (τ₁ + η) * (clip (τ₀ - η) (τ₁ + η) a - clip (τ₀ - η) (τ₁ + η) b) ^ 2 := by
    positivity
  have hh := clip_sub_abs_le τ₀ τ₁ a b
  have hab := clip_bounds τ₀ τ₁ a hτ
  have hbb := clip_bounds τ₀ τ₁ b hτ
  have hhΔ : |clip τ₀ τ₁ a - clip τ₀ τ₁ b| ≤ τ₁ - τ₀ := by
    rw [abs_le]; constructor <;> linarith
  by_cases heq0 : clip τ₀ τ₁ a = clip τ₀ τ₁ b
  · rw [heq0, sub_self, mul_zero]
    have : 0 ≤ (τ₁ - τ₀) * (exp a + exp b) *
        (if η ≤ |a - b| ∧ clip τ₀ τ₁ b ≠ clip τ₀ τ₁ b then 1 else 0) := by
      have : (0 : ℝ) ≤ if η ≤ |a - b| ∧ clip τ₀ τ₁ b ≠ clip τ₀ τ₁ b then 1 else 0 := by
        split_ifs <;> norm_num
      have := exp_pos a; have := exp_pos b
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by assumption)
    linarith
  by_cases hbig : η ≤ |a - b|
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
    have hlt : |a - b| < η := lt_of_not_ge hbig
    by_cases heq : clip τ₀ τ₁ a = clip τ₀ τ₁ b
    · rw [heq, sub_self, mul_zero]; exact hsq
    · -- both points lie in `(τ₀ - η, τ₁ + η)`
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
      have ha1 : τ₀ - η ≤ a := by rcases hlo with h | h <;> linarith
      have hb1 : τ₀ - η ≤ b := by rcases hlo with h | h <;> linarith
      have ha2 : a ≤ τ₁ + η := by rcases hhi with h | h <;> linarith
      have hb2 : b ≤ τ₁ + η := by rcases hhi with h | h <;> linarith
      rw [clip_of_mem _ _ a ha1 ha2, clip_of_mem _ _ b hb1 hb2]
      have he := abs_exp_sub_exp_le a b (τ₁ + η) ha2 hb2
      calc (exp a - exp b) * (clip τ₀ τ₁ a - clip τ₀ τ₁ b)
          ≤ |exp a - exp b| * |clip τ₀ τ₁ a - clip τ₀ τ₁ b| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ (exp (τ₁ + η) * |a - b|) * |a - b| :=
            mul_le_mul he hh (abs_nonneg _) (by positivity)
        _ = exp (τ₁ + η) * (a - b) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]


theorem onesided_split_eta (η : ℝ) (J : Y → Y → ℝ) (hJ : ∀ y y', 0 ≤ J y y')
    (hsymm : ∀ y y', J y y' = J y' y) (g : Y → ℝ) (τ₀ τ₁ : ℝ) (hτ : τ₀ ≤ τ₁) :
    ∑ y, ∑ y', J y y' * exp (g y) * (clip τ₀ τ₁ (g y) - clip τ₀ τ₁ (g y')) ≤
      exp (τ₁ + η) / 2 *
          ∑ y, ∑ y', J y y' * (clip (τ₀ - η) (τ₁ + η) (g y) - clip (τ₀ - η) (τ₁ + η) (g y')) ^ 2 +
        (τ₁ - τ₀) * ∑ y, ∑ y', J y y' * exp (g y) *
          (if η ≤ |g y - g y'| ∧ clip τ₀ τ₁ (g y) ≠ clip τ₀ τ₁ (g y') then 1 else 0) := by
  rw [pair_symm_identity J hsymm (fun y => exp (g y)) (fun y => clip τ₀ τ₁ (g y))]
  set I : Y → Y → ℝ := fun y y' =>
    if η ≤ |g y - g y'| ∧ clip τ₀ τ₁ (g y) ≠ clip τ₀ τ₁ (g y') then 1 else 0 with hI
  have hIs : ∀ y y', I y y' = I y' y := fun y y' => by
    simp only [hI]; rw [abs_sub_comm]; simp only [ne_comm]
  have hpt : ∀ y y', J y y' * (exp (g y) - exp (g y')) * (clip τ₀ τ₁ (g y) - clip τ₀ τ₁ (g y')) ≤
      exp (τ₁ + η) * (J y y' * (clip (τ₀ - η) (τ₁ + η) (g y) -
        clip (τ₀ - η) (τ₁ + η) (g y')) ^ 2) +
      (τ₁ - τ₀) * (J y y' * exp (g y) * I y y' + J y y' * exp (g y') * I y y') := fun y y' => by
    have := mul_le_mul_of_nonneg_left (pair_split_pointwise_eta (g y) (g y') τ₀ τ₁ η hτ) (hJ y y')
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
      1 / 2 * (exp (τ₁ + η) * ∑ y, ∑ y', J y y' * (clip (τ₀ - η) (τ₁ + η) (g y) -
        clip (τ₀ - η) (τ₁ + η) (g y')) ^ 2 +
        (τ₁ - τ₀) * (∑ y, ∑ y', J y y' * exp (g y) * I y y' +
          ∑ y, ∑ y', J y y' * exp (g y) * I y y')) :=
    mul_le_mul_of_nonneg_left hsum (by norm_num)
  have e2 : 1 / 2 * (exp (τ₁ + η) * ∑ y, ∑ y', J y y' * (clip (τ₀ - η) (τ₁ + η) (g y) -
        clip (τ₀ - η) (τ₁ + η) (g y')) ^ 2 +
        (τ₁ - τ₀) * (∑ y, ∑ y', J y y' * exp (g y) * I y y' +
          ∑ y, ∑ y', J y y' * exp (g y) * I y y')) =
      exp (τ₁ + η) / 2 * ∑ y, ∑ y', J y y' * (clip (τ₀ - η) (τ₁ + η) (g y) -
        clip (τ₀ - η) (τ₁ + η) (g y')) ^ 2 +
        (τ₁ - τ₀) * ∑ y, ∑ y', J y y' * exp (g y) * I y y' := by ring
  linarith

end EtaSplit

end Erdos142Lean.KelleyMeka
