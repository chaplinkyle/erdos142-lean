/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Statement (Z): piece mixtures of the local count (`docs/BIGJUMP_GENERAL.md` §24)

The local 3AP count is an exact mixture over pieces, `T = ∑ wᵢ Tᵢ` (§24.2). These lemmas say
what such a mixture can and cannot produce.

* `sum_cube_ge_add_var`: **variance raises the count's normal value.** If `∑ wᵢ = 1`,
  `∑ wᵢ aᵢ = α` and `aᵢ ≥ 0`, then `∑ wᵢ aᵢ³ ≥ α³ + 2α ∑ wᵢ (aᵢ − α)²`.
* `exists_piece_local_deficit`: **a deficit lives inside a piece.** If `∑ wᵢ Tᵢ < (1 − ε)α³`
  with `ε ≤ 1`, some piece has `Tᵢ < (1 − ε) aᵢ³`.
* `exists_piece_local_deficit3`: the same with the three dilated marginals `a, b, c` of a
  Gaussian piece: unless some piece has a dilation mismatch `b < (1 − δ)a` or `c < (1 − δ)a`,
  a deficit `< (1 − ε)(1 − δ)²α³` lives inside a piece.
* `sum_loss_le_of_paid`: **log-volume bookkeeping.** If step `i` loses log-volume
  `ℓᵢ ≤ D (c + C₀ log gᵢ)`, the total loss is `≤ D (c K + C₀ ∑ log gᵢ)`. This is the paid
  criterion in a form that allows anisotropic shrinks (§24.1).
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

variable {ι : Type*}

/-- `∑ wᵢ aᵢ³ ≥ α³ + 2α ∑ wᵢ (aᵢ − α)²` for probability weights and `aᵢ ≥ 0`. -/
theorem sum_cube_ge_add_var (s : Finset ι) (w a : ι → ℝ) {α : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hmean : ∑ i ∈ s, w i * a i = α)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    α ^ 3 + 2 * α * ∑ i ∈ s, w i * (a i - α) ^ 2 ≤ ∑ i ∈ s, w i * a i ^ 3 := by
  have hpt : ∀ i ∈ s, w i * (α ^ 3 + 3 * α ^ 2 * (a i - α) + 2 * α * (a i - α) ^ 2)
      ≤ w i * a i ^ 3 := by
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    nlinarith [mul_nonneg (ha i hi) (sq_nonneg (a i - α))]
  have hsum := Finset.sum_le_sum hpt
  have hexp : ∀ i, w i * (α ^ 3 + 3 * α ^ 2 * (a i - α) + 2 * α * (a i - α) ^ 2)
      = α ^ 3 * w i + 3 * α ^ 2 * (w i * a i) - 3 * α ^ 3 * w i
        + 2 * α * (w i * (a i - α) ^ 2) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hexp i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, hw1, hmean] at hsum
  nlinarith [hsum]

/-- **A deficit lives inside a piece.** -/
theorem exists_piece_local_deficit (s : Finset ι) (w a T : ι → ℝ) {α ε : ℝ} (hα : 0 ≤ α)
    (hε : ε ≤ 1) (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hmean : ∑ i ∈ s, w i * a i = α) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hdef : ∑ i ∈ s, w i * T i < (1 - ε) * α ^ 3) :
    ∃ i ∈ s, T i < (1 - ε) * a i ^ 3 := by
  by_contra h
  push Not at h
  have h1 : ∑ i ∈ s, w i * ((1 - ε) * a i ^ 3) ≤ ∑ i ∈ s, w i * T i :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi))
  have h2 := sum_cube_ge_add_var s w a hw hw1 hmean ha
  have h3 : 0 ≤ 2 * α * ∑ i ∈ s, w i * (a i - α) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))
  have h4 : ∑ i ∈ s, w i * ((1 - ε) * a i ^ 3) = (1 - ε) * ∑ i ∈ s, w i * a i ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have h5 : (1 - ε) * α ^ 3 ≤ (1 - ε) * ∑ i ∈ s, w i * a i ^ 3 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- **Deficit with dilated marginals.** In a Gaussian piece the three points of a local 3AP
have different (dilated) laws, with piece densities `aᵢ, bᵢ, cᵢ`. If `bᵢ, cᵢ ≥ (1 − δ) aᵢ` in
every piece (no dilation mismatch beyond `δ`) and `∑ wᵢ Tᵢ < (1 − ε)(1 − δ)² α³`, then some
piece has a local deficit `Tᵢ < (1 − ε) aᵢ bᵢ cᵢ`. -/
theorem exists_piece_local_deficit3 (s : Finset ι) (w a b c T : ι → ℝ) {α ε δ : ℝ}
    (hα : 0 ≤ α) (hε : ε ≤ 1) (hδ : δ ≤ 1) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hw1 : ∑ i ∈ s, w i = 1) (hmean : ∑ i ∈ s, w i * a i = α) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, (1 - δ) * a i ≤ b i) (hc : ∀ i ∈ s, (1 - δ) * a i ≤ c i)
    (hdef : ∑ i ∈ s, w i * T i < (1 - ε) * (1 - δ) ^ 2 * α ^ 3) :
    ∃ i ∈ s, T i < (1 - ε) * (a i * b i * c i) := by
  by_contra h
  push Not at h
  have hpt : ∀ i ∈ s, w i * ((1 - ε) * (1 - δ) ^ 2 * a i ^ 3) ≤ w i * T i := by
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    have h0 : 0 ≤ (1 - δ) * a i := mul_nonneg (by linarith) (ha i hi)
    have hbc : ((1 - δ) * a i) * ((1 - δ) * a i) ≤ b i * c i :=
      mul_le_mul (hb i hi) (hc i hi) h0 (h0.trans (hb i hi))
    have habc : (1 - δ) ^ 2 * a i ^ 3 ≤ a i * b i * c i := by
      have := mul_le_mul_of_nonneg_left hbc (ha i hi)
      nlinarith [this]
    have := mul_le_mul_of_nonneg_left habc (by linarith : (0 : ℝ) ≤ 1 - ε)
    linarith [h i hi]
  have h1 := Finset.sum_le_sum hpt
  have h4 : ∑ i ∈ s, w i * ((1 - ε) * (1 - δ) ^ 2 * a i ^ 3)
      = (1 - ε) * (1 - δ) ^ 2 * ∑ i ∈ s, w i * a i ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have h2 := sum_cube_ge_add_var s w a hw hw1 hmean ha
  have h3 : 0 ≤ 2 * α * ∑ i ∈ s, w i * (a i - α) ^ 2 :=
    mul_nonneg (by linarith) (Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)))
  have h5 : (1 - ε) * (1 - δ) ^ 2 * α ^ 3 ≤ (1 - ε) * (1 - δ) ^ 2 * ∑ i ∈ s, w i * a i ^ 3 :=
    mul_le_mul_of_nonneg_left (by linarith)
      (mul_nonneg (by linarith) (sq_nonneg _))
  linarith

/-- **Log-volume bookkeeping for paid steps.** -/
theorem sum_loss_le_of_paid (s : Finset ι) (loss lg : ι → ℝ) {D c C₀ : ℝ}
    (hstep : ∀ i ∈ s, loss i ≤ D * (c + C₀ * lg i)) :
    ∑ i ∈ s, loss i ≤ D * (c * s.card + C₀ * ∑ i ∈ s, lg i) := by
  calc ∑ i ∈ s, loss i ≤ ∑ i ∈ s, D * (c + C₀ * lg i) := Finset.sum_le_sum hstep
    _ = D * (c * s.card + C₀ * ∑ i ∈ s, lg i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring

end Erdos142Lean.CapSet.BigJump
