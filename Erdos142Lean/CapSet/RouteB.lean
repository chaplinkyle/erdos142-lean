/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Translate-type steps and their cost (`docs/BIGJUMP_GENERAL.md` §20)

The 3AP shell bound used in §20 is `sq_sub_le_of_shell` (`CovariantPeriods.lean`, §18).

* `sub_log_one_add_le_sq`, `sq_div_le_sub_log_one_add`: the scalar factors of the Gaussian
  regularity law. `λ²/(2(1+λ)) ≤ λ − log(1+λ) ≤ λ²` for `λ ≥ 0`, so
  `KL(N(0,(1+λ)) ‖ N(0,1)) = (λ − log(1+λ))/2 ≍ λ²` per coordinate: the `ℓ⁴` budget `Σ sᵢ⁴`.
* `card_late_le`: **amortisation.** If the density potential grows by `1 + κ` per step and stays
  `≤ 1`, at most `log(1/α*)/log(1+κ) + 1` steps have density `≥ α*`.
-/

open Finset Real

namespace Erdos142Lean.CapSet.BigJump

/-! ### The Gaussian regularity law -/

/-- `λ − log(1+λ) ≤ λ²` for `λ ≥ 0`. -/
theorem sub_log_one_add_le_sq {l : ℝ} (hl : 0 ≤ l) : l - log (1 + l) ≤ l ^ 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + l)
  have h2 : 1 - (1 + l)⁻¹ = l / (1 + l) := by field_simp; ring
  have h3 : l - l ^ 2 ≤ l / (1 + l) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg l, mul_nonneg hl (sq_nonneg l)]
  linarith

/-- `λ²/(2(1+λ)) ≤ λ − log(1+λ)` for `λ ≥ 0` (monotonicity: the difference has derivative
`λ²/(2(1+λ)²) ≥ 0` and vanishes at `0`). -/
theorem sq_div_le_sub_log_one_add {l : ℝ} (hl : 0 ≤ l) :
    l ^ 2 / (2 * (1 + l)) ≤ l - log (1 + l) := by
  let f : ℝ → ℝ := fun t => t - log (1 + t) - t ^ 2 / (2 * (1 + t))
  have hderiv : ∀ t, 0 ≤ t → HasDerivAt f (t ^ 2 / (2 * (1 + t) ^ 2)) t := by
    intro t ht
    have h1t : (1 + t) ≠ 0 := by linarith
    have hlog : HasDerivAt (fun t => log (1 + t)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_id t).const_add 1).log h1t
      simpa using this
    have hq : HasDerivAt (fun t : ℝ => t ^ 2 / (2 * (1 + t)))
        ((2 * t * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2) t := by
      have hn : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hd : HasDerivAt (fun t : ℝ => 2 * (1 + t)) 2 t := by
        simpa using ((hasDerivAt_id t).const_add 1).const_mul 2
      exact hn.div hd (by positivity)
    have := ((hasDerivAt_id' t).sub hlog).sub hq
    refine this.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t (le_of_lt ht)).deriv]
      positivity
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hl) hl
  simp only [f, add_zero, log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, mul_one] at this
  linarith

/-! ### Amortisation -/

/-- **Few late steps.** If `0 < α j ≤ 1` and `α (j+1) ≥ (1+κ) α j` for `j < K` (`κ > 0`), then
at most `log(1/α*)/log(1+κ) + 1` indices `j < K` have `α j ≥ α*` (`0 < α* ≤ 1`). -/
theorem card_late_le {K : ℕ} {κ αs : ℝ} (α : ℕ → ℝ) (hκ : 0 < κ) (hαs : 0 < αs)
    (hαs1 : αs ≤ 1) (hα1 : ∀ j, α j ≤ 1) (hstep : ∀ j < K, (1 + κ) * α j ≤ α (j + 1)) :
    (((range K).filter (fun j => αs ≤ α j)).card : ℝ) ≤ log (1 / αs) / log (1 + κ) + 1 := by
  set J := (range K).filter (fun j => αs ≤ α j)
  have hlogκ : 0 < log (1 + κ) := Real.log_pos (by linarith)
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · rw [hJ, card_empty, Nat.cast_zero]
    have : 0 ≤ log (1 / αs) := by
      rw [one_div, Real.log_inv]
      linarith [Real.log_nonpos hαs.le hαs1]
    have := div_nonneg this hlogκ.le
    linarith
  · set j₀ := J.min' hJ
    set j₁ := J.max' hJ
    have hj₀ : αs ≤ α j₀ := (mem_filter.mp (J.min'_mem hJ)).2
    have hj₁K : j₁ < K := mem_range.mp (mem_filter.mp (J.max'_mem hJ)).1
    have hle : j₀ ≤ j₁ := J.min'_le _ (J.max'_mem hJ)
    -- growth from `j₀` to `j₁`
    have hgrow : ∀ n, j₀ + n ≤ j₁ → α j₀ * (1 + κ) ^ n ≤ α (j₀ + n) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        have h2 := hstep (j₀ + n) (by omega)
        rw [pow_succ, ← add_assoc]
        nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + κ) n]
    have hfin := hgrow (j₁ - j₀) (by omega)
    rw [Nat.add_sub_cancel' hle] at hfin
    have hcard : J.card ≤ j₁ - j₀ + 1 := by
      have hsub : J ⊆ Icc j₀ j₁ := fun j hj =>
        mem_Icc.mpr ⟨J.min'_le j hj, J.le_max' j hj⟩
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      omega
    have hpow : αs * (1 + κ) ^ (j₁ - j₀) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hj₀ (by positivity)) (hfin.trans (hα1 j₁))
    have hlog : ((j₁ - j₀ : ℕ) : ℝ) * log (1 + κ) ≤ log (1 / αs) := by
      have hpos : 0 < αs * (1 + κ) ^ (j₁ - j₀) := by positivity
      have := Real.log_le_log hpos hpow
      rw [Real.log_mul hαs.ne' (by positivity), Real.log_pow, Real.log_one] at this
      rw [one_div, Real.log_inv]; linarith
    have : ((j₁ - j₀ : ℕ) : ℝ) ≤ log (1 / αs) / log (1 + κ) := by
      rw [le_div_iff₀ hlogκ]; exact hlog
    have hc : (J.card : ℝ) ≤ ((j₁ - j₀ : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith

end Erdos142Lean.CapSet.BigJump
