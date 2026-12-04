/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The coset sign rule in `𝔽₃ⁿ` (`docs/BIGJUMP_GENERAL.md` §64.2, §65)

For a direction `γ ≠ 0` of `𝔽₃ⁿ`, let `b_j = |A ∩ {γ·x = j}|/|A| − 1/3` (so `Σ b_j = 0`). Then
`μ̂(γ) = b₀ + b₁ω + b₂ω²` (up to complex conjugation, which does not change the real part
of the cube) and the `γ`-term of the 3AP count is `μ̂(γ)³`. This file proves the
elementary identity `Re (b₀ + b₁ω + b₂ω²)³ = (27/2) b₀b₁b₂`, so a direction lowers the 3AP count
exactly when one coset is light and two are heavy.

* `omega3`, `omega3_sum`, `omega3_cube`: `ω = -1/2 + (√3/2) i`, `1 + ω + ω² = 0`, `ω³ = 1`.
* `re_coset_cube`: the identity.
* `re_coset_cube_neg_iff`: the sign rule.
-/

namespace Erdos142Lean.CapSet.CosetSign

open Complex

/-- The primitive cube root of unity `-1/2 + (√3/2) i`. -/
noncomputable def omega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma sqrt3_mul_self : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

theorem omega3_sum : 1 + omega3 + omega3 ^ 2 = 0 := by
  have h3 := sqrt3_mul_self
  apply Complex.ext <;> simp [omega3, pow_two]
  · linear_combination (-1 / 4 : ℝ) * h3
  · ring

theorem omega3_cube : omega3 ^ 3 = 1 := by
  have h3 := sqrt3_mul_self
  apply Complex.ext <;> simp [omega3, pow_succ]
  · linear_combination (3 / 8 : ℝ) * h3
  · linear_combination (-(Real.sqrt 3) / 8) * h3

/-- **Coset identity.** If `b₀ + b₁ + b₂ = 0` then `Re (b₀ + b₁ω + b₂ω²)³ = (27/2) b₀ b₁ b₂`. -/
theorem re_coset_cube (b0 b1 b2 : ℝ) (h : b0 + b1 + b2 = 0) :
    (((b0 : ℂ) + b1 * omega3 + b2 * omega3 ^ 2) ^ 3).re = 27 / 2 * b0 * b1 * b2 := by
  have h3 := sqrt3_mul_self
  have hz : (b0 : ℂ) + b1 * omega3 + b2 * omega3 ^ 2 =
      ⟨3 / 2 * b0, Real.sqrt 3 / 2 * (b1 - b2)⟩ := by
    apply Complex.ext <;> simp [omega3, pow_two]
    · linear_combination (-b2 / 4) * h3 + (-1 / 2) * h
    · ring
  rw [hz]
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  have hb0 : b0 = -b1 - b2 := by linarith
  subst hb0
  linear_combination (-3 * (3 / 2 * (-b1 - b2)) * (b1 - b2) ^ 2 / 4) * h3

/-- **Sign rule.** The `γ`-term lowers the 3AP count iff `b₀ b₁ b₂ < 0`, i.e. (as `Σ b_j = 0`)
exactly one coset is light. -/
theorem re_coset_cube_neg_iff (b0 b1 b2 : ℝ) (h : b0 + b1 + b2 = 0) :
    (((b0 : ℂ) + b1 * omega3 + b2 * omega3 ^ 2) ^ 3).re < 0 ↔ b0 * b1 * b2 < 0 := by
  rw [re_coset_cube b0 b1 b2 h]
  constructor <;> intro h' <;> nlinarith

end Erdos142Lean.CapSet.CosetSign
