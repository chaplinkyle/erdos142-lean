/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.AmbientPeriods

/-!
# Exponent bookkeeping for a (D_full) width shrink (`docs/BIGJUMP_GENERAL.md` §43)

`LogLogFreePaidStep` asks for `ρ' ≥ λ₀ (α/α')^{C₀} ρ`. This file records the exact gain
a (D_full) shrink must earn, in the two forms used in BJ §40 and in that hypothesis.

* `paid_uniform_two_pow`: a uniform radius shrink `ρ' = 2^{−J} ρ` is paid iff
  `λ₀ * 2^J ≤ g^{C₀}`.
* `paid_volume_two_pow`: an anisotropic shrink of `r` old widths by `2^{−J}`
  (log-volume `r J log 2`, the cost in BJ §40) is paid, in the volume form matching a
  rank-`D` Bohr set, iff `λ₀^D * 2^{r J} ≤ g^{C₀ * D}`.
* `unpaid_volume_of_pow_lt`, `unpaid_volume_of_one_add_lt`: the volume law fails when
  the displayed inequality is reversed, including the first-order bound `g ≤ 1+δ`.
-/

namespace Erdos142Lean.CapSet.BigJump

/-- **Uniform-radius (D_full) shrink.** A shrink `x = 2^{−J}` is paid for gain `g` iff
`λ₀ 2^J ≤ g^{C₀}`. -/
theorem paid_uniform_two_pow {g lam : ℝ} (C₀ J : ℕ) (hg : 0 < g) (_hlam : 0 < lam) :
    lam * (1 / g) ^ C₀ ≤ ((2 : ℝ) ^ J)⁻¹ ↔ lam * (2 : ℝ) ^ J ≤ g ^ C₀ := by
  have hx : 0 < ((2 : ℝ) ^ J)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) _)
  rw [paid_iff C₀ hx hg, div_inv_eq_mul]

/-- `a ≤ b⁻¹` iff `a * b ≤ 1`, for `0 < b`. -/
theorem le_inv_iff_mul_le_one {a b : ℝ} (hb : 0 < b) : a ≤ b⁻¹ ↔ a * b ≤ 1 := by
  rw [← mul_le_mul_iff_of_pos_right hb, inv_mul_cancel₀ hb.ne']

/-- **Anisotropic volume form.** A shrink of `r` widths by `2^{−J}` is paid iff
`λ₀^D * 2^{r J} ≤ g^{C₀ D}`. This compares the log-volume `r J log 2` with the budget
`D (log(1/λ₀) + C₀ log g)`. -/
theorem paid_volume_two_pow {g lam : ℝ} (C₀ r J D : ℕ)
    (hg : 0 < g) (_hlam : 0 < lam) :
    (lam * (1 / g) ^ C₀) ^ D ≤ ((2 : ℝ) ^ (r * J))⁻¹ ↔
      lam ^ D * (2 : ℝ) ^ (r * J) ≤ g ^ (C₀ * D) := by
  have h2p : 0 < (2 : ℝ) ^ (r * J) := pow_pos (by norm_num) _
  have hgP : 0 < g ^ (C₀ * D) := pow_pos hg _
  have hinv : (1 / g) ^ (C₀ * D) = (g ^ (C₀ * D))⁻¹ := by
    rw [one_div, inv_pow]
  constructor
  · intro h
    have h1 : (lam * (1 / g) ^ C₀) ^ D * (2 : ℝ) ^ (r * J) ≤ 1 :=
      (le_inv_iff_mul_le_one h2p).mp h
    have h2 : lam ^ D * (1 / g) ^ (C₀ * D) * (2 : ℝ) ^ (r * J) ≤ 1 := by
      convert h1 using 2
      rw [mul_pow, ← pow_mul]
    have h3 : lam ^ D * (2 : ℝ) ^ (r * J) * (g ^ (C₀ * D))⁻¹ ≤ 1 := by
      rw [hinv] at h2
      convert h2 using 1
      exact mul_right_comm _ _ _
    rwa [mul_inv_le_iff₀ hgP, one_mul] at h3
  · intro h
    have h1 : lam ^ D * (2 : ℝ) ^ (r * J) * (g ^ (C₀ * D))⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ hgP).mpr (by rwa [one_mul])
    have h2 : lam ^ D * (1 / g) ^ (C₀ * D) * (2 : ℝ) ^ (r * J) ≤ 1 := by
      rw [hinv]
      convert h1 using 1
      exact mul_right_comm _ _ _
    have h3 : (lam * (1 / g) ^ C₀) ^ D * (2 : ℝ) ^ (r * J) ≤ 1 := by
      convert h2 using 2
      rw [mul_pow, ← pow_mul]
    exact (le_inv_iff_mul_le_one h2p).mpr h3

/-- The volume law fails when `g^{C₀ D} < λ₀^D 2^{r J}`. -/
theorem unpaid_volume_of_pow_lt {g lam : ℝ} (C₀ r J D : ℕ)
    (hg : 0 < g) (hlam : 0 < lam)
    (h : g ^ (C₀ * D) < lam ^ D * (2 : ℝ) ^ (r * J)) :
    ¬ (lam * (1 / g) ^ C₀) ^ D ≤ ((2 : ℝ) ^ (r * J))⁻¹ := by
  rw [paid_volume_two_pow C₀ r J D hg hlam]
  exact not_le.mpr h

/-- The volume law fails if `g ≤ 1+δ` and `(1+δ)^{C₀ D} < λ₀^D 2^{r J}`. -/
theorem unpaid_volume_of_one_add_lt {g δ lam : ℝ} (C₀ r J D : ℕ)
    (hg : 0 < g) (_hδ : 0 ≤ δ) (hgle : g ≤ 1 + δ) (hlam : 0 < lam)
    (h : (1 + δ) ^ (C₀ * D) < lam ^ D * (2 : ℝ) ^ (r * J)) :
    ¬ (lam * (1 / g) ^ C₀) ^ D ≤ ((2 : ℝ) ^ (r * J))⁻¹ := by
  rw [paid_volume_two_pow C₀ r J D hg hlam]
  intro hp
  have : g ^ (C₀ * D) ≤ (1 + δ) ^ (C₀ * D) :=
    pow_le_pow_left₀ (le_of_lt hg) hgle _
  linarith

end Erdos142Lean.CapSet.BigJump
