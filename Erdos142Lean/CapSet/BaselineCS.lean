/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# The baseline `β₀ = ⟨h, ν⟩` by Cauchy–Schwarz (`docs/BIGJUMP_GENERAL.md` §53)

For a test measure of the form `ν = ψ ∘ ψ`, `ν(t) = Σ_z ψ(z) ψ(z + t)`:

* `sum_conv_mul_conv`: `Σ_y (f ∗ ψ)(y) (g ∗ ψ)(y) = Σ_{x,x'} f(x) g(x') ν(x - x')`.
* `pair_sq_le`: `(Σ f g ν)² ≤ (Σ f f ν)(Σ g g ν)`.
* `selfCorr_neg`, `pair_self_nonneg`, `pair_linear_ge`: `ν` is symmetric and
  positive, so `S(f,f) ≥ 2α S(f,g) − α² S(g,g)` (linear form; `β₀ ≥ 2δ − 1`).
* `baseline_ge_of_pair`: with `f = 1_A`, `g = 1_B` (or theta weights `1_A b`, `b`),
  `β₀ ≥ m̄² / m̄_B`, where `m̄` is the average `ν`-mass of `B` seen from `A` and
  `m̄_B` the same from `B`.
-/

namespace Erdos142Lean.CapSet.BaselineCS

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `ν = ψ ∘ ψ`. -/
def selfCorr (ψ : G → ℝ) (t : G) : ℝ := ∑ z, ψ z * ψ (z + t)

theorem sum_conv_mul_conv (f g ψ : G → ℝ) :
    ∑ y, (∑ x, f x * ψ (y - x)) * (∑ x', g x' * ψ (y - x')) =
      ∑ x, ∑ x', f x * g x' * selfCorr ψ (x - x') := by
  simp_rw [sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  unfold selfCorr
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun y => ?_
  simp only [Equiv.subRight_apply]
  have : y - x + (x - x') = y - x' := by abel
  rw [this]
  ring

theorem pair_sq_le (f g ψ : G → ℝ) :
    (∑ x, ∑ x', f x * g x' * selfCorr ψ (x - x')) ^ 2 ≤
      (∑ x, ∑ x', f x * f x' * selfCorr ψ (x - x')) *
        (∑ x, ∑ x', g x * g x' * selfCorr ψ (x - x')) := by
  rw [← sum_conv_mul_conv, ← sum_conv_mul_conv, ← sum_conv_mul_conv]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun y => ∑ x, f x * ψ (y - x))
    (fun y => ∑ x, g x * ψ (y - x))
  simpa [sq] using hcs

/-- **Baseline from the pair inequality.** Write `S_AA = α|A| β₀`, `S_AB = |A| m̄`,
`S_BB = |B| m̄_B` with `|A| = α |B|`, `α > 0`. Then `β₀ ≥ m̄² / m̄_B`. -/
theorem baseline_ge_of_pair {SAA SAB SBB a b α β₀ m mB : ℝ}
    (hpair : SAB ^ 2 ≤ SAA * SBB) (hAA : SAA = α * a * β₀) (hAB : SAB = a * m)
    (hBB : SBB = b * mB) (hab : a = α * b) (hα : 0 < α) (ha : 0 < a) (hmB : 0 < mB) :
    m ^ 2 / mB ≤ β₀ := by
  rw [div_le_iff₀ hmB]
  subst hAA hAB hBB
  have hb : 0 < b := by
    rcases lt_or_ge 0 b with h | h
    · exact h
    · nlinarith
  have hkey : a ^ 2 * m ^ 2 ≤ a ^ 2 * (β₀ * mB) := by
    have : (a * m) ^ 2 ≤ α * a * β₀ * (b * mB) := hpair
    have e : α * a * β₀ * (b * mB) = a * (α * b) * (β₀ * mB) := by ring
    rw [e, ← hab] at this
    nlinarith
  exact le_of_mul_le_mul_left hkey (by positivity)

theorem selfCorr_neg (ψ : G → ℝ) (t : G) : selfCorr ψ (-t) = selfCorr ψ t := by
  unfold selfCorr
  refine Fintype.sum_equiv (Equiv.addRight (-t)) _ _ fun z => ?_
  simp only [Equiv.coe_addRight, neg_add_cancel_right]
  rw [mul_comm]

/-- Positivity: `Σ_{x,x'} u(x) u(x') ν(x - x') = ‖u ∗ ψ‖² ≥ 0`. -/
theorem pair_self_nonneg (u ψ : G → ℝ) :
    0 ≤ ∑ x, ∑ x', u x * u x' * selfCorr ψ (x - x') := by
  rw [← sum_conv_mul_conv]
  exact sum_nonneg fun y _ => mul_self_nonneg _

/-- **Linear baseline (positivity).** `S(f,f) ≥ 2α S(f,g) − α² S(g,g)`. In the
group model (`g ≡ 1`) this is `β₀ ≥ 1`; in general it gives `β₀ ≥ 2δ − 1`. -/
theorem pair_linear_ge (f g ψ : G → ℝ) (α : ℝ) :
    2 * α * (∑ x, ∑ x', f x * g x' * selfCorr ψ (x - x')) -
        α ^ 2 * (∑ x, ∑ x', g x * g x' * selfCorr ψ (x - x')) ≤
      ∑ x, ∑ x', f x * f x' * selfCorr ψ (x - x') := by
  have h := pair_self_nonneg (fun x => f x - α * g x) ψ
  have hsym : (∑ x, ∑ x', g x * f x' * selfCorr ψ (x - x')) =
      ∑ x, ∑ x', f x * g x' * selfCorr ψ (x - x') := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    rw [← selfCorr_neg ψ (x' - x), neg_sub]
    ring
  have hexp : (∑ x, ∑ x', (f x - α * g x) * (f x' - α * g x') * selfCorr ψ (x - x')) =
      (∑ x, ∑ x', f x * f x' * selfCorr ψ (x - x')) -
        α * (∑ x, ∑ x', f x * g x' * selfCorr ψ (x - x')) -
        α * (∑ x, ∑ x', g x * f x' * selfCorr ψ (x - x')) +
        α ^ 2 * (∑ x, ∑ x', g x * g x' * selfCorr ψ (x - x')) := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    ring
  rw [hexp, hsym] at h
  linarith

end Erdos142Lean.CapSet.BaselineCS
