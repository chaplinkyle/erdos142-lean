/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Counting forms for majorant transfer (`docs/BIGJUMP_GENERAL.md` §33)

`apCount a b c = Σ_{x,h} a(x) b(x+h) c(x+2h)` on a finite abelian group.

* `apCount_sub_eq`: `Λ(f,f,f) − Λ(g,g,g) = Λ(f−g,f,f) + Λ(g,f−g,f) + Λ(g,g,f−g)`.
* `abs_apCount_le`: `|Λ(a,b,c)| ≤ ‖b‖₁ √(‖a‖₂² ‖c‖₂²)` (physical-space count stability).
* `sum_sq_le_of_le_majorant`: `0 ≤ f ≤ ν` ⇒ `Σ f² ≤ Σ ν²`, the `q = 2` restriction estimate for
  majorants with bounded `E ν² = 1 + V` (by Parseval, `Σ‖f̂‖² ≤ 1 + V`).
* `sum_mul_conv_eq_sum_sift`: `Σ_x a(x) Σ_y a(y) k(x−y) = Σ_h k(h) Σ_x a(x) a(x−h)`: the weight
  `f = 1_A · (1_A ∗ k)` is a `k`-mixture of the sifts `A ∩ (A + h)`.
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The 3AP form `Λ(a,b,c) = Σ_{x,h} a(x) b(x+h) c(x+2h)`. -/
def apCount (a b c : G → ℝ) : ℝ := ∑ x, ∑ h, a x * b (x + h) * c (x + h + h)

theorem apCount_sub_eq (f g : G → ℝ) :
    apCount f f f - apCount g g g =
      apCount (f - g) f f + apCount g (f - g) f + apCount g g (f - g) := by
  simp only [apCount, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun h _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem apCount_eq_sum_sum (a b c : G → ℝ) :
    apCount a b c = ∑ y, b y * ∑ x, a x * c (y + y - x) := by
  have h1 : ∀ x, ∑ h, a x * b (x + h) * c (x + h + h) = ∑ y, a x * b y * c (y + y - x) := by
    intro x
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun h => ?_
    simp only [Equiv.coe_addLeft]
    congr 2
    abel
  simp only [apCount, h1]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  ring

/-- **Physical-space count stability.** `|Λ(a,b,c)| ≤ ‖b‖₁ √(‖a‖₂² ‖c‖₂²)`. -/
theorem abs_apCount_le (a b c : G → ℝ) :
    |apCount a b c| ≤ (∑ y, |b y|) * √((∑ x, a x ^ 2) * ∑ x, c x ^ 2) := by
  rw [apCount_eq_sum_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine Real.abs_le_sqrt ?_
  have hc : ∑ x, c (y + y - x) ^ 2 = ∑ x, c x ^ 2 :=
    Fintype.sum_equiv (Equiv.subLeft (y + y)) _ _ fun x => rfl
  rw [← hc]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

omit [AddCommGroup G] in
/-- **`q = 2` restriction for majorants.** -/
theorem sum_sq_le_of_le_majorant {f ν : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hfν : ∀ x, f x ≤ ν x) :
    ∑ x, f x ^ 2 ≤ ∑ x, ν x ^ 2 :=
  sum_le_sum fun x _ => pow_le_pow_left₀ (hf x) (hfν x) 2

/-- **The scale-`λ` weight is a mixture of sifts.** -/
theorem sum_mul_conv_eq_sum_sift (a k : G → ℝ) :
    ∑ x, a x * ∑ y, a y * k (x - y) = ∑ h, k h * ∑ x, a x * a (x - h) := by
  have h1 : ∀ x, ∑ y, a y * k (x - y) = ∑ h, a (x - h) * k h := fun x =>
    Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => by simp [sub_sub_cancel]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun h _ => sum_congr rfl fun x _ => ?_
  ring

end Erdos142Lean.CapSet.BigJump
