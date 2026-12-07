/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.SoftLayer

/-!
# Smoothing before sifting; fibre averaging of 3AP counts; the KL layer budget
(`BIGJUMP_GENERAL.md` §94)

* `ap3w_avg`: if the fibre variables at the three points of a progression are independent with law
  `π`, the weighted 3AP count of the fibred density equals the count of its fibre average `f̄`.
  This is the exact form of "a soft layer whose values at the three AP points are independent is
  invisible to the 3AP count"; only the averaged background carries the deficit.
* `smooth_transfer`, `conv_mass`: the density of `K ⋆ f` on a window `u` is the density of `f` on
  the window `u ⋆ K` (same total mass). An increment found for the smoothed function is an increment
  for `f` on a convolved window, with no regularity loss.
* `multiplier_le`: `(1 - e^{-bq}) e^{-2tq} ≤ b/(2t)`: after smoothing at constant `t`, a further
  constant-`b` smoothing moves every frequency by at most `b/(2t)`, uniformly in the degree.
* `kl_uniform_eq`, `kl_prod_eq`, `layer_count_le`: the KL divergence of the uniform measure on `A`
  is `log(|G|/|A|)`; KL is additive over independent layers; so `J` layers each using at least `g`
  of KL number at most `L/g`.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Avg

variable {G : Type*} [AddCommGroup G] [Fintype G] {β : Type*} [Fintype β]

/-- Weighted 3AP form. -/
def ap3w (w : G → ℝ) (f₁ f₂ f₃ : G → ℝ) : ℝ :=
  ∑ x, ∑ t, w t * (f₁ x * f₂ (x + t) * f₃ (x + t + t))

theorem ap3w_avg (w : G → ℝ) (π : β → ℝ) (f : β → G → ℝ) :
    ∑ a, ∑ b, ∑ c, π a * π b * π c * ap3w w (f a) (f b) (f c) =
      ap3w w (fun y => ∑ a, π a * f a y) (fun y => ∑ a, π a * f a y)
        (fun y => ∑ a, π a * f a y) := by
  unfold ap3w
  have hR : ∀ x t, w t * ((∑ a, π a * f a x) * (∑ b, π b * f b (x + t)) *
      (∑ c, π c * f c (x + t + t))) =
      ∑ a, ∑ b, ∑ c, π a * π b * π c * (w t * (f a x * f b (x + t) * f c (x + t + t))) := by
    intro x t
    rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  simp_rw [hR, Finset.mul_sum]
  calc ∑ a, ∑ b, ∑ c, ∑ x, ∑ t, π a * π b * π c * (w t * (f a x * f b (x + t) * f c (x + t + t)))
      = ∑ a, ∑ b, ∑ x, ∑ c, ∑ t, π a * π b * π c *
          (w t * (f a x * f b (x + t) * f c (x + t + t))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ c, ∑ t, π a * π b * π c *
          (w t * (f a x * f b (x + t) * f c (x + t + t))) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ x, ∑ a, ∑ b, ∑ c, ∑ t, π a * π b * π c *
          (w t * (f a x * f b (x + t) * f c (x + t + t))) := Finset.sum_comm
    _ = ∑ x, ∑ t, ∑ a, ∑ b, ∑ c, π a * π b * π c *
          (w t * (f a x * f b (x + t) * f c (x + t + t))) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        calc ∑ a, ∑ b, ∑ c, ∑ t, π a * π b * π c *
              (w t * (f a x * f b (x + t) * f c (x + t + t)))
            = ∑ a, ∑ b, ∑ t, ∑ c, π a * π b * π c *
              (w t * (f a x * f b (x + t) * f c (x + t + t))) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ a, ∑ t, ∑ b, ∑ c, π a * π b * π c *
              (w t * (f a x * f b (x + t) * f c (x + t + t))) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = _ := Finset.sum_comm

end Avg

section Transfer

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem smooth_transfer (u K f : G → ℝ) :
    ∑ x, u x * ∑ y, K y * f (x + y) = ∑ z, (∑ x, u x * K (z - x)) * f z := by
  have h : ∀ x, ∑ y, K y * f (x + y) = ∑ z, K (z - x) * f z := fun x =>
    Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => by simp
  simp_rw [h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
  ring

theorem conv_mass (u K : G → ℝ) :
    ∑ z, ∑ x, u x * K (z - x) = (∑ x, u x) * ∑ y, K y := by
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => rfl

end Transfer

theorem multiplier_le (b t q : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    (1 - Real.exp (-(b * q))) * Real.exp (-(2 * t * q)) ≤ b / (2 * t) := by
  have h1 : 1 - Real.exp (-(b * q)) ≤ b * q := by
    linarith [Real.add_one_le_exp (-(b * q))]
  have h2 : q * Real.exp (-(2 * t * q)) ≤ 1 / (2 * t) := by
    have he : 2 * t * q ≤ Real.exp (2 * t * q) := by
      linarith [Real.add_one_le_exp (2 * t * q)]
    rw [Real.exp_neg, le_div_iff₀ (by positivity)]
    have hp : 0 < Real.exp (2 * t * q) := Real.exp_pos _
    calc q * (Real.exp (2 * t * q))⁻¹ * (2 * t) = (2 * t * q) / Real.exp (2 * t * q) := by
          field_simp
      _ ≤ 1 := by rw [div_le_one hp]; exact he
  have h0 : 0 ≤ Real.exp (-(2 * t * q)) := (Real.exp_pos _).le
  calc (1 - Real.exp (-(b * q))) * Real.exp (-(2 * t * q))
      ≤ b * q * Real.exp (-(2 * t * q)) := mul_le_mul_of_nonneg_right h1 h0
    _ = b * (q * Real.exp (-(2 * t * q))) := by ring
    _ ≤ b * (1 / (2 * t)) := mul_le_mul_of_nonneg_left h2 hb
    _ = b / (2 * t) := by ring

section KL

theorem kl_uniform_eq {G : Type*} [Fintype G] (A : Finset G) (hA : A.Nonempty) :
    ∑ _x ∈ A, (1 / (A.card : ℝ)) * Real.log ((1 / (A.card : ℝ)) / (1 / (Fintype.card G : ℝ))) =
      Real.log ((Fintype.card G : ℝ) / A.card) := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hc.ne', one_mul]
  congr 1
  field_simp

theorem kl_prod_eq {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ) (q : β → ℝ)
    (hp : ∀ a, 0 < p a) (hq : ∀ b, 0 < q b) (hp1 : ∑ a, p a = 1) (hq1 : ∑ b, q b = 1) :
    ∑ a, ∑ b, p a * q b * Real.log (p a * q b) =
      ∑ a, p a * Real.log (p a) + ∑ b, q b * Real.log (q b) := by
  have h : ∀ a b, p a * q b * Real.log (p a * q b) =
      q b * (p a * Real.log (p a)) + p a * (q b * Real.log (q b)) := by
    intro a b
    rw [Real.log_mul (hp a).ne' (hq b).ne']
    ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hq1, ← Finset.sum_mul,
    hp1]
  ring

theorem layer_count_le (J : ℕ) (gain : ℕ → ℝ) (g L : ℝ) (hg : 0 < g)
    (hge : ∀ j < J, g ≤ gain j) (hL : ∑ j ∈ Finset.range J, gain j ≤ L) :
    (J : ℝ) ≤ L / g := by
  rw [le_div_iff₀ hg]
  calc (J : ℝ) * g = ∑ _j ∈ Finset.range J, g := by simp
    _ ≤ ∑ j ∈ Finset.range J, gain j :=
        Finset.sum_le_sum fun j hj => hge j (Finset.mem_range.1 hj)
    _ ≤ L := hL

end KL

end Erdos142Lean.KelleyMeka
