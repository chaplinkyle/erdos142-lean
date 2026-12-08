/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.TentLocal

/-!
# Paying for a level-1 slab (`docs/BIGJUMP_GENERAL.md` §125)

`TentLocal.level1_slab` loses `1/d` over the `d` old directions. This file records three ways to pay
for that loss and what each one needs.

* `level1_slab_batch` (concentration): if the directions outside a batch `E ⊆ D` carry at most
  `t/2` of the level-1 deficit, one direction of `E` carries a slab deficit `≥ t/(4|E|)`. With
  `|E| ≍ u⁴` (one Chang batch) this is the missing power of `u`.
* `abs_sum_mul_le_coeffs` and `level1_slab_saturated` (saturation): if each tent `h_j` expands as
  `∑_m c_m φ_m` and the coefficients `|∑ f φ_m|` of a direction are `≤ η` (the direction is
  saturated, i.e. its dilates carry no increment beyond `η`), then `|∑ f h_j| ≤ η ∑ |c_m|`, and the
  outside directions can be dropped once `|D \ E| · η · ∑|c_m| ≤ t/2`.
* `exp_log_le_of_gain` (weighted ledger): a same-rank step of gain `1 + κ` (`0 < κ ≤ 1`) whose width
  costs a volume factor `C ≥ 1` satisfies the `MixedLedger.card_lt_of_mixed` same-rank clause
  `vol ≤ exp (Cs · log (gain)) · vol'` with `Cs = 2 log C / κ`. For `κ ≍ Δ/d` this gives `Cs ≍ d`.
* `box_expand`, `powerset_sum_split`, `box_gain_of_levels` (sign-adapted product box, partner R65
  item 1): with box factors `1 + g_j`, the level-1 terms add instead of being averaged, so a
  level-1 total `≥ t` and levels `≥ 2` losing `≤ t/2` give a gain `≥ t/2` independent of `|I|`.

No improvement is claimed.
-/

namespace Erdos142Lean.KelleyMeka.LevelLedger

open Finset

variable {ι κι : Type*}

/-- **Concentration on a batch.** -/
theorem level1_slab_batch [DecidableEq κι] (D E : Finset κι) (hE : E ⊆ D) (s : Finset ι)
    (f : ι → ℝ) (h : κι → ι → ℝ) {t : ℝ} (ht : 0 < t) (hf0 : ∑ x ∈ s, f x = 0)
    (hh : ∀ j ∈ D, ∀ x ∈ s, |h j x| ≤ 1) (hL1 : t ≤ ∑ j ∈ D, ∑ x ∈ s, f x * h j x)
    (hout : ∑ j ∈ D \ E, ∑ x ∈ s, f x * h j x ≤ t / 2) :
    ∃ j ∈ E, ∃ v ∈ s, t / (4 * E.card) ≤ ∑ x ∈ s.filter (fun x => h j v ≤ h j x), f x := by
  have hsplit := sum_sdiff hE (f := fun j => ∑ x ∈ s, f x * h j x)
  have hEt : t / 2 ≤ ∑ j ∈ E, ∑ x ∈ s, f x * h j x := by linarith
  obtain ⟨j, hj, v, hv, hge⟩ := TentLocal.level1_slab E s f h (by linarith) hf0
    (fun j hj => hh j (hE hj)) hEt
  refine ⟨j, hj, v, hv, ?_⟩
  have e : t / 2 / (2 * (E.card : ℝ)) = t / (4 * E.card) := by
    rw [div_div]; ring_nf
  rwa [e] at hge

/-- **Coefficient bound.** -/
theorem abs_sum_mul_le_coeffs {μ : Type*} (s : Finset ι) (M : Finset μ) (f : ι → ℝ)
    (c : μ → ℝ) (φ : μ → ι → ℝ) :
    |∑ x ∈ s, f x * ∑ m ∈ M, c m * φ m x| ≤ ∑ m ∈ M, |c m| * |∑ x ∈ s, f x * φ m x| := by
  have e : ∑ x ∈ s, f x * ∑ m ∈ M, c m * φ m x = ∑ m ∈ M, c m * ∑ x ∈ s, f x * φ m x := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun x _ => by ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact sum_congr rfl fun m _ => abs_mul _ _

/-- **Saturated outside directions can be dropped.** -/
theorem level1_slab_saturated [DecidableEq κι] (D E : Finset κι) (hE : E ⊆ D) (s : Finset ι)
    (f : ι → ℝ) (h : κι → ι → ℝ) {t η : ℝ} (ht : 0 < t) (hf0 : ∑ x ∈ s, f x = 0)
    (hh : ∀ j ∈ D, ∀ x ∈ s, |h j x| ≤ 1) (hL1 : t ≤ ∑ j ∈ D, ∑ x ∈ s, f x * h j x)
    (hsat : ∀ j ∈ D \ E, |∑ x ∈ s, f x * h j x| ≤ η) (hη : ((D \ E).card : ℝ) * η ≤ t / 2) :
    ∃ j ∈ E, ∃ v ∈ s, t / (4 * E.card) ≤ ∑ x ∈ s.filter (fun x => h j v ≤ h j x), f x := by
  refine level1_slab_batch D E hE s f h ht hf0 hh hL1 ?_
  calc ∑ j ∈ D \ E, ∑ x ∈ s, f x * h j x ≤ ∑ _j ∈ D \ E, η :=
        sum_le_sum fun j hj => (le_abs_self _).trans (hsat j hj)
    _ = ((D \ E).card : ℝ) * η := by rw [sum_const, nsmul_eq_mul]
    _ ≤ t / 2 := hη

/-- `κ/2 ≤ log (1 + κ)` on `[0, 1]`. -/
theorem half_le_log_one_add {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) : κ / 2 ≤ Real.log (1 + κ) := by
  have hpos : 0 < 1 + κ := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : κ / 2 ≤ 1 - (1 + κ)⁻¹ := by
    rw [show 1 - (1 + κ)⁻¹ = κ / (1 + κ) by field_simp; ring, le_div_iff₀ hpos]; nlinarith
  linarith

/-- **Weighted ledger clause for a cheap slab step.** -/
theorem exp_log_le_of_gain {κ C dens dens' : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC : 1 ≤ C)
    (hd : 0 < dens) (hgain : (1 + κ) * dens ≤ dens') :
    C ≤ Real.exp (2 * Real.log C / κ * Real.log (dens' / dens)) := by
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hratio : 1 + κ ≤ dens' / dens := by rw [le_div_iff₀ hd]; linarith
  have hlog : Real.log (1 + κ) ≤ Real.log (dens' / dens) :=
    Real.log_le_log (by linarith) hratio
  have hhalf := half_le_log_one_add hκ0.le hκ1
  have key : Real.log C ≤ 2 * Real.log C / κ * Real.log (dens' / dens) := by
    have : 2 * Real.log C / κ * (κ / 2) = Real.log C := by field_simp
    calc Real.log C = 2 * Real.log C / κ * (κ / 2) := this.symm
      _ ≤ 2 * Real.log C / κ * Real.log (dens' / dens) :=
        mul_le_mul_of_nonneg_left (hhalf.trans hlog) (by positivity)
  calc C = Real.exp (Real.log C) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.2 key

/-- **Box expansion.** `∑ f ∏_{j∈I} (1 + g_j) = ∑_{T ⊆ I} ∑ f ∏_{j∈T} g_j`. -/
theorem box_expand (s : Finset ι) (I : Finset κι) (f : ι → ℝ) (g : κι → ι → ℝ) :
    ∑ x ∈ s, f x * ∏ j ∈ I, (1 + g j x) =
      ∑ T ∈ I.powerset, ∑ x ∈ s, f x * ∏ j ∈ T, g j x := by
  simp_rw [prod_one_add, mul_sum]
  exact sum_comm

/-- **Level split of a powerset sum**: empty set, singletons, and sets of size `≥ 2`. -/
theorem powerset_sum_split (I : Finset κι) (F : Finset κι → ℝ) :
    ∑ T ∈ I.powerset, F T = F ∅ + ∑ j ∈ I, F {j} +
      ∑ T ∈ I.powerset.filter (fun T => 2 ≤ T.card), F T := by
  classical
  rw [← sum_filter_add_sum_filter_not I.powerset (fun T => T.card ≤ 1)]
  have h2 : I.powerset.filter (fun T => ¬ T.card ≤ 1) = I.powerset.filter (fun T => 2 ≤ T.card) :=
    filter_congr fun T _ => by omega
  rw [h2, ← sum_filter_add_sum_filter_not (I.powerset.filter (fun T => T.card ≤ 1))
    (fun T => T.card = 0)]
  have h0 : (I.powerset.filter (fun T => T.card ≤ 1)).filter (fun T => T.card = 0) = {∅} := by
    ext T; simp only [mem_filter, mem_powerset, mem_singleton, card_eq_zero]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro rfl; simp
  have h1 : (I.powerset.filter (fun T => T.card ≤ 1)).filter (fun T => ¬ T.card = 0) =
      I.powersetCard 1 := by
    rw [powersetCard_eq_filter, filter_filter]
    exact filter_congr fun T _ => by omega
  rw [h0, h1, sum_singleton, powersetCard_one, sum_map]
  rfl

/-- **Sign-adapted box gain (algebraic core).** If the level-1 terms of `f` against the box
factors `1 + g_j` add up to `≥ t` and the levels `≥ 2` lose at most `t/2`, then
`∑ f ∏ (1 + g_j) ≥ ∑ f + t/2`: a gain independent of `|I|`. -/
theorem box_gain_of_levels (s : Finset ι) (I : Finset κι) (f : ι → ℝ)
    (g : κι → ι → ℝ) {t : ℝ}
    (hL1 : t ≤ ∑ j ∈ I, ∑ x ∈ s, f x * g j x)
    (hhigh : -(t / 2) ≤ ∑ T ∈ I.powerset.filter (fun T => 2 ≤ T.card),
      ∑ x ∈ s, f x * ∏ j ∈ T, g j x) :
    ∑ x ∈ s, f x + t / 2 ≤ ∑ x ∈ s, f x * ∏ j ∈ I, (1 + g j x) := by
  rw [box_expand, powerset_sum_split]
  simp only [prod_empty, mul_one, prod_singleton]
  linarith

end Erdos142Lean.KelleyMeka.LevelLedger
