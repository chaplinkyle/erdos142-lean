/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Arc-event dependence: the elementary pieces (`docs/BIGJUMP_GENERAL.md` §66)

Elementary lemmas used in the (PD_d)/(LV) analysis of §66.

* `one_add_sum_le_prod`: `1 + Σ xᵢ ≤ ∏ (1 + xᵢ)` for `xᵢ ≥ 0`.
* `gain_of_pd`: (PD_d) in the form `ratio ≥ c ∏(1 + c′ rᵢ)` plus `Σ rᵢ ≥ s` gives
  `ratio ≥ c (1 + c′ s)`.
* `exists_level_ge`: dyadic pigeonhole, some level carries `≥ m/J` of the mass.
* `card_ge_of_level`, `card_ge_of_cube_level`: a level budget, `|S| ≥ s/ρ` (resp. `m/ρ³`).
* `sum_cube_le_of_le`: below level `τ` the cubic mass is `≤ τ ·` (ℓ² mass).
* `card_filter_forall_ge`: the union (Bonferroni) bound for a box of events.
* `shell_box_gain_le`, `shell_box_gain_lt`: in the equal-variance Gaussian (local CLT) model
  of a microcanonical shell at excess `s` standard deviations, a box whose events do not change
  the variance (approximately so for the heavy-arc boxes of (PD_d)) has gain `exp(s x − x²/2) ≤ exp(s²/2)`, so
  (PD_d) fails once `exp(s²/2) < 1 + g`. Narrow, variance-reducing boxes are *not* covered
  (`docs/BIGJUMP_GENERAL.md` §68 correction).
-/

namespace Erdos142Lean.CapSet.ArcDependence

open Finset Real

/-- `1 + Σ xᵢ ≤ ∏ (1 + xᵢ)` for nonnegative `xᵢ`. -/
theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hxa : 0 ≤ x a := hx a (mem_insert_self a s)
    have ih' := ih fun i hi => hx i (mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => hx i (mem_insert_of_mem hi)
    nlinarith

/-- **(PD_d) ⟹ gain.** -/
theorem gain_of_pd {ι : Type*} (S : Finset ι) (r : ι → ℝ) {c c' s ratio : ℝ} (hc : 0 ≤ c)
    (hc' : 0 ≤ c') (hr : ∀ i ∈ S, 0 ≤ r i) (hs : s ≤ ∑ i ∈ S, r i)
    (hpd : c * ∏ i ∈ S, (1 + c' * r i) ≤ ratio) : c * (1 + c' * s) ≤ ratio := by
  have h1 := one_add_sum_le_prod S (fun i => c' * r i) fun i hi => mul_nonneg hc' (hr i hi)
  rw [← mul_sum] at h1
  have h2 : c' * s ≤ c' * ∑ i ∈ S, r i := mul_le_mul_of_nonneg_left hs hc'
  nlinarith

/-- **Dyadic pigeonhole**: if the mass over the levels `J` is `≥ m`, some level is `≥ m/|J|`. -/
theorem exists_level_ge {κ : Type*} (J : Finset κ) (hJ : J.Nonempty) (f : κ → ℝ) {m : ℝ}
    (hm : m ≤ ∑ j ∈ J, f j) : ∃ j ∈ J, m / J.card ≤ f j := by
  by_contra h
  push Not at h
  have hc : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have : ∑ j ∈ J, f j < ∑ _j ∈ J, m / J.card := sum_lt_sum_of_nonempty hJ h
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne'] at this
  linarith

/-- **Level budget**: if every `rᵢ ≤ ρ` and `Σ_S rᵢ ≥ s` then `|S| ≥ s/ρ`. -/
theorem card_ge_of_level {ι : Type*} (S : Finset ι) (r : ι → ℝ) {ρ s : ℝ} (hρ : 0 < ρ)
    (hle : ∀ i ∈ S, r i ≤ ρ) (hs : s ≤ ∑ i ∈ S, r i) : s / ρ ≤ S.card := by
  rw [div_le_iff₀ hρ]
  calc s ≤ ∑ i ∈ S, r i := hs
    _ ≤ ∑ _i ∈ S, ρ := sum_le_sum hle
    _ = S.card * ρ := by rw [sum_const, nsmul_eq_mul]

/-- **Cubic level budget**: if `0 ≤ rᵢ ≤ ρ` and `Σ_S rᵢ³ ≥ m` then `|S| ≥ m/ρ³`. -/
theorem card_ge_of_cube_level {ι : Type*} (S : Finset ι) (r : ι → ℝ) {ρ m : ℝ} (hρ : 0 < ρ)
    (h0 : ∀ i ∈ S, 0 ≤ r i) (hle : ∀ i ∈ S, r i ≤ ρ) (hm : m ≤ ∑ i ∈ S, r i ^ 3) :
    m / ρ ^ 3 ≤ S.card :=
  card_ge_of_level S (fun i => r i ^ 3) (pow_pos hρ 3)
    (fun i hi => pow_le_pow_left₀ (h0 i hi) (hle i hi) 3) hm

/-- **Below level `τ` the cubic mass is at most `τ` times the ℓ² mass.** -/
theorem sum_cube_le_of_le {ι : Type*} (S : Finset ι) (r : ι → ℝ) {τ : ℝ} (hle : ∀ i ∈ S, r i ≤ τ) :
    ∑ i ∈ S, r i ^ 3 ≤ τ * ∑ i ∈ S, r i ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have := mul_le_mul_of_nonneg_right (hle i hi) (sq_nonneg (r i))
  nlinarith

/-- **Union (Bonferroni) bound for a box**: `|A ∩ ⋂ Eᵢ| ≥ |A| − Σ |A \ Eᵢ|`. -/
theorem card_filter_forall_ge {α ι : Type*} [DecidableEq α] (A : Finset α) (s : Finset ι)
    (E : ι → Finset α) :
    (A.card : ℝ) - ∑ i ∈ s, ((A \ E i).card : ℝ) ≤
      ((A.filter fun a => ∀ i ∈ s, a ∈ E i).card : ℝ) := by
  classical
  have hsub : A ⊆ (A.filter fun a => ∀ i ∈ s, a ∈ E i) ∪ s.biUnion fun i => A \ E i := by
    intro a ha
    by_cases h : ∀ i ∈ s, a ∈ E i
    · exact mem_union_left _ (mem_filter.mpr ⟨ha, h⟩)
    · push Not at h
      obtain ⟨i, hi, hai⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨ha, hai⟩⟩)
  have h1 := card_le_card hsub
  have h2 := card_union_le (A.filter fun a => ∀ i ∈ s, a ∈ E i) (s.biUnion fun i => A \ E i)
  have h3 : (s.biUnion fun i => A \ E i).card ≤ ∑ i ∈ s, (A \ E i).card := card_biUnion_le
  have h4 : ((A.card : ℕ) : ℝ) ≤ ((A.filter fun a => ∀ i ∈ s, a ∈ E i).card : ℝ) +
      ((∑ i ∈ s, (A \ E i).card : ℕ) : ℝ) := by exact_mod_cast h1.trans (h2.trans (by omega))
  push_cast at h4
  linarith

/-- **Shell box-gain cap** (equal-variance Gaussian model): `s x − x²/2 ≤ s²/2`, hence
`exp(s x − x²/2) ≤ exp(s²/2)` for every shift `x` of a variance-preserving box. -/
theorem shell_box_gain_le (s x : ℝ) : exp (s * x - x ^ 2 / 2) ≤ exp (s ^ 2 / 2) :=
  exp_le_exp.mpr (by nlinarith [sq_nonneg (x - s)])

/-- If `exp(s²/2) < 1 + g`, no box in the Gaussian shell model reaches gain `1 + g`. -/
theorem shell_box_gain_lt {s g : ℝ} (h : exp (s ^ 2 / 2) < 1 + g) (x : ℝ) :
    exp (s * x - x ^ 2 / 2) < 1 + g :=
  (shell_box_gain_le s x).trans_lt h

end Erdos142Lean.CapSet.ArcDependence
