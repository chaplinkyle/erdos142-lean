/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.CellDivergence

/-!
# Joint phase cells: the energy increment and the rank cost

Round 52 (BJ §112). A frame law `μ` and the point law `F` over the cells of a joint phase partition
(by `d` band frequencies). Write `r = F/μ` for a cell's density ratio. At `C₀ = 2`, `λ₀ = 1`
the cell is paid iff `F ≥ √μ`.

* `exists_ratio_ge_energy`: some cell has ratio at least the energy `Σ F²/μ = 1 + χ²(F‖μ)`;
* `energy_refine`: the energy does not decrease under refinement (Sedrakyan), so joint partitions
  only add energy;
* `paid_iff_ratio`: a cell with ratio `r` is paid iff `r² μ ≥ 1`;
* `paid_needs_of_le`: a paid cell of mass at most `b` has `r² b ≥ 1`;
* `nontrim_paid_needs`: a paid non-trimming cell (`μ ≤ 1 - η`) has `r² (1 - η) ≥ 1`;
* `rank_log_cost`: a paid cell of mass at most `ρ^d` has `d log (1/ρ) ≤ 2 log r`: the rank cost is
  additive in `d` in log terms, but the ratio it demands is `ρ^{-d/2}`, exponential in `d`;
* `box_mass_ge`: (Weierstrass) in a product model a box with per-coordinate slab masses `η_i` has
  mass `≥ 1 - Σ η_i` (in general the union bound gives the same), so the rank enters a box's cost
  only through `Σ η_i`;
* `paid_of_depleted_compl`: a box is paid once its complement (mass `t`) holds at most `t/2` of the
  points (the converse direction is `CellDivergence.lower_of_unpaid_compl`).
-/

namespace Erdos142Lean.KelleyMeka.JointCell

open Finset

theorem exists_ratio_ge_energy {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (F μ : ι → ℝ)
    (hF : ∀ c ∈ s, 0 ≤ F c) (hF1 : ∑ c ∈ s, F c = 1) :
    ∃ c ∈ s, ∑ i ∈ s, F i ^ 2 / μ i ≤ F c / μ c := by
  obtain ⟨c, hc, hmax⟩ := exists_max_image s (fun i => F i / μ i) hs
  refine ⟨c, hc, ?_⟩
  calc ∑ i ∈ s, F i ^ 2 / μ i = ∑ i ∈ s, F i * (F i / μ i) := by
        refine sum_congr rfl fun i _ => ?_; ring
    _ ≤ ∑ i ∈ s, F i * (F c / μ c) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hF i hi)
    _ = F c / μ c := by rw [← sum_mul, hF1, one_mul]

theorem energy_refine {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ) (π : ι → κ)
    (hπ : ∀ i ∈ s, π i ∈ t) (F μ : ι → ℝ) (hμ : ∀ i ∈ s, 0 < μ i) :
    ∑ k ∈ t, (∑ i ∈ s with π i = k, F i) ^ 2 / ∑ i ∈ s with π i = k, μ i
      ≤ ∑ i ∈ s, F i ^ 2 / μ i := by
  rw [← sum_fiberwise_of_maps_to hπ (fun i => F i ^ 2 / μ i)]
  refine sum_le_sum fun k _ => ?_
  exact sq_sum_div_le_sum_sq_div _ F fun i hi => hμ i (mem_filter.1 hi).1

theorem paid_iff_ratio {μ r : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) :
    Real.sqrt μ ≤ r * μ ↔ 1 ≤ r ^ 2 * μ := by
  rw [Real.sqrt_le_iff]
  constructor
  · rintro ⟨-, h⟩
    have : μ * 1 ≤ μ * (r ^ 2 * μ) := by nlinarith
    exact le_of_mul_le_mul_left this hμ
  · intro h
    exact ⟨by positivity, by nlinarith⟩

theorem paid_needs_of_le {μ r b : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) (hb : μ ≤ b)
    (h : Real.sqrt μ ≤ r * μ) : 1 ≤ r ^ 2 * b :=
  ((paid_iff_ratio hμ hr).1 h).trans (mul_le_mul_of_nonneg_left hb (sq_nonneg r))

theorem nontrim_paid_needs {μ r η : ℝ} (hμ : 0 < μ) (hr : 0 ≤ r) (hη : μ ≤ 1 - η)
    (h : Real.sqrt μ ≤ r * μ) : 1 ≤ r ^ 2 * (1 - η) :=
  paid_needs_of_le hμ hr hη h

theorem rank_log_cost {μ r ρ : ℝ} (d : ℕ) (hμ : 0 < μ) (hr : 0 ≤ r) (hρ : 0 < ρ)
    (hb : μ ≤ ρ ^ d) (h : Real.sqrt μ ≤ r * μ) :
    (d : ℝ) * Real.log (1 / ρ) ≤ 2 * Real.log r := by
  have h1 := paid_needs_of_le hμ hr hb h
  have hr0 : 0 < r := by
    rcases hr.lt_or_eq with h' | h'
    · exact h'
    · subst h'; norm_num at h1
  have hl := Real.log_le_log one_pos h1
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
  rw [one_div, Real.log_inv]
  push_cast at hl
  linarith

theorem box_mass_ge {ι : Type*} (s : Finset ι) (η : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ η i) (h1 : ∀ i ∈ s, η i ≤ 1) :
    1 - ∑ i ∈ s, η i ≤ ∏ i ∈ s, (1 - η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    have ha0 := h0 a (mem_insert_self a s)
    have ha1 := h1 a (mem_insert_self a s)
    have hs : 0 ≤ ∑ i ∈ s, η i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have hm := mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ 1 - η a)
    nlinarith [mul_nonneg ha0 hs]

theorem paid_of_depleted_compl {t Fs : ℝ} (ht1 : t ≤ 1) (hF0 : 0 ≤ Fs)
    (h : Fs ≤ t / 2) : Real.sqrt (1 - t) ≤ 1 - Fs := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith

end Erdos142Lean.KelleyMeka.JointCell
