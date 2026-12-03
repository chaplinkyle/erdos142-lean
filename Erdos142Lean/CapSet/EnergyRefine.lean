/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Sub-`η` energy, refinement and level counting (`docs/BIGJUMP_GENERAL.md` §38)

* `sum_filter_pow_four_le`: the 4-energy on coefficients `|c| < η` is at most `η²` times the
  2-energy there (sub-`η` 4-energy forces 2-energy, i.e. `L²` density fluctuation).
* `exists_ge_sum_sq_div`: `L²` to `L^∞`: some `i` has `d i ≥ Σ w d² / Σ w d`.
* `pow_mul_log_le`: if densities multiply by `K > 1` at each of `n` refinements and stay `≤ 1`,
  then `n log K ≤ log(1/σ)`.
* `card_filter_mul_log_le`: if `∏ (1 + e_j) ≤ R`, at most `log R / log(1 + c)` levels have
  `e_j ≥ c`.
* `exists_le_of_sum_le`: a level with `e_j ≤ (Σ e)/J` (multi-scale pigeonhole).
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset

theorem sum_filter_pow_four_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) {η : ℝ} :
    ∑ i ∈ s.filter (fun i => |c i| < η), c i ^ 4 ≤
      η ^ 2 * ∑ i ∈ s.filter (fun i => |c i| < η), c i ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hlt := (mem_filter.1 hi).2
  have h1 : c i ^ 2 ≤ η ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
  calc c i ^ 4 = c i ^ 2 * c i ^ 2 := by ring
    _ ≤ η ^ 2 * c i ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

theorem exists_ge_sum_sq_div {ι : Type*} (s : Finset ι) {w d : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hd : ∀ i, 0 ≤ d i) (hpos : 0 < ∑ i ∈ s, w i * d i) :
    ∃ i ∈ s, (∑ j ∈ s, w j * d j ^ 2) / (∑ j ∈ s, w j * d j) ≤ d i := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  set m := (∑ j ∈ s, w j * d j ^ 2) / (∑ j ∈ s, w j * d j) with hmdef
  have hm : (∑ j ∈ s, w j * d j) * m = ∑ j ∈ s, w j * d j ^ 2 := by
    rw [hmdef]; field_simp
  obtain ⟨i, hi, hwi⟩ := exists_lt_of_sum_lt (by simpa using hpos :
    ∑ j ∈ s, (0 : ℝ) < ∑ j ∈ s, w j * d j)
  have hlt : ∑ j ∈ s, w j * d j ^ 2 < ∑ j ∈ s, w j * d j * m := by
    refine sum_lt_sum (fun j hj => ?_) ⟨i, hi, ?_⟩
    · have : w j * d j * d j ≤ w j * d j * m :=
        mul_le_mul_of_nonneg_left (hcon j hj).le (mul_nonneg (hw j) (hd j))
      nlinarith
    · have : w i * d i * d i < w i * d i * m := mul_lt_mul_of_pos_left (hcon i hi) hwi
      nlinarith
  rw [← sum_mul, hm] at hlt
  exact lt_irrefl _ hlt

theorem pow_mul_log_le {σ K : ℝ} {n : ℕ} (hσ : 0 < σ) (hK : 1 < K) (h : σ * K ^ n ≤ 1) :
    n * Real.log K ≤ Real.log (1 / σ) := by
  have hKn : 0 < K ^ n := pow_pos (by linarith) n
  have h1 : K ^ n ≤ 1 / σ := by rw [le_div_iff₀ hσ]; linarith
  have := Real.log_le_log hKn h1
  rwa [Real.log_pow] at this

theorem card_filter_mul_log_le {ι : Type*} (s : Finset ι) {e : ι → ℝ} {c R : ℝ}
    (he : ∀ i, 0 ≤ e i) (hc : 0 ≤ c) (hR : ∏ i ∈ s, (1 + e i) ≤ R) :
    ((s.filter fun i => c ≤ e i).card : ℝ) * Real.log (1 + c) ≤ Real.log R := by
  have hpos : ∀ i, 0 < 1 + e i := fun i => by linarith [he i]
  have hprod : 0 < ∏ i ∈ s, (1 + e i) := prod_pos fun i _ => hpos i
  have hlog : Real.log (∏ i ∈ s, (1 + e i)) = ∑ i ∈ s, Real.log (1 + e i) :=
    Real.log_prod (fun i _ => (hpos i).ne')
  have h1 : ((s.filter fun i => c ≤ e i).card : ℝ) * Real.log (1 + c) =
      ∑ i ∈ s.filter (fun i => c ≤ e i), Real.log (1 + c) := by
    rw [sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ s.filter (fun i => c ≤ e i), Real.log (1 + c) ≤
      ∑ i ∈ s.filter (fun i => c ≤ e i), Real.log (1 + e i) :=
    sum_le_sum fun i hi => Real.log_le_log (by linarith) (by linarith [(mem_filter.1 hi).2])
  have h3 : ∑ i ∈ s.filter (fun i => c ≤ e i), Real.log (1 + e i) ≤
      ∑ i ∈ s, Real.log (1 + e i) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
      Real.log_nonneg (by linarith [he i])
  have h4 : Real.log (∏ i ∈ s, (1 + e i)) ≤ Real.log R := Real.log_le_log hprod hR
  linarith

theorem exists_le_of_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (e : ι → ℝ) :
    ∃ i ∈ s, e i ≤ (∑ j ∈ s, e j) / s.card := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have : ∑ j ∈ s, (∑ k ∈ s, e k) / s.card < ∑ j ∈ s, e j :=
    sum_lt_sum_of_nonempty hs fun j hj => hcon j hj
  rw [sum_const, nsmul_eq_mul] at this
  field_simp at this
  linarith

end Erdos142Lean.CapSet.BigJump
