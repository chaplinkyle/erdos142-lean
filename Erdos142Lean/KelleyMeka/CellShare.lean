/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.JointSplit

/-!
# The cell-share ledger for a phase split of the selected frame

Round 50 (BJ §110). A frame `μ` is split into cells `c` of mass `μ c` with relative density
increments `δ c` (density `(1 + δ c)` times the frame density). Under the ledger with `λ₀ = 1`
and exponent `C`, cell `c` is paid iff `μ c · (1 + δ c)^C ≥ 1`, i.e. `1 + δ c ≥ μ c ^ (-1/C)`.

* `pos_part_eq_half_abs`: if the increments balance (`Σ μ δ = 0`), the positive mass is half of
  the absolute mass;
* `exists_paid_cell`: if the positive mass `Σ μ (δ)₊` exceeds `Σ μ (μ^{-1/C} - 1)`, some cell is
  paid;
* `mul_rpow_neg_sub`: `Σ μ (μ^{-1/C} - 1) = Σ μ^{1 - 1/C} - Σ μ` (the threshold is a Rényi sum);
* `paid_of_le_rpow`: a cell with `μ^{-1/C} ≤ 1 + δ` satisfies `λ₀ ≤ μ (1 + δ)^C` for every
  `λ₀ ≤ 1`;
* `sum_sqrt_le_card`: for `C = 2` the threshold `Σ √μ - 1` is at most `√K - 1`;
* `share_paid`: the exact cell-share form of the ledger: a cell whose share `F` of the frame's
  `A`-mass satisfies `F ≥ μ^{1 - 1/C}` is paid (`μ (F/μ)^C ≥ 1`);
* `trim_paid`: trimming, a cell holding all of the frame's `A`-mass (`F = 1`) is paid for every
  `C ≥ 1`, whatever its window share `μ ≤ 1`;
* `sum_sqrt_le_concentrated`: if one cell has mass `≤ 1`, then
  `Σ √μ ≤ 1 + √((K - 1) ε)` with `ε` the mass outside it, so a concentrated phase makes the
  threshold small.
-/

namespace Erdos142Lean.KelleyMeka.CellShare

open Finset

theorem pos_part_eq_half_abs {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h : ∑ c ∈ s, a c = 0) :
    ∑ c ∈ s, max (a c) 0 = (∑ c ∈ s, |a c|) / 2 := by
  have : ∀ c ∈ s, max (a c) 0 = (a c + |a c|) / 2 := by
    intro c _
    rcases le_total 0 (a c) with hc | hc
    · rw [max_eq_left hc, abs_of_nonneg hc]; ring
    · rw [max_eq_right hc, abs_of_nonpos hc]; ring
  rw [sum_congr rfl this, ← sum_div, sum_add_distrib, h, zero_add]

theorem exists_paid_cell {ι : Type*} (s : Finset ι) (μ δ : ι → ℝ) {C : ℝ} (hC : 0 < C)
    (hμ0 : ∀ c ∈ s, 0 < μ c) (hμ1 : ∀ c ∈ s, μ c ≤ 1)
    (h : ∑ c ∈ s, μ c * (μ c ^ (-1 / C) - 1) < ∑ c ∈ s, μ c * max (δ c) 0) :
    ∃ c ∈ s, μ c ^ (-1 / C) ≤ 1 + δ c := by
  by_contra hne
  push Not at hne
  have hle : ∀ c ∈ s, μ c * max (δ c) 0 ≤ μ c * (μ c ^ (-1 / C) - 1) := by
    intro c hc
    have hge : 1 ≤ μ c ^ (-1 / C) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hμ0 c hc) (hμ1 c hc)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hC.le)
    refine mul_le_mul_of_nonneg_left ?_ (hμ0 c hc).le
    exact max_le (by linarith [hne c hc]) (by linarith)
  exact absurd (sum_le_sum hle) (not_le.mpr h)

theorem mul_rpow_neg_sub {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (C : ℝ)
    (hμ0 : ∀ c ∈ s, 0 < μ c) :
    ∑ c ∈ s, μ c * (μ c ^ (-1 / C) - 1) = ∑ c ∈ s, μ c ^ (1 - 1 / C) - ∑ c ∈ s, μ c := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c hc => ?_
  have : μ c ^ (1 - 1 / C) = μ c * μ c ^ (-1 / C) := by
    rw [show (1 : ℝ) - 1 / C = 1 + (-1 / C) by ring, Real.rpow_add (hμ0 c hc), Real.rpow_one]
  rw [this]; ring

theorem paid_of_le_rpow {μ δ C lam : ℝ} (hμ : 0 < μ) (hC : 0 < C) (hlam : lam ≤ 1)
    (h : μ ^ (-1 / C) ≤ 1 + δ) : lam ≤ μ * (1 + δ) ^ C := by
  have hpos : 0 < μ ^ (-1 / C) := Real.rpow_pos_of_pos hμ _
  have h1 : (μ ^ (-1 / C)) ^ C ≤ (1 + δ) ^ C :=
    Real.rpow_le_rpow hpos.le h hC.le
  rw [← Real.rpow_mul hμ.le, show -1 / C * C = -1 by field_simp, Real.rpow_neg_one] at h1
  have : 1 ≤ μ * (1 + δ) ^ C := by
    calc (1 : ℝ) = μ * μ⁻¹ := (mul_inv_cancel₀ hμ.ne').symm
      _ ≤ μ * (1 + δ) ^ C := mul_le_mul_of_nonneg_left h1 hμ.le
  linarith

theorem sum_sqrt_le_card {ι : Type*} (s : Finset ι) (μ : ι → ℝ) (hμ0 : ∀ c ∈ s, 0 ≤ μ c)
    (h1 : ∑ c ∈ s, μ c = 1) : ∑ c ∈ s, Real.sqrt (μ c) ≤ Real.sqrt s.card := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun c => Real.sqrt (μ c))
  have hsq : ∑ c ∈ s, Real.sqrt (μ c) ^ 2 = 1 := by
    rw [← h1]; exact sum_congr rfl fun c hc => Real.sq_sqrt (hμ0 c hc)
  rw [hsq, mul_one] at hcs
  exact Real.le_sqrt_of_sq_le hcs

theorem sum_sqrt_le_concentrated {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → ℝ)
    (hμ0 : ∀ c ∈ s, 0 ≤ μ c) {c0 : ι} (hc0 : c0 ∈ s) (h1 : μ c0 ≤ 1) :
    ∑ c ∈ s, Real.sqrt (μ c)
      ≤ 1 + Real.sqrt (((s.card : ℝ) - 1) * ∑ c ∈ s.erase c0, μ c) := by
  rw [← add_sum_erase s _ hc0]
  have ha : Real.sqrt (μ c0) ≤ 1 := Real.sqrt_le_one.mpr h1
  have hcs := sq_sum_le_card_mul_sum_sq (s := s.erase c0) (f := fun c => Real.sqrt (μ c))
  have hsq : ∑ c ∈ s.erase c0, Real.sqrt (μ c) ^ 2 = ∑ c ∈ s.erase c0, μ c :=
    sum_congr rfl fun c hc => Real.sq_sqrt (hμ0 c (mem_of_mem_erase hc))
  rw [hsq, card_erase_of_mem hc0, Nat.cast_sub (card_pos.mpr ⟨c0, hc0⟩), Nat.cast_one] at hcs
  have := Real.le_sqrt_of_sq_le hcs
  linarith

theorem share_paid {μ F C : ℝ} (hμ : 0 < μ) (hC : 0 < C)
    (h : μ ^ (1 - 1 / C) ≤ F) : 1 ≤ μ * (F / μ) ^ C := by
  have h1 : μ ^ (-1 / C) ≤ F / μ := by
    rw [le_div_iff₀ hμ]
    calc μ ^ (-1 / C) * μ = μ ^ (1 - 1 / C) := by
          rw [show (1 : ℝ) - 1 / C = -1 / C + 1 by ring, Real.rpow_add hμ, Real.rpow_one]
      _ ≤ F := h
  have h2 := paid_of_le_rpow (δ := F / μ - 1) (lam := 1) hμ hC le_rfl (by linarith)
  simpa using h2

theorem trim_paid {μ C : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hC : 1 ≤ C) :
    1 ≤ μ * (1 / μ) ^ C := by
  rw [one_div, Real.inv_rpow hμ0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hμ0 C),
    one_mul]
  calc μ ^ C ≤ μ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hμ0 hμ1 hC
    _ = μ := Real.rpow_one μ

end Erdos142Lean.KelleyMeka.CellShare
