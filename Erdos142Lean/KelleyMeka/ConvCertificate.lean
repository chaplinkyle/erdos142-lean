/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.SamplingBarrier

/-!
# Pieces of a direct convolution certificate (`BIGJUMP_GENERAL.md` §82)

* `donsker_varadhan`: `s ∑ w g ≤ KL(w ‖ P) + log ∑ P e^{s g}` (finite Donsker–Varadhan).
* `kl_tilt_le_of_opt`: for a Lee tilt `π = ν eʰ / Z` with `⟨φ − π, h⟩ ≥ 0` (true at the maximiser,
  since `0 ∈ H`), `KL(π ‖ ν) ≤ KL(φ ‖ ν)`: the tilt costs no more entropy than the set itself.
* `tv_product_split`: `TV(τ∗(νF), νF) ≤ E_τ ∑ ν(·−t)|F(·−t) − F| + ∑ |F|·|τ∗ν − ν|`.
* `threshold_crossing_le`: the co-area / random-threshold step. Averaged over `m` thresholds
  spaced by `η`, the loss `⟨ν, 1_{g ≥ c}⟩ − ⟨τ∗ν, 1_{g ≥ c}⟩` is at most
  `P_{x∼ν, t∼τ}(|g(x+t) − g(x)| ≥ η) + 1/m`. Only the variation of the level function `g` enters,
  not that of the window.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Entropy

variable {X : Type*} [Fintype X]

theorem donsker_varadhan (w P g : X → ℝ) (s : ℝ) (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    (hP : ∀ x, 0 < P x) :
    s * ∑ x, w x * g x ≤
      ∑ x, w x * Real.log (w x / P x) + Real.log (∑ x, P x * Real.exp (s * g x)) := by
  set Z := ∑ x, P x * Real.exp (s * g x) with hZ
  have hZpos : 0 < Z := Finset.sum_pos (fun x _ => mul_pos (hP x) (Real.exp_pos _))
    (Finset.nonempty_of_sum_ne_zero (by rw [hw1]; norm_num))
  set q : X → ℝ := fun x => P x * Real.exp (s * g x) / Z with hq
  have hqpos : ∀ x, 0 < q x := fun x => div_pos (mul_pos (hP x) (Real.exp_pos _)) hZpos
  have hq1 : ∑ x, q x = 1 := by
    simp only [hq, ← Finset.sum_div, ← hZ]; exact div_self hZpos.ne'
  have g0 := gibbs_sum_le w q hw hqpos
  rw [hq1, hw1, sub_self] at g0
  have key : ∀ x, w x * Real.log (q x / w x) =
      w x * (s * g x - Real.log Z) - w x * Real.log (w x / P x) := by
    intro x
    rcases (hw x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have e1 : Real.log (q x / w x) = Real.log (q x) - Real.log (w x) :=
        Real.log_div (hqpos x).ne' hpos.ne'
      have e2 : Real.log (w x / P x) = Real.log (w x) - Real.log (P x) :=
        Real.log_div hpos.ne' (hP x).ne'
      have e3 : Real.log (q x) = Real.log (P x) + s * g x - Real.log Z := by
        simp only [hq]
        rw [Real.log_div (mul_pos (hP x) (Real.exp_pos _)).ne' hZpos.ne',
          Real.log_mul (hP x).ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [e1, e2, e3]; ring
  simp only [key, Finset.sum_sub_distrib, mul_sub, ← Finset.sum_mul, hw1] at g0
  have : ∑ x, w x * (s * g x) = s * ∑ x, w x * g x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  linarith

theorem kl_tilt_le_of_opt (φ ν h π : X → ℝ) (Z : ℝ) (hφ : ∀ x, 0 ≤ φ x) (hφ1 : ∑ x, φ x = 1)
    (hν : ∀ x, 0 < ν x) (hν1 : ∑ x, ν x = 1)
    (hZ : Z = ∑ x, ν x * Real.exp (h x)) (hπ : ∀ x, π x = ν x * Real.exp (h x) / Z)
    (hopt : 0 ≤ ∑ x, (φ x - π x) * h x) :
    ∑ x, π x * Real.log (π x / ν x) ≤ ∑ x, φ x * Real.log (φ x / ν x) := by
  have hZpos : 0 < Z := by
    rw [hZ]
    exact Finset.sum_pos (fun x _ => mul_pos (hν x) (Real.exp_pos _))
      (Finset.nonempty_of_sum_ne_zero (by rw [hν1]; norm_num))
  have hπpos : ∀ x, 0 < π x := fun x => by
    rw [hπ]; exact div_pos (mul_pos (hν x) (Real.exp_pos _)) hZpos
  have hπ1 : ∑ x, π x = 1 := by
    simp only [hπ, ← Finset.sum_div, ← hZ]; exact div_self hZpos.ne'
  have hlog : ∀ x, Real.log (π x / ν x) = h x - Real.log Z := fun x => by
    rw [hπ, mul_div_assoc, mul_div_cancel_left₀ _ (hν x).ne', Real.log_div (Real.exp_pos _).ne'
      hZpos.ne', Real.log_exp]
  have hcross : ∑ x, φ x * Real.log (π x / ν x) ≤ ∑ x, φ x * Real.log (φ x / ν x) := by
    have g0 := gibbs_sum_le φ π hφ hπpos
    rw [hπ1, hφ1, sub_self] at g0
    have key : ∀ x, φ x * Real.log (π x / ν x) =
        φ x * Real.log (π x / φ x) + φ x * Real.log (φ x / ν x) := by
      intro x
      rcases (hφ x).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · rw [← mul_add, ← Real.log_mul (div_pos (hπpos x) hpos).ne' (div_pos hpos (hν x)).ne']
        congr 2; field_simp
    simp only [key, Finset.sum_add_distrib]
    linarith
  have e2 : ∑ x, (φ x - π x) * h x =
      ∑ x, φ x * Real.log (π x / ν x) - ∑ x, π x * Real.log (π x / ν x) := by
    simp only [hlog, mul_sub, ← Finset.sum_mul, Finset.sum_sub_distrib, sub_mul, hφ1, hπ1]
    ring
  linarith

end Entropy

section Conv

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem tv_product_split (τ ν F : G → ℝ) (hτ : ∀ t, 0 ≤ τ t) (hν : ∀ x, 0 ≤ ν x) :
    ∑ y, |∑ t, τ t * (ν (y - t) * F (y - t)) - ν y * F y| ≤
      ∑ t, τ t * ∑ y, ν (y - t) * |F (y - t) - F y| +
        ∑ y, |F y| * |∑ t, τ t * ν (y - t) - ν y| := by
  have hpt : ∀ y, |∑ t, τ t * (ν (y - t) * F (y - t)) - ν y * F y| ≤
      ∑ t, τ t * (ν (y - t) * |F (y - t) - F y|) + |F y| * |∑ t, τ t * ν (y - t) - ν y| := by
    intro y
    have e : ∑ t, τ t * (ν (y - t) * F (y - t)) - ν y * F y =
        ∑ t, τ t * (ν (y - t) * (F (y - t) - F y)) + F y * (∑ t, τ t * ν (y - t) - ν y) := by
      rw [mul_sub, Finset.mul_sum, ← add_sub_assoc, ← Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun t _ => by ring
      · ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ (le_of_eq (abs_mul _ _)))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
    rw [abs_mul, abs_mul, abs_of_nonneg (hτ t), abs_of_nonneg (hν _)]
  refine (Finset.sum_le_sum fun y _ => hpt y).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]

theorem indicator_crossing (a b c η : ℝ) :
    (if c ≤ a then (1 : ℝ) else 0) - (if c ≤ b then 1 else 0) ≤
      (if η ≤ |b - a| then 1 else 0) + (if c ≤ a ∧ a < c + η then 1 else 0) := by
  have hab : a - b ≤ |b - a| := by rw [abs_sub_comm]; exact le_abs_self _
  rcases le_or_gt c a with h1 | h1
  · rw [if_pos (show c ≤ a from h1)]
    by_cases h4 : a < c + η
    · rw [if_pos (show c ≤ a ∧ a < c + η from ⟨h1, h4⟩)]
      split_ifs <;> norm_num
    · rw [if_neg (show ¬(c ≤ a ∧ a < c + η) from fun h => h4 h.2)]
      by_cases h2 : c ≤ b
      · rw [if_pos (show c ≤ b from h2)]; split_ifs <;> norm_num
      · rw [if_neg (show ¬c ≤ b from h2)]
        have : η ≤ |b - a| := by push Not at h2 h4; linarith
        rw [if_pos (show η ≤ |b - a| from this)]; norm_num
  · rw [if_neg (show ¬c ≤ a from not_le.mpr h1),
      if_neg (show ¬(c ≤ a ∧ a < c + η) from fun h => absurd h.1 (not_le.mpr h1))]
    split_ifs <;> norm_num

theorem card_band_le_one (a c0 η : ℝ) (hη : 0 < η) (m : ℕ) :
    ∑ k ∈ Finset.range m,
      (if c0 + k * η ≤ a ∧ a < c0 + k * η + η then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  norm_cast
  refine Finset.card_le_one.mpr fun i hi j hj => ?_
  simp only [Finset.mem_filter] at hi hj
  obtain ⟨-, hi1, hi2⟩ := hi
  obtain ⟨-, hj1, hj2⟩ := hj
  have h1 : ((i : ℝ) - j) * η < η := by nlinarith
  have h2 : ((j : ℝ) - i) * η < η := by nlinarith
  have h1' : (i : ℝ) - j < 1 := by
    by_contra hc; push Not at hc; nlinarith
  have h2' : (j : ℝ) - i < 1 := by
    by_contra hc; push Not at hc; nlinarith
  have : (i : ℤ) - j < 1 := by exact_mod_cast h1'
  have : (j : ℤ) - i < 1 := by exact_mod_cast h2'
  omega

theorem threshold_crossing_le (ν τ g : G → ℝ) (hν : ∀ x, 0 ≤ ν x) (hτ : ∀ t, 0 ≤ τ t)
    (hτ1 : ∑ t, τ t = 1) (c0 η : ℝ) (hη : 0 < η) (m : ℕ) :
    ∑ k ∈ Finset.range m, ∑ x, ν x * ((if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
        ∑ t, τ t * (if c0 + k * η ≤ g (x + t) then 1 else 0)) ≤
      m * ∑ x, ∑ t, ν x * τ t * (if η ≤ |g (x + t) - g x| then 1 else 0) + ∑ x, ν x := by
  rw [Finset.sum_comm]
  have hx : ∀ x, ∑ k ∈ Finset.range m, ν x * ((if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
        ∑ t, τ t * (if c0 + k * η ≤ g (x + t) then 1 else 0)) ≤
      m * ∑ t, ν x * τ t * (if η ≤ |g (x + t) - g x| then 1 else 0) + ν x := by
    intro x
    have inner : ∀ k : ℕ, (if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
        ∑ t, τ t * (if c0 + k * η ≤ g (x + t) then 1 else 0) =
        ∑ t, τ t * ((if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
          (if c0 + k * η ≤ g (x + t) then 1 else 0)) := by
      intro k
      rw [Finset.sum_congr rfl fun t _ => mul_sub (τ t) _ _, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hτ1, one_mul]
    have bound : ∀ k : ℕ, (if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
        ∑ t, τ t * (if c0 + k * η ≤ g (x + t) then 1 else 0) ≤
        ∑ t, τ t * (if η ≤ |g (x + t) - g x| then 1 else 0) +
          (if c0 + k * η ≤ g x ∧ g x < c0 + k * η + η then 1 else 0) := by
      intro k
      rw [inner k]
      calc ∑ t, τ t * ((if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
            (if c0 + k * η ≤ g (x + t) then 1 else 0))
          ≤ ∑ t, τ t * ((if η ≤ |g (x + t) - g x| then 1 else 0) +
            (if c0 + k * η ≤ g x ∧ g x < c0 + k * η + η then 1 else 0)) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
              (indicator_crossing _ _ _ _) (hτ t)
        _ = _ := by
            rw [Finset.sum_congr rfl fun t _ => mul_add (τ t) _ _, Finset.sum_add_distrib,
              ← Finset.sum_mul, hτ1, one_mul]
    calc ∑ k ∈ Finset.range m, ν x * ((if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
          ∑ t, τ t * (if c0 + k * η ≤ g (x + t) then 1 else 0))
        ≤ ∑ k ∈ Finset.range m, ν x * (∑ t, τ t * (if η ≤ |g (x + t) - g x| then 1 else 0) +
          (if c0 + k * η ≤ g x ∧ g x < c0 + k * η + η then 1 else 0)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bound k) (hν x)
      _ = m * ∑ t, ν x * τ t * (if η ≤ |g (x + t) - g x| then 1 else 0) +
          ν x * ∑ k ∈ Finset.range m,
            (if c0 + k * η ≤ g x ∧ g x < c0 + k * η + η then (1 : ℝ) else 0) := by
          rw [Finset.sum_congr rfl fun k _ => mul_add (ν x) _ _, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          congr 1
          refine congrArg (fun z => (m : ℝ) * z) ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ ≤ m * ∑ t, ν x * τ t * (if η ≤ |g (x + t) - g x| then 1 else 0) + ν x * 1 := by
          gcongr
          · exact hν x
          · exact card_band_le_one _ _ _ hη m
      _ = _ := by ring
  refine (Finset.sum_le_sum fun x _ => hx x).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

end Conv

end Erdos142Lean.KelleyMeka
