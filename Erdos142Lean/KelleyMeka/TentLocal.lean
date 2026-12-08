/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.FloorSlab

/-!
# Where the tent shortfall lives (`docs/BIGJUMP_GENERAL.md` §124)

`t₁ = 1 − E_T[r] = E_u[(1 − r) W]` with `W = T/u` the tent ratio (`u` uniform on the frame). For a
product tent `W = ∏ (1 + h_i)`, `h_i = 1 − 2|t_i| ∈ [−1, 1]`.

* `exists_superlevel_ge` (layer cake, positive form): `0 ≤ w ≤ M`, `t ≤ ∑ f w`, `t > 0` give a
  superlevel set `{w ≥ w v}` with `∑ f ≥ t/M`. With `w = W`, `M = ‖W‖_∞ = 2^d`: the `2^{−d}` loss.
* `mixture_pigeonhole`: a family of translates averaging `1` whose subfamily of weight `w_J`
  averages `≤ 1 − t` has a member outside with gain `≥ 1 + t w_J/(W − w_J)`; for the tent family
  `w_J/W ≈ 2^{−d}`.
* `gibbs_le`: `∑ u log(T/u) ≤ ∑ T − ∑ u`; so `E_u[log W] ≤ 0 ≤ E_T[log W]`, the separation behind
  the `e^{−(log 2 − ½)d}` typical-region mass.
* `level1_slab` (**the level-1 version**): if `f = (1 − r)u` has `∑ f = 0` and the level-1 part
  `∑_j ∑ f h_j ≥ t > 0` (`|h_j| ≤ 1`, `d` directions), then one direction `j` and one centred
  superlevel region `{h_j ≥ h_j(v)}` (a centred old-direction slab at constant ratio) carry
  `∑ f ≥ t/(2d)`: a deficit there, an increment `≥ 1 + t/(2d)` on the complement
  (`Amortise.slab_keep_gain`). The loss is `1/d`, not `2^{−cd}`.

No improvement is claimed.
-/

namespace Erdos142Lean.KelleyMeka.TentLocal

open Finset

variable {ι : Type*}

/-- **Layer cake, positive form.** -/
theorem exists_superlevel_ge (s : Finset ι) (f w : ι → ℝ) {M t : ℝ} (hM : 0 < M)
    (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ M) (ht : 0 < t) (hfw : t ≤ ∑ x ∈ s, f x * w x) :
    ∃ v ∈ s, t / M ≤ ∑ x ∈ s.filter (fun x => w v ≤ w x), f x := by
  classical
  by_contra hcon
  push Not at hcon
  have hs : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at hfw; linarith
    · exact h
  set L : ι → ℝ := fun v => ∑ x ∈ s.filter (fun x => w v ≤ w x), f x
  obtain ⟨v₁, hv₁, hmax⟩ := s.exists_max_image L hs
  rcases le_or_gt 0 (L v₁) with hy | hy
  · have h1 := FloorSlab.level_sum_ge (fun x => -f x) (y := -L v₁) (by linarith) s w M hM.le hw
      (fun v hv => by
        have := hmax v hv
        simp only [L] at this
        rw [sum_neg_distrib]; linarith)
    have h2 : ∑ x ∈ s, -f x * w x = -∑ x ∈ s, f x * w x := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [h2] at h1
    have h3 := hcon v₁ hv₁
    rw [lt_div_iff₀ hM] at h3
    simp only [L] at h1
    nlinarith
  · have h1 := FloorSlab.level_sum_ge (fun x => -f x) (y := 0) le_rfl s w M hM.le hw
      (fun v hv => by
        have := (hmax v hv).trans hy.le
        simp only [L] at this
        rw [sum_neg_distrib]; linarith)
    have h2 : ∑ x ∈ s, -f x * w x = -∑ x ∈ s, f x * w x := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [h2, mul_zero] at h1
    linarith

/-- **Mixture pigeonhole.** -/
theorem mixture_pigeonhole [DecidableEq ι] (s J : Finset ι) (hJ : J ⊆ s) (w g : ι → ℝ) {t : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (havg : ∑ i ∈ s, w i * g i = ∑ i ∈ s, w i)
    (hJt : ∑ i ∈ J, w i * g i ≤ (1 - t) * ∑ i ∈ J, w i)
    (hrest : 0 < ∑ i ∈ s, w i - ∑ i ∈ J, w i) :
    ∃ i ∈ s \ J, 0 < w i ∧
      1 + t * (∑ i ∈ J, w i) / (∑ i ∈ s, w i - ∑ i ∈ J, w i) ≤ g i := by
  set wJ := ∑ i ∈ J, w i
  set W := ∑ i ∈ s, w i
  set c := 1 + t * wJ / (W - wJ)
  have hsd : ∑ i ∈ s \ J, w i = W - wJ := by rw [sum_sdiff_eq_sub hJ]
  have hsdg : ∑ i ∈ s \ J, w i * g i = ∑ i ∈ s, w i * g i - ∑ i ∈ J, w i * g i := by
    rw [sum_sdiff_eq_sub hJ]
  by_contra hcon
  push Not at hcon
  have hpos : ∃ i ∈ s \ J, 0 < w i := by
    by_contra h; push Not at h
    have : ∑ i ∈ s \ J, w i ≤ 0 := sum_nonpos h
    linarith
  obtain ⟨i₀, hi₀, hw₀⟩ := hpos
  have hlt : ∑ i ∈ s \ J, w i * g i < ∑ i ∈ s \ J, w i * c := by
    refine sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
    · rcases (hw i (mem_sdiff.1 hi).1).eq_or_lt with h | h
      · rw [← h]; simp
      · exact mul_le_mul_of_nonneg_left (hcon i hi h).le h.le
    · exact mul_lt_mul_of_pos_left (hcon i₀ hi₀ hw₀) hw₀
  rw [← sum_mul, hsd, hsdg, havg] at hlt
  have hc : (W - wJ) * c = W - wJ + t * wJ := by
    simp only [c]; field_simp
  nlinarith

/-- **Gibbs.** -/
theorem gibbs_le (s : Finset ι) (u T : ι → ℝ) (hu : ∀ i ∈ s, 0 < u i) (hT : ∀ i ∈ s, 0 < T i) :
    ∑ i ∈ s, u i * Real.log (T i / u i) ≤ ∑ i ∈ s, T i - ∑ i ∈ s, u i := by
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := Real.log_le_sub_one_of_pos (div_pos (hT i hi) (hu i hi))
  have := mul_le_mul_of_nonneg_left h (hu i hi).le
  rwa [mul_sub, mul_one, mul_div_cancel₀ _ (hu i hi).ne'] at this

/-- **The level-1 version of tent localisation.** -/
theorem level1_slab {κι : Type*} (D : Finset κι) (s : Finset ι) (f : ι → ℝ) (h : κι → ι → ℝ)
    {t : ℝ} (ht : 0 < t) (hf0 : ∑ x ∈ s, f x = 0) (hh : ∀ j ∈ D, ∀ x ∈ s, |h j x| ≤ 1)
    (hL1 : t ≤ ∑ j ∈ D, ∑ x ∈ s, f x * h j x) :
    ∃ j ∈ D, ∃ v ∈ s, t / (2 * D.card) ≤ ∑ x ∈ s.filter (fun x => h j v ≤ h j x), f x := by
  classical
  have hD : D.Nonempty := by
    rcases D.eq_empty_or_nonempty with he | he
    · rw [he, sum_empty] at hL1; linarith
    · exact he
  have hcard : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  -- pigeonhole a direction
  obtain ⟨j, hj, hjge⟩ : ∃ j ∈ D, t / D.card ≤ ∑ x ∈ s, f x * h j x := by
    by_contra hc; push Not at hc
    have : ∑ j ∈ D, ∑ x ∈ s, f x * h j x < ∑ _j ∈ D, t / D.card := sum_lt_sum_of_nonempty hD hc
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne'] at this
    linarith
  set w : ι → ℝ := fun x => (1 + h j x) / 2
  have hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x hx; have := abs_le.1 (hh j hj x hx); simp only [w]; constructor <;> linarith
  have hfw : t / (2 * D.card) ≤ ∑ x ∈ s, f x * w x := by
    have e : ∑ x ∈ s, f x * w x = (∑ x ∈ s, f x + ∑ x ∈ s, f x * h j x) / 2 := by
      rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun x _ => by simp only [w]; ring
    rw [e, hf0, zero_add, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right hjge (by norm_num)
  obtain ⟨v, hv, hge⟩ := exists_superlevel_ge s f w one_pos hw (by positivity) hfw
  refine ⟨j, hj, v, hv, ?_⟩
  have e : s.filter (fun x => w v ≤ w x) = s.filter (fun x => h j v ≤ h j x) := by
    ext x; simp only [mem_filter, w]; constructor <;> rintro ⟨hx, hle⟩ <;> exact ⟨hx, by linarith⟩
  rw [e, div_one] at hge
  exact hge

/-- **Pair (level ≤ 2) region.** With `w = (1 + h₁)(1 + h₂)/4 ∈ [0, 1]` and `∑ f = 0`, a level-≤2
correlation `t ≤ ∑ f (h₁ + h₂ + h₁h₂)` puts `∑ f ≥ t/4` on one superlevel region of `w`. -/
theorem pair_region (s : Finset ι) (f h₁ h₂ : ι → ℝ) {t : ℝ} (ht : 0 < t)
    (hf0 : ∑ x ∈ s, f x = 0) (hh₁ : ∀ x ∈ s, |h₁ x| ≤ 1) (hh₂ : ∀ x ∈ s, |h₂ x| ≤ 1)
    (hL : t ≤ ∑ x ∈ s, f x * (h₁ x + h₂ x + h₁ x * h₂ x)) :
    ∃ v ∈ s, t / 4 ≤ ∑ x ∈ s.filter (fun x => (1 + h₁ v) * (1 + h₂ v) / 4 ≤
      (1 + h₁ x) * (1 + h₂ x) / 4), f x := by
  have hw : ∀ x ∈ s, 0 ≤ (1 + h₁ x) * (1 + h₂ x) / 4 ∧ (1 + h₁ x) * (1 + h₂ x) / 4 ≤ 1 := by
    intro x hx
    obtain ⟨a1, a2⟩ := abs_le.1 (hh₁ x hx); obtain ⟨b1, b2⟩ := abs_le.1 (hh₂ x hx)
    constructor <;> nlinarith
  have hfw : t / 4 ≤ ∑ x ∈ s, f x * ((1 + h₁ x) * (1 + h₂ x) / 4) := by
    have e : ∑ x ∈ s, f x * ((1 + h₁ x) * (1 + h₂ x) / 4) =
        (∑ x ∈ s, f x + ∑ x ∈ s, f x * (h₁ x + h₂ x + h₁ x * h₂ x)) / 4 := by
      rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun x _ => by ring
    rw [e, hf0, zero_add]; linarith
  obtain ⟨v, hv, hge⟩ := exists_superlevel_ge s f _ one_pos hw (by positivity) hfw
  exact ⟨v, hv, by simpa using hge⟩

end Erdos142Lean.KelleyMeka.TentLocal
