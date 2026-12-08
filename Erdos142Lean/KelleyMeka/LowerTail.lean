/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.HybridLedger

/-!
# Lower tails of phase laws, and Wiener-norm transfer

Round 55 (BJ §115). A phase law is a pair of weight vectors `m` (the frame) and `f` (the set) on
the bins of a circle, with equal totals. The deficit `d = Σ (m - f)⁺` is the total-variation
distance. These lemmas are the finite facts used in the deficit-to-slab analysis.

* `deficit_eq_excess`, `abs_sum_eq_two_deficit`: `Σ (m-f)⁺ = Σ (f-m)⁺ = ½ Σ |f-m|`;
* `coeff_le_two_deficit`: a Fourier coefficient of `f - m` is at most `2d` (so `d ≥ κ/2`);
* `deficit_ge_of_depleted`: a set holding at most `q` of its share forces `d ≥ (1-q) m(S)`;
* `deficit_le_tail`, `tail_depleted`: the level set `{f ≤ q m}` has `q m(S) ≥ d - (1-q) Σ m`
  and holds at most `q m(S)`;
* `dilution_no_tail`: (extremal) a uniformly diluted law `f ≥ (1-δ) m` has no set holding less
  than `1-δ` of its share, however large `d` is relative to `κ`;
* `neg_part_ge_of_var`: a mean-zero `g` with `|g| ≤ U` has negative mass `≥ Σ w g² / (2U)`;
* `exists_pos_le_of_kernel`: a kernel average below `q` forces a bin below `q`;
* `exists_large_of_rotation`: a weighted sum of arc masses forces a large arc mass;
* `sum_sdiff_eq_neg`: on a mean-zero signed law an excess set has a deficit complement;
* `exists_large_of_wiener`, `wiener_prod`: a correlation with `Σ c_j h_j` gives one with some
  `h_j`, losing `Σ |c_j|`; the Wiener norm of a product is the product of the Wiener norms.
-/

namespace Erdos142Lean.KelleyMeka.LowerTail

open Finset

variable {ι : Type*}

theorem pos_sub_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem deficit_eq_excess (s : Finset ι) (m f : ι → ℝ) (h : ∑ i ∈ s, m i = ∑ i ∈ s, f i) :
    ∑ i ∈ s, max (m i - f i) 0 = ∑ i ∈ s, max (f i - m i) 0 := by
  have e : ∑ i ∈ s, (max (m i - f i) 0 - max (f i - m i) 0) = 0 := by
    have : ∀ i ∈ s, max (m i - f i) 0 - max (f i - m i) 0 = m i - f i := fun i _ => by
      have := pos_sub_neg (m i - f i); rwa [neg_sub] at this
    rw [sum_congr rfl this, sum_sub_distrib, h, sub_self]
  rw [sum_sub_distrib] at e; linarith

theorem abs_sum_eq_two_deficit (s : Finset ι) (m f : ι → ℝ)
    (h : ∑ i ∈ s, m i = ∑ i ∈ s, f i) :
    ∑ i ∈ s, |f i - m i| = 2 * ∑ i ∈ s, max (m i - f i) 0 := by
  have hab : ∀ i ∈ s, |f i - m i| = max (f i - m i) 0 + max (m i - f i) 0 := fun i _ => by
    rcases le_total (f i - m i) 0 with h' | h'
    · rw [abs_of_nonpos h', max_eq_right h', max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h', max_eq_left h', max_eq_right (by linarith)]; ring
  rw [sum_congr rfl hab, sum_add_distrib, ← deficit_eq_excess s m f h]; ring

theorem coeff_le_two_deficit (s : Finset ι) (m f : ι → ℝ) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (h : ∑ i ∈ s, m i = ∑ i ∈ s, f i) :
    ‖∑ i ∈ s, ((f i - m i : ℝ) : ℂ) * z i‖ ≤ 2 * ∑ i ∈ s, max (m i - f i) 0 := by
  rw [← abs_sum_eq_two_deficit s m f h]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hz i hi)

theorem deficit_ge_of_depleted (s S : Finset ι) (m f : ι → ℝ) {q : ℝ} (hS : S ⊆ s)
    (hd : ∑ i ∈ S, f i ≤ q * ∑ i ∈ S, m i) :
    (1 - q) * ∑ i ∈ S, m i ≤ ∑ i ∈ s, max (m i - f i) 0 := by
  have h1 : ∑ i ∈ S, (m i - f i) ≤ ∑ i ∈ S, max (m i - f i) 0 :=
    sum_le_sum fun i _ => le_max_left _ _
  have h2 : ∑ i ∈ S, max (m i - f i) 0 ≤ ∑ i ∈ s, max (m i - f i) 0 :=
    sum_le_sum_of_subset_of_nonneg hS fun i _ _ => le_max_right _ _
  rw [sum_sub_distrib] at h1; linarith

theorem deficit_le_tail (s : Finset ι) (m f : ι → ℝ) {q : ℝ} (hq1 : q ≤ 1)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, max (m i - f i) 0 ≤
      (1 - q) * ∑ i ∈ s, m i + q * ∑ i ∈ s with f i ≤ q * m i, m i := by
  classical
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hm0 := hm i hi; have hf0 := hf i hi
  split_ifs with hc
  · exact max_le (by nlinarith) (by nlinarith)
  · push Not at hc
    exact max_le (by nlinarith) (by nlinarith)

theorem tail_depleted (s : Finset ι) (m f : ι → ℝ) (q : ℝ) :
    ∑ i ∈ s with f i ≤ q * m i, f i ≤ q * ∑ i ∈ s with f i ≤ q * m i, m i := by
  rw [mul_sum]; exact sum_le_sum fun i hi => (mem_filter.1 hi).2

theorem dilution_no_tail (S : Finset ι) (m f : ι → ℝ) {δ : ℝ}
    (h : ∀ i ∈ S, (1 - δ) * m i ≤ f i) : (1 - δ) * ∑ i ∈ S, m i ≤ ∑ i ∈ S, f i := by
  rw [mul_sum]; exact sum_le_sum h

theorem neg_part_ge_of_var (s : Finset ι) (w g : ι → ℝ) {U : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (h0 : ∑ i ∈ s, w i * g i = 0) (hU : ∀ i ∈ s, |g i| ≤ U) :
    ∑ i ∈ s, w i * g i ^ 2 ≤ 2 * U * ∑ i ∈ s, w i * max (-g i) 0 := by
  have hb : ∑ i ∈ s, w i * |g i| = 2 * ∑ i ∈ s, w i * max (-g i) 0 := by
    have e1 : ∀ i ∈ s, w i * |g i| = 2 * (w i * max (-g i) 0) + w i * g i := fun i _ => by
      rcases le_total (g i) 0 with h' | h'
      · rw [abs_of_nonpos h', max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg h', max_eq_right (by linarith)]; ring
    rw [sum_congr rfl e1, sum_add_distrib, h0, add_zero, mul_sum]
  have h2 : ∑ i ∈ s, w i * g i ^ 2 ≤ ∑ i ∈ s, U * (w i * |g i|) := by
    refine sum_le_sum fun i hi => ?_
    have := hU i hi; have := hw i hi
    have e : g i ^ 2 = |g i| * |g i| := by rw [← sq_abs]; ring
    rw [e]; nlinarith [abs_nonneg (g i), mul_nonneg (hw i hi) (abs_nonneg (g i))]
  rw [← mul_sum, hb] at h2; linarith

theorem exists_pos_le_of_kernel (s : Finset ι) (K m f : ι → ℝ) {q : ℝ}
    (hK : ∀ i ∈ s, 0 ≤ K i) (hpos : ∃ i ∈ s, 0 < K i)
    (h : ∑ i ∈ s, K i * f i ≤ q * ∑ i ∈ s, K i * m i) :
    ∃ i ∈ s, 0 < K i ∧ f i ≤ q * m i := by
  by_contra H
  push Not at H
  have hlt : ∑ i ∈ s, K i * (q * m i) < ∑ i ∈ s, K i * f i := by
    refine sum_lt_sum (fun i hi => ?_) ?_
    · rcases (hK i hi).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · exact mul_le_mul_of_nonneg_left (H i hi h0).le h0.le
    · obtain ⟨i, hi, h0⟩ := hpos
      exact ⟨i, hi, mul_lt_mul_of_pos_left (H i hi h0) h0⟩
  have e : ∑ i ∈ s, K i * (q * m i) = q * ∑ i ∈ s, K i * m i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  linarith

theorem exists_large_of_rotation (T : Finset ι) (v : ι → ℝ) (z : ι → ℂ) {X : ℝ}
    (hT : T.Nonempty) (hz : ∀ t ∈ T, ‖z t‖ ≤ 1) (h : X ≤ ‖∑ t ∈ T, (v t : ℂ) * z t‖) :
    ∃ t ∈ T, X / T.card ≤ |v t| := by
  have hc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have h1 : ‖∑ t ∈ T, (v t : ℂ) * z t‖ ≤ ∑ t ∈ T, |v t| := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun t ht => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz t ht)
  have h2 : ∑ _t ∈ T, X / T.card ≤ ∑ t ∈ T, |v t| := by
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc.ne']; linarith
  obtain ⟨t, ht, ht'⟩ := exists_le_of_sum_le hT h2
  exact ⟨t, ht, ht'⟩

theorem sum_sdiff_eq_neg [DecidableEq ι] (s S : Finset ι) (ν : ι → ℝ) (hS : S ⊆ s)
    (h0 : ∑ i ∈ s, ν i = 0) : ∑ i ∈ s \ S, ν i = -∑ i ∈ S, ν i := by
  have := sum_sdiff (f := ν) hS; linarith

theorem exists_large_of_wiener (s : Finset ι) (c a : ι → ℂ) {W ε : ℝ} (hs : s.Nonempty)
    (hc : ∑ j ∈ s, ‖c j‖ ≤ W) (h : ε ≤ ‖∑ j ∈ s, c j * a j‖) : ∃ j ∈ s, ε ≤ W * ‖a j‖ := by
  obtain ⟨j, hj, hmax⟩ := exists_max_image s (fun j => ‖a j‖) hs
  refine ⟨j, hj, h.trans ?_⟩
  have hW : 0 ≤ W := (sum_nonneg fun j _ => norm_nonneg (c j)).trans hc
  calc ‖∑ j ∈ s, c j * a j‖ ≤ ∑ j ∈ s, ‖c j‖ * ‖a j‖ :=
        (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => norm_mul _ _))
    _ ≤ ∑ i ∈ s, ‖c i‖ * ‖a j‖ :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (norm_nonneg _)
    _ = (∑ i ∈ s, ‖c i‖) * ‖a j‖ := by rw [sum_mul]
    _ ≤ W * ‖a j‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)

theorem wiener_prod {n : ℕ} {κ : Type*} (t : Fin n → Finset κ)
    (c : Fin n → κ → ℂ) :
    ∑ k ∈ Fintype.piFinset t, ∏ i, ‖c i (k i)‖ = ∏ i, ∑ j ∈ t i, ‖c i j‖ :=
  (prod_univ_sum t fun i j => ‖c i j‖).symm

end Erdos142Lean.KelleyMeka.LowerTail
