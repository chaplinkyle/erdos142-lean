/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Threshold (niveau) sets: volume, almost-periods, regularity (`docs/BIGJUMP_GENERAL.md` §67)

A *threshold set* is `T_s = {x : Σ_{i∈S} wᵢ Re χᵢ(x) ≥ s}` (Ruzsa's niveau sets). This file is the
threshold-set analogue of `Bohr/WidthVector.lean`.

* `cosSum`, `thr`, `mem_thr`, `thr_anti`.
* **Size.** `sum_cosSum_eq_zero` (mean zero for nontrivial characters) and
  `card_ge_of_mean_zero`: `Σ F²/(2W) − s|G| ≤ W · #{F ≥ s}` when `Σ F = 0`, `|F| ≤ W`.
* **L∞ almost-periods.** `re_shift_le`, `cosSum_shift_le`, `thr_add_mem`:
  `T_s + t ⊆ T_{s−η}` when `Σ|wᵢ| ‖χᵢ(t) − 1‖ ≤ η` (a Bohr set in `S`, width `≍ η/Σ|w|`).
* **L² almost-periods** (one boundary, not `|S|` boundaries).
  `card_filter_abs_ge_mul_le` (Chebyshev), `card_cross_le` (`#{F′ ≥ s > F}` is at most the
  shell `#{s−η ≤ F < s}` plus `Σ(F′−F)²/η²`), and `sum_sq_re_eq` / `sum_sq_cosSum_shift_eq`:
  for distinct, pairwise non-opposite characters,
  `Σₓ (cosSum(x+t) − cosSum(x))² = |G|/2 · Σ wᵢ² ‖χᵢ(t) − 1‖²`.
* **Regularity.** `exists_ratio_le_thr`: if `a₀ < (1+κ)^J a_J` some consecutive ratio is `≤ 1+κ`
  (choice of a regular threshold).
* **Transfer to translates.** `exists_translate_ge_of_pairs`: from `m` pairs `(a,p) ∈ A×P` with
  `a + p ∈ T` some `y ∈ T` has `|T| · #{a ∈ A : y − a ∈ P} ≥ m` (no containment `T + P ⊆ T′`
  needed).
* **Step cost identity.** `log_vol_eq`: `log(|G|/|T|) = log gain + log(|A|/|A∩T|)`.
-/

namespace Erdos142Lean.Bohr

open Finset Real

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The cosine sum `Σ_{i∈S} wᵢ Re χᵢ(x)`. -/
noncomputable def cosSum {ι : Type*} (S : Finset ι) (χ : ι → AddChar G ℂ) (w : ι → ℝ) (x : G) :
    ℝ :=
  ∑ i ∈ S, w i * (χ i x).re

open Classical in
/-- The threshold (niveau) set `T_s = {x : cosSum x ≥ s}`. -/
noncomputable def thr {ι : Type*} (S : Finset ι) (χ : ι → AddChar G ℂ) (w : ι → ℝ) (s : ℝ) :
    Finset G :=
  univ.filter fun x => s ≤ cosSum S χ w x

theorem mem_thr {ι : Type*} {S : Finset ι} {χ : ι → AddChar G ℂ} {w : ι → ℝ} {s : ℝ} {x : G} :
    x ∈ thr S χ w s ↔ s ≤ cosSum S χ w x := by
  classical
  simp [thr]

theorem thr_anti {ι : Type*} {S : Finset ι} {χ : ι → AddChar G ℂ} {w : ι → ℝ} {s s' : ℝ}
    (h : s ≤ s') : thr S χ w s' ⊆ thr S χ w s := fun _ hx =>
  mem_thr.mpr (h.trans (mem_thr.mp hx))

/-- Nontrivial characters have mean zero, so `cosSum` has mean zero. -/
theorem sum_cosSum_eq_zero {ι : Type*} (S : Finset ι) (χ : ι → AddChar G ℂ) (w : ι → ℝ)
    (hχ : ∀ i ∈ S, χ i ≠ 0) : ∑ x, cosSum S χ w x = 0 := by
  unfold cosSum
  rw [Finset.sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [← mul_sum, ← Complex.re_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr (hχ i hi)]
  simp

omit [AddCommGroup G] in
/-- **Size lower bound.** For `F` of mean zero with `|F| ≤ W`:
`Σ F²/(2W) − s|G| ≤ W · #{F ≥ s}`. -/
theorem card_ge_of_mean_zero (F : G → ℝ) {W s : ℝ} (hW : 0 < W) (hF : ∀ x, |F x| ≤ W)
    (h0 : ∑ x, F x = 0) (hs : 0 ≤ s) :
    (∑ x, F x ^ 2) / (2 * W) - s * Fintype.card G ≤
      W * ((univ.filter fun x => s ≤ F x).card : ℝ) := by
  classical
  -- Σ F² ≤ W Σ|F| = 2W Σ F⁺, and Σ F⁺ ≤ s|G| + W #{F ≥ s}.
  have h1 : ∑ x, F x ^ 2 ≤ W * ∑ x, |F x| := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have := hF x
    have : F x ^ 2 = |F x| * |F x| := by rw [abs_mul_abs_self]; ring
    nlinarith [abs_nonneg (F x)]
  have h2 : ∑ x, |F x| = 2 * ∑ x, max (F x) 0 := by
    have e : ∀ x, |F x| = 2 * max (F x) 0 - F x := fun x => by
      rcases le_total 0 (F x) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    simp_rw [e, sum_sub_distrib, h0, ← mul_sum]; ring
  have h3 : ∑ x, max (F x) 0 ≤ s * Fintype.card G +
      W * ((univ.filter fun x => s ≤ F x).card : ℝ) := by
    have e : ∀ x, max (F x) 0 ≤ s + (if s ≤ F x then W else 0) := fun x => by
      split_ifs with h
      · have := (le_abs_self (F x)).trans (hF x)
        rcases le_total 0 (F x) with h' | h'
        · rw [max_eq_left h']; linarith
        · rw [max_eq_right h']; linarith
      · push Not at h
        rcases le_total 0 (F x) with h' | h'
        · rw [max_eq_left h']; linarith
        · rw [max_eq_right h']; linarith
    calc ∑ x, max (F x) 0 ≤ ∑ x, (s + if s ≤ F x then W else 0) := sum_le_sum fun x _ => e x
      _ = s * Fintype.card G + W * ((univ.filter fun x => s ≤ F x).card : ℝ) := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_filter, sum_const,
          nsmul_eq_mul]
        ring
  have hW2 : 0 < 2 * W := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hW2]
  nlinarith

omit [Fintype G] in
/-- `|Re ψ(x+t) − Re ψ(x)| ≤ ‖ψ(t) − 1‖`. -/
theorem re_shift_le [Finite G] (ψ : AddChar G ℂ) (x t : G) :
    |(ψ (x + t)).re - (ψ x).re| ≤ ‖ψ t - 1‖ := by
  have e : (ψ (x + t)).re - (ψ x).re = (ψ x * (ψ t - 1)).re := by
    rw [AddChar.map_add_eq_mul, mul_sub, mul_one, Complex.sub_re]
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, AddChar.norm_apply, one_mul]

omit [Fintype G] in
/-- **L∞ shift bound.** `|cosSum(x+t) − cosSum(x)| ≤ Σ |wᵢ| ‖χᵢ(t) − 1‖`. -/
theorem cosSum_shift_le [Finite G] {ι : Type*} (S : Finset ι) (χ : ι → AddChar G ℂ)
    (w : ι → ℝ) (x t : G) :
    |cosSum S χ w (x + t) - cosSum S χ w x| ≤ ∑ i ∈ S, |w i| * ‖χ i t - 1‖ := by
  unfold cosSum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (re_shift_le _ _ _) (abs_nonneg _)

/-- **L∞ almost-periods.** `T_s + t ⊆ T_{s−η}` when `Σ|wᵢ|‖χᵢ(t)−1‖ ≤ η`. -/
theorem thr_add_mem {ι : Type*} {S : Finset ι} {χ : ι → AddChar G ℂ} {w : ι → ℝ} {s η : ℝ}
    {x t : G} (hx : x ∈ thr S χ w s) (ht : ∑ i ∈ S, |w i| * ‖χ i t - 1‖ ≤ η) :
    x + t ∈ thr S χ w (s - η) := by
  rw [mem_thr] at hx ⊢
  have := (abs_le.mp ((cosSum_shift_le S χ w x t).trans ht)).1
  linarith

omit [AddCommGroup G] in
/-- **Chebyshev.** `#{|g| ≥ η} · η² ≤ Σ g²` for `η > 0`. -/
theorem card_filter_abs_ge_mul_le (g : G → ℝ) {η : ℝ} (hη : 0 < η) :
    ((univ.filter fun x => η ≤ |g x|).card : ℝ) * η ^ 2 ≤ ∑ x, g x ^ 2 := by
  classical
  calc ((univ.filter fun x => η ≤ |g x|).card : ℝ) * η ^ 2
      = ∑ _x ∈ univ.filter fun x => η ≤ |g x|, η ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ univ.filter fun x => η ≤ |g x|, g x ^ 2 := by
        refine sum_le_sum fun x hx => ?_
        have h := (mem_filter.mp hx).2
        rw [← sq_abs (g x)]
        exact pow_le_pow_left₀ hη.le h 2
    _ ≤ ∑ x, g x ^ 2 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun x _ _ => sq_nonneg _

omit [AddCommGroup G] in
/-- **One-boundary crossing bound.** Points with `F′ ≥ s > F` lie in the shell
`s−η ≤ F < s` or have `|F′ − F| ≥ η`; hence
`#{F′ ≥ s > F} ≤ #{s−η ≤ F < s} + Σ(F′−F)²/η²`. -/
theorem card_cross_le (F F' : G → ℝ) {s η : ℝ} (hη : 0 < η) :
    ((univ.filter fun x => s ≤ F' x ∧ F x < s).card : ℝ) ≤
      ((univ.filter fun x => s - η ≤ F x ∧ F x < s).card : ℝ) +
        (∑ x, (F' x - F x) ^ 2) / η ^ 2 := by
  classical
  have hsub : (univ.filter fun x => s ≤ F' x ∧ F x < s) ⊆
      (univ.filter fun x => s - η ≤ F x ∧ F x < s) ∪
        univ.filter fun x => η ≤ |F' x - F x| := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    by_cases h : s - η ≤ F x
    · exact mem_union_left _ (by simp only [mem_filter, mem_univ, true_and]; exact ⟨h, hx.2⟩)
    · refine mem_union_right _ ?_
      simp only [mem_filter, mem_univ, true_and]
      push Not at h
      rw [abs_of_pos (by linarith)]
      linarith
  have h1 := card_le_card hsub
  have h2 := card_union_le (univ.filter fun x => s - η ≤ F x ∧ F x < s)
    (univ.filter fun x => η ≤ |F' x - F x|)
  have h3 := card_filter_abs_ge_mul_le (fun x => F' x - F x) hη
  have hη2 : 0 < η ^ 2 := by positivity
  have h4 : ((univ.filter fun x => η ≤ |F' x - F x|).card : ℝ) ≤
      (∑ x, (F' x - F x) ^ 2) / η ^ 2 := by rw [le_div_iff₀ hη2]; exact h3
  have h5 : ((univ.filter fun x => s ≤ F' x ∧ F x < s).card : ℝ) ≤
      ((univ.filter fun x => s - η ≤ F x ∧ F x < s).card : ℝ) +
        ((univ.filter fun x => η ≤ |F' x - F x|).card : ℝ) := by
    exact_mod_cast h1.trans h2
  linarith

/-- `(Re z)² = (‖z‖² + Re z²)/2`. -/
theorem re_sq_eq (z : ℂ) : z.re ^ 2 = (Complex.normSq z + (z ^ 2).re) / 2 := by
  simp only [Complex.normSq_apply, sq, Complex.mul_re]; ring

/-- **Orthogonality, second moment.** For characters that are pairwise distinct and pairwise
non-opposite (`χᵢ + χⱼ ≠ 0`), `Σₓ (Re Σᵢ cᵢ χᵢ(x))² = |G|/2 · Σ ‖cᵢ‖²`. -/
theorem sum_sq_re_eq {ι : Type*} (S : Finset ι) (χ : ι → AddChar G ℂ)
    (c : ι → ℂ) (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → χ i ≠ χ j)
    (ho : ∀ i ∈ S, ∀ j ∈ S, χ i + χ j ≠ 0) :
    ∑ x, (∑ i ∈ S, c i * χ i x).re ^ 2 = Fintype.card G / 2 * ∑ i ∈ S, ‖c i‖ ^ 2 := by
  classical
  have hsum : ∀ ψ : AddChar G ℂ, ∑ x, ψ x = if ψ = 0 then (Fintype.card G : ℂ) else 0 :=
    fun ψ => AddChar.sum_eq_ite ψ
  -- Σ |Z|²
  have hA : ∑ x, ((∑ i ∈ S, c i * χ i x) * (starRingEnd ℂ) (∑ i ∈ S, c i * χ i x)) =
      (Fintype.card G : ℂ) * ∑ i ∈ S, c i * (starRingEnd ℂ) (c i) := by
    have e : ∀ x, (∑ i ∈ S, c i * χ i x) * (starRingEnd ℂ) (∑ i ∈ S, c i * χ i x) =
        ∑ i ∈ S, ∑ j ∈ S, c i * (starRingEnd ℂ) (c j) * (χ i + -χ j) x := by
      intro x
      rw [map_sum, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [AddChar.add_apply, AddChar.neg_apply, AddChar.map_neg_eq_conj, map_mul]; ring
    simp_rw [e]
    rw [sum_comm]
    simp_rw [sum_comm (s := (univ : Finset G)) (t := S)]
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp_rw [← mul_sum, hsum]
    rw [sum_eq_single i]
    · simp
      ring
    · intro j hj hji
      have : χ i + -χ j ≠ 0 := by
        intro h
        exact hd i hi j hj (Ne.symm hji) (by rw [← sub_eq_add_neg] at h; exact sub_eq_zero.mp h)
      simp [this]
    · intro h; exact absurd hi h
  -- Σ Z²
  have hB : ∑ x, (∑ i ∈ S, c i * χ i x) ^ 2 = 0 := by
    have e : ∀ x, (∑ i ∈ S, c i * χ i x) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, c i * c j * (χ i + χ j) x := by
      intro x
      rw [sq, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [AddChar.add_apply]; ring
    simp_rw [e]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [← mul_sum, hsum, if_neg (ho i hi j hj), mul_zero]
  have hre : ∀ z : ℂ, Complex.normSq z = (z * (starRingEnd ℂ) z).re := fun z => by
    rw [Complex.mul_conj]; simp
  simp_rw [re_sq_eq, hre]
  rw [← sum_div, sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum, hA]
  have hB' : (∑ x, (∑ i ∈ S, c i * χ i x) ^ 2).re = 0 := by rw [hB]; simp
  rw [hB']
  have : ∀ i, (c i * (starRingEnd ℂ) (c i)) = ((‖c i‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [this]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- **L² shift identity for cosine sums.** For distinct, pairwise non-opposite characters,
`Σₓ (cosSum(x+t) − cosSum(x))² = |G|/2 · Σ wᵢ² ‖χᵢ(t) − 1‖²`. -/
theorem sum_sq_cosSum_shift_eq {ι : Type*} (S : Finset ι)
    (χ : ι → AddChar G ℂ) (w : ι → ℝ) (t : G) (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → χ i ≠ χ j)
    (ho : ∀ i ∈ S, ∀ j ∈ S, χ i + χ j ≠ 0) :
    ∑ x, (cosSum S χ w (x + t) - cosSum S χ w x) ^ 2 =
      Fintype.card G / 2 * ∑ i ∈ S, w i ^ 2 * ‖χ i t - 1‖ ^ 2 := by
  have e : ∀ x, cosSum S χ w (x + t) - cosSum S χ w x =
      (∑ i ∈ S, ((w i : ℂ) * (χ i t - 1)) * χ i x).re := by
    intro x
    unfold cosSum
    rw [← sum_sub_distrib, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [AddChar.map_add_eq_mul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  simp_rw [e]
  rw [sum_sq_re_eq S χ _ hd ho]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Regular threshold (pigeonhole on ratios).** If `a 0 < (1+κ)^J · a J`,
some `j < J` has `a j ≤ (1+κ) · a (j+1)`. -/
theorem exists_ratio_le_thr (a : ℕ → ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (J : ℕ)
    (h : a 0 < (1 + κ) ^ J * a J) : ∃ j < J, a j ≤ (1 + κ) * a (j + 1) := by
  by_contra hc
  push Not at hc
  have key : ∀ k ≤ J, (1 + κ) ^ k * a k ≤ a 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hc k (by omega)
      have hp : 0 ≤ (1 + κ) ^ k := by positivity
      calc (1 + κ) ^ (k + 1) * a (k + 1) = (1 + κ) ^ k * ((1 + κ) * a (k + 1)) := by ring
        _ ≤ (1 + κ) ^ k * a k := mul_le_mul_of_nonneg_left h2.le hp
        _ ≤ a 0 := h1
  linarith [key J le_rfl]

omit [Fintype G] in
/-- **Transfer to translates by double counting.** If at least `m` pairs `(a, p) ∈ A × P`
have `a + p ∈ T`, then some `y ∈ T` has `m ≤ |T| · #{a ∈ A : y − a ∈ P}`. -/
theorem exists_translate_ge_of_pairs [DecidableEq G] (A P T : Finset G) (hT : T.Nonempty)
    {m : ℝ} (hm : m ≤ (((A ×ˢ P).filter fun q => q.1 + q.2 ∈ T).card : ℝ)) :
    ∃ y ∈ T, m ≤ T.card * ((A.filter fun a => y - a ∈ P).card : ℝ) := by
  classical
  have hcount : ((A ×ˢ P).filter fun q => q.1 + q.2 ∈ T).card =
      ∑ y ∈ T, (A.filter fun a => y - a ∈ P).card := by
    rw [card_eq_sum_ones, sum_filter]
    rw [sum_product]
    have : ∀ a ∈ A, (∑ p ∈ P, if a + p ∈ T then 1 else 0) =
        ∑ y ∈ T, if y - a ∈ P then 1 else 0 := by
      intro a _
      rw [← sum_filter, ← sum_filter, ← card_eq_sum_ones, ← card_eq_sum_ones]
      refine card_bij (fun p _ => a + p) ?_ ?_ ?_
      · intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.2, by simpa using hp.1⟩
      · intro p _ q _ h; simpa using h
      · intro y hy; simp only [mem_filter] at hy
        exact ⟨y - a, by simp [hy.2, hy.1], by abel⟩
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_filter, ← card_eq_sum_ones]
  by_contra hc
  push Not at hc
  have hlt : (((A ×ˢ P).filter fun q => q.1 + q.2 ∈ T).card : ℝ) <
      ∑ _y ∈ T, m / T.card := by
    rw [hcount]; push_cast
    refine sum_lt_sum_of_nonempty hT fun y hy => ?_
    have hc' := hc y hy
    have hTc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    rw [lt_div_iff₀ hTc]; linarith
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hT.card_pos.ne')] at hlt
  linarith

/-- **Step cost identity.** If `A` has relative density `gain · |A|/|G|` on `T`, then
`log(|G|/|T|) = log gain + log(|A|/|A ∩ T|)`; a threshold step is paid iff `A` keeps a
`gain^{-O(1)}` fraction of its mass in `T`. -/
theorem log_vol_eq {nG nT nA nAT gain : ℝ} (hG : 0 < nG) (hT : 0 < nT) (hA : 0 < nA)
    (hAT : 0 < nAT) (hgain : nAT / nT = gain * (nA / nG)) :
    log (nG / nT) = log gain + log (nA / nAT) := by
  have hg : gain = (nAT / nT) / (nA / nG) := by
    rw [hgain, mul_div_cancel_right₀ _ (by positivity)]
  rw [hg, ← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

end Erdos142Lean.Bohr
