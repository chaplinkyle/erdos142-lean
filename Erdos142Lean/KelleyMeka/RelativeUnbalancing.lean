/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.WeightedUnbalancing
import Erdos142Lean.KelleyMeka.Unbalancing

/-!
# Kelley–Meka, step 2 relative to a weight

Weighted monotonicity of moments (`weighted_mean_pow_le`) and the weighted form of
`Erdos142Lean.KelleyMeka.sum_normAutocorr_pow_ge` (`relative_unbalancing`): for
`ν = λ ∘ λ` (`λ ≥ 0`) and `f = c (F ∘ F)` (`c > 0`) with `f ≥ -1`, a large even moment
`∑ ν |f|^K ≥ (∑ ν) ε^K` upgrades, for odd `k ≥ K` with `(3/4)^k ≤ 1/4`, `2k ≤ p` and
`64 ((1 + ε/2)^(2k) + 1)(1 + ε/2)^p ≤ ε^(2k) (1 + 3ε/4)^p`, to
`∑ ν (1 + f)^p ≥ (∑ ν)(1 + ε/2)^p`. No upper bound on `f` is needed
(`unbalance_weighted_moment`: either the `2k`-th moment of `1 + f` is already large, or it
bounds the `2k`-th moment of `f`), so `p` is linear in `k`. Positivity of the
odd moment comes from weighted spectral positivity
(`Erdos142Lean.KelleyMeka.sum_autocorrR_mul_pow_nonneg`). Its input is the normalised moment
bound `Erdos142Lean.KelleyMeka.relative_balancedAutocorr_pow_ge`; its output is what relative
sifting (`Erdos142Lean.KelleyMeka.exists_relSift`) consumes.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Fourier

/-- **Weighted monotonicity of normalised moments.** For `w ≥ 0` with `∑ w > 0`, `g ≥ 0` and
`1 ≤ a ≤ b`: `((∑ w g^a)/∑ w)^b ≤ ((∑ w g^b)/∑ w)^a`. -/
theorem weighted_mean_pow_le {ι : Type*} (s : Finset ι) (w g : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) (hg : ∀ i ∈ s, 0 ≤ g i) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((∑ i ∈ s, w i * g i ^ a) / ∑ i ∈ s, w i) ^ b ≤
      ((∑ i ∈ s, w i * g i ^ b) / ∑ i ∈ s, w i) ^ a := by
  set W := ∑ i ∈ s, w i with hWdef
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hp : (1 : ℝ) ≤ (b : ℝ) / a := by
    rw [le_div_iff₀ haR, one_mul]; exact_mod_cast hab
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i => w i / W)
    (fun i => g i ^ a) (fun i hi => div_nonneg (hw i hi) hW.le)
    (by rw [← Finset.sum_div]; exact div_self hW.ne')
    (fun i hi => pow_nonneg (hg i hi) a) hp
  have hz : ∀ i ∈ s, (g i ^ a) ^ ((b : ℝ) / a) = g i ^ b := by
    intro i hi
    rw [← Real.rpow_natCast (g i) a, ← Real.rpow_mul (hg i hi), mul_div_cancel₀ _ haR.ne',
      Real.rpow_natCast]
  replace hJ := hJ.trans_eq (Finset.sum_congr rfl fun i hi => by rw [hz i hi])
  have e1 : ∑ i ∈ s, w i / W * g i ^ a = (∑ i ∈ s, w i * g i ^ a) / W := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ s, w i / W * g i ^ b = (∑ i ∈ s, w i * g i ^ b) / W := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2] at hJ
  have hm : 0 ≤ (∑ i ∈ s, w i * g i ^ a) / W :=
    div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hg i hi) a))
      hW.le
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hm _) hJ a
  rw [← Real.rpow_natCast (((∑ i ∈ s, w i * g i ^ a) / W) ^ ((b : ℝ) / a)) a,
    ← Real.rpow_mul hm, div_mul_cancel₀ _ haR.ne', Real.rpow_natCast] at h2
  exact h2

/-- For `y ≥ 0` and `R > 0`, `y ≤ R + y²/R`. -/
lemma le_add_sq_div {y R : ℝ} (hy : 0 ≤ y) (hR : 0 < R) : y ≤ R + y ^ 2 / R := by
  rw [← sub_nonneg]
  have : R + y ^ 2 / R - y = ((y - R) ^ 2 + y * R) / R := by field_simp; ring
  rw [this]; positivity

/-- For `f ≥ -1`, `f^(2k) ≤ (1 + f)^(2k) + 1`. -/
lemma pow_two_mul_le_one_add {f : ℝ} (hf : -1 ≤ f) (k : ℕ) :
    f ^ (2 * k) ≤ (1 + f) ^ (2 * k) + 1 := by
  rcases le_or_gt 0 f with h | h
  · have := pow_le_pow_left₀ h (show f ≤ 1 + f by linarith) (2 * k)
    linarith
  · have h1 : f ^ (2 * k) ≤ 1 := by
      rw [pow_mul]; exact pow_le_one₀ (sq_nonneg f) (by nlinarith)
    have h2 : 0 ≤ (1 + f) ^ (2 * k) := by rw [pow_mul]; positivity
    linarith

/-- **Weighted unbalancing without an upper bound.** Let `w ≥ 0`, `f ≥ -1` on `s`, `k` odd
with `∑ w fᵏ ≥ 0`, `∑ w |f|ᵏ ≥ (∑ w) εᵏ` and `(3/4)^k ≤ 1/4`. If `2k ≤ p` and
`64 ((1 + ε/2)^(2k) + 1)(1 + ε/2)^p ≤ ε^(2k) (1 + 3ε/4)^p`, then
`∑ w (1 + f)^p ≥ (∑ w)(1 + ε/2)^p`. Compared with `unbalance_weighted`, no upper bound `f ≤ L`
is needed, so `p` is linear in `k` (Kelley–Meka's unbalancing). -/
theorem unbalance_weighted_moment {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {k p : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hlow : ∀ i ∈ s, -1 ≤ f i) (hpos : 0 ≤ ∑ i ∈ s, w i * f i ^ k)
    (hbig : (∑ i ∈ s, w i) * ε ^ k ≤ ∑ i ∈ s, w i * |f i| ^ k) (hkp : 2 * k ≤ p)
    (hp : 64 * ((1 + ε / 2) ^ (2 * k) + 1) * (1 + ε / 2) ^ p ≤
      ε ^ (2 * k) * (1 + 3 * ε / 4) ^ p) :
    (∑ i ∈ s, w i) * (1 + ε / 2) ^ p ≤ ∑ i ∈ s, w i * (1 + f i) ^ p := by
  classical
  set W := ∑ i ∈ s, w i with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg hw
  have hg0 : ∀ i ∈ s, 0 ≤ 1 + f i := fun i hi => by linarith [hlow i hi]
  have hRHS0 : 0 ≤ ∑ i ∈ s, w i * (1 + f i) ^ p :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (pow_nonneg (hg0 i hi) p)
  rcases hW0.eq_or_lt with hWz | hWpos
  · rw [← hWz, zero_mul]; exact hRHS0
  have hk1 : 1 ≤ k := hk.pos
  set S := (1 + ε / 2) ^ (2 * k) + 1 with hS
  have hS0 : 0 < S := by positivity
  by_cases hA : W * (1 + ε / 2) ^ (2 * k) ≤ ∑ i ∈ s, w i * (1 + f i) ^ (2 * k)
  · -- the `2k`-th moment of `1 + f` is already large
    have hm := weighted_mean_pow_le s w (fun i => 1 + f i) hw hWpos hg0 (by omega : 1 ≤ 2 * k) hkp
    have h1 : ((1 + ε / 2) ^ (2 * k)) ^ p ≤ ((∑ i ∈ s, w i * (1 + f i) ^ (2 * k)) / W) ^ p := by
      refine pow_le_pow_left₀ (by positivity) ?_ p
      rw [le_div_iff₀ hWpos]; linarith
    have h2 := h1.trans hm
    rw [← pow_mul, mul_comm (2 * k) p, pow_mul] at h2
    have h3 := (pow_le_pow_iff_left₀ (by positivity) (div_nonneg hRHS0 hWpos.le)
      (by omega : 2 * k ≠ 0)).1 h2
    rw [le_div_iff₀ hWpos] at h3
    linarith
  push Not at hA
  -- otherwise the `2k`-th moment of `f` is bounded, which replaces the upper bound on `f`
  have hf2k : ∑ i ∈ s, w i * f i ^ (2 * k) ≤ W * S := by
    calc ∑ i ∈ s, w i * f i ^ (2 * k) ≤ ∑ i ∈ s, w i * ((1 + f i) ^ (2 * k) + 1) :=
          Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (pow_two_mul_le_one_add (hlow i hi) k) (hw i hi)
      _ = ∑ i ∈ s, w i * (1 + f i) ^ (2 * k) + W := by
          rw [hW, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ W * S := by rw [hS]; nlinarith
  set T := s.filter fun i => 3 * ε / 4 ≤ f i with hT
  set O := s.filter fun i => ¬ 3 * ε / 4 ≤ f i with hO
  set WT := ∑ i ∈ T, w i with hWT
  have hplus := sum_weight_abs_pow_le s w f hk hpos
  have hout : ∑ i ∈ O, w i * max (f i) 0 ^ k ≤ (∑ i ∈ O, w i) * (3 * ε / 4) ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_filter.1 hi
    push Not at hi'
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right _ _) (max_le hi'.2.le (by positivity)) k) (hw i hi'.1)
  set R := 8 * S / ε ^ k with hR
  have hεk : 0 < ε ^ k := by positivity
  have hR0 : 0 < R := by positivity
  have hin : ∑ i ∈ T, w i * max (f i) 0 ^ k ≤ R * WT + W * S / R := by
    have h1 : ∑ i ∈ T, w i * max (f i) 0 ^ k ≤
        ∑ i ∈ T, w i * (R + f i ^ (2 * k) / R) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_filter.1 hi
      have hfi : 0 ≤ f i := le_trans (by positivity) hi'.2
      rw [max_eq_left hfi]
      refine mul_le_mul_of_nonneg_left ?_ (hw i hi'.1)
      have := le_add_sq_div (pow_nonneg hfi k) hR0
      rwa [← pow_mul, mul_comm k 2] at this
    have h2 : ∑ i ∈ T, w i * (R + f i ^ (2 * k) / R) =
        R * WT + (∑ i ∈ T, w i * f i ^ (2 * k)) / R := by
      rw [hWT, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ i ∈ T, w i * f i ^ (2 * k) ≤ W * S :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i hi _ => mul_nonneg (hw i hi) (by rw [pow_mul]; positivity)) hf2k
    rw [h2] at h1
    exact h1.trans (by gcongr)
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i => 3 * ε / 4 ≤ f i)
    (fun i => w i * max (f i) 0 ^ k)
  rw [← hT, ← hO] at hsplit
  have h34 : (3 * ε / 4) ^ k = (3 / 4) ^ k * ε ^ k := by rw [← mul_pow]; ring
  have hWO : ∑ i ∈ O, w i ≤ W :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hw i hi
  have hO0 : 0 ≤ ∑ i ∈ O, w i := Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.1 hi).1
  have hWS : W * S / R = W * ε ^ k / 8 := by rw [hR]; field_simp
  have hTR : W * ε ^ k ≤ 8 * (R * WT) := by
    have h1 : (∑ i ∈ O, w i) * (3 * ε / 4) ^ k ≤ W * ε ^ k / 4 := by
      rw [h34]
      calc (∑ i ∈ O, w i) * ((3 / 4) ^ k * ε ^ k) ≤ W * ((1 / 4) * ε ^ k) := by gcongr
        _ = W * ε ^ k / 4 := by ring
    linarith
  have hTsum : WT * (1 + 3 * ε / 4) ^ p ≤ ∑ i ∈ s, w i * (1 + f i) ^ p := by
    calc WT * (1 + 3 * ε / 4) ^ p = ∑ i ∈ T, w i * (1 + 3 * ε / 4) ^ p := by
          rw [hWT, Finset.sum_mul]
      _ ≤ ∑ i ∈ T, w i * (1 + f i) ^ p := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_filter.1 hi
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith [hi'.2]) p) (hw i hi'.1)
      _ ≤ ∑ i ∈ s, w i * (1 + f i) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i hi _ => mul_nonneg (hw i hi) (pow_nonneg (hg0 i hi) p)
  have hWT0 : 0 ≤ WT := Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.1 hi).1
  -- `WT ≥ W ε^(2k) / (64 S)`
  have hWTge : W * ε ^ (2 * k) ≤ 64 * S * WT := by
    have e : 8 * (R * WT) * ε ^ k = 64 * S * WT := by rw [hR]; field_simp; ring
    have := mul_le_mul_of_nonneg_right hTR hεk.le
    rw [e, mul_assoc, ← pow_add, show k + k = 2 * k by ring] at this
    exact this
  have hε2k : 0 < ε ^ (2 * k) := by positivity
  have hfin : W * (1 + ε / 2) ^ p * ε ^ (2 * k) ≤ WT * (1 + 3 * ε / 4) ^ p * ε ^ (2 * k) := by
    calc W * (1 + ε / 2) ^ p * ε ^ (2 * k) = (W * ε ^ (2 * k)) * (1 + ε / 2) ^ p := by ring
      _ ≤ (64 * S * WT) * (1 + ε / 2) ^ p := by gcongr
      _ = WT * (64 * S * (1 + ε / 2) ^ p) := by ring
      _ ≤ WT * (ε ^ (2 * k) * (1 + 3 * ε / 4) ^ p) := by gcongr
      _ = WT * (1 + 3 * ε / 4) ^ p * ε ^ (2 * k) := by ring
  exact (le_of_mul_le_mul_right hfin hε2k).trans hTsum

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Relative unbalancing.** See the module docstring. -/
theorem relative_unbalancing (l F : G → ℝ) (hl : ∀ x, 0 ≤ l x) {c ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) {K k p : ℕ} (hK : 1 ≤ K) (hKk : K ≤ k) (hk : Odd k)
    (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4) (hW : 0 < ∑ x, autocorrR l x)
    (hlow : ∀ x, -1 ≤ c * autocorrR F x)
    (hmom : (∑ x, autocorrR l x) * ε ^ K ≤
      ∑ x, autocorrR l x * |c * autocorrR F x| ^ K) (hkp : 2 * k ≤ p)
    (hp : 64 * ((1 + ε / 2) ^ (2 * k) + 1) * (1 + ε / 2) ^ p ≤
      ε ^ (2 * k) * (1 + 3 * ε / 4) ^ p) :
    (∑ x, autocorrR l x) * (1 + ε / 2) ^ p ≤
      ∑ x, autocorrR l x * (1 + c * autocorrR F x) ^ p := by
  set ν := autocorrR l with hν
  set W := ∑ x, ν x with hWdef
  have hν0 : ∀ x ∈ (univ : Finset G), 0 ≤ ν x := fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hl y) (hl _)
  set f : G → ℝ := fun x => c * autocorrR F x with hf
  have hmono := weighted_mean_pow_le univ ν (fun x => |f x|) hν0 hW
    (fun _ _ => abs_nonneg _) hK hKk
  have hlo : (ε ^ K) ^ k ≤ ((∑ x, ν x * |f x| ^ K) / W) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [le_div_iff₀ hW]; linarith
  have hbig : W * ε ^ k ≤ ∑ x, ν x * |f x| ^ k := by
    have h1 := hlo.trans hmono
    rw [← pow_mul, mul_comm K k, pow_mul] at h1
    have h2 := (pow_le_pow_iff_left₀ (by positivity)
      (div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hν0 x (mem_univ _))
        (pow_nonneg (abs_nonneg _) _)) hW.le) (by omega : K ≠ 0)).1 h1
    rw [le_div_iff₀ hW] at h2
    linarith
  have hpos : 0 ≤ ∑ x, ν x * f x ^ k := by
    have h := sum_autocorrR_mul_pow_nonneg F l k
    have : ∑ x, ν x * f x ^ k = c ^ k * ∑ x, autocorrR l x * autocorrR F x ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by simp only [hf, hν]; ring
    rw [this]; positivity
  exact unbalance_weighted_moment univ ν f hε hk hk4 hν0 (fun x _ => hlow x) hpos hbig hkp hp

end Erdos142Lean.KelleyMeka
