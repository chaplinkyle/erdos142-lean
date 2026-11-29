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
`ν = λ ∘ λ` (`λ ≥ 0`) and `f = c (F ∘ F)` (`c > 0`) with `-1 ≤ f ≤ L`, a large even moment
`∑ ν |f|^K ≥ (∑ ν) ε^K` upgrades, for odd `k ≥ K` with `(3/4)^k ≤ 1/4` and
`4 L^k (1 + ε/2)^p ≤ ε^k (1 + 3ε/4)^p`, to `∑ ν (1 + f)^p ≥ (∑ ν)(1 + ε/2)^p`. Positivity of the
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

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Relative unbalancing.** See the module docstring. -/
theorem relative_unbalancing (l F : G → ℝ) (hl : ∀ x, 0 ≤ l x) {c L ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) {K k p : ℕ} (hK : 1 ≤ K) (hKk : K ≤ k) (hk : Odd k)
    (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4) (hW : 0 < ∑ x, autocorrR l x)
    (hlow : ∀ x, -1 ≤ c * autocorrR F x) (hup : ∀ x, c * autocorrR F x ≤ L)
    (hmom : (∑ x, autocorrR l x) * ε ^ K ≤
      ∑ x, autocorrR l x * |c * autocorrR F x| ^ K)
    (hp : 4 * L ^ k * (1 + ε / 2) ^ p ≤ ε ^ k * (1 + 3 * ε / 4) ^ p) :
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
  exact unbalance_weighted univ ν f hε hk hk4 hν0 (fun x _ => hlow x) (fun x _ => hup x)
    hpos hbig hp

end Erdos142Lean.KelleyMeka
