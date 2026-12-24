/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.FlatSpectrum

/-!
# Pointwise `(BH)` forbids small difference-set concentration

Formalizes Round 74's core reusable exclusion theorem (`docs/BIGJUMP_GENERAL.md` §134):
1. `bh_card_sq_le`: if `S ⊂ A ⊂ K` satisfies pointwise `L^∞` `(BH)` on `D = (S - S) \ {0}`
   (`∀ x ∈ D, rep x ≤ H α² |K|`) with `∑ x ∈ D, rep x = |S|² - |S|`, then
   `|S|² ≤ |S| + |D| · H α² |K|`.
2. `bh_forbids_small_difference_concentration`: for `|S| ≥ c |A|` (`|A| = α |K| > 0`, `H > 0`),
   pointwise `L^∞` `(BH)` forces `|D| / |K| ≥ (c² - c / |A|) / H`.
   This single theorem rules out Shao `arXiv:2611.29676`, asymptotic smooth Behrend shells,
   and sparse randomly thinned sets `A = S ∩ R_p` (`α_0 < c² / H`) from `(BH)`.
   *Explicit remaining gap:* connecting `|S - S| ≥ (c² / H) |K|` to `CombinedLedger` still
   requires using 3AP-freeness on `S` + Bohr geometry on `Γ` to extract a rank-1 or rank-0
   increment; `bh_forbids_small_difference_concentration` alone is a carrier-density lower bound.
3. `bh_carrier_density_ge`: corollary for any carrier `T ⊇ D` of density `α_T = |T| / |K|`.
4. `bh_height_ge_of_small_diff`: contrapositive — if `|D| ≤ α_0 |K|` and `|S| ≥ c |A|`, then
   `H ≥ (c² - c / |A|) / α_0` (matching `H_diff ≈ 1 / α_0` on thinned sets and `Θ(e^u)` on Shao).
5. `shao_1d_3ap_ratio_le`: compact verification of Shao (`arXiv:2611.29676`, Lemma 2.2)
   `(1 - 3η + 3η² - η²/2) / (1 - η)³ ≤ 1 - η²/4` for `0 ≤ η ≤ 1/4`.
6. `lp_sum_le_of_pointwise_bh`: for `0 ≤ g x ≤ H` on `s` and `p ≥ 1`,
   `∑ x ∈ s, (g x)^p ≤ H^(p - 1) · ∑ x ∈ s, g x`, confirming pointwise `(BH)` caps every
   `L^p` sifting moment by `H` rather than compressing KM `L^p` sifting rank.
-/

namespace Erdos142Lean.KelleyMeka.BHConcentration

open Finset Real

/-- Counting bound from pointwise `L^∞` `(BH)`: if `∑_{x ∈ D} rep(x) = S² - S` and
    `∀ x ∈ D, rep(x) ≤ H α² K`, then `S² ≤ S + |D| · H α² K`. -/
theorem bh_card_sq_le {ι : Type*} (D : Finset ι) (rep : ι → ℝ) {S H α K : ℝ}
    (hsum : ∑ x ∈ D, rep x = S ^ 2 - S)
    (hbh : ∀ x ∈ D, rep x ≤ H * α ^ 2 * K) :
    S ^ 2 ≤ S + (D.card : ℝ) * (H * α ^ 2 * K) := by
  have hle : ∑ x ∈ D, rep x ≤ (D.card : ℝ) * (H * α ^ 2 * K) := by
    calc ∑ x ∈ D, rep x
        ≤ ∑ _x ∈ D, (H * α ^ 2 * K) := sum_le_sum fun x hx => hbh x hx
      _ = (D.card : ℝ) * (H * α ^ 2 * K) := by simp
  linarith

/-- **Pointwise `(BH)` forbids small difference-set concentration.**
    If `A ⊂ K` (`|A| = α |K| > 0`) satisfies pointwise `L^∞` `(BH)` with constant `H > 0`
    on `D = (S - S) \ {0}`, and `S ⊂ A` has `|S| ≥ c |A|` (`0 ≤ c`), then
    `|D| / |K| ≥ (c² - c / |A|) / H`. -/
theorem bh_forbids_small_difference_concentration {ι : Type*} (D : Finset ι) (rep : ι → ℝ)
    {S A K α H c : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hH : 0 < H) (hc : 0 ≤ c)
    (hα : A = α * K)
    (hS : c * A ≤ S) (hS1 : 1 ≤ S)
    (hsum : ∑ x ∈ D, rep x = S ^ 2 - S)
    (hbh : ∀ x ∈ D, rep x ≤ H * α ^ 2 * K) :
    (c ^ 2 - c / A) / H ≤ (D.card : ℝ) / K := by
  have hsq : S ^ 2 ≤ S + (D.card : ℝ) * (H * α ^ 2 * K) :=
    bh_card_sq_le D rep hsum hbh
  have hS_sub : (c * A) ^ 2 - c * A ≤ S ^ 2 - S := by
    have hdiff : (S ^ 2 - S) - ((c * A) ^ 2 - c * A) = (S - c * A) * (S + c * A - 1) := by ring
    have h1 : 0 ≤ S - c * A := by linarith
    have h2 : 0 ≤ S + c * A - 1 := by nlinarith
    linarith [mul_nonneg h1 h2]
  have hcomb : (c * A) ^ 2 - c * A ≤ (D.card : ℝ) * (H * α ^ 2 * K) := by linarith
  have hA2 : H * α ^ 2 * K = H * (A ^ 2 / K) := by
    rw [hα]
    field_simp [ne_of_gt hK]
  rw [hA2] at hcomb
  have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hA
  have hHK : 0 < H * A ^ 2 := mul_pos hH hA2_pos
  have hdiv : ((c * A) ^ 2 - c * A) / (H * A ^ 2) ≤ (D.card : ℝ) / K := by
    rw [div_le_div_iff₀ hHK hK]
    have hmul : (D.card : ℝ) * (H * (A ^ 2 / K)) * K = (D.card : ℝ) * (H * A ^ 2) := by
      field_simp [ne_of_gt hK]
    have hle := mul_le_mul_of_nonneg_right hcomb (le_of_lt hK)
    linarith
  have hlhs : ((c * A) ^ 2 - c * A) / (H * A ^ 2) = (c ^ 2 - c / A) / H := by
    field_simp [ne_of_gt hA, ne_of_gt hH]
  rwa [hlhs] at hdiv

/-- Corollary: any carrier `T ⊇ (S - S) \ {0}` of density `α_T = |T| / |K|` must satisfy
    `α_T ≥ (c² - c / |A|) / H` under pointwise `L^∞` `(BH)`. -/
theorem bh_carrier_density_ge {ι : Type*} (D T : Finset ι) (rep : ι → ℝ)
    {S A K α H c : ℝ}
    (hDT : D ⊆ T)
    (hA : 0 < A) (hK : 0 < K) (hH : 0 < H) (hc : 0 ≤ c)
    (hα : A = α * K) (hS : c * A ≤ S) (hS1 : 1 ≤ S)
    (hsum : ∑ x ∈ D, rep x = S ^ 2 - S)
    (hbh : ∀ x ∈ D, rep x ≤ H * α ^ 2 * K) :
    (c ^ 2 - c / A) / H ≤ (T.card : ℝ) / K := by
  have h1 := bh_forbids_small_difference_concentration D rep hA hK hH hc hα hS hS1 hsum hbh
  have hcard : (D.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr (card_le_card hDT)
  exact le_trans h1 (div_le_div_of_nonneg_right hcard (le_of_lt hK))

/-- Contrapositive height lower bound: if `|D| ≤ α₀ |K|` (`α₀ > 0`), then pointwise `(BH)`
    forces `H ≥ (c² - c / |A|) / α₀` (explaining `H_diff ≈ 1 / α₀` on thinned sets `S ∩ R_p`
    and `H_diff = Θ(e^u)` on Shao `2611.29676` and asymptotic smooth Behrend shells). -/
theorem bh_height_ge_of_small_diff {ι : Type*} (D : Finset ι) (rep : ι → ℝ)
    {S A K α H c α₀ : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hH : 0 < H) (hc : 0 ≤ c) (hα₀ : 0 < α₀)
    (hα : A = α * K) (hS : c * A ≤ S) (hS1 : 1 ≤ S)
    (hD : (D.card : ℝ) ≤ α₀ * K)
    (hsum : ∑ x ∈ D, rep x = S ^ 2 - S)
    (hbh : ∀ x ∈ D, rep x ≤ H * α ^ 2 * K) :
    (c ^ 2 - c / A) / α₀ ≤ H := by
  have h1 := bh_forbids_small_difference_concentration D rep hA hK hH hc hα hS hS1 hsum hbh
  have h2 : (D.card : ℝ) / K ≤ α₀ := (div_le_iff₀ hK).mpr hD
  have h3 : (c ^ 2 - c / A) / H ≤ α₀ := le_trans h1 h2
  rw [div_le_iff₀ hα₀]
  have h4 := (div_le_iff₀ hH).mp h3
  linarith

/-- Shao (`arXiv:2611.29676`, Lemma 2.2) 1D punctured-circle 3AP ratio bound:
    for `0 ≤ η ≤ 1/4`, `(1 - 3η + 3η² - η²/2) / (1 - η)³ ≤ 1 - η²/4`. -/
theorem shao_1d_3ap_ratio_le {η : ℝ} (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4) :
    (1 - 3 * η + 3 * η ^ 2 - η ^ 2 / 2) / (1 - η) ^ 3 ≤ 1 - η ^ 2 / 4 := by
  have h1 : 0 < 1 - η := by linarith
  have h13 : 0 < (1 - η) ^ 3 := pow_pos h1 3
  rw [div_le_iff₀ h13]
  have hkey : (1 - η ^ 2 / 4) * (1 - η) ^ 3 - (1 - 3 * η + 3 * η ^ 2 - η ^ 2 / 2) =
      η ^ 2 * ((1 / 4 - η) + η * (3 / 4 - 3 * η / 4 + η ^ 2 / 4)) := by ring
  have hterm1 : 0 ≤ 1 / 4 - η := by linarith
  have hterm2 : 0 ≤ 3 / 4 - 3 * η / 4 + η ^ 2 / 4 := by nlinarith
  have hnonneg : 0 ≤ η ^ 2 * ((1 / 4 - η) + η * (3 / 4 - 3 * η / 4 + η ^ 2 / 4)) := by positivity
  linarith

/-- Pointwise `L^∞` `(BH)` caps every `L^p` sifting moment (`p ≥ 1`): if `0 ≤ g x ≤ H` on `s`,
    then `∑ x ∈ s, (g x) ^ p ≤ H ^ (p - 1) * ∑ x ∈ s, g x`. -/
theorem lp_sum_le_of_pointwise_bh {ι : Type*} (s : Finset ι) (g : ι → ℝ) {H : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hg0 : ∀ x ∈ s, 0 ≤ g x) (hgH : ∀ x ∈ s, g x ≤ H) :
    ∑ x ∈ s, (g x) ^ p ≤ H ^ (p - 1) * ∑ x ∈ s, g x := by
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
  conv_lhs => rw [hp_eq, pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg0 x hx) (hgH x hx) (p - 1)) (hg0 x hx)

end Erdos142Lean.KelleyMeka.BHConcentration
