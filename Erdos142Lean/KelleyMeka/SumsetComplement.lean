/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.BHConcentration

/-!
# Sharp boundary theorem for 3AP-free sumset-avoiding density increments on `2K`

Formalizes Round 75's sharp boundary theorem (`docs/BIGJUMP_GENERAL.md` §135):
1. `threeAPFree_double_disjoint_offDiag_sum`: for any 3AP-free `A ⊆ G`, `2 • A` is strictly
   disjoint from the off-diagonal sumset `S_off = {x + z : x, z ∈ A, x ≠ z}`.
2. `card_double_inter_le_sdiff`: disjointness forces `|2 • (A ∩ W)| ≤ |T \ S|` whenever
   `2 • (A ∩ W) ⊆ T` and `Disjoint (2 • A) S`.
3. `density_increment_of_sumset_avoiding_in_twoK`: exact sumset-avoiding density increment on
   `T = 2K`: if `2A ⊆ T \ S` (`|2A| = |A|`, `S ⊆ T`, `|S| / |T| = ρ₂ < 1`), then
   `|A| / |T \ S| = (|A| / |T|) / (1 - ρ₂)`.
4. `bh_sumset_coverage_ge`: applies `BHConcentration.bh_forbids_small_difference_concentration`
   to `S_off = (A + A)_off` via `H_sum`, giving the `d = 0` bound
   `|S_off| / |K| ≥ (1 - 1/|A|) / H_sum`.
5. `twoK_slice_dilution_increment`: separates the `d = 0` global bound `(1 - 1/|A|) / H_sum` from
   the `d ≥ 1` slice fraction `ρ₂ = |(A + A) ∩ 2K| / |2K|` (`γ · |S_off| ≤ |S|` with `γ = 2⁻ᵈ`
   on `K + K = B_Γ(1/2)`), recording why the naive `2A ⊂ (K + K) \ (A + A)` increment is killed
   by `2⁻ᵈ` dilution for `d ≥ 1`.
6. `density_le_one_sub_coverage`: companion cap `A_W / W ≤ 1 - C / W` from `A_W ≤ W - C`.
-/

namespace Erdos142Lean.KelleyMeka.SumsetComplement

open Finset Real

/-- For any 3AP-free `A : Finset G` in an `AddCommGroup`, `2 • A = {y + y : y ∈ A}` is
    strictly disjoint from the off-diagonal sumset `{x + z : x ∈ A, z ∈ A, x ≠ z}`. -/
theorem threeAPFree_double_disjoint_offDiag_sum {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G)
    (h3ap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y → x = y) :
    Disjoint (A.image fun y => y + y) (A.offDiag.image fun p => p.1 + p.2) := by
  rw [disjoint_left]
  intro t ht1 ht2
  rcases mem_image.mp ht1 with ⟨y, hy, rfl⟩
  rcases mem_image.mp ht2 with ⟨⟨x, z⟩, hxz, heq⟩
  rcases mem_offDiag.mp hxz with ⟨hx, hz, hne⟩
  have hxy : x = y := h3ap x hx y hy z hz heq
  subst hxy
  have hzy : z = x := add_left_cancel heq
  exact hne hzy.symm

/-- Disjointness of `2 • A` from `S` bounds `|2 • (A ∩ W)| ≤ |T \ S|` whenever
    `2 • (A ∩ W) ⊆ T`. -/
theorem card_double_inter_le_sdiff {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A W T S : Finset G)
    (hdisj : Disjoint (A.image fun y => y + y) S)
    (hsub : (A ∩ W).image (fun y => y + y) ⊆ T) :
    ((A ∩ W).image fun y => y + y).card ≤ (T \ S).card := by
  refine card_le_card fun t ht => mem_sdiff.mpr ⟨hsub ht, ?_⟩
  have htA : t ∈ A.image fun y => y + y := by
    rcases mem_image.mp ht with ⟨y, hy, rfl⟩
    exact mem_image.mpr ⟨y, (mem_inter.mp hy).1, rfl⟩
  exact disjoint_left.mp hdisj htA

/-- **Exact sumset-avoiding density increment on `2K`.**
    If `S ⊆ T`, `|T| > 0`, and `ρ₂ = |S| / |T| < 1`, then for any `A` with `|2A| = |A|`
    avoiding `S` inside `T`, the density of `2A` inside `T \ S` is exactly
    `(|A| / |T|) / (1 - ρ₂)`. -/
theorem density_increment_of_sumset_avoiding_in_twoK {G : Type*} [DecidableEq G]
    (A T S : Finset G) {ρ₂ : ℝ}
    (hST : S ⊆ T) (hT : (0 : ℝ) < (T.card : ℝ))
    (hρ : ρ₂ = (S.card : ℝ) / (T.card : ℝ)) (hρ1 : ρ₂ < 1) :
    (A.card : ℝ) / ((T \ S).card : ℝ) = ((A.card : ℝ) / (T.card : ℝ)) / (1 - ρ₂) := by
  have hcard : ((T \ S).card : ℝ) = (T.card : ℝ) - (S.card : ℝ) := by
    rw [card_sdiff_of_subset hST, Nat.cast_sub (card_le_card hST)]
  have h1ρ : 1 - ρ₂ ≠ 0 := by linarith
  have hT0 : (T.card : ℝ) ≠ 0 := ne_of_gt hT
  have hdiff : (T.card : ℝ) - (S.card : ℝ) = (T.card : ℝ) * (1 - ρ₂) := by
    rw [hρ]
    field_simp [hT0]
  rw [hcard, hdiff]
  field_simp [hT0, h1ρ]

/-- Pointwise `L^∞` `(BH)` sumset coverage lower bound (`d = 0` global bound):
    applying `BHConcentration.bh_forbids_small_difference_concentration` to the off-diagonal
    sumset `S_off = (A + A)_off` via `H_sum` gives `|S_off| / |K| ≥ (1 - 1 / |A|) / H_sum`. -/
theorem bh_sumset_coverage_ge {ι : Type*} (S_off : Finset ι) (rep : ι → ℝ)
    {A K α H_sum : ℝ}
    (hA : 1 ≤ A) (hK : 0 < K) (hH : 0 < H_sum)
    (hα : A = α * K)
    (hsum : ∑ x ∈ S_off, rep x = A ^ 2 - A)
    (hbh : ∀ x ∈ S_off, rep x ≤ H_sum * α ^ 2 * K) :
    (1 - 1 / A) / H_sum ≤ (S_off.card : ℝ) / K := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have h := Erdos142Lean.KelleyMeka.BHConcentration.bh_forbids_small_difference_concentration
    S_off rep hA0 hK hH zero_le_one hα (by linarith) hA hsum hbh
  simpa using h

/-- **Sharp `d = 0` vs `d ≥ 1` slice boundary theorem.**
    Separates the `d = 0` global `(BH)` lower bound `(1 - 1/|A|) / H_sum` from the `d ≥ 1`
    slice fraction `ρ₂ = |(A + A) ∩ 2K| / |2K|`: if `2K` (`|2K| = K`) captures at least
    fraction `γ ≥ 0` of `S_off` (`γ · |S_off| ≤ |S|`), then `ρ₂ ≥ γ · (1 - 1/|A|) / H_sum`,
    giving density increment `≥ (|A| / K) / (1 - γ (1 - 1/|A|) / H_sum)`. For `d ≥ 1` on
    `K + K = B_Γ(1/2)`, `γ = 2⁻ᵈ`, killing the naive increment via `2⁻ᵈ` dilution. -/
theorem twoK_slice_dilution_increment {G ι : Type*} [DecidableEq G]
    (A T S : Finset G) (S_off : Finset ι) (rep : ι → ℝ)
    {K α H_sum γ ρ₂ : ℝ}
    (hST : S ⊆ T) (hTK : (T.card : ℝ) = K) (hK : 0 < K)
    (hA1 : (1 : ℝ) ≤ (A.card : ℝ)) (hH : 0 < H_sum) (hγ : 0 ≤ γ)
    (hα : (A.card : ℝ) = α * K)
    (hρ : ρ₂ = (S.card : ℝ) / K) (hρ1 : ρ₂ < 1)
    (hcap : γ * (S_off.card : ℝ) ≤ (S.card : ℝ))
    (hsum : ∑ x ∈ S_off, rep x = (A.card : ℝ) ^ 2 - (A.card : ℝ))
    (hbh : ∀ x ∈ S_off, rep x ≤ H_sum * α ^ 2 * K) :
    ((A.card : ℝ) / K) / (1 - γ * ((1 - 1 / (A.card : ℝ)) / H_sum)) ≤
      (A.card : ℝ) / ((T \ S).card : ℝ) := by
  have hT : (0 : ℝ) < (T.card : ℝ) := by linarith
  have hρ' : ρ₂ = (S.card : ℝ) / (T.card : ℝ) := by rwa [hTK]
  have heq := density_increment_of_sumset_avoiding_in_twoK A T S hST hT hρ' hρ1
  rw [heq, hTK]
  have hcov := bh_sumset_coverage_ge S_off rep hA1 hK hH hα hsum hbh
  have hθ : γ * ((1 - 1 / (A.card : ℝ)) / H_sum) ≤ ρ₂ := by
    rw [hρ]
    calc γ * ((1 - 1 / (A.card : ℝ)) / H_sum)
        ≤ γ * ((S_off.card : ℝ) / K) := mul_le_mul_of_nonneg_left hcov hγ
      _ = (γ * (S_off.card : ℝ)) / K := by ring
      _ ≤ (S.card : ℝ) / K := div_le_div_of_nonneg_right hcap (le_of_lt hK)
  have h1ρ : 0 < 1 - ρ₂ := by linarith
  have hAK_nn : 0 ≤ (A.card : ℝ) / K := div_nonneg (Nat.cast_nonneg _) (le_of_lt hK)
  exact div_le_div_of_nonneg_left hAK_nn h1ρ (by linarith)

/-- Density cap inside `W`: if `A_W ≤ W - C` with `0 < W`, then `A_W / W ≤ 1 - C / W`. -/
theorem density_le_one_sub_coverage {A_W W C : ℝ}
    (hW : 0 < W) (hle : A_W ≤ W - C) :
    A_W / W ≤ 1 - C / W := by
  rw [div_le_iff₀ hW]
  have : (1 - C / W) * W = W - C := by field_simp [ne_of_gt hW]
  linarith

/-- **Asymmetric `(BH)` sumset lower bound.**
    If `A' ⊆ A` has `|A'| = δ_narrow * |A|` (`|A| = α * K > 0`, `H_sum > 0`) and
    `S_asym = A + A'` satisfies `∑ s ∈ S_asym, r s = |A| * |A'|` with pointwise `(BH)`
    `∀ s ∈ S_asym, r s ≤ H_sum * α² * K`, then `δ_narrow / H_sum ≤ |S_asym| / K`. -/
theorem asymmetric_sumset_card_ge_of_bh {ι : Type*} (S_asym : Finset ι) (r : ι → ℝ)
    {A A' K α H_sum δ_narrow : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hH : 0 < H_sum)
    (hα : A = α * K) (hA' : A' = δ_narrow * A)
    (hsum : ∑ s ∈ S_asym, r s = A * A')
    (hbh : ∀ s ∈ S_asym, r s ≤ H_sum * α ^ 2 * K) :
    δ_narrow / H_sum ≤ (S_asym.card : ℝ) / K := by
  have hle : A * A' ≤ (S_asym.card : ℝ) * (H_sum * α ^ 2 * K) := by
    rw [← hsum]
    calc ∑ s ∈ S_asym, r s
        ≤ ∑ _s ∈ S_asym, (H_sum * α ^ 2 * K) := sum_le_sum fun s hs => hbh s hs
      _ = (S_asym.card : ℝ) * (H_sum * α ^ 2 * K) := by simp
  have hA2 : H_sum * α ^ 2 * K = H_sum * (A ^ 2 / K) := by
    rw [hα]
    field_simp [ne_of_gt hK]
  rw [hA2, hA'] at hle
  have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hA
  have hHA2 : 0 < H_sum * A ^ 2 := mul_pos hH hA2_pos
  have hdiv : (A * (δ_narrow * A)) / (H_sum * A ^ 2) ≤ (S_asym.card : ℝ) / K := by
    rw [div_le_div_iff₀ hHA2 hK]
    have hmul : (S_asym.card : ℝ) * (H_sum * (A ^ 2 / K)) * K =
        (S_asym.card : ℝ) * (H_sum * A ^ 2) := by
      field_simp [ne_of_gt hK]
    have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hK)
    linarith
  have hlhs : (A * (δ_narrow * A)) / (H_sum * A ^ 2) = δ_narrow / H_sum := by
    field_simp [ne_of_gt hA, ne_of_gt hH]
  rwa [hlhs] at hdiv

/-- **Partial `k`-coordinate narrowing cannot beat `2⁻ᵈ`.**
    If `k ≤ d` and `0 ≤ r ≤ 1/2` (`r = ε / d`), then `(1/2)^(d - k) * r^k ≤ (1/2)^d`. -/
theorem partial_narrowing_le_two_pow_neg_d {d k : ℕ} {r : ℝ}
    (hk : k ≤ d) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ (d - k) * r ^ k ≤ (1 / 2 : ℝ) ^ d := by
  calc (1 / 2 : ℝ) ^ (d - k) * r ^ k
      ≤ (1 / 2 : ℝ) ^ (d - k) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr k) (by positivity)
    _ = (1 / 2 : ℝ) ^ (d - k + k) := (pow_add (1 / 2 : ℝ) (d - k) k).symm
    _ = (1 / 2 : ℝ) ^ d := by rw [Nat.sub_add_cancel hk]

/-- **Strict partial `k`-coordinate narrowing loss.**
    If `1 ≤ k ≤ d` and `0 ≤ r < 1/2`, then `(1/2)^(d - k) * r^k < (1/2)^d`. -/
theorem partial_narrowing_lt_two_pow_neg_d {d k : ℕ} {r : ℝ}
    (hk1 : 1 ≤ k) (hk : k ≤ d) (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    (1 / 2 : ℝ) ^ (d - k) * r ^ k < (1 / 2 : ℝ) ^ d := by
  have hpow : r ^ k < (1 / 2 : ℝ) ^ k := pow_lt_pow_left₀ hr hr0 (Nat.one_le_iff_ne_zero.mp hk1)
  calc (1 / 2 : ℝ) ^ (d - k) * r ^ k
      < (1 / 2 : ℝ) ^ (d - k) * (1 / 2 : ℝ) ^ k :=
        mul_lt_mul_of_pos_left hpow (by positivity)
    _ = (1 / 2 : ℝ) ^ (d - k + k) := (pow_add (1 / 2 : ℝ) (d - k) k).symm
    _ = (1 / 2 : ℝ) ^ d := by rw [Nat.sub_add_cancel hk]

/-- **Asymmetric Bohr sumset dilution seal.**
    For any `k`-coordinate narrowing (`k ≤ d`, `0 ≤ ε / d ≤ 1/2`) with `H_sum > 0`,
    the combined partial-narrowing density factor `(1/2)^(d - k) * (ε / d)^k / H_sum`
    is at most `(1/2)^d / H_sum` (strictly worse than `2⁻ᵈ / H_sum` when `k ≥ 1`, `ε / d < 1/2`). -/
theorem asymmetric_bohr_sumset_dilution {d k : ℕ} {ε H_sum : ℝ}
    (hk : k ≤ d) (hH : 0 < H_sum) (hr0 : 0 ≤ ε / (d : ℝ)) (hr : ε / (d : ℝ) ≤ 1 / 2) :
    ((1 / 2 : ℝ) ^ (d - k) * (ε / (d : ℝ)) ^ k) / H_sum ≤ (1 / 2 : ℝ) ^ d / H_sum :=
  div_le_div_of_nonneg_right (partial_narrowing_le_two_pow_neg_d hk hr0 hr) (le_of_lt hH)

end Erdos142Lean.KelleyMeka.SumsetComplement
