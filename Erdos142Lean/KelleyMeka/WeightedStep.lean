/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.EnergyCriteria

/-!
# Weighted (smoothed-Bohr) paid steps and their bridge into the width ledger
(`docs/BIGJUMP_GENERAL.md` §70)

A *smoothed Bohr weight* here is a finite nonnegative mixture `w = Σ_k c_k 1_{P_k}` of ledger
Bohr sets `P_k = B_{Γ∪Λ}(θ_k ρ ∧ δ_k)`, all with constant shrink `θ_k ≥ λ₀`. Examples are
Bourgain/Sanders-type averages of dilates and, by the layer-cake formula, any weight that is a
decreasing function of `max(‖γx‖/width_γ)`. Product weights `∏ K(λ_i x)` and Gaussian weights
`exp(−Σ‖λ_i x‖²/ρ²)` are *not* of this form: their level sets are not boxes (§70).

* `sum_sq_weighted_eq`: weighted energy expansion,
  `Σ_y (Σ_{a∈A} w(y − a))² = Σ_{a,a'∈A} Σ_z w(z) w(z + (a − a'))`, for any `w : G → ℝ`.
* `sum_mixture_translate`, `sum_mixture_mass`: for `w = Σ_k c_k 1_{P_k}` the weighted count
  and the mass split over the mixture.
* `exists_of_weighted_sum_le`: a weighted average inequality has a witness with `c_k > 0`.
* `WeightedPaidTranslateAt`, `paidTranslateAt_of_weightedPaidTranslateAt`,
  `weightedPaidTranslateAt_of_paidTranslateAt`: the weighted paid step is **equivalent** to the
  paid step.
* `WeightedLocalEnergyStepAt ⟹ WeightedPaidTranslateAt` (localised weighted energy).
* `widthStepAt_of_weightedPaidTranslateAt`, `WeightedPaidTranslate`,
  `widthKMStep_of_weightedPaidTranslate`, `rothNumberNat_le_of_weightedPaidTranslate`: the bridge
  into the width ledger and the `log log`-free `1/6` bound.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

/-- **Weighted energy expansion.** -/
theorem sum_sq_weighted_eq {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G)
    (w : G → ℝ) :
    ∑ y, (∑ a ∈ A, w (y - a)) ^ 2 = ∑ a ∈ A, ∑ a' ∈ A, ∑ z, w z * w (z + (a - a')) := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  refine (Fintype.sum_equiv (Equiv.addRight a) _ _ fun z => ?_).symm
  have h1 : z + a - a = z := by abel
  have h2 : z + a - a' = z + (a - a') := by abel
  simp only [Equiv.coe_addRight, h1, h2]

/-- For `w = Σ_k c_k 1_{P_k}`: `Σ_{a∈A} w(y − a) = Σ_k c_k #{a ∈ A : y − a ∈ P_k}`. -/
theorem sum_mixture_translate {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (P : ι → Finset G) (A : Finset G) (y : G) :
    ∑ a ∈ A, ∑ k ∈ s, c k * (if y - a ∈ P k then 1 else 0) =
      ∑ k ∈ s, c k * ((A.filter fun a => y - a ∈ P k).card : ℝ) := by
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  simp

/-- For `w = Σ_k c_k 1_{P_k}`: `Σ_x w(x) = Σ_k c_k |P_k|`. -/
theorem sum_mixture_mass {G : Type*} [Fintype G] [DecidableEq G] {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (P : ι → Finset G) :
    ∑ x, ∑ k ∈ s, c k * (if x ∈ P k then 1 else 0) = ∑ k ∈ s, c k * ((P k).card : ℝ) := by
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_filter]
  simp

/-- **Weighted averaging.** If `c ≥ 0`, `0 < Σ c m` and `K Σ c m ≤ Σ c n`, then some `k` has
`c k > 0` and `K m k ≤ n k`. -/
theorem exists_of_weighted_sum_le {ι : Type*} (s : Finset ι) (c m n : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) {K : ℝ} (hpos : 0 < ∑ i ∈ s, c i * m i)
    (h : K * ∑ i ∈ s, c i * m i ≤ ∑ i ∈ s, c i * n i) : ∃ i ∈ s, 0 < c i ∧ K * m i ≤ n i := by
  by_contra hn
  push Not at hn
  obtain ⟨j, hj, hjpos⟩ : ∃ j ∈ s, 0 < c j * m j := by
    by_contra hc'
    push Not at hc'
    have : ∑ i ∈ s, c i * m i ≤ 0 := sum_nonpos hc'
    linarith
  have hcj : 0 < c j := by
    rcases (hc j hj).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', zero_mul] at hjpos; exact absurd hjpos (lt_irrefl 0)
  have hlt : ∑ i ∈ s, c i * n i < ∑ i ∈ s, c i * (K * m i) := by
    refine sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩
    · rcases (hc i hi).lt_or_eq with h' | h'
      · exact mul_le_mul_of_nonneg_left (hn i hi h').le (hc i hi)
      · rw [← h', zero_mul, zero_mul]
    · exact mul_lt_mul_of_pos_left (hn j hj hcj) hcj
  have : ∑ i ∈ s, c i * (K * m i) = K * ∑ i ∈ s, c i * m i := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
  linarith

section Steps

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

open Classical in
/-- **Weighted paid translate step.** A mixture `w = Σ_i c_i 1_{P_i}` of constant-shrink ledger
Bohr sets `P_i = B_{Γ∪Λ}(θ_i ρ ∧ δ_i)` and a translate `y` with
`Σ_{a∈A} w(y − a) ≥ (1+g) α_B Σ_x w(x)`. -/
def WeightedPaidTranslateAt (G : Type*) [AddCommGroup G] [Fintype G]
    (α g lam₀ M δmin D T : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (Λ : Finset (AddChar G ℂ)) (n : ℕ) (F : Fin n → (AddChar G ℂ → ℝ) × ℝ × ℝ) (y : G),
      Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧
      (∀ i, (∀ χ ∈ Λ, δmin ≤ (F i).1 χ ∧ (F i).1 χ ≤ 1) ∧ lam₀ ≤ (F i).2.1 ∧
        0 < (F i).2.1 ∧ (F i).2.1 ≤ 1 ∧ 0 ≤ (F i).2.2) ∧
      0 < ∑ i, (F i).2.2 * ((bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ) ∧
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) *
          ∑ i, (F i).2.2 * ((bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ) ≤
        ∑ i, (F i).2.2 *
          ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ)

open Classical in
/-- `WeightedPaidTranslateAt ⟹ PaidTranslateAt`: one member of the mixture already pays. -/
theorem paidTranslateAt_of_weightedPaidTranslateAt {α g lam₀ M δmin D T : ℝ}
    (H : WeightedPaidTranslateAt G α g lam₀ M δmin D T) :
    PaidTranslateAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, n, F, y, h1, h2, hF, hpos, hw⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨i, -, -, hi⟩ := exists_of_weighted_sum_le univ (fun i => (F i).2.2)
    (fun i => ((bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ))
    (fun i => ((A.filter fun a =>
      y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ))
    (fun i _ => (hF i).2.2.2.2) hpos hw
  obtain ⟨h3, hlam, hθ0, hθ1, -⟩ := hF i
  exact ⟨Λ, (F i).1, (F i).2.1, y, h1, h2, h3, hlam, hθ0, hθ1, hi⟩

open Classical in
/-- `PaidTranslateAt ⟹ WeightedPaidTranslateAt` (one-term mixture), for `δ_min ≥ 0`. -/
theorem weightedPaidTranslateAt_of_paidTranslateAt {α g lam₀ M δmin D T : ℝ} (hδ : 0 ≤ δmin)
    (H : PaidTranslateAt G α g lam₀ M δmin D T) :
    WeightedPaidTranslateAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, y, h1, h2, h3, hlam, hθ0, hθ1, hy⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  have hP : (0 : ℝ) < (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card := by
    exact_mod_cast (nonempty_bohrW_widthsW hρ hδ h3 hθ0 (Λ := Λ)).card_pos
  refine ⟨Λ, 1, fun _ => (δ, θ, 1), y, h1, h2,
    fun _ => ⟨h3, hlam, hθ0, hθ1, zero_le_one⟩, ?_, ?_⟩
  · simpa using hP
  · simpa using hy

open Classical in
/-- **Localised weighted energy step**: a mixture as above and a set `Y` of centres with
`(1+g) α_B (Σ_x w) Σ_{y∈Y} c_w(y) ≤ Σ_{y∈Y} c_w(y)²`, where `c_w(y) = Σ_{a∈A} w(y − a)`. -/
def WeightedLocalEnergyStepAt (G : Type*) [AddCommGroup G] [Fintype G]
    (α g lam₀ M δmin D T : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (Λ : Finset (AddChar G ℂ)) (n : ℕ) (F : Fin n → (AddChar G ℂ → ℝ) × ℝ × ℝ)
      (Y : Finset G),
      Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧
      (∀ i, (∀ χ ∈ Λ, δmin ≤ (F i).1 χ ∧ (F i).1 χ ≤ 1) ∧ lam₀ ≤ (F i).2.1 ∧
        0 < (F i).2.1 ∧ (F i).2.1 ≤ 1 ∧ 0 ≤ (F i).2.2) ∧
      0 < ∑ i, (F i).2.2 * ((bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ) ∧
      0 < ∑ y ∈ Y, ∑ i, (F i).2.2 *
          ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ) ∧
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) *
          (∑ i, (F i).2.2 * ((bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ)) *
          ∑ y ∈ Y, ∑ i, (F i).2.2 *
            ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ) ≤
        ∑ y ∈ Y, (∑ i, (F i).2.2 *
          ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ)) ^ 2

open Classical in
/-- `WeightedLocalEnergyStepAt ⟹ WeightedPaidTranslateAt`. -/
theorem weightedPaidTranslateAt_of_weightedLocalEnergyStepAt {α g lam₀ M δmin D T : ℝ}
    (H : WeightedLocalEnergyStepAt G α g lam₀ M δmin D T) :
    WeightedPaidTranslateAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, n, F, Y, h1, h2, hF, hmass, hpos, hE⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  have hnn : ∀ y ∈ Y, 0 ≤ ∑ i, (F i).2.2 *
      ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ (F i).1 (F i).2.1)).card : ℝ) :=
    fun y _ => sum_nonneg fun i _ => mul_nonneg (hF i).2.2.2.2 (Nat.cast_nonneg _)
  obtain ⟨y, -, hy⟩ := exists_ge_of_local_energy Y _ hnn hpos hE
  exact ⟨Λ, n, F, y, h1, h2, hF, hmass, by linarith⟩

/-- **Bridge:** `WeightedPaidTranslateAt ⟹ WidthStepAt` (paid, any `C₀ ≥ 0`). -/
theorem widthStepAt_of_weightedPaidTranslateAt {α g C₀ lam₀ M δmin D T : ℝ} (hg : 0 ≤ g)
    (hC₀ : 0 ≤ C₀) (hδ : 0 ≤ δmin) (H : WeightedPaidTranslateAt G α g lam₀ M δmin D T) :
    WidthStepAt G α g C₀ lam₀ M δmin D T :=
  widthStepAt_of_thresholdPairsAt hg hC₀ hδ
    (thresholdPairsAt_iff_paidTranslateAt.mpr (paidTranslateAt_of_weightedPaidTranslateAt H))

end Steps

/-- **Global weighted paid step**, with the parameters of `WidthKMStep`. -/
def WeightedPaidTranslate (g lam₀ M₀ X₀ : ℝ) : Prop :=
  ∀ N ℓ : ℕ, WeightedPaidTranslateAt (ZMod (2 * N + 1)) ((1 / 2 : ℝ) ^ ℓ) g lam₀
    (M₀ * ((ℓ : ℝ) + 1) ^ 4) (1 / (X₀ * ((ℓ : ℝ) + 1) ^ 4))
    (M₀ * ((ℓ : ℝ) + 1) ^ 4 * (1 + ((ℓ : ℝ) + 1) / log (1 + g))) (exp (4 * ((ℓ : ℝ) + 1)))

/-- `WeightedPaidTranslate ⟹ WidthKMStep`. -/
theorem widthKMStep_of_weightedPaidTranslate {g C₀ lam₀ M₀ X₀ : ℝ} (hg : 0 ≤ g) (hC₀ : 0 ≤ C₀)
    (hX₀ : 0 ≤ X₀) (H : WeightedPaidTranslate g lam₀ M₀ X₀) : WidthKMStep g C₀ lam₀ M₀ X₀ :=
  fun N ℓ => widthStepAt_of_weightedPaidTranslateAt hg hC₀ (by positivity) (H N ℓ)

/-- **`WeightedPaidTranslate ⟹ r₃(N) ≤ 12N exp(-log 2 (log N/(K+4))^{1/6})`**, no `log log`. -/
theorem rothNumberNat_le_of_weightedPaidTranslate {g C₀ lam₀ M₀ X₀ : ℝ} (hg : 0 < g)
    (hlam : 0 < lam₀) (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hX₀ : 1 ≤ X₀)
    (H : WeightedPaidTranslate g lam₀ M₀ X₀) (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N *
      exp (-(log 2 * (log N / (widthK g C₀ lam₀ M₀ X₀ + 4)) ^ (1 / 6 : ℝ))) :=
  rothNumberNat_le_of_widthKMStep hg hlam hlam1 hC₀ hM₀ hX₀
    (widthKMStep_of_weightedPaidTranslate hg.le hC₀ (by linarith) H) N hN

end Erdos142Lean.KelleyMeka
