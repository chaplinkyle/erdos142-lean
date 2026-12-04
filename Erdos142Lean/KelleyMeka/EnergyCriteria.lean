/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.PairEnergy

/-!
# Three sufficient conditions for `EnergyStepAt` (`docs/BIGJUMP_GENERAL.md` §69)

None of these uses almost-periodicity.

* `sum_sq_card_translate_eq`: **the collision count is a self-correlation of `A` weighted by
  the overlap function of `P`:**
  `Σ_y #{a ∈ A : y − a ∈ P}² = Σ_{a, a' ∈ A} #{p ∈ P : p + (a − a') ∈ P}`.
* `sq_card_mul_le_card_sumset_mul_energy`, `energy_ge_of_small_sumset`: Cauchy–Schwarz on the
  support `A + P` gives `(|A||P|)² ≤ |A + P| · Σ_y #{…}²`. Hence **a small sumset**
  `(1+g)|A + P| ≤ |B|` already gives the collision bound.
* `SumsetStepAt`, `energyStepAt_of_sumsetStepAt`, `widthStepAt_of_sumsetStepAt`: the covering
  form of the paid step.
* `AvgEnergyStepAt`, `energyStepAt_of_avgEnergyStepAt`: **random / averaged choice of `P`.**
  If the collision inequality holds on average over a finite nonempty family of admissible
  `(Λ, δ, θ)`, it holds for one member (first-moment method). This is the reduction used by the
  "random `P` from the spectrum" angle.
* `exists_ge_of_local_energy`, `LocalEnergyStepAt`, `paidTranslateAt_of_localEnergyStepAt`,
  `localEnergyStepAt_of_paidTranslateAt`: the **localised** energy criterion (sum over a chosen
  set `Y` of centres) is *equivalent* to the paid translate step. The global criteria above sum
  over every `y`, including boundary translates. For `A` uniform on a box-like `B` of rank `d`
  their baseline ratio is `(1 − θ/3)^d`, so at constant `θ` and large `d` they are exponentially
  stronger than the paid step (§69 correction to §68).
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr
open scoped Pointwise

/-- **Energy expansion.** The collision count equals
`Σ_{a,a' ∈ A} #{p ∈ P : p + (a − a') ∈ P}`. -/
theorem sum_sq_card_translate_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A P : Finset G) :
    ∑ y, (A.filter fun a => y - a ∈ P).card ^ 2 =
      ∑ a ∈ A, ∑ a' ∈ A, (P.filter fun p => p + (a - a') ∈ P).card := by
  have h1 : ∀ y, (A.filter fun a => y - a ∈ P).card ^ 2 =
      ∑ a ∈ A, ∑ a' ∈ A, if y - a ∈ P ∧ y - a' ∈ P then 1 else 0 := by
    intro y
    rw [card_eq_sum_ones, sum_filter, sq, sum_mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
    by_cases ha : y - a ∈ P <;> by_cases ha' : y - a' ∈ P <;> simp [ha, ha']
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones]
  refine card_bij (fun y _ => y - a) ?_ ?_ ?_
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    refine mem_filter.mpr ⟨hy.1, ?_⟩
    have : y - a + (a - a') = y - a' := by abel
    rw [this]; exact hy.2
  · intro y _ y' _ h; simpa using h
  · intro p hp
    simp only [mem_filter] at hp
    refine ⟨p + a, ?_, by abel⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨by simpa using hp.1, ?_⟩
    have : p + a - a' = p + (a - a') := by abel
    rw [this]; exact hp.2

/-- Points `y` with `#{a ∈ A : y − a ∈ P} ≠ 0` lie in `A + P`. -/
theorem mem_add_of_card_ne_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (A P : Finset G)
    {y : G} (hy : (A.filter fun a => y - a ∈ P).card ≠ 0) : y ∈ A + P := by
  obtain ⟨a, ha⟩ := card_ne_zero.mp hy
  simp only [mem_filter] at ha
  exact mem_add.mpr ⟨a, ha.1, y - a, ha.2, by abel⟩

/-- **Cauchy–Schwarz on the support:** `(|A||P|)² ≤ |A + P| · Σ_y #{a ∈ A : y − a ∈ P}²`. -/
theorem sq_card_mul_le_card_sumset_mul_energy {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A P : Finset G) :
    ((A.card : ℝ) * P.card) ^ 2 ≤
      ((A + P).card : ℝ) * ∑ y, ((A.filter fun a => y - a ∈ P).card : ℝ) ^ 2 := by
  set f : G → ℝ := fun y => ((A.filter fun a => y - a ∈ P).card : ℝ) with hf
  have hzero : ∀ y ∈ (univ : Finset G), y ∉ A + P → f y = 0 := by
    intro y _ hy
    by_contra h
    exact hy (mem_add_of_card_ne_zero A P (by simp only [hf] at h; exact_mod_cast h))
  have hsub : A + P ⊆ univ := subset_univ _
  have hsum : ∑ y, f y = A.card * P.card := by
    simp only [hf]; exact_mod_cast sum_card_translate A P
  have hs1 : ∑ y ∈ A + P, f y = ∑ y, f y := sum_subset hsub hzero
  have hs2 : ∑ y ∈ A + P, f y ^ 2 = ∑ y, f y ^ 2 :=
    sum_subset hsub fun y hy hy' => by rw [hzero y hy hy']; ring
  rw [← hsum, ← hs1, ← hs2]
  exact sq_sum_le_card_mul_sum_sq

/-- **Small-sumset criterion.** If `A, P` are nonempty, `B > 0` and `(1+g)|A + P| ≤ B`, then
`(1+g)(|A|/B)|A||P|² ≤ Σ_y #{a ∈ A : y − a ∈ P}²`. -/
theorem energy_ge_of_small_sumset {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A P : Finset G) (hA : A.Nonempty) (hP : P.Nonempty) {g B : ℝ} (hg : -1 < g) (hB : 0 < B)
    (hsmall : (1 + g) * ((A + P).card : ℝ) ≤ B) :
    (1 + g) * ((A.card : ℝ) / B) * A.card * (P.card : ℝ) ^ 2 ≤
      ∑ y, ((A.filter fun a => y - a ∈ P).card : ℝ) ^ 2 := by
  have hS : (0 : ℝ) < (A + P).card := by exact_mod_cast (hA.add hP).card_pos
  have hCS := sq_card_mul_le_card_sumset_mul_energy A P
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hPc : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
  have h1g : 0 < 1 + g := by linarith
  set E := ∑ y, ((A.filter fun a => y - a ∈ P).card : ℝ) ^ 2
  have key : (1 + g) * ((A.card : ℝ) / B) * A.card * (P.card : ℝ) ^ 2 =
      ((A.card : ℝ) * P.card) ^ 2 * ((1 + g) / B) := by field_simp
  rw [key]
  have hle : (1 + g) / B ≤ 1 / ((A + P).card : ℝ) := by
    rw [div_le_div_iff₀ hB hS]; linarith
  calc ((A.card : ℝ) * P.card) ^ 2 * ((1 + g) / B)
      ≤ ((A.card : ℝ) * P.card) ^ 2 * (1 / ((A + P).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ ≤ E := by rw [mul_one_div, div_le_iff₀ hS]; linarith

section Steps

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

open Classical in
/-- **Covering form of the paid step**: constant shrink and `(1+g)|A + P| ≤ |B|`. -/
def SumsetStepAt (G : Type*) [AddCommGroup G] [Fintype G] (α g lam₀ M δmin D T : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ),
      Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧ (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ lam₀ ≤ θ ∧
      0 < θ ∧ θ ≤ 1 ∧ A.Nonempty ∧
      (1 + g) * ((A + bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ) ≤ (bohrW Γ ρ).card

open Classical in
/-- The ledger's constant-shrink Bohr set contains `0`, so it is nonempty. -/
theorem nonempty_bohrW_widthsW {Γ Λ : Finset (AddChar G ℂ)} {ρ δ : AddChar G ℂ → ℝ} {θ δmin : ℝ}
    (hρ : ∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) (hδ : 0 ≤ δmin) (h3 : ∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1)
    (hθ0 : 0 < θ) : (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).Nonempty := by
  refine ⟨0, zero_mem_bohrW fun γ hγ => ?_⟩
  unfold widthsW
  split_ifs with h
  · exact mul_nonneg hθ0.le (hρ γ h).1.le
  · rcases mem_union.mp hγ with h' | h'
    · exact absurd h' h
    · exact hδ.trans (h3 γ h').1

open Classical in
/-- `SumsetStepAt ⟹ EnergyStepAt` (for `g > −1`, `δ_min ≥ 0`). -/
theorem energyStepAt_of_sumsetStepAt {α g lam₀ M δmin D T : ℝ} (hg : -1 < g) (hδ : 0 ≤ δmin)
    (H : SumsetStepAt G α g lam₀ M δmin D T) : EnergyStepAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, h1, h2, h3, hlam, hθ0, hθ1, hAne, hS⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  have hP := nonempty_bohrW_widthsW hρ hδ h3 hθ0 (Λ := Λ)
  have hB : (0 : ℝ) < (bohrW Γ ρ).card := by
    have : (0 : ℝ) < ((A + bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ) := by
      exact_mod_cast (hAne.add hP).card_pos
    nlinarith
  exact ⟨Λ, δ, θ, h1, h2, h3, hlam, hθ0, hθ1, hAne,
    energy_ge_of_small_sumset A _ hAne hP hg hB hS⟩

/-- `SumsetStepAt ⟹ WidthStepAt` (paid, any `C₀ ≥ 0`). -/
theorem widthStepAt_of_sumsetStepAt {α g C₀ lam₀ M δmin D T : ℝ} (hg : 0 ≤ g) (hC₀ : 0 ≤ C₀)
    (hδ : 0 ≤ δmin) (H : SumsetStepAt G α g lam₀ M δmin D T) :
    WidthStepAt G α g C₀ lam₀ M δmin D T :=
  widthStepAt_of_energyStepAt hg hC₀ hδ (energyStepAt_of_sumsetStepAt (by linarith) hδ H)

open Classical in
/-- **Averaged energy step** (first-moment form of a random choice of `P`): a finite nonempty
family `F : Fin n → (Λ, δ, θ)` of admissible choices on which the collision inequality holds
*on average*. -/
def AvgEnergyStepAt (G : Type*) [AddCommGroup G] [Fintype G] (α g lam₀ M δmin D T : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (n : ℕ) (F : Fin n → Finset (AddChar G ℂ) × (AddChar G ℂ → ℝ) × ℝ),
      0 < n ∧ A.Nonempty ∧
      (∀ i, Disjoint Γ (F i).1 ∧ ((F i).1.card : ℝ) ≤ M ∧
        (∀ χ ∈ (F i).1, δmin ≤ (F i).2.1 χ ∧ (F i).2.1 χ ≤ 1) ∧ lam₀ ≤ (F i).2.2 ∧
        0 < (F i).2.2 ∧ (F i).2.2 ≤ 1) ∧
      ∑ i, (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) * A.card *
          ((bohrW (Γ ∪ (F i).1) (widthsW Γ ρ (F i).2.1 (F i).2.2)).card : ℝ) ^ 2 ≤
        ∑ i, ∑ y, ((A.filter fun a =>
          y - a ∈ bohrW (Γ ∪ (F i).1) (widthsW Γ ρ (F i).2.1 (F i).2.2)).card : ℝ) ^ 2

open Classical in
/-- `AvgEnergyStepAt ⟹ EnergyStepAt`: some member of the family satisfies the inequality. -/
theorem energyStepAt_of_avgEnergyStepAt {α g lam₀ M δmin D T : ℝ}
    (H : AvgEnergyStepAt G α g lam₀ M δmin D T) : EnergyStepAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨n, F, hn, hAne, hF, hsum⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨i, -, hi⟩ := exists_le_of_sum_le hne hsum
  obtain ⟨h1, h2, h3, hlam, hθ0, hθ1⟩ := hF i
  exact ⟨(F i).1, (F i).2.1, (F i).2.2, h1, h2, h3, hlam, hθ0, hθ1, hAne, hi⟩

/-- `AvgEnergyStepAt ⟹ WidthStepAt` (paid, any `C₀ ≥ 0`). -/
theorem widthStepAt_of_avgEnergyStepAt {α g C₀ lam₀ M δmin D T : ℝ} (hg : 0 ≤ g) (hC₀ : 0 ≤ C₀)
    (hδ : 0 ≤ δmin) (H : AvgEnergyStepAt G α g lam₀ M δmin D T) :
    WidthStepAt G α g C₀ lam₀ M δmin D T :=
  widthStepAt_of_energyStepAt hg hC₀ hδ (energyStepAt_of_avgEnergyStepAt H)

/-- **Localised energy.** For `c ≥ 0` on a nonempty set `Y` of centres with `0 < Σ_Y c`, if
`K Σ_Y c ≤ Σ_Y c²` then some `y ∈ Y` has `c y ≥ K`. -/
theorem exists_ge_of_local_energy {ι : Type*} (Y : Finset ι) (c : ι → ℝ) (hc : ∀ y ∈ Y, 0 ≤ c y)
    (hpos : 0 < ∑ y ∈ Y, c y) {K : ℝ} (hK : K * ∑ y ∈ Y, c y ≤ ∑ y ∈ Y, c y ^ 2) :
    ∃ y ∈ Y, K ≤ c y := by
  obtain ⟨y, hy, hle⟩ := exists_ge_sum_sq_div_sum Y c hc hpos
  exact ⟨y, hy, le_trans ((le_div_iff₀ hpos).mpr hK) hle⟩

open Classical in
/-- **Localised energy step**: constant shrink, a set `Y` of centres with positive mass, and
`(1+g) α_B |P| Σ_{y∈Y} c(y) ≤ Σ_{y∈Y} c(y)²`, where `c(y) = #{a ∈ A : y − a ∈ P}`. Choosing `Y`
inside the interior of `B` removes the boundary loss `(1 − θ/3)^d` of the global criterion
(§69). -/
def LocalEnergyStepAt (G : Type*) [AddCommGroup G] [Fintype G] (α g lam₀ M δmin D T : ℝ) :
    Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ) (Y : Finset G),
      Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧ (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ lam₀ ≤ θ ∧
      0 < θ ∧ θ ≤ 1 ∧
      0 < ∑ y ∈ Y, ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ) ∧
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) * (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card *
          ∑ y ∈ Y, ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ) ≤
        ∑ y ∈ Y, ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ) ^ 2

open Classical in
/-- `LocalEnergyStepAt ⟹ PaidTranslateAt`. -/
theorem paidTranslateAt_of_localEnergyStepAt {α g lam₀ M δmin D T : ℝ}
    (H : LocalEnergyStepAt G α g lam₀ M δmin D T) : PaidTranslateAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, Y, h1, h2, h3, hlam, hθ0, hθ1, hpos, hE⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨y, -, hy⟩ := exists_ge_of_local_energy Y _ (fun _ _ => Nat.cast_nonneg _) hpos hE
  exact ⟨Λ, δ, θ, y, h1, h2, h3, hlam, hθ0, hθ1, hy⟩

open Classical in
/-- `PaidTranslateAt ⟹ LocalEnergyStepAt` when `α > 0` and `g > −1` (take `Y = {y}`). So the
localised energy step is *equivalent* to the paid translate step. -/
theorem localEnergyStepAt_of_paidTranslateAt {α g lam₀ M δmin D T : ℝ} (hα : 0 < α)
    (hg : -1 < g) (hδ : 0 ≤ δmin) (H : PaidTranslateAt G α g lam₀ M δmin D T) :
    LocalEnergyStepAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, y, h1, h2, h3, hlam, hθ0, hθ1, hy⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  have hB : (0 : ℝ) < (bohrW Γ ρ).card := by
    exact_mod_cast (bohrW_nonempty fun γ hγ => (hρ γ hγ).1.le).card_pos
  have hAc : (0 : ℝ) < A.card := by nlinarith
  have hP : (0 : ℝ) < (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card := by
    exact_mod_cast (nonempty_bohrW_widthsW hρ hδ h3 hθ0 (Λ := Λ)).card_pos
  set c := ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ)
  have hK : 0 < (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) *
      (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card := by
    have : 0 < 1 + g := by linarith
    positivity
  have hcpos : 0 < c := lt_of_lt_of_le hK hy
  refine ⟨Λ, δ, θ, {y}, h1, h2, h3, hlam, hθ0, hθ1, ?_, ?_⟩
  · rw [sum_singleton]; exact hcpos
  · rw [sum_singleton, sum_singleton, sq]
    exact mul_le_mul_of_nonneg_right hy hcpos.le

end Steps

end Erdos142Lean.KelleyMeka
