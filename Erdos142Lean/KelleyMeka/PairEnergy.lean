/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.ThresholdStep

/-!
# What `ThresholdPairs` really asks for; an energy criterion (`docs/BIGJUMP_GENERAL.md` §68)

* `card_pairs_singleton`: with `E = {y}` the pair count is `#{a ∈ A : y − a ∈ P}`.
* `PaidTranslateAt` and `thresholdPairsAt_iff_paidTranslateAt`: **`ThresholdPairsAt` is
  equivalent to a density increment `(1+g)α_B` of `A` on one translate of the constant-shrink
  Bohr set `P`.** The set `E` adds no generality (take `E` a singleton). This corrects the reading
  of §67 in which `ThresholdPairs` looked weaker than a paid Bohr step.
* `exists_ge_sum_sq_div_sum`: for `f ≥ 0`, some value is `≥ Σf²/Σf`.
* `sum_card_translate`: `Σ_y #{a ∈ A : y − a ∈ P} = |A||P|`.
* `exists_translate_ge_of_energy`: if the collision count
  `Σ_y #{a ∈ A : y − a ∈ P}² ≥ (1+g) α_B |A| |P|²`, some translate has density `≥ (1+g)α_B`.
* `EnergyStepAt`, `paidTranslateAt_of_energyStepAt`, `widthStepAt_of_energyStepAt`: an
  energy (collision) lower bound at constant shrink gives the paid width step.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

/-- With `E = {y}` the pair count is the number of `a ∈ A` with `y − a ∈ P`. -/
theorem card_pairs_singleton {G : Type*} [AddCommGroup G] [DecidableEq G] (A P : Finset G)
    (y : G) : ((A ×ˢ P).filter fun q => q.1 + q.2 ∈ ({y} : Finset G)).card =
      (A.filter fun a => y - a ∈ P).card := by
  refine card_bij (fun q _ => q.1) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_product, mem_singleton] at hq ⊢
    refine ⟨hq.1.1, ?_⟩
    rw [← hq.2]; simpa using hq.1.2
  · intro q hq q' hq' h
    simp only [mem_filter, mem_product, mem_singleton] at hq hq'
    ext
    · exact h
    · have : q.2 = q'.2 := by
        have e1 := hq.2; have e2 := hq'.2; rw [h] at e1
        exact add_left_cancel (e1.trans e2.symm)
      exact this
  · intro a ha
    simp only [mem_filter] at ha
    exact ⟨(a, y - a), by simp [ha.1, ha.2], rfl⟩

/-- `Σ_y #{a ∈ A : y − a ∈ P} = |A| |P|`. -/
theorem sum_card_translate {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A P : Finset G) : ∑ y, (A.filter fun a => y - a ∈ P).card = A.card * P.card := by
  have h : ∀ y, (A.filter fun a => y - a ∈ P).card = ∑ a ∈ A, if y - a ∈ P then 1 else 0 :=
    fun y => by rw [card_eq_sum_ones, sum_filter]
  simp_rw [h]
  rw [sum_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones]
  refine card_bij (fun y _ => y - a) ?_ ?_ ?_
  · intro y hy; exact (mem_filter.mp hy).2
  · intro y _ y' _ h; simpa using h
  · intro p hp; exact ⟨p + a, by simp [hp], by abel⟩

/-- For `f ≥ 0` with positive sum, some value is at least `Σ f² / Σ f`. -/
theorem exists_ge_sum_sq_div_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hpos : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, (∑ i ∈ s, f i ^ 2) / ∑ i ∈ s, f i ≤ f i := by
  by_contra h
  push Not at h
  have hlt : ∑ i ∈ s, f i ^ 2 < ∑ i ∈ s, f i * ((∑ i ∈ s, f i ^ 2) / ∑ i ∈ s, f i) := by
    have hne : s.Nonempty := by
      by_contra hs; rw [not_nonempty_iff_eq_empty] at hs; simp [hs] at hpos
    obtain ⟨j, hj, hfj⟩ : ∃ j ∈ s, 0 < f j := by
      by_contra hc; push Not at hc
      have : ∑ i ∈ s, f i ≤ 0 := sum_nonpos fun i hi => hc i hi
      linarith
    refine sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩
    · rw [sq]; exact mul_le_mul_of_nonneg_left (h i hi).le (hf i hi)
    · rw [sq]; exact mul_lt_mul_of_pos_left (h j hj) hfj
  rw [← sum_mul, mul_div_cancel₀ _ hpos.ne'] at hlt
  exact lt_irrefl _ hlt

/-- **Energy criterion.** If `Σ_y #{a ∈ A : y − a ∈ P}² ≥ c |A| |P|²` with `|A|,|P| > 0`, some
translate `y − P` contains `≥ c |P|` elements of `A`. -/
theorem exists_translate_ge_of_energy {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A P : Finset G) (hA : A.Nonempty) (hP : P.Nonempty) {c : ℝ}
    (hE : c * A.card * (P.card : ℝ) ^ 2 ≤ ∑ y, ((A.filter fun a => y - a ∈ P).card : ℝ) ^ 2) :
    ∃ y, c * P.card ≤ ((A.filter fun a => y - a ∈ P).card : ℝ) := by
  have hsum : ∑ y, ((A.filter fun a => y - a ∈ P).card : ℝ) = A.card * P.card := by
    exact_mod_cast sum_card_translate A P
  have hAP : (0 : ℝ) < A.card * P.card := by
    have := hA.card_pos; have := hP.card_pos; positivity
  obtain ⟨y, -, hy⟩ := exists_ge_sum_sq_div_sum univ
    (fun y => ((A.filter fun a => y - a ∈ P).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (by rw [hsum]; exact hAP)
  refine ⟨y, le_trans ?_ hy⟩
  rw [hsum, le_div_iff₀ hAP]
  nlinarith

section Translate

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

open Classical in
/-- **A paid translate increment**: `≤ M` new frequencies, widths `≥ δ_min`, constant shrink
`θ ≥ λ₀`, and a translate `y − P` of `P = B_{Γ∪Λ}(θρ ∧ δ)` on which `A` has relative density
`≥ (1+g) α_B`. -/
def PaidTranslateAt (G : Type*) [AddCommGroup G] [Fintype G] (α g lam₀ M δmin D T : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ) (y : G),
      Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧ (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ lam₀ ≤ θ ∧
      0 < θ ∧ θ ≤ 1 ∧
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) * (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card ≤
        ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ)

open Classical in
/-- **`ThresholdPairsAt ⟺ PaidTranslateAt`.** -/
theorem thresholdPairsAt_iff_paidTranslateAt {α g lam₀ M δmin D T : ℝ} :
    ThresholdPairsAt G α g lam₀ M δmin D T ↔ PaidTranslateAt G α g lam₀ M δmin D T := by
  constructor
  · intro H Γ ρ A x hρ hA hfree hd hΓ hT
    obtain ⟨Λ, δ, θ, E, h1, h2, h3, hlam, hθ0, hθ1, hE, hpairs⟩ :=
      H Γ ρ A x hρ hA hfree hd hΓ hT
    obtain ⟨y, -, hy⟩ := exists_translate_ge_of_pairs A _ E hE hpairs
    have hEpos : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
    refine ⟨Λ, δ, θ, y, h1, h2, h3, hlam, hθ0, hθ1, ?_⟩
    have key : (E.card : ℝ) * ((1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) *
        (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card) ≤ (E.card : ℝ) *
        ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ) := by
      linarith [hy]
    exact le_of_mul_le_mul_left key hEpos
  · intro H Γ ρ A x hρ hA hfree hd hΓ hT
    obtain ⟨Λ, δ, θ, y, h1, h2, h3, hlam, hθ0, hθ1, hy⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
    refine ⟨Λ, δ, θ, {y}, h1, h2, h3, hlam, hθ0, hθ1, singleton_nonempty y, ?_⟩
    rw [card_pairs_singleton, card_singleton, Nat.cast_one, mul_one]
    exact hy

open Classical in
/-- **Energy (collision) step**: constant shrink and a collision count
`Σ_y #{a ∈ A : y − a ∈ P}² ≥ (1+g) α_B |A| |P|²`. -/
def EnergyStepAt (G : Type*) [AddCommGroup G] [Fintype G] (α g lam₀ M δmin D T : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ),
      Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧ (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ lam₀ ≤ θ ∧
      0 < θ ∧ θ ≤ 1 ∧ A.Nonempty ∧
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) * A.card *
          ((bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ) ^ 2 ≤
        ∑ y, ((A.filter fun a => y - a ∈ bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card : ℝ) ^ 2

open Classical in
/-- `EnergyStepAt ⟹ PaidTranslateAt` (needs `δ_min ≥ 0` so that `P ∋ 0`). -/
theorem paidTranslateAt_of_energyStepAt {α g lam₀ M δmin D T : ℝ} (hδ : 0 ≤ δmin)
    (H : EnergyStepAt G α g lam₀ M δmin D T) : PaidTranslateAt G α g lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, h1, h2, h3, hlam, hθ0, hθ1, hAne, hE⟩ := H Γ ρ A x hρ hA hfree hd hΓ hT
  have hP : (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).Nonempty := by
    refine ⟨0, zero_mem_bohrW fun γ hγ => ?_⟩
    unfold widthsW
    split_ifs with h
    · exact mul_nonneg hθ0.le (hρ γ h).1.le
    · rcases mem_union.mp hγ with h' | h'
      · exact absurd h' h
      · exact hδ.trans (h3 γ h').1
  obtain ⟨y, hy⟩ := exists_translate_ge_of_energy A _ hAne hP hE
  exact ⟨Λ, δ, θ, y, h1, h2, h3, hlam, hθ0, hθ1, hy⟩

/-- `EnergyStepAt ⟹ WidthStepAt` (paid, any `C₀ ≥ 0`). -/
theorem widthStepAt_of_energyStepAt {α g C₀ lam₀ M δmin D T : ℝ} (hg : 0 ≤ g) (hC₀ : 0 ≤ C₀)
    (hδ : 0 ≤ δmin) (H : EnergyStepAt G α g lam₀ M δmin D T) :
    WidthStepAt G α g C₀ lam₀ M δmin D T :=
  widthStepAt_of_thresholdPairsAt hg hC₀ hδ
    (thresholdPairsAt_iff_paidTranslateAt.mpr (paidTranslateAt_of_energyStepAt hδ H))

end Translate

end Erdos142Lean.KelleyMeka
