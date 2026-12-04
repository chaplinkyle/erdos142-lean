/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.WidthLedger

/-!
# Splitting `WidthKMStep` (`docs/BIGJUMP_GENERAL.md` §66)

`WidthStepAt` (the named hypothesis of `WidthLedger.lean`) bundles two different things:

* (a) `KMStepPolyAt`: a Kelley–Meka step on width-vector Bohr sets whose shrink is only
  bounded below by a fixed `θ_KM` (in applications `θ_KM = (c₁/u)^{C₁}`, the `1/poly(ℒ)`
  shrink of Bloom 2016 §7 / Raghavan Thm 1.4), with no relation to the gain;
* (b) `PaidUpgradeAt`: whenever (a) produced an output whose shrink is *not* paid,
  there is a paid output. Mathematically this is the step form of
  "(BH‴) excluded + F5 + F6"; in Lean it is stated at the level of steps, not Fourier data.

* `widthStepAt_of_split`: (a) ∧ (b) ⟹ `WidthStepAt`.
* `widthStepAt_of_kmStepPolyAt`, `card_lt_of_kmStepPolyAt`: (a) alone is `WidthStepAt` with
  `C₀ = 0, λ₀ = θ_KM`, so it already gives `|G| < T exp(c log(1/α))` with
  `c = widthRate D M g 0 θ_KM δ_min`, which grows like `log(1/θ_KM)` — the `log log` source.
* `KMStepPoly`, `PaidUpgrade`, `widthKMStep_of_split`, `rothNumberNat_le_of_split`: the global
  forms and the resulting `r₃` bound.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

section Split

universe u

variable {G : Type u} [AddCommGroup G] [Fintype G]

open Classical in
/-- **(a) A Kelley–Meka step with polynomial shrink** on width-vector Bohr sets: as
`WidthStepAt`, but the shrink is only required to satisfy `θ_KM ≤ θ`. -/
def KMStepPolyAt (G : Type*) [AddCommGroup G] [Fintype G] (α g θKM M δmin D T : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ) (A' : Finset G) (y : G),
      Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧ (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ 0 < θ ∧ θ ≤ 1 ∧
      A' ⊆ (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).image (y + ·) ∧ ThreeAPFree (A' : Set G) ∧
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) ≤
        (A'.card : ℝ) / (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card ∧
      θKM ≤ θ

open Classical in
/-- **(b) The paid upgrade.** For every state of `WidthStepAt` and every output of (a) whose
shrink is *unpaid* (`θ < λ₀ (α/α′)^{C₀}`), there is a paid output. This is the step form of
"(BH‴) excluded + F5 + F6" (`docs/BIGJUMP_GENERAL.md` §66). -/
def PaidUpgradeAt (G : Type*) [AddCommGroup G] [Fintype G] (α g C₀ lam₀ θKM M δmin D T : ℝ) :
    Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : AddChar G ℂ → ℝ) (A : Finset G) (x : G),
    (∀ γ ∈ Γ, 0 < ρ γ ∧ ρ γ ≤ 1) → A ⊆ (bohrW Γ ρ).image (x + ·) →
    ThreeAPFree (A : Set G) → α * (bohrW Γ ρ).card ≤ A.card → (Γ.card : ℝ) ≤ D →
    T ≤ (bohrW Γ ρ).card →
    ∀ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ) (A' : Finset G) (y : G),
      Disjoint Γ Λ → (Λ.card : ℝ) ≤ M → (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) → 0 < θ → θ ≤ 1 →
      A' ⊆ (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).image (y + ·) → ThreeAPFree (A' : Set G) →
      (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) ≤
        (A'.card : ℝ) / (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card →
      θKM ≤ θ →
      θ < lam₀ * (((A.card : ℝ) / (bohrW Γ ρ).card) /
        ((A'.card : ℝ) / (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card)) ^ C₀ →
      ∃ (Λ : Finset (AddChar G ℂ)) (δ : AddChar G ℂ → ℝ) (θ : ℝ) (A' : Finset G) (y : G),
        Disjoint Γ Λ ∧ (Λ.card : ℝ) ≤ M ∧ (∀ χ ∈ Λ, δmin ≤ δ χ ∧ δ χ ≤ 1) ∧ 0 < θ ∧ θ ≤ 1 ∧
        A' ⊆ (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).image (y + ·) ∧ ThreeAPFree (A' : Set G) ∧
        (1 + g) * ((A.card : ℝ) / (bohrW Γ ρ).card) ≤
          (A'.card : ℝ) / (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card ∧
        lam₀ * (((A.card : ℝ) / (bohrW Γ ρ).card) /
          ((A'.card : ℝ) / (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card)) ^ C₀ ≤ θ

/-- **(a) ∧ (b) ⟹ `WidthStepAt`.** -/
theorem widthStepAt_of_split {α g C₀ lam₀ θKM M δmin D T : ℝ}
    (Ha : KMStepPolyAt G α g θKM M δmin D T) (Hb : PaidUpgradeAt G α g C₀ lam₀ θKM M δmin D T) :
    WidthStepAt G α g C₀ lam₀ M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, A', y, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    Ha Γ ρ A x hρ hA hfree hd hΓ hT
  by_cases hp : lam₀ * (((A.card : ℝ) / (bohrW Γ ρ).card) /
      ((A'.card : ℝ) / (bohrW (Γ ∪ Λ) (widthsW Γ ρ δ θ)).card)) ^ C₀ ≤ θ
  · exact ⟨Λ, δ, θ, A', y, h1, h2, h3, h4, h5, h6, h7, h8, hp⟩
  · exact Hb Γ ρ A x hρ hA hfree hd hΓ hT Λ δ θ A' y h1 h2 h3 h4 h5 h6 h7 h8 h9 (not_le.mp hp)

/-- (a) alone is `WidthStepAt` with `C₀ = 0` and `λ₀ = θ_KM`. -/
theorem widthStepAt_of_kmStepPolyAt {α g θKM M δmin D T : ℝ}
    (Ha : KMStepPolyAt G α g θKM M δmin D T) : WidthStepAt G α g 0 θKM M δmin D T := by
  intro Γ ρ A x hρ hA hfree hd hΓ hT
  obtain ⟨Λ, δ, θ, A', y, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    Ha Γ ρ A x hρ hA hfree hd hΓ hT
  exact ⟨Λ, δ, θ, A', y, h1, h2, h3, h4, h5, h6, h7, h8, by rw [rpow_zero, mul_one]; exact h9⟩

/-- **The `log log`-shaped bound from (a) alone**: `|G| < T exp(c log(1/α))` with
`c = widthRate D M g 0 θ_KM δ_min`, whose `θ_KM`-dependence is `log(1/θ_KM)`. -/
theorem card_lt_of_kmStepPolyAt {α g θKM M δmin D T : ℝ}
    (Ha : KMStepPolyAt G α g θKM M δmin D T) (hα : 0 < α) (hg : 0 < g) (hθ : 0 < θKM)
    (hθ1 : θKM ≤ 1) (hδ : 0 < δmin) (hδ1 : δmin ≤ 1) (hM : 0 ≤ M)
    (hD : M * (1 + log (1 / α) / log (1 + g)) ≤ D)
    (A₀ : Finset G) (hA₀ : ThreeAPFree (A₀ : Set G)) (hd : α * Fintype.card G ≤ A₀.card) :
    (Fintype.card G : ℝ) < T * exp (widthRate D M g 0 θKM δmin * log (1 / α)) :=
  card_lt_of_widthStepAt (widthStepAt_of_kmStepPolyAt Ha) hα hg hθ hθ1 le_rfl hδ hδ1 hM hD
    A₀ hA₀ hd

/-- The poly-shrink rate: `widthRate D M g 0 θ_KM δ_min` is affine in `log(1/θ_KM)` with slope
`D log 81 / (log 2 · log(1+g))`. -/
theorem widthRate_zero_eq (D M g θKM δmin : ℝ) :
    widthRate D M g 0 θKM δmin =
      (D * log 81 * 2 + 2 * M * log (11 / δmin)) / log (1 + g) +
        D * log 81 / (log 2 * log (1 + g)) * log (1 / θKM) := by
  unfold widthRate
  rcases eq_or_ne (log (1 + g)) 0 with h | h
  · simp [h]
  rcases eq_or_ne (log 2) 0 with h2 | h2
  · simp [h2]
  field_simp
  ring

end Split

/-- **(a) globally**: `KMStepPolyAt` in every `ℤ/(2N+1)` at density `2^{-ℓ}`, with the
parameters of `WidthKMStep` and poly shrink `θ_KM = (c₁/u)^{C₁}`, `u = ℓ + 1`. -/
def KMStepPoly (g c₁ C₁ M₀ X₀ : ℝ) : Prop :=
  ∀ N ℓ : ℕ, KMStepPolyAt (ZMod (2 * N + 1)) ((1 / 2 : ℝ) ^ ℓ) g
    ((c₁ / ((ℓ : ℝ) + 1)) ^ C₁)
    (M₀ * ((ℓ : ℝ) + 1) ^ 4) (1 / (X₀ * ((ℓ : ℝ) + 1) ^ 4))
    (M₀ * ((ℓ : ℝ) + 1) ^ 4 * (1 + ((ℓ : ℝ) + 1) / log (1 + g))) (exp (4 * ((ℓ : ℝ) + 1)))

/-- **(b) globally**. -/
def PaidUpgrade (g C₀ lam₀ c₁ C₁ M₀ X₀ : ℝ) : Prop :=
  ∀ N ℓ : ℕ, PaidUpgradeAt (ZMod (2 * N + 1)) ((1 / 2 : ℝ) ^ ℓ) g C₀ lam₀
    ((c₁ / ((ℓ : ℝ) + 1)) ^ C₁)
    (M₀ * ((ℓ : ℝ) + 1) ^ 4) (1 / (X₀ * ((ℓ : ℝ) + 1) ^ 4))
    (M₀ * ((ℓ : ℝ) + 1) ^ 4 * (1 + ((ℓ : ℝ) + 1) / log (1 + g))) (exp (4 * ((ℓ : ℝ) + 1)))

/-- **(a) ∧ (b) ⟹ `WidthKMStep`**. -/
theorem widthKMStep_of_split {g C₀ lam₀ c₁ C₁ M₀ X₀ : ℝ} (Ha : KMStepPoly g c₁ C₁ M₀ X₀)
    (Hb : PaidUpgrade g C₀ lam₀ c₁ C₁ M₀ X₀) : WidthKMStep g C₀ lam₀ M₀ X₀ :=
  fun N ℓ => widthStepAt_of_split (Ha N ℓ) (Hb N ℓ)

/-- **(a) ∧ (b) ⟹ `r₃(N) ≤ 12N exp(-log 2 (log N/(K+4))^{1/6})`**, no `log log`. -/
theorem rothNumberNat_le_of_split {g C₀ lam₀ c₁ C₁ M₀ X₀ : ℝ} (hg : 0 < g) (hlam : 0 < lam₀)
    (hlam1 : lam₀ ≤ 1) (hC₀ : 0 ≤ C₀) (hM₀ : 0 ≤ M₀) (hX₀ : 1 ≤ X₀)
    (Ha : KMStepPoly g c₁ C₁ M₀ X₀) (Hb : PaidUpgrade g C₀ lam₀ c₁ C₁ M₀ X₀)
    (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N *
      exp (-(log 2 * (log N / (widthK g C₀ lam₀ M₀ X₀ + 4)) ^ (1 / 6 : ℝ))) :=
  rothNumberNat_le_of_widthKMStep hg hlam hlam1 hC₀ hM₀ hX₀ (widthKMStep_of_split Ha Hb) N hN

end Erdos142Lean.KelleyMeka
