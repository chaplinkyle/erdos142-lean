/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.TwoScaleLifting

/-!
# Halved Bohr sets and relative step 1 at two scales

For a group of odd order, `halveChars Γ = {γ ∘ (x ↦ x/2)}` has `2·B(Γ, σ) = B(Γ^{1/2}, σ)` and
`|B(Γ^{1/2}, σ)| = |B(Γ, σ)|`. Taking `D₂ = B(Γ^{1/2}, ρ₂)` and `D₁ = B(Γ^{1/2}, ρ₂ + σ)` meets the
containment `D₂ + 2·A' ⊆ D₁` of the two-scale lifting, giving `relative_step1_halved`.
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Doubling as an additive equivalence of a finite group of odd order. -/
noncomputable def dblEquiv (hinj : Function.Injective fun x : G => x + x) : G ≃+ G :=
  AddEquiv.ofBijective (AddMonoidHom.id G + AddMonoidHom.id G)
    (Finite.injective_iff_bijective.1 hinj)

omit [DecidableEq G] in
/-- `dblEquiv` is doubling. -/
@[simp] lemma dblEquiv_apply (hinj : Function.Injective fun x : G => x + x) (x : G) :
    dblEquiv hinj x = x + x := rfl

/-- The halved frequencies `γ ∘ (x ↦ x/2)` of a set of characters. -/
noncomputable def halveChars (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) : Finset (AddChar G ℂ) :=
  Γ.image fun γ => γ.compAddMonoidHom (dblEquiv hinj).symm.toAddMonoidHom

omit [DecidableEq G] in
/-- Halving does not increase the rank. -/
lemma card_halveChars_le (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) : (halveChars hinj Γ).card ≤ Γ.card := card_image_le

omit [DecidableEq G] in
/-- `x + x ∈ B(Γ^{1/2}, σ) ↔ x ∈ B(Γ, σ)`. -/
lemma add_self_mem_bohr_halve (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) (σ : ℝ) (x : G) :
    x + x ∈ bohr (halveChars hinj Γ) σ ↔ x ∈ bohr Γ σ := by
  have h : (dblEquiv hinj).symm (x + x) = x := by
    rw [AddEquiv.symm_apply_eq]; rfl
  simp only [mem_bohr, halveChars, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom, h]

/-- Doubling maps `B(Γ, σ)` onto `B(Γ^{1/2}, σ)`. -/
lemma image_add_self_bohr (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) (σ : ℝ) :
    (bohr Γ σ).image (fun x => x + x) = bohr (halveChars hinj Γ) σ := by
  ext y
  obtain ⟨x, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) y
  simp only [Finset.mem_image, add_self_mem_bohr_halve]
  constructor
  · rintro ⟨z, hz, hzx⟩; rwa [← hinj hzx]
  · intro hx; exact ⟨x, hx, rfl⟩

omit [DecidableEq G] in
/-- Halved Bohr sets have the same size as the original ones. -/
lemma card_bohr_halve (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) (σ : ℝ) :
    (bohr (halveChars hinj Γ) σ).card = (bohr Γ σ).card := by
  classical
  rw [← image_add_self_bohr hinj, card_image_of_injective _ hinj]

/-- **Relative step 1 at two halved scales.** Let `A ⊆ B(Γ, ρ)` be 3-AP-free, `A' ⊆ A ∩ B(Γ, σ)`,
with `B(Γ, ρ)` regular to scale `2σ`, `κ ≤ α/8`, `α|A| ≥ 4`, and `B(Γ, ρ₂)` regular to scale `σ`
with constant `κ₂ ≥ 0`. Then for `D = B(Γ^{1/2}, ρ')` with `ρ' = ρ₂` or `ρ' = ρ₂ + σ`,
`∑(1_D ∘ 1_D) f^K ≥ |D||A'|/((1 + κ₂)2^K)`, where `f = (|B|/|A|²)(F ∘ F)` and `K = 2m + 2`. -/
theorem relative_step1_halved (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ κ ρ₂ κ₂ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hρ₂ : 0 ≤ ρ₂)
    (hκ₂ : 0 ≤ κ₂)
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ) (hA'A : A' ⊆ A)
    (hA'σ : A' ⊆ bohr Γ σ)
    (hreg : ((bohr Γ (ρ + 2 * σ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hκ : κ ≤ (A.card : ℝ) / (bohr Γ ρ).card / 8)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card) (hA' : A'.Nonempty)
    (hreg₂ : ((bohr Γ (ρ₂ + σ)).card : ℝ) ≤ (1 + κ₂) * (bohr Γ ρ₂).card) (m : ℕ) :
    ∃ ρ', (ρ' = ρ₂ ∨ ρ' = ρ₂ + σ) ∧
      ((bohr (halveChars hinj Γ) ρ').card : ℝ) * A'.card / ((1 + κ₂) * 2 ^ (2 * m + 2)) ≤
        ∑ x, autocorrR (indR (bohr (halveChars hinj Γ) ρ')) x *
          ((bohr Γ ρ).card / (A.card : ℝ) ^ 2 * autocorrR (fun y => indR A y -
            (A.card : ℝ) / (bohr Γ ρ).card * indR (bohr Γ ρ) y) x) ^ (2 * m + 2) := by
  set Γh := halveChars hinj Γ with hΓh
  have hD : ∀ b ∈ A', ∀ y ∈ bohr Γh ρ₂, y + (b + b) ∈ bohr Γh (ρ₂ + σ) := fun b hb y hy =>
    add_mem_bohr hy ((add_self_mem_bohr_halve hinj Γ σ b).2 (hA'σ hb))
  have hne₁ : (bohr Γh (ρ₂ + σ)).Nonempty := bohr_nonempty _ (by linarith)
  have hne₂ : (bohr Γh ρ₂).Nonempty := bohr_nonempty _ hρ₂
  have h := relative_balancedAutocorr_pow_ge₂ hinj Γ hρ hσ A A' hA hAB hA'A hA'σ hreg hκ hdense
    hA' (bohr Γh (ρ₂ + σ)) (bohr Γh ρ₂) hne₁ hne₂ hD m
  have c₁ : ((bohr Γh (ρ₂ + σ)).card : ℝ) = (bohr Γ (ρ₂ + σ)).card := by
    rw [hΓh, card_bohr_halve]
  have c₂ : ((bohr Γh ρ₂).card : ℝ) = (bohr Γ ρ₂).card := by rw [hΓh, card_bohr_halve]
  have p₁ : (0 : ℝ) < (bohr Γ (ρ₂ + σ)).card := c₁ ▸ Nat.cast_pos.2 hne₁.card_pos
  have p₂ : (0 : ℝ) < (bohr Γ ρ₂).card := c₂ ▸ Nat.cast_pos.2 hne₂.card_pos
  have ha : (0 : ℝ) ≤ A'.card := Nat.cast_nonneg _
  have hK : (0 : ℝ) < 2 ^ (2 * m + 2) := by positivity
  rcases h with h | h
  · refine ⟨ρ₂ + σ, Or.inr rfl, le_trans ?_ h⟩
    rw [c₁]
    apply div_le_div_of_nonneg_left (mul_nonneg p₁.le ha) hK
    nlinarith
  · refine ⟨ρ₂, Or.inl rfl, le_trans ?_ h⟩
    rw [c₁, c₂, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (bohr Γ ρ₂).card * A'.card * ((bohr Γ (ρ₂ + σ)).card * 2 ^ (2 * m + 2)) ≤
        (bohr Γ ρ₂).card * A'.card * ((1 + κ₂) * (bohr Γ ρ₂).card * 2 ^ (2 * m + 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hreg₂ hK.le)
        (mul_nonneg p₂.le ha)
    nlinarith

end Erdos142Lean.KelleyMeka
