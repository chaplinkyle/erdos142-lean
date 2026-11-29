/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LocalizedStep
import Erdos142Lean.KelleyMeka.Recenter
import Erdos142Lean.KelleyMeka.Params
import Erdos142Lean.Bourgain.Step

/-!
# The full localised Kelley–Meka step

`km_core_step` is `localized_increment_step` with the explicit parameters of
`KelleyMeka/Params.lean`: the density increases by the factor `1 + 1/100` and the rank by
`kmM ℓ`, a polynomial in `ℓ`.
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- **The localised step with explicit parameters.** For `A ⊆ B(Γ, ρ)` 3-AP-free of density
`α ≥ 2^(-(ℓ+1))`, a centred dense `A' ⊆ A ∩ B(Γ, σ)` and the regularity hypotheses of
`localized_increment_step` (with `κ ≤ α/64`, `κ₀ = kmKappa0 ℓ`, `kk = kmKK ℓ`), there is
`Γ'` with `|Γ'| ≤ |Γ| + kmM ℓ` such that every nonempty `B ⊆ B(Γ', min t (kmR ℓ))` contains a
3-AP-free set of density `≥ (1 + 1/100)α`. -/
theorem km_core_step (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' κ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hA'A : A' ⊆ A) (hA'σ : A' ⊆ bohr Γ σ) (hA' : A'.Nonempty)
    (hαℓ : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ (A.card : ℝ) / (bohr Γ ρ).card)
    (hreg : ((bohr Γ (ρ + 4 * (σ' + σ))).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hκ : κ ≤ (A.card : ℝ) / (bohr Γ ρ).card / 64)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card)
    (hεK : (1 / 2 : ℝ) ^ (2 * ℓ + 2) ≤ (A'.card : ℝ) / (bohr Γ (σ' + σ)).card)
    {ρ₀ t : ℝ} (hρ₀ : 0 ≤ ρ₀) (ht : 0 ≤ t)
    (hreg₀ : ((bohr Γ (ρ₀ + t)).card : ℝ) ≤ (1 + kmKappa0 ℓ) * (bohr Γ ρ₀).card)
    (hregD : ∀ ρ', (ρ' = σ' ∨ ρ' = σ' + σ) →
      ((bohr Γ (ρ' + t + kmKK ℓ * (ρ₀ + ρ₀))).card : ℝ) ≤ 2 * (bohr Γ ρ').card) :
    ∃ Γ' : Finset (AddChar G ℂ), Γ'.card ≤ Γ.card + kmM ℓ ∧
      ∀ B ⊆ bohr Γ' (min t (kmR ℓ)), B.Nonempty → ∃ A₂ ⊆ B, ThreeAPFree (A₂ : Set G) ∧
        (1 + 1 / 100) * ((A.card : ℝ) / (bohr Γ ρ).card) * B.card ≤ A₂.card := by
  classical
  set α : ℝ := (A.card : ℝ) / (bohr Γ ρ).card with hα
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαℓ
  have hAc : (0 : ℝ) < A.card := by
    exact_mod_cast (hA'.mono hA'A).card_pos
  have hBc : (0 : ℝ) < (bohr Γ ρ).card := by
    exact_mod_cast (bohr_nonempty Γ hρ).card_pos
  have hκ0 : 0 ≤ kmKappa0 ℓ := by unfold kmKappa0 kmEta; positivity
  have hR0 : 0 ≤ kmR ℓ := by unfold kmR; positivity
  have hM0 : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have hQ2 : (2 : ℝ) ≤ (kmQ ℓ : ℝ) := by
    have : 2 ≤ kmQ ℓ := by unfold kmQ; omega
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n, kmN ℓ = n + 1 := ⟨kmN ℓ - 1, (Nat.sub_add_cancel (kmN_pos ℓ)).symm⟩
  -- the numeric hypotheses
  have hp := km_hp ℓ (x := (bohr Γ ρ).card / A.card) (by positivity) (by
    rw [div_le_iff₀ hAc]
    have h1 : (1 / 2 : ℝ) ^ (ℓ + 1) * (bohr Γ ρ).card ≤ A.card := by
      rw [← le_div_iff₀ hBc]; exact hαℓ
    have h2 : (2 : ℝ) ^ (ℓ + 1) * (1 / 2 : ℝ) ^ (ℓ + 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc ((bohr Γ ρ).card : ℝ) = 2 ^ (ℓ + 1) * ((1 / 2 : ℝ) ^ (ℓ + 1) * (bohr Γ ρ).card) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ 2 ^ (ℓ + 1) * A.card := mul_le_mul_of_nonneg_left h1 (by positivity))
  have hεK' : (1 / 4 : ℝ) ^ (2 * ℓ + 2) ≤
      (A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * ℓ + 2) := by
    rw [le_div_iff₀ (by positivity), ← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
    exact hεK
  have hL24 := km_L_bound ℓ hαℓ
  set L := α ^ kmP ℓ * ((1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ)
    with hLdef
  have hL0 : 0 < L := by
    have := km_R_ge ℓ; positivity
  have hL8 : 8 / L ≤ 2 ^ kmQ ℓ :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) hL0.le) hL24
  have hM := km_hM ℓ hL0 hL8
  rw [hn] at hM
  have hE := km_E ℓ hL0 hL24
  have hsmall := km_hsmall ℓ
  rw [hn] at hsmall
  have hη0 : 0 < kmEta ℓ := exp_pos _
  have hη1 : kmEta ℓ < 1 := by
    unfold kmEta; rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have hηM : kmEta ℓ * exp (1 / 2 * kmM ℓ) ≤ 1 := by
    unfold kmEta; rw [← exp_add]; apply le_of_eq; rw [exp_eq_one_iff]; ring
  have hηκ : 2 * κ * (bohr Γ ρ).card / A.card ≤ (1 / 4 : ℝ) / 8 := by
    rw [show 2 * κ * (bohr Γ ρ).card / A.card = 2 * κ / α by rw [hα]; field_simp]
    rw [div_le_iff₀ hα0]; linarith
  have hε₁ : 0 < kmEps1 ℓ := by
    have : (1 : ℝ) ≤ kmKK ℓ := by exact_mod_cast kmKK_pos ℓ
    unfold kmEps1; exact div_pos one_pos (by linarith)
  obtain ⟨Γ', hΓ', hB⟩ := localized_increment_step (G := G) hinj Γ hρ hσ hσ' (ε := 1 / 4)
    (by norm_num) A A' hA hAB hA'A hA'σ hA' hreg (by linarith) hdense hηκ ℓ hεK'
    (k := kmK ℓ) (p := kmP ℓ) (kmK_ge ℓ) (kmK_odd ℓ) (kmK_pow_le ℓ) hp (ηs := 1 / 400)
    (by norm_num) (km_hpar' ℓ) (ρ₀ := ρ₀) (t := t) (κ₀ := kmKappa0 ℓ) (ε₁ := kmEps1 ℓ)
    (q := kmQ ℓ) (ε' := 1 / 2) (η := kmEta ℓ) (r := kmR ℓ) hρ₀ ht hR0 hκ0 hreg₀ (kmKK ℓ)
    (kmKK_pos ℓ) hregD n hε₁ hQ2 hsmall (by norm_num) hη0 hη1 (kmM ℓ) hM hηM
  refine ⟨Γ', hΓ', fun B hB' hBne => ?_⟩
  obtain ⟨A₂, hA₂B, hA₂, hden⟩ := hB B hB' hBne
  refine ⟨A₂, hA₂B, hA₂, le_trans ?_ hden⟩
  have hBc' : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hαB : 0 ≤ α * B.card := by positivity
  rw [← hLdef]
  set E := 4 * (kmKK ℓ : ℝ) * kmEps1 ℓ * (24 / L) ^ (1 / (kmQ ℓ : ℝ)) +
      (((2 * kmKappa0 ℓ / kmEta ℓ + kmM ℓ * kmR ℓ) ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * kmKK ℓ)) *
        (8 / L)) ^ (1 / (kmQ ℓ : ℝ)) with hEdef
  clear_value E
  have h1 : (1 + 1 / 100 : ℝ) ≤ (1 + 1 / 4 / 8) * (1 - 4 * (1 / 400) - E) := by linarith
  calc (1 + 1 / 100 : ℝ) * α * B.card = (1 + 1 / 100) * (α * B.card) := by ring
    _ ≤ (1 + 1 / 4 / 8) * (1 - 4 * (1 / 400) - E) * (α * B.card) :=
        mul_le_mul_of_nonneg_right h1 hαB
    _ = _ := by ring

/-- The regularity constant `κ = 2^(-ℓ)/4000` used for all ambient Bohr sets. -/
noncomputable def kmKap (ℓ : ℕ) : ℝ := (1 / 2 : ℝ) ^ ℓ / 4000

lemma kmKap_pos (ℓ : ℕ) : 0 < kmKap ℓ := by unfold kmKap; positivity

lemma kmKap_le (ℓ : ℕ) : kmKap ℓ ≤ 1 / 4000 := by
  unfold kmKap
  have : (1 / 2 : ℝ) ^ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma kmKappa0_pos (ℓ : ℕ) : 0 < kmKappa0 ℓ := by unfold kmKappa0 kmEta; positivity

lemma kmKappa0_le (ℓ : ℕ) : kmKappa0 ℓ ≤ 1 := by
  unfold kmKappa0 kmEta
  have h1 : exp (-((kmM ℓ : ℝ) / 2)) ≤ 1 := by
    rw [← exp_zero]; exact exp_le_exp.2 (by have : (0 : ℝ) ≤ kmM ℓ := Nat.cast_nonneg _; linarith)
  have h2 : (1 / 400 : ℝ) ^ kmQ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : 0 ≤ (1 / 400 : ℝ) ^ kmQ ℓ := by positivity
  nlinarith [exp_pos (-((kmM ℓ : ℝ) / 2))]

lemma kmR_pos (ℓ : ℕ) : 0 < kmR ℓ := by
  have : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  unfold kmR; positivity

lemma kmR_le (ℓ : ℕ) : kmR ℓ ≤ 1 := by
  have hM : (1 : ℝ) ≤ kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have h2 : (1 / 400 : ℝ) ^ kmQ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold kmR; rw [div_le_one (by linarith)]; linarith

omit [DecidableEq G] in
/-- Regularity at a smaller slack, in the form used below. -/
lemma reg_le {Γ : Finset (AddChar G ℂ)} {ρ δ κ s : ℝ} (h : IsRegularRadius Γ ρ δ κ)
    (hs : s ≤ δ) : ((bohr Γ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card :=
  IsRegularRadius.mono h hs le_rfl

omit [Fintype G] in
/-- Translating a 3-AP-free set: `{b ∈ E | c + b ∈ A}` is 3-AP-free. -/
lemma threeAPFree_filter_add {A : Finset G} (hA : ThreeAPFree (A : Set G)) (E : Finset G)
    (c : G) : ThreeAPFree ((E.filter fun b => c + b ∈ A : Finset G) : Set G) := by
  intro x hx y hy z hz hxyz
  have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
  have hz' := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  have h : c + x + (c + z) = c + y + (c + y) := by
    calc c + x + (c + z) = (c + c) + (x + z) := by abel
      _ = (c + c) + (y + y) := by rw [hxyz]
      _ = c + y + (c + y) := by abel
  have := hA hx' hy' hz' h
  simpa using this

end Erdos142Lean.KelleyMeka
