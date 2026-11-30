/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Bootstrap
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

/-- The exponential local Chang width `2κ₀/η` is nonnegative. -/
lemma kmWidth0_nonneg (ℓ : ℕ) : 0 ≤ 2 * kmKappa0 ℓ / kmEta ℓ := by
  unfold kmKappa0 kmEta; positivity

/-- The widths used with the exponential-width local Chang lemma are small:
`2κ₀/η + M r = 400^(-Q)/2 ≤ 2^(-(ℓ+1))/400`. -/
lemma km_width_le (ℓ : ℕ) :
    2 * kmKappa0 ℓ / kmEta ℓ + kmM ℓ * kmR ℓ ≤ (1 / 2 : ℝ) ^ (ℓ + 1) / 400 := by
  have hM0 : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have hη : 2 * kmKappa0 ℓ / kmEta ℓ = (1 / 400 : ℝ) ^ kmQ ℓ / 4 := by
    unfold kmKappa0; have := exp_pos (-((kmM ℓ : ℝ) / 2)); unfold kmEta; field_simp; ring
  have hr : (kmM ℓ : ℝ) * kmR ℓ = (1 / 400 : ℝ) ^ kmQ ℓ / 4 := by unfold kmR; field_simp
  have hQ : (1 / 400 : ℝ) ^ kmQ ℓ ≤ (1 / 400) ^ (ℓ + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold kmQ kmP; nlinarith)
  have h2 : (1 / 400 : ℝ) ^ (ℓ + 1) ≤ (1 / 2) ^ (ℓ + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [hη, hr, pow_succ (1 / 400 : ℝ) (ℓ + 1)] at *
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 400 by norm_num) (ℓ + 1)]

omit [DecidableEq G] in
/-- **The localised step with explicit parameters**, for any Bohr widths. For `A ⊆ B(Γ, ρ)`
3-AP-free of density `α ≥ 2^(-(ℓ+1))`, a centred dense `A' ⊆ A ∩ B(Γ, σ)` and the regularity
hypotheses of `localized_increment_step_bs` (with `κ ≤ α/64`, `kk = kmKK ℓ`, and the local
Chang property at `(ρ₀, t)` with widths `wd + M r ≤ 2^(-(ℓ+1))/400`), there is `Γ'` with
`|Γ'| ≤ |Γ| + kmM ℓ` such that every nonempty `B ⊆ B(Γ', min t r)` contains a 3-AP-free set of
density `≥ (1 + 1/100)α`. -/
theorem km_core_step_gen (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' κ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hA'A : A' ⊆ A) (hA'σ : A' ⊆ bohr Γ σ) (hA' : A'.Nonempty)
    (hαℓ : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ (A.card : ℝ) / (bohr Γ ρ).card)
    (hreg : ((bohr Γ (ρ + 4 * (σ' + σ))).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hκ : κ ≤ (A.card : ℝ) / (bohr Γ ρ).card / 64)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card)
    (hεK : (1 / 2 : ℝ) ^ (2 * ℓ + 2) ≤ (A'.card : ℝ) / (bohr Γ (σ' + σ)).card)
    {ρ₀ t wd r : ℝ} (hρ₀ : 0 ≤ ρ₀) (ht : 0 ≤ t) (hwd : 0 ≤ wd) (hr : 0 ≤ r)
    (hw : wd + kmM ℓ * r ≤ (1 / 2 : ℝ) ^ (ℓ + 1) / 400)
    (hchang : ∀ Γ₀ : Finset (AddChar G ℂ), (∀ x, ((bohr Γ₀ x).card : ℝ) = (bohr Γ x).card) →
      LocalChangAt Γ₀ ρ₀ t r (1 / 2) wd (kmM ℓ))
    (hregD : ∀ ρ', (ρ' = σ' ∨ ρ' = σ' + σ) →
      ((bohr Γ (ρ' + t + kmKK ℓ * (ρ₀ + ρ₀))).card : ℝ) ≤ 2 * (bohr Γ ρ').card) :
    ∃ Γ' : Finset (AddChar G ℂ), Γ'.card ≤ Γ.card + kmM ℓ ∧
      ∀ B ⊆ bohr Γ' (min t r), B.Nonempty → ∃ A₂ ⊆ B, ThreeAPFree (A₂ : Set G) ∧
        (1 + 1 / 100) * ((A.card : ℝ) / (bohr Γ ρ).card) * B.card ≤ A₂.card := by
  classical
  set α : ℝ := (A.card : ℝ) / (bohr Γ ρ).card with hα
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαℓ
  have hQ2 : (2 : ℝ) ≤ (kmQ ℓ : ℝ) := by
    have : 2 ≤ kmQ ℓ := by unfold kmQ; omega
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n, kmN ℓ = n + 1 := ⟨kmN ℓ - 1, (Nat.sub_add_cancel (kmN_pos ℓ)).symm⟩
  have hεK' : (1 / 4 : ℝ) ^ (2 * ℓ + 2) ≤
      (A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * ℓ + 2) := by
    rw [le_div_iff₀ (by positivity), ← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
    exact hεK
  have hL24 := km_L_bound ℓ hαℓ
  set L := α ^ kmP ℓ * ((1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ)
    with hLdef
  have hL0 : 0 < L := mul_pos (pow_pos hα0 _) (by linarith [km_R_ge ℓ])
  have hL8 : 8 / L ≤ 2 ^ kmQ ℓ :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) hL0.le) hL24
  have hM := km_hM ℓ hL0 hL8
  rw [hn] at hM
  have hsmall : CSSampleBound n (kmEps1 ℓ) (kmQ ℓ) := by
    have h := km_hsample ℓ
    rw [hn] at h
    exact Or.inr h
  have hηκ : 2 * κ * (bohr Γ ρ).card / A.card ≤ (1 / 4 : ℝ) / 8 := by
    rw [show 2 * κ * (bohr Γ ρ).card / A.card = 2 * κ / α by rw [hα]; field_simp]
    rw [div_le_iff₀ hα0]; linarith
  obtain ⟨Γ', hΓ', hB⟩ := localized_increment_step_bs (G := G) hinj Γ hρ hσ hσ' (ε := 1 / 4)
    (by norm_num) A A' hA hAB hA'A hA'σ hA' hreg (by linarith) hdense hηκ ℓ hεK'
    (k := kmK ℓ) (p := kmP ℓ) (kmK_ge ℓ) (kmK_odd ℓ) (kmK_pow_le ℓ) (km_hkp ℓ) (km_hp ℓ)
    (ηs := 1 / 400)
    (by norm_num) (km_hpar' ℓ) (ρ₀ := ρ₀) (t := t) (ε₁ := kmEps1 ℓ)
    (q := kmQ ℓ) (ε' := 1 / 2) (wd := wd) (r := r) hρ₀ ht hr hwd
    (kmKK ℓ) (kmKK_pos ℓ) hregD n (kmEps1_pos ℓ) hQ2 hsmall (by norm_num) (kmM ℓ) hM hchang
  refine ⟨Γ', hΓ', fun B hB' hBne => ?_⟩
  obtain ⟨A₂, hA₂B, hA₂, hden⟩ := hB B hB' hBne
  refine ⟨A₂, hA₂B, hA₂, le_trans ?_ hden⟩
  rw [← hLdef]
  have hE := km_E_bs ℓ hαℓ hL0 hL24 (by positivity) hw
  have hαB : 0 ≤ α * B.card := by positivity
  have := mul_le_mul_of_nonneg_right hE hαB
  calc (1 + 1 / 100 : ℝ) * α * B.card = (1 + 1 / 100) * (α * B.card) := by ring
    _ ≤ _ := this
    _ = _ := by ring

omit [DecidableEq G] in
/-- **The localised step with explicit parameters.** `km_core_step_gen` with the widths
`2κ₀/η` and `r = kmR ℓ` (`km_width_le`). -/
theorem km_core_step_of (ℓ : ℕ)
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
    (hchang : ∀ Γ₀ : Finset (AddChar G ℂ), (∀ x, ((bohr Γ₀ x).card : ℝ) = (bohr Γ x).card) →
      LocalChangAt Γ₀ ρ₀ t (kmR ℓ) (1 / 2) (2 * kmKappa0 ℓ / kmEta ℓ) (kmM ℓ))
    (hregD : ∀ ρ', (ρ' = σ' ∨ ρ' = σ' + σ) →
      ((bohr Γ (ρ' + t + kmKK ℓ * (ρ₀ + ρ₀))).card : ℝ) ≤ 2 * (bohr Γ ρ').card) :
    ∃ Γ' : Finset (AddChar G ℂ), Γ'.card ≤ Γ.card + kmM ℓ ∧
      ∀ B ⊆ bohr Γ' (min t (kmR ℓ)), B.Nonempty → ∃ A₂ ⊆ B, ThreeAPFree (A₂ : Set G) ∧
        (1 + 1 / 100) * ((A.card : ℝ) / (bohr Γ ρ).card) * B.card ≤ A₂.card :=
  km_core_step_gen ℓ hinj Γ hρ hσ hσ' A A' hA hAB hA'A hA'σ hA' hαℓ hreg hκ hdense hεK hρ₀ ht
    (by unfold kmKappa0 kmEta; positivity) (by unfold kmR; positivity) (km_width_le ℓ) hchang
    hregD

omit [DecidableEq G] in
/-- **The localised step with explicit parameters** (exponential-width local Chang). For
`A ⊆ B(Γ, ρ)` 3-AP-free of density `α ≥ 2^(-(ℓ+1))`, a centred dense `A' ⊆ A ∩ B(Γ, σ)` and
the regularity hypotheses of `localized_increment_step` (with `κ ≤ α/64`, `κ₀ = kmKappa0 ℓ`,
`kk = kmKK ℓ`), there is `Γ'` with `|Γ'| ≤ |Γ| + kmM ℓ` such that every nonempty
`B ⊆ B(Γ', min t (kmR ℓ))` contains a 3-AP-free set of density `≥ (1 + 1/100)α`. -/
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
  have hM0 : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have hη0 : 0 < kmEta ℓ := exp_pos _
  have hη1 : kmEta ℓ < 1 := by
    unfold kmEta; rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have hηM : kmEta ℓ * exp (1 / 2 * kmM ℓ) ≤ 1 := by
    unfold kmEta; rw [← exp_add]; apply le_of_eq; rw [exp_eq_one_iff]; ring
  exact km_core_step_of ℓ hinj Γ hρ hσ hσ' A A' hA hAB hA'A hA'σ hA' hαℓ hreg hκ hdense hεK hρ₀
    ht (fun Γ₀ hcard => localChangAt_of_regular Γ₀ ht (by unfold kmR; positivity)
      (by rw [hcard, hcard]; exact hreg₀) (by norm_num) hη0 hη1 _ hηM) hregD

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

/-- A **supply of local Chang radii**: for every `Γ` with `|Γ| + kmM ℓ ≤ D` and every `x > 0`
there is `ρ₀ ∈ [x, 2x)` at which every frequency set with the Bohr-set sizes of `Γ` has the
local Chang property with slack `ρ₀/(2J₀)`, radius `r`, threshold `1/2`, width `w` and rank
increment `kmM ℓ`. -/
def ChangSupply (ℓ D J₀ : ℕ) (r w : ℝ) : Prop :=
  ∀ Γ : Finset (AddChar G ℂ), Γ.card + kmM ℓ ≤ D → ∀ x : ℝ, 0 < x → ∃ ρ₀, x ≤ ρ₀ ∧ ρ₀ < 2 * x ∧
    ∀ Γ₀ : Finset (AddChar G ℂ), (∀ y, ((bohr Γ₀ y).card : ℝ) = (bohr Γ y).card) →
      LocalChangAt Γ₀ ρ₀ (ρ₀ / (2 * J₀)) r (1 / 2) w (kmM ℓ)

lemma kmEta_pos (ℓ : ℕ) : 0 < kmEta ℓ := exp_pos _

lemma kmEta_lt_one (ℓ : ℕ) : kmEta ℓ < 1 := by
  have hM0 : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  unfold kmEta; rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)

lemma kmEta_mul_exp (ℓ : ℕ) : kmEta ℓ * exp (1 / 2 * kmM ℓ) ≤ 1 := by
  unfold kmEta; rw [← exp_add]; apply le_of_eq; rw [exp_eq_one_iff]; ring

omit [DecidableEq G] in
/-- Regular radii with constant `κ₀ = kmKappa0 ℓ` supply the exponential-width local Chang
lemma, with radius `kmR ℓ` and width `2κ₀/η = 400^(-Q)/4`. -/
lemma changSupply_of_regular (ℓ : ℕ) {D J₀ : ℕ} (hJ₀ : 0 < J₀)
    (hJ₀D : 9 * (D : ℝ) ≤ kmKappa0 ℓ * J₀) :
    ChangSupply (G := G) ℓ D J₀ (kmR ℓ) (2 * kmKappa0 ℓ / kmEta ℓ) := by
  intro Γ hΓD x hx
  have hD : (Γ.card : ℝ) ≤ D := by exact_mod_cast (Nat.le_add_right _ _).trans hΓD
  obtain ⟨ρ₀, h1, h2, hreg⟩ := exists_isRegularRadius Γ (κ := kmKappa0 ℓ) hx (kmKappa0_le ℓ) hJ₀
    (by linarith)
  have hJ : (0 : ℝ) < J₀ := by exact_mod_cast hJ₀
  refine ⟨ρ₀, h1, h2, fun Γ₀ hcard => localChangAt_of_regular Γ₀
    (div_nonneg (hx.le.trans h1) (by positivity)) (kmR_pos ℓ).le ?_ (by norm_num)
    (kmEta_pos ℓ) (kmEta_lt_one ℓ) _ (kmEta_mul_exp ℓ)⟩
  rw [hcard, hcard]; exact hreg

/-- `κ₂ = 400^(-Q)/16`, the regularity constant at the small scale of the polynomial-width
local Chang lemma. It is chosen so that `4κ₂ = 2κ₀/η` (`four_kmKappa2`). -/
noncomputable def kmKappa2 (ℓ : ℕ) : ℝ := (1 / 400 : ℝ) ^ kmQ ℓ / 16

lemma four_kmKappa2 (ℓ : ℕ) : 4 * kmKappa2 ℓ = 2 * kmKappa0 ℓ / kmEta ℓ := by
  have := (kmEta_pos ℓ).ne'
  unfold kmKappa2 kmKappa0; field_simp; ring

lemma kmKappa2_le (ℓ : ℕ) : kmKappa2 ℓ ≤ 1 := by
  have : (1 / 400 : ℝ) ^ kmQ ℓ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold kmKappa2; linarith

/-- `2^(-M) ≤ η = e^(-M/2)`: `L = M` convolution factors suffice. -/
lemma half_pow_kmM_le (ℓ : ℕ) : (1 / 2 : ℝ) ^ kmM ℓ ≤ kmEta ℓ := by
  have h2 : (1 / 2 : ℝ) = exp (-log 2) := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  rw [h2, ← exp_nat_mul]
  unfold kmEta
  apply exp_le_exp.2
  have := Real.log_two_gt_d9
  have hM : (0 : ℝ) ≤ kmM ℓ := Nat.cast_nonneg _
  nlinarith

omit [DecidableEq G] in
/-- Two regular radii, with constants `1/4` (at `ρ₀`) and `κ₂ = kmKappa2 ℓ` (at a scale
`ρ₂ ≈ ρ₀/(4 J₁ M)`), supply the **polynomial-width** local Chang lemma
(`Erdos142Lean.Bohr.localChangAt_poly`) with any radius `r` and width `4κ₂`, for every
`J₀ ≥ 4 J₁ M J₂`. -/
lemma changSupply_poly (ℓ : ℕ) {D J₀ J₁ J₂ : ℕ} {κ₂ r : ℝ} (hκ₂ : κ₂ ≤ 1) (hr : 0 ≤ r)
    (hJ₁ : 0 < J₁) (hJ₁D : 9 * (D : ℝ) ≤ 1 / 4 * J₁) (hJ₂ : 0 < J₂) (hJ₂D : 9 * (D : ℝ) ≤ κ₂ * J₂)
    (hJ₀ : 4 * J₁ * kmM ℓ * J₂ ≤ J₀) : ChangSupply (G := G) ℓ D J₀ r (4 * κ₂) := by
  intro Γ hΓD x hx
  have hD : (Γ.card : ℝ) ≤ D := by exact_mod_cast (Nat.le_add_right _ _).trans hΓD
  have hJ₁r : (0 : ℝ) < J₁ := by exact_mod_cast hJ₁
  have hJ₂r : (0 : ℝ) < J₂ := by exact_mod_cast hJ₂
  have hMr : (1 : ℝ) ≤ kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have hJ0r : (4 * J₁ * kmM ℓ * J₂ : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
  have hJ0 : (0 : ℝ) < J₀ := lt_of_lt_of_le (by positivity) hJ0r
  obtain ⟨ρ₀, h1, h2, hreg₀⟩ := exists_isRegularRadius Γ (κ := 1 / 4) hx (by norm_num) hJ₁
    (by linarith)
  have hρ₀ : 0 < ρ₀ := hx.trans_le h1
  obtain ⟨ρ₂, h3, h4, hreg₂⟩ := exists_isRegularRadius Γ (κ := κ₂)
    (ρ := ρ₀ / (4 * J₁ * kmM ℓ)) (by positivity) hκ₂ hJ₂ (by linarith)
  have hρ₂ : 0 < ρ₂ := lt_of_lt_of_le (by positivity) h3
  refine ⟨ρ₀, h1, h2, fun Γ₀ hcard => ?_⟩
  have hLρ : (kmM ℓ : ℝ) * ρ₂ ≤ ρ₀ / (2 * J₁) := by
    have h4' : ρ₂ * (4 * J₁ * kmM ℓ) < 2 * ρ₀ := by
      rw [mul_div_assoc', lt_div_iff₀ (by positivity)] at h4; linarith
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hc := localChangAt_poly Γ₀ (ρ := ρ₀) hρ₂.le (s := ρ₂ / (2 * J₂)) (by positivity)
    hr (kmM ℓ) (by rw [hcard, hcard]; have := reg_le hreg₀ hLρ; linarith)
    (by rw [hcard, hcard]; exact hreg₂) (ε := 1 / 2) (by norm_num) (kmEta_pos ℓ)
    (kmEta_lt_one ℓ) (half_pow_kmM_le ℓ) (kmM ℓ) (kmEta_mul_exp ℓ)
  refine hc.mono_slack ?_
  have h3' : ρ₀ ≤ ρ₂ * (4 * J₁ * kmM ℓ) := (div_le_iff₀ (by positivity)).1 h3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ρ₀ * (2 * J₂) ≤ ρ₂ * (4 * J₁ * kmM ℓ) * (2 * J₂) :=
        mul_le_mul_of_nonneg_right h3' (by positivity)
    _ = ρ₂ * (2 * (4 * J₁ * kmM ℓ * J₂)) := by ring
    _ ≤ ρ₂ * (2 * J₀) := by gcongr

set_option maxHeartbeats 1000000 in
-- Many elementary inequalities between the chosen radii.
omit [DecidableEq G] in
/-- **The main branch after recentring**, for any supply of local Chang radii
(`ChangSupply ℓ D J₀ r w`, with `w + M r ≤ 2^(-(ℓ+1))/400`). Let `σ₂ < σ/(16J)` be radii
regular for `Γ` (slack
`ρ/(2J)`, constant `kmKap ℓ`), let `A_s ⊆ B(Γ, σ)` be 3-AP-free of relative density
`≥ (1 - 1/200)α` and `A'_s ⊆ A_s ∩ B(Γ, σ₂)` of relative density `≥ α/2`, with `2^(-ℓ) ≤ α`,
`|B(Γ, σ)| ≥ 16 · 4^ℓ` and `|Γ| + kmM ℓ ≤ D`. Then there are `Γ'` with
`|Γ'| ≤ |Γ| + kmM ℓ`, a radius `ρ' ≤ σ₂` regular for `Γ'`, bounded below by
`r · σ₂/(512 J² kk J₀)`, and a 3-AP-free `A₂ ⊆ B(Γ', ρ')` of relative density
`≥ (1 + 1/2000)α`. -/
theorem km_after_recenter_of (ℓ : ℕ) (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {D J J₀ : ℕ} (hJ : 0 < J) (hJD : 9 * (D : ℝ) ≤ kmKap ℓ * J)
    (hJ₀ : 0 < J₀) {r w : ℝ} (hsup : ChangSupply (G := G) ℓ D J₀ r w) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hw0 : 0 ≤ w) (hw : w + kmM ℓ * r ≤ (1 / 2 : ℝ) ^ (ℓ + 1) / 400) (hΓD : Γ.card + kmM ℓ ≤ D)
    {σ σ₂ α : ℝ} (hσ₂ : 0 < σ₂) (hσ₂1 : σ₂ ≤ 1) (hσσ : σ₂ * (16 * J) < σ)
    (hregσ : IsRegularRadius Γ σ (σ / (2 * J)) (kmKap ℓ))
    (hregσ₂ : IsRegularRadius Γ σ₂ (σ₂ / (2 * J)) (kmKap ℓ))
    (As As' : Finset G) (hAs : ThreeAPFree (As : Set G)) (hAsB : As ⊆ bohr Γ σ)
    (hAs'A : As' ⊆ As) (hAs'B : As' ⊆ bohr Γ σ₂)
    (hαℓ : (1 / 2 : ℝ) ^ ℓ ≤ α)
    (h1 : (1 - 1 / 200) * α * (bohr Γ σ).card ≤ As.card)
    (h2 : 1 / 2 * α * (bohr Γ σ₂).card ≤ As'.card)
    (hsize : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ σ).card) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A₂ : Finset G), Γ'.card ≤ Γ.card + kmM ℓ ∧
      r * σ₂ / (512 * J ^ 2 * kmKK ℓ * J₀) ≤ ρ' ∧ ρ' ≤ σ₂ ∧
      IsRegularRadius Γ' ρ' (ρ' / (2 * J)) (kmKap ℓ) ∧ A₂ ⊆ bohr Γ' ρ' ∧
      ThreeAPFree (A₂ : Set G) ∧ (1 + 1 / 2000) * α * (bohr Γ' ρ').card ≤ A₂.card := by
  classical
  set a : ℝ := (1 / 2 : ℝ) ^ ℓ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hα0 : 0 < α := ha0.trans_le hαℓ
  set κ := kmKap ℓ with hκdef
  have hκ0 : 0 < κ := kmKap_pos ℓ
  have hκa : κ = a / 4000 := rfl
  have hκ1 : κ ≤ 1 := (kmKap_le ℓ).trans (by norm_num)
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ₀r : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
  obtain ⟨kk, hkkdef⟩ : ∃ kk : ℝ, kk = kmKK ℓ := ⟨_, rfl⟩
  have hkk : (1 : ℝ) ≤ kk := by rw [hkkdef]; exact_mod_cast kmKK_pos ℓ
  have hkk0 : 0 < kk := by linarith
  have hJ0 : (0 : ℝ) < J := by linarith
  have hJ8 : 0 < 16 * J * kk := by positivity
  have hD : (Γ.card : ℝ) ≤ D := by exact_mod_cast (Nat.le_add_right _ _).trans hΓD
  have hσ : 0 < σ := by
    have := mul_pos hσ₂ (by positivity : (0 : ℝ) < 16 * J); linarith
  -- choose σ'
  obtain ⟨σ', hσ'1, hσ'2, hregσ'⟩ := exists_isRegularRadius Γ (ρ := σ₂ / (8 * J))
    (by positivity) hκ1 hJ (by linarith)
  have hσ'0 : 0 < σ' := lt_of_lt_of_le (by positivity) hσ'1
  have hσ'σ₂ : σ' * (4 * J) < σ₂ := by
    have h := hσ'2
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)] at h
    linarith
  -- choose ρ₀ and t
  obtain ⟨ρ₀, hρ₀1, hρ₀2, hchang⟩ := hsup Γ hΓD (σ' / (16 * J * kk)) (div_pos hσ'0 hJ8)
  have hρ₀0 : 0 < ρ₀ := lt_of_lt_of_le (div_pos hσ'0 hJ8) hρ₀1
  have hρ₀σ' : ρ₀ * (8 * J * kk) < σ' := by
    have h := hρ₀2
    rw [mul_div_assoc', lt_div_iff₀ hJ8] at h
    linarith
  set t : ℝ := ρ₀ / (2 * J₀) with ht
  have ht0 : 0 < t := by positivity
  have htρ₀ : t ≤ ρ₀ / 2 := by
    rw [ht]; exact div_le_div_of_nonneg_left hρ₀0.le (by norm_num) (by linarith)
  -- the slack used by the smoothing
  have hslack : (t + kk * (ρ₀ + ρ₀)) * (16 * J) ≤ 5 * σ' := by
    have e1 : t * J ≤ ρ₀ / 2 * J := mul_le_mul_of_nonneg_right htρ₀ hJ0.le
    have e2 : ρ₀ * J ≤ ρ₀ * J * kk := le_mul_of_one_le_right (by positivity) hkk
    nlinarith
  have hsJ : t + kk * (ρ₀ + ρ₀) ≤ σ' / (2 * J) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- the hypotheses of `km_core_step`
  have hBσ : (0 : ℝ) < (bohr Γ σ).card := by exact_mod_cast (bohr_nonempty Γ hσ.le).card_pos
  have hBσ₂ : (0 : ℝ) < (bohr Γ σ₂).card := by
    exact_mod_cast (bohr_nonempty Γ hσ₂.le).card_pos
  have hreg : ((bohr Γ (σ + 4 * (σ' + σ₂))).card : ℝ) ≤ (1 + κ) * (bohr Γ σ).card := by
    refine reg_le hregσ ?_
    rw [le_div_iff₀ (by positivity)]
    have : σ₂ ≤ σ₂ * J := le_mul_of_one_le_right hσ₂.le hJr
    linarith
  set αs : ℝ := (As.card : ℝ) / (bohr Γ σ).card with hαsdef
  have hαs : (1 - 1 / 200) * α ≤ αs := by rw [hαsdef, le_div_iff₀ hBσ]; exact h1
  have hκs : κ ≤ αs / 64 := by rw [hκa]; linarith
  have hsize' : 16 ≤ a ^ 2 * (bohr Γ σ).card := by
    rw [div_le_iff₀ (by positivity)] at hsize; linarith
  have hAsa : a / 2 * (bohr Γ σ).card ≤ As.card := by
    have := mul_le_mul_of_nonneg_right hαℓ hBσ.le; linarith
  have hdense : 4 ≤ αs * As.card := by
    rw [hαsdef, div_mul_eq_mul_div, le_div_iff₀ hBσ]
    have h0 : 0 ≤ a / 2 * (bohr Γ σ).card := by positivity
    have e1 := mul_le_mul hAsa hAsa h0 (Nat.cast_nonneg _)
    have e2 := mul_le_mul_of_nonneg_right hsize' hBσ.le
    linarith only [e1, e2]
  have hαℓs : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ αs := by
    rw [pow_succ, ← ha]; linarith
  have hσ'reg : ((bohr Γ (σ' + σ₂)).card : ℝ) ≤ 2 * (bohr Γ σ₂).card := by
    rw [add_comm]
    refine (reg_le hregσ₂ ?_).trans
      (by have := mul_le_mul_of_nonneg_right hκ1 hBσ₂.le; linarith)
    rw [le_div_iff₀ (by positivity)]
    have := mul_pos hσ'0 hJ0; linarith
  have hεK : (1 / 2 : ℝ) ^ (2 * ℓ + 2) ≤ (As'.card : ℝ) / (bohr Γ (σ' + σ₂)).card := by
    have hB2 : (0 : ℝ) < (bohr Γ (σ' + σ₂)).card := by
      exact_mod_cast (bohr_nonempty Γ (by linarith)).card_pos
    have he : (1 / 2 : ℝ) ^ (2 * ℓ + 2) = a ^ 2 / 4 := by
      rw [ha]; ring
    rw [he, div_le_div_iff₀ (by norm_num) hB2]
    have e0 : a ^ 2 ≤ a := by rw [sq]; exact mul_le_of_le_one_left ha0.le ha1
    have e1 := mul_le_mul_of_nonneg_left hσ'reg (by positivity : (0 : ℝ) ≤ a ^ 2)
    have e2 := mul_le_mul_of_nonneg_right e0 hBσ₂.le
    have e3 := mul_le_mul_of_nonneg_right hαℓ hBσ₂.le
    linarith only [h2, e1, e2, e3]
  have hregD : ∀ ρ', (ρ' = σ' ∨ ρ' = σ' + σ₂) →
      ((bohr Γ (ρ' + t + kmKK ℓ * (ρ₀ + ρ₀))).card : ℝ) ≤ 2 * (bohr Γ ρ').card := by
    rintro ρ' (h | h) <;> rw [h, ← hkkdef]
    · have hB' : (0 : ℝ) ≤ (bohr Γ σ').card := Nat.cast_nonneg _
      rw [add_assoc]; exact (reg_le hregσ' hsJ).trans
        (by have := mul_le_mul_of_nonneg_right hκ1 hB'; linarith)
    · have hmono : ((bohr Γ (σ' + σ₂ + t + kk * (ρ₀ + ρ₀))).card : ℝ) ≤
          (bohr Γ (σ₂ + σ₂ / (2 * J))).card := by
        refine Nat.cast_le.2 (Finset.card_le_card (bohr_mono ?_))
        have h2J : (0 : ℝ) < 2 * J := by positivity
        have : σ' + σ' / (2 * J) ≤ σ₂ / (2 * J) := by
          rw [le_div_iff₀ h2J, add_mul, div_mul_cancel₀ _ h2J.ne']
          have : σ' ≤ σ' * J := le_mul_of_one_le_right hσ'0.le hJr
          linarith
        linarith
      have hmono2 : ((bohr Γ σ₂).card : ℝ) ≤ (bohr Γ (σ' + σ₂)).card :=
        Nat.cast_le.2 (Finset.card_le_card (bohr_mono (by linarith)))
      exact hmono.trans ((reg_le hregσ₂ le_rfl).trans
        (by have := mul_le_mul_of_nonneg_right hκ1 hBσ₂.le; linarith))
  have hAs'ne : As'.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < 1 / 2 * α * (bohr Γ σ₂).card := mul_pos (by linarith) hBσ₂
    exact_mod_cast this.trans_le h2
  obtain ⟨Γ', hΓ', hB⟩ := km_core_step_gen ℓ hinj Γ hσ.le hσ₂.le hσ'0.le As As' hAs hAsB hAs'A
    hAs'B hAs'ne hαℓs hreg hκs hdense hεK hρ₀0.le ht0.le hw0 hr0.le hw hchang hregD
  have hR0 := hr0
  have hR1 := hr1
  set m := min t (r) with hmdef
  have hm0 : 0 < m := lt_min ht0 hR0
  have hΓ'D : 9 * (Γ'.card : ℝ) ≤ κ * J := by
    have : (Γ'.card : ℝ) ≤ D := by exact_mod_cast hΓ'.trans hΓD
    linarith
  obtain ⟨ρ', hρ'1, hρ'2, hreg'⟩ := exists_isRegularRadius Γ' (ρ := m / 2) (by positivity) hκ1
    hJ hΓ'D
  have hρ'0 : 0 < ρ' := lt_of_lt_of_le (by positivity) hρ'1
  have hρ'm : ρ' < m := by linarith
  obtain ⟨A₂, hA₂B, hA₂, hden⟩ := hB (bohr Γ' ρ') (bohr_mono hρ'm.le)
    (bohr_nonempty Γ' hρ'0.le)
  refine ⟨Γ', ρ', A₂, hΓ', ?_, ?_, hreg', hA₂B, hA₂, ?_⟩
  · rw [← hkkdef]
    have hP : (0 : ℝ) < 512 * J ^ 2 * kk * J₀ := by
      have := mul_pos hkk0 (by positivity : (0 : ℝ) < 512 * J ^ 2); positivity
    have hP2 : (2 : ℝ) ≤ 512 * J ^ 2 * kk * J₀ := by
      have e1 : (1 : ℝ) ≤ J ^ 2 := one_le_pow₀ hJr
      have e2 : (1 : ℝ) ≤ J ^ 2 * kk := one_le_mul_of_one_le_of_one_le e1 hkk
      have e3 : (1 : ℝ) ≤ J ^ 2 * kk * J₀ := one_le_mul_of_one_le_of_one_le e2 hJ₀r
      linarith
    have hr2 : r * σ₂ / (512 * J ^ 2 * kk * J₀) * 2 ≤ r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hP]
      have e1 : r * σ₂ * 2 ≤ r * 2 := by
        have := mul_le_mul_of_nonneg_left hσ₂1 hR0.le; linarith
      have e2 := mul_le_mul_of_nonneg_left hP2 hR0.le
      linarith
    have ht2 : r * σ₂ / (512 * J ^ 2 * kk * J₀) * 2 ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hP]
      have hρ₀1' : σ' ≤ ρ₀ * (16 * J * kk) := (div_le_iff₀ hJ8).1 hρ₀1
      have hσ'1' : σ₂ ≤ σ' * (8 * J) := (div_le_iff₀ (by positivity)).1 hσ'1
      have ht' : t * (2 * J₀) = ρ₀ := by rw [ht]; field_simp
      calc r * σ₂ * 2 ≤ σ₂ * 2 := by
            have := mul_le_mul_of_nonneg_right hR1 hσ₂.le; linarith
        _ ≤ 16 * J * σ' := by linarith
        _ ≤ 16 * J * (ρ₀ * (16 * J * kk)) := mul_le_mul_of_nonneg_left hρ₀1' (by positivity)
        _ = t * (512 * J ^ 2 * kk * J₀) := by rw [← ht']; ring
    have : r * σ₂ / (512 * J ^ 2 * kk * J₀) * 2 ≤ m := le_min ht2 hr2
    linarith
  · have e1 : ρ₀ ≤ ρ₀ * (8 * J * kk) := by
      have : (1 : ℝ) ≤ 8 * J * kk := by
        have := one_le_mul_of_one_le_of_one_le hJr hkk; nlinarith
      exact le_mul_of_one_le_right hρ₀0.le this
    have e2 : σ' ≤ σ' * (4 * J) := le_mul_of_one_le_right hσ'0.le (by linarith)
    have : m ≤ t := min_le_left _ _
    linarith
  · have hB0 : (0 : ℝ) ≤ (bohr Γ' ρ').card := Nat.cast_nonneg _
    have : (1 + 1 / 2000) * α ≤ (1 + 1 / 100) * αs := by linarith
    calc (1 + 1 / 2000) * α * (bohr Γ' ρ').card ≤ (1 + 1 / 100) * αs * (bohr Γ' ρ').card :=
          mul_le_mul_of_nonneg_right this hB0
      _ ≤ A₂.card := hden

omit [DecidableEq G] in
/-- **The main branch after recentring.** Let `σ₂ < σ/(16J)` be radii regular for `Γ` (slack
`ρ/(2J)`, constant `kmKap ℓ`), let `A_s ⊆ B(Γ, σ)` be 3-AP-free of relative density
`≥ (1 - 1/200)α` and `A'_s ⊆ A_s ∩ B(Γ, σ₂)` of relative density `≥ α/2`, with `2^(-ℓ) ≤ α`,
`|B(Γ, σ)| ≥ 16 · 4^ℓ` and `|Γ| + kmM ℓ ≤ D`. Then there are `Γ'` with
`|Γ'| ≤ |Γ| + kmM ℓ`, a radius `ρ' ≤ σ₂` regular for `Γ'`, bounded below by
`kmR ℓ · σ₂/(512 J² kk J₀)`, and a 3-AP-free `A₂ ⊆ B(Γ', ρ')` of relative density
`≥ (1 + 1/2000)α`. -/
theorem km_after_recenter (ℓ : ℕ) (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {D J J₀ : ℕ} (hJ : 0 < J) (hJD : 9 * (D : ℝ) ≤ kmKap ℓ * J)
    (hJ₀ : 0 < J₀) (hJ₀D : 9 * (D : ℝ) ≤ kmKappa0 ℓ * J₀) (hΓD : Γ.card + kmM ℓ ≤ D)
    {σ σ₂ α : ℝ} (hσ₂ : 0 < σ₂) (hσ₂1 : σ₂ ≤ 1) (hσσ : σ₂ * (16 * J) < σ)
    (hregσ : IsRegularRadius Γ σ (σ / (2 * J)) (kmKap ℓ))
    (hregσ₂ : IsRegularRadius Γ σ₂ (σ₂ / (2 * J)) (kmKap ℓ))
    (As As' : Finset G) (hAs : ThreeAPFree (As : Set G)) (hAsB : As ⊆ bohr Γ σ)
    (hAs'A : As' ⊆ As) (hAs'B : As' ⊆ bohr Γ σ₂)
    (hαℓ : (1 / 2 : ℝ) ^ ℓ ≤ α)
    (h1 : (1 - 1 / 200) * α * (bohr Γ σ).card ≤ As.card)
    (h2 : 1 / 2 * α * (bohr Γ σ₂).card ≤ As'.card)
    (hsize : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ σ).card) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A₂ : Finset G), Γ'.card ≤ Γ.card + kmM ℓ ∧
      kmR ℓ * σ₂ / (512 * J ^ 2 * kmKK ℓ * J₀) ≤ ρ' ∧ ρ' ≤ σ₂ ∧
      IsRegularRadius Γ' ρ' (ρ' / (2 * J)) (kmKap ℓ) ∧ A₂ ⊆ bohr Γ' ρ' ∧
      ThreeAPFree (A₂ : Set G) ∧ (1 + 1 / 2000) * α * (bohr Γ' ρ').card ≤ A₂.card :=
  km_after_recenter_of ℓ hinj Γ hJ hJD hJ₀ (changSupply_of_regular ℓ hJ₀ hJ₀D) (kmR_pos ℓ)
    (kmR_le ℓ) (kmWidth0_nonneg ℓ) (km_width_le ℓ) hΓD hσ₂ hσ₂1 hσσ
    hregσ hregσ₂ As As' hAs hAsB hAs'A hAs'B hαℓ h1 h2 hsize

/-- The radius ratio of one full step with Chang radius `r`, `λ = r/(65536 J⁴ kk J₀)`. -/
noncomputable def kmLamW (r : ℝ) (ℓ J J₀ : ℕ) : ℝ := r / (65536 * (J : ℝ) ^ 4 * kmKK ℓ * J₀)

/-- The radius ratio of one full step, `λ = kmR ℓ/(65536 J⁴ kk J₀)`. -/
noncomputable def kmLam (ℓ J J₀ : ℕ) : ℝ := kmLamW (kmR ℓ) ℓ J J₀

omit [DecidableEq G] in
/-- **One full Kelley–Meka step on a regular Bohr set**, for any supply of local Chang radii
(`ChangSupply ℓ D J₀ r w`, with `w + M r ≤ 2^(-(ℓ+1))/400`). Let `B(Γ, ρ)` (`0 < ρ ≤ 1`) be
regular
(slack `ρ/(2J)`, constant `kmKap ℓ`), `A ⊆ B(Γ, ρ)` 3-AP-free of density `α ≥ 2^(-ℓ)`, with
`|B(Γ, ρ/(4J))| ≥ 16 · 4^ℓ` and `|Γ| + kmM ℓ ≤ D`. Then there is a regular `B(Γ', ρ')` with
`|Γ'| ≤ |Γ| + kmM ℓ`, `λρ ≤ ρ' ≤ ρ` (`λ = kmLamW r ℓ J J₀`), containing a 3-AP-free set of density
`≥ (1 + 1/2000)α`. -/
theorem km_full_step_of (ℓ : ℕ) (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {D J J₀ : ℕ} (hJ : 0 < J) (hJD : 9 * (D : ℝ) ≤ kmKap ℓ * J)
    (hJ₀ : 0 < J₀) {r w : ℝ} (hsup : ChangSupply (G := G) ℓ D J₀ r w) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hw0 : 0 ≤ w) (hw : w + kmM ℓ * r ≤ (1 / 2 : ℝ) ^ (ℓ + 1) / 400) (hΓD : Γ.card + kmM ℓ ≤ D)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hreg : IsRegularRadius Γ ρ (ρ / (2 * J)) (kmKap ℓ))
    (A : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hαℓ : (1 / 2 : ℝ) ^ ℓ ≤ (A.card : ℝ) / (bohr Γ ρ).card)
    (hsize : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ (ρ / (4 * J))).card) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A' : Finset G), Γ'.card ≤ Γ.card + kmM ℓ ∧
      kmLamW r ℓ J J₀ * ρ ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularRadius Γ' ρ' (ρ' / (2 * J)) (kmKap ℓ) ∧
      A' ⊆ bohr Γ' ρ' ∧ ThreeAPFree (A' : Set G) ∧
      (1 + 1 / 2000) * ((A.card : ℝ) / (bohr Γ ρ).card) ≤ (A'.card : ℝ) / (bohr Γ' ρ').card := by
  classical
  set α : ℝ := (A.card : ℝ) / (bohr Γ ρ).card with hαdef
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαℓ
  have hκ0 := kmKap_pos ℓ
  have hκ1 : kmKap ℓ ≤ 1 := (kmKap_le ℓ).trans (by norm_num)
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ₀r : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
  have hJ0 : (0 : ℝ) < J := by linarith
  obtain ⟨kk, hkkdef⟩ : ∃ kk : ℝ, kk = kmKK ℓ := ⟨_, rfl⟩
  have hkk : (1 : ℝ) ≤ kk := by rw [hkkdef]; exact_mod_cast kmKK_pos ℓ
  have hD : (Γ.card : ℝ) ≤ D := by exact_mod_cast (Nat.le_add_right _ _).trans hΓD
  have hΓJ : 9 * (Γ.card : ℝ) ≤ kmKap ℓ * J := by linarith
  obtain ⟨σ, hσ1, hσ2, hregσ⟩ := exists_isRegularRadius Γ (ρ := ρ / (4 * J)) (by positivity)
    hκ1 hJ hΓJ
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ1
  obtain ⟨σ₂, hσ₂1, hσ₂2, hregσ₂⟩ := exists_isRegularRadius Γ (ρ := σ / (32 * J))
    (by positivity) hκ1 hJ hΓJ
  have hσ₂0 : 0 < σ₂ := lt_of_lt_of_le (by positivity) hσ₂1
  have hσσ : σ₂ * (16 * J) < σ := by
    have h := hσ₂2
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)] at h
    linarith
  have hσρ : σ * (2 * J) < ρ := by
    have h := hσ2
    rw [mul_div_assoc', lt_div_iff₀ (by positivity)] at h
    linarith
  have hσ₂σ : σ₂ ≤ σ := by
    have : σ₂ ≤ σ₂ * (16 * J) := le_mul_of_one_le_right hσ₂0.le (by linarith)
    linarith
  have hσρ' : σ ≤ ρ := by
    have : σ ≤ σ * (2 * J) := le_mul_of_one_le_right hσ0.le (by linarith)
    linarith
  have hregρ : ((bohr Γ (ρ + σ)).card : ℝ) ≤ (1 + kmKap ℓ) * (bohr Γ ρ).card := by
    refine reg_le hreg ?_
    rw [le_div_iff₀ (by positivity)]; linarith
  have hnum : (1 / 2000 + kmKap ℓ) / (1 / 2000 + 1 / 200) + 2 * (1 / 2000 + kmKap ℓ) < 1 := by
    have h := kmKap_le ℓ
    have : (1 / 2000 + kmKap ℓ) / (1 / 2000 + 1 / 200) ≤
        (1 / 2000 + 1 / 4000) / (1 / 2000 + 1 / 200) :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    norm_num at this ⊢; linarith
  -- the lower bounds on the new radii
  have hJ2 : (0 : ℝ) < 128 * J ^ 2 := by positivity
  have hρσ₂ : ρ / (128 * J ^ 2) ≤ σ₂ := by
    rw [div_le_iff₀ hJ2]
    have h1 : σ ≤ σ₂ * (32 * J) := (div_le_iff₀ (by positivity)).1 hσ₂1
    have h2 : ρ ≤ σ * (4 * J) := (div_le_iff₀ (by positivity)).1 hσ1
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * J)
    nlinarith
  have hP : (0 : ℝ) < 512 * J ^ 2 * kk * J₀ := by
    have := mul_pos (by linarith : (0 : ℝ) < kk) (by positivity : (0 : ℝ) < 512 * J ^ 2)
    positivity
  have hlamc : kmLamW r ℓ J J₀ * ρ = r / (512 * J ^ 2 * kk * J₀) * (ρ / (128 * J ^ 2)) := by
    unfold kmLamW; rw [← hkkdef]; field_simp; ring
  have hc0 : 0 ≤ r / (512 * J ^ 2 * kk * J₀) := div_nonneg hr0.le hP.le
  have hc1 : r / (512 * J ^ 2 * kk * J₀) ≤ 1 := by
    rw [div_le_one hP]
    have e1 : (1 : ℝ) ≤ J ^ 2 := one_le_pow₀ hJr
    have e2 : (1 : ℝ) ≤ J ^ 2 * kk := one_le_mul_of_one_le_of_one_le e1 hkk
    have e3 : (1 : ℝ) ≤ J ^ 2 * kk * J₀ := one_le_mul_of_one_le_of_one_le e2 hJ₀r
    linarith [hr1]
  have hlam : kmLamW r ℓ J J₀ * ρ ≤ σ₂ := by
    rw [hlamc]
    have : 0 ≤ ρ / (128 * J ^ 2) := by positivity
    calc _ ≤ 1 * (ρ / (128 * J ^ 2)) := mul_le_mul_of_nonneg_right hc1 this
      _ ≤ σ₂ := by linarith
  have hlam' : kmLamW r ℓ J J₀ * ρ ≤ σ := hlam.trans hσ₂σ
  -- the translated pieces
  have key : ∀ (S : Finset G) (x : G), (cnt A S x : ℝ) = (S.filter fun s => x + s ∈ A).card :=
    fun _ _ => rfl
  rcases recenter_or_increment Γ hρ.le hσ₂0.le hσ₂σ A hAB hregρ hκ0.le
      (by norm_num : (0 : ℝ) < 1 / 2000) (by norm_num : (0 : ℝ) < 1 / 200) hnum with
    ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx1, hx2⟩
  · refine ⟨Γ, σ, (bohr Γ σ).filter fun s => x + s ∈ A, by omega, hlam', hσρ', hregσ,
      filter_subset _ _, threeAPFree_filter_add hA _ x, ?_⟩
    rw [le_div_iff₀ (by exact_mod_cast (bohr_nonempty Γ hσ0.le).card_pos), ← key]; exact hx
  · refine ⟨Γ, σ₂, (bohr Γ σ₂).filter fun s => x + s ∈ A, by omega, hlam, hσ₂σ.trans hσρ',
      hregσ₂, filter_subset _ _, threeAPFree_filter_add hA _ x, ?_⟩
    rw [le_div_iff₀ (by exact_mod_cast (bohr_nonempty Γ hσ₂0.le).card_pos), ← key]; exact hx
  · have hBσ₂ : (0 : ℝ) < (bohr Γ σ₂).card := by
      exact_mod_cast (bohr_nonempty Γ hσ₂0.le).card_pos
    have hsizeσ : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ σ).card :=
      hsize.trans (Nat.cast_le.2 (Finset.card_le_card (bohr_mono hσ1)))
    rw [key] at hx1 hx2
    obtain ⟨Γ', ρ', A₂, hΓ', hlow, hρ'σ₂, hreg', hA₂B, hA₂, hden⟩ := km_after_recenter_of ℓ hinj Γ
      hJ hJD hJ₀ hsup hr0 hr1 hw0 hw hΓD hσ₂0 (by linarith) hσσ hregσ hregσ₂
      ((bohr Γ σ).filter fun s => x + s ∈ A) ((bohr Γ σ₂).filter fun s => x + s ∈ A)
      (threeAPFree_filter_add hA _ x) (filter_subset _ _)
      (Finset.filter_subset_filter _ (bohr_mono hσ₂σ)) (filter_subset _ _) hαℓ hx1 hx2 hsizeσ
    refine ⟨Γ', ρ', A₂, hΓ', ?_, by linarith, hreg', hA₂B, hA₂, ?_⟩
    · rw [hlamc, ← hkkdef] at *
      calc _ ≤ r / (512 * J ^ 2 * kk * J₀) * σ₂ := mul_le_mul_of_nonneg_left hρσ₂ hc0
        _ = r * σ₂ / (512 * J ^ 2 * kk * J₀) := by ring
        _ ≤ ρ' := hlow
    · have hρ'0 : 0 < ρ' :=
        (div_pos (mul_pos hr0 hσ₂0) (by rw [← hkkdef]; exact hP)).trans_le hlow
      rw [le_div_iff₀ (by exact_mod_cast (bohr_nonempty Γ' hρ'0.le).card_pos)]; exact hden

omit [DecidableEq G] in
/-- **One full Kelley–Meka step on a regular Bohr set.** Let `B(Γ, ρ)` (`0 < ρ ≤ 1`) be regular
(slack `ρ/(2J)`, constant `kmKap ℓ`), `A ⊆ B(Γ, ρ)` 3-AP-free of density `α ≥ 2^(-ℓ)`, with
`|B(Γ, ρ/(4J))| ≥ 16 · 4^ℓ` and `|Γ| + kmM ℓ ≤ D`. Then there is a regular `B(Γ', ρ')` with
`|Γ'| ≤ |Γ| + kmM ℓ`, `λρ ≤ ρ' ≤ ρ` (`λ = kmLam ℓ J J₀`), containing a 3-AP-free set of density
`≥ (1 + 1/2000)α`. -/
theorem km_full_step (ℓ : ℕ) (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {D J J₀ : ℕ} (hJ : 0 < J) (hJD : 9 * (D : ℝ) ≤ kmKap ℓ * J)
    (hJ₀ : 0 < J₀) (hJ₀D : 9 * (D : ℝ) ≤ kmKappa0 ℓ * J₀) (hΓD : Γ.card + kmM ℓ ≤ D)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hreg : IsRegularRadius Γ ρ (ρ / (2 * J)) (kmKap ℓ))
    (A : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hαℓ : (1 / 2 : ℝ) ^ ℓ ≤ (A.card : ℝ) / (bohr Γ ρ).card)
    (hsize : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ (ρ / (4 * J))).card) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A' : Finset G), Γ'.card ≤ Γ.card + kmM ℓ ∧
      kmLam ℓ J J₀ * ρ ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularRadius Γ' ρ' (ρ' / (2 * J)) (kmKap ℓ) ∧
      A' ⊆ bohr Γ' ρ' ∧ ThreeAPFree (A' : Set G) ∧
      (1 + 1 / 2000) * ((A.card : ℝ) / (bohr Γ ρ).card) ≤ (A'.card : ℝ) / (bohr Γ' ρ').card :=
  km_full_step_of ℓ hinj Γ hJ hJD hJ₀ (changSupply_of_regular ℓ hJ₀ hJ₀D) (kmR_pos ℓ)
    (kmR_le ℓ) (kmWidth0_nonneg ℓ) (km_width_le ℓ) hΓD hρ hρ1 hreg A hA
    hAB hαℓ hsize

end Erdos142Lean.KelleyMeka
