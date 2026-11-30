/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.BootstrapRg
import Erdos142Lean.KelleyMeka.DeficitSteps
import Erdos142Lean.KelleyMeka.IteratedSift

/-!
# One localised step with iterated sifting and a deficit hypothesis (Raghavan)

`localized_increment_step_rg_d` is `localized_increment_step_rg` with the regularity of
`B(Γ, ρ)` replaced by the deficit bound `|A ∩ (B - x)| ≥ |A| - δ` (`DeficitSteps`).
`localized_increment_step_rg` is `localized_increment_step_bs` with the first sifted set refined
by `exists_iterated_sift` and the bootstrapping done by `relative_dense_translate_of_sift_rg`.
The Bohr-invariance error becomes `4 √((wd + M r)² + 4 ε'^(2kk))`: a bounded number `kk` of
convolution factors and bounded widths suffice, at the cost of a density factor
`(α^(n'+1)/4)^J₀` for the sifted set.

## Main results

* `Erdos142Lean.KelleyMeka.localized_increment_step_rg_d`
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 1000000 in
-- The statement carries many parameters; elaboration exceeds the default budget.
/-- **One localised Kelley–Meka step with iterated sifting (Raghavan).** The hypotheses are those
of `localized_increment_step_bs`, plus `(1/2)^(n'+1) ≤ ηs` and `1/α < 2^J₀`. After the first
sift, `J₀` further rounds of `exists_iterated_sift` (exponent `n' + 1`) cost a density factor
`(α^(n'+1)/4)^J₀`, and in the conclusion the Bohr-invariance error is
`4 √((wd + M r)² + 4ε'^(2kk))`, independent of `α`. -/
theorem localized_increment_step_rg_d
    (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' δ ε : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (hε : 0 < ε) (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hA'A : A' ⊆ A) (hA'σ : A' ⊆ bohr Γ σ) (hA' : A'.Nonempty)
    (hdef : ∀ x ∈ bohr Γ (4 * (σ' + σ)),
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x))
    (hδ : δ ≤ (A.card : ℝ) / 8)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card)
    (hη : 2 * δ / A.card ≤ ε / 8) (m : ℕ)
    (hεK : ε ^ (2 * m + 2) ≤ (A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * m + 2))
    {k p : ℕ} (hKk : 2 * m + 2 ≤ k) (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4)
    (hkp : 2 * k ≤ p) (hp : 64 * ((1 + ε / 4) ^ (2 * k) + 1) * (1 + ε / 4) ^ p ≤
      (ε / 2) ^ (2 * k) * (1 + 3 * ε / 8) ^ p)
    {ηs : ℝ} (hηs : 0 < ηs) (hpar : (1 + ε / 8) ^ p ≤ ηs * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p))
    (n' J₀ : ℕ) (hη' : (1 / 2 : ℝ) ^ (n' + 1) ≤ ηs)
    (hJ₀ : ((bohr Γ ρ).card : ℝ) / A.card < 2 ^ J₀)
    {ρ₀ t ε₁ q ε' wd r : ℝ} (hρ₀ : 0 ≤ ρ₀) (ht : 0 ≤ t) (hr : 0 ≤ r) (hwd : 0 ≤ wd)
    (kk : ℕ) (hkk : 1 ≤ kk)
    (hregD : ∀ ρ', (ρ' = σ' ∨ ρ' = σ' + σ) →
      ((bohr Γ (ρ' + t + kk * (ρ₀ + ρ₀))).card : ℝ) ≤ 2 * (bohr Γ ρ').card)
    (n : ℕ) (hε₁ : 0 < ε₁) (hq : 2 ≤ q)
    (hsmall : CSSampleBound n ε₁ q)
    (hε' : 0 < ε') (M : ℕ)
    (hM : 2 * log (4 * (8 / (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
      ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p) *
      ((((A.card : ℝ) / (bohr Γ ρ).card) ^ (n' + 1) / 4) ^ J₀))) ^ (n + 1)) < ε' ^ 2 * M)
    (hchang : ∀ Γ₀ : Finset (AddChar G ℂ), (∀ x, ((bohr Γ₀ x).card : ℝ) = (bohr Γ x).card) →
      LocalChangAt Γ₀ ρ₀ t r ε' wd M) :
    ∃ Γ' : Finset (AddChar G ℂ), Γ'.card ≤ Γ.card + M ∧
      ∀ B ⊆ bohr Γ' (min t r), B.Nonempty → ∃ A₂ ⊆ B, ThreeAPFree (A₂ : Set G) ∧
        (1 + ε / 8) * (1 - 4 * ηs - 2 * kk * ε₁ * (24 / (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
              ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p) *
              ((((A.card : ℝ) / (bohr Γ ρ).card) ^ (n' + 1) / 4) ^ J₀))) ^ (1 / q) -
          4 * √((wd + M * r) ^ 2 + 4 * ε' ^ (2 * kk))) *
          ((A.card : ℝ) / (bohr Γ ρ).card) * B.card ≤ A₂.card := by
  classical
  set Γh := halveChars hinj Γ with hΓh
  set α : ℝ := (A.card : ℝ) / (bohr Γ ρ).card with hα
  set Rp : ℝ := (1 + ε / 4) ^ p - (1 + ε / 8) ^ p with hRp
  have hcard : ∀ x, ((bohr Γh x).card : ℝ) = (bohr Γ x).card := fun x => by
    rw [hΓh, card_bohr_halve]
  obtain ⟨ρ', hρ', s, hs1, hs2⟩ := relative_sift_step_d hinj Γ hρ hσ hσ' hε A A' hA hAB hA'A hA'σ
    hA' hdef hδ hdense hη m hεK hKk hk hk4 hkp hp hηs hpar
  have hρ'0 : 0 ≤ ρ' := by rcases hρ' with rfl | rfl <;> linarith
  set D := bohr Γh ρ' with hD
  set A₀ := relSift A D s with hA₀
  have hA₀D : A₀ ⊆ D := relSift_subset A D s
  have hAne : A.Nonempty := hA'.mono hA'A
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hAne.card_pos
  have hB0 : (0 : ℝ) < (bohr Γ ρ).card := by
    obtain ⟨a, ha⟩ := hAne; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hAB ha⟩)
  have hα0 : 0 < α := div_pos hA0 hB0
  have hθp : 0 < (1 + ε / 8) ^ p := by positivity
  have hR : 0 < Rp := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hηs.le, h⟩)]
  set L := α ^ p * Rp with hL
  have hL0 : 0 < L := by positivity
  have hD0 : (0 : ℝ) < D.card := Nat.cast_pos.2 (bohr_nonempty _ hρ'0).card_pos
  have hA₀L : (D.card : ℝ) * L / 4 < A₀.card := hs1
  have hA₀ne : A₀.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast (by positivity : (0 : ℝ) < D.card * L / 4).trans hA₀L
  -- iterated sifting inside `A₀`
  have hcA : ((bohr Γ ρ).card : ℝ) / A.card ^ 2 * A.card = ((bohr Γ ρ).card : ℝ) / A.card := by
    field_simp
  have hθ1 : (1 : ℝ) ≤ 1 + ε / 8 := by linarith
  obtain ⟨A₁, hA₁A₀, θ', hθ', hA₁ne, hA₁card, hpb, hmavg⟩ :=
    exists_iterated_sift A hAne (c := ((bohr Γ ρ).card : ℝ) / A.card ^ 2) (θ₀ := 1 + ε / 8)
      (η := ηs) (by positivity) (by positivity) n' hη' J₀ A₀ (1 + ε / 8) le_rfl hA₀ne
      (by rw [hcA]; nlinarith [pow_pos (two_pos (α := ℝ)) J₀]) hs2
  have hA₁D : A₁ ⊆ D := hA₁A₀.trans hA₀D
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hB0]; exact_mod_cast card_le_card hAB
  set β := (α ^ (n' + 1) / 4) with hβ
  have hβ0 : 0 < β := by positivity
  have hβmin : β ≤ min 1 (((1 + ε / 8) / (((bohr Γ ρ).card : ℝ) / A.card ^ 2 * A.card)) ^
      (n' + 1) / 4) := by
    refine le_min ?_ ?_
    · have : α ^ (n' + 1) ≤ 1 := pow_le_one₀ hα0.le hα1
      rw [hβ]; linarith
    · rw [hcA, hβ]
      have e : (1 + ε / 8) / (((bohr Γ ρ).card : ℝ) / A.card) = (1 + ε / 8) * α := by
        rw [hα]; field_simp
      rw [e]
      gcongr
      nlinarith
  set L' := L * β ^ J₀ with hL'
  have hL0' : 0 < L' := by positivity
  have hA₁L : (D.card : ℝ) * L' / 4 ≤ A₁.card := by
    have h1 : (A₀.card : ℝ) * β ^ J₀ ≤ A₁.card :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0.le hβmin J₀)
        (Nat.cast_nonneg _)) hA₁card
    have h2 : (D.card : ℝ) * L / 4 * β ^ J₀ ≤ A₀.card * β ^ J₀ :=
      mul_le_mul_of_nonneg_right hA₀L.le (by positivity)
    calc (D.card : ℝ) * L' / 4 = (D.card : ℝ) * L / 4 * β ^ J₀ := by rw [hL']; ring
      _ ≤ _ := h2.trans h1
  have hA₁0 : (0 : ℝ) < A₁.card := Nat.cast_pos.2 hA₁ne.card_pos
  set Y := bohr Γh (ρ' + t + kk * (ρ₀ + ρ₀)) with hY
  have hYD : (Y.card : ℝ) ≤ 2 * D.card := by
    rw [hY, hD, hcard, hcard]; exact hregD ρ' hρ'
  have hYne : Y.Nonempty := bohr_nonempty _ (by positivity)
  set S₀ := bohr Γh ρ₀
  have hkkR : (1 : ℝ) ≤ kk := by exact_mod_cast hkk
  have hsum : A₁ + S₀ ⊆ Y := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    refine bohr_mono ?_ (add_mem_bohr (hA₁D ha) hb)
    have : ρ₀ ≤ (kk : ℝ) * (ρ₀ + ρ₀) := by
      have := mul_le_mul_of_nonneg_right hkkR (by linarith : (0 : ℝ) ≤ ρ₀ + ρ₀)
      linarith
    linarith
  have hM' : 2 * log (4 * (((A₁ + S₀).card : ℝ) / A₁.card) ^ (n + 1)) < ε' ^ 2 * M := by
    refine lt_of_le_of_lt ?_ hM
    have hpos : (0 : ℝ) < ((A₁ + S₀).card : ℝ) / A₁.card := by
      have : (A₁ + S₀).Nonempty := hA₁ne.add (bohr_nonempty _ hρ₀)
      exact div_pos (Nat.cast_pos.2 this.card_pos) hA₁0
    have hle : ((A₁ + S₀).card : ℝ) / A₁.card ≤ 8 / L' := by
      rw [div_le_div_iff₀ hA₁0 hL0']
      have h1 : ((A₁ + S₀).card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card hsum
      have h2 : ((A₁ + S₀).card : ℝ) * L' ≤ 2 * D.card * L' :=
        mul_le_mul_of_nonneg_right (h1.trans hYD) hL0'.le
      have h3 : (D.card : ℝ) * L' ≤ 4 * A₁.card := by linarith
      linarith
    have := log_le_log (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpos.le hle (n + 1)) (by norm_num : (0 : ℝ) ≤ 4))
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hZ : ∀ z ∈ D, ∀ j ≤ kk, ∀ v ∈ j • (S₀ - S₀), z - v ∈ Y := by
    intro z hz j hj v hv
    have hv' : v ∈ bohr Γh (kk * (ρ₀ + ρ₀)) :=
      bohr_mono (by gcongr) (nsmul_sub_bohr_subset Γh ρ₀ j hv)
    exact bohr_mono (by linarith) (sub_mem_bohr hz hv')
  obtain ⟨Λ, hΛ, hBall⟩ := relative_dense_translate_of_sift_rg A A₁ D Y hAne hA₁ne hA₁D
    hYne (θ := θ') (D₀ := (bohr Γ ρ).card) (by linarith) hB0 hpb
    Γh hρ₀ n hε₁ hq hsmall hε' M hM' (hchang Γh hcard) kk hZ (Cm := 4) hmavg
  refine ⟨Γh ∪ Λ, ?_, fun Bs hBsub hBne => ?_⟩
  · calc (Γh ∪ Λ).card ≤ Γh.card + Λ.card := card_union_le _ _
      _ ≤ Γ.card + M := by
        have : Γh.card ≤ Γ.card := card_halveChars_le hinj Γ
        omega
  obtain ⟨w, y, hy, h⟩ := hBall Bs hBsub hBne
  refine ⟨Bs.filter fun b => y + w - b ∈ A, Finset.filter_subset _ _,
    threeAPFree_filter_sub hA Bs (y + w), ?_⟩
  have hcnt : ((Bs.image fun b => w - b).filter fun z => y + z ∈ A).card =
      (Bs.filter fun b => y + w - b ∈ A).card := by
    rw [Finset.filter_image, card_image_of_injective _ sub_right_injective]
    congr 1; ext b; simp [add_sub_assoc]
  have hcntR : (((Bs.image fun b => w - b).filter fun z => y + z ∈ A).card : ℝ) =
      ((Bs.filter fun b => y + w - b ∈ A).card : ℝ) := congrArg _ hcnt
  -- compare the error terms
  have hq0 : 0 < 1 / q := one_div_pos.2 (by linarith)
  have hE1 : (3 * (Y.card : ℝ)) ^ (1 / q) * (A₁.card : ℝ) ^ (-(1 / q)) ≤
      (24 / L') ^ (1 / q) := by
    refine rpow_mul_rpow_neg_le (by positivity) hA₁0 hq0 ?_
    rw [div_le_div_iff₀ hA₁0 hL0']
    have : (Y.card : ℝ) * L' ≤ 2 * D.card * L' := mul_le_mul_of_nonneg_right hYD hL0'.le
    linarith
  have hCS : (kk : ℝ) * ((3 * Y.card) ^ (1 / q) * (2 * ε₁)) * (A₁.card : ℝ) ^ (-(1 / q)) ≤
      2 * kk * ε₁ * (24 / L') ^ (1 / q) := by
    have := mul_le_mul_of_nonneg_left hE1 (by positivity : (0 : ℝ) ≤ 2 * kk * ε₁)
    calc _ = 2 * kk * ε₁ * ((3 * (Y.card : ℝ)) ^ (1 / q) * (A₁.card : ℝ) ^ (-(1 / q))) := by
          ring
      _ ≤ _ := this
  have hV : √((wd + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * kk)) ≤
      √((wd + M * r) ^ 2 + 4 * ε' ^ (2 * kk)) :=
    Real.sqrt_le_sqrt (sq_add_mul_le hΛ hwd hr)
  have hBs : (0 : ℝ) ≤ Bs.card := Nat.cast_nonneg _
  set X := 1 - 4 * ηs - 2 * kk * ε₁ * (24 / L') ^ (1 / q) -
    4 * √((wd + M * r) ^ 2 + 4 * ε' ^ (2 * kk)) with hX
  set X' := 1 - 4 * ηs - (kk : ℝ) * ((3 * Y.card) ^ (1 / q) * (2 * ε₁)) *
    (A₁.card : ℝ) ^ (-(1 / q)) - 4 * √((wd + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * kk)) with hX'
  have hXX : X ≤ X' := by rw [hX, hX']; linarith
  have hh : θ' * X' * α * Bs.card ≤ ((Bs.filter fun b => y + w - b ∈ A).card : ℝ) := by
    rw [← hcntR]; refine le_trans (le_of_eq ?_) h; rw [hX', hα]; ring
  have hαB : 0 ≤ α * Bs.card := by positivity
  by_cases hX0 : 0 ≤ X
  · have h1 : (1 + ε / 8) * X ≤ θ' * X' := by
      calc (1 + ε / 8) * X ≤ θ' * X := mul_le_mul_of_nonneg_right hθ' hX0
        _ ≤ θ' * X' := mul_le_mul_of_nonneg_left hXX (by linarith)
    calc (1 + ε / 8) * X * α * Bs.card = (1 + ε / 8) * X * (α * Bs.card) := by ring
      _ ≤ θ' * X' * (α * Bs.card) := mul_le_mul_of_nonneg_right h1 hαB
      _ = θ' * X' * α * Bs.card := by ring
      _ ≤ _ := hh
  · push Not at hX0
    have h2 : (1 + ε / 8) * X * α * Bs.card ≤ 0 := by
      have : (1 + ε / 8) * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hX0.le
      calc (1 + ε / 8) * X * α * Bs.card = ((1 + ε / 8) * X) * (α * Bs.card) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hαB
    have h3 : (0 : ℝ) ≤ ((Bs.filter fun b => y + w - b ∈ A).card : ℝ) := Nat.cast_nonneg _
    linarith

end Erdos142Lean.KelleyMeka
