/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.RelativeStep4

/-!
# One Kelley–Meka step relative to a Bohr set

Chains `relative_sift_step` (two-scale Hölder, unbalancing, relative sifting) with
`relative_dense_translate_of_sift` (local almost periodicity, dense translate). All regions
are explicit Bohr sets in the halved frequencies `Γ^{1/2}`; the almost-periodicity rank
bound only sees `|A₁ + B(Γ^{1/2}, ρ₀)|/|A₁| ≤ |B(Γ^{1/2}, σ' + σ + ρ₀)|/(lower bound on |A₁|)`.
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **One full Kelley–Meka step relative to a Bohr set.** Let `A ⊆ B = B(Γ, ρ)` be 3-AP-free
with density `α`, `B` regular to scale `4(σ' + σ)`, `A' ⊆ A ∩ B(Γ, σ)`, and let the numeric
parameter conditions of steps 1–4 hold (`hεK`, `hp`, `hpar`, `hsmall`, `hM`, `hηM`). Then
there are `ρ' ∈ {σ', σ' + σ}`, a sifted set `A₁ ⊆ D = B(Γ^{1/2}, ρ')` with
`|A₁| > |D|α^p((1 + ε/4)^p - (1 + ε/8)^p)/4`, frequencies `Λ` with `|Λ| < M`, and `y ∈ A`, `w`
such that, for `B* = B(Γ^{1/2} ∪ Λ, min t r)`,
`|A ∩ (y + (w - B*))| ≥ (1 + ε/8)(1 - 4ηₛ - E)α|B*|`, where `E` is the almost-periodicity
error (Croot–Sisask, local Chang and local Bohr invariance) measured against the Bohr regions
`Y = B(Γ^{1/2}, ρ' + t + 2kk ρ₀)` and `W = B(Γ^{1/2}, 2ρ')`, never against `|G|`. -/
theorem relative_increment_step [DecidableEq (AddChar G ℂ)]
    (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' κ ε : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (hε : 0 < ε) (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hA'A : A' ⊆ A) (hA'σ : A' ⊆ bohr Γ σ) (hA' : A'.Nonempty)
    (hreg : ((bohr Γ (ρ + 4 * (σ' + σ))).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hκ : κ ≤ (A.card : ℝ) / (bohr Γ ρ).card / 8)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card)
    (hη : 2 * κ * (bohr Γ ρ).card / A.card ≤ ε / 8) (m : ℕ)
    (hεK : ε ^ (2 * m + 2) ≤ (A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * m + 2))
    {k p : ℕ} (hKk : 2 * m + 2 ≤ k) (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4)
    (hkp : 2 * k ≤ p) (hp : 64 * ((1 + ε / 4) ^ (2 * k) + 1) * (1 + ε / 4) ^ p ≤
      (ε / 2) ^ (2 * k) * (1 + 3 * ε / 8) ^ p)
    {ηs : ℝ} (hηs : 0 < ηs) (hpar : (1 + ε / 8) ^ p ≤ ηs * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p))
    {ρ₀ t κ₀ ε₁ q ε' η r : ℝ} (hρ₀ : 0 ≤ ρ₀) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hreg₀ : ((bohr (halveChars hinj Γ) (ρ₀ + t)).card : ℝ) ≤
      (1 + κ₀) * (bohr (halveChars hinj Γ) ρ₀).card)
    (n : ℕ) (hε₁ : 0 < ε₁) (hq : 2 ≤ q)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε₁ ^ 2 / 2)) ≤ (2 * ε₁) ^ q)
    (hε' : 0 < ε') (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * log (4 * (((bohr (halveChars hinj Γ) (σ' + σ + ρ₀)).card : ℝ) /
      (((bohr (halveChars hinj Γ) σ').card : ℝ) * (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
        ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4)) ^ (n + 1)) < ε' ^ 2 * M)
    (hηM : η * exp (ε' * M) ≤ 1) (kk : ℕ) :
    ∃ ρ', (ρ' = σ' ∨ ρ' = σ' + σ) ∧ ∃ A₁ ⊆ bohr (halveChars hinj Γ) ρ',
      ((bohr (halveChars hinj Γ) ρ').card : ℝ) * (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
          ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4 < A₁.card ∧
      ∃ Λ : Finset (AddChar G ℂ), Λ.card < M ∧ ∃ w : G, ∃ y ∈ A,
        (1 + ε / 8) * (1 - 4 * ηs -
          (2 * (kk * ((3 * (bohr (halveChars hinj Γ) (ρ' + t + kk * (ρ₀ + ρ₀))).card) ^ (1 / q) *
            (2 * ε₁))) + (((2 * κ₀ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * kk)) *
              (((univ.filter (fun x => ((bohr Γ ρ).card : ℝ) / (A.card : ℝ) ^ 2 *
                autocorrR (indR A) x ≤ 1 + ε / 8))ᶜ ∩
                  bohr (halveChars hinj Γ) (ρ' + ρ')).card)) ^ (1 / q)) *
            (A₁.card : ℝ) ^ (-(1 / q))) * ((A.card : ℝ) / (bohr Γ ρ).card) *
          (bohr (halveChars hinj Γ ∪ Λ) (min t r)).card ≤
        (((bohr (halveChars hinj Γ ∪ Λ) (min t r)).image fun b => w - b).filter
          fun z => y + z ∈ A).card := by
  set Γh := halveChars hinj Γ with hΓh
  obtain ⟨ρ', hρ', s, hs1, hs2⟩ := relative_sift_step hinj Γ hρ hσ hσ' hε A A' hA hAB hA'A hA'σ
    hA' hreg hκ hdense hη m hεK hKk hk hk4 hkp hp hηs hpar
  have hρ'0 : 0 ≤ ρ' := by rcases hρ' with rfl | rfl <;> linarith
  have hρ'le : ρ' ≤ σ' + σ := by rcases hρ' with rfl | rfl <;> linarith
  have hρ'ge : σ' ≤ ρ' := by rcases hρ' with rfl | rfl <;> linarith
  set D := bohr Γh ρ' with hD
  set A₁ := relSift A D s with hA₁
  have hA₁D : A₁ ⊆ D := relSift_subset A D s
  refine ⟨ρ', hρ', A₁, hA₁D, hs1, ?_⟩
  have hAne : A.Nonempty := hA'.mono hA'A
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hAne.card_pos
  have hB0 : (0 : ℝ) < (bohr Γ ρ).card := by
    obtain ⟨a, ha⟩ := hAne; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hAB ha⟩)
  have hθp : 0 < (1 + ε / 8) ^ p := by positivity
  have hR : 0 < (1 + ε / 4) ^ p - (1 + ε / 8) ^ p := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_iff.2 (Or.inl ⟨hηs.le, h⟩)]
  have hL : 0 < ((bohr Γh σ').card : ℝ) * (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
      ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4 := by
    have : (0 : ℝ) < (bohr Γh σ').card := Nat.cast_pos.2 (bohr_nonempty _ hσ').card_pos
    positivity
  have hLle : ((bohr Γh σ').card : ℝ) * (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
      ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4 ≤ (A₁.card : ℝ) := by
    refine le_trans ?_ hs1.le
    have : ((bohr Γh σ').card : ℝ) ≤ D.card := by exact_mod_cast card_le_card (bohr_mono hρ'ge)
    have : 0 ≤ ((A.card : ℝ) / (bohr Γ ρ).card) ^ p * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p) :=
      by positivity
    gcongr
  have hA₁ne : A₁.Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hL.trans_le hLle
  set S₀ := bohr Γh ρ₀
  have hsum : A₁ + S₀ ⊆ bohr Γh (σ' + σ + ρ₀) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hx
    exact bohr_mono (by linarith) (add_mem_bohr (hA₁D ha) hb)
  have hM' : 2 * log (4 * (((A₁ + S₀).card : ℝ) / A₁.card) ^ (n + 1)) < ε' ^ 2 * M := by
    refine lt_of_le_of_lt ?_ hM
    have hpos : (0 : ℝ) < ((A₁ + S₀).card : ℝ) / A₁.card := by
      have : (A₁ + S₀).Nonempty := hA₁ne.add (bohr_nonempty _ hρ₀)
      exact div_pos (Nat.cast_pos.2 this.card_pos) (Nat.cast_pos.2 hA₁ne.card_pos)
    have hle : ((A₁ + S₀).card : ℝ) / A₁.card ≤ ((bohr Γh (σ' + σ + ρ₀)).card : ℝ) /
        (((bohr Γh σ').card : ℝ) * (((A.card : ℝ) / (bohr Γ ρ).card) ^ p *
          ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) / 4) :=
      div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast card_le_card hsum) hL hLle
    have := log_le_log (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpos.le hle (n + 1)) (by norm_num : (0 : ℝ) ≤ 4))
    linarith
  set Y := bohr Γh (ρ' + t + kk * (ρ₀ + ρ₀)) with hY
  have hYne : Y.Nonempty := bohr_nonempty _ (by positivity)
  have hZ : ∀ z ∈ D, ∀ y ∈ bohr Γh t, ∀ j ≤ kk, ∀ v ∈ j • (S₀ - S₀),
      z - v ∈ Y ∧ z - y - v ∈ Y := by
    intro z hz y hy j hj v hv
    have hv' : v ∈ bohr Γh (kk * (ρ₀ + ρ₀)) :=
      bohr_mono (by gcongr) (nsmul_sub_bohr_subset Γh ρ₀ j hv)
    exact ⟨bohr_mono (by linarith) (sub_mem_bohr hz hv'),
      sub_mem_bohr (sub_mem_bohr hz hy) hv'⟩
  have hW : ∀ a ∈ A₁, ∀ b ∈ A₁, b - a ∈ bohr Γh (ρ' + ρ') := fun a ha b hb =>
    sub_mem_bohr (hA₁D hb) (hA₁D ha)
  obtain ⟨Λ, hΛ, w, y, hy, h⟩ := relative_dense_translate_of_sift A A₁ D Y hAne hA₁ne hA₁D hYne
    (θ := 1 + ε / 8) (D₀ := (bohr Γ ρ).card) (by positivity) hB0 (bohr Γh (ρ' + ρ')) hW hs2
    Γh hρ₀ ht hr hreg₀ n hε₁ hq hsmall hε' hη0 hη1 M hM' hηM kk hZ
  exact ⟨Λ, hΛ, w, y, hy, h⟩

end Erdos142Lean.KelleyMeka
