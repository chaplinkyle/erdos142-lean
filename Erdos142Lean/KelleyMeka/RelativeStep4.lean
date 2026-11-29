/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.RelativeSiftStep
import Erdos142Lean.KelleyMeka.LocalStep

/-!
# Kelley–Meka step 4 relative to a Bohr set

From a sifted set with few differences in the low level set `T` of `1_A ∘ 1_A`, local
almost periodicity (`local_dense_translate_of_correlation`) gives a Bohr set `B*` most of
whose translate lies in `Tᶜ`, and hence a translate of `B*` on which `A` is denser.
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Few differences in `T` give correlation with `Tᶜ`:
`∑_{x ∈ A₁} (μ_{A₁} ∗ 1_{Tᶜ})(x) ≥ (1 - 4η)|A₁|`. -/
lemma sum_avgConv_compl_ge (A₁ T : Finset G) (hA₁ : A₁.Nonempty) {η : ℝ}
    (hpairs : ∑ a ∈ A₁, ∑ b ∈ A₁, (if b - a ∈ T then (1 : ℝ) else 0) <
      4 * η * (A₁.card : ℝ) ^ 2) :
    (1 - 4 * η) * A₁.card ≤ ∑ x ∈ A₁, avgConv A₁ (indR Tᶜ) x := by
  have hA0 : (0 : ℝ) < A₁.card := Nat.cast_pos.2 hA₁.card_pos
  have e : ∑ x ∈ A₁, avgConv A₁ (indR Tᶜ) x =
      ((A₁.card : ℝ) ^ 2 - ∑ a ∈ A₁, ∑ b ∈ A₁, (if b - a ∈ T then (1 : ℝ) else 0)) / A₁.card := by
    simp only [avgConv, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm (s := A₁) (t := A₁) (f := fun a b => if b - a ∈ T then (1 : ℝ) else 0)]
    have : ∀ x b, indR Tᶜ (x - b) = 1 - (if x - b ∈ T then (1 : ℝ) else 0) := fun x b => by
      by_cases h : x - b ∈ T <;> simp [indR, h]
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  rw [e, le_div_iff₀ hA0]
  nlinarith

/-- Restricting `Tᶜ` to a set `W` containing all differences of `A₁` keeps the correlation:
`∑_{x ∈ A₁} (μ_{A₁} ∗ 1_{Tᶜ ∩ W})(x) ≥ (1 - 4η)|A₁|`. -/
lemma sum_avgConv_compl_inter_ge (A₁ T W : Finset G) (hA₁ : A₁.Nonempty) {η : ℝ}
    (hW : ∀ a ∈ A₁, ∀ b ∈ A₁, b - a ∈ W)
    (hpairs : ∑ a ∈ A₁, ∑ b ∈ A₁, (if b - a ∈ T then (1 : ℝ) else 0) <
      4 * η * (A₁.card : ℝ) ^ 2) :
    (1 - 4 * η) * A₁.card ≤ ∑ x ∈ A₁, avgConv A₁ (indR (Tᶜ ∩ W)) x := by
  refine (sum_avgConv_compl_ge A₁ T hA₁ hpairs).trans_eq (Finset.sum_congr rfl fun x hx => ?_)
  simp only [avgConv]
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  have := hW b hb x hx
  by_cases h : x - b ∈ T <;> simp [indR, h, this]

/-- `j • (B(Γ, ρ) - B(Γ, ρ)) ⊆ B(Γ, j(ρ + ρ))`. -/
lemma nsmul_sub_bohr_subset (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (j : ℕ) :
    j • (bohr Γ ρ - bohr Γ ρ) ⊆ bohr Γ (j * (ρ + ρ)) := by
  induction j with
  | zero =>
    intro v hv
    rw [zero_nsmul, Finset.mem_zero] at hv
    subst hv; simpa using zero_mem_bohr Γ (le_refl (0 : ℝ))
  | succ j ih =>
    intro v hv
    rw [succ_nsmul, Finset.mem_add] at hv
    obtain ⟨a, ha, b, hb, rfl⟩ := hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.1 hb
    have := add_mem_bohr (ih ha) (sub_mem_bohr hx hy)
    convert this using 2; push_cast; ring

/-- **Level set to dense translate.** If a `(1 - δ)` fraction of `b ∈ B*` has
`w - b ∈ {θ < D/|A|² (1_A ∘ 1_A)}`, then some `y ∈ A` has
`|{z ∈ w - B* : y + z ∈ A}| ≥ θ(1 - δ)(|A|/D)|B*|`. -/
lemma exists_translate_of_levelSet_sub (A Bs : Finset G) (hA : A.Nonempty) {θ δ D : ℝ}
    (hθ : 0 ≤ θ) (hD : 0 < D) (w : G)
    (hw : (1 - δ) * Bs.card ≤ ((Bs.filter fun b =>
      w - b ∈ univ.filter (fun z => θ < D / (A.card : ℝ) ^ 2 * autocorrR (indR A) z)).card : ℝ)) :
    ∃ y ∈ A, θ * (1 - δ) * ((A.card : ℝ) / D) * Bs.card ≤
      ((Bs.image fun b => w - b).filter fun z => y + z ∈ A).card := by
  have hinj : Function.Injective fun b : G => w - b := sub_right_injective
  have hcard : (Bs.image fun b => w - b).card = Bs.card := card_image_of_injective _ hinj
  have hS : (1 - δ) * ((Bs.image fun b => w - b).card : ℝ) ≤
      (((Bs.image fun b => w - b).filter fun z =>
        θ ≤ D / (A.card : ℝ) ^ 2 * autocorrR (indR A) z).card : ℝ) := by
    rw [hcard]
    refine hw.trans ?_
    rw [← card_image_of_injective _ hinj]
    refine Nat.cast_le.2 (Finset.card_le_card fun z hz => ?_)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hbB, hbS⟩ := Finset.mem_filter.1 hb
    exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hbB, (Finset.mem_filter.1 hbS).2.le⟩
  obtain ⟨y, hy, h⟩ := exists_dense_translate_of_levelSet_rel A _ hA hθ hD hS
  exact ⟨y, hy, by rwa [hcard] at h⟩

/-- **Relative step 4: dense translate from a sifted set.** Let `A₁ ⊆ Z` be nonempty with
fewer than `4ηₛ|A₁|²` pairs whose difference lies in `T = {D₀/|A|² (1_A ∘ 1_A) ≤ θ}`, and
let `W` contain `A₁ - A₁` (so the almost-periodicity cost sees only `|Tᶜ ∩ W|`). Under
the hypotheses of `local_dense_translate_of_correlation`, there are `Λ` (`|Λ| < M`), `w` and
`y ∈ A` such that `B* = B(Γ₀ ∪ Λ, min s r)` satisfies
`|A ∩ (y + (w - B*))| ≥ θ(1 - 4ηₛ - E|A₁|^(-1/q))(|A|/D₀)|B*|`. -/
theorem relative_dense_translate_of_sift [DecidableEq (AddChar G ℂ)]
    (A A₁ Z Y : Finset G) (hA : A.Nonempty) (hA₁ : A₁.Nonempty) (hA₁Z : A₁ ⊆ Z)
    (hY : Y.Nonempty) {θ D₀ ηs : ℝ} (hθ : 0 ≤ θ) (hD₀ : 0 < D₀) (W : Finset G)
    (hW : ∀ a ∈ A₁, ∀ b ∈ A₁, b - a ∈ W)
    (hpairs : ∑ a ∈ A₁, ∑ b ∈ A₁, (if b - a ∈ univ.filter (fun x =>
      D₀ / (A.card : ℝ) ^ 2 * autocorrR (indR A) x ≤ θ) then (1 : ℝ) else 0) <
        4 * ηs * (A₁.card : ℝ) ^ 2)
    (Γ₀ : Finset (AddChar G ℂ)) {ρ s κ ε q ε' η r : ℝ} (hρ : 0 ≤ ρ)
    (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hreg : ((bohr Γ₀ (ρ + s)).card : ℝ) ≤ (1 + κ) * (bohr Γ₀ ρ).card) (n : ℕ) (hε : 0 < ε)
    (hq : 2 ≤ q) (hsmall : 4 * Real.exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ q)
    (hε' : 0 < ε') (hη0 : 0 < η) (hη1 : η < 1) (M : ℕ)
    (hM : 2 * Real.log (4 * (((A₁ + bohr Γ₀ ρ).card : ℝ) / A₁.card) ^ (n + 1)) < ε' ^ 2 * M)
    (hηM : η * Real.exp (ε' * M) ≤ 1) (k : ℕ)
    (hZ : ∀ z ∈ Z, ∀ y ∈ bohr Γ₀ s, ∀ j ≤ k, ∀ v ∈ j • (bohr Γ₀ ρ - bohr Γ₀ ρ),
      z - v ∈ Y ∧ z - y - v ∈ Y) :
    ∃ Λ : Finset (AddChar G ℂ), Λ.card < M ∧ ∃ w : G, ∃ y ∈ A,
      θ * (1 - 4 * ηs - (2 * (k * ((3 * Y.card) ^ (1 / q) * (2 * ε))) +
          (((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k)) *
            (((univ.filter (fun x => D₀ / (A.card : ℝ) ^ 2 * autocorrR (indR A) x ≤ θ))ᶜ ∩
              W).card)) ^
              (1 / q)) * (A₁.card : ℝ) ^ (-(1 / q))) * ((A.card : ℝ) / D₀) *
        (bohr (Γ₀ ∪ Λ) (min s r)).card ≤
      (((bohr (Γ₀ ∪ Λ) (min s r)).image fun b => w - b).filter fun z => y + z ∈ A).card := by
  set T := univ.filter (fun x => D₀ / (A.card : ℝ) ^ 2 * autocorrR (indR A) x ≤ θ) with hT
  have hcorr := sum_avgConv_compl_inter_ge A₁ T W hA₁ hW hpairs
  obtain ⟨Λ, hΛ, w, hw⟩ := local_dense_translate_of_correlation A₁ A₁ (Tᶜ ∩ W) Z Y hA₁ hA₁ hA₁Z hY
    Γ₀ hρ hs hr hreg n hε hq hsmall hε' hη0 hη1 M hM hηM k hZ hcorr
  refine ⟨Λ, hΛ, w, ?_⟩
  set E' := (2 * (k * ((3 * Y.card) ^ (1 / q) * (2 * ε))) +
    (((2 * κ / η + Λ.card * r) ^ 2 + 4 * ε' ^ (2 * k)) * ((Tᶜ ∩ W).card : ℝ)) ^ (1 / q)) *
      (A₁.card : ℝ) ^ (-(1 / q)) with hE'
  have hTc : Tᶜ ∩ W ⊆ univ.filter (fun z => θ < D₀ / (A.card : ℝ) ^ 2 * autocorrR (indR A) z) := by
    intro z hz; simpa [hT] using (Finset.mem_inter.1 hz).1
  have hw2 : (1 - (4 * ηs + E')) * (bohr (Γ₀ ∪ Λ) (min s r)).card ≤
      (((bohr (Γ₀ ∪ Λ) (min s r)).filter fun b => w - b ∈
        univ.filter (fun z => θ < D₀ / (A.card : ℝ) ^ 2 * autocorrR (indR A) z)).card : ℝ) := by
    refine le_trans (by linarith) (Nat.cast_le.2 (Finset.card_le_card fun b hb => ?_))
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
    exact Finset.mem_filter.2 ⟨hb1, hTc hb2⟩
  obtain ⟨y, hy, h⟩ := exists_translate_of_levelSet_sub A _ hA hθ hD₀ w hw2
  refine ⟨y, hy, ?_⟩
  rw [show 1 - 4 * ηs - E' = 1 - (4 * ηs + E') by ring]
  exact h

end Erdos142Lean.KelleyMeka
