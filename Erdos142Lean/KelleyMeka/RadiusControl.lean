/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.FullStep7
import Erdos142Lean.KelleyMeka.LocalizedStepRgD

/-!
# Radius control (after Raghavan)

The regularity loss in a Kelley–Meka step is `|A ∩ (B - x)| ≥ |A| - κ|B|`, which forces the
regularity constant `κ` (and hence the radius ratio) to be `O(α)`. Following Raghavan
(arXiv:2603.27045, Lemma 4.4), if no translate of a smaller Bohr set `B(Γ, t)` contains `A` with
density `≥ 2α` (otherwise there is a density increment by a factor `2`), the boundary of `B`
contains at most `O(κ α |B|)` elements of `A` (`deficit_of_linf`), so a constant `κ` suffices.
This needs regularity on both sides of the radius (`exists_isRegularRadius2`).

## Main results

* `Erdos142Lean.KelleyMeka.exists_isRegularRadius2`
* `Erdos142Lean.KelleyMeka.deficit_of_linf`
* `Erdos142Lean.KelleyMeka.km_core_step_gen6`
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- **Two-sided regular radius.** For `ρ > 0` and `J ≥ 9|Γ|/κ` there is `ρ₁ ∈ [ρ, 2ρ)` with
`|B(Γ, ρ₁ + ρ₁/(4J))| ≤ (1 + κ)|B(Γ, ρ₁)|` and `|B(Γ, ρ₁)| ≤ (1 + κ)|B(Γ, ρ₁ - ρ₁/(4J))|`. -/
theorem exists_isRegularRadius2 (Γ : Finset (AddChar G ℂ)) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ1 : κ ≤ 1)
    {J : ℕ} (hJ : 0 < J) (hΓJ : 9 * (Γ.card : ℝ) ≤ κ * J) :
    ∃ ρ₁ : ℝ, ρ ≤ ρ₁ ∧ ρ₁ < 2 * ρ ∧ IsRegularRadius Γ ρ₁ (ρ₁ / (4 * J)) κ ∧
      ((bohr Γ ρ₁).card : ℝ) ≤ (1 + κ) * (bohr Γ (ρ₁ - ρ₁ / (4 * J))).card := by
  classical
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hdJ : 9 * Γ.card ≤ J := by
    have : (9 * Γ.card : ℝ) ≤ J := by nlinarith
    exact_mod_cast this
  obtain ⟨j, hj, h⟩ := exists_regular_radius Γ hρ hJ
  have hjR : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
  have h81 := rpow_81_le Γ.card J hJ hdJ
  have hκ' : 1 + 9 * (Γ.card : ℝ) / J ≤ 1 + κ := by
    rw [add_le_add_iff_left, div_le_iff₀ hJR]; linarith
  set ρ₁ := ρ * (1 + j / J) + ρ / (2 * J) with hρ₁
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hlo : ρ ≤ ρ₁ := by
    rw [hρ₁]; have : 0 ≤ ρ * (j / J) := by positivity
    have : 0 ≤ ρ / (2 * J) := by positivity
    nlinarith
  have hhi : ρ₁ < 2 * ρ := by
    rw [hρ₁]
    have e : ρ * (1 + j / J) + ρ / (2 * J) = ρ + ρ * ((j + 1 / 2) / J) := by field_simp; ring
    rw [e]
    have : (j + 1 / 2 : ℝ) / J < 1 := by rw [div_lt_one hJR]; linarith
    nlinarith
  have hs : ρ₁ / (4 * J) ≤ ρ / (2 * J) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hup : ρ₁ + ρ₁ / (4 * J) ≤ ρ * (1 + (j + 1 : ℕ) / J) := by
    have e : ρ * (1 + (j + 1 : ℕ) / J) = ρ₁ + ρ / (2 * J) := by
      rw [hρ₁]; push_cast; field_simp; ring
    linarith
  have hdn : ρ * (1 + j / J) ≤ ρ₁ - ρ₁ / (4 * J) := by
    have e : ρ * (1 + j / J) = ρ₁ - ρ / (2 * J) := by rw [hρ₁]; ring
    linarith
  have hB0 : (0 : ℝ) ≤ (bohr Γ (ρ * (1 + j / J))).card := Nat.cast_nonneg _
  have key : ((bohr Γ (ρ₁ + ρ₁ / (4 * J))).card : ℝ) ≤
      (1 + κ) * (bohr Γ (ρ₁ - ρ₁ / (4 * J))).card := by
    calc ((bohr Γ (ρ₁ + ρ₁ / (4 * J))).card : ℝ)
        ≤ (bohr Γ (ρ * (1 + (j + 1 : ℕ) / J))).card :=
          Nat.cast_le.2 (Finset.card_le_card (bohr_mono hup))
      _ ≤ ((81 : ℝ) ^ Γ.card) ^ ((J : ℝ)⁻¹) * (bohr Γ (ρ * (1 + j / J))).card := h
      _ ≤ (1 + κ) * (bohr Γ (ρ * (1 + j / J))).card :=
          mul_le_mul_of_nonneg_right (h81.trans hκ') hB0
      _ ≤ (1 + κ) * (bohr Γ (ρ₁ - ρ₁ / (4 * J))).card := by
          have hκ1 : 0 ≤ 1 + κ := by
            have : (0 : ℝ) ≤ 9 * Γ.card / J := by positivity
            linarith
          exact mul_le_mul_of_nonneg_left
            (Nat.cast_le.2 (Finset.card_le_card (bohr_mono hdn))) hκ1
  have hq : 0 ≤ ρ₁ / (4 * J) := by have := hρ.trans_le hlo; positivity
  have m1 : ((bohr Γ (ρ₁ - ρ₁ / (4 * J))).card : ℝ) ≤ (bohr Γ ρ₁).card :=
    Nat.cast_le.2 (Finset.card_le_card (bohr_mono (by linarith)))
  have m2 : ((bohr Γ ρ₁).card : ℝ) ≤ (bohr Γ (ρ₁ + ρ₁ / (4 * J))).card :=
    Nat.cast_le.2 (Finset.card_le_card (bohr_mono (by linarith)))
  have hκ1 : 0 ≤ 1 + κ := by
    have : (0 : ℝ) ≤ 9 * Γ.card / J := by positivity
    linarith
  refine ⟨ρ₁, hlo, hhi, ?_, m2.trans key⟩
  unfold IsRegularRadius
  exact key.trans (mul_le_mul_of_nonneg_left m1 hκ1)

/-- **Boundary bound from an `L^∞` density bound (Raghavan's radius control).** Let
`As ⊆ B(Γ, σ)`, with `|B(σ + t)| ≤ (1 + κ)|B(σ)|` and `|B(σ)| ≤ (1 + κ)|B(σ - s - t)|`
(`0 ≤ κ`), and suppose every translate of `B(Γ, t)` contains at most `M₀` elements of
`As`. Then for `x ∈ B(Γ, s)`, `|B(t)| · |As ∩ (B(σ) - x)| ≥ |As| |B(t)| - 2κ|B(σ)| M₀`. -/
theorem deficit_of_linf (Γ : Finset (AddChar G ℂ)) {σ s t κ M₀ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hκ : 0 ≤ κ) (As : Finset G) (hAs : As ⊆ bohr Γ σ)
    (hout : ((bohr Γ (σ + t)).card : ℝ) ≤ (1 + κ) * (bohr Γ σ).card)
    (hin : ((bohr Γ σ).card : ℝ) ≤ (1 + κ) * (bohr Γ (σ - s - t)).card)
    (hlinf : ∀ y, (cnt As (bohr Γ t) y : ℝ) ≤ M₀) {x : G} (hx : x ∈ bohr Γ s) :
    (As.card : ℝ) * (bohr Γ t).card - 2 * κ * (bohr Γ σ).card * M₀ ≤
      (bohr Γ t).card * ∑ y, indR As y * indR (bohr Γ σ) (y + x) := by
  set S' := As.filter fun a => a + x ∉ bohr Γ σ with hS'
  have h1 : ∑ y, indR As y * indR (bohr Γ σ) (y + x) =
      ((As.filter fun a => a + x ∈ bohr Γ σ).card : ℝ) := sum_indR_mul_indR _ _ _
  have h2 := Finset.card_filter_add_card_filter_not (s := As)
    (fun a => a + x ∈ bohr Γ σ)
  have h3 := sum_cnt S' (bohr Γ t)
  set U := bohr Γ (σ + t) \ bohr Γ (σ - s - t) with hU
  have h5 : ∀ y, y ∉ U → (cnt S' (bohr Γ t) y : ℝ) = 0 := by
    intro y hy
    rw [Nat.cast_eq_zero, cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb hyb
    rw [hS', Finset.mem_filter] at hyb
    obtain ⟨hyA, hyx⟩ := hyb
    apply hy
    rw [hU, Finset.mem_sdiff]
    constructor
    · have := sub_mem_bohr (hAs hyA) hb
      rwa [add_sub_cancel_right] at this
    · intro hy'
      apply hyx
      have e1 := add_mem_bohr hy' hb
      have e2 := add_mem_bohr e1 hx
      rwa [show σ - s - t + t + s = σ by ring] at e2
  have h4 : ∀ y, (cnt S' (bohr Γ t) y : ℝ) ≤ M₀ := by
    intro y
    refine le_trans ?_ (hlinf y)
    refine Nat.cast_le.2 (Finset.card_le_card fun b hb => ?_)
    simp only [hS', Finset.mem_filter] at hb ⊢
    exact ⟨hb.1, hb.2.1⟩
  have hM0 : 0 ≤ M₀ := le_trans (Nat.cast_nonneg _) (h4 0)
  have hsumU : ∑ y, (cnt S' (bohr Γ t) y : ℝ) ≤ U.card * M₀ := by
    rw [← Finset.sum_subset (Finset.subset_univ U) fun y _ hy => h5 y hy]
    calc ∑ y ∈ U, (cnt S' (bohr Γ t) y : ℝ) ≤ ∑ _y ∈ U, M₀ := Finset.sum_le_sum fun y _ => h4 y
      _ = U.card * M₀ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub : bohr Γ (σ - s - t) ⊆ bohr Γ (σ + t) := bohr_mono (by linarith)
  have hUc : (U.card : ℝ) = (bohr Γ (σ + t)).card - (bohr Γ (σ - s - t)).card := by
    rw [hU, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  have hUle : (U.card : ℝ) ≤ 2 * κ * (bohr Γ σ).card := by
    rw [hUc]
    have hc0 : (0 : ℝ) ≤ (bohr Γ (σ - s - t)).card := Nat.cast_nonneg _
    rcases le_total κ 1 with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hin (by linarith : (0 : ℝ) ≤ 1 - κ)]
    · nlinarith
  have hS'card : (S'.card : ℝ) = As.card - (As.filter fun a => a + x ∈ bohr Γ σ).card := by
    have : ((As.filter fun a => a + x ∈ bohr Γ σ).card : ℝ) + S'.card = As.card := by
      exact_mod_cast h2
    linarith
  rw [h1]
  have key : (bohr Γ t).card * (S'.card : ℝ) ≤ 2 * κ * (bohr Γ σ).card * M₀ := by
    rw [← h3]
    exact hsumU.trans (mul_le_mul_of_nonneg_right hUle hM0)
  rw [hS'card] at key
  linarith

lemma km_E_rg6 (ℓ : ℕ) {L w : ℝ} (hL : 0 < L)
    (h24 : 24 / L ≤ 2 ^ kmQ7 ℓ) (hw0 : 0 ≤ w) (hw : w ≤ 1 / 800) :
    1 + 1 / 100 ≤ (1 + 1 / 4 / 8) * (1 - 4 * (1 / 400) -
      2 * (kmKK7 ℓ : ℝ) * kmEps17 ℓ * (24 / L) ^ (1 / (kmQ7 ℓ : ℝ)) -
      4 * √(w ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * kmKK7 ℓ))) := by
  set Q := kmQ7 ℓ with hQdef
  have hQ : 0 < Q := kmQ7_pos ℓ
  have hq0 : (0 : ℝ) < 1 / (Q : ℝ) := by positivity
  have hT1 : (24 / L) ^ (1 / (Q : ℝ)) ≤ 2 := by
    calc (24 / L) ^ (1 / (Q : ℝ)) ≤ ((2 : ℝ) ^ Q) ^ (1 / (Q : ℝ)) :=
          rpow_le_rpow (by positivity) h24 hq0.le
      _ = 2 := pow_rpow_one_div (by norm_num) hQ
  have hc1 : 2 * (kmKK7 ℓ : ℝ) * kmEps17 ℓ = 1 / 800 := by
    unfold kmEps17 kmKK7; norm_num
  have hsq : √(w ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * kmKK7 ℓ)) ≤ w + 1 / 2048 := by
    rw [Real.sqrt_le_left (by positivity)]
    unfold kmKK7; norm_num; nlinarith
  rw [hc1]
  have h0 : 0 ≤ (24 / L) ^ (1 / (Q : ℝ)) := by positivity
  nlinarith

/-- **The localised step with iterated sifting and radius control, explicit parameters.** As
`km_core_step_gen7`, with the regularity of `B(Γ, ρ)` replaced by the deficit bound
`|A ∩ (B(Γ, ρ) - x)| ≥ |A| - δ` (`δ ≤ |A|/128`) and widths `wd + M r ≤ 1/800` independent
of `α`. -/
theorem km_core_step_gen6 (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {ρ σ σ' δ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (A A' : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hA'A : A' ⊆ A) (hA'σ : A' ⊆ bohr Γ σ) (hA' : A'.Nonempty)
    (hαℓ : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ (A.card : ℝ) / (bohr Γ ρ).card)
    (hdef : ∀ x ∈ bohr Γ (4 * (σ' + σ)),
      (A.card : ℝ) - δ ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x))
    (hδ : δ ≤ (A.card : ℝ) / 128)
    (hdense : 4 ≤ (A.card : ℝ) / (bohr Γ ρ).card * A.card)
    (hεK : (1 / 2 : ℝ) ^ (2 * ℓ + 2) ≤ (A'.card : ℝ) / (bohr Γ (σ' + σ)).card)
    {ρ₀ t wd r : ℝ} (hρ₀ : 0 ≤ ρ₀) (ht : 0 ≤ t) (hwd : 0 ≤ wd) (hr : 0 ≤ r)
    (hw : wd + kmM7 ℓ * r ≤ 1 / 800)
    (hchang : ∀ Γ₀ : Finset (AddChar G ℂ), (∀ x, ((bohr Γ₀ x).card : ℝ) = (bohr Γ x).card) →
      LocalChangAt Γ₀ ρ₀ t r (1 / 2) wd (kmM7 ℓ))
    (hregD : ∀ ρ', (ρ' = σ' ∨ ρ' = σ' + σ) →
      ((bohr Γ (ρ' + t + kmKK7 ℓ * (ρ₀ + ρ₀))).card : ℝ) ≤ 2 * (bohr Γ ρ').card) :
    ∃ Γ' : Finset (AddChar G ℂ), Γ'.card ≤ Γ.card + kmM7 ℓ ∧
      ∀ B ⊆ bohr Γ' (min t r), B.Nonempty → ∃ A₂ ⊆ B, ThreeAPFree (A₂ : Set G) ∧
        (1 + 1 / 100) * ((A.card : ℝ) / (bohr Γ ρ).card) * B.card ≤ A₂.card := by
  classical
  set α : ℝ := (A.card : ℝ) / (bohr Γ ρ).card with hα
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαℓ
  have hQ2 : (2 : ℝ) ≤ (kmQ7 ℓ : ℝ) := by
    have : 2 ≤ kmQ7 ℓ := by unfold kmQ7 kmQ; omega
    exact_mod_cast this
  obtain ⟨n, hn⟩ : ∃ n, kmN7 ℓ = n + 1 := ⟨kmN7 ℓ - 1, (Nat.sub_add_cancel (kmN7_pos ℓ)).symm⟩
  have hεK' : (1 / 4 : ℝ) ^ (2 * ℓ + 2) ≤
      (A'.card : ℝ) / (bohr Γ (σ' + σ)).card / 2 ^ (2 * ℓ + 2) := by
    rw [le_div_iff₀ (by positivity), ← mul_pow, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
    exact hεK
  have hL24 := km_L7_bound ℓ hαℓ
  set L := α ^ kmP ℓ * ((1 + (1 / 4 : ℝ) / 4) ^ kmP ℓ - (1 + (1 / 4 : ℝ) / 8) ^ kmP ℓ) *
    (α ^ (8 + 1) / 4) ^ (ℓ + 2) with hLdef
  have hL0 : 0 < L := by
    have := km_R_ge ℓ
    exact mul_pos (mul_pos (pow_pos hα0 _) (by linarith)) (by positivity)
  have hL8 : 8 / L ≤ 2 ^ kmQ7 ℓ :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) hL0.le) hL24
  have hM := km_hM7 ℓ hL0 hL8
  rw [hn] at hM
  have hsmall : CSSampleBound n (kmEps17 ℓ) (kmQ7 ℓ) := by
    have h := km_hsample7 ℓ
    rw [hn] at h
    exact Or.inr h
  have hA0 : (0 : ℝ) < A.card := by
    obtain ⟨a, ha⟩ := hA'; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hA'A ha⟩)
  have hηκ : 2 * δ / A.card ≤ (1 / 4 : ℝ) / 8 := by
    rw [div_le_iff₀ hA0]; linarith
  have hδ8 : δ ≤ (A.card : ℝ) / 8 := by linarith
  have hJ₀ : ((bohr Γ ρ).card : ℝ) / A.card < 2 ^ (ℓ + 2) := by
    have hB0 : (0 : ℝ) < (bohr Γ ρ).card := by
      obtain ⟨a, ha⟩ := hA'; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hAB (hA'A ha)⟩)
    have e : ((bohr Γ ρ).card : ℝ) / A.card = 1 / α := by rw [hα]; field_simp
    rw [e, div_lt_iff₀ hα0]
    have h1 : (2 : ℝ) ^ (ℓ + 1) * (1 / 2) ^ (ℓ + 1) = 1 := by rw [← mul_pow]; norm_num
    have h2 : (2 : ℝ) ^ (ℓ + 2) = 2 * 2 ^ (ℓ + 1) := by ring
    have h3 : (0 : ℝ) < 2 ^ (ℓ + 1) * (1 / 2) ^ (ℓ + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hαℓ (by positivity : (0 : ℝ) ≤ 2 ^ (ℓ + 1))]
  obtain ⟨Γ', hΓ', hB⟩ := localized_increment_step_rg_d (G := G) hinj Γ hρ hσ hσ' (ε := 1 / 4)
    (by norm_num) A A' hA hAB hA'A hA'σ hA' hdef hδ8 hdense hηκ ℓ hεK'
    (k := kmK ℓ) (p := kmP ℓ) (kmK_ge ℓ) (kmK_odd ℓ) (kmK_pow_le ℓ) (km_hkp ℓ) (km_hp ℓ)
    (ηs := 1 / 400) (by norm_num) (km_hpar' ℓ) 8 (ℓ + 2) (by norm_num) hJ₀
    (ρ₀ := ρ₀) (t := t) (ε₁ := kmEps17 ℓ)
    (q := kmQ7 ℓ) (ε' := 1 / 2) (wd := wd) (r := r) hρ₀ ht hr hwd
    (kmKK7 ℓ) (kmKK7_pos ℓ) hregD n (kmEps17_pos ℓ) hQ2 hsmall (by norm_num) (kmM7 ℓ) hM hchang
  refine ⟨Γ', hΓ', fun B hB' hBne => ?_⟩
  obtain ⟨A₂, hA₂B, hA₂, hden⟩ := hB B hB' hBne
  refine ⟨A₂, hA₂B, hA₂, le_trans ?_ hden⟩
  rw [← hLdef]
  have hE := km_E_rg6 ℓ hL0 hL24 (by positivity) hw
  have hαB : 0 ≤ α * B.card := by positivity
  have := mul_le_mul_of_nonneg_right hE hαB
  calc (1 + 1 / 100 : ℝ) * α * B.card = (1 + 1 / 100) * (α * B.card) := by ring
    _ ≤ _ := this
    _ = _ := by ring

end Erdos142Lean.KelleyMeka
