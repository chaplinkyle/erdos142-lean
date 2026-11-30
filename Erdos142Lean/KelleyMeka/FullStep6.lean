/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.RadiusControl

/-!
# One full Kelley–Meka step with radius control

`km_full_step_of6` is `km_full_step_of7` with Raghavan's radius control (arXiv:2603.27045): the
regularity constant `kmKap6 = 1/4000` and the Chang widths (`w + M r ≤ 1/800`) no longer depend on
the density `α`, so the radius ratio of one step is polynomial in the rank.

## Main results

* `Erdos142Lean.KelleyMeka.km_after_recenter_of6`
* `Erdos142Lean.KelleyMeka.km_full_step_of6`
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The regularity constant with radius control, `1/4000`. -/
noncomputable def kmKap6 : ℝ := 1 / 4000

set_option maxHeartbeats 4000000 in
-- Many elementary inequalities between the chosen radii.
omit [DecidableEq G] in
/-- **The main branch after recentring, with radius control**, for any supply of local Chang
radii (`ChangSupply7 ℓ D J₀ r w`, with `w + M r ≤ 1/800`). As `km_after_recenter_of7`, but the
regularity constant is `kmKap6 = 1/4000` (independent of `α`), `B(Γ, σ)` is regular on both sides,
and either a translate of `B(Γ, σ₂)` has density `≥ 2α` in `A_s` (a density increment) or
`deficit_of_linf` bounds the boundary loss by `O(κα|B(Γ, σ)|)`. Let `σ₂ < σ/(16J)` be radii
regular for `Γ` (slack
`ρ/(2J)`, constant `kmKap6`), let `A_s ⊆ B(Γ, σ)` be 3-AP-free of relative density
`≥ (1 - 1/200)α` and `A'_s ⊆ A_s ∩ B(Γ, σ₂)` of relative density `≥ α/2`, with `2^(-ℓ) ≤ α`,
`|B(Γ, σ)| ≥ 16 · 4^ℓ` and `|Γ| + kmM7 ℓ ≤ D`. Then there are `Γ'` with
`|Γ'| ≤ |Γ| + kmM7 ℓ`, a radius `ρ' ≤ σ₂` regular for `Γ'`, bounded below by
`r · σ₂/(512 J² kk J₀)`, and a 3-AP-free `A₂ ⊆ B(Γ', ρ')` of relative density
`≥ (1 + 1/2000)α`. -/
theorem km_after_recenter_of6 (ℓ : ℕ) (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {D J J₀ : ℕ} (hJ : 0 < J) (hJD : 9 * (D : ℝ) ≤ kmKap6 * J)
    (hJ₀ : 0 < J₀) {r w : ℝ} (hsup : ChangSupply7 (G := G) ℓ D J₀ r w) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hw0 : 0 ≤ w) (hw : w + kmM7 ℓ * r ≤ 1 / 800) (hΓD : Γ.card + kmM7 ℓ ≤ D)
    {σ σ₂ α : ℝ} (hσ₂ : 0 < σ₂) (hσ₂1 : σ₂ ≤ 1) (hσσ : σ₂ * (16 * J) < σ)
    (hregσ : IsRegularRadius Γ σ (σ / (2 * J)) kmKap6)
    (hregσin : ((bohr Γ σ).card : ℝ) ≤ (1 + kmKap6) * (bohr Γ (σ - σ / (2 * J))).card)
    (hregσ₂ : IsRegularRadius Γ σ₂ (σ₂ / (2 * J)) kmKap6)
    (As As' : Finset G) (hAs : ThreeAPFree (As : Set G)) (hAsB : As ⊆ bohr Γ σ)
    (hAs'A : As' ⊆ As) (hAs'B : As' ⊆ bohr Γ σ₂)
    (hαℓ : (1 / 2 : ℝ) ^ ℓ ≤ α)
    (h1 : (1 - 1 / 200) * α * (bohr Γ σ).card ≤ As.card)
    (h2 : 1 / 2 * α * (bohr Γ σ₂).card ≤ As'.card)
    (hsize : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ σ).card) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A₂ : Finset G), Γ'.card ≤ Γ.card + kmM7 ℓ ∧
      r * σ₂ / (512 * J ^ 2 * kmKK7 ℓ * J₀) ≤ ρ' ∧ ρ' ≤ σ₂ ∧
      IsRegularRadius Γ' ρ' (ρ' / (2 * J)) kmKap6 ∧ A₂ ⊆ bohr Γ' ρ' ∧
      ThreeAPFree (A₂ : Set G) ∧ (1 + 1 / 2000) * α * (bohr Γ' ρ').card ≤ A₂.card := by
  classical
  set a : ℝ := (1 / 2 : ℝ) ^ ℓ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hα0 : 0 < α := ha0.trans_le hαℓ
  set κ := kmKap6 with hκdef
  have hκa : κ = 1 / 4000 := rfl
  have hκ0 : 0 < κ := by rw [hκa]; norm_num
  have hκ1 : κ ≤ 1 := by rw [hκa]; norm_num
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ₀r : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
  obtain ⟨kk, hkkdef⟩ : ∃ kk : ℝ, kk = kmKK7 ℓ := ⟨_, rfl⟩
  have hkk : (1 : ℝ) ≤ kk := by rw [hkkdef]; exact_mod_cast kmKK7_pos ℓ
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
  set αs : ℝ := (As.card : ℝ) / (bohr Γ σ).card with hαsdef
  have hαs : (1 - 1 / 200) * α ≤ αs := by rw [hαsdef, le_div_iff₀ hBσ]; exact h1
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
      ((bohr Γ (ρ' + t + kmKK7 ℓ * (ρ₀ + ρ₀))).card : ℝ) ≤ 2 * (bohr Γ ρ').card := by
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
  have hP : (1 : ℝ) ≤ 512 * J ^ 2 * kk * J₀ := by
    have e1 : (1 : ℝ) ≤ J ^ 2 := one_le_pow₀ hJr
    have e2 : (1 : ℝ) ≤ J ^ 2 * kk := one_le_mul_of_one_le_of_one_le e1 hkk
    have e3 : (1 : ℝ) ≤ J ^ 2 * kk * J₀ := one_le_mul_of_one_le_of_one_le e2 hJ₀r
    linarith
  -- Raghavan's radius control: either a translate of `B(Γ, σ₂)` has density `≥ 2α` in `As`,
  -- or the boundary of `B(Γ, σ)` contains few elements of `As`.
  by_cases hbig : ∃ y, 2 * α * (bohr Γ σ₂).card ≤ (cnt As (bohr Γ σ₂) y : ℝ)
  · obtain ⟨y, hy⟩ := hbig
    refine ⟨Γ, σ₂, (bohr Γ σ₂).filter fun s => y + s ∈ As, by omega, ?_, le_rfl, hregσ₂,
      filter_subset _ _, threeAPFree_filter_add hAs _ y, ?_⟩
    · rw [← hkkdef, div_le_iff₀ (by linarith)]
      have e1 : r * σ₂ ≤ σ₂ := by nlinarith
      nlinarith
    · have e : (cnt As (bohr Γ σ₂) y : ℝ) = ((bohr Γ σ₂).filter fun s => y + s ∈ As).card := rfl
      rw [← e]
      nlinarith
  push Not at hbig
  have hdef : ∀ x ∈ bohr Γ (4 * (σ' + σ₂)),
      (As.card : ℝ) - 4 * κ * α * (bohr Γ σ).card ≤
        ∑ y, indR As y * indR (bohr Γ σ) (y + x) := by
    intro x hx
    have hout : ((bohr Γ (σ + σ₂)).card : ℝ) ≤ (1 + κ) * (bohr Γ σ).card := by
      refine reg_le hregσ ?_
      rw [le_div_iff₀ (by positivity)]
      have : σ₂ ≤ σ₂ * J := le_mul_of_one_le_right hσ₂.le hJr
      linarith
    have hsmall : 4 * (σ' + σ₂) + σ₂ ≤ σ / (2 * J) := by
      rw [le_div_iff₀ (by positivity)]
      have : σ' ≤ σ' * J := le_mul_of_one_le_right hσ'0.le hJr
      nlinarith
    have hin : ((bohr Γ σ).card : ℝ) ≤ (1 + κ) * (bohr Γ (σ - 4 * (σ' + σ₂) - σ₂)).card := by
      refine hregσin.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact Nat.cast_le.2 (Finset.card_le_card (bohr_mono (by linarith)))
    have h := deficit_of_linf Γ (s := 4 * (σ' + σ₂)) (t := σ₂) (by positivity) hσ₂.le hκ0.le
      As hAsB hout hin (M₀ := 2 * α * (bohr Γ σ₂).card) (fun y => (hbig y).le) hx
    have h' : (bohr Γ σ₂).card * ((As.card : ℝ) - 4 * κ * α * (bohr Γ σ).card) ≤
        (bohr Γ σ₂).card * ∑ y, indR As y * indR (bohr Γ σ) (y + x) := by
      linarith
    exact le_of_mul_le_mul_left h' hBσ₂
  have hδ : 4 * κ * α * (bohr Γ σ).card ≤ (As.card : ℝ) / 128 := by
    rw [hκa]; nlinarith
  obtain ⟨Γ', hΓ', hB⟩ := km_core_step_gen6 ℓ hinj Γ hσ.le hσ₂.le hσ'0.le As As' hAs hAsB hAs'A
    hAs'B hAs'ne hαℓs hdef hδ hdense hεK hρ₀0.le ht0.le hw0 hr0.le hw hchang hregD
  clear hdef hδ hbig hregσin hchang hregD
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
    have hP' : (0 : ℝ) < 512 * J ^ 2 * kk * J₀ := by linarith
    have hP2 : (2 : ℝ) ≤ 512 * J ^ 2 * kk * J₀ := by
      have e1 : (1 : ℝ) ≤ J ^ 2 := one_le_pow₀ hJr
      have e2 : (1 : ℝ) ≤ J ^ 2 * kk := one_le_mul_of_one_le_of_one_le e1 hkk
      have e3 : (1 : ℝ) ≤ J ^ 2 * kk * J₀ := one_le_mul_of_one_le_of_one_le e2 hJ₀r
      linarith
    have hr2 : r * σ₂ / (512 * J ^ 2 * kk * J₀) * 2 ≤ r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hP']
      have e1 : r * σ₂ * 2 ≤ r * 2 := by
        have := mul_le_mul_of_nonneg_left hσ₂1 hR0.le; linarith
      have e2 := mul_le_mul_of_nonneg_left hP2 hR0.le
      linarith
    have ht2 : r * σ₂ / (512 * J ^ 2 * kk * J₀) * 2 ≤ t := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hP']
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
/-- **One full Kelley–Meka step with radius control**, for any supply of local Chang radii
(`ChangSupply7 ℓ D J₀ r w`, with `w + M r ≤ 1/800`), with `J = 2 Jh` and regularity constant
`kmKap6 = 1/4000`. As `km_full_step_of7`. Let `B(Γ, ρ)` (`0 < ρ ≤ 1`) be
regular
(slack `ρ/(2J)`, constant `kmKap6`), `A ⊆ B(Γ, ρ)` 3-AP-free of density `α ≥ 2^(-ℓ)`, with
`|B(Γ, ρ/(4J))| ≥ 16 · 4^ℓ` and `|Γ| + kmM7 ℓ ≤ D`. Then there is a regular `B(Γ', ρ')` with
`|Γ'| ≤ |Γ| + kmM7 ℓ`, `λρ ≤ ρ' ≤ ρ` (`λ = kmLamW7 r ℓ J J₀`), containing a 3-AP-free set of density
`≥ (1 + 1/2000)α`. -/
theorem km_full_step_of6 (ℓ : ℕ) (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) {D J Jh J₀ : ℕ} (hJh : 0 < Jh) (hJe : J = 2 * Jh)
    (hJD : 9 * (D : ℝ) ≤ kmKap6 * Jh)
    (hJ₀ : 0 < J₀) {r w : ℝ} (hsup : ChangSupply7 (G := G) ℓ D J₀ r w) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hw0 : 0 ≤ w) (hw : w + kmM7 ℓ * r ≤ 1 / 800) (hΓD : Γ.card + kmM7 ℓ ≤ D)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hreg : IsRegularRadius Γ ρ (ρ / (2 * J)) kmKap6)
    (A : Finset G) (hA : ThreeAPFree (A : Set G)) (hAB : A ⊆ bohr Γ ρ)
    (hαℓ : (1 / 2 : ℝ) ^ ℓ ≤ (A.card : ℝ) / (bohr Γ ρ).card)
    (hsize : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ (ρ / (4 * J))).card) :
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A' : Finset G), Γ'.card ≤ Γ.card + kmM7 ℓ ∧
      kmLamW7 r ℓ J J₀ * ρ ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularRadius Γ' ρ' (ρ' / (2 * J)) kmKap6 ∧
      A' ⊆ bohr Γ' ρ' ∧ ThreeAPFree (A' : Set G) ∧
      (1 + 1 / 2000) * ((A.card : ℝ) / (bohr Γ ρ).card) ≤ (A'.card : ℝ) / (bohr Γ' ρ').card := by
  classical
  set α : ℝ := (A.card : ℝ) / (bohr Γ ρ).card with hαdef
  have hα0 : 0 < α := lt_of_lt_of_le (by positivity) hαℓ
  have hκ0 : 0 < kmKap6 := by unfold kmKap6; norm_num
  have hκ1 : kmKap6 ≤ 1 := by unfold kmKap6; norm_num
  have hJ : 0 < J := by omega
  have hJhr : (1 : ℝ) ≤ Jh := by exact_mod_cast hJh
  have hJJ : (J : ℝ) = 2 * Jh := by rw [hJe]; push_cast; ring
  have hJD' : 9 * (D : ℝ) ≤ kmKap6 * J := by
    rw [hJJ]; nlinarith
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ₀r : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
  have hJ0 : (0 : ℝ) < J := by linarith
  obtain ⟨kk, hkkdef⟩ : ∃ kk : ℝ, kk = kmKK7 ℓ := ⟨_, rfl⟩
  have hkk : (1 : ℝ) ≤ kk := by rw [hkkdef]; exact_mod_cast kmKK7_pos ℓ
  have hD : (Γ.card : ℝ) ≤ D := by exact_mod_cast (Nat.le_add_right _ _).trans hΓD
  have hΓJ : 9 * (Γ.card : ℝ) ≤ kmKap6 * J := by linarith
  have hΓJh : 9 * (Γ.card : ℝ) ≤ kmKap6 * Jh := by linarith
  obtain ⟨σ, hσ1, hσ2, hregσ, hregσin⟩ := exists_isRegularRadius2 Γ (ρ := ρ / (4 * J))
    (by positivity) hκ1 hJh hΓJh
  have e4 : (4 * (Jh : ℝ)) = 2 * J := by rw [hJJ]; ring
  rw [e4] at hregσ hregσin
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
  have hregρ : ((bohr Γ (ρ + σ)).card : ℝ) ≤ (1 + kmKap6) * (bohr Γ ρ).card := by
    refine reg_le hreg ?_
    rw [le_div_iff₀ (by positivity)]; linarith
  have hnum : (1 / 2000 + kmKap6) / (1 / 2000 + 1 / 200) + 2 * (1 / 2000 + kmKap6) < 1 := by
    unfold kmKap6; norm_num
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
  have hlamc : kmLamW7 r ℓ J J₀ * ρ = r / (512 * J ^ 2 * kk * J₀) * (ρ / (128 * J ^ 2)) := by
    unfold kmLamW7; rw [← hkkdef]; field_simp; ring
  have hc0 : 0 ≤ r / (512 * J ^ 2 * kk * J₀) := div_nonneg hr0.le hP.le
  have hc1 : r / (512 * J ^ 2 * kk * J₀) ≤ 1 := by
    rw [div_le_one hP]
    have e1 : (1 : ℝ) ≤ J ^ 2 := one_le_pow₀ hJr
    have e2 : (1 : ℝ) ≤ J ^ 2 * kk := one_le_mul_of_one_le_of_one_le e1 hkk
    have e3 : (1 : ℝ) ≤ J ^ 2 * kk * J₀ := one_le_mul_of_one_le_of_one_le e2 hJ₀r
    linarith [hr1]
  have hlam : kmLamW7 r ℓ J J₀ * ρ ≤ σ₂ := by
    rw [hlamc]
    have : 0 ≤ ρ / (128 * J ^ 2) := by positivity
    calc _ ≤ 1 * (ρ / (128 * J ^ 2)) := mul_le_mul_of_nonneg_right hc1 this
      _ ≤ σ₂ := by linarith
  have hlam' : kmLamW7 r ℓ J J₀ * ρ ≤ σ := hlam.trans hσ₂σ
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
    obtain ⟨Γ', ρ', A₂, hΓ', hlow, hρ'σ₂, hreg', hA₂B, hA₂, hden⟩ := km_after_recenter_of6 ℓ hinj Γ
      hJ hJD' hJ₀ hsup hr0 hr1 hw0 hw hΓD hσ₂0 (by linarith) hσσ hregσ hregσin hregσ₂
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

end Erdos142Lean.KelleyMeka
