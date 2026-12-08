/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LogLogPaidGain
import Erdos142Lean.KelleyMeka.HybridLedger

/-!
# The hybrid step budget in the main bound

Round 55 (BJ §115). `HybridLedger.hybrid_total` is the bookkeeping `Σ s_j ≤ K a + C₀ U + |J| B`.
Here it is wired into the Kelley–Meka iteration of `km_group_bound_of_paid_supply`. A *potential*
`Φ` (with values in `ℕ`, at most `R`, starting at `0`) records the costly steps: a step that raises
`Φ` by `e` may lose an extra factor `θ^e` in the radius. Every other step is a paid step.

* `KmStepSupplyHybrid Φ R ℓ M D J C₀ λ θ`: the step supply;
* `kmStepSupplyHybrid_of_paid`: a paid supply is the case `Φ = 0`, `R = 0`;
* `km_group_bound_of_hybrid_supply`: the iteration, with `λ^K θ^R` in place of `λ^K`;
* `km_card_lt_exp_of_hybrid_supply`: if `exp(-κ)^K ≤ θ^R` then
  `|G| < exp(10⁶⁰ (a+1)(1 + log(1/λ₀) + κ + C₀) u^(a+2))`;
* `km_card_lt_exp_of_hybrid_budget`: the case `θ = exp(-B)`, `R B ≤ κ K`. With a constant `κ` there
  is no `log log`: `R = O(K / B)` costly steps of cost `B` are free (§114, `hybrid_budget`).

These are conditional: no supply with a constant `λ₀`, a constant `C₀` and `R B = O(K)` is proved.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A hybrid step: a paid step whose radius may lose an extra `θ^e` when it raises the potential
`Φ` by `e`; the potential stays at most `R`. -/
def KmStepSupplyHybrid (Φ : Finset (AddChar G ℂ) × ℝ × Finset G → ℕ) (R ℓ M D J C₀ : ℕ)
    (lam θ : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), Γ.card + M ≤ D → 0 < ρ → ρ ≤ 1 →
    IsRegularRadius Γ ρ (ρ / (2 * J)) kmKap6 → ∀ A : Finset G, ThreeAPFree (A : Set G) →
    A ⊆ bohr Γ ρ → (1 / 2 : ℝ) ^ ℓ ≤ (A.card : ℝ) / (bohr Γ ρ).card →
    16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ (ρ / (4 * J))).card → Φ (Γ, ρ, A) ≤ R →
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A' : Finset G), Γ'.card ≤ Γ.card + M ∧
      Φ (Γ, ρ, A) ≤ Φ (Γ', ρ', A') ∧ Φ (Γ', ρ', A') ≤ R ∧
      lam * θ ^ (Φ (Γ', ρ', A') - Φ (Γ, ρ, A)) *
        (((A.card : ℝ) / (bohr Γ ρ).card) / ((A'.card : ℝ) / (bohr Γ' ρ').card)) ^ C₀ * ρ
        ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularRadius Γ' ρ' (ρ' / (2 * J)) kmKap6 ∧
      A' ⊆ bohr Γ' ρ' ∧ ThreeAPFree (A' : Set G) ∧
      (1 + 1 / 2000) * ((A.card : ℝ) / (bohr Γ ρ).card) ≤ (A'.card : ℝ) / (bohr Γ' ρ').card

/-- A paid supply is a hybrid supply with zero potential. -/
theorem kmStepSupplyHybrid_of_paid {ℓ M D J C₀ : ℕ} {lam : ℝ} (θ : ℝ)
    (h : KmStepSupplyPaid (G := G) ℓ M D J C₀ lam) :
    KmStepSupplyHybrid (G := G) (fun _ => 0) 0 ℓ M D J C₀ lam θ := by
  intro Γ ρ hΓD hρ0 hρ1 hreg A hA hAB hd hsize _
  obtain ⟨Γ', ρ', A', h1, h2, h3, h4, h5, h6, h7⟩ := h Γ ρ hΓD hρ0 hρ1 hreg A hA hAB hd hsize
  exact ⟨Γ', ρ', A', h1, le_rfl, le_rfl, by simpa using h2, h3, h4, h5, h6, h7⟩

/-- **The iteration for a hybrid step.** `|G| < 16 · 4^ℓ / ((λ^K θ^R 2^(-C₀ ℓ)/(4J))/11)^(2D)`
with `K = kmIt ℓ` and `D = (K + 1) M`. -/
theorem km_group_bound_of_hybrid_supply (Φ : Finset (AddChar G ℂ) × ℝ × Finset G → ℕ)
    (R ℓ M J C₀ : ℕ) (hJ : 0 < J) {lam θ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hsup : KmStepSupplyHybrid (G := G) Φ R ℓ M ((kmIt ℓ + 1) * M) J C₀ lam θ)
    (A : Finset G) (hA : ThreeAPFree (A : Set G)) (hΦ0 : Φ (∅, 1, A) = 0)
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((lam ^ kmIt ℓ * θ ^ R * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J)) / 11) ^
        (2 * ((kmIt ℓ + 1) * M)) := by
  classical
  set a : ℝ := (1 / 2 : ℝ) ^ ℓ with ha
  have ha0 : 0 < a := by positivity
  set K := kmIt ℓ with hKdef
  set D := (K + 1) * M with hDdef
  let S := Finset (AddChar G ℂ) × ℝ × Finset G
  let dens : S → ℝ := fun x => (x.2.2.card : ℝ) / (bohr x.1 x.2.1).card
  let Inv : ℕ → S → Prop := fun k x => x.1.card ≤ k * M ∧ Φ x ≤ R ∧
    lam ^ k * θ ^ Φ x * (a / dens x) ^ C₀ ≤ x.2.1 ∧ x.2.1 ≤ 1 ∧
    IsRegularRadius x.1 x.2.1 (x.2.1 / (2 * J)) kmKap6 ∧ x.2.2 ⊆ bohr x.1 x.2.1 ∧
    ThreeAPFree (x.2.2 : Set G) ∧ a ≤ dens x
  let Good : S → Prop := fun x => x.1.card + M ≤ D ∧
    16 / a ^ 2 ≤ (bohr x.1 (x.2.1 / (4 * J))).card
  have hpos : ∀ k x, Inv k x → 0 < x.2.1 := by
    rintro k ⟨Γ, ρ, B⟩ ⟨-, -, hρ, -, -, -, -, hd⟩
    have hd0 : 0 < dens (Γ, ρ, B) := ha0.trans_le hd
    exact lt_of_lt_of_le (by positivity) hρ
  have hle : ∀ k x, Inv k x → dens x ≤ 1 := by
    rintro k ⟨Γ, ρ, B⟩ hI
    have hρ0 := hpos k _ hI
    obtain ⟨-, -, -, -, -, hB, -, -⟩ := hI
    change (B.card : ℝ) / (bohr Γ ρ).card ≤ 1
    rw [div_le_one (by exact_mod_cast (bohr_nonempty Γ hρ0.le).card_pos)]
    exact_mod_cast Finset.card_le_card hB
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hdA : a ≤ dens (∅, 1, A) := by
    change a ≤ (A.card : ℝ) / (bohr ∅ 1).card
    rw [bohr_empty, card_univ, le_div_iff₀ hG0]; exact hdens
  have h0 : Inv 0 (∅, 1, A) := by
    refine ⟨by simp, by rw [hΦ0]; exact Nat.zero_le _, ?_, le_rfl, ?_, by simp [bohr_empty],
      hA, hdA⟩
    · have hd0 : 0 < dens (∅, 1, A) := ha0.trans_le hdA
      have h1 : a / dens (∅, 1, A) ≤ 1 := (div_le_one hd0).2 hdA
      change lam ^ 0 * θ ^ Φ (∅, 1, A) * (a / dens (∅, 1, A)) ^ C₀ ≤ 1
      rw [hΦ0, pow_zero, pow_zero, one_mul, one_mul]
      exact pow_le_one₀ (by positivity) h1
    · unfold IsRegularRadius; rw [bohr_empty, bohr_empty]
      have : (0 : ℝ) ≤ (univ : Finset G).card := Nat.cast_nonneg _
      exact le_mul_of_one_le_left this (by unfold kmKap6; norm_num)
  have hstep : ∀ k x, Inv k x → Good x → ∃ y, Inv (k + 1) y ∧
      (1 + 1 / 2000) * dens x ≤ dens y := by
    rintro k ⟨Γ, ρ, B⟩ hI ⟨hΓD, hsize⟩
    have hρ0 := hpos k _ hI
    obtain ⟨hΓ, hΦR, hρ, hρ1, hreg, hB, hBf, hd⟩ := hI
    obtain ⟨Γ', ρ', A', hΓ', hΦle, hΦR', hρ', hρ'ρ, hreg', hA'B, hA', hd'⟩ :=
      hsup Γ ρ hΓD hρ0 hρ1 hreg B hBf hB hd hsize hΦR
    have hd0 : 0 < dens (Γ, ρ, B) := ha0.trans_le hd
    have hd'0 : 0 < dens (Γ', ρ', A') := by
      have : (1 + 1 / 2000) * dens (Γ, ρ, B) ≤ dens (Γ', ρ', A') := hd'
      linarith
    refine ⟨(Γ', ρ', A'), ⟨?_, hΦR', ?_, hρ'ρ.trans hρ1, hreg', hA'B, hA', ?_⟩, hd'⟩
    · change Γ'.card ≤ (k + 1) * M
      have hΓ0 : Γ.card ≤ k * M := hΓ
      rw [Nat.succ_mul]; omega
    · change lam ^ (k + 1) * θ ^ Φ (Γ', ρ', A') * (a / dens (Γ', ρ', A')) ^ C₀ ≤ ρ'
      have hρ'' : lam * θ ^ (Φ (Γ', ρ', A') - Φ (Γ, ρ, B)) *
          (dens (Γ, ρ, B) / dens (Γ', ρ', A')) ^ C₀ * ρ ≤ ρ' := hρ'
      have hρk : lam ^ k * θ ^ Φ (Γ, ρ, B) * (a / dens (Γ, ρ, B)) ^ C₀ ≤ ρ := hρ
      have e : lam ^ (k + 1) * θ ^ Φ (Γ', ρ', A') * (a / dens (Γ', ρ', A')) ^ C₀ =
          lam * θ ^ (Φ (Γ', ρ', A') - Φ (Γ, ρ, B)) *
            (dens (Γ, ρ, B) / dens (Γ', ρ', A')) ^ C₀ *
            (lam ^ k * θ ^ Φ (Γ, ρ, B) * (a / dens (Γ, ρ, B)) ^ C₀) := by
        rw [pow_succ, ← pow_sub_mul_pow θ hΦle]
        have : a / dens (Γ', ρ', A') = (dens (Γ, ρ, B) / dens (Γ', ρ', A')) *
            (a / dens (Γ, ρ, B)) := by field_simp
        rw [this, mul_pow]; ring
      rw [e]
      calc _ ≤ lam * θ ^ (Φ (Γ', ρ', A') - Φ (Γ, ρ, B)) *
            (dens (Γ, ρ, B) / dens (Γ', ρ', A')) ^ C₀ * ρ :=
            mul_le_mul_of_nonneg_left hρk (by positivity)
        _ ≤ ρ' := hρ''
    · have : a ≤ dens (Γ, ρ, B) := hd
      change a ≤ dens (Γ', ρ', A')
      have : (1 + 1 / 2000) * dens (Γ, ρ, B) ≤ dens (Γ', ρ', A') := hd'
      linarith
  obtain ⟨k, ⟨Γ, ρ, B⟩, hInv, hGood, hk⟩ := density_iteration Inv dens Good
    (by norm_num : (0 : ℝ) < 1 / 2000) ha0 hle (∅, 1, A) h0 hdA hstep
  have hd1 := hle k _ hInv
  have hρ0 := hpos k _ hInv
  obtain ⟨hΓ, hΦR, hρ, hρ1, -, -, -, hda⟩ := hInv
  change (Γ.card ≤ k * M) at hΓ
  change lam ^ k * θ ^ Φ (Γ, ρ, B) * (a / dens (Γ, ρ, B)) ^ C₀ ≤ ρ at hρ
  change ρ ≤ 1 at hρ1
  have hkK : k < K := by
    by_contra hcon
    push Not at hcon
    have e1 : (1 + 1 / 2000 : ℝ) ^ K ≤ (1 + 1 / 2000) ^ k := pow_le_pow_right₀ (by norm_num) hcon
    have e2 := km_growth ℓ
    have e3 : a * 2 ^ (ℓ + 1) = 2 := by
      rw [ha, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have e4 : a * 2 ^ (ℓ + 1) ≤ a * (1 + 1 / 2000) ^ k :=
      mul_le_mul_of_nonneg_left (e2.trans e1) ha0.le
    have : (1 + 1 / 2000 : ℝ) ^ k * a ≤ 1 := hk.trans hd1
    linarith
  have hΓD : Γ.card + M ≤ D := by
    have : k * M ≤ K * M := Nat.mul_le_mul_right _ hkK.le
    rw [hDdef, Nat.succ_mul]; omega
  have hsmall : ((bohr Γ (ρ / (4 * J))).card : ℝ) < 16 / a ^ 2 := by
    by_contra hcon
    exact hGood ⟨hΓD, not_lt.1 hcon⟩
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hs0 : 0 < ρ / (4 * J) := by positivity
  have hs1 : ρ / (4 * J) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hcb := card_bohr_ge Γ hs0 hs1
  have hd0 : 0 < dens (Γ, ρ, B) := ha0.trans_le hda
  have hρK : lam ^ K * θ ^ R * a ^ C₀ ≤ ρ := by
    have h1 : lam ^ K ≤ lam ^ k := pow_le_pow_of_le_one hlam0.le hlam1 hkK.le
    have hθ : θ ^ R ≤ θ ^ Φ (Γ, ρ, B) := pow_le_pow_of_le_one hθ0.le hθ1 hΦR
    have h2 : a ≤ a / dens (Γ, ρ, B) := by
      rw [le_div_iff₀ hd0]; exact mul_le_of_le_one_right ha0.le hd1
    have h3 : a ^ C₀ ≤ (a / dens (Γ, ρ, B)) ^ C₀ := pow_le_pow_left₀ ha0.le h2 _
    calc lam ^ K * θ ^ R * a ^ C₀ ≤ lam ^ k * θ ^ Φ (Γ, ρ, B) * (a / dens (Γ, ρ, B)) ^ C₀ :=
          mul_le_mul (mul_le_mul h1 hθ (by positivity) (by positivity)) h3 (by positivity)
            (by positivity)
      _ ≤ ρ := hρ
  have hb0 : 0 < lam ^ K * θ ^ R * a ^ C₀ / (4 * J) / 11 := by positivity
  have hbs : lam ^ K * θ ^ R * a ^ C₀ / (4 * J) / 11 ≤ ρ / (4 * J) / 11 := by
    gcongr
  have hb1 : lam ^ K * θ ^ R * a ^ C₀ / (4 * J) / 11 ≤ 1 := by
    have : ρ / (4 * J) / 11 ≤ 1 := by
      rw [div_le_one (by norm_num)]; linarith
    linarith
  have hpow : (lam ^ K * θ ^ R * a ^ C₀ / (4 * J) / 11) ^ (2 * D) ≤
      (ρ / (4 * J) / 11) ^ (2 * Γ.card) :=
    (pow_le_pow_of_le_one hb0.le hb1 (by omega)).trans (pow_le_pow_left₀ hb0.le hbs _)
  rw [lt_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hpow hG0.le
  rw [mul_comm] at hcb
  linarith only [this, hcb, hsmall]

/-- **No `log log` from a hybrid step.** If the costly steps cost at most `exp(-κ)` per step on
average (`exp(-κ)^K ≤ θ^R`), then `|G| < exp(10⁶⁰ (a+1)(1 + log(1/λ₀) + κ + C₀) u^(a+2))`. -/
theorem km_card_lt_exp_of_hybrid_supply (Φ : Finset (AddChar G ℂ) × ℝ × Finset G → ℕ)
    (a R ℓ M J C₀ : ℕ) (hJ0 : 0 < J) {lam lam₀ θ κ : ℝ} (hlam₀ : 0 < lam₀)
    (hM : (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ a)
    (hJ : (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ))
    (hlam : lam₀ ≤ lam) (hlam1 : lam ≤ 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hκ : 0 ≤ κ)
    (hθR : exp (-κ) ^ kmIt ℓ ≤ θ ^ R)
    (hsup : KmStepSupplyHybrid (G := G) Φ R ℓ M ((kmIt ℓ + 1) * M) J C₀ lam θ)
    (A : Finset G) (hA : ThreeAPFree (A : Set G)) (hΦ0 : Φ (∅, 1, A) = 0)
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) <
      exp (10 ^ 60 * ((a : ℝ) + 1) * (1 + log (1 / lam₀) + κ + C₀) *
        ((ℓ : ℝ) + 1) ^ (a + 2)) := by
  have hlam0 : 0 < lam := hlam₀.trans_le hlam
  have hG := km_group_bound_of_hybrid_supply Φ R ℓ M J C₀ hJ0 hlam0 hlam1 hθ0 hθ1 hsup A hA
    hΦ0 hdens
  have he0 : 0 < exp (-κ) := exp_pos _
  have he1 : exp (-κ) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hG' : (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      (((lam * exp (-κ)) ^ kmIt ℓ * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J)) / 11) ^
        (2 * ((kmIt ℓ + 1) * M)) := by
    refine hG.trans_le ?_
    have hle : (lam * exp (-κ)) ^ kmIt ℓ ≤ lam ^ kmIt ℓ * θ ^ R := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hθR (by positivity)
    gcongr
  have key := km_card_lt_exp_of_group_bound a ℓ M J C₀ hJ0 (lam := lam * exp (-κ))
    (lam₀ := lam₀ * exp (-κ)) (by positivity) hM hJ
    (mul_le_mul_of_nonneg_right hlam he0.le) (mul_le_one₀ hlam1 he0.le he1) hG'
  have hl : log (1 / (lam₀ * exp (-κ))) = log (1 / lam₀) + κ := by
    rw [one_div, one_div, log_inv, log_inv, log_mul hlam₀.ne' he0.ne', log_exp]; ring
  rw [hl] at key
  have e : (1 + (log (1 / lam₀) + κ) + C₀ : ℝ) = 1 + log (1 / lam₀) + κ + C₀ := by ring
  rwa [e] at key

/-- **The step budget.** Costly steps of cost `B` each (`θ = exp(-B)`) with `R B ≤ κ K` give
`|G| < exp(10⁶⁰ (a+1)(1 + log(1/λ₀) + κ + C₀) u^(a+2))`. For `B = c log(1 + log u)` this allows
`R = O(u / log log u)` costly steps with no `log log` in the bound. -/
theorem km_card_lt_exp_of_hybrid_budget (Φ : Finset (AddChar G ℂ) × ℝ × Finset G → ℕ)
    (a R ℓ M J C₀ : ℕ) (hJ0 : 0 < J) {lam lam₀ B κ : ℝ} (hlam₀ : 0 < lam₀)
    (hM : (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ a)
    (hJ : (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ))
    (hlam : lam₀ ≤ lam) (hlam1 : lam ≤ 1) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (hRB : (R : ℝ) * B ≤ κ * kmIt ℓ)
    (hsup : KmStepSupplyHybrid (G := G) Φ R ℓ M ((kmIt ℓ + 1) * M) J C₀ lam (exp (-B)))
    (A : Finset G) (hA : ThreeAPFree (A : Set G)) (hΦ0 : Φ (∅, 1, A) = 0)
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) <
      exp (10 ^ 60 * ((a : ℝ) + 1) * (1 + log (1 / lam₀) + κ + C₀) *
        ((ℓ : ℝ) + 1) ^ (a + 2)) := by
  refine km_card_lt_exp_of_hybrid_supply Φ a R ℓ M J C₀ hJ0 hlam₀ hM hJ hlam hlam1 (exp_pos _)
    (exp_le_one_iff.2 (by linarith)) hκ ?_ hsup A hA hΦ0 hdens
  rw [← exp_nat_mul, ← exp_nat_mul, exp_le_exp]
  nlinarith

end Erdos142Lean.KelleyMeka
