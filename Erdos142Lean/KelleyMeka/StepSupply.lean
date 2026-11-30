/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Polylog6

/-!
# The density-increment iteration for an abstract step

`KmStepSupply ℓ M D J λ` says: every 3AP-free set of relative density `≥ 2^(-ℓ)` in a regular
Bohr set (with enough room, `Γ.card + M ≤ D`) has a `(1 + 1/2000)` density increment on a
regular Bohr set with at most `M` new frequencies and radius ratio at least `λ`.
`km_group_bound_of_supply` runs the iteration of `km_group_bound_of6` for any such step.
`kmStepSupply_six` checks that the step of the `1/6` proof (iterated sifting and radius control
after R. Raghavan, arXiv:2603.27045) is an instance, with `M = kmM7 ℓ ≲ (ℓ+1)⁴`.

`km_card_lt_exp_5_of_supply` is a **conditional** statement: a step with `M ≲ (ℓ+1)³` and
polynomial `J`, `1/λ` would give `|G| < exp(T⁵ log T)`, i.e. exponent `1/5` up to `log log`.
No such step is proved here; the open ingredient is described in `docs/ROUTE_TO_1_5.md`.

## Main results

* `Erdos142Lean.KelleyMeka.km_group_bound_of_supply`
* `Erdos142Lean.KelleyMeka.kmStepSupply_six`
* `Erdos142Lean.KelleyMeka.km_card_lt_exp_5_of_supply`
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- One density-increment step with at most `M` new frequencies and radius ratio `≥ λ`. -/
def KmStepSupply (ℓ M D J : ℕ) (lam : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), Γ.card + M ≤ D → 0 < ρ → ρ ≤ 1 →
    IsRegularRadius Γ ρ (ρ / (2 * J)) kmKap6 → ∀ A : Finset G, ThreeAPFree (A : Set G) →
    A ⊆ bohr Γ ρ → (1 / 2 : ℝ) ^ ℓ ≤ (A.card : ℝ) / (bohr Γ ρ).card →
    16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ (ρ / (4 * J))).card →
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A' : Finset G), Γ'.card ≤ Γ.card + M ∧
      lam * ρ ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularRadius Γ' ρ' (ρ' / (2 * J)) kmKap6 ∧
      A' ⊆ bohr Γ' ρ' ∧ ThreeAPFree (A' : Set G) ∧
      (1 + 1 / 2000) * ((A.card : ℝ) / (bohr Γ ρ).card) ≤ (A'.card : ℝ) / (bohr Γ' ρ').card

/-- The step of the `1/6` proof is an instance of `KmStepSupply`. -/
theorem kmStepSupply_six (ℓ : ℕ) (hinj : Function.Injective fun x : G => x + x) :
    KmStepSupply (G := G) ℓ (kmM7 ℓ) (kmD7 ℓ) (kmJ6 ℓ)
      (kmLamW7 (kmR6 ℓ) ℓ (kmJ6 ℓ) (kmJ0P6 ℓ)) := by
  intro Γ ρ hΓD hρ0 hρ1 hreg A hA hAB hd hsize
  exact km_full_step_of6 ℓ hinj Γ (kmJh6_pos ℓ) rfl (kmJh6_spec ℓ) (kmJ0P6_pos ℓ)
    (changSupply_poly7 ℓ (by norm_num) (kmR6_pos ℓ).le (Nat.succ_pos _) (kmJ17_spec ℓ)
      (Nat.succ_pos _) (kmJ26_spec ℓ) le_rfl)
    (kmR6_pos ℓ) (kmR6_le ℓ) (by norm_num) (km_width6_le ℓ) hΓD hρ0 hρ1 hreg A hA hAB hd hsize

/-- **The iteration for an abstract step.** If every step adds at most `M` frequencies and
shrinks the radius by at most `λ`, then `|G| < 16 · 4^ℓ / ((λ^K/(4J))/11)^(2D)` with
`K = kmIt ℓ` and `D = (K + 1) M`. -/
theorem km_group_bound_of_supply (ℓ M J : ℕ) (hJ : 0 < J) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hsup : KmStepSupply (G := G) ℓ M ((kmIt ℓ + 1) * M) J lam)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((lam ^ kmIt ℓ / (4 * J)) / 11) ^ (2 * ((kmIt ℓ + 1) * M)) := by
  classical
  set a : ℝ := (1 / 2 : ℝ) ^ ℓ with ha
  have ha0 : 0 < a := by positivity
  set K := kmIt ℓ with hKdef
  set D := (K + 1) * M with hDdef
  let S := Finset (AddChar G ℂ) × ℝ × Finset G
  let dens : S → ℝ := fun x => (x.2.2.card : ℝ) / (bohr x.1 x.2.1).card
  let Inv : ℕ → S → Prop := fun k x => x.1.card ≤ k * M ∧ lam ^ k ≤ x.2.1 ∧ x.2.1 ≤ 1 ∧
    IsRegularRadius x.1 x.2.1 (x.2.1 / (2 * J)) kmKap6 ∧ x.2.2 ⊆ bohr x.1 x.2.1 ∧
    ThreeAPFree (x.2.2 : Set G) ∧ a ≤ dens x
  let Good : S → Prop := fun x => x.1.card + M ≤ D ∧
    16 / a ^ 2 ≤ (bohr x.1 (x.2.1 / (4 * J))).card
  have hle : ∀ k x, Inv k x → dens x ≤ 1 := by
    rintro k ⟨Γ, ρ, B⟩ ⟨-, hρ, -, -, hB, -, -⟩
    have hρ0 : 0 < ρ := (pow_pos hlam0 k).trans_le hρ
    change (B.card : ℝ) / (bohr Γ ρ).card ≤ 1
    rw [div_le_one (by exact_mod_cast (bohr_nonempty Γ hρ0.le).card_pos)]
    exact_mod_cast Finset.card_le_card hB
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h0 : Inv 0 (∅, 1, A) := by
    refine ⟨by simp, by simp, le_rfl, ?_, by simp [bohr_empty], hA, ?_⟩
    · unfold IsRegularRadius; rw [bohr_empty, bohr_empty]
      have : (0 : ℝ) ≤ (univ : Finset G).card := Nat.cast_nonneg _
      exact le_mul_of_one_le_left this (by unfold kmKap6; norm_num)
    · change a ≤ (A.card : ℝ) / (bohr ∅ 1).card
      rw [bohr_empty, card_univ, le_div_iff₀ hG0]; exact hdens
  have hstep : ∀ k x, Inv k x → Good x → ∃ y, Inv (k + 1) y ∧
      (1 + 1 / 2000) * dens x ≤ dens y := by
    rintro k ⟨Γ, ρ, B⟩ ⟨hΓ, hρ, hρ1, hreg, hB, hBf, hd⟩ ⟨hΓD, hsize⟩
    have hρ0 : 0 < ρ := (pow_pos hlam0 k).trans_le hρ
    obtain ⟨Γ', ρ', A', hΓ', hρ', hρ'ρ, hreg', hA'B, hA', hd'⟩ :=
      hsup Γ ρ hΓD hρ0 hρ1 hreg B hBf hB hd hsize
    refine ⟨(Γ', ρ', A'), ⟨?_, ?_, hρ'ρ.trans hρ1, hreg', hA'B, hA', ?_⟩, hd'⟩
    · change Γ'.card ≤ (k + 1) * M
      have hΓ0 : Γ.card ≤ k * M := hΓ
      rw [Nat.succ_mul]; omega
    · change lam ^ (k + 1) ≤ ρ'
      rw [pow_succ]
      calc lam ^ k * lam ≤ ρ * lam := mul_le_mul_of_nonneg_right hρ hlam0.le
        _ = lam * ρ := mul_comm _ _
        _ ≤ ρ' := hρ'
    · have : a ≤ dens (Γ, ρ, B) := hd
      have h2 : dens (Γ, ρ, B) ≤ (1 + 1 / 2000) * dens (Γ, ρ, B) := by
        have : 0 ≤ dens (Γ, ρ, B) := by positivity
        linarith
      linarith
  obtain ⟨k, ⟨Γ, ρ, B⟩, hInv, hGood, hk⟩ := density_iteration Inv dens Good
    (by norm_num : (0 : ℝ) < 1 / 2000) ha0 hle (∅, 1, A) h0 h0.2.2.2.2.2.2 hstep
  have hd1 := hle k _ hInv
  obtain ⟨hΓ, hρ, hρ1, -, -, -, -⟩ := hInv
  change (Γ.card ≤ k * M) at hΓ
  change lam ^ k ≤ ρ at hρ
  change ρ ≤ 1 at hρ1
  have hρ0 : 0 < ρ := (pow_pos hlam0 k).trans_le hρ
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
  have hb0 : 0 < lam ^ K / (4 * J) / 11 := by positivity
  have hbs : lam ^ K / (4 * J) / 11 ≤ ρ / (4 * J) / 11 := by
    have : lam ^ K ≤ lam ^ k := pow_le_pow_of_le_one hlam0.le hlam1 hkK.le
    gcongr; linarith
  have hb1 : lam ^ K / (4 * J) / 11 ≤ 1 := by
    have : ρ / (4 * J) / 11 ≤ 1 := by
      rw [div_le_one (by norm_num)]; linarith
    linarith
  have hpow : (lam ^ K / (4 * J) / 11) ^ (2 * D) ≤ (ρ / (4 * J) / 11) ^ (2 * Γ.card) :=
    (pow_le_pow_of_le_one hb0.le hb1 (by omega)).trans (pow_le_pow_left₀ hb0.le hbs _)
  rw [lt_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hpow hG0.le
  rw [mul_comm] at hcb
  linarith only [this, hcb, hsmall]

/-- **Conditional exponent `5`.** If a step with `M ≤ 10¹⁶ (ℓ+1)³` new frequencies,
`J ≤ 72002 (K+1) M` and radius ratio `λ ≥ (131072 (ℓ+1))^(-44)` exists in `G` (an instance of
`KmStepSupply`), then a 3AP-free set of density `≥ 2^(-ℓ)` forces `|G| < exp(T⁵ log T)` with
`T = 131072 (ℓ + 1)`. The `1/6` proof supplies such a step only with `M ≲ (ℓ+1)⁴`. -/
theorem km_card_lt_exp_5_of_supply (ℓ M J : ℕ) (hJ0 : 0 < J) {lam : ℝ}
    (hM : (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 3)
    (hJ : (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ))
    (hlam : (1 / (131072 * ((ℓ : ℝ) + 1))) ^ 44 ≤ lam) (hlam1 : lam ≤ 1)
    (hsup : KmStepSupply (G := G) ℓ M ((kmIt ℓ + 1) * M) J lam)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) <
      exp ((131072 * ((ℓ : ℝ) + 1)) ^ 5 * log (131072 * ((ℓ : ℝ) + 1))) := by
  have hu := one_le_u ℓ
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  set T : ℝ := 131072 * u with hT
  have hT1 : (131072 : ℝ) ≤ T := by rw [hT]; linarith
  have hT0 : 0 < T := by linarith
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have hG := km_group_bound_of_supply ℓ M J hJ0 hlam0 hlam1 hsup A hA hdens
  set K := kmIt ℓ with hKdef
  set D : ℕ := (K + 1) * M with hDdef
  have hK : ((K : ℕ) : ℝ) = 2000 * u := by rw [hKdef]; unfold kmIt; push_cast; ring
  have hD : (D : ℝ) ≤ 2001 * 10 ^ 16 * u ^ 4 := by
    have e : (D : ℝ) = (2000 * u + 1) * M := by rw [hDdef]; push_cast; rw [hK]
    rw [e]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    calc (2000 * u + 1) * (M : ℝ) ≤ (2001 * u) * (10 ^ 16 * u ^ 3) :=
          mul_le_mul (by linarith) hM hM0 (by positivity)
      _ = _ := by ring
  have hJ0' : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hJT : 4 * (J : ℝ) * 11 ≤ T ^ 7 := by
    have hJ' : (J : ℝ) ≤ 72002 * (2001 * 10 ^ 16 * u ^ 4) :=
      hJ.trans (mul_le_mul_of_nonneg_left hD (by norm_num))
    have e : T ^ 7 = 131072 ^ 7 * u ^ 7 := by rw [hT]; ring
    have hu4 : u ^ 4 ≤ u ^ 7 := pow_le_pow_right₀ hu (by norm_num)
    rw [e]
    have hc : (44 * 72002 * 2001 * 10 ^ 16 : ℝ) ≤ 131072 ^ 7 := by norm_num
    have hu40 : (0 : ℝ) ≤ u ^ 4 := by positivity
    calc 4 * (J : ℝ) * 11 ≤ 44 * (72002 * (2001 * 10 ^ 16 * u ^ 4)) := by linarith
      _ = (44 * 72002 * 2001 * 10 ^ 16) * u ^ 4 := by ring
      _ ≤ 131072 ^ 7 * u ^ 4 := mul_le_mul_of_nonneg_right hc hu40
      _ ≤ 131072 ^ 7 * u ^ 7 := mul_le_mul_of_nonneg_left hu4 (by norm_num)
  have hbase : (1 / T) ^ (44 * K + 7) ≤ lam ^ K / (4 * J) / 11 := by
    have hlK : ((1 / T) ^ 44) ^ K ≤ lam ^ K := pow_le_pow_left₀ (by positivity) hlam K
    rw [div_div, le_div_iff₀ (by positivity)]
    calc (1 / T) ^ (44 * K + 7) * (4 * J * 11) ≤ (1 / T) ^ (44 * K + 7) * T ^ 7 :=
          mul_le_mul_of_nonneg_left hJT (by positivity)
      _ = ((1 / T) ^ 44) ^ K := by
          rw [pow_add, ← pow_mul, mul_assoc, ← mul_pow, one_div_mul_cancel hT0.ne', one_pow,
            mul_one]
      _ ≤ lam ^ K := hlK
  have hnum : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ T ^ (ℓ + 1) := by
    have e1 : ((1 / 2 : ℝ) ^ ℓ) ^ 2 * 4 ^ ℓ = 1 := by
      rw [← pow_mul, show (4 : ℝ) ^ ℓ = (2 ^ 2) ^ ℓ by norm_num, ← pow_mul, mul_comm ℓ 2,
        ← mul_pow]
      norm_num
    have e : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 = 16 * 4 ^ ℓ := by
      rw [div_eq_iff (by positivity)]; linear_combination (-16) * e1
    rw [e]
    have h4 : (4 : ℝ) ^ ℓ ≤ T ^ ℓ := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h16 : (16 : ℝ) ≤ T := by linarith
    calc 16 * (4 : ℝ) ^ ℓ ≤ T * T ^ ℓ := mul_le_mul h16 h4 (by positivity) hT0.le
      _ = T ^ (ℓ + 1) := by ring
  set n : ℕ := (ℓ + 1) + (44 * K + 7) * (2 * D) with hn
  have hcard : (Fintype.card G : ℝ) < T ^ n := by
    calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
          (lam ^ K / (4 * J) / 11) ^ (2 * D) := hG
      _ ≤ T ^ (ℓ + 1) / ((1 / T) ^ (44 * K + 7)) ^ (2 * D) := by
          gcongr
      _ = T ^ n := by
          rw [hn, ← pow_mul, one_div_pow, div_div_eq_mul_div, div_one, ← pow_add]
  have hnT : (n : ℝ) ≤ T ^ 5 := by
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have e : (n : ℝ) = u + (44 * (2000 * u) + 7) * (2 * (D : ℝ)) := by
      rw [hn]; push_cast; rw [hK]
    rw [e]
    have hu5 : (D : ℝ) * u ≤ 2001 * 10 ^ 16 * u ^ 5 := by
      have := mul_le_mul_of_nonneg_right hD (by linarith : (0 : ℝ) ≤ u)
      calc (D : ℝ) * u ≤ 2001 * 10 ^ 16 * u ^ 4 * u := this
        _ = _ := by ring
    have hD5 : (D : ℝ) ≤ 2001 * 10 ^ 16 * u ^ 5 := by
      have : (D : ℝ) ≤ D * u := le_mul_of_one_le_right hD0 hu
      linarith
    have hu5' : u ≤ u ^ 5 := le_self_pow₀ hu (by norm_num)
    have e5 : T ^ 5 = 131072 ^ 5 * u ^ 5 := by rw [hT]; ring
    rw [e5]
    have key : u + (44 * (2000 * u) + 7) * (2 * (D : ℝ)) = u + 176000 * (D * u) + 14 * D := by
      ring
    rw [key, show (131072 : ℝ) ^ 5 = 38685626227668133590597632 by norm_num]
    linarith
  have hlogT : 0 ≤ log T := log_nonneg (by linarith)
  calc (Fintype.card G : ℝ) < T ^ n := hcard
    _ = exp (n * log T) := by rw [← log_pow, exp_log (by positivity)]
    _ ≤ exp (T ^ 5 * log T) := exp_le_exp.2 (mul_le_mul_of_nonneg_right hnT hlogT)

end Erdos142Lean.KelleyMeka
