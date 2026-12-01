/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LogLog

/-!
# Radius loss paid for by density gain

A weaker hypothesis than a constant radius ratio already removes the `log log`: each step may
shrink the radius by an arbitrary amount, as long as the shrink is paid for by the density
gain of that step. Precisely, `KmStepSupplyPaid ℓ M D J C₀ λ` asks for a step with
`ρ' ≥ λ · (α/α')^C₀ · ρ`, where `α → α'` is the density gain. Since the total gain over the
iteration is at most `1/α₀ ≤ 2^ℓ`, the final radius is `≥ λ^K 2^(-C₀ ℓ)`, and the iteration
costs `D (K log (1/λ) + C₀ ℓ)`, linear in `u` per frequency. Sphere-like states (narrowing by
`t` gains `t^(-2)`, see `docs/ROUTE_TO_1_5.md`) satisfy this shape with `C₀ = 1`.

* `kmStepSupplyPaid_of_supply`: a constant-ratio step is a paid step with `C₀ = 0`.
* `km_group_bound_of_paid_supply`: the iteration for a paid step.
* `km_card_lt_exp_of_paid_supply`: `|G| < exp(10⁶⁰ (a+1)(1 + log (1/λ₀) + C₀) u^(a+2))`.
* `rothNumberNat_le_of_logLogFreePaidStep`: the resulting `r₃(N) ≤ 12 N exp(-c (log N)^(1/6))`.

These are conditional: no paid step with constant `λ₀` and `M ≲ u⁴` is proved here.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- One density-increment step whose radius loss is paid for by the density gain:
`ρ' ≥ λ (α/α')^C₀ ρ`. -/
def KmStepSupplyPaid (ℓ M D J C₀ : ℕ) (lam : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), Γ.card + M ≤ D → 0 < ρ → ρ ≤ 1 →
    IsRegularRadius Γ ρ (ρ / (2 * J)) kmKap6 → ∀ A : Finset G, ThreeAPFree (A : Set G) →
    A ⊆ bohr Γ ρ → (1 / 2 : ℝ) ^ ℓ ≤ (A.card : ℝ) / (bohr Γ ρ).card →
    16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ (ρ / (4 * J))).card →
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A' : Finset G), Γ'.card ≤ Γ.card + M ∧
      lam * (((A.card : ℝ) / (bohr Γ ρ).card) / ((A'.card : ℝ) / (bohr Γ' ρ').card)) ^ C₀ * ρ
        ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularRadius Γ' ρ' (ρ' / (2 * J)) kmKap6 ∧
      A' ⊆ bohr Γ' ρ' ∧ ThreeAPFree (A' : Set G) ∧
      (1 + 1 / 2000) * ((A.card : ℝ) / (bohr Γ ρ).card) ≤ (A'.card : ℝ) / (bohr Γ' ρ').card

/-- A constant-ratio step is a paid step with `C₀ = 0`. -/
theorem kmStepSupplyPaid_of_supply {ℓ M D J : ℕ} {lam : ℝ}
    (h : KmStepSupply (G := G) ℓ M D J lam) : KmStepSupplyPaid (G := G) ℓ M D J 0 lam := by
  intro Γ ρ hΓD hρ0 hρ1 hreg A hA hAB hd hsize
  obtain ⟨Γ', ρ', A', h1, h2, h3, h4, h5, h6, h7⟩ := h Γ ρ hΓD hρ0 hρ1 hreg A hA hAB hd hsize
  exact ⟨Γ', ρ', A', h1, by simpa using h2, h3, h4, h5, h6, h7⟩

/-- **Every step is paid, with `C₀ ≈ 2000 log(1/λ)`.** A step with ratio `λ` and gain
`≥ 1 + 1/2000` is a paid step with `λ₀ = 1` as soon as `(1 + 1/2000)^(-C₀) ≤ λ`. For the proved
`1/6` step `λ ≈ u^(-38)`, so `C₀ ≈ 76000 log u` grows with `u`, and the constant
`B = 5·10⁶⁰ (1 + C₀)` in `rothNumberNat_le_of_logLogFreePaidStep` brings back the `log log`.
Batching nested steps therefore never helps by itself: a paid step needs `C₀` bounded. -/
theorem kmStepSupplyPaid_of_supply_pow {ℓ M D J C₀ : ℕ} {lam : ℝ}
    (hC : ((1 + 1 / 2000 : ℝ) ^ C₀)⁻¹ ≤ lam)
    (h : KmStepSupply (G := G) ℓ M D J lam) : KmStepSupplyPaid (G := G) ℓ M D J C₀ 1 := by
  intro Γ ρ hΓD hρ0 hρ1 hreg A hA hAB hd hsize
  obtain ⟨Γ', ρ', A', h1, h2, h3, h4, h5, h6, h7⟩ := h Γ ρ hΓD hρ0 hρ1 hreg A hA hAB hd hsize
  refine ⟨Γ', ρ', A', h1, ?_, h3, h4, h5, h6, h7⟩
  set d := (A.card : ℝ) / (bohr Γ ρ).card
  set d' := (A'.card : ℝ) / (bohr Γ' ρ').card
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hd'0 : 0 < d' := by nlinarith
  have hq : d / d' ≤ (1 + 1 / 2000 : ℝ)⁻¹ := by
    rw [div_le_iff₀ hd'0, ← div_eq_inv_mul, le_div_iff₀ (by norm_num)]; linarith
  have hq0 : 0 ≤ d / d' := by positivity
  have hpow : (d / d') ^ C₀ ≤ ((1 + 1 / 2000 : ℝ) ^ C₀)⁻¹ := by
    rw [← inv_pow]; exact pow_le_pow_left₀ hq0 hq _
  calc 1 * (d / d') ^ C₀ * ρ ≤ lam * ρ := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right (hpow.trans hC) hρ0.le
    _ ≤ ρ' := h2

/-- **The iteration for a paid step.** `|G| < 16 · 4^ℓ / ((λ^K 2^(-C₀ ℓ)/(4J))/11)^(2D)` with
`K = kmIt ℓ` and `D = (K + 1) M`. -/
theorem km_group_bound_of_paid_supply (ℓ M J C₀ : ℕ) (hJ : 0 < J) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hsup : KmStepSupplyPaid (G := G) ℓ M ((kmIt ℓ + 1) * M) J C₀ lam)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((lam ^ kmIt ℓ * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J)) / 11) ^ (2 * ((kmIt ℓ + 1) * M)) := by
  classical
  set a : ℝ := (1 / 2 : ℝ) ^ ℓ with ha
  have ha0 : 0 < a := by positivity
  set K := kmIt ℓ with hKdef
  set D := (K + 1) * M with hDdef
  let S := Finset (AddChar G ℂ) × ℝ × Finset G
  let dens : S → ℝ := fun x => (x.2.2.card : ℝ) / (bohr x.1 x.2.1).card
  let Inv : ℕ → S → Prop := fun k x => x.1.card ≤ k * M ∧
    lam ^ k * (a / dens x) ^ C₀ ≤ x.2.1 ∧ x.2.1 ≤ 1 ∧
    IsRegularRadius x.1 x.2.1 (x.2.1 / (2 * J)) kmKap6 ∧ x.2.2 ⊆ bohr x.1 x.2.1 ∧
    ThreeAPFree (x.2.2 : Set G) ∧ a ≤ dens x
  let Good : S → Prop := fun x => x.1.card + M ≤ D ∧
    16 / a ^ 2 ≤ (bohr x.1 (x.2.1 / (4 * J))).card
  have hpos : ∀ k x, Inv k x → 0 < x.2.1 := by
    rintro k ⟨Γ, ρ, B⟩ ⟨-, hρ, -, -, -, -, hd⟩
    have hd0 : 0 < dens (Γ, ρ, B) := ha0.trans_le hd
    exact lt_of_lt_of_le (by positivity) hρ
  have hle : ∀ k x, Inv k x → dens x ≤ 1 := by
    rintro k ⟨Γ, ρ, B⟩ hI
    have hρ0 := hpos k _ hI
    obtain ⟨-, -, -, -, hB, -, -⟩ := hI
    change (B.card : ℝ) / (bohr Γ ρ).card ≤ 1
    rw [div_le_one (by exact_mod_cast (bohr_nonempty Γ hρ0.le).card_pos)]
    exact_mod_cast Finset.card_le_card hB
  have hG0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hdA : a ≤ dens (∅, 1, A) := by
    change a ≤ (A.card : ℝ) / (bohr ∅ 1).card
    rw [bohr_empty, card_univ, le_div_iff₀ hG0]; exact hdens
  have h0 : Inv 0 (∅, 1, A) := by
    refine ⟨by simp, ?_, le_rfl, ?_, by simp [bohr_empty], hA, hdA⟩
    · have hd0 : 0 < dens (∅, 1, A) := ha0.trans_le hdA
      have h1 : a / dens (∅, 1, A) ≤ 1 := (div_le_one hd0).2 hdA
      change lam ^ 0 * (a / dens (∅, 1, A)) ^ C₀ ≤ 1
      rw [pow_zero, one_mul]
      exact pow_le_one₀ (by positivity) h1
    · unfold IsRegularRadius; rw [bohr_empty, bohr_empty]
      have : (0 : ℝ) ≤ (univ : Finset G).card := Nat.cast_nonneg _
      exact le_mul_of_one_le_left this (by unfold kmKap6; norm_num)
  have hstep : ∀ k x, Inv k x → Good x → ∃ y, Inv (k + 1) y ∧
      (1 + 1 / 2000) * dens x ≤ dens y := by
    rintro k ⟨Γ, ρ, B⟩ hI ⟨hΓD, hsize⟩
    have hρ0 := hpos k _ hI
    obtain ⟨hΓ, hρ, hρ1, hreg, hB, hBf, hd⟩ := hI
    obtain ⟨Γ', ρ', A', hΓ', hρ', hρ'ρ, hreg', hA'B, hA', hd'⟩ :=
      hsup Γ ρ hΓD hρ0 hρ1 hreg B hBf hB hd hsize
    have hd0 : 0 < dens (Γ, ρ, B) := ha0.trans_le hd
    have hdd : dens (Γ, ρ, B) ≤ (1 + 1 / 2000) * dens (Γ, ρ, B) := by linarith
    have hd'0 : 0 < dens (Γ', ρ', A') := by
      have : (1 + 1 / 2000) * dens (Γ, ρ, B) ≤ dens (Γ', ρ', A') := hd'
      linarith
    refine ⟨(Γ', ρ', A'), ⟨?_, ?_, hρ'ρ.trans hρ1, hreg', hA'B, hA', ?_⟩, hd'⟩
    · change Γ'.card ≤ (k + 1) * M
      have hΓ0 : Γ.card ≤ k * M := hΓ
      rw [Nat.succ_mul]; omega
    · change lam ^ (k + 1) * (a / dens (Γ', ρ', A')) ^ C₀ ≤ ρ'
      have hρ'' : lam * (dens (Γ, ρ, B) / dens (Γ', ρ', A')) ^ C₀ * ρ ≤ ρ' := hρ'
      have e : lam ^ (k + 1) * (a / dens (Γ', ρ', A')) ^ C₀ =
          lam * (dens (Γ, ρ, B) / dens (Γ', ρ', A')) ^ C₀ *
            (lam ^ k * (a / dens (Γ, ρ, B)) ^ C₀) := by
        rw [pow_succ]
        have : a / dens (Γ', ρ', A') = (dens (Γ, ρ, B) / dens (Γ', ρ', A')) *
            (a / dens (Γ, ρ, B)) := by field_simp
        rw [this, mul_pow]; ring
      rw [e]
      calc _ ≤ lam * (dens (Γ, ρ, B) / dens (Γ', ρ', A')) ^ C₀ * ρ :=
            mul_le_mul_of_nonneg_left hρ (by positivity)
        _ ≤ ρ' := hρ''
    · have : a ≤ dens (Γ, ρ, B) := hd
      change a ≤ dens (Γ', ρ', A')
      have : (1 + 1 / 2000) * dens (Γ, ρ, B) ≤ dens (Γ', ρ', A') := hd'
      linarith
  obtain ⟨k, ⟨Γ, ρ, B⟩, hInv, hGood, hk⟩ := density_iteration Inv dens Good
    (by norm_num : (0 : ℝ) < 1 / 2000) ha0 hle (∅, 1, A) h0 hdA hstep
  have hd1 := hle k _ hInv
  have hρ0 := hpos k _ hInv
  obtain ⟨hΓ, hρ, hρ1, -, -, -, hda⟩ := hInv
  change (Γ.card ≤ k * M) at hΓ
  change lam ^ k * (a / dens (Γ, ρ, B)) ^ C₀ ≤ ρ at hρ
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
  have hρK : lam ^ K * a ^ C₀ ≤ ρ := by
    have h1 : lam ^ K ≤ lam ^ k := pow_le_pow_of_le_one hlam0.le hlam1 hkK.le
    have h2 : a ≤ a / dens (Γ, ρ, B) := by
      rw [le_div_iff₀ hd0]; exact mul_le_of_le_one_right ha0.le hd1
    have h3 : a ^ C₀ ≤ (a / dens (Γ, ρ, B)) ^ C₀ := pow_le_pow_left₀ ha0.le h2 _
    calc lam ^ K * a ^ C₀ ≤ lam ^ k * (a / dens (Γ, ρ, B)) ^ C₀ :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
      _ ≤ ρ := hρ
  have hb0 : 0 < lam ^ K * a ^ C₀ / (4 * J) / 11 := by positivity
  have hbs : lam ^ K * a ^ C₀ / (4 * J) / 11 ≤ ρ / (4 * J) / 11 := by
    gcongr
  have hb1 : lam ^ K * a ^ C₀ / (4 * J) / 11 ≤ 1 := by
    have : ρ / (4 * J) / 11 ≤ 1 := by
      rw [div_le_one (by norm_num)]; linarith
    linarith
  have hpow : (lam ^ K * a ^ C₀ / (4 * J) / 11) ^ (2 * D) ≤
      (ρ / (4 * J) / 11) ^ (2 * Γ.card) :=
    (pow_le_pow_of_le_one hb0.le hb1 (by omega)).trans (pow_le_pow_left₀ hb0.le hbs _)
  rw [lt_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left hpow hG0.le
  rw [mul_comm] at hcb
  linarith only [this, hcb, hsmall]

/-- **No `log log` from a paid step.** A paid step (`ρ' ≥ λ (α/α')^C₀ ρ`) with `M ≤ 10¹⁶ u^a`,
`J ≤ 72002 (K+1) M` and `λ ≥ λ₀ > 0` forces
`|G| < exp(10⁶⁰ (a+1) (1 + log (1/λ₀) + C₀) u^(a+2))`, `u = ℓ + 1`. -/
theorem km_card_lt_exp_of_paid_supply (a ℓ M J C₀ : ℕ) (hJ0 : 0 < J) {lam lam₀ : ℝ}
    (hlam₀ : 0 < lam₀)
    (hM : (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ a)
    (hJ : (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ))
    (hlam : lam₀ ≤ lam) (hlam1 : lam ≤ 1)
    (hsup : KmStepSupplyPaid (G := G) ℓ M ((kmIt ℓ + 1) * M) J C₀ lam)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) <
      exp (10 ^ 60 * ((a : ℝ) + 1) * (1 + log (1 / lam₀) + C₀) * ((ℓ : ℝ) + 1) ^ (a + 2)) := by
  have hu := one_le_u ℓ
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  set C : ℝ := 10 ^ 30 with hC
  set T : ℝ := C * u with hT
  have hC1 : (1 : ℝ) ≤ C := by rw [hC]; norm_num
  have hT1 : (10 ^ 30 : ℝ) ≤ T := by rw [hT]; nlinarith
  have hT0 : 0 < T := by linarith
  have hlam0 : 0 < lam := hlam₀.trans_le hlam
  have hG := km_group_bound_of_paid_supply ℓ M J C₀ hJ0 hlam0 hlam1 hsup A hA hdens
  set K := kmIt ℓ with hKdef
  set D : ℕ := (K + 1) * M with hDdef
  set c : ℝ := 2001 * 10 ^ 16 with hc
  set L : ℝ := log (1 / lam₀) with hL
  have hlam₀1 : lam₀ ≤ 1 := hlam.trans hlam1
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hlam₀]; linarith)
  clear_value c C
  have hK : ((K : ℕ) : ℝ) = 2000 * u := by rw [hKdef]; unfold kmIt; push_cast; ring
  have hD : (D : ℝ) ≤ c * u ^ (a + 1) := by
    have e : (D : ℝ) = (2000 * u + 1) * M := by rw [hDdef]; push_cast; rw [hK]
    rw [e]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    calc (2000 * u + 1) * (M : ℝ) ≤ (2001 * u) * (10 ^ 16 * u ^ a) :=
          mul_le_mul (by linarith) hM hM0 (by positivity)
      _ = _ := by rw [hc, pow_succ]; ring
  have hCa : C ≤ C ^ (a + 1) := le_self_pow₀ hC1 (by omega)
  have hJT : 4 * (J : ℝ) * 11 ≤ T ^ (a + 1) := by
    have hJ' : (J : ℝ) ≤ 72002 * (c * u ^ (a + 1)) :=
      hJ.trans (mul_le_mul_of_nonneg_left hD (by norm_num))
    have e : T ^ (a + 1) = C ^ (a + 1) * u ^ (a + 1) := by rw [hT, mul_pow]
    rw [e]
    have hc' : 44 * 72002 * c ≤ C := by rw [hc, hC]; norm_num
    have hu0 : (0 : ℝ) ≤ u ^ (a + 1) := by positivity
    calc 4 * (J : ℝ) * 11 ≤ 44 * (72002 * (c * u ^ (a + 1))) := by linarith
      _ = (44 * 72002 * c) * u ^ (a + 1) := by ring
      _ ≤ C ^ (a + 1) * u ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (hc'.trans hCa) hu0
  have hbase : lam₀ ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / T ^ (a + 1) ≤
      lam ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J) / 11 := by
    have hlK : lam₀ ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ ≤ lam ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam₀.le hlam K) (by positivity)
    rw [div_div]
    calc lam₀ ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / T ^ (a + 1)
        ≤ lam ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / T ^ (a + 1) :=
          div_le_div_of_nonneg_right hlK (by positivity)
      _ ≤ lam ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J * 11) := by
          gcongr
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
  have hb0 : 0 < lam₀ ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / T ^ (a + 1) := by positivity
  have hcard : (Fintype.card G : ℝ) <
      T ^ (ℓ + 1) / (lam₀ ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / T ^ (a + 1)) ^ (2 * D) := by
    calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
          (lam ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J) / 11) ^ (2 * D) := hG
      _ ≤ T ^ (ℓ + 1) / (lam₀ ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / T ^ (a + 1)) ^ (2 * D) := by gcongr
  have hY0 : 0 < T ^ (ℓ + 1) / (lam₀ ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / T ^ (a + 1)) ^ (2 * D) := by
    positivity
  have hlogY : log (T ^ (ℓ + 1) / (lam₀ ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / T ^ (a + 1)) ^ (2 * D)) =
      ((ℓ + 1 : ℕ) + ((a + 1 : ℕ) : ℝ) * (2 * D : ℕ)) * log T + ((K : ℝ) * (2 * D : ℕ)) * L +
        (C₀ : ℝ) * ℓ * (2 * D : ℕ) * log 2 := by
    have hlL : log lam₀ = -L := by rw [hL, one_div, log_inv, neg_neg]
    have hl2 : log (1 / 2 : ℝ) = -log 2 := by rw [one_div, log_inv]
    have e1 : log (lam₀ ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀) =
        K * log lam₀ + C₀ * (ℓ * log (1 / 2 : ℝ)) := by
      rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
    rw [log_div (by positivity) (by positivity), log_pow, log_pow, log_div (by positivity)
      (by positivity), e1, log_pow, hlL, hl2]
    push_cast; ring
  have hlogT : log T ≤ T := (log_le_sub_one_of_pos hT0).trans (by linarith)
  have hlogT0 : 0 ≤ log T := log_nonneg (by linarith)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hbound0 : ((ℓ + 1 : ℕ) + ((a + 1 : ℕ) : ℝ) * (2 * D : ℕ)) * log T +
      ((K : ℝ) * (2 * D : ℕ)) * L ≤ 10 ^ 60 * ((a : ℝ) + 1) * (1 + L) * u ^ (a + 2) := by
    push_cast
    rw [hK, ← hudef]
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hua : u ^ 2 ≤ u ^ (a + 2) := pow_le_pow_right₀ hu (by omega)
    have hDu : (D : ℝ) * u ≤ c * u ^ (a + 2) := by
      calc (D : ℝ) * u ≤ c * u ^ (a + 1) * u := mul_le_mul_of_nonneg_right hD (by linarith)
        _ = c * u ^ (a + 2) := by rw [pow_succ u (a + 1)]; ring
    have hP : (0 : ℝ) ≤ u ^ (a + 2) := by positivity
    have h1 : (u + (a + 1) * (2 * D)) * log T ≤ (u + (a + 1) * (2 * D)) * T :=
      mul_le_mul_of_nonneg_left hlogT (by positivity)
    have e2 : (u + (a + 1) * (2 * D)) * T = C * u ^ 2 + 2 * C * (a + 1) * (D * u) := by
      rw [hT]; ring
    have h3 : 2000 * u * (2 * D) * L = 4000 * (D * u) * L := by ring
    have hcC : 2 * C * c ≤ 10 ^ 60 / 2 := by rw [hc, hC]; norm_num
    have hC' : C ≤ 10 ^ 60 / 2 := by rw [hC]; norm_num
    have h4c : 4000 * c ≤ 10 ^ 60 := by rw [hc]; norm_num
    have hc0 : 0 ≤ c := by rw [hc]; norm_num
    have hA1 : C * u ^ 2 ≤ 10 ^ 60 / 2 * ((a + 1) * u ^ (a + 2)) := by
      have : u ^ 2 ≤ (a + 1) * u ^ (a + 2) :=
        hua.trans (le_mul_of_one_le_left hP (by linarith))
      calc C * u ^ 2 ≤ 10 ^ 60 / 2 * u ^ 2 := mul_le_mul_of_nonneg_right hC' (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by norm_num)
    have hA2 : 2 * C * (a + 1) * (D * u) ≤ 10 ^ 60 / 2 * ((a + 1) * u ^ (a + 2)) := by
      have : 2 * C * (D * u) ≤ 10 ^ 60 / 2 * u ^ (a + 2) := by
        calc 2 * C * (D * u) ≤ 2 * C * (c * u ^ (a + 2)) :=
              mul_le_mul_of_nonneg_left hDu (by linarith)
          _ = (2 * C * c) * u ^ (a + 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hcC hP
      have h' := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ a + 1)
      calc 2 * C * (a + 1) * (D * u) = (a + 1) * (2 * C * (D * u)) := by ring
        _ ≤ (a + 1) * (10 ^ 60 / 2 * u ^ (a + 2)) := h'
        _ = _ := by ring
    have hA3 : 4000 * (D * u) * L ≤ 10 ^ 60 * ((a + 1) * L * u ^ (a + 2)) := by
      have : 4000 * (D * u) ≤ 10 ^ 60 * u ^ (a + 2) := by
        calc 4000 * (D * u) ≤ 4000 * (c * u ^ (a + 2)) :=
              mul_le_mul_of_nonneg_left hDu (by norm_num)
          _ = (4000 * c) * u ^ (a + 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h4c hP
      have h' : 4000 * (D * u) * L ≤ 10 ^ 60 * u ^ (a + 2) * L :=
        mul_le_mul_of_nonneg_right this hL0
      have h'' : 10 ^ 60 * u ^ (a + 2) * L ≤ 10 ^ 60 * ((a + 1) * L * u ^ (a + 2)) := by
        have : 0 ≤ 10 ^ 60 * u ^ (a + 2) * L := mul_nonneg (mul_nonneg (by norm_num) hP) hL0
        calc 10 ^ 60 * u ^ (a + 2) * L ≤ (a + 1) * (10 ^ 60 * u ^ (a + 2) * L) :=
              le_mul_of_one_le_left this (by linarith)
          _ = _ := by ring
      linarith
    have e' : 10 ^ 60 * ((a : ℝ) + 1) * (1 + L) * u ^ (a + 2) =
        10 ^ 60 / 2 * ((a + 1) * u ^ (a + 2)) + 10 ^ 60 / 2 * ((a + 1) * u ^ (a + 2)) +
          10 ^ 60 * ((a + 1) * L * u ^ (a + 2)) := by ring
    rw [e']
    linarith [h1, e2, h3, hA1, hA2, hA3]
  have hextra : (C₀ : ℝ) * ℓ * (2 * D : ℕ) * log 2 ≤
      10 ^ 60 * ((a : ℝ) + 1) * C₀ * u ^ (a + 2) := by
    have hl2 : log 2 ≤ 1 := by have := log_two_lt_d9; linarith
    have hl20 : 0 ≤ log 2 := log_nonneg (by norm_num)
    have hC0 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
    have hℓu : (ℓ : ℝ) ≤ u := by rw [hudef]; linarith
    have hP : (0 : ℝ) ≤ u ^ (a + 2) := by positivity
    have hDu : (D : ℝ) * u ≤ c * u ^ (a + 2) := by
      calc (D : ℝ) * u ≤ c * u ^ (a + 1) * u := mul_le_mul_of_nonneg_right hD (by linarith)
        _ = c * u ^ (a + 2) := by rw [pow_succ u (a + 1)]; ring
    have h2c : 2 * c ≤ 10 ^ 60 := by rw [hc]; norm_num
    push_cast
    have s1 : (C₀ : ℝ) * ℓ * (2 * D) * log 2 ≤ C₀ * (2 * (D * u)) := by
      have : (ℓ : ℝ) * log 2 ≤ u :=
        (mul_le_of_le_one_right (Nat.cast_nonneg ℓ) hl2).trans hℓu
      have hD0' : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      calc (C₀ : ℝ) * ℓ * (2 * D) * log 2 = C₀ * (2 * D) * (ℓ * log 2) := by ring
        _ ≤ C₀ * (2 * D) * u := mul_le_mul_of_nonneg_left this (by positivity)
        _ = C₀ * (2 * (D * u)) := by ring
    have s2 : (C₀ : ℝ) * (2 * (D * u)) ≤ C₀ * (10 ^ 60 * u ^ (a + 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC0
      calc 2 * ((D : ℝ) * u) ≤ 2 * (c * u ^ (a + 2)) := by linarith
        _ = (2 * c) * u ^ (a + 2) := by ring
        _ ≤ 10 ^ 60 * u ^ (a + 2) := mul_le_mul_of_nonneg_right h2c hP
    have s3 : (C₀ : ℝ) * (10 ^ 60 * u ^ (a + 2)) ≤ 10 ^ 60 * ((a : ℝ) + 1) * C₀ * u ^ (a + 2) := by
      have h0 : 0 ≤ (C₀ : ℝ) * (10 ^ 60 * u ^ (a + 2)) :=
        mul_nonneg hC0 (mul_nonneg (by norm_num) hP)
      have ha1 : (1 : ℝ) ≤ (a : ℝ) + 1 := by have := (Nat.cast_nonneg a : (0 : ℝ) ≤ a); linarith
      calc (C₀ : ℝ) * (10 ^ 60 * u ^ (a + 2)) ≤ ((a : ℝ) + 1) * (C₀ * (10 ^ 60 * u ^ (a + 2))) :=
            le_mul_of_one_le_left h0 ha1
        _ = _ := by ring
    linarith
  have hbound : ((ℓ + 1 : ℕ) + ((a + 1 : ℕ) : ℝ) * (2 * D : ℕ)) * log T +
      ((K : ℝ) * (2 * D : ℕ)) * L + (C₀ : ℝ) * ℓ * (2 * D : ℕ) * log 2 ≤
      10 ^ 60 * ((a : ℝ) + 1) * (1 + L + C₀) * u ^ (a + 2) := by
    have e : 10 ^ 60 * ((a : ℝ) + 1) * (1 + L + C₀) * u ^ (a + 2) =
        10 ^ 60 * ((a : ℝ) + 1) * (1 + L) * u ^ (a + 2) +
          10 ^ 60 * ((a : ℝ) + 1) * C₀ * u ^ (a + 2) := by
      ring
    rw [e]; linarith
  calc (Fintype.card G : ℝ) < _ := hcard
    _ = exp (log (T ^ (ℓ + 1) / (lam₀ ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / T ^ (a + 1)) ^ (2 * D))) :=
        (exp_log hY0).symm
    _ ≤ _ := by rw [hlogY]; exact exp_le_exp.2 hbound


/-- **The weaker missing hypothesis.** A paid step (`KmStepSupplyPaid`, radius loss
`λ₀ (α/α')^C₀`) with the rank and regularity budgets of the `1/6` proof, in every finite abelian
group of odd order. `LogLogFreeStep λ₀` is the case `C₀ = 0`. -/
def LogLogFreePaidStep (C₀ : ℕ) (lam₀ : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Function.Injective (fun x : G => x + x) →
    ∀ ℓ : ℕ, ∃ (M J : ℕ) (lam : ℝ), 0 < J ∧ (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 4 ∧
      (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ) ∧ lam₀ ≤ lam ∧ lam ≤ 1 ∧
      KmStepSupplyPaid (G := G) ℓ M ((kmIt ℓ + 1) * M) J C₀ lam

/-- **Conditional `r₃` bound with no `log log`, from a paid step.** If
`LogLogFreePaidStep C₀ λ₀` holds for some `λ₀ > 0`, then for `N ≥ 1`,
`r₃(N) ≤ 12 N exp(-log 2 · (log N / B)^(1/6))` with `B = 5·10⁶⁰ (1 + log (1/λ₀) + C₀)`. -/
theorem rothNumberNat_le_of_logLogFreePaidStep {C₀ : ℕ} {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hstep : LogLogFreePaidStep C₀ lam₀) (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N *
      exp (-(log 2 * (log N / (5 * 10 ^ 60 * (1 + log (1 / lam₀) + C₀))) ^ (1 / 6 : ℝ))) := by
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; push_cast; positivity
  obtain ⟨A, hfree, hdens, hodd⟩ := Erdos142Lean.Bourgain.exists_zmod_data N
  have hM : (0 : ℝ) < 2 * N + 1 := by positivity
  have hNle : (rothNumberNat N : ℝ) ≤ N := by exact_mod_cast rothNumberNat_le N
  have hpR : (0 : ℝ) < rothNumberNat N := by exact_mod_cast hpos
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = rothNumberNat N / (2 * N + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one hM]; linarith
  rw [← hδ] at hdens
  have hex : ∃ ℓ : ℕ, (1 / 2 : ℝ) ^ ℓ ≤ δ := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ0 (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  classical
  set ℓ := Nat.find hex with hℓdef
  have hℓ : (1 / 2 : ℝ) ^ ℓ ≤ δ := Nat.find_spec hex
  have hmin : δ < 2 * (1 / 2 : ℝ) ^ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · rw [h0]; linarith
    · have := Nat.find_min hex (show ℓ - 1 < ℓ by omega)
      push Not at this
      have e : (1 / 2 : ℝ) ^ (ℓ - 1) = 2 * (1 / 2 : ℝ) ^ ℓ := by
        conv_rhs => rw [show ℓ = ℓ - 1 + 1 by omega, pow_succ]
        ring
      linarith
  have hd' : (1 / 2 : ℝ) ^ ℓ * Fintype.card (ZMod (2 * N + 1)) ≤ A.card :=
    le_trans (mul_le_mul_of_nonneg_right hℓ (Nat.cast_nonneg _)) hdens
  have hinj := double_injective_of_odd_card hodd
  obtain ⟨M, J, lam, hJ0, hMb, hJb, hlam, hlam1, hsup⟩ := hstep (ZMod (2 * N + 1)) hinj ℓ
  have key := km_card_lt_exp_of_paid_supply 4 ℓ M J C₀ hJ0 hlam₀ hMb hJb hlam hlam1 hsup A hfree hd'
  rw [ZMod.card] at key
  push_cast at key
  set L : ℝ := log (1 / lam₀) with hL
  set u : ℝ := (ℓ : ℝ) + 1 with hu
  set B : ℝ := 5 * 10 ^ 60 * (1 + L + C₀) with hB
  have hlam₀1 : lam₀ ≤ 1 := hlam.trans hlam1
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hlam₀]; linarith)
  have hB0 : 0 < B := by rw [hB]; positivity
  have hu1 : (1 : ℝ) ≤ u := one_le_u ℓ
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : log N < B * u ^ 6 := by
    have h1 : log (2 * N + 1) < B * u ^ 6 := by
      rw [← exp_lt_exp, exp_log hM]
      calc (2 * (N : ℝ) + 1) < _ := key
        _ = exp (B * u ^ 6) := by rw [hB]; ring_nf
    exact lt_of_le_of_lt (log_le_log (by linarith) (by linarith)) h1
  have hx0 : 0 ≤ log N / B := div_nonneg (log_nonneg hNr) hB0.le
  have hxu : log N / B < u ^ 6 := by
    rw [div_lt_iff₀ hB0]; linarith
  have hroot : (log N / B) ^ (1 / 6 : ℝ) < u := by
    have h := rpow_lt_rpow hx0 hxu (by norm_num : (0 : ℝ) < 1 / 6)
    have e : (u ^ 6) ^ (1 / 6 : ℝ) = u := by
      rw [one_div]
      exact pow_rpow_inv_natCast (by linarith) (by norm_num)
    rwa [e] at h
  have hexp : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ exp (-(log 2 * (log N / B) ^ (1 / 6 : ℝ))) := by
    rw [show (1 / 2 : ℝ) ^ (ℓ + 1) = exp (-(log 2 * (ℓ + 1))) by
      rw [one_div, inv_pow, ← exp_log (by positivity : (0 : ℝ) < 2 ^ (ℓ + 1)), ← exp_neg,
        log_pow]; push_cast; ring_nf]
    refine exp_le_exp.2 (neg_le_neg ?_)
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    exact mul_le_mul_of_nonneg_left hroot.le hl2.le
  have hr : (rothNumberNat N : ℝ) = δ * (2 * N + 1) := by rw [hδ]; field_simp
  rw [hr]
  calc δ * (2 * N + 1) ≤ 2 * (1 / 2 : ℝ) ^ ℓ * (2 * N + 1) := by
        exact mul_le_mul_of_nonneg_right hmin.le hM.le
    _ = 4 * (2 * N + 1) * (1 / 2 : ℝ) ^ (ℓ + 1) := by rw [pow_succ]; ring
    _ ≤ 12 * N * exp (-(log 2 * (log N / B) ^ (1 / 6 : ℝ))) :=
        mul_le_mul (by linarith) hexp (by positivity) (by positivity)

end Erdos142Lean.KelleyMeka
