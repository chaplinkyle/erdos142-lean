/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LogLogPaid

/-!
# Paid steps with an arbitrary constant gain (`docs/BIGJUMP_GENERAL.md` §62)

`KmStepSupplyPaid` hard-codes the density gain `1 + 1/2000`. Round 1 (§61) produces small steps
of gain `1 + κ/2` with a much smaller absolute constant `κ`. This file removes the hard-coding.

* `KmStepSupplyPaidGain g`: the same paid step with gain `1 + g`; `KmStepSupplyPaid` is
  `KmStepSupplyPaidGain (1/2000)` (`kmStepSupplyPaid_iff_gain`, definitional).
* `kmStepSupplyPaidGain_mono`: a larger gain implies a smaller one.
* `exists_gain_nat`: every `g > 0` dominates `1 / (2000 q)` for some natural `q ≥ 1`.
* `km_group_bound_of_paid_supply_gain`: the iteration for gain `1 + g` and any iteration count
  `K` with `2^(ℓ+1) ≤ (1+g)^K`.
* `km_growth_gain`: `K = kmIt (q(ℓ+1) - 1) = 2000 q (ℓ+1)` works for `g = 1/(2000 q)`.
* `km_card_lt_exp_of_group_bound`: the arithmetic half of `km_card_lt_exp_of_paid_supply`,
  taking the group bound as a hypothesis.
* `km_card_lt_exp_of_paid_supply_gain`: `|G| < exp(10⁶⁰ (a+1)(1 + log(1/λ₀) + C₀)(q(ℓ+1))^(a+2))`.
* `LogLogFreePaidStepGain q C₀ λ₀` and `rothNumberNat_le_of_logLogFreePaidStepGain`:
  `r₃(N) ≤ 12 N exp(-log 2 · (log N / B)^(1/6))`, `B = 5·10⁶⁰(1 + log(1/λ₀) + C₀) q⁶`.
  The exponent `1/6` and the absence of `log log` are unchanged; only the constant grows.
* `logLogFreePaidStepGain_one`: `LogLogFreePaidStep` is the case `q = 1`.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Bohr Erdos142Lean.Bourgain Real

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A paid step (`KmStepSupplyPaid`) with density gain `1 + g` instead of `1 + 1/2000`. -/
def KmStepSupplyPaidGain (g : ℝ) (ℓ M D J C₀ : ℕ) (lam : ℝ) : Prop :=
  ∀ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ), Γ.card + M ≤ D → 0 < ρ → ρ ≤ 1 →
    IsRegularRadius Γ ρ (ρ / (2 * J)) kmKap6 → ∀ A : Finset G, ThreeAPFree (A : Set G) →
    A ⊆ bohr Γ ρ → (1 / 2 : ℝ) ^ ℓ ≤ (A.card : ℝ) / (bohr Γ ρ).card →
    16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (bohr Γ (ρ / (4 * J))).card →
    ∃ (Γ' : Finset (AddChar G ℂ)) (ρ' : ℝ) (A' : Finset G), Γ'.card ≤ Γ.card + M ∧
      lam * (((A.card : ℝ) / (bohr Γ ρ).card) / ((A'.card : ℝ) / (bohr Γ' ρ').card)) ^ C₀ * ρ
        ≤ ρ' ∧ ρ' ≤ ρ ∧ IsRegularRadius Γ' ρ' (ρ' / (2 * J)) kmKap6 ∧
      A' ⊆ bohr Γ' ρ' ∧ ThreeAPFree (A' : Set G) ∧
      (1 + g) * ((A.card : ℝ) / (bohr Γ ρ).card) ≤ (A'.card : ℝ) / (bohr Γ' ρ').card

/-- The original paid step is the gain-`1/2000` case. -/
theorem kmStepSupplyPaid_iff_gain {ℓ M D J C₀ : ℕ} {lam : ℝ} :
    KmStepSupplyPaid (G := G) ℓ M D J C₀ lam ↔
      KmStepSupplyPaidGain (G := G) (1 / 2000) ℓ M D J C₀ lam := Iff.rfl

/-- **Bridge.** A step with gain `1 + g` is a step with any smaller gain `1 + g'`. -/
theorem kmStepSupplyPaidGain_mono {g g' : ℝ} (hgg : g' ≤ g) {ℓ M D J C₀ : ℕ} {lam : ℝ}
    (h : KmStepSupplyPaidGain (G := G) g ℓ M D J C₀ lam) :
    KmStepSupplyPaidGain (G := G) g' ℓ M D J C₀ lam := by
  intro Γ ρ hΓD hρ0 hρ1 hreg A hA hAB hd hsize
  obtain ⟨Γ', ρ', A', h1, h2, h3, h4, h5, h6, h7⟩ := h Γ ρ hΓD hρ0 hρ1 hreg A hA hAB hd hsize
  refine ⟨Γ', ρ', A', h1, h2, h3, h4, h5, h6, le_trans ?_ h7⟩
  have hd0 : 0 ≤ (A.card : ℝ) / (bohr Γ ρ).card := by positivity
  exact mul_le_mul_of_nonneg_right (by linarith) hd0

/-- Every constant gain `g > 0` dominates `1/(2000 q)` for a natural `q ≥ 1`. -/
theorem exists_gain_nat {g : ℝ} (hg : 0 < g) : ∃ q : ℕ, 1 ≤ q ∧ 1 / (2000 * (q : ℝ)) ≤ g := by
  refine ⟨⌈1 / (2000 * g)⌉₊ + 1, by omega, ?_⟩
  have hc : 1 / (2000 * g) ≤ (⌈1 / (2000 * g)⌉₊ : ℝ) := Nat.le_ceil _
  have hq : (0 : ℝ) < ((⌈1 / (2000 * g)⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ (by positivity)]
  push_cast at hq ⊢
  rw [div_le_iff₀ (by positivity)] at hc
  nlinarith

theorem km_group_bound_of_paid_supply_gain (ℓ M J C₀ K : ℕ) {g : ℝ} (hg : 0 < g)
    (hK : (2 : ℝ) ^ (ℓ + 1) ≤ (1 + g) ^ K) (hJ : 0 < J) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hsup : KmStepSupplyPaidGain (G := G) g ℓ M ((K + 1) * M) J C₀ lam)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((lam ^ K * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J)) / 11) ^ (2 * ((K + 1) * M)) := by
  classical
  set a : ℝ := (1 / 2 : ℝ) ^ ℓ with ha
  have ha0 : 0 < a := by positivity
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
      (1 + g) * dens x ≤ dens y := by
    rintro k ⟨Γ, ρ, B⟩ hI ⟨hΓD, hsize⟩
    have hρ0 := hpos k _ hI
    obtain ⟨hΓ, hρ, hρ1, hreg, hB, hBf, hd⟩ := hI
    obtain ⟨Γ', ρ', A', hΓ', hρ', hρ'ρ, hreg', hA'B, hA', hd'⟩ :=
      hsup Γ ρ hΓD hρ0 hρ1 hreg B hBf hB hd hsize
    have hd0 : 0 < dens (Γ, ρ, B) := ha0.trans_le hd
    have hdd : dens (Γ, ρ, B) ≤ (1 + g) * dens (Γ, ρ, B) := by nlinarith
    have hd'0 : 0 < dens (Γ', ρ', A') := by
      have : (1 + g) * dens (Γ, ρ, B) ≤ dens (Γ', ρ', A') := hd'
      nlinarith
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
      have : (1 + g) * dens (Γ, ρ, B) ≤ dens (Γ', ρ', A') := hd'
      nlinarith
  obtain ⟨k, ⟨Γ, ρ, B⟩, hInv, hGood, hk⟩ := density_iteration Inv dens Good
    hg ha0 hle (∅, 1, A) h0 hdA hstep
  have hd1 := hle k _ hInv
  have hρ0 := hpos k _ hInv
  obtain ⟨hΓ, hρ, hρ1, -, -, -, hda⟩ := hInv
  change (Γ.card ≤ k * M) at hΓ
  change lam ^ k * (a / dens (Γ, ρ, B)) ^ C₀ ≤ ρ at hρ
  change ρ ≤ 1 at hρ1
  have hkK : k < K := by
    by_contra hcon
    push Not at hcon
    have e1 : (1 + g : ℝ) ^ K ≤ (1 + g) ^ k := pow_le_pow_right₀ (by linarith) hcon
    have e2 := hK
    have e3 : a * 2 ^ (ℓ + 1) = 2 := by
      rw [ha, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have e4 : a * 2 ^ (ℓ + 1) ≤ a * (1 + g) ^ k :=
      mul_le_mul_of_nonneg_left (e2.trans e1) ha0.le
    have : (1 + g : ℝ) ^ k * a ≤ 1 := hk.trans hd1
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


/-- Growth for `g = 1/(2000 q)`: `2^(ℓ+1) ≤ (1 + 1/(2000q))^(kmIt ℓ')` when `ℓ' + 1 = q (ℓ+1)`. -/
lemma km_growth_gain (ℓ q ℓ' : ℕ) (hq : 1 ≤ q) (h : ℓ' + 1 = q * (ℓ + 1)) :
    (2 : ℝ) ^ (ℓ + 1) ≤ (1 + 1 / (2000 * (q : ℝ))) ^ kmIt ℓ' := by
  have hk : kmIt ℓ' = (2000 * q) * (ℓ + 1) := by unfold kmIt; rw [h]; ring
  rw [hk, pow_mul]
  refine pow_le_pow_left₀ (by norm_num) ?_ _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hx : (-2 : ℝ) ≤ 1 / (2000 * (q : ℝ)) := by
    have : (0 : ℝ) ≤ 1 / (2000 * (q : ℝ)) := by positivity
    linarith
  have := one_add_mul_le_pow hx (2000 * q)
  calc (2 : ℝ) = 1 + ((2000 * q : ℕ) : ℝ) * (1 / (2000 * (q : ℝ))) := by
        push_cast; field_simp; norm_num
    _ ≤ _ := this

omit [AddCommGroup G] in
/-- The arithmetic half of `km_card_lt_exp_of_paid_supply`: the group bound of
`km_group_bound_of_paid_supply` (taken as a hypothesis) gives
`|G| < exp(10⁶⁰ (a+1)(1 + log(1/λ₀) + C₀) u^(a+2))`. -/
theorem km_card_lt_exp_of_group_bound (a ℓ M J C₀ : ℕ) (hJ0 : 0 < J) {lam lam₀ : ℝ}
    (hlam₀ : 0 < lam₀)
    (hM : (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ a)
    (hJ : (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ))
    (hlam : lam₀ ≤ lam) (hlam1 : lam ≤ 1)
    (hG : (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((lam ^ kmIt ℓ * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J)) / 11) ^ (2 * ((kmIt ℓ + 1) * M))) :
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


/-- **No `log log` from a paid step with gain `1 + 1/(2000q)`.** With `ℓ' + 1 = q(ℓ+1)` the
iteration runs `kmIt ℓ' = 2000 q (ℓ+1)` steps and the rank budget is `(kmIt ℓ' + 1) M`. -/
theorem km_card_lt_exp_of_paid_supply_gain (a ℓ q M J C₀ : ℕ) (hq : 1 ≤ q) (hJ0 : 0 < J)
    {lam lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hM : (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ a)
    (hJ : (J : ℝ) ≤ 72002 * (((kmIt (q * (ℓ + 1) - 1) + 1) * M : ℕ) : ℝ))
    (hlam : lam₀ ≤ lam) (hlam1 : lam ≤ 1)
    (hsup : KmStepSupplyPaidGain (G := G) (1 / (2000 * (q : ℝ))) ℓ M
      ((kmIt (q * (ℓ + 1) - 1) + 1) * M) J C₀ lam)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp (10 ^ 60 * ((a : ℝ) + 1) * (1 + log (1 / lam₀) + C₀) *
      ((q : ℝ) * ((ℓ : ℝ) + 1)) ^ (a + 2)) := by
  set ℓ' := q * (ℓ + 1) - 1 with hℓ'
  have h1 : ℓ' + 1 = q * (ℓ + 1) := by
    have : 1 ≤ q * (ℓ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hll : ℓ ≤ ℓ' := by nlinarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlam0 : 0 < lam := hlam₀.trans_le hlam
  have hG := km_group_bound_of_paid_supply_gain ℓ M J C₀ (kmIt ℓ') (by positivity)
    (km_growth_gain ℓ q ℓ' hq h1) hJ0 hlam0 hlam1 hsup A hA hdens
  have hu : ((ℓ' : ℝ) + 1) = (q : ℝ) * ((ℓ : ℝ) + 1) := by exact_mod_cast h1
  have hM' : (M : ℝ) ≤ 10 ^ 16 * ((ℓ' : ℝ) + 1) ^ a := by
    refine hM.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
      (by norm_num))
    have : (ℓ : ℝ) ≤ ℓ' := by exact_mod_cast hll
    linarith
  -- monotonicity in the density level: `(1/2)^ℓ' ≤ (1/2)^ℓ`
  have hp : (1 / 2 : ℝ) ^ ℓ' ≤ (1 / 2 : ℝ) ^ ℓ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hll
  have hp0 : (0 : ℝ) < (1 / 2 : ℝ) ^ ℓ' := by positivity
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ0
  have hG' : (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ') ^ 2 /
      ((lam ^ kmIt ℓ' * ((1 / 2 : ℝ) ^ ℓ') ^ C₀ / (4 * J)) / 11) ^ (2 * ((kmIt ℓ' + 1) * M)) := by
    refine hG.trans_le ?_
    have hb0 : 0 < (lam ^ kmIt ℓ' * ((1 / 2 : ℝ) ^ ℓ') ^ C₀ / (4 * J)) / 11 := by positivity
    have hb : (lam ^ kmIt ℓ' * ((1 / 2 : ℝ) ^ ℓ') ^ C₀ / (4 * J)) / 11 ≤
        (lam ^ kmIt ℓ' * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J)) / 11 := by
      gcongr
    have h16 : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ 16 / ((1 / 2 : ℝ) ^ ℓ') ^ 2 := by
      gcongr
    calc 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
          ((lam ^ kmIt ℓ' * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J)) / 11) ^ (2 * ((kmIt ℓ' + 1) * M))
        ≤ 16 / ((1 / 2 : ℝ) ^ ℓ') ^ 2 /
          ((lam ^ kmIt ℓ' * ((1 / 2 : ℝ) ^ ℓ) ^ C₀ / (4 * J)) / 11) ^ (2 * ((kmIt ℓ' + 1) * M)) :=
          by gcongr
      _ ≤ _ := by gcongr
  have key := km_card_lt_exp_of_group_bound a ℓ' M J C₀ hJ0 hlam₀ hM' hJ hlam hlam1 hG'
  rwa [hu] at key

/-- **The missing hypothesis with gain `1 + 1/(2000q)`.** As `LogLogFreePaidStep`, but the step
only gains `1 + 1/(2000q)`, and the rank budget is `(kmIt (q(ℓ+1) - 1) + 1) M`, i.e. room for
`q` times as many steps. -/
def LogLogFreePaidStepGain (q C₀ : ℕ) (lam₀ : ℝ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Function.Injective (fun x : G => x + x) →
    ∀ ℓ : ℕ, ∃ (M J : ℕ) (lam : ℝ), 0 < J ∧ (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 4 ∧
      (J : ℝ) ≤ 72002 * (((kmIt (q * (ℓ + 1) - 1) + 1) * M : ℕ) : ℝ) ∧ lam₀ ≤ lam ∧ lam ≤ 1 ∧
      KmStepSupplyPaidGain (G := G) (1 / (2000 * (q : ℝ))) ℓ M
        ((kmIt (q * (ℓ + 1) - 1) + 1) * M) J C₀ lam

/-- `LogLogFreePaidStep` is the case `q = 1`. -/
theorem logLogFreePaidStepGain_one {C₀ : ℕ} {lam₀ : ℝ} (h : LogLogFreePaidStep C₀ lam₀) :
    LogLogFreePaidStepGain 1 C₀ lam₀ := by
  intro G _ _ hinj ℓ
  obtain ⟨M, J, lam, hJ, hM, hJb, hl, hl1, hs⟩ := h G hinj ℓ
  have e : 1 * (ℓ + 1) - 1 = ℓ := by omega
  refine ⟨M, J, lam, hJ, hM, by rwa [e], hl, hl1, ?_⟩
  rw [e]
  have : (1 / (2000 * ((1 : ℕ) : ℝ))) = 1 / 2000 := by norm_num
  rw [this]; exact hs

/-- **Conditional `r₃` bound with no `log log`, from a paid step of gain `1 + 1/(2000q)`.**
`r₃(N) ≤ 12 N exp(-log 2 · (log N / B)^(1/6))` with `B = 5·10⁶⁰ (1 + log (1/λ₀) + C₀) q⁶`. -/
theorem rothNumberNat_le_of_logLogFreePaidStepGain {q C₀ : ℕ} (hq : 1 ≤ q) {lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hstep : LogLogFreePaidStepGain q C₀ lam₀) (N : ℕ) (hN : 1 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 12 * N *
      exp (-(log 2 * (log N / (5 * 10 ^ 60 * (1 + log (1 / lam₀) + C₀) * (q : ℝ) ^ 6)) ^
        (1 / 6 : ℝ))) := by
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
  have key :=
    km_card_lt_exp_of_paid_supply_gain 4 ℓ q M J C₀ hq hJ0 hlam₀ hMb hJb hlam hlam1 hsup A hfree hd'
  rw [ZMod.card] at key
  push_cast at key
  set L : ℝ := log (1 / lam₀) with hL
  set u : ℝ := (ℓ : ℝ) + 1 with hu
  set B : ℝ := 5 * 10 ^ 60 * (1 + L + C₀) * (q : ℝ) ^ 6 with hB
  have hlam₀1 : lam₀ ≤ 1 := hlam.trans hlam1
  have hL0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ hlam₀]; linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hB0 : 0 < B := by rw [hB]; exact mul_pos (by positivity) (pow_pos hq0 6)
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

/-- The §61 small step (gain `1 + κ/2`, `κ = 2·10⁻⁷`) fits with `q = 5000`. -/
theorem kappa_half_gain_fits : 1 / (2000 * ((5000 : ℕ) : ℝ)) ≤ (2 * (10 : ℝ) ^ (-7 : ℤ)) / 2 := by
  norm_num

end Erdos142Lean.KelleyMeka
