/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.OneStep
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Kelley–Meka: the parameters of one increment step close

`km_increment_step` has an explicit error term. Here we fix the parameters
`ε = 1/(1600k)`, `ε' = 1/2`, `ρ = exp(-8q)` and assume
`4 (17/18)^p ≤ 1/100`, `q ≥ 2`, `k ≥ 8q + 1` and `4 (8/(9α))^p ≤ exp q`.
Then the increment factor is at least `1 + 1/40` (`km_increment_step_clean`):
a 3-AP-free `A` of density `α` has density `≥ (1 + 1/40) α` on a translate of a Bohr set
`B(Λ, exp(-8q)/(|Λ|+1))` with `|Λ| ≤ 8 (log 2 + (n+1) log (4 (8/(9α))^p))`.

With `m ≍ log(2/α)` and `p ≍ m log(2/α)` (sifting), `q ≍ p log(2/α)`, `k ≍ q`, `ε ≍ 1/q` and
`n ≍ q³ log q` (from the hypothesis `4 exp(-(n+1)ε²/2) ≤ (2ε)^q`), the rank is
`O(n p log(2/α)) = polylog(1/α)` and the Bohr radius is `exp(-polylog(1/α))`: the parameters of
a single step close at Kelley–Meka strength.

## Main results

* `Erdos142Lean.KelleyMeka.km_increment_step_clean`
* `Erdos142Lean.KelleyMeka.rothNumberNat_increment`: the same for an extremal set in
  `ZMod (2N+1)`.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Numerical bound for the error term of `km_increment_step` with the parameters of
`km_increment_step_clean`. -/
lemma km_err_le {k : ℕ} {q R : ℝ} (hq : 2 ≤ q) (hk : 8 * q + 1 ≤ k) (hR0 : 0 ≤ R)
    (hR : R ≤ exp q) :
    (4 * k * (1 / (1600 * k)) * 3 ^ (1 / q) +
        (exp (-(8 * q)) ^ 2 + 4 * (1 / 2) ^ (2 * k)) ^ (1 / q)) * R ^ (1 / q) ≤ 1 / 40 := by
  have hq0 : 0 < q := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  -- `R^(1/q) ≤ e`
  have hRq : R ^ (1 / q) ≤ 2.7182818286 := by
    calc R ^ (1 / q) ≤ exp q ^ (1 / q) := rpow_le_rpow hR0 hR (by positivity)
      _ = exp 1 := by rw [← exp_mul, mul_one_div_cancel hq0.ne']
      _ ≤ 2.7182818286 := exp_one_lt_d9.le
  -- first term
  have h3 : (3 : ℝ) ^ (1 / q) ≤ 3 := by
    calc (3 : ℝ) ^ (1 / q) ≤ 3 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one hq0]; linarith)
      _ = 3 := rpow_one 3
  have ht1 : 4 * (k : ℝ) * (1 / (1600 * k)) * (3 : ℝ) ^ (1 / q) ≤ 3 / 400 := by
    rw [show 4 * (k : ℝ) * (1 / (1600 * k)) = 1 / 400 by field_simp; ring]
    linarith
  -- second term
  have hhalf : 4 * (1 / 2 : ℝ) ^ (2 * k) ≤ exp (-(11 * q)) := by
    have e1 : (1 / 2 : ℝ) ^ (2 * k) = exp (((2 * k : ℕ) : ℝ) * (-log 2)) := by
      rw [exp_nat_mul, exp_neg, exp_log (by norm_num), one_div]
    have e2 : (4 : ℝ) = exp (2 * log 2) := by
      rw [show (2 : ℝ) * log 2 = log (2 ^ 2) by rw [log_pow]; norm_num, exp_log (by norm_num)]
      norm_num
    rw [e1, e2, ← exp_add]
    apply exp_le_exp.2
    push_cast
    have hl := log_two_gt_d9
    nlinarith
  have hsmall2 : exp (-(8 * q)) ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * k) ≤ exp (-(10 * q)) := by
    have a1 : exp (-(8 * q)) ^ 2 = exp (-(16 * q)) := by rw [← exp_nat_mul]; ring_nf
    have a2 : exp (-(16 * q)) ≤ exp (-(11 * q)) := exp_le_exp.2 (by linarith)
    have a3 : 2 * exp (-(11 * q)) ≤ exp (-(10 * q)) := by
      have : exp (-(10 * q)) = exp q * exp (-(11 * q)) := by rw [← exp_add]; ring_nf
      rw [this]
      have h2 : (2 : ℝ) ≤ exp q := by
        have := add_one_le_exp q
        linarith
      nlinarith [exp_pos (-(11 * q))]
    rw [a1]; linarith
  have ht2 : (exp (-(8 * q)) ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * k)) ^ (1 / q) ≤ 1 / 1000 := by
    calc (exp (-(8 * q)) ^ 2 + 4 * (1 / 2 : ℝ) ^ (2 * k)) ^ (1 / q)
        ≤ exp (-(10 * q)) ^ (1 / q) := rpow_le_rpow (by positivity) hsmall2 (by positivity)
      _ = exp (-10) := by rw [← exp_mul]; congr 1; field_simp
      _ ≤ 1 / 1000 := by
          rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
          have h1 : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
          rw [h1]
          have h2 := exp_one_gt_d9
          calc (1 / 1000 : ℝ)⁻¹ ≤ 2.7182818283 ^ 10 := by norm_num
            _ ≤ exp 1 ^ 10 := by gcongr
  calc (4 * k * (1 / (1600 * k)) * 3 ^ (1 / q) +
        (exp (-(8 * q)) ^ 2 + 4 * (1 / 2) ^ (2 * k)) ^ (1 / q)) * R ^ (1 / q)
      ≤ (3 / 400 + 1 / 1000) * 2.7182818286 := by
        gcongr
    _ ≤ 1 / 40 := by norm_num

/-- **One Kelley–Meka step with concrete parameters.** Let `x ↦ 2x` be injective on `G` and let
`A` be 3-AP-free of density `α = |A|/N`, with the sifting hypotheses (`m`, `p`) of
`exists_sifted_of_threeAPFree`, `4 (17/18)^p ≤ 1/100`, and `R = 4 (8/(9α))^p`. Let `q ≥ 2` with
`R ≤ exp q`, `k ≥ 8q + 1`, and `n` with `4 exp(-(n+1)ε²/2) ≤ (2ε)^q` for `ε = 1/(1600k)`.
Then there is `Λ` with `|Λ| ≤ 8 (log 2 + (n+1) log R)` and `w` such that
`|A ∩ (w - B)| ≥ (1 + 1/40) α |B|` for `B = B(Λ, exp(-8q)/(|Λ|+1))`. -/
theorem km_increment_step_clean (hinj : Function.Injective fun x : G => x + x) (A : Finset G)
    (hA : ThreeAPFree (A : Set G)) (hdense : 2 * (Fintype.card G : ℝ) ≤ (A.card : ℝ) ^ 2)
    {m p : ℕ} (hm : 1 ≤ m) (hα : (Fintype.card G : ℝ) ≤ A.card * 4 ^ (m + 1))
    (hp : 4 * ((Fintype.card G : ℝ) / A.card) ^ (2 * m + 3) * (9 / 8) ^ p ≤
      (1 / 4) ^ (2 * m + 3) * (19 / 16) ^ p)
    (hp100 : 4 * (17 / 18 : ℝ) ^ p ≤ 1 / 100)
    {q : ℝ} (hq : 2 ≤ q) (hR : 4 * (8 * Fintype.card G / (9 * A.card)) ^ p ≤ exp q)
    {k : ℕ} (hk : 8 * q + 1 ≤ k) (n : ℕ)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * (1 / (1600 * k)) ^ 2 / 2)) ≤
      (2 * (1 / (1600 * k))) ^ q) :
    ∃ Λ : Finset (AddChar G ℂ),
      (Λ.card : ℝ) ≤ 8 * (log 2 + (n + 1) * log (4 * (8 * Fintype.card G / (9 * A.card)) ^ p)) ∧
      ∃ w : G, (1 + 1 / 40) * ((A.card : ℝ) / Fintype.card G) *
          (bohr Λ (exp (-(8 * q)) / (Λ.card + 1))).card ≤
        ((bohr Λ (exp (-(8 * q)) / (Λ.card + 1))).filter fun b => w - b ∈ A).card := by
  have hk0 : (0 : ℝ) < k := by linarith
  have hε : (0 : ℝ) < 1 / (1600 * k) := by positivity
  obtain ⟨Λ, hcard, w, hw⟩ := km_increment_step hinj A hA hdense hm hα hp n hε hq hsmall
    (ε' := 1 / 2) (by norm_num) (ρ := exp (-(8 * q))) (exp_pos _).le k
  refine ⟨Λ, by nlinarith, w, ?_⟩
  have hR0 : (0 : ℝ) ≤ 4 * (8 * Fintype.card G / (9 * A.card)) ^ p := by positivity
  have herr := km_err_le hq hk hR0 hR
  refine le_trans ?_ hw
  have hB : (0 : ℝ) ≤ (bohr Λ (exp (-(8 * q)) / (Λ.card + 1))).card := Nat.cast_nonneg _
  have hα0 : (0 : ℝ) ≤ (A.card : ℝ) / Fintype.card G := by positivity
  have hfac : 1 + 1 / 40 ≤ 17 / 16 * (1 - 4 * (17 / 18) ^ p -
      (4 * k * (1 / (1600 * k)) * 3 ^ (1 / q) +
        (exp (-(8 * q)) ^ 2 + 4 * (1 / 2) ^ (2 * k)) ^ (1 / q)) *
        (4 * (8 * Fintype.card G / (9 * A.card)) ^ p) ^ (1 / q)) := by
    linarith
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hα0) hB
  exact this

/-- **One Kelley–Meka step for an extremal set in `ZMod (2N+1)`.** `km_increment_step_clean`
for a 3-AP-free `A ⊆ ZMod (2N+1)` of size `r = rothNumberNat N` (the image of an extremal set in
`[0, N)`), with `M = 2N + 1`. -/
theorem rothNumberNat_increment (N : ℕ) {m p : ℕ} (hm : 1 ≤ m)
    (hdense : 2 * ((2 * N + 1 : ℕ) : ℝ) ≤ (rothNumberNat N : ℝ) ^ 2)
    (hα : ((2 * N + 1 : ℕ) : ℝ) ≤ rothNumberNat N * 4 ^ (m + 1))
    (hp : 4 * (((2 * N + 1 : ℕ) : ℝ) / rothNumberNat N) ^ (2 * m + 3) * (9 / 8) ^ p ≤
      (1 / 4) ^ (2 * m + 3) * (19 / 16) ^ p)
    (hp100 : 4 * (17 / 18 : ℝ) ^ p ≤ 1 / 100)
    {q : ℝ} (hq : 2 ≤ q)
    (hR : 4 * (8 * ((2 * N + 1 : ℕ) : ℝ) / (9 * rothNumberNat N)) ^ p ≤ exp q)
    {k : ℕ} (hk : 8 * q + 1 ≤ k) (n : ℕ)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * (1 / (1600 * k)) ^ 2 / 2)) ≤
      (2 * (1 / (1600 * k))) ^ q) :
    ∃ A : Finset (ZMod (2 * N + 1)), A.card = rothNumberNat N ∧
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) ∧ ∃ Λ : Finset (AddChar (ZMod (2 * N + 1)) ℂ),
      (Λ.card : ℝ) ≤ 8 * (log 2 + (n + 1) *
        log (4 * (8 * ((2 * N + 1 : ℕ) : ℝ) / (9 * rothNumberNat N)) ^ p)) ∧
      ∃ w : ZMod (2 * N + 1), (1 + 1 / 40) * ((rothNumberNat N : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) *
          (bohr Λ (exp (-(8 * q)) / (Λ.card + 1))).card ≤
        ((bohr Λ (exp (-(8 * q)) / (Λ.card + 1))).filter fun b => w - b ∈ A).card := by
  obtain ⟨B, hBsub, hBcard, hB⟩ := rothNumberNat_spec N
  have hBN : ∀ a ∈ B, a < N := fun a ha => Finset.mem_range.mp (hBsub ha)
  have hfree := threeAPFree_cast_zmod (M := 2 * N + 1) hBN (by omega) hB
  have hcard := card_image_cast_zmod (M := 2 * N + 1) (A := B)
    (fun a ha => by have := hBN a ha; omega)
  have hodd : Odd (Fintype.card (ZMod (2 * N + 1))) := by rw [ZMod.card]; exact ⟨N, rfl⟩
  refine ⟨_, hcard.trans hBcard, hfree, ?_⟩
  have key := km_increment_step_clean (double_injective_of_odd_card hodd) _ hfree
    (by rw [ZMod.card, hcard, hBcard]; exact hdense) hm
    (by rw [ZMod.card, hcard, hBcard]; exact hα) (by rw [ZMod.card, hcard, hBcard]; exact hp)
    hp100 hq (by rw [ZMod.card, hcard, hBcard]; exact hR) hk n hsmall
  rw [ZMod.card, hcard, hBcard] at key
  exact key

end Erdos142Lean.KelleyMeka
