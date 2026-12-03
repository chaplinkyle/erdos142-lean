/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.RaghavanVolume

/-!
# Births budget (`docs/BIGJUMP_GENERAL.md` §58)

* `one_add_log_succ_le`: `1 + log(ℓ+1) ≤ 2 log ℓ` for `ℓ ≥ e²`.
* `volume_exp_le_of_mixed_births`: only the small-gain steps need the `log ℒ` saving. If at
  most `K₁ ℓ / log ℓ` steps (the big jumps) have `≤ ℓ⁴` births each, and at most `K₂ ℓ` steps
  have `≤ ℓ⁴/(1 + log(ℓ+1))` births each, then with Raghavan's radius the volume is
  `exp(O(ℓ⁶))` (via `volume_exp_le_of_log_radius_small_rank`).
* `births_le_of_raised_level`: Chang at the raised level `δ² = 2ℓ⁻³(1 + log(ℓ+1))` gives
  `|Λ|(1 + log(ℓ+1)) ≤ ℓ⁴` births.
* `cos_combo_ge`: a `{0,±1}`-combination of at most `r` phases, each of size `≤ π/(4r)`, has
  cosine `≥ √2/2` (characters spanned by `Λ` are large on `B(Λ, 1/(8r))`).
* `sum_mul_ge_of_window`: positivity of a spectral window,
  `Σ a b ≥ a₀ + c Σ_P a` for `a, b ≥ 0`, `b₀ = 1`, `b ≥ c` on `P`.
-/

namespace Erdos142Lean.CapSet.BirthBudget

open Real Finset

theorem one_add_log_succ_le {ℓ : ℝ} (hℓ : exp 2 ≤ ℓ) : 1 + log (ℓ + 1) ≤ 2 * log ℓ := by
  have hℓ1 : 1 ≤ ℓ := le_trans (by have := add_one_le_exp (2 : ℝ); linarith) hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hlog2 : 2 ≤ log ℓ := by
    have := log_le_log (exp_pos 2) hℓ; rwa [log_exp] at this
  have h1 : log (ℓ + 1) ≤ log (2 * ℓ) := log_le_log (by linarith) (by linarith)
  rw [log_mul (by norm_num) hℓ0.ne'] at h1
  have := log_two_lt_d9
  linarith

/-- **Mixed births budget.** Big jumps (few) may keep `ℓ⁴` births; only the remaining steps
need `ℓ⁴ / (1 + log(ℓ+1))`. -/
theorem volume_exp_le_of_mixed_births {ρ C ℓ K₁ K₂ nb ns bb bs : ℝ} {d M : ℕ}
    (hℓ : exp 2 ≤ ℓ) (hC : 0 ≤ C) (hρ : exp (-C * ℓ * log (ℓ + 1)) ≤ ρ) (hρ0 : 0 < ρ)
    (hnb0 : 0 ≤ nb) (hns0 : 0 ≤ ns)
    (hnb : nb * log ℓ ≤ K₁ * ℓ) (hbb : bb ≤ ℓ ^ 4) (hns : ns ≤ K₂ * ℓ)
    (hbs : bs * (1 + log (ℓ + 1)) ≤ ℓ ^ 4) (hd : (d : ℝ) ≤ nb * bb + ns * bs)
    (hM : 2 * K₁ + K₂ ≤ M) :
    (4 / ρ) ^ (2 * d) ≤ exp ((2 * (M : ℝ)) * (log 4 + C) * ℓ ^ 6) := by
  have hℓ1 : 1 ≤ ℓ := le_trans (by have := add_one_le_exp (2 : ℝ); linarith) hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hL := one_add_log_succ_le hℓ
  have hL0 : 0 ≤ 1 + log (ℓ + 1) := by
    have := log_nonneg (show (1 : ℝ) ≤ ℓ + 1 by linarith); linarith
  have hlog0 : 0 ≤ log ℓ := log_nonneg hℓ1
  have hℓ4 : 0 ≤ ℓ ^ 4 := by positivity
  have hbig : nb * bb * (1 + log (ℓ + 1)) ≤ 2 * K₁ * ℓ ^ 5 := by
    calc nb * bb * (1 + log (ℓ + 1)) ≤ nb * ℓ ^ 4 * (2 * log ℓ) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hbb hnb0) hL hL0
          exact mul_nonneg hnb0 hℓ4
      _ = 2 * ℓ ^ 4 * (nb * log ℓ) := by ring
      _ ≤ 2 * ℓ ^ 4 * (K₁ * ℓ) := mul_le_mul_of_nonneg_left hnb (by positivity)
      _ = 2 * K₁ * ℓ ^ 5 := by ring
  have hsmall : ns * bs * (1 + log (ℓ + 1)) ≤ K₂ * ℓ ^ 5 := by
    calc ns * bs * (1 + log (ℓ + 1)) = ns * (bs * (1 + log (ℓ + 1))) := by ring
      _ ≤ ns * ℓ ^ 4 := mul_le_mul_of_nonneg_left hbs hns0
      _ ≤ K₂ * ℓ * ℓ ^ 4 := mul_le_mul_of_nonneg_right hns hℓ4
      _ = K₂ * ℓ ^ 5 := by ring
  have hℓ5 : 0 ≤ ℓ ^ 5 := by positivity
  refine BigJump.volume_exp_le_of_log_radius_small_rank hℓ1 hC hρ hρ0 ?_
  calc (d : ℝ) * (1 + log (ℓ + 1)) ≤ (nb * bb + ns * bs) * (1 + log (ℓ + 1)) :=
        mul_le_mul_of_nonneg_right hd hL0
    _ = nb * bb * (1 + log (ℓ + 1)) + ns * bs * (1 + log (ℓ + 1)) := by ring
    _ ≤ 2 * K₁ * ℓ ^ 5 + K₂ * ℓ ^ 5 := add_le_add hbig hsmall
    _ = (2 * K₁ + K₂) * ℓ ^ 5 := by ring
    _ ≤ M * ℓ ^ 5 := mul_le_mul_of_nonneg_right hM hℓ5

/-- Chang at the raised level `δ² = 2ℓ⁻³(1 + log(ℓ+1))`: if `δ² |Λ| ≤ 2ℓ` then
`|Λ| (1 + log(ℓ+1)) ≤ ℓ⁴`. -/
theorem births_le_of_raised_level {ℓ n : ℝ} (hℓ : 1 ≤ ℓ)
    (hchang : 2 * ℓ⁻¹ ^ 3 * (1 + log (ℓ + 1)) * n ≤ 2 * ℓ) :
    n * (1 + log (ℓ + 1)) ≤ ℓ ^ 4 := by
  have hℓ0 : 0 < ℓ := by linarith
  have h3 : 0 < ℓ ^ 3 := by positivity
  have key : 2 * ℓ⁻¹ ^ 3 * (1 + log (ℓ + 1)) * n = 2 * (n * (1 + log (ℓ + 1))) / ℓ ^ 3 := by
    rw [inv_pow]; field_simp
  rw [key, div_le_iff₀ h3] at hchang
  nlinarith

/-- A `{0,±1}`-combination of at most `r` phases of size `≤ π/(4r)` has cosine `≥ √2/2`. -/
theorem cos_combo_ge {ι : Type*} (S : Finset ι) (ε θ : ι → ℝ) {r : ℕ} (hr : 0 < r)
    (hS : S.card ≤ r) (hε : ∀ i ∈ S, |ε i| ≤ 1) (hθ : ∀ i ∈ S, |θ i| ≤ π / (4 * r)) :
    √2 / 2 ≤ cos (∑ i ∈ S, ε i * θ i) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hsum : |∑ i ∈ S, ε i * θ i| ≤ π / 4 := by
    calc |∑ i ∈ S, ε i * θ i| ≤ ∑ i ∈ S, |ε i * θ i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, π / (4 * r) := sum_le_sum fun i hi => by
          rw [abs_mul]
          calc |ε i| * |θ i| ≤ 1 * (π / (4 * r)) :=
                mul_le_mul (hε i hi) (hθ i hi) (abs_nonneg _) zero_le_one
            _ = π / (4 * r) := one_mul _
      _ = S.card * (π / (4 * r)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ r * (π / (4 * r)) := by
          gcongr
      _ = π / 4 := by field_simp
  rw [← cos_abs, ← cos_pi_div_four]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hsum

/-- **Spectral window positivity.** `Σ_s a b ≥ a i₀ + c Σ_P a` when `a, b ≥ 0`, `b i₀ = 1`,
`i₀ ∉ P ⊆ s` and `b ≥ c` on `P`. -/
theorem sum_mul_ge_of_window {ι : Type*} (s P : Finset ι) (a b : ι → ℝ)
    {c : ℝ} {i₀ : ι} (hP : P ⊆ s) (hi₀ : i₀ ∈ s) (hi₀P : i₀ ∉ P)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hb₀ : b i₀ = 1)
    (hc : ∀ i ∈ P, c ≤ b i) :
    a i₀ + c * ∑ i ∈ P, a i ≤ ∑ i ∈ s, a i * b i := by
  classical
  have hsub : insert i₀ P ⊆ s := insert_subset hi₀ hP
  calc a i₀ + c * ∑ i ∈ P, a i = a i₀ * b i₀ + ∑ i ∈ P, c * a i := by rw [hb₀, mul_one, mul_sum]
    _ ≤ a i₀ * b i₀ + ∑ i ∈ P, a i * b i := by
        have hs : ∑ i ∈ P, c * a i ≤ ∑ i ∈ P, a i * b i := sum_le_sum fun i hi => by
          have := mul_le_mul_of_nonneg_left (hc i hi) (ha i (hP hi))
          linarith [mul_comm c (a i)]
        linarith
    _ = ∑ i ∈ insert i₀ P, a i * b i := by rw [sum_insert hi₀P]
    _ ≤ ∑ i ∈ s, a i * b i :=
        sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => mul_nonneg (ha i hi) (hb i hi)

end Erdos142Lean.CapSet.BirthBudget
