/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.EnergyZoom

/-!
# Octave bands: band energy, per-band deficits and a lower bound on depth

Round 45 (BJ §105). Elementary pieces:

* `sq_sub_le_sq_sub_sq`: `0 ≤ b ≤ a` gives `(a - b)² ≤ a² - b²`;
* `band_energy_le`: with weights `c ≥ 0` and nested multipliers `0 ≤ bᵣ ≤ aᵣ`,
  `Σ c (a - b)² ≤ Σ c (a² - b²)` (the band energy is at most the energy increment);
* `band_need`: `H ≤ 3 √(B E)` forces `B ≥ H² / (9E)`;
* `band_telescope`: band energies bounded by increments sum to at most `E J - E 0`;
* `two_rpow_sub_one_le`: `2^g - 1 ≤ g` for `0 ≤ g ≤ 1` (slow growth means small increments);
* `band_sum_le`: `Σ √Bⱼ √Eⱼ ≤ √(Σ B) √(Σ E)`;
* `depth_lower`: `H ≤ 3 √S √(J E)` gives `H² ≤ 9 J E S` (a deficit in a slowly growing
  residual must be spread over many octaves).
-/

namespace Erdos142Lean.KelleyMeka.BandEnergy

theorem sq_sub_le_sq_sub_sq {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : (a - b) ^ 2 ≤ a ^ 2 - b ^ 2 := by
  nlinarith

theorem band_energy_le {ι : Type*} (s : Finset ι) (c a b : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hba : ∀ i ∈ s, b i ≤ a i) :
    ∑ i ∈ s, c i * (a i - b i) ^ 2 ≤ ∑ i ∈ s, c i * (a i ^ 2 - b i ^ 2) :=
  Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (sq_sub_le_sq_sub_sq (hb i hi) (hba i hi)) (hc i hi)

theorem band_need {H B E : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) (hE : 0 < E)
    (h : H ≤ 3 * Real.sqrt (B * E)) : H ^ 2 / (9 * E) ≤ B := by
  rw [div_le_iff₀ (by positivity)]
  have h2 : H ^ 2 ≤ (3 * Real.sqrt (B * E)) ^ 2 := pow_le_pow_left₀ hH h 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hB hE.le)] at h2
  linarith

theorem band_telescope (B E : ℕ → ℝ) (h : ∀ j, B j ≤ E (j + 1) - E j) (J : ℕ) :
    ∑ j ∈ Finset.range J, B j ≤ E J - E 0 := by
  calc ∑ j ∈ Finset.range J, B j ≤ ∑ j ∈ Finset.range J, (E (j + 1) - E j) :=
        Finset.sum_le_sum fun j _ => h j
    _ = E J - E 0 := Finset.sum_range_sub E J

theorem two_rpow_sub_one_le {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) : (2 : ℝ) ^ g - 1 ≤ g := by
  have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) h0 h1
  norm_num at this
  linarith

theorem band_sum_le {ι : Type*} (s : Finset ι) (B E : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hE : ∀ i, 0 ≤ E i) :
    ∑ i ∈ s, Real.sqrt (B i) * Real.sqrt (E i) ≤
      Real.sqrt (∑ i ∈ s, B i) * Real.sqrt (∑ i ∈ s, E i) :=
  Real.sum_sqrt_mul_sqrt_le s hB hE

theorem depth_lower {H S J E : ℝ} (hH : 0 ≤ H) (hS : 0 ≤ S) (hJ : 0 ≤ J) (hE : 0 ≤ E)
    (h : H ≤ 3 * Real.sqrt S * Real.sqrt (J * E)) : H ^ 2 ≤ 9 * J * E * S := by
  have h2 : H ^ 2 ≤ (3 * Real.sqrt S * Real.sqrt (J * E)) ^ 2 := pow_le_pow_left₀ hH h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hS, Real.sq_sqrt (mul_nonneg hJ hE)] at h2
  linarith

end Erdos142Lean.KelleyMeka.BandEnergy
