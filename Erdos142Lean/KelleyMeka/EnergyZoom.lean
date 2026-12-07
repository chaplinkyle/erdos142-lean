/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.AbsorbGvN

/-!
# Energy in place of the sup, the energy/zoom dichotomy, and the anisotropic alias obstruction

Round 44 (BJ §104). Elementary pieces:

* `exists_ge_energy_ratio`: for `f ≥ 0` with positive mass some value is at least `Σ f² / Σ f`,
  so the fine-scale energy is always realised as a density gain on some translate (the zoom branch);
* `energy_mono`: `Σ aᵢ xᵢ ≤ Σ aᵢ` for `aᵢ ≥ 0`, `xᵢ ≤ 1` (energy can only drop when a
  probability window is convolved in, by Parseval and `|Ŵ| ≤ 1`);
* `abs_sum_mul3_le_cs`: `|Σ aᵢ bᵢ cᵢ| ≤ M √(Σ bᵢ²) √(Σ cᵢ²)` when `|aᵢ| ≤ M` (the three-term
  split needs only energies);
* `paid_of_energy`: if `(Z/λ)^(1/C) ≤ E` then `Z ≤ λ E^C` (the zoom over `log₂ Z` octaves is
  paid);
* `unpaid_rank_le`: in the unpaid branch `E ≤ T`, so the Chang rank `(3E/H)² L` is at most
  `(3T/H)² L`;
* `aniso_alias_ge`: with nonnegative terms, one term bounds the alias increment from below;
* `geom_growth`: per-step growth at most `c` gives `E J ≤ c^J E 0`.
-/

open Finset

namespace Erdos142Lean.KelleyMeka.EnergyZoom

/-- Some value of a nonnegative function with positive mass is at least energy / mass. -/
theorem exists_ge_energy_ratio {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hpos : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, (∑ j ∈ s, f j ^ 2) / (∑ j ∈ s, f j) ≤ f i := by
  by_contra h
  push Not at h
  set R := (∑ j ∈ s, f j ^ 2) / (∑ j ∈ s, f j)
  have hlt : ∑ j ∈ s, f j ^ 2 < ∑ j ∈ s, R * f j := by
    have hne : s.Nonempty := by
      by_contra hs
      rw [Finset.not_nonempty_iff_eq_empty] at hs
      simp [hs] at hpos
    obtain ⟨i₀, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    apply Finset.sum_lt_sum
    · intro i hi
      have := h i hi
      nlinarith [hf i hi]
    · refine ⟨i₀, hi₀.1, ?_⟩
      have h1 := h i₀ hi₀.1
      have h2 : 0 < f i₀ := lt_of_le_of_ne (hf i₀ hi₀.1) (Ne.symm hi₀.2)
      nlinarith
  rw [← Finset.mul_sum] at hlt
  have : R * ∑ j ∈ s, f j = ∑ j ∈ s, f j ^ 2 := by
    simp only [R]; field_simp
  linarith

/-- Energy can only drop under a multiplier bounded by one. -/
theorem energy_mono {ι : Type*} (s : Finset ι) (a x : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hx : ∀ i ∈ s, x i ≤ 1) : ∑ i ∈ s, a i * x i ≤ ∑ i ∈ s, a i := by
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [ha i hi, hx i hi]

/-- The three-term bound with energies (Cauchy–Schwarz) in place of a sup. -/
theorem abs_sum_mul3_le_cs {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (M : ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ M) :
    |∑ i ∈ s, a i * b i * c i| ≤
      M * (Real.sqrt (∑ i ∈ s, b i ^ 2) * Real.sqrt (∑ i ∈ s, c i ^ 2)) := by
  have hM : ∀ i ∈ s, 0 ≤ M := fun i hi => le_trans (abs_nonneg _) (ha i hi)
  calc |∑ i ∈ s, a i * b i * c i| ≤ ∑ i ∈ s, |a i * b i * c i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, M * (|b i| * |c i|) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (ha i hi) (by positivity)
    _ = M * ∑ i ∈ s, |b i| * |c i| := by rw [Finset.mul_sum]
    _ ≤ M * (Real.sqrt (∑ i ∈ s, b i ^ 2) * Real.sqrt (∑ i ∈ s, c i ^ 2)) := by
        rcases s.eq_empty_or_nonempty with hs | hs
        · simp [hs]
        obtain ⟨i, hi⟩ := hs
        apply mul_le_mul_of_nonneg_left _ (hM i hi)
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => |b i|) (fun i => |c i|)
        simp only [sq_abs] at hcs
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        apply Real.le_sqrt_of_sq_le
        exact hcs

/-- The zoom over `log₂ Z` octaves is paid once the energy reaches `(Z/λ)^(1/C)`. -/
theorem paid_of_energy {Z lam C E : ℝ} (hZ : 0 < Z) (hlam : 0 < lam) (hC : 0 < C)
    (h : (Z / lam) ^ (1 / C) ≤ E) : Z ≤ lam * E ^ C := by
  have hb : 0 ≤ (Z / lam) ^ (1 / C) := Real.rpow_nonneg (div_pos hZ hlam).le _
  have h1 : ((Z / lam) ^ (1 / C)) ^ C ≤ E ^ C := Real.rpow_le_rpow hb h hC.le
  rw [← Real.rpow_mul (div_pos hZ hlam).le, one_div, inv_mul_cancel₀ hC.ne', Real.rpow_one] at h1
  rw [div_le_iff₀ hlam] at h1
  linarith

/-- In the unpaid branch the Chang rank is controlled by the threshold. -/
theorem unpaid_rank_le {E T H L : ℝ} (hE : 0 ≤ E) (hET : E ≤ T) (hH : 0 < H) (hL : 0 ≤ L) :
    (3 * E / H) ^ 2 * L ≤ (3 * T / H) ^ 2 * L := by
  apply mul_le_mul_of_nonneg_right _ hL
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right (by linarith) hH.le

/-- With nonnegative terms one term bounds the alias increment from below. -/
theorem aniso_alias_ge {ι : Type*} (K : Finset ι) (r w : ι → ℝ) (hr : ∀ k ∈ K, 0 ≤ r k)
    (hw : ∀ k ∈ K, 0 ≤ w k) {k₁ : ι} (hk : k₁ ∈ K) : r k₁ * w k₁ ≤ ∑ k ∈ K, r k * w k :=
  Finset.single_le_sum (f := fun k => r k * w k) (fun k hk => mul_nonneg (hr k hk) (hw k hk)) hk

/-- Per-step growth at most `c` gives geometric growth. -/
theorem geom_growth (E : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, E (j + 1) ≤ c * E j) :
    ∀ J, E J ≤ c ^ J * E 0 := by
  intro J
  induction J with
  | zero => simp
  | succ n ih =>
    calc E (n + 1) ≤ c * E n := h n
      _ ≤ c * (c ^ n * E 0) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (n + 1) * E 0 := by ring

end Erdos142Lean.KelleyMeka.EnergyZoom
