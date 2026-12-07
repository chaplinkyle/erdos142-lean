/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.RelativeOscillation

/-!
# Convolution windows and the shared-component (Mehler) kernel (`BIGJUMP_GENERAL.md` §84)

A *convolution window* is `W = σ ∗ κ` for weights `σ, κ ≥ 0` on a finite abelian group, e.g.
`κ = μ_P` for a Bohr set `P` and `σ` any law of centres. The *shared-component kernel* keeps the
`σ`-component and resamples the `κ`-component:
`J(z, z') = Σ_X σ(X) κ(z − X) κ(z' − X)` (the joint law of `(X + Y, X + Y')`).

* `mehlerJ_symm`, `mehlerJ_marginal`, `mehlerJ_stationary`: `J` is symmetric and both marginals
  are `W` (when `Σ κ = 1`). So `W` is **exactly** invariant: no regularity, no TV-smoothness, no
  scale mixture, in any finite abelian group.
* `moved_measure_eq`: the moved measure of `f = F·W` is `Σ_X w_F(X) κ(· − X)`, rows of `κ` at
  moved centres `X` with weights `w_F(X) = σ(X) Σ_z F(z) κ(z − X)`: the output shape of
  `KernelPaidTranslateAt`.
* `moved_mass_eq`: `⟨moved f, φ⟩ = Σ_z F(z) Σ_{z'} J(z, z') φ(z')` (reversibility form).
* `moved_loss_eq`: the pairing loss is `Σ_{z,z'} F(z) J(z, z') (φ(z) − φ(z'))`.
* `conv_window_mass_eq`: `Σ_{a∈A} W(a) = Σ_X σ(X) Σ_{a∈A} κ(a − X)`: density on a convolution
  window is the `σ`-average of row densities.
* `exists_slab_increment`: the 1-D radial increment. If a profile `D` averages to `α` under `ρ`
  and its `L¹(ρ)` deviation is `≥ 2ηα Σρ` (`ηα > 0`), some slab with `ρ_i > 0` has
  `D_i ≥ (1 + η) α`.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Window

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The shared-component (Mehler) joint weight. -/
def mehlerJ (σ κ : G → ℝ) (z z' : G) : ℝ := ∑ X, σ X * κ (z - X) * κ (z' - X)

/-- The convolution window `σ ∗ κ`. -/
def convW (σ κ : G → ℝ) (z : G) : ℝ := ∑ X, σ X * κ (z - X)

theorem mehlerJ_symm (σ κ : G → ℝ) (z z' : G) : mehlerJ σ κ z z' = mehlerJ σ κ z' z := by
  unfold mehlerJ
  exact Finset.sum_congr rfl fun X _ => by ring

theorem sum_sub_right_eq (κ : G → ℝ) (X : G) : ∑ z, κ (z - X) = ∑ z, κ z :=
  Fintype.sum_equiv (Equiv.subRight X) _ _ fun _ => rfl

theorem mehlerJ_marginal (σ κ : G → ℝ) (hκ1 : ∑ z, κ z = 1) (z : G) :
    ∑ z', mehlerJ σ κ z z' = convW σ κ z := by
  unfold mehlerJ convW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.mul_sum, sum_sub_right_eq, hκ1, mul_one]

theorem mehlerJ_stationary (σ κ : G → ℝ) (hκ1 : ∑ z, κ z = 1) (z' : G) :
    ∑ z, mehlerJ σ κ z z' = convW σ κ z' := by
  rw [← mehlerJ_marginal σ κ hκ1 z']
  exact Finset.sum_congr rfl fun z _ => mehlerJ_symm σ κ z z'

theorem moved_measure_eq (σ κ F : G → ℝ) (z' : G) :
    ∑ z, F z * mehlerJ σ κ z z' = ∑ X, (σ X * ∑ z, F z * κ (z - X)) * κ (z' - X) := by
  unfold mehlerJ
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem moved_mass_eq (σ κ F φ : G → ℝ) :
    ∑ z', (∑ z, F z * mehlerJ σ κ z z') * φ z' =
      ∑ z, F z * ∑ z', mehlerJ σ κ z z' * φ z' := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => by ring

theorem moved_loss_eq (σ κ F φ : G → ℝ) (hκ1 : ∑ z, κ z = 1) :
    ∑ z, F z * convW σ κ z * φ z - ∑ z', (∑ z, F z * mehlerJ σ κ z z') * φ z' =
      ∑ z, ∑ z', F z * mehlerJ σ κ z z' * (φ z - φ z') := by
  rw [moved_mass_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mehlerJ_marginal σ κ hκ1 z, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z' _ => by ring

theorem conv_window_mass_eq (σ κ : G → ℝ) (A : Finset G) :
    ∑ a ∈ A, convW σ κ a = ∑ X, σ X * ∑ a ∈ A, κ (a - X) := by
  unfold convW
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun X _ => by rw [Finset.mul_sum]

end Window

theorem exists_slab_increment {ι : Type*} (s : Finset ι) (ρ D : ι → ℝ) (α η : ℝ)
    (hρ : ∀ i ∈ s, 0 ≤ ρ i) (hmean : ∑ i ∈ s, ρ i * (D i - α) = 0)
    (hdev : 2 * η * α * ∑ i ∈ s, ρ i ≤ ∑ i ∈ s, ρ i * |D i - α|) (hpos : 0 < ∑ i ∈ s, ρ i)
    (hηα : 0 < η * α) :
    ∃ i ∈ s, 0 < ρ i ∧ (1 + η) * α ≤ D i := by
  have hsplit : ∑ i ∈ s, ρ i * |D i - α| = 2 * ∑ i ∈ s, ρ i * max (D i - α) 0 := by
    have : ∀ i ∈ s, ρ i * |D i - α| = 2 * (ρ i * max (D i - α) 0) - ρ i * (D i - α) := by
      intro i _
      rcases le_total 0 (D i - α) with h | h
      · rw [abs_of_nonneg h, max_eq_left h]; ring
      · rw [abs_of_nonpos h, max_eq_right h]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, hmean, sub_zero, Finset.mul_sum]
  have hplus : η * α * ∑ i ∈ s, ρ i * 1 ≤ ∑ i ∈ s, ρ i * max (D i - α) 0 := by
    rw [Finset.sum_congr rfl fun i _ => mul_one (ρ i)]; linarith
  have hpos' : 0 < ∑ i ∈ s, ρ i * 1 := by
    rw [Finset.sum_congr rfl fun i _ => mul_one (ρ i)]; exact hpos
  obtain ⟨i, hi, hρi, hDi⟩ := exists_of_weighted_sum_le s ρ (fun _ => 1)
    (fun i => max (D i - α) 0) hρ hpos' hplus
  refine ⟨i, hi, hρi, ?_⟩
  have h1 : η * α * 1 ≤ max (D i - α) 0 := hDi
  rcases le_total 0 (D i - α) with h | h
  · rw [max_eq_left h] at h1; linarith
  · rw [max_eq_right h] at h1
    linarith

end Erdos142Lean.KelleyMeka
