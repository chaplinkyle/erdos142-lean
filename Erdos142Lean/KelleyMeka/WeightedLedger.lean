/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.ConvWindow
import Erdos142Lean.KelleyMeka.WeightedStep

/-!
# A weighted-input ledger for convolution windows (`BIGJUMP_GENERAL.md` §85)

Windows are probability weights `W = σ ∗ κ₁ ∗ κ₂ ∗ ⋯` on a finite abelian group, and the density
of `A` on `W` is `Σ_{a∈A} W(a)`.

* `convW_nonneg`, `convW_sum`: convolution windows of probabilities are probabilities.
* `convW_assoc`: `(σ ∗ κ₁) ∗ κ₂ = σ ∗ (κ₁ ∗ κ₂)`, so a window carries an exact factor for the next
  step's Mehler kernel (`ConvWindow.lean`) whenever it is built with one.
* `convW_point`: a box translate is the convolution window `δ_x ∗ μ_P`, so the weighted ledger
  starts from the box ledger.
* `dens_le_one`: densities on a probability window are at most `1`.
* `exists_row_of_dens`: a density on `σ ∗ κ` is carried by some row `X + κ` with `σ(X) > 0`
  (weighted input ⟹ box input).
* `ledger_iterate`, `ledger_gain_le_one`: the ledger recursion. After `J` steps with gain `1 + g`,
  rank increment `≤ M` and width ratio `≥ λ`, density `≥ (1+g)^J α`, rank `≤ r₀ + JM`, width
  `≥ λ^J w₀`; and `(1+g)^J α ≤ 1`.
* `phase_equidist`: equidistribution of new-frequency phases on a row kernel. For
  `φ = c₀ + Σ_k c_k ψ_k` (characters `ψ_k`), `|κ ∗ φ − c₀| ≤ Σ_k |c_k| |κ̂(ψ_k)|`: the phases of the
  new characters are equidistributed on `κ` up to the Fourier coefficients of `κ` at them.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Window

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem convW_nonneg (σ κ : G → ℝ) (hσ : ∀ x, 0 ≤ σ x) (hκ : ∀ x, 0 ≤ κ x) (z : G) :
    0 ≤ convW σ κ z :=
  Finset.sum_nonneg fun X _ => mul_nonneg (hσ X) (hκ _)

theorem convW_sum (σ κ : G → ℝ) : ∑ z, convW σ κ z = (∑ x, σ x) * ∑ x, κ x := by
  unfold convW
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.mul_sum, sum_sub_right_eq]

theorem convW_assoc (σ κ₁ κ₂ : G → ℝ) (z : G) :
    convW (convW σ κ₁) κ₂ z = convW σ (convW κ₁ κ₂) z := by
  unfold convW
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Y _ => ?_
  refine (Fintype.sum_equiv (Equiv.addRight Y) _ _ fun U => ?_).symm
  simp only [Equiv.coe_addRight]
  have h1 : U + Y - Y = U := by abel
  have h2 : z - (U + Y) = z - Y - U := by abel
  rw [h1, h2]
  ring

open Classical in
theorem convW_point (κ : G → ℝ) (x z : G) :
    convW (fun y => if y = x then 1 else 0) κ z = κ (z - x) := by
  unfold convW
  simp

omit [AddCommGroup G] in
theorem dens_le_one (W : G → ℝ) (hW : ∀ x, 0 ≤ W x) (hW1 : ∑ x, W x = 1) (A : Finset G) :
    ∑ a ∈ A, W a ≤ 1 := by
  rw [← hW1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => hW x

theorem exists_row_of_dens (σ κ : G → ℝ) (hσ : ∀ x, 0 ≤ σ x) (A : Finset G) (c m : ℝ)
    (hpos : 0 < ∑ X, σ X * m) (h : c * ∑ X, σ X * m ≤ ∑ a ∈ A, convW σ κ a) :
    ∃ X, 0 < σ X ∧ c * m ≤ ∑ a ∈ A, κ (a - X) := by
  rw [conv_window_mass_eq] at h
  obtain ⟨X, -, hX, hXc⟩ := exists_of_weighted_sum_le univ σ (fun _ => m)
    (fun X => ∑ a ∈ A, κ (a - X)) (fun X _ => hσ X) hpos h
  exact ⟨X, hX, hXc⟩

theorem phase_equidist {ι : Type*} (κ : G → ℝ) (hκ1 : ∑ y, κ y = 1) (s : Finset ι)
    (c : ι → ℂ) (ψ : ι → AddChar G ℂ) (c₀ : ℂ) (z : G) :
    ‖∑ y, (κ y : ℂ) * (c₀ + ∑ k ∈ s, c k * ψ k (z - y)) - c₀‖ ≤
      ∑ k ∈ s, ‖c k‖ * ‖∑ y, (κ y : ℂ) * ψ k (-y)‖ := by
  have hsplit : ∑ y, (κ y : ℂ) * (c₀ + ∑ k ∈ s, c k * ψ k (z - y)) - c₀ =
      ∑ k ∈ s, c k * ψ k z * ∑ y, (κ y : ℂ) * ψ k (-y) := by
    have h1 : ∑ y, (κ y : ℂ) * c₀ = c₀ := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hκ1, Complex.ofReal_one, one_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, h1, add_sub_cancel_left, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  rw [hsplit]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one]

end Window

theorem ledger_iterate (dens rank width : ℕ → ℝ) (g M lam : ℝ) (hg : 0 ≤ g) (hlam : 0 ≤ lam)
    (J : ℕ) (hd : ∀ j < J, (1 + g) * dens j ≤ dens (j + 1))
    (hr : ∀ j < J, rank (j + 1) ≤ rank j + M)
    (hw : ∀ j < J, lam * width j ≤ width (j + 1)) :
    (1 + g) ^ J * dens 0 ≤ dens J ∧ rank J ≤ rank 0 + J * M ∧ lam ^ J * width 0 ≤ width J := by
  induction J with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj => hd j (by omega)) (fun j hj => hr j (by omega))
      (fun j hj => hw j (by omega))
    refine ⟨?_, ?_, ?_⟩
    · calc (1 + g) ^ (n + 1) * dens 0 = (1 + g) * ((1 + g) ^ n * dens 0) := by ring
        _ ≤ (1 + g) * dens n := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ dens (n + 1) := hd n (by omega)
    · have := hr n (by omega)
      push_cast
      linarith
    · calc lam ^ (n + 1) * width 0 = lam * (lam ^ n * width 0) := by ring
        _ ≤ lam * width n := mul_le_mul_of_nonneg_left h3 hlam
        _ ≤ width (n + 1) := hw n (by omega)

theorem ledger_gain_le_one (dens : ℕ → ℝ) (g : ℝ) (J : ℕ)
    (hgain : (1 + g) ^ J * dens 0 ≤ dens J) (hle : dens J ≤ 1) : (1 + g) ^ J * dens 0 ≤ 1 :=
  hgain.trans hle

end Erdos142Lean.KelleyMeka
