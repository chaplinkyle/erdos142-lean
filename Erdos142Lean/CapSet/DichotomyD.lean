/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The open case of dichotomy (D) (`docs/BIGJUMP_GENERAL.md` §22)

* `sum_second_diff_eq_zero`, `exists_second_diff_nonpos`: on a finite abelian group every
  potential has second differences of mean zero, so some second difference is `≤ 0`. A shell
  bound for 3APs (§18 `sq_sub_le_of_shell`) therefore needs a non-invariant ambient: it is a
  bias of the ambient, not of the set.
* `sum_mul_invariant_eq_avg`: pairing with an invariant weight sees only the orbit average. For
  the Gaussian ambient and an isotropic count, the mean second-difference bias is such a pairing
  with a radial weight (§22.3), so only the radial part of a potential is seen.
* `exists_piece_mul_sub_ge`, `exists_piece_ge_add`: **energy gives an increment.** If pieces with
  weights `w` and densities `a` average to `α`, and their weighted variance is at least `V`, then
  some piece has `a (a − α) ≥ V`. If moreover `a ≤ 1` and `V > 0`, then `a ≥ α + V`.
* `corr_det_le_one`: a `3 × 3` correlation determinant is at most `1` (the CLT case of §22.3).
* `card_energy_ge_mul_le`: multi-scale bookkeeping. If scale energies are `≥ 0` with total
  `≤ B`, at most `B/η` scales carry energy `≥ η`.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- On a finite abelian group, `∑ₓ (F x − 2 F (x + e) + F (x + e + e)) = 0`. -/
theorem sum_second_diff_eq_zero (F : G → ℝ) (e : G) :
    ∑ x, (F x - 2 * F (x + e) + F (x + e + e)) = 0 := by
  have h1 : ∑ x, F (x + e) = ∑ x, F x :=
    Fintype.sum_equiv (Equiv.addRight e) _ _ (fun _ => rfl)
  have h2 : ∑ x, F (x + e + e) = ∑ x, F x := by
    rw [show (fun x => F (x + e + e)) = fun x => F (x + (e + e)) by
      funext x; rw [add_assoc]]
    exact Fintype.sum_equiv (Equiv.addRight (e + e)) _ _ (fun _ => rfl)
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2]
  ring

end Group

/-- Some second difference is `≤ 0` (no strict convexity on a finite abelian group). -/
theorem exists_second_diff_nonpos {G : Type*} [AddCommGroup G] [Finite G] [Nonempty G]
    (F : G → ℝ) (e : G) : ∃ x, F x - 2 * F (x + e) + F (x + e + e) ≤ 0 := by
  have := Fintype.ofFinite G
  by_contra h
  push Not at h
  have := Finset.sum_pos (fun x _ => h x) (Finset.univ_nonempty (α := G))
  rw [sum_second_diff_eq_zero] at this
  exact lt_irrefl _ this

/-- Pairing with an `H`-invariant weight sees only the orbit average. -/
theorem sum_mul_invariant_eq_avg {H X : Type*} [Group H] [Fintype H] [MulAction H X]
    [Fintype X] (F R : X → ℝ) (hR : ∀ (h : H) x, R (h • x) = R x) :
    ∑ x, F x * R x = ∑ x, ((∑ h : H, F (h • x)) / Fintype.card H) * R x := by
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hinv : ∀ h : H, ∑ x, F (h • x) * R x = ∑ x, F x * R x := by
    intro h
    calc ∑ x, F (h • x) * R x = ∑ x, F (h • x) * R (h • x) := by simp only [hR]
      _ = ∑ x, F x * R x :=
        Fintype.sum_equiv (MulAction.toPerm h) _ _ (fun _ => rfl)
  have : ∑ x, ((∑ h : H, F (h • x)) / Fintype.card H) * R x
      = (∑ h : H, ∑ x, F (h • x) * R x) / Fintype.card H := by
    calc ∑ x, ((∑ h : H, F (h • x)) / Fintype.card H) * R x
        = ∑ x, (∑ h : H, F (h • x) * R x) / Fintype.card H :=
          Finset.sum_congr rfl (fun x _ => by rw [div_mul_eq_mul_div, Finset.sum_mul])
      _ = (∑ x, ∑ h : H, F (h • x) * R x) / Fintype.card H := (Finset.sum_div _ _ _).symm
      _ = (∑ h : H, ∑ x, F (h • x) * R x) / Fintype.card H := by rw [Finset.sum_comm]
  rw [this, Finset.sum_congr rfl (fun h _ => hinv h), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel_left₀ _ hH]

/-- **Gaussian triple determinant.** For a correlation matrix with off-diagonal entries
`a, b, c` and `|c| ≤ 1`, the determinant `1 + 2abc − a² − b² − c²` is at most `1`. So a centred
Gaussian triple with unit variances has density at the origin at least `(2π)^{−3/2}`: a window
at the mean is never 3AP-poor in the CLT limit (§22.3). -/
theorem corr_det_le_one {a b c : ℝ} (hc : |c| ≤ 1) :
    1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 ≤ 1 := by
  have h1 : a * b * c ≤ |a| * |b| := by
    calc a * b * c ≤ |a * b * c| := le_abs_self _
      _ = |a| * |b| * |c| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * |b| * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = |a| * |b| := mul_one _
  have h2 : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  nlinarith [sq_nonneg c]

section Energy

variable {ι : Type*}

/-- **Energy gives an increment.** If `∑ wᵢ = 1`, `∑ wᵢ aᵢ = α` and `V ≤ ∑ wᵢ (aᵢ − α)²`, then
some piece has `V ≤ aᵢ (aᵢ − α)`. -/
theorem exists_piece_mul_sub_ge (s : Finset ι) (hs : s.Nonempty) (w a : ι → ℝ) {α V : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hmean : ∑ i ∈ s, w i * a i = α)
    (hV : V ≤ ∑ i ∈ s, w i * (a i - α) ^ 2) :
    ∃ i ∈ s, V ≤ a i * (a i - α) := by
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun i => a i * (a i - α)) hs
  refine ⟨j, hj, ?_⟩
  have hid : ∀ i, w i * (a i - α) ^ 2
      = w i * (a i * (a i - α)) - α * (w i * a i) + α ^ 2 * w i := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hid i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hmean, hw1] at hV
  have hle : ∑ i ∈ s, w i * (a i * (a i - α)) ≤ ∑ i ∈ s, w i * (a j * (a j - α)) :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hmax i hi) (hw i hi))
  rw [← Finset.sum_mul, hw1, one_mul] at hle
  linarith

/-- With densities in `[0, 1]` and energy `V > 0`, some piece has density `≥ α + V`. -/
theorem exists_piece_ge_add (s : Finset ι) (hs : s.Nonempty) (w a : ι → ℝ) {α V : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hmean : ∑ i ∈ s, w i * a i = α)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) (hV0 : 0 < V)
    (hV : V ≤ ∑ i ∈ s, w i * (a i - α) ^ 2) :
    ∃ i ∈ s, α + V ≤ a i := by
  obtain ⟨i, hi, h⟩ := exists_piece_mul_sub_ge s hs w a hw hw1 hmean hV
  refine ⟨i, hi, ?_⟩
  have h0 := ha0 i hi
  have h1 := ha1 i hi
  have hpos : 0 < a i - α := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith

/-- **Multi-scale bookkeeping.** Nonnegative energies with total `≤ B`: the number of scales
with energy `≥ η` times `η` is at most `B`. -/
theorem card_energy_ge_mul_le (s : Finset ι) (E : ι → ℝ) {B η : ℝ}
    (hE : ∀ i ∈ s, 0 ≤ E i) (hsum : ∑ i ∈ s, E i ≤ B) :
    ((s.filter (fun i => η ≤ E i)).card : ℝ) * η ≤ B := by
  calc ((s.filter (fun i => η ≤ E i)).card : ℝ) * η
      = ∑ i ∈ s.filter (fun i => η ≤ E i), η := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s.filter (fun i => η ≤ E i), E i :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ s, E i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i hi _ => hE i hi)
    _ ≤ B := hsum

end Energy

end Erdos142Lean.CapSet.BigJump
