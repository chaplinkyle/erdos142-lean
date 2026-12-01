/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Permutation-symmetric sets in `(ZMod p)ⁿ` (round 12)

Algebraic ingredients of Theorem S in `docs/LOGLOG.md` §7 (few 3APs for a permutation-symmetric
set force the ambient dimension to be `O_p(L³)`):

* `diagMass`: the "diagonal" 3AP count `p · Σ_{x,d} ν(x) ν(x+d) ν(x+2d)` of a weight `ν` on
  `ZMod p`; for a symmetric set `A` and `ν` the law of `Σ xᵢ` over `A` it is the main term of the
  relative 3AP density of `A`.
* `diagMass_three_ge`: the diagonal floor for `p = 3`: `diagMass ν ≥ 3/4` for every probability
  vector `ν` on `ZMod 3` (Schur's inequality), and `diagMass_three_half` shows `3/4` is attained.
* `diagMass_ge_inv`: the floor `diagMass p ν ≥ 1/p` for every `p` (trivial progressions plus the
  power-mean inequality). With Theorem S this handles the corrected hypothesis `r3 ≤ α^c`.
* `card_orbit_mul_le_sum`: orbit averaging. A nonnegative function constant on the orbits of a
  group action satisfies `#orbit(x) · F x ≤ Σ_y F y`. Applied to `|Â|²` (constant on
  `Sₙ`-orbits of frequencies when `A` is symmetric, see `sum_dot_perm`) it bounds a single Fourier
  coefficient by the Fourier weight of its level divided by the orbit size.
* `sum_dot_perm`: for a permutation-invariant `A`, `Σ_{x∈A} ψ(ξ ⬝ x)` is unchanged when the
  coordinates of the frequency `ξ` are permuted.
-/

namespace Erdos142Lean.CapSet

open Finset

/-- Diagonal 3AP mass of a weight on `ZMod p`. -/
noncomputable def diagMass (p : ℕ) [NeZero p] (ν : ZMod p → ℝ) : ℝ :=
  p * ∑ x : ZMod p, ∑ d : ZMod p, ν x * ν (x + d) * ν (x + 2 * d)

/-- Explicit form of `diagMass` for `p = 3`. -/
theorem diagMass_three (ν : ZMod 3 → ℝ) :
    diagMass 3 ν = 3 * (ν 0 ^ 3 + ν 1 ^ 3 + ν 2 ^ 3 + 6 * (ν 0 * ν 1 * ν 2)) := by
  have sum3 : ∀ f : ZMod 3 → ℝ, ∑ x, f x = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  simp only [diagMass, sum3]
  have e : ∀ a b : ZMod 3, a + 2 * b = a - b := fun a b => by
    have : (3 : ZMod 3) = 0 := by decide
    linear_combination b * this
  simp only [e]
  have h1 : (1 : ZMod 3) + 1 = 2 := by decide
  have h3 : (1 : ZMod 3) + 2 = 0 := by decide
  have h5 : (2 : ZMod 3) + 1 = 0 := by decide
  have h7 : (2 : ZMod 3) + 2 = 1 := by decide
  have m1 : (0 : ZMod 3) - 1 = 2 := by decide
  have m2 : (0 : ZMod 3) - 2 = 1 := by decide
  have m3 : (1 : ZMod 3) - 2 = 2 := by decide
  have m4 : (2 : ZMod 3) - 1 = 1 := by decide
  simp only [add_zero, sub_zero, sub_self, zero_add, h1, h3, h5, h7, m1, m2, m3, m4]
  push_cast
  ring

/-- Schur's inequality for ordered nonnegative reals. -/
theorem schur_ordered (a b c : ℝ) (hc : 0 ≤ c) (hab : b ≤ a) (hbc : c ≤ b) :
    a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b ≤
      a ^ 3 + b ^ 3 + c ^ 3 + 3 * (a * b * c) := by
  have h1 : 0 ≤ (a - b) ^ 2 * (a + b - c) := mul_nonneg (sq_nonneg _) (by linarith)
  have h2 : 0 ≤ c * ((a - c) * (b - c)) :=
    mul_nonneg hc (mul_nonneg (by linarith) (by linarith))
  nlinarith [h1, h2]

/-- Schur-type inequality behind the `p = 3` diagonal floor. -/
theorem diag_floor_three_aux (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3 + c ^ 3 + 6 * (a * b * c)) := by
  have habc : 0 ≤ a * b * c := mul_nonneg (mul_nonneg ha hb) hc
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  all_goals first
    | nlinarith [schur_ordered a b c hc h1 h2] | nlinarith [schur_ordered a c b hb h3 h2]
    | nlinarith [schur_ordered b a c hc h1 h3] | nlinarith [schur_ordered b c a ha h2 h3]
    | nlinarith [schur_ordered c a b hb h3 h1] | nlinarith [schur_ordered c b a ha h2 h1]

/-- **Diagonal floor for `p = 3`.** Every probability vector on `ZMod 3` has diagonal 3AP mass at
least `3/4`. -/
theorem diagMass_three_ge (ν : ZMod 3 → ℝ) (hν : ∀ x, 0 ≤ ν x) (hsum : ∑ x, ν x = 1) :
    3 / 4 ≤ diagMass 3 ν := by
  rw [diagMass_three]
  have hs : ν 0 + ν 1 + ν 2 = 1 := by rw [← hsum]; exact (Fin.sum_univ_three ν).symm
  have := diag_floor_three_aux (ν 0) (ν 1) (ν 2) (hν 0) (hν 1) (hν 2)
  rw [hs] at this
  linarith

/-- The floor `3/4` is attained by the uniform weight on `{0, 1}`. -/
theorem diagMass_three_half :
    diagMass 3 (fun x => if x = 2 then 0 else 1 / 2) = 3 / 4 := by
  rw [diagMass_three]
  have h20 : (0 : ZMod 3) ≠ 2 := by decide
  have h21 : (1 : ZMod 3) ≠ 2 := by decide
  simp only [h20, h21, if_false, if_true]
  norm_num

/-- **Diagonal floor for every `p`.** The trivial progressions (`d = 0`) alone give
`diagMass p ν ≥ p · Σ ν(x)³ ≥ 1/p` for every probability vector `ν` on `ZMod p` (power mean).
So `r3 ≤ α^c` (the corrected big-jump hypothesis) is far below the diagonal term once
`α^c < 1/p`. -/
theorem diagMass_ge_inv (p : ℕ) [NeZero p] (ν : ZMod p → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hsum : ∑ x, ν x = 1) : 1 / (p : ℝ) ≤ diagMass p ν := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hcube : ∑ x : ZMod p, ν x ^ 3 ≤
      ∑ x : ZMod p, ∑ d : ZMod p, ν x * ν (x + d) * ν (x + 2 * d) := by
    refine sum_le_sum fun x _ => ?_
    have h0 := single_le_sum (f := fun d : ZMod p => ν x * ν (x + d) * ν (x + 2 * d))
      (fun d _ => mul_nonneg (mul_nonneg (hν _) (hν _)) (hν _)) (mem_univ 0)
    simpa [pow_succ, mul_assoc] using h0
  have hpm := pow_sum_div_card_le_sum_pow (s := (univ : Finset (ZMod p))) (f := ν)
    (fun x _ => hν x) 2
  rw [hsum, card_univ, ZMod.card] at hpm
  have hp3 : 1 / (p : ℝ) ^ 2 ≤ ∑ x : ZMod p, ν x ^ 3 := by simpa using hpm
  calc 1 / (p : ℝ) = p * (1 / (p : ℝ) ^ 2) := by field_simp
    _ ≤ p * ∑ x : ZMod p, ν x ^ 3 := by gcongr
    _ ≤ diagMass p ν := by unfold diagMass; gcongr

/-- **Orbit averaging.** A nonnegative function constant on orbits is at most the total sum divided
by the orbit size, at every point. -/
theorem card_orbit_mul_le_sum {H α : Type*} [Group H] [MulAction H α] [Fintype α]
    (F : α → ℝ) (hF0 : ∀ y, 0 ≤ F y) (hF : ∀ (g : H) y, F (g • y) = F y)
    (x : α) [DecidablePred (· ∈ MulAction.orbit H x)] :
    ((univ.filter (· ∈ MulAction.orbit H x)).card : ℝ) * F x ≤ ∑ y, F y := by
  have heq : ∑ y ∈ univ.filter (· ∈ MulAction.orbit H x), F y =
      ((univ.filter (· ∈ MulAction.orbit H x)).card : ℝ) * F x := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    obtain ⟨g, rfl⟩ := (mem_filter.1 hy).2
    exact hF g x
  rw [← heq]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => hF0 y

/-- **Symmetric sets have permutation-invariant Fourier sums.** -/
theorem sum_dot_perm {n : ℕ} {R M : Type*} [CommRing R] [AddCommMonoid M]
    (A : Finset (Fin n → R)) (hA : ∀ σ : Equiv.Perm (Fin n), ∀ x ∈ A, x ∘ σ ∈ A)
    (ψ : R → M) (ξ : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    ∑ x ∈ A, ψ (∑ i, ξ (σ i) * x i) = ∑ x ∈ A, ψ (∑ i, ξ i * x i) := by
  refine sum_nbij' (fun x => x ∘ σ.symm) (fun x => x ∘ σ) (fun x hx => hA _ x hx)
    (fun x hx => hA _ x hx) (fun x _ => by ext i; simp) (fun x _ => by ext i; simp) ?_
  intro x _
  congr 1
  exact (Equiv.sum_comp σ (fun i => ξ i * x (σ.symm i))).symm.trans (by simp) |>.symm

end Erdos142Lean.CapSet
