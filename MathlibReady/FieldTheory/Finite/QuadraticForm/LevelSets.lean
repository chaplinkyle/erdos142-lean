/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import MathlibReady.LinearAlgebra.QuadraticForm.TotallySingular
import Mathlib.Tactic.LinearCombination

/-!
# The second moment of the level sets of a quadratic form over a finite field

Let `Q` be a quadratic form on a finite vector space `V` over a finite field `K` with `q`
elements, and write `z t = #{x | Q x = t}` for its level counts. Counting the pairs `(x, x + h)`
with `Q (x + h) = Q x` gives an exact formula for `∑ t, z t ^ 2` in terms of the radical of `Q`
and the kernel of its polar form. This is a character-free form of the evaluation of the
absolute value of a quadratic Gauss sum.

## Main results

* `LinearMap.card_mul_card_filter_eq_of_ne_zero`: a non-zero linear functional `V → K` takes
  each value exactly `#V / q` times.
* `QuadraticMap.card_mul_sum_card_filter_sq`: in every characteristic,
  `q * ∑ t, z t ^ 2 + #(ker (polar Q)) * #V = #V ^ 2 + q * #Q.radical * #V`.
* `QuadraticMap.sum_card_mul_card_filter_sub_sq`: if `2 ≠ 0` in `K`,
  `∑ t, (q * z t - #V) ^ 2 = q * (q - 1) * #V * #Q.radical`.
* `QuadraticMap.IsTotallySingular.card_sq_le`: if `Q` vanishes on `U`, then
  `#U ^ 2 ≤ #V * #(ker (polar Q))`.

## References

* R. Lidl, H. Niederreiter, *Finite fields*, Chapter 6 (counting solutions of quadratic
  equations).
-/

-- This file was LLM-generated (Grok Bot); see the Mathlib policy on AI-assisted contributions.

@[expose] public section

open Finset Module

variable {K V : Type*} [Field K] [Fintype K] [DecidableEq K] [AddCommGroup V] [Module K V]
  [Fintype V]

/-- A non-zero linear functional on a finite vector space takes every value equally often. -/
theorem LinearMap.card_mul_card_filter_eq_of_ne_zero {f : V →ₗ[K] K} (hf : f ≠ 0) (c : K) :
    Fintype.card K * #{x | f x = c} = Fintype.card V := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have hsurj : Function.Surjective f := fun d ↦ ⟨(d / f x) • x, by simp [hx]⟩
  have hfib (d : K) : #{y | f y = d} = #{y | f y = c} :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hsurj d) (hsurj c)
  calc Fintype.card K * #{y | f y = c} = ∑ d : K, #{y | f y = d} := by simp [hfib]
    _ = Fintype.card V := by
      rw [← card_eq_sum_card_fiberwise (by simp), card_univ]

namespace QuadraticMap

variable (Q : QuadraticForm K V)

open Classical in
/-- `q` times the number of `x` with `Q (x + h) = Q x`. -/
theorem card_mul_card_filter_map_add_eq (h : V) :
    Fintype.card K * #{x | Q (x + h) = Q x} =
      if h ∈ Q.radical then Fintype.card K * Fintype.card V
      else if h ∈ Q.polarBilin.ker then 0 else Fintype.card V := by
  have hcond (x : V) : Q (x + h) = Q x ↔ Q.polarBilin h x = -Q h := by
    rw [QuadraticMap.map_add Q, polarBilin_apply_apply, polar_comm]
    exact ⟨fun e ↦ by linear_combination e, fun e ↦ by linear_combination e⟩
  simp_rw [hcond]
  split_ifs with hR hK
  · simp [hR.1, LinearMap.ext_iff.1 hR.2]
  · rw [LinearMap.mem_ker] at hK
    have hQ : Q h ≠ 0 := fun hQ ↦ hR ⟨hQ, hK⟩
    simp [hK, hQ, eq_comm (a := (0 : K))]
  · exact LinearMap.card_mul_card_filter_eq_of_ne_zero hK _

/-- **Second moment of the level counts**, valid in every characteristic. -/
theorem card_mul_sum_card_filter_sq :
    Fintype.card K * ∑ t, #{x | Q x = t} ^ 2 + Nat.card Q.polarBilin.ker * Fintype.card V =
      Fintype.card V ^ 2 + Fintype.card K * Nat.card Q.radical * Fintype.card V := by
  classical
  set z : K → ℕ := fun t ↦ #{x | Q x = t}
  have h1 : ∑ t, z t ^ 2 = ∑ x : V, z (Q x) := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun x ↦ Q x) (by simp)]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [sum_congr rfl (g := fun _ ↦ z t) fun x hx ↦ by rw [(mem_filter.1 hx).2], sum_const,
      smul_eq_mul]
    exact pow_two _
  have h2 (x : V) : z (Q x) = ∑ h : V, if Q (x + h) = Q x then 1 else 0 := by
    simp only [z, card_filter]
    exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl).symm
  have h3 : ∑ x : V, z (Q x) = ∑ h : V, #{x | Q (x + h) = Q x} := by
    simp_rw [h2, card_filter]
    exact sum_comm
  have key (h : V) : Fintype.card K * #{x | Q (x + h) = Q x} +
      (if h ∈ Q.polarBilin.ker then Fintype.card V else 0) =
      (if h ∈ Q.radical then Fintype.card K * Fintype.card V else 0) + Fintype.card V := by
    rw [card_mul_card_filter_map_add_eq]
    by_cases hR : h ∈ Q.radical
    · simp [hR, radical_le_ker_polarBilin hR]
    · by_cases hK : h ∈ Q.polarBilin.ker <;> simp [hR, hK]
  have hsum := sum_congr rfl fun h (_ : h ∈ univ) ↦ key h
  simp only [sum_add_distrib, ← mul_sum, sum_ite, sum_const,
    smul_eq_mul, card_univ] at hsum
  rw [h1, h3, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  linarith

/-- **Exact bias identity.** If `2 ≠ 0` in `K`, the level counts `z t` of `Q` satisfy
`∑ t, (q * z t - #V) ^ 2 = q * (q - 1) * #V * #Q.radical`. -/
theorem sum_card_mul_card_filter_sub_sq [NeZero (2 : K)] :
    ∑ t, ((Fintype.card K : ℤ) * #{x | Q x = t} - Fintype.card V) ^ 2 =
      Fintype.card K * (Fintype.card K - 1) * Fintype.card V * Nat.card Q.radical := by
  let := invertibleOfNonzero (NeZero.ne (2 : K))
  have hm := Q.card_mul_sum_card_filter_sq
  rw [← radical_eq_ker_polarBilin] at hm
  have hs : ∑ t, #{x | Q x = t} = Fintype.card V := by
    rw [← card_univ (α := V), card_eq_sum_card_fiberwise (f := fun x ↦ Q x) (t := univ) (by simp)]
  have hm' : (Fintype.card K : ℤ) * ∑ t, (#{x | Q x = t} : ℤ) ^ 2 +
      Nat.card Q.radical * Fintype.card V =
      (Fintype.card V : ℤ) ^ 2 + Fintype.card K * Nat.card Q.radical * Fintype.card V := by
    exact_mod_cast hm
  have hs' : ∑ t, (#{x | Q x = t} : ℤ) = Fintype.card V := by exact_mod_cast hs
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_pow, ← mul_sum, ← sum_mul, sum_const,
    card_univ, nsmul_eq_mul]
  linear_combination (Fintype.card K : ℤ) * hm' - 2 * Fintype.card K * Fintype.card V * hs'

omit [Fintype K] [DecidableEq K] in
/-- If the quadratic form `Q` vanishes on `U`, then `#U ^ 2 ≤ #V * #(ker (polar Q))`. -/
theorem IsTotallySingular.card_sq_le [Finite K] {Q : QuadraticForm K V} {U : Submodule K V}
    (hU : Q.IsTotallySingular U) :
    Nat.card U ^ 2 ≤ Fintype.card V * Nat.card Q.polarBilin.ker := by
  classical
  have := Fintype.ofFinite K
  have h := hU.two_mul_finrank_le
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K) (V := V),
    Module.card_eq_pow_finrank (K := K) (V := U),
    Module.card_eq_pow_finrank (K := K) (V := Q.polarBilin.ker), ← pow_mul, ← pow_add, mul_comm]
  exact Nat.pow_le_pow_right Fintype.card_pos h

end QuadraticMap
