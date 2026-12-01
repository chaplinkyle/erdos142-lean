/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
module

public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# Isotropic vectors of quadratic forms over finite fields

We apply the Chevalley–Warning theorem to quadratic forms. In a basis, a quadratic form is a
homogeneous polynomial of total degree at most `2`, so `t` quadratic forms on a vector space of
dimension `> 2 t` over a finite field have a common non-zero zero.

## Main definitions

* `QuadraticMap.toMvPolynomial`: the polynomial expressing a quadratic map `Q : M → R` in the
  coordinates of a basis.

## Main results

* `QuadraticMap.exists_ne_zero_forall_eq_zero`: finitely many quadratic forms `Q i` on a vector
  space `V` over a finite field with `2 * (number of forms) < dim V` have a common non-zero zero.
* `QuadraticMap.not_anisotropic_of_two_lt_finrank`: a quadratic form in at least three variables
  over a finite field is isotropic.
* `QuadraticMap.Anisotropic.finrank_le_two_mul`: an anisotropic quadratic map `V → N` over a finite
  field satisfies `dim V ≤ 2 * dim N`.

## References

* [J.-P. Serre, *A course in arithmetic*][serre1973], Chapter I, §2.
-/

-- This file was LLM-generated (Grok Bot); see the Mathlib policy on AI-assisted contributions.

@[expose] public section

open Module MvPolynomial

namespace QuadraticMap

section CommRing

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [LinearOrder ι]

/-- The polynomial in the coordinates of the basis `b` that computes the quadratic form `Q`,
see `QuadraticMap.eval_toMvPolynomial`. -/
noncomputable def toMvPolynomial (Q : QuadraticMap R M R) (b : Basis ι R M) :
    MvPolynomial ι R :=
  ∑ i, ∑ j, C (Q.toBilin b (b i) (b j)) * X i * X j

theorem eval_toMvPolynomial (Q : QuadraticMap R M R) (b : Basis ι R M) (x : ι → R) :
    eval x (Q.toMvPolynomial b) = Q (b.equivFun.symm x) := by
  conv_rhs => rw [← toQuadraticMap_toBilin Q b]
  simp only [toMvPolynomial, LinearMap.BilinMap.toQuadraticMap_apply, Basis.equivFun_symm_apply,
    map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, eval_C,
    eval_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem totalDegree_toMvPolynomial_le (Q : QuadraticMap R M R) (b : Basis ι R M) :
    (Q.toMvPolynomial b).totalDegree ≤ 2 := by
  have hX (i : ι) : (X i : MvPolynomial ι R).totalDegree ≤ 1 :=
    (totalDegree_monomial_le _ _).trans (by simp)
  refine totalDegree_finsetSum_le fun i _ ↦ totalDegree_finsetSum_le fun j _ ↦ ?_
  grw [totalDegree_mul, totalDegree_mul, totalDegree_C, hX, hX]

end CommRing

section FiniteField

variable {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- **Chevalley–Warning for quadratic forms.** Finitely many quadratic forms on a vector space `V`
over a finite field have a common non-zero zero, provided that twice their number is less than
the dimension of `V`. -/
theorem exists_ne_zero_forall_eq_zero {ι : Type*} [Fintype ι] (Q : ι → QuadraticForm K V)
    (h : 2 * Fintype.card ι < finrank K V) : ∃ v ≠ 0, ∀ i, Q i v = 0 := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨p, hp⟩ := CharP.exists K
  have hp' := CharP.char_is_prime K p
  let b := Module.finBasis K V
  let f : ι → MvPolynomial (Fin (finrank K V)) K := fun i ↦ (Q i).toMvPolynomial b
  have hdeg : ∑ i, (f i).totalDegree < Fintype.card (Fin (finrank K V)) := by
    calc ∑ i, (f i).totalDegree ≤ ∑ _i : ι, 2 :=
          Finset.sum_le_sum fun i _ ↦ totalDegree_toMvPolynomial_le _ _
      _ < _ := by simpa [mul_comm] using h
  have h0 : ∀ i, eval 0 (f i) = 0 := fun i ↦ by rw [eval_toMvPolynomial]; simp
  obtain ⟨y, hy⟩ : ∃ y : {x // ∀ i, eval x (f i) = 0}, y ≠ ⟨0, h0⟩ := by
    have hdvd := char_dvd_card_solutions_of_fintype_sum_lt p hdeg
    have hpos : 0 < Fintype.card {x // ∀ i, eval x (f i) = 0} := Fintype.card_pos_iff.2 ⟨⟨0, h0⟩⟩
    have := Fintype.one_lt_card_iff_nontrivial.1
      ((hp'.two_le.trans (Nat.le_of_dvd hpos hdvd)))
    exact exists_ne _
  refine ⟨b.equivFun.symm y.1, fun hz ↦ hy (Subtype.ext ?_), fun i ↦ ?_⟩
  · exact b.equivFun.symm.injective (hz.trans (map_zero _).symm)
  · simpa [f, eval_toMvPolynomial] using y.2 i

/-- A quadratic form in more than two variables over a finite field has a non-zero zero. -/
theorem not_anisotropic_of_two_lt_finrank (Q : QuadraticForm K V) (h : 2 < finrank K V) :
    ¬Q.Anisotropic := by
  rw [not_anisotropic_iff_exists]
  simpa using exists_ne_zero_forall_eq_zero (fun _ : Unit ↦ Q) (by simpa using h)

/-- An anisotropic quadratic map `V → N` over a finite field satisfies `dim V ≤ 2 * dim N`. -/
theorem Anisotropic.finrank_le_two_mul {N : Type*} [AddCommGroup N] [Module K N]
    [FiniteDimensional K N] {Q : QuadraticMap K V N} (hQ : Q.Anisotropic) :
    finrank K V ≤ 2 * finrank K N := by
  by_contra! hlt
  let c := Module.finBasis K N
  obtain ⟨v, hv, hz⟩ := exists_ne_zero_forall_eq_zero (fun i ↦ (c.coord i).compQuadraticMap Q)
    (by simpa using hlt)
  exact hv (hQ v (c.ext_elem fun i ↦ by simpa using hz i))

end FiniteField

end QuadraticMap
