/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
module

public import MathlibReady.FieldTheory.Finite.QuadraticForm.Isotropic
public import MathlibReady.LinearAlgebra.QuadraticForm.TotallySingular

/-!
# Totally singular subspaces of quadratic forms over finite fields

Let `V` be a vector space of dimension `m` over a finite field `K`. Using the Chevalley–Warning
theorem inside orthogonal complements, we build totally singular subspaces greedily.

## Main results

* `QuadraticMap.exists_isTotallySingular_of_mul_add_le`: `t` quadratic forms on `V` vanish
  simultaneously on a subspace of dimension `d` whenever `(t + 1) * d + t ≤ m`.
* `QuadraticMap.exists_isTotallySingular_finrank_eq`: a single quadratic form on `V` vanishes on a
  subspace of dimension `(m - 1) / 2`, i.e. its Witt index is at least `(m - 1) / 2`.

The bound for a single form is sharp for anisotropic forms in dimension `1` and `2`.

## References

* [J.-P. Serre, *A course in arithmetic*][serre1973], Chapter I, §2 and Chapter IV.
-/

-- This file was LLM-generated (Grok Bot); see the Mathlib policy on AI-assisted contributions.

@[expose] public section

open Module

namespace QuadraticMap

variable {K V ι : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι]

/-- **Greedy step.** If the quadratic forms `Q i` all vanish on `U` and
`2 t + (t + 1) dim U < dim V`, where `t` is the number of forms, then they all vanish on a
subspace of dimension `dim U + 1`. -/
theorem exists_isTotallySingular_finrank_eq_add_one (Q : ι → QuadraticForm K V)
    {U : Submodule K V} (hU : ∀ i, (Q i).IsTotallySingular U)
    (hd : 2 * Fintype.card ι + (Fintype.card ι + 1) * finrank K U < finrank K V) :
    ∃ U' : Submodule K V, (∀ i, (Q i).IsTotallySingular U') ∧
      finrank K U' = finrank K U + 1 := by
  let Φ : V →ₗ[K] ι → Dual K U := LinearMap.pi fun i ↦ (Q i).polarBilin.compl₂ U.subtype
  have hrange : finrank K (LinearMap.range Φ) ≤ Fintype.card ι * finrank K U := by
    refine (Submodule.finrank_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Subspace.dual_finrank_eq]
  have hΦ := LinearMap.finrank_range_add_finrank_ker Φ
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  have hCdim := Submodule.finrank_add_eq_of_isCompl hC
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker Φ) C
  have hsup := Submodule.finrank_le (LinearMap.ker Φ ⊔ C)
  have hmul : (Fintype.card ι + 1) * finrank K U =
      Fintype.card ι * finrank K U + finrank K U := by ring
  obtain ⟨v, hv0, hQv⟩ := exists_ne_zero_forall_eq_zero
    (fun i ↦ (Q i).comp (LinearMap.ker Φ ⊓ C).subtype) (by omega)
  have hvU : (v : V) ∉ U := fun hvU ↦ hv0 <| Subtype.ext <|
    (Submodule.mem_bot K).1 (hC.inf_eq_bot ▸ Submodule.mem_inf.2 ⟨hvU, (Submodule.mem_inf.1 v.2).2⟩)
  have horth : ∀ i, ∀ u ∈ U, polar (Q i) u v = 0 := fun i u hu ↦ by
    have := LinearMap.congr_fun (congrFun (LinearMap.mem_ker.1 (Submodule.mem_inf.1 v.2).1) i)
      ⟨u, hu⟩
    rw [polar_comm]
    simpa [Φ] using this
  refine ⟨U ⊔ Submodule.span K {(v : V)}, fun i ↦ (hU i).sup_span_singleton (hQv i) (horth i),
    Submodule.finrank_sup_span_singleton hvU⟩

/-- Finitely many quadratic forms on `V` over a finite field vanish simultaneously on a subspace
of dimension `d`, provided `(t + 1) * d + t ≤ dim V`, where `t` is the number of forms. -/
theorem exists_isTotallySingular_of_mul_add_le (Q : ι → QuadraticForm K V) {d : ℕ}
    (hd : (Fintype.card ι + 1) * d + Fintype.card ι ≤ finrank K V) :
    ∃ U : Submodule K V, (∀ i, (Q i).IsTotallySingular U) ∧ finrank K U = d := by
  induction d with
  | zero => exact ⟨⊥, fun _ ↦ isTotallySingular_bot, finrank_bot K V⟩
  | succ d ih =>
    have hmul : (Fintype.card ι + 1) * (d + 1) = (Fintype.card ι + 1) * d + Fintype.card ι + 1 := by
      ring
    obtain ⟨U, hU, rfl⟩ := ih (by omega)
    exact exists_isTotallySingular_finrank_eq_add_one Q hU (by omega)

/-- A quadratic form on a vector space `V` over a finite field vanishes on a subspace of dimension
`(dim V - 1) / 2`. -/
theorem exists_isTotallySingular_finrank_eq (Q : QuadraticForm K V) :
    ∃ U : Submodule K V, Q.IsTotallySingular U ∧ finrank K U = (finrank K V - 1) / 2 := by
  rcases Nat.eq_zero_or_pos (finrank K V) with h | h
  · exact ⟨⊥, isTotallySingular_bot, by simp [h]⟩
  obtain ⟨U, hU, hd⟩ := exists_isTotallySingular_of_mul_add_le (fun _ : Unit ↦ Q)
    (d := (finrank K V - 1) / 2) (by simp; omega)
  exact ⟨U, hU (), hd⟩

end QuadraticMap
