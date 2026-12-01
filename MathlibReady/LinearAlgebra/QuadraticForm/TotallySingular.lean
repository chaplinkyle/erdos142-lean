/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# Totally singular submodules of a quadratic map

A submodule `U` is *totally singular* for a quadratic map `Q` if `Q` vanishes identically on `U`.
In characteristic different from `2` this is the same as being totally isotropic for the
associated bilinear form; in characteristic `2` it is the stronger of the two notions.

## Main definitions

* `QuadraticMap.IsTotallySingular`: `Q` vanishes on the submodule `U`.

## Main results

* `QuadraticMap.isTotallySingular_radical`: the radical of `Q` is totally singular.
* `QuadraticMap.IsTotallySingular.sup_span_singleton`: a totally singular submodule can be
  enlarged by a singular vector that is orthogonal to it.
* `QuadraticMap.IsTotallySingular.two_mul_finrank_le`: over a field, if `Q` vanishes on `U` then
  `2 * dim U ≤ dim V + dim (ker (polar Q))`.

## References

* [R. Elman, N. Karpenko, A. Merkurjev, *The algebraic and geometric theory of quadratic
  forms*][elman-karpenko-merkurjev-2008]
-/

-- This file was LLM-generated (Grok Bot); see the Mathlib policy on AI-assisted contributions.

@[expose] public section

open Module

namespace QuadraticMap

section CommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A submodule `U` is *totally singular* for the quadratic map `Q` if `Q` vanishes on `U`. -/
def IsTotallySingular (Q : QuadraticMap R M N) (U : Submodule R M) : Prop :=
  ∀ x ∈ U, Q x = 0

variable {Q : QuadraticMap R M N} {U V : Submodule R M}

theorem isTotallySingular_iff : Q.IsTotallySingular U ↔ ∀ x ∈ U, Q x = 0 := Iff.rfl

theorem IsTotallySingular.apply_eq_zero (h : Q.IsTotallySingular U) {x : M} (hx : x ∈ U) :
    Q x = 0 :=
  h x hx

@[simp]
theorem isTotallySingular_bot : Q.IsTotallySingular ⊥ := by
  simp [isTotallySingular_iff]

theorem IsTotallySingular.mono (h : Q.IsTotallySingular V) (hUV : U ≤ V) :
    Q.IsTotallySingular U :=
  fun x hx ↦ h x (hUV hx)

theorem isTotallySingular_iff_comp_subtype_eq_zero :
    Q.IsTotallySingular U ↔ Q.comp U.subtype = 0 := by
  simp [isTotallySingular_iff, QuadraticMap.ext_iff]

/-- The radical of a quadratic map is totally singular. -/
theorem isTotallySingular_radical : Q.IsTotallySingular Q.radical :=
  fun _ hx ↦ hx.1

/-- On a totally singular submodule the polar form vanishes. -/
theorem IsTotallySingular.polar_eq_zero (h : Q.IsTotallySingular U) {x y : M} (hx : x ∈ U)
    (hy : y ∈ U) : polar Q x y = 0 := by
  simp [polar, h x hx, h y hy, h _ (U.add_mem hx hy)]

/-- A totally singular submodule stays totally singular after adjoining a singular vector which
is orthogonal to it. -/
theorem IsTotallySingular.sup_span_singleton (h : Q.IsTotallySingular U) {v : M} (hv : Q v = 0)
    (hUv : ∀ u ∈ U, polar Q u v = 0) : Q.IsTotallySingular (U ⊔ Submodule.span R {v}) := by
  intro w hw
  obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
  rw [QuadraticMap.map_add Q, h u hu, QuadraticMap.map_smul, hv, polar_smul_right, hUv u hu]
  simp

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V} {U : Submodule K V}

/-- If the quadratic form `Q` vanishes on `U`, then `2 * dim U ≤ dim V + dim (ker (polar Q))`:
the polar form maps `U` into the annihilator of `U`. This holds in every characteristic. -/
theorem IsTotallySingular.two_mul_finrank_le (h : Q.IsTotallySingular U) :
    2 * finrank K U ≤ finrank K V + finrank K Q.polarBilin.ker := by
  let φ : U →ₗ[K] Dual K V := Q.polarBilin ∘ₗ U.subtype
  have hrange : LinearMap.range φ ≤ U.dualAnnihilator := by
    rintro f ⟨u, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).2 fun w hw ↦ h.polar_eq_zero u.2 hw
  have hker : (LinearMap.ker φ).map U.subtype ≤ Q.polarBilin.ker := by
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  have h1 := Submodule.finrank_mono hrange
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  have h4 := Submodule.finrank_mono hker
  rw [(Submodule.equivMapOfInjective _ U.injective_subtype _).finrank_eq.symm] at h4
  omega

/-- If `2` is invertible and the quadratic form `Q` vanishes on `U`, then
`2 * dim U ≤ dim V + dim Q.radical`. -/
theorem IsTotallySingular.two_mul_finrank_le_finrank_radical [Invertible (2 : K)]
    (h : Q.IsTotallySingular U) : 2 * finrank K U ≤ finrank K V + finrank K Q.radical := by
  rw [radical_eq_ker_polarBilin]
  exact h.two_mul_finrank_le

end Field

end QuadraticMap
