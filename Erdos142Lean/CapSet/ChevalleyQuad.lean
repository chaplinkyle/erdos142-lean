/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.GraphIncrement
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Chevalley–Warning for quadratic forms over `ZMod 3`, and E‴ for anisotropic quadratic graphs

`t` quadratic forms on a `ZMod 3`-space of dimension `> 2t` have a common non-zero zero
(Chevalley–Warning, via Mathlib's `char_dvd_card_solutions_of_fintype_sum_lt`). Consequently, if
`N : W → Y` is a quadratic map (every `β ∘ N` is a quadratic form) with no non-trivial zero, then
`dim W ≤ 2 dim Y`. Combined with `graph_increment`, every such graph — a cap set of density
`α = 3^{-dim Y}` by `graph_threeAPFree` — has a subspace of codimension at most `dim Y + 2`
on which its density is exactly `3 α`.

## Main results

* `Erdos142Lean.Isotropic.exists_common_zero`
* `Erdos142Lean.NormGraph.finrank_le_two_mul`
* `Erdos142Lean.NormGraph.quadGraph_increment`
-/

namespace Erdos142Lean.Isotropic

open Finset Module MvPolynomial

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W]

/-- The coordinate polynomial of a quadratic form in a basis. -/
noncomputable def coordPoly {m : ℕ} (Q : QuadraticForm (ZMod 3) W) (b : Basis (Fin m) (ZMod 3) W) :
    MvPolynomial (Fin m) (ZMod 3) :=
  ∑ i, ∑ j, C (2 * QuadraticMap.polar Q (b i) (b j)) * X i * X j

lemma eval_coordPoly {m : ℕ} (Q : QuadraticForm (ZMod 3) W) (b : Basis (Fin m) (ZMod 3) W)
    (x : Fin m → ZMod 3) : eval x (coordPoly Q b) = Q (b.equivFun.symm x) := by
  set v := b.equivFun.symm x
  have hv : v = ∑ i, x i • b i := by simp [v, Basis.equivFun_symm_apply]
  have hself : Q v = 2 * QuadraticMap.polar Q v v := by
    rw [QuadraticMap.polar_self]
    have : (2 : ZMod 3) * (2 : ℕ) = 1 := by decide
    rw [nsmul_eq_mul, ← mul_assoc, this, one_mul]
  have hpol : QuadraticMap.polar Q v v =
      ∑ i, ∑ j, x i * x j * QuadraticMap.polar Q (b i) (b j) := by
    rw [← QuadraticMap.polarBilin_apply_apply, hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      QuadraticMap.polarBilin_apply_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hself, hpol, coordPoly]
  simp only [map_sum, map_mul, eval_C, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma totalDegree_coordPoly {m : ℕ} (Q : QuadraticForm (ZMod 3) W)
    (b : Basis (Fin m) (ZMod 3) W) : (coordPoly Q b).totalDegree ≤ 2 := by
  unfold coordPoly
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h1 := (totalDegree_mul (C (2 * QuadraticMap.polar Q (b i) (b j))) (X i :
    MvPolynomial (Fin m) (ZMod 3)))
  rw [totalDegree_C, totalDegree_X] at h1
  rw [totalDegree_X]
  omega

/-- **Chevalley–Warning for quadratic forms.** `t` quadratic forms on a `ZMod 3`-space of
dimension `> 2t` have a common non-zero zero. -/
theorem exists_common_zero [FiniteDimensional (ZMod 3) W] {t : ℕ}
    (Qs : Fin t → QuadraticForm (ZMod 3) W) (h : 2 * t < finrank (ZMod 3) W) :
    ∃ v : W, v ≠ 0 ∧ ∀ i, Qs i v = 0 := by
  classical
  set m := finrank (ZMod 3) W
  let b : Basis (Fin m) (ZMod 3) W := Module.finBasis (ZMod 3) W
  let f : Fin t → MvPolynomial (Fin m) (ZMod 3) := fun i => coordPoly (Qs i) b
  have hdeg : (∑ i, (f i).totalDegree) < Fintype.card (Fin m) := by
    calc (∑ i, (f i).totalDegree) ≤ ∑ _i : Fin t, 2 :=
          Finset.sum_le_sum fun i _ => totalDegree_coordPoly _ _
      _ < Fintype.card (Fin m) := by simpa [mul_comm] using h
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt 3 hdeg
  have h0 : ∀ i, eval (0 : Fin m → ZMod 3) (f i) = 0 := by
    intro i; simp only [f, eval_coordPoly, map_zero]
  rw [Fintype.card_eq_nat_card] at hdvd
  have : Nonempty { x : Fin m → ZMod 3 // ∀ i, eval x (f i) = 0 } := ⟨⟨0, h0⟩⟩
  have hpos : 0 < Nat.card { x : Fin m → ZMod 3 // ∀ i, eval x (f i) = 0 } := Nat.card_pos
  have h1 : 1 < Nat.card { x : Fin m → ZMod 3 // ∀ i, eval x (f i) = 0 } := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc] at hpos ⊢
    rcases c with _ | _ | c <;> omega
  obtain ⟨y, hy⟩ : ∃ y : { x : Fin m → ZMod 3 // ∀ i, eval x (f i) = 0 }, y ≠ ⟨0, h0⟩ := by
    have := Finite.one_lt_card_iff_nontrivial.1 h1
    exact exists_ne _
  refine ⟨b.equivFun.symm y.1, ?_, fun i => ?_⟩
  · intro hz
    apply hy
    apply Subtype.ext
    exact b.equivFun.symm.injective (hz.trans (map_zero _).symm)
  · have := y.2 i
    simpa [f, eval_coordPoly] using this

end Erdos142Lean.Isotropic

namespace Erdos142Lean.NormGraph

open Finset Module

variable {W Y : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]
  [AddCommGroup Y] [Module (ZMod 3) Y] [FiniteDimensional (ZMod 3) Y]

/-- **Dimension bound for anisotropic quadratic maps.** If every `β ∘ N` is a quadratic form and
`N` has no non-trivial zero, then `dim W ≤ 2 dim Y`. -/
theorem finrank_le_two_mul (N : W → Y)
    (hQ : ∀ β : Y →ₗ[ZMod 3] ZMod 3, ∃ Q : QuadraticForm (ZMod 3) W, ∀ x, Q x = β (N x))
    (hanis : ∀ d, N d = 0 → d = 0) :
    finrank (ZMod 3) W ≤ 2 * finrank (ZMod 3) Y := by
  by_contra hlt
  push Not at hlt
  set n := finrank (ZMod 3) Y
  let c : Basis (Fin n) (ZMod 3) Y := Module.finBasis (ZMod 3) Y
  choose Qs hQs using fun i : Fin n => hQ (c.coord i)
  obtain ⟨v, hv, hz⟩ := Isotropic.exists_common_zero Qs hlt
  apply hv
  apply hanis
  apply c.ext_elem
  intro i
  have := hQs i v
  rw [hz i, Basis.coord_apply] at this
  rw [← this, map_zero]; rfl

open Classical in
/-- **E‴ for the whole family of anisotropic quadratic graphs.** If `N : W → Y` is a quadratic map
with no non-trivial zero and `Y ≠ 0`, then the graph of `N` (density `3^{-dim Y}`) has density
exactly three times larger on some subspace of codimension `r ≤ dim Y + 2`. -/
theorem quadGraph_increment [Fintype W] [Fintype Y] (N : W → Y)
    (hQ : ∀ β : Y →ₗ[ZMod 3] ZMod 3, ∃ Q : QuadraticForm (ZMod 3) W, ∀ x, Q x = β (N x))
    (hanis : ∀ d, N d = 0 → d = 0) (hY : 0 < finrank (ZMod 3) Y) :
    ∃ (S : Submodule (ZMod 3) (W × Y)) (r : ℕ), r ≤ finrank (ZMod 3) Y + 2 ∧
      Nat.card S * 3 ^ r = Fintype.card (W × Y) ∧
      #((graph N).filter (· ∈ S)) * Fintype.card (W × Y) = 3 * #(graph N) * Nat.card S := by
  classical
  have : Nontrivial Y := Module.nontrivial_of_finrank_pos hY
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨β, hβ1⟩ := Module.Projective.exists_dual_eq_one (ZMod 3) hy
  have hβ : β ≠ 0 := by rintro rfl; simp at hβ1
  obtain ⟨Q, hQβ⟩ := hQ β
  obtain ⟨S, hS, hinc⟩ := graph_increment N β hβ Q hQβ
  have hm := finrank_le_two_mul N hQ hanis
  exact ⟨S, _, by omega, hS, by convert hinc⟩

end Erdos142Lean.NormGraph
