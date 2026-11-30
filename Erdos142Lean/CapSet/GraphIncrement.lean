/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.Isotropic
import Erdos142Lean.CapSet.NormGraphGF

/-!
# Multi-direction increments for graphs of quadratic maps

If `β ∘ N` is a quadratic form `Q` on `W` (for one non-zero functional `β` on `Y`), then on a
subspace `U ≤ W` where `Q` vanishes the graph `{(x, N x)}` lies inside `U × ker β`. With
`dim U = (m - 1) / 2` (`Isotropic.exists_totallySingular`) this is a subspace of codimension
`m - (m - 1) / 2 + 1` on which the graph has **three times** its global density.

For Lev's cap sets (`m = 2k`) this is a factor-3 increment on a subspace of codimension
`k + 2`, while no hyperplane has relative bias above `√6 · α` (`NormGraph.exists_flat_cap`). So
the density gain only appears when about `k ≈ 0.63 · log₂(1/α)` directions are used together:
the per-codimension log-gain is `log 3 / (k + 2)`, of order `1 / log(1/α)`.

## Main results

* `Erdos142Lean.NormGraph.graph_increment`: the abstract statement.
* `Erdos142Lean.NormGraph.lev_increment`: Lev's cap sets have both the flat spectrum and a
  factor-3 increment on a subspace of codimension `k + 2`.
-/

namespace Erdos142Lean.NormGraph

open Finset Module

section General

variable {W Y : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]
  [Fintype W] [AddCommGroup Y] [Module (ZMod 3) Y] [Fintype Y]

omit [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W] [AddCommGroup Y]
  [Module (ZMod 3) Y] [Fintype Y] in
lemma card_filter_graph (N : W → Y) (P : W × Y → Prop) [DecidablePred P] :
    #((graph N).filter P) = #(univ.filter fun x => P (x, N x)) := by
  simp [graph, filter_map]
  rfl

open Classical in
/-- **Factor-3 increment on a subspace of codimension `m - (m-1)/2 + 1`.** If `β ∘ N` is a
quadratic form for a non-zero functional `β`, there is a subspace `S ≤ W × Y` with
`|S| · 3^(m - (m-1)/2 + 1) = |W × Y|` on which the graph has three times its density:
`|graph ∩ S| · |W × Y| = 3 · |graph| · |S|`. -/
theorem graph_increment (N : W → Y) (β : Y →ₗ[ZMod 3] ZMod 3) (hβ : β ≠ 0)
    (Q : QuadraticForm (ZMod 3) W) (hQ : ∀ x, Q x = β (N x)) :
    ∃ S : Submodule (ZMod 3) (W × Y),
      Nat.card S * 3 ^ (finrank (ZMod 3) W - (finrank (ZMod 3) W - 1) / 2 + 1) =
        Fintype.card (W × Y) ∧
      #((graph N).filter (· ∈ S)) * Fintype.card (W × Y) = 3 * #(graph N) * Nat.card S := by
  obtain ⟨U, hU, hUd⟩ := Isotropic.exists_totallySingular Q
  set m := finrank (ZMod 3) W with hm
  set d := (m - 1) / 2 with hd
  have hcardS : Nat.card (U.prod (LinearMap.ker β)) =
      Nat.card U * Nat.card (LinearMap.ker β) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr ((Equiv.subtypeEquivRight (fun p => Submodule.mem_prod)).trans
      (Equiv.subtypeProdEquivProd))
  have hU3 : Nat.card U = 3 ^ d := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, hUd]
  have hW3 : Fintype.card W = 3 ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have hker : 3 * Nat.card (LinearMap.ker β) = Fintype.card Y := by
    rw [← three_mul_card_fiber β hβ 0, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (univ.filter fun y => β y = 0) (fun y => by simp)]
  have hdm : d ≤ m := by omega
  have hfilter : #((graph N).filter (· ∈ U.prod (LinearMap.ker β))) = 3 ^ d := by
    rw [← hU3, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (univ.filter fun x => x ∈ U) (fun x => by simp),
      card_filter_graph]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, Submodule.mem_prod, LinearMap.mem_ker]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [← hQ]; exact hU x h⟩⟩
  have hpow : 3 ^ d * 3 ^ (m - d + 1) = 3 ^ m * 3 := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  refine ⟨U.prod (LinearMap.ker β), ?_, ?_⟩
  · rw [Fintype.card_prod, hcardS, hU3, hW3, ← hker]
    calc 3 ^ d * Nat.card (LinearMap.ker β) * 3 ^ (m - d + 1)
        = (3 ^ d * 3 ^ (m - d + 1)) * Nat.card (LinearMap.ker β) := by ring
      _ = _ := by rw [hpow]; ring
  · rw [hfilter, card_graph, Fintype.card_prod, hcardS, hU3, hW3, ← hker]
    ring

end General

section Lev

variable {K : Type*} [Field K] [Fintype K] [CharP K 3] [Algebra (ZMod 3) K] {k : ℕ}
  (hK : Fintype.card K = 3 ^ k * 3 ^ k)

include hK in
lemma normMap_add (x h : K) :
    normMap hK (x + h) = normMap hK x + relTrace hK (x * h ^ 3 ^ k) + normMap hK h := by
  apply Subtype.ext
  simp only [normMap, relTrace, Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk]
  rw [pow_succ, pow_succ, pow_succ, frob_add, mul_pow, pow_qq hK]
  ring

include hK in
lemma normMap_smul (c : ZMod 3) (x : K) : normMap hK (c • x) = (c * c) • normMap hK x := by
  apply Subtype.ext
  simp only [normMap, Submodule.coe_smul]
  rw [pow_succ, frob_smul, pow_succ, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
    map_mul]
  ring

/-- `x ↦ β (N x)` as a quadratic form. -/
def betaNorm (β : fixSub (K := K) k →ₗ[ZMod 3] ZMod 3) : QuadraticForm (ZMod 3) K :=
  QuadraticMap.ofPolar (fun x => β (normMap hK x))
    (fun c x => by simp only [normMap_smul hK, map_smul, smul_eq_mul])
    (fun x x' y => by
      simp only [QuadraticMap.polar, normMap_add hK, map_add, add_mul]
      ring)
    (fun c x y => by
      simp only [QuadraticMap.polar, normMap_add hK, map_add, smul_mul_assoc, map_smul,
        smul_eq_mul, normMap_smul hK]
      ring)

end Lev

open Classical in
/-- **Lev's cap sets: flat spectrum, yet a factor-3 increment at codimension `k + 2`.** For
every `k ≥ 1` there is a cap set `A` of size `9^k` in a `ZMod 3`-space `V` of size `27^k` such
that every hyperplane has `(3 |A ∩ {f = j}| - |A|)² ≤ 6 |A|`, and some subspace `S` of
codimension `k + 2` satisfies `|A ∩ S| · |V| = 3 · |A| · |S|`. -/
theorem lev_increment (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 3) V) (_ : Fintype V)
      (_ : DecidableEq V) (A : Finset V),
      Fintype.card V = 27 ^ k ∧ #A = 9 ^ k ∧ ThreeAPFree (A : Set V) ∧
      (∀ f : Module.Dual (ZMod 3) V, f ≠ 0 → ∀ j : ZMod 3,
        (3 * (Meshulam.fiberCard f A j : ℤ) - #A) ^ 2 ≤ 6 * #A) ∧
      ∃ S : Submodule (ZMod 3) V, Nat.card S * 3 ^ (k + 2) = Fintype.card V ∧
        #(A.filter (· ∈ S)) * Fintype.card V = 3 * #A * Nat.card S := by
  classical
  let K := GaloisField 3 (2 * k)
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 3 ^ k * 3 ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 (2 * k) (by omega), ← pow_add]
    ring_nf
  have hY := (relTrace_surjective hK hk).2
  -- a non-zero functional on `Y`
  obtain ⟨y, hy⟩ : ∃ y : fixSub (K := K) k, y ≠ 0 := by
    have h3 : 3 ≤ 3 ^ k := Nat.le_self_pow (by omega) 3
    have : Nontrivial (fixSub (K := K) k) :=
      Finite.one_lt_card_iff_nontrivial.1 (by rw [hY]; omega)
    exact exists_ne 0
  obtain ⟨β, hβ1⟩ := Module.Projective.exists_dual_eq_one (ZMod 3) hy
  have hβ : β ≠ 0 := by rintro rfl; simp at hβ1
  have hfK : finrank (ZMod 3) K = 2 * k := GaloisField.finrank 3 (by omega)
  obtain ⟨S, hS1, hS2⟩ := graph_increment (normMap hK) β hβ (betaNorm hK β) (fun _ => rfl)
  rw [hfK, show 2 * k - (2 * k - 1) / 2 + 1 = k + 2 by omega] at hS1
  have hV : Fintype.card (K × fixSub (K := K) k) = 27 ^ k := by
    rw [Fintype.card_prod, hK, ← Nat.card_eq_fintype_card, hY]
    rw [show (27 : ℕ) = 3 * 3 * 3 by norm_num, mul_pow, mul_pow]
  refine ⟨K × fixSub (K := K) k, inferInstance, inferInstance, inferInstance, inferInstance,
    graph (normMap hK), hV, ?_, ?_, ?_, S, hS1, hS2⟩
  · rw [card_graph, hK, ← mul_pow]
    norm_num
  · exact graph_threeAPFree _ (normMap_poly hK) (normMap_anis hK)
  · intro f hf j
    exact graph_fiber_sq _ (fun β hβ h hh => normMap_flat hK hk β hβ h hh) f hf j

end Erdos142Lean.NormGraph
