/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.BiasIsotropic
import Erdos142Lean.CapSet.CosetBound
import Erdos142Lean.CapSet.MultiForm

/-!
# E‴ for every 3AP-deficient quadratic graph, in any dimension

Let `N : W → Y` be a quadratic map (every `β ∘ N` is a quadratic form) and `Z = #{x | N x = 0}`.
The graph `A = {(x, N x)}` has density `α = 1/|Y|` and exactly `|W| · Z` three-term progressions
`(a, a + d, a + 2d)` (the second difference of `N` is `2 N(h)`), versus `α³ |V|² = |W| · |W|/|Y|`
for a random set; so its 3AP-deficiency is `D = 1 - |Y| Z / |W|`. Nothing is assumed about
`dim W` (it may be much larger than `log(1/α)`), and `A` need not be 3AP-free.

**Theorem** (`deficientGraph_increment`). If `|Y| Z < |W|`, the graph has density exactly `3α` on
a subspace `S` with `D · |V| ≤ 27 (|Y| - 1) |S|`, i.e. of codimension
`≤ log₃(1/α) + log₃(1/D) + 3`.

Proof: `∑_{β ≠ 0} (3 z_β - |W|) = 2 (|Y| Z - |W|)` (orthogonality), so some `β ≠ 0` has a biased
zero count; by `bias_le_card_totallySingular` the form `β ∘ N` vanishes on a large subspace `U`;
then `U × ker β` carries density `3α` (`graph_increment_multi`).
-/

namespace Erdos142Lean.NormGraph

open Finset Module Erdos142Lean

variable {W Y : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]
  [Fintype W] [AddCommGroup Y] [Module (ZMod 3) Y] [Fintype Y] [DecidableEq Y]

open Classical in
omit [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W] in
/-- Orthogonality: `∑_β 3 · #{x | β (N x) = 0} = |Y| (|W| + 2 Z)`. -/
lemma sum_three_mul_zeros (N : W → Y) [Fintype (Module.Dual (ZMod 3) Y)]
    (hcard : Fintype.card (Module.Dual (ZMod 3) Y) = Fintype.card Y) :
    ∑ β : Module.Dual (ZMod 3) Y, (3 * #(univ.filter fun x => β (N x) = 0) : ℤ) =
      Fintype.card Y * (Fintype.card W + 2 * #(univ.filter fun x => N x = 0)) := by
  have h1 : ∀ β : Module.Dual (ZMod 3) Y, (#(univ.filter fun x => β (N x) = 0) : ℤ) =
      ∑ x, if β (N x) = 0 then 1 else 0 := by
    intro β; rw [Finset.sum_boole]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ x : W, (∑ β : Module.Dual (ZMod 3) Y, 3 * (if β (N x) = 0 then (1 : ℤ) else 0)) =
      Fintype.card Y + if N x = 0 then 2 * Fintype.card Y else 0 := by
    intro x
    rw [← Finset.mul_sum, Finset.sum_boole]
    have := three_mul_card_ker (V := Y) (N x)
    rw [hcard] at this
    convert this using 3
  simp_rw [h2]
  rw [Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  push_cast
  have h3 : (∑ x : W, if N x = 0 then (2 * Fintype.card Y : ℤ) else 0) =
      2 * Fintype.card Y * #(univ.filter fun x => N x = 0) := by
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]; ring
  rw [h3]; ring

open Classical in
/-- **E‴ for 3AP-deficient quadratic graphs.** -/
theorem deficientGraph_increment (N : W → Y)
    (hQ : ∀ β : Y →ₗ[ZMod 3] ZMod 3, ∃ Q : QuadraticForm (ZMod 3) W, ∀ x, Q x = β (N x))
    (hdef : Fintype.card Y * #(univ.filter fun x => N x = 0) < Fintype.card W) :
    ∃ S : Submodule (ZMod 3) (W × Y),
      #((graph N).filter (· ∈ S)) * Fintype.card (W × Y) = 3 * #(graph N) * Nat.card S ∧
      ((Fintype.card W : ℤ) - Fintype.card Y * #(univ.filter fun x => N x = 0)) *
          Fintype.card (W × Y) ≤
        27 * (Fintype.card Y - 1) * Fintype.card W * Nat.card S := by
  have : FiniteDimensional (ZMod 3) Y := Module.Finite.of_finite
  have : Finite (Module.Dual (ZMod 3) Y) := Module.finite_of_finite (ZMod 3)
  let _ : Fintype (Module.Dual (ZMod 3) Y) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Dual (ZMod 3) Y) = Fintype.card Y := Meshulam.card_dual_eq
  set Z := #(univ.filter fun x => N x = 0) with hZ
  set nW : ℤ := (Fintype.card W : ℤ) with hnW
  set nY : ℤ := (Fintype.card Y : ℤ) with hnY
  let b : Module.Dual (ZMod 3) Y → ℤ := fun β => 3 * #(univ.filter fun x => β (N x) = 0) - nW
  have hsum : ∑ β, b β = nY * (nW + 2 * Z) - nY * nW := by
    simp only [b]
    rw [Finset.sum_sub_distrib, sum_three_mul_zeros N hcard, sum_const, card_univ, hcard,
      nsmul_eq_mul]
  have hb0 : b 0 = 2 * nW := by
    have h0 : (univ.filter fun x : W => (0 : Module.Dual (ZMod 3) Y) (N x) = 0) = univ :=
      Finset.filter_true_of_mem (fun x _ => by simp)
    simp only [b, h0, card_univ, hnW]; ring
  have hsplit := Finset.add_sum_erase (univ : Finset (Module.Dual (ZMod 3) Y)) b (mem_univ 0)
  have hYpos : 1 < Fintype.card Y := by
    by_contra h
    push Not at h
    have hZW : Z = Fintype.card W := by
      have : ∀ y : Y, y = 0 := by
        intro y
        have := Fintype.card_le_one_iff.1 h y 0
        exact this
      rw [hZ, Finset.filter_true_of_mem (fun x _ => this _), card_univ]
    have : 1 ≤ Fintype.card Y := Fintype.card_pos
    rw [hZW] at hdef
    nlinarith
  -- some `β ≠ 0` is biased
  obtain ⟨β, hβ, hbβ⟩ : ∃ β ∈ (univ : Finset (Module.Dual (ZMod 3) Y)).erase 0,
      (nY - 1) * b β ≤ 2 * (nY * Z - nW) := by
    by_contra hcon
    push Not at hcon
    have : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.1 hYpos
    obtain ⟨y, hy⟩ := exists_ne (0 : Y)
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one (ZMod 3) hy
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    have hlt : ∑ β ∈ (univ : Finset (Module.Dual (ZMod 3) Y)).erase 0, 2 * (nY * Z - nW) <
        ∑ β ∈ (univ : Finset (Module.Dual (ZMod 3) Y)).erase 0, (nY - 1) * b β :=
      Finset.sum_lt_sum_of_nonempty ⟨g, mem_erase.2 ⟨hg0, mem_univ _⟩⟩ hcon
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, hcard, nsmul_eq_mul,
      ← Finset.mul_sum] at hlt
    have hrest : ∑ β ∈ univ.erase 0, b β = nY * (nW + 2 * Z) - nY * nW - 2 * nW := by
      linarith
    rw [hrest] at hlt
    have hY1 : ((Fintype.card Y - 1 : ℕ) : ℤ) = nY - 1 := by
      rw [hnY]; push_cast [Nat.cast_sub hYpos.le]; ring
    rw [hY1] at hlt
    nlinarith
  have hβ0 : β ≠ 0 := (mem_erase.1 hβ).1
  obtain ⟨Qβ, hQβ⟩ := hQ β
  obtain ⟨U, hU, hbU⟩ := Isotropic.exists_totallySingular_of_bias Qβ
  have hzβ : (#(univ.filter fun x => Qβ x = 0) : ℤ) = #(univ.filter fun x => β (N x) = 0) := by
    congr 2; ext x; simp [hQβ]
  rw [hzβ] at hbU
  -- the increment subspace
  let β' : Fin 1 → (Y →ₗ[ZMod 3] ZMod 3) := fun _ => β
  have hsurj : Function.Surjective (LinearMap.pi β') := by
    obtain ⟨y0, hy0⟩ : ∃ y, β y ≠ 0 := by
      by_contra h; push Not at h; exact hβ0 (LinearMap.ext h)
    intro a
    refine ⟨(a 0 * (β y0)⁻¹) • y0, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    simp [β', mul_assoc, inv_mul_cancel₀ hy0]
  obtain ⟨S, hS, hinc⟩ := graph_increment_multi N β' hsurj (fun _ => Qβ) (fun _ x => hQβ x) U
    (fun _ => hU)
  refine ⟨S, by simpa using hinc, ?_⟩
  -- codimension bookkeeping
  have hdm : finrank (ZMod 3) U ≤ finrank (ZMod 3) W := Submodule.finrank_le U
  have hUW : Nat.card U * 3 ^ (finrank (ZMod 3) W - finrank (ZMod 3) U) = Fintype.card W := by
    rw [Isotropic.card_submodule, Module.card_eq_pow_finrank (K := ZMod 3) (V := W), ZMod.card,
      ← pow_add]
    congr 1; omega
  have hV : (Fintype.card (W × Y) : ℤ) * Nat.card U = 3 * Nat.card S * Fintype.card W := by
    rw [← hS, ← hUW]; push_cast; ring
  have hUpos : (0 : ℤ) < Nat.card U := by exact_mod_cast Nat.card_pos
  have hbabs : 2 * (nW - nY * Z) ≤ (nY - 1) * (18 * Nat.card U) := by
    have h1 : -(b β) ≤ 18 * Nat.card U := (neg_le_abs _).trans hbU
    have hY1 : (0 : ℤ) ≤ nY - 1 := by rw [hnY]; linarith [(by exact_mod_cast hYpos.le :
      (1 : ℤ) ≤ Fintype.card Y)]
    nlinarith
  have hS0 : (0 : ℤ) ≤ Nat.card S := by positivity
  have hW0 : (0 : ℤ) ≤ nW := by positivity
  have key : ((nW - nY * Z) * Fintype.card (W × Y)) * Nat.card U ≤
      (27 * (nY - 1) * nW * Nat.card S) * Nat.card U := by
    calc ((nW - nY * Z) * Fintype.card (W × Y)) * Nat.card U
        = (nW - nY * Z) * (3 * Nat.card S * nW) := by rw [mul_assoc, hV]
      _ ≤ (9 * (nY - 1) * Nat.card U) * (3 * Nat.card S * nW) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right key hUpos

end Erdos142Lean.NormGraph
