/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.NormGraphGF

/-!
# Small Fourier coefficients bound the density on every coset of a subspace

Let `F : V → T` be linear with `T` a finite `ZMod 3`-space, and suppose every non-zero
functional `g` on `T` satisfies `∑_j (3 a_j(g ∘ F) - |A|)² ≤ 6 E`, where `a_j(f) = |A ∩ {f = j}|`.
(For `f = g ∘ F` this says `|Â(f)|² ≤ E`, where `Â(f) = ∑_{x ∈ A} ω^{f x}`.) Then every fibre
`A ∩ F⁻¹(c)` satisfies `(|T| · |A ∩ F⁻¹(c)| - |A|)² ≤ |T| (|T| - 1) E`.

This is Parseval on the quotient `V / ker F`, written with the character-free fibre counts used
in `Erdos142Lean.Meshulam`. With `E = |A|² α²` (all non-trivial coefficients of `1_A/|A|` at
most `α`) and `|T| = 3^r`, every coset of the codimension-`r` subspace `ker F` has density at
most `α (1 + 3^r α)`.

## Main result

* `Erdos142Lean.Meshulam.coset_sq_bound`.
* `Erdos142Lean.NormGraph.graph_coset_sq_bound`: the flat graphs satisfy it with `E = |A|`.
* `Erdos142Lean.NormGraph.lev_coset_bound`: Lev's cap sets `A ⊂ 𝔽₃^{3k}`, `|A| = 9^k`, satisfy
  `(3^r |A ∩ C| - |A|)² ≤ 3^r (3^r - 1) |A|` on every coset `C` of codimension `r`, i.e. density
  at most `α (1 + 3^r α)` with `α = 3^{-k}`. So the factor-`3` increment at codimension `k + 2`
  (`lev_increment`) is within a constant factor of optimal in the codimension.
-/

namespace Erdos142Lean.Meshulam

open Finset Erdos142Lean

variable {V T : Type*} [AddCommGroup V] [Module (ZMod 3) V] [AddCommGroup T] [Module (ZMod 3) T]
  [Fintype T] [DecidableEq T] [Fintype (Module.Dual (ZMod 3) T)]

/-- **Coset bound from small coefficients.** -/
theorem coset_sq_bound (A : Finset V) (F : V →ₗ[ZMod 3] T) (E : ℤ)
    (hE : ∀ g : Module.Dual (ZMod 3) T, g ≠ 0 →
      (3 * (fiberCard (g ∘ₗ F) A 0 : ℤ) - #A) ^ 2 + (3 * (fiberCard (g ∘ₗ F) A 1 : ℤ) - #A) ^ 2 +
        (3 * (fiberCard (g ∘ₗ F) A 2 : ℤ) - #A) ^ 2 ≤ 6 * E)
    (hcard : Fintype.card (Module.Dual (ZMod 3) T) = Fintype.card T) (c : T) :
    ((Fintype.card T : ℤ) * #(A.filter fun x => F x = c) - #A) ^ 2 ≤
      Fintype.card T * (Fintype.card T - 1) * E := by
  classical
  set D : ℤ := (Fintype.card T : ℤ) with hD
  set s : ℤ := (#A : ℤ) with hs
  let a : T → ℤ := fun c => #(A.filter fun x => F x = c)
  set P : ℤ := ∑ c, a c ^ 2 with hP
  -- the fibres of `F` partition `A`
  have hsum_a : ∑ c, a c = s := by
    have := Finset.card_eq_sum_card_fiberwise (f := F) (s := A) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))
    rw [hs, this]; push_cast; rfl
  -- pairs with equal image
  have hpairs : (∑ x ∈ A, ∑ y ∈ A, if F x = F y then (1 : ℤ) else 0) = P := by
    have h1 : ∀ x ∈ A, (∑ y ∈ A, if F x = F y then (1 : ℤ) else 0) = a (F x) := by
      intro x _
      rw [Finset.sum_boole]
      simp only [a]
      congr 2
      ext y; simp [eq_comm]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_fiberwise A F (fun x => a (F x))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => a c) (fun x hx => by rw [(mem_filter.1 hx).2]),
      sum_const, nsmul_eq_mul, sq]
  -- summing over all functionals on `T`
  have hdual : ∑ g : Module.Dual (ZMod 3) T,
      3 * (∑ x ∈ A, ∑ y ∈ A, if g (F x) = g (F y) then (1 : ℤ) else 0) = D * s ^ 2 + 2 * D * P := by
    have key : ∀ x y : V, (∑ g : Module.Dual (ZMod 3) T,
        3 * (if g (F x) = g (F y) then (1 : ℤ) else 0)) =
        D + 2 * D * (if F x = F y then 1 else 0) := by
      intro x y
      rw [← Finset.mul_sum]
      have : ∀ g : Module.Dual (ZMod 3) T, (g (F x) = g (F y)) ↔ g (F x - F y) = 0 := by
        intro g; rw [map_sub, sub_eq_zero]
      simp_rw [this]
      rw [Finset.sum_boole, three_mul_card_ker, hcard, ← hD]
      by_cases h : F x = F y
      · simp [h, hD]
      · simp [h, sub_eq_zero, hD]
    calc _ = ∑ x ∈ A, ∑ y ∈ A, ∑ g : Module.Dual (ZMod 3) T,
          3 * (if g (F x) = g (F y) then (1 : ℤ) else 0) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
      _ = _ := by
          simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
          rw [hpairs]; ring
  -- in terms of the fibre deviations
  let Qf : Module.Dual (ZMod 3) T → ℤ := fun g =>
    (3 * (fiberCard (g ∘ₗ F) A 0 : ℤ) - s) ^ 2 + (3 * (fiberCard (g ∘ₗ F) A 1 : ℤ) - s) ^ 2 +
      (3 * (fiberCard (g ∘ₗ F) A 2 : ℤ) - s) ^ 2
  have hQf : ∀ g : Module.Dual (ZMod 3) T, Qf g =
      3 * (3 * (∑ x ∈ A, ∑ y ∈ A, if g (F x) = g (F y) then (1 : ℤ) else 0)) - 3 * s ^ 2 := by
    intro g
    have hp := pair_fiber (⇑(g ∘ₗ F)) A
    have hsf := sum_fiberCard (⇑(g ∘ₗ F)) A
    simp only [LinearMap.coe_comp, Function.comp_apply] at hp
    simp only [LinearMap.coe_comp] at hsf
    rw [← hs] at hsf
    rw [hp]
    simp only [Qf, LinearMap.coe_comp]
    linear_combination (-6 * s) * hsf
  have htot : ∑ g, Qf g = 6 * D * P := by
    simp_rw [hQf]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdual, sum_const, card_univ, nsmul_eq_mul, hcard]
    ring
  have hQ0 : Qf 0 = 6 * s ^ 2 := by
    have c0 : (fiberCard (⇑((0 : Module.Dual (ZMod 3) T) ∘ₗ F)) A 0 : ℤ) = s := by
      simp [fiberCard, hs]
    have c1 : (fiberCard (⇑((0 : Module.Dual (ZMod 3) T) ∘ₗ F)) A 1 : ℤ) = 0 := by
      simp [fiberCard]
    have c2 : (fiberCard (⇑((0 : Module.Dual (ZMod 3) T) ∘ₗ F)) A 2 : ℤ) = 0 := by
      simp [fiberCard, zmod_three_facts]
    simp only [Qf, c0, c1, c2]; ring
  have hrest : ∑ g ∈ univ.erase 0, Qf g ≤ (D - 1) * (6 * E) := by
    calc ∑ g ∈ univ.erase 0, Qf g ≤ ∑ _g ∈ (univ : Finset (Module.Dual (ZMod 3) T)).erase 0,
          6 * E := Finset.sum_le_sum fun g hg => hE g (mem_erase.1 hg).1
      _ = (D - 1) * (6 * E) := by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, hcard,
            Nat.cast_sub Fintype.card_pos, ← hD]
          push_cast; ring
  have hsplit := Finset.add_sum_erase (univ : Finset (Module.Dual (ZMod 3) T)) Qf (mem_univ 0)
  rw [htot, hQ0] at hsplit
  have hDP : D * P ≤ s ^ 2 + (D - 1) * E := by linarith
  -- the variance over cosets
  have hvar : ∑ c', (D * a c' - s) ^ 2 = D * (D * P - s ^ 2) := by
    have e : ∀ c', (D * a c' - s) ^ 2 = D ^ 2 * a c' ^ 2 - 2 * D * s * a c' + s ^ 2 := by
      intro c'; ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_a, ← hP, sum_const, card_univ, nsmul_eq_mul, ← hD]
    ring
  have hsingle : (D * a c - s) ^ 2 ≤ ∑ c', (D * a c' - s) ^ 2 :=
    Finset.single_le_sum (f := fun c' => (D * a c' - s) ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ c)
  have hD0 : 0 ≤ D := by positivity
  have : D * (D * P - s ^ 2) ≤ D * ((D - 1) * E) := by
    apply mul_le_mul_of_nonneg_left _ hD0; linarith
  calc (D * a c - s) ^ 2 ≤ D * (D * P - s ^ 2) := hvar ▸ hsingle
    _ ≤ D * ((D - 1) * E) := this
    _ = D * (D - 1) * E := by ring

omit [DecidableEq T] in
/-- A finite `ZMod 3`-space and its dual have the same size. -/
theorem card_dual_eq :
    Fintype.card (Module.Dual (ZMod 3) T) = Fintype.card T := by
  have : Module.Finite (ZMod 3) T := Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := Module.Dual (ZMod 3) T),
    Module.card_eq_pow_finrank (K := ZMod 3) (V := T), Subspace.dual_finrank_eq]

end Erdos142Lean.Meshulam

namespace Erdos142Lean.NormGraph

open Finset Erdos142Lean Meshulam

variable {W Y T : Type*} [AddCommGroup W] [Module (ZMod 3) W] [Fintype W]
  [AddCommGroup Y] [Module (ZMod 3) Y]
  [AddCommGroup T] [Module (ZMod 3) T] [Fintype T] [DecidableEq T]

/-- **Coset bound for flat graphs.** -/
theorem graph_coset_sq_bound (N : W → Y)
    (hflat : ∀ β : Y →ₗ[ZMod 3] ZMod 3, β ≠ 0 → ∀ h : W, h ≠ 0 →
      ∃ ℓ : W →ₗ[ZMod 3] ZMod 3, ℓ ≠ 0 ∧ ∀ x, β (N (x + h)) = β (N x) + ℓ x + β (N h))
    (F : W × Y →ₗ[ZMod 3] T) (hF : Function.Surjective F) (c : T) :
    ((Fintype.card T : ℤ) * #((graph N).filter fun x => F x = c) - #(graph N)) ^ 2 ≤
      Fintype.card T * (Fintype.card T - 1) * #(graph N) := by
  classical
  have : Finite (Module.Dual (ZMod 3) T) := Module.finite_of_finite (ZMod 3)
  let _ : Fintype (Module.Dual (ZMod 3) T) := Fintype.ofFinite _
  refine coset_sq_bound (graph N) F _ (fun g hg => ?_) card_dual_eq c
  refine graph_sum_sq N hflat (g ∘ₗ F) ?_
  intro h0
  apply hg
  ext t
  obtain ⟨v, rfl⟩ := hF t
  simpa using LinearMap.congr_fun h0 v

/-- **Optimality of the Lev increment.** Lev's cap sets `A ⊂ V`, `|V| = 27^k`, `|A| = 9^k`,
satisfy `(|T| |A ∩ F⁻¹ c| - |A|)² ≤ |T| (|T| - 1) |A|` for every surjective linear `F : V → T`
and every `c`. With `|T| = 3^r` this says every coset of a codimension-`r` subspace has density
at most `α (1 + 3^r α)`, `α = 3^{-k}`; e.g. a factor-`3` increment needs `3^r ≥ 2 · 3^k`. -/
theorem lev_coset_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 3) V) (_ : Fintype V)
      (_ : DecidableEq V) (A : Finset V),
      Fintype.card V = 27 ^ k ∧ #A = 9 ^ k ∧ ThreeAPFree (A : Set V) ∧
      ∀ (T : Type) [AddCommGroup T] [Module (ZMod 3) T] [Fintype T] [DecidableEq T]
        (F : V →ₗ[ZMod 3] T), Function.Surjective F → ∀ c : T,
        ((Fintype.card T : ℤ) * #(A.filter fun x => F x = c) - #A) ^ 2 ≤
          Fintype.card T * (Fintype.card T - 1) * #A := by
  classical
  let K := GaloisField 3 (2 * k)
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 3 ^ k * 3 ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 (2 * k) (by omega), ← pow_add]
    ring_nf
  have hY := (relTrace_surjective hK hk).2
  refine ⟨K × fixSub (K := K) k, inferInstance, inferInstance, inferInstance, inferInstance,
    graph (normMap hK), ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_prod, hK, ← Nat.card_eq_fintype_card, hY]
    rw [show (27 : ℕ) = 3 * 3 * 3 by norm_num, mul_pow, mul_pow]
  · rw [card_graph, hK, ← mul_pow]
    norm_num
  · exact graph_threeAPFree _ (normMap_poly hK) (normMap_anis hK)
  · intro T _ _ _ _ F hF c
    convert graph_coset_sq_bound _ (fun β hβ h hh => normMap_flat hK hk β hβ h hh) F hF c

end Erdos142Lean.NormGraph
