/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.ChevalleyQuad

/-!
# Several directions at once: common totally singular subspaces

`t` quadratic forms on a `ZMod 3`-space of dimension `m` have a common totally singular subspace
of every dimension `d` with `2t + (t+1)(d-1) < m` (greedy extension, each step using the
Chevalley–Warning common-zero lemma `exists_common_zero` inside the joint orthogonal).

For an anisotropic quadratic graph `A = {(x, N x)}` and `t` independent functionals `β_i` on `Y`,
the subspace `U × ⋂ ker β_i` (with `U` a common totally singular subspace of the forms
`β_i ∘ N`) has codimension `m - d + t` and the density of `A` on it is `3^t α`.

## Main results

* `Erdos142Lean.Isotropic.exists_common_extend`, `exists_common_totallySingular`
* `Erdos142Lean.NormGraph.graph_increment_multi`, `quadGraph_increment_multi`
-/

namespace Erdos142Lean.Isotropic

open Finset Module

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]

/-- **Joint greedy step.** -/
theorem exists_common_extend {t : ℕ} (Qs : Fin t → QuadraticForm (ZMod 3) W)
    (U : Submodule (ZMod 3) W) (hU : ∀ i, TotallySingular (Qs i) U)
    (hd : 2 * t + (t + 1) * finrank (ZMod 3) U < finrank (ZMod 3) W) :
    ∃ U' : Submodule (ZMod 3) W, (∀ i, TotallySingular (Qs i) U') ∧
      finrank (ZMod 3) U' = finrank (ZMod 3) U + 1 := by
  let Φ : W →ₗ[ZMod 3] (Fin t → (U →ₗ[ZMod 3] ZMod 3)) :=
    LinearMap.pi fun i => ((Qs i).polarBilin).compl₂ U.subtype
  set P := LinearMap.ker Φ with hP
  have hrange : finrank (ZMod 3) (LinearMap.range Φ) ≤ t * finrank (ZMod 3) U := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    exact Subspace.dual_finrank_eq
  have hPdim := LinearMap.finrank_range_add_finrank_ker Φ
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  have hCdim := Submodule.finrank_add_eq_of_isCompl hC
  have hinf := Submodule.finrank_sup_add_finrank_inf_eq P C
  have hsup : finrank (ZMod 3) ↥(P ⊔ C) ≤ finrank (ZMod 3) W := Submodule.finrank_le _
  have hle : t * finrank (ZMod 3) U + finrank (ZMod 3) U ≤ (t + 1) * finrank (ZMod 3) U := by
    ring_nf; omega
  obtain ⟨v', hv'0, hQv'⟩ := exists_common_zero (W := ↥(P ⊓ C))
    (fun i => (Qs i).comp (P ⊓ C).subtype) (by rw [← hP] at *; omega)
  set v : W := (v' : W) with hvdef
  have hv0 : v ≠ 0 := by
    intro h; apply hv'0; exact Subtype.ext h
  have hQv : ∀ i, Qs i v = 0 := fun i => hQv' i
  have hvP : v ∈ P := (Submodule.mem_inf.1 v'.2).1
  have hvC : v ∈ C := (Submodule.mem_inf.1 v'.2).2
  have hvU : v ∉ U := by
    intro hvU
    have : v ∈ U ⊓ C := Submodule.mem_inf.2 ⟨hvU, hvC⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at this
    exact hv0 this
  have horth : ∀ i, ∀ u ∈ U, QuadraticMap.polar (Qs i) u v = 0 := by
    intro i u hu
    have h1 := congrFun (LinearMap.mem_ker.1 hvP) i
    have h2 := LinearMap.congr_fun h1 ⟨u, hu⟩
    rw [QuadraticMap.polar_comm]
    simpa [Φ] using h2
  refine ⟨U ⊔ Submodule.span (ZMod 3) {v}, fun i => ?_, ?_⟩
  · intro w hw
    obtain ⟨u, hu, s, hs, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
    rw [map_add', hU i u hu, QuadraticMap.map_smul, hQv i, QuadraticMap.polar_smul_right,
      horth i u hu]
    simp
  · have h := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 3) {v})
    have hbot : U ⊓ Submodule.span (ZMod 3) {v} = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      obtain ⟨hwU, hwv⟩ := Submodule.mem_inf.1 hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hwv
      rw [Submodule.mem_bot]
      by_contra hc
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      apply hvU
      have := U.smul_mem c⁻¹ hwU
      rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
    rw [hbot, finrank_bot, finrank_span_singleton hv0] at h
    omega

/-- **Common totally singular subspaces.** `t` quadratic forms on a space of dimension `m` vanish
simultaneously on a subspace of dimension `d` whenever `d = 0` or `2t + (t+1)(d-1) < m`. -/
theorem exists_common_totallySingular {t : ℕ} (Qs : Fin t → QuadraticForm (ZMod 3) W) (d : ℕ)
    (hd : d = 0 ∨ 2 * t + (t + 1) * (d - 1) < finrank (ZMod 3) W) :
    ∃ U : Submodule (ZMod 3) W, (∀ i, TotallySingular (Qs i) U) ∧ finrank (ZMod 3) U = d := by
  induction d with
  | zero => exact ⟨⊥, fun i u hu => by rw [Submodule.mem_bot] at hu; simp [hu], by simp⟩
  | succ d ih =>
    have hd' : 2 * t + (t + 1) * d < finrank (ZMod 3) W := by
      rcases hd with h | h
      · omega
      · simpa using h
    obtain ⟨U, hU, hUd⟩ := ih (by
      rcases Nat.eq_zero_or_pos d with h | h
      · exact Or.inl h
      · right
        have : (t + 1) * (d - 1) ≤ (t + 1) * d := Nat.mul_le_mul_left _ (by omega)
        omega)
    obtain ⟨U', hU', hU'd⟩ := exists_common_extend Qs U hU (by rw [hUd]; exact hd')
    exact ⟨U', hU', by omega⟩

end Erdos142Lean.Isotropic

namespace Erdos142Lean.NormGraph

open Finset Module

variable {W Y : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]
  [Fintype W] [AddCommGroup Y] [Module (ZMod 3) Y] [Fintype Y]

open Classical in
/-- **Gain `3^t` from `t` directions.** If `U` is totally singular for all the forms
`x ↦ β_i (N x)` and the `β_i` are independent, then on `U × ⋂ ker β_i` (codimension
`dim W - dim U + t`) the graph of `N` has density `3^t` times its global density. -/
theorem graph_increment_multi (N : W → Y) {t : ℕ} (β : Fin t → (Y →ₗ[ZMod 3] ZMod 3))
    (hsurj : Function.Surjective (LinearMap.pi β)) (Qs : Fin t → QuadraticForm (ZMod 3) W)
    (hQ : ∀ i x, Qs i x = β i (N x)) (U : Submodule (ZMod 3) W)
    (hU : ∀ i, Isotropic.TotallySingular (Qs i) U) :
    ∃ S : Submodule (ZMod 3) (W × Y),
      Nat.card S * 3 ^ (finrank (ZMod 3) W - finrank (ZMod 3) U + t) = Fintype.card (W × Y) ∧
      #((graph N).filter (· ∈ S)) * Fintype.card (W × Y) = 3 ^ t * #(graph N) * Nat.card S := by
  have : FiniteDimensional (ZMod 3) Y := Module.Finite.of_finite
  set K := LinearMap.ker (LinearMap.pi β) with hK
  set m := finrank (ZMod 3) W with hm
  set d := finrank (ZMod 3) U with hd
  have hcardS : Nat.card (U.prod K) = Nat.card U * Nat.card K := by
    rw [← Nat.card_prod]
    exact Nat.card_congr ((Equiv.subtypeEquivRight (fun p => Submodule.mem_prod)).trans
      (Equiv.subtypeProdEquivProd))
  have hU3 : Nat.card U = 3 ^ d := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have hW3 : Fintype.card W = 3 ^ m := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have hker : Nat.card K * 3 ^ t = Fintype.card Y := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi β)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun, ← hK] at h1
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3) (V := K),
      Module.card_eq_pow_finrank (K := ZMod 3) (V := Y), ZMod.card, ← pow_add]
    congr 1; omega
  have hdm : d ≤ m := Submodule.finrank_le U
  have hfilter : #((graph N).filter (· ∈ U.prod K)) = 3 ^ d := by
    rw [← hU3, Nat.card_eq_fintype_card,
      Fintype.card_of_subtype (univ.filter fun x => x ∈ U) (fun x => by simp),
      card_filter_graph]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, Submodule.mem_prod]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [hK, LinearMap.mem_ker]
    funext i
    rw [LinearMap.pi_apply, ← hQ, hU i x h]
    rfl
  have hpow : 3 ^ d * 3 ^ (m - d + t) = 3 ^ m * 3 ^ t := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  refine ⟨U.prod K, ?_, ?_⟩
  · rw [Fintype.card_prod, hcardS, hU3, hW3, ← hker]
    calc 3 ^ d * Nat.card K * 3 ^ (m - d + t)
        = (3 ^ d * 3 ^ (m - d + t)) * Nat.card K := by ring
      _ = _ := by rw [hpow]; ring
  · rw [hfilter, card_graph, Fintype.card_prod, hcardS, hU3, hW3, ← hker]
    ring

open Classical in
/-- **Several-forms E‴ for anisotropic quadratic graphs.** For `t ≤ dim Y` and any `d` with
`d = 0` or `2t + (t+1)(d-1) < dim W`, the graph of an anisotropic quadratic map `N : W → Y`
has density exactly `3^t` times its global density on a subspace of codimension
`dim W - d + t`. -/
theorem quadGraph_increment_multi (N : W → Y)
    (hQ : ∀ β : Y →ₗ[ZMod 3] ZMod 3, ∃ Q : QuadraticForm (ZMod 3) W, ∀ x, Q x = β (N x))
    {t : ℕ} (ht : t ≤ finrank (ZMod 3) Y) (d : ℕ)
    (hd : d = 0 ∨ 2 * t + (t + 1) * (d - 1) < finrank (ZMod 3) W) :
    ∃ S : Submodule (ZMod 3) (W × Y),
      Nat.card S * 3 ^ (finrank (ZMod 3) W - d + t) = Fintype.card (W × Y) ∧
      #((graph N).filter (· ∈ S)) * Fintype.card (W × Y) = 3 ^ t * #(graph N) * Nat.card S := by
  have : FiniteDimensional (ZMod 3) Y := Module.Finite.of_finite
  let c : Basis (Fin (finrank (ZMod 3) Y)) (ZMod 3) Y := Module.finBasis (ZMod 3) Y
  let β : Fin t → (Y →ₗ[ZMod 3] ZMod 3) := fun i => c.coord (Fin.castLE ht i)
  have hsurj : Function.Surjective (LinearMap.pi β) := by
    intro a
    refine ⟨∑ i, a i • c (Fin.castLE ht i), ?_⟩
    funext j
    simp only [LinearMap.pi_apply, map_sum, map_smul, β, Basis.coord_apply, Basis.repr_self,
      smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Finsupp.single_apply, if_neg (fun h => hij (Fin.castLE_injective ht h))]
      simp
    · simp
  choose Qs hQs using fun i => hQ (β i)
  obtain ⟨U, hU, hUd⟩ := Isotropic.exists_common_totallySingular Qs d hd
  obtain ⟨S, h1, h2⟩ := graph_increment_multi N β hsurj Qs hQs U hU
  rw [hUd] at h1
  exact ⟨S, h1, by convert h2⟩

end Erdos142Lean.NormGraph
