/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.DeficientGraph

/-!
# Joint bias lemma: `t` biased forms share a large totally singular subspace

* `Isotropic.two_mul_finrank_le_radical`: if `Q` vanishes on `U`, the radical
  `ker (polar Q)` has dimension `≥ 2 dim U - dim W` (the polar form has a `dim U × dim U` zero
  block, so its rank is `≤ 2 codim U`). The radical is totally singular.
* `Isotropic.exists_common_totallySingular_of_bias`: forms `Q₁, …, Q_t` whose zero counts are
  biased, `|3 z_i - |W|| = b_i`, share a totally singular subspace of codimension
  `≤ ∑ 2 c_i`, where `3^{c_i} b_i ≤ 18 |W|` (each `c_i` from the single bias lemma).
* `NormGraph.jointBias_increment`: for a quadratic map `N` and independent `β₁, …, β_t` with
  biased `β_i ∘ N`, the graph has density exactly `3^t α` on a subspace of codimension
  `≤ ∑ 2 c_i + t`.
-/

namespace Erdos142Lean.Isotropic

open Finset Module

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]

omit [FiniteDimensional (ZMod 3) W] in
/-- The radical of a quadratic form over `ZMod 3` is totally singular. -/
lemma radical_totallySingular (Q : QuadraticForm (ZMod 3) W) :
    TotallySingular Q (LinearMap.ker Q.polarBilin) := by
  intro r hr
  rw [LinearMap.mem_ker] at hr
  have h := LinearMap.congr_fun hr r
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, LinearMap.zero_apply,
    nsmul_eq_mul] at h
  have : ∀ a : ZMod 3, (2 : ℕ) * a = 0 → a = 0 := by decide
  exact this _ (by exact_mod_cast h)

/-- **Totally singular subspaces force a large radical.** -/
theorem two_mul_finrank_le_radical (Q : QuadraticForm (ZMod 3) W) (U : Submodule (ZMod 3) W)
    (hU : TotallySingular Q U) :
    2 * finrank (ZMod 3) U ≤
      finrank (ZMod 3) W + finrank (ZMod 3) (LinearMap.ker Q.polarBilin) := by
  let φ : U →ₗ[ZMod 3] Module.Dual (ZMod 3) W := Q.polarBilin ∘ₗ U.subtype
  have hrange : LinearMap.range φ ≤ U.dualAnnihilator := by
    rintro f ⟨u, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    change QuadraticMap.polar Q u w = 0
    simp only [QuadraticMap.polar, hU _ (U.add_mem u.2 hw), hU _ u.2, hU _ hw, sub_zero]
  have h1 := Submodule.finrank_mono hrange
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  have hmap : (LinearMap.ker φ).map U.subtype ≤ LinearMap.ker Q.polarBilin := by
    rintro x ⟨u, hu, rfl⟩
    exact hu
  have h4 := Submodule.finrank_mono hmap
  have h5 : finrank (ZMod 3) ((LinearMap.ker φ).map U.subtype) =
      finrank (ZMod 3) (LinearMap.ker φ) :=
    (Submodule.equivMapOfInjective _ U.injective_subtype _).finrank_eq.symm
  omega

omit [FiniteDimensional (ZMod 3) W] in
lemma finrank_add_le_finrank_inf_add [FiniteDimensional (ZMod 3) W]
    (A B : Submodule (ZMod 3) W) :
    finrank (ZMod 3) A + finrank (ZMod 3) B ≤ finrank (ZMod 3) ↥(A ⊓ B) + finrank (ZMod 3) W := by
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  have := Submodule.finrank_le (A ⊔ B)
  omega

/-- **Common totally singular subspace.** For any `U₀` and forms `Qs i` vanishing on `Us i`,
`R = U₀ ⊓ ⨅ i ∈ s, rad (Qs i)` satisfies `codim R ≤ codim U₀ + ∑_{i ∈ s} 2 codim (Us i)`. -/
theorem finrank_common_radical {t : ℕ} (Qs : Fin t → QuadraticForm (ZMod 3) W)
    (Us : Fin t → Submodule (ZMod 3) W) (hUs : ∀ i, TotallySingular (Qs i) (Us i))
    (U₀ : Submodule (ZMod 3) W) (s : Finset (Fin t)) :
    finrank (ZMod 3) U₀ + ∑ i ∈ s, 2 * finrank (ZMod 3) (Us i) ≤
      finrank (ZMod 3) ↥(U₀ ⊓ ⨅ i ∈ s, LinearMap.ker (Qs i).polarBilin) +
        2 * s.card * finrank (ZMod 3) W := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⨅ i ∈ (∅ : Finset (Fin t)), LinearMap.ker (Qs i).polarBilin) = ⊤ by simp,
      inf_top_eq]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Finset.iInf_insert]
    have hrad := two_mul_finrank_le_radical (Qs a) (Us a) (hUs a)
    have hinf := finrank_add_le_finrank_inf_add
      (U₀ ⊓ ⨅ i ∈ s, LinearMap.ker (Qs i).polarBilin) (LinearMap.ker (Qs a).polarBilin)
    have heq : U₀ ⊓ (LinearMap.ker (Qs a).polarBilin ⊓ ⨅ i ∈ s, LinearMap.ker (Qs i).polarBilin) =
        U₀ ⊓ (⨅ i ∈ s, LinearMap.ker (Qs i).polarBilin) ⊓ LinearMap.ker (Qs a).polarBilin := by
      rw [inf_comm (LinearMap.ker (Qs a).polarBilin), inf_assoc]
    rw [heq]
    nlinarith

open Classical in
/-- **Joint bias lemma.** -/
theorem exists_common_totallySingular_of_bias [Fintype W] {t : ℕ}
    (Qs : Fin t → QuadraticForm (ZMod 3) W) :
    ∃ (c : Fin t → ℕ) (U : Submodule (ZMod 3) W),
      (∀ i, |3 * (#(univ.filter fun x => Qs i x = 0) : ℤ) - Fintype.card W| * 3 ^ c i ≤
        18 * Fintype.card W) ∧
      (∀ i, TotallySingular (Qs i) U) ∧
      finrank (ZMod 3) W ≤ finrank (ZMod 3) U + ∑ i, 2 * c i := by
  choose Us hUs hb using fun i => exists_totallySingular_of_bias (Qs i)
  refine ⟨fun i => finrank (ZMod 3) W - finrank (ZMod 3) (Us i),
    ⊤ ⊓ ⨅ i ∈ (univ : Finset (Fin t)), LinearMap.ker (Qs i).polarBilin, ?_, ?_, ?_⟩
  · intro i
    have hle : finrank (ZMod 3) (Us i) ≤ finrank (ZMod 3) W := Submodule.finrank_le _
    have hW : (Fintype.card W : ℤ) =
        3 ^ finrank (ZMod 3) (Us i) * 3 ^ (finrank (ZMod 3) W - finrank (ZMod 3) (Us i)) := by
      rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card, ← pow_add]
      push_cast; congr 1; omega
    have hU : (Nat.card (Us i) : ℤ) = 3 ^ finrank (ZMod 3) (Us i) := by
      rw [card_submodule]; push_cast; rfl
    have h0 : (0 : ℤ) ≤ 3 ^ (finrank (ZMod 3) W - finrank (ZMod 3) (Us i)) := by positivity
    beta_reduce
    calc _ ≤ 18 * (Nat.card (Us i) : ℤ) * 3 ^ (finrank (ZMod 3) W - finrank (ZMod 3) (Us i)) :=
          mul_le_mul_of_nonneg_right (by linarith [hb i]) h0
      _ = _ := by rw [hW, hU]; ring
  · intro i u hu
    have : u ∈ LinearMap.ker (Qs i).polarBilin :=
      (Submodule.mem_inf.1 hu).2 |> fun h => (Submodule.mem_iInf _).1 h i |>
        fun h => (Submodule.mem_iInf _).1 h (mem_univ i)
    exact radical_totallySingular (Qs i) u this
  · beta_reduce
    have h := finrank_common_radical Qs Us hUs ⊤ univ
    rw [finrank_top, card_univ, Fintype.card_fin] at h
    have hle : ∀ i, finrank (ZMod 3) (Us i) ≤ finrank (ZMod 3) W := fun i =>
      Submodule.finrank_le _
    have hsum : ∑ i, 2 * (finrank (ZMod 3) W - finrank (ZMod 3) (Us i)) +
        ∑ i : Fin t, 2 * finrank (ZMod 3) (Us i) = 2 * t * finrank (ZMod 3) W := by
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl (g := fun _ => 2 * finrank (ZMod 3) W) (fun i _ => by
        have := hle i; omega), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    omega

end Erdos142Lean.Isotropic

namespace Erdos142Lean.NormGraph

open Finset Module

variable {W Y : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]
  [Fintype W] [AddCommGroup Y] [Module (ZMod 3) Y] [Fintype Y]

open Classical in
/-- **Gain `3^t` from `t` biased directions.** -/
theorem jointBias_increment (N : W → Y) {t : ℕ} (β : Fin t → (Y →ₗ[ZMod 3] ZMod 3))
    (hsurj : Function.Surjective (LinearMap.pi β)) (Qs : Fin t → QuadraticForm (ZMod 3) W)
    (hQ : ∀ i x, Qs i x = β i (N x)) :
    ∃ c : Fin t → ℕ,
      (∀ i, |3 * (#(univ.filter fun x => β i (N x) = 0) : ℤ) - Fintype.card W| * 3 ^ c i ≤
        18 * Fintype.card W) ∧
      ∃ S : Submodule (ZMod 3) (W × Y),
        Fintype.card (W × Y) ≤ Nat.card S * 3 ^ (∑ i, 2 * c i + t) ∧
        #((graph N).filter (· ∈ S)) * Fintype.card (W × Y) = 3 ^ t * #(graph N) * Nat.card S := by
  obtain ⟨c, U, hb, hU, hdim⟩ := Isotropic.exists_common_totallySingular_of_bias Qs
  refine ⟨c, fun i => ?_, ?_⟩
  · have : (#(univ.filter fun x => Qs i x = 0) : ℤ) = #(univ.filter fun x => β i (N x) = 0) := by
      congr 2; ext x; simp [hQ]
    rw [← this]; exact hb i
  obtain ⟨S, hS, hinc⟩ := graph_increment_multi N β hsurj Qs hQ U hU
  refine ⟨S, ?_, hinc⟩
  rw [← hS]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

end Erdos142Lean.NormGraph
