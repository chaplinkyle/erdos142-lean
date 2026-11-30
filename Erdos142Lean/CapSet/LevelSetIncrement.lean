/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.BiasIsotropic

/-!
# Correlation with a quadric level set gives a density increment

Let `Q` be a quadratic form on a finite `ZMod 3`-space `W` and `U` a totally singular subspace.
On each coset `x₀ + U`, `Q(x₀ + u) = Q(x₀) + polar(x₀, u)` is affine in `u`; so every level set
`{Q = t}` is a union of affine subspaces whose direction `U ∩ ker polar(x₀, ·)` has codimension
at most `codim U + 1`. Hence (`levelSet_increment`): if a set `A` has relative density `δ` on
`{Q = t}`, then `A` has density at least `δ` on some affine subspace of codimension at most
`codim U + 1` (contained in `{Q = t}`).

With `exists_totallySingular_of_bias`, a biased form has `U` of codimension `O(log(1/bias))`.
This is the "combine" half of a quadratic inverse step for general sets: correlation with a
quadric level set of controlled rank gives an E‴-type increment. The other half (a deficient set
correlates with such a quadric) is open in general.
-/

namespace Erdos142Lean.Isotropic

open Finset Module

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]
  [Fintype W]
variable (Q : QuadraticForm (ZMod 3) W)

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
lemma card_filter_sub_mem (p : W) (S : Submodule (ZMod 3) W) :
    #(univ.filter fun x => x - p ∈ S) = Nat.card S := by
  rw [← card_filter_mem S]
  refine card_bij (fun x _ => x - p) (fun x hx => by simpa using hx) ?_ ?_
  · intro a _ b _ h; simpa using h
  · intro u hu; exact ⟨u + p, by simpa using hu, by simp⟩

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
lemma card_filter_rsub_mem (v : W) (S : Submodule (ZMod 3) W) :
    #(univ.filter fun x => v - x ∈ S) = Nat.card S := by
  rw [← card_filter_mem S]
  refine card_bij (fun x _ => v - x) (fun x hx => by simpa using hx) ?_ ?_
  · intro a _ b _ h; simpa using h
  · intro u hu; exact ⟨v - u, by simpa using hu, by simp⟩

omit [Fintype W] in
lemma finrank_le_inf_ker_add_one (U : Submodule (ZMod 3) W) (ℓ : W →ₗ[ZMod 3] ZMod 3) :
    finrank (ZMod 3) U ≤ finrank (ZMod 3) ↥(U ⊓ LinearMap.ker ℓ) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker ℓ
  have h3 : finrank (ZMod 3) (LinearMap.range ℓ) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  have h4 : finrank (ZMod 3) ↥(U ⊔ LinearMap.ker ℓ) ≤ finrank (ZMod 3) W := Submodule.finrank_le _
  omega

open Classical in
/-- **Level-set increment.** If `U` is totally singular for `Q`, then for every `A` and level `t`
(with `{Q = t}` non-empty) there is an affine subspace `p + S`, contained in `{Q = t}`, with
`|U| ≤ 3 |S|` and relative density of `A` at least that of `A` in `{Q = t}`. -/
theorem levelSet_increment (U : Submodule (ZMod 3) W) (hU : TotallySingular Q U)
    (A : Finset W) (t : ZMod 3) (hz : 0 < #(univ.filter fun v => Q v = t)) :
    ∃ (p : W) (S : Submodule (ZMod 3) W), Nat.card U ≤ 3 * Nat.card S ∧
      (∀ v, v - p ∈ S → Q v = t) ∧
      #(A.filter fun v => Q v = t) * Nat.card S ≤
        #(A.filter fun v => v - p ∈ S) * #(univ.filter fun v => Q v = t) := by
  set z := #(univ.filter fun v => Q v = t) with hzdef
  set c := #(A.filter fun v => Q v = t) with hcdef
  let P : W → Finset W := fun x₀ => univ.filter fun v => v - x₀ ∈ U ∧ Q v = t
  have hsumA : ∑ x₀, #(A.filter fun v => v - x₀ ∈ U ∧ Q v = t) = c * Nat.card U := by
    have : ∀ x₀, #(A.filter fun v => v - x₀ ∈ U ∧ Q v = t) =
        ∑ v ∈ A, if v - x₀ ∈ U ∧ Q v = t then 1 else 0 := fun x₀ => by
      rw [Finset.sum_boole]; simp
    simp_rw [this]
    rw [Finset.sum_comm]
    rw [hcdef, card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : Q v = t
    · simp only [hv, and_true, if_true, one_mul]
      rw [Finset.sum_boole]; simpa using card_filter_rsub_mem v U
    · simp [hv]
  have hsumP : ∑ x₀, #(P x₀) = z * Nat.card U := by
    have h := (show ∑ x₀, #((univ : Finset W).filter fun v => v - x₀ ∈ U ∧ Q v = t) =
        #((univ : Finset W).filter fun v => Q v = t) * Nat.card U by
      have : ∀ x₀, #((univ : Finset W).filter fun v => v - x₀ ∈ U ∧ Q v = t) =
          ∑ v, if v - x₀ ∈ U ∧ Q v = t then 1 else 0 := fun x₀ => by
        rw [Finset.sum_boole]; simp
      simp_rw [this]
      rw [Finset.sum_comm, card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : Q v = t
      · simp only [hv, and_true, if_true, one_mul]
        rw [Finset.sum_boole]; simpa using card_filter_rsub_mem v U
      · simp [hv])
    exact h
  -- mediant: some piece is at least as dense as the level set
  obtain ⟨x₀, hPpos, hratio⟩ : ∃ x₀, 0 < #(P x₀) ∧
      c * #(P x₀) ≤ #(A.filter fun v => v - x₀ ∈ U ∧ Q v = t) * z := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ : ∃ w, Q w = t := by
      obtain ⟨w, hw⟩ := card_pos.1 hz; exact ⟨w, (mem_filter.1 hw).2⟩
    have hPw : 0 < #(P w) := card_pos.2 ⟨w, by simp [P, hw]⟩
    have hlt : ∑ x₀, #(A.filter fun v => v - x₀ ∈ U ∧ Q v = t) * z < ∑ x₀, c * #(P x₀) := by
      refine Finset.sum_lt_sum (fun x₀ _ => ?_) ⟨w, mem_univ _, hcon w hPw⟩
      rcases Nat.eq_zero_or_pos (#(P x₀)) with h0 | hpos
      · have : #(A.filter fun v => v - x₀ ∈ U ∧ Q v = t) = 0 := by
          rw [card_eq_zero] at h0 ⊢
          ext v; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ h1 h2
          have : v ∈ P x₀ := by simp [P, h1, h2]
          rw [h0] at this; simp at this
        simp [this]
      · exact (hcon x₀ hpos).le
    rw [← Finset.sum_mul, hsumA, ← Finset.mul_sum, hsumP] at hlt
    have : c * Nat.card U * z = c * (z * Nat.card U) := by ring
    omega
  -- the piece is an affine subspace
  obtain ⟨p, hp⟩ := card_pos.1 hPpos
  simp only [P, mem_filter, mem_univ, true_and] at hp
  set S := U ⊓ LinearMap.ker (Q.polarBilin x₀) with hS
  have hQx : ∀ u ∈ U, Q (x₀ + u) = Q x₀ + QuadraticMap.polar Q x₀ u := by
    intro u hu; rw [map_add', hU u hu, add_zero]
  have hmem : ∀ v, (v - x₀ ∈ U ∧ Q v = t) ↔ v - p ∈ S := by
    intro v
    have hpU := hp.1
    have hQp : Q p = t := hp.2
    have e1 : v - x₀ ∈ U ↔ v - p ∈ U := by
      constructor
      · intro h; have := U.sub_mem h hpU; simpa using this
      · intro h; have := U.add_mem h hpU; simpa using this
    rw [hS, Submodule.mem_inf, LinearMap.mem_ker, QuadraticMap.polarBilin_apply_apply, ← e1]
    refine and_congr_right fun hv => ?_
    have hv' : Q v = Q x₀ + QuadraticMap.polar Q x₀ (v - x₀) := by
      have := hQx _ hv; rwa [add_sub_cancel] at this
    have hp' : Q p = Q x₀ + QuadraticMap.polar Q x₀ (p - x₀) := by
      have := hQx _ hpU; rwa [add_sub_cancel] at this
    have hlin : QuadraticMap.polar Q x₀ (v - p) =
        QuadraticMap.polar Q x₀ (v - x₀) - QuadraticMap.polar Q x₀ (p - x₀) := by
      rw [← QuadraticMap.polar_sub_right]; congr 1; abel
    rw [hlin, hv']
    constructor
    · intro h; rw [← hQp, hp'] at h; linear_combination h
    · intro h; rw [← hQp, hp']; linear_combination h
  have hPS : P x₀ = univ.filter fun v => v - p ∈ S := by
    ext v; simp only [P, mem_filter, mem_univ, true_and]; exact hmem v
  have hAS : (A.filter fun v => v - x₀ ∈ U ∧ Q v = t) = A.filter fun v => v - p ∈ S := by
    ext v; simp only [mem_filter]; rw [hmem v]
  refine ⟨p, S, ?_, fun v hv => ((hmem v).2 hv).2, ?_⟩
  · rw [card_submodule, card_submodule]
    have := finrank_le_inf_ker_add_one U (Q.polarBilin x₀)
    rw [← hS] at this
    calc 3 ^ finrank (ZMod 3) U ≤ 3 ^ (finrank (ZMod 3) S + 1) :=
          Nat.pow_le_pow_right (by norm_num) this
      _ = 3 * 3 ^ finrank (ZMod 3) S := by rw [pow_succ, mul_comm]
  · rw [hPS, card_filter_sub_mem] at hratio
    rw [← hAS]
    linarith [hratio]

open Classical in
/-- **Level-set increment for quadratic polynomials.** Same as `levelSet_increment`, for the
level sets of `P = Q + λ` with `λ` linear (still affine on cosets of `U`). If `U` is totally
singular for `Q`, then for every `A` and level `t` (with `{P = t}` non-empty) there is an
affine subspace `p + S`, contained in `{P = t}`, with `|U| ≤ 3 |S|` and relative density of `A`
at least that of `A` in `{P = t}`. -/
theorem levelSet_increment_poly (lam : W →ₗ[ZMod 3] ZMod 3) (U : Submodule (ZMod 3) W)
    (hU : TotallySingular Q U)
    (A : Finset W) (t : ZMod 3) (hz : 0 < #(univ.filter fun v => Q v + lam v = t)) :
    ∃ (p : W) (S : Submodule (ZMod 3) W), Nat.card U ≤ 3 * Nat.card S ∧
      (∀ v, v - p ∈ S → Q v + lam v = t) ∧
      #(A.filter fun v => Q v + lam v = t) * Nat.card S ≤
        #(A.filter fun v => v - p ∈ S) * #(univ.filter fun v => Q v + lam v = t) := by
  set z := #(univ.filter fun v => Q v + lam v = t) with hzdef
  set c := #(A.filter fun v => Q v + lam v = t) with hcdef
  let P : W → Finset W := fun x₀ => univ.filter fun v => v - x₀ ∈ U ∧ Q v + lam v = t
  have hsumA : ∑ x₀, #(A.filter fun v => v - x₀ ∈ U ∧ Q v + lam v = t) = c * Nat.card U := by
    have : ∀ x₀, #(A.filter fun v => v - x₀ ∈ U ∧ Q v + lam v = t) =
        ∑ v ∈ A, if v - x₀ ∈ U ∧ Q v + lam v = t then 1 else 0 := fun x₀ => by
      rw [Finset.sum_boole]; simp
    simp_rw [this]
    rw [Finset.sum_comm]
    rw [hcdef, card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : Q v + lam v = t
    · simp only [hv, and_true, if_true, one_mul]
      rw [Finset.sum_boole]; simpa using card_filter_rsub_mem v U
    · simp [hv]
  have hsumP : ∑ x₀, #(P x₀) = z * Nat.card U := by
    have h := (show ∑ x₀, #((univ : Finset W).filter fun v => v - x₀ ∈ U ∧ Q v + lam v = t) =
        #((univ : Finset W).filter fun v => Q v + lam v = t) * Nat.card U by
      have : ∀ x₀, #((univ : Finset W).filter fun v => v - x₀ ∈ U ∧ Q v + lam v = t) =
          ∑ v, if v - x₀ ∈ U ∧ Q v + lam v = t then 1 else 0 := fun x₀ => by
        rw [Finset.sum_boole]; simp
      simp_rw [this]
      rw [Finset.sum_comm, card_eq_sum_ones, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : Q v + lam v = t
      · simp only [hv, and_true, if_true, one_mul]
        rw [Finset.sum_boole]; simpa using card_filter_rsub_mem v U
      · simp [hv])
    exact h
  -- mediant: some piece is at least as dense as the level set
  obtain ⟨x₀, hPpos, hratio⟩ : ∃ x₀, 0 < #(P x₀) ∧
      c * #(P x₀) ≤ #(A.filter fun v => v - x₀ ∈ U ∧ Q v + lam v = t) * z := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w, hw⟩ : ∃ w, Q w + lam w = t := by
      obtain ⟨w, hw⟩ := card_pos.1 hz; exact ⟨w, (mem_filter.1 hw).2⟩
    have hPw : 0 < #(P w) := card_pos.2 ⟨w, by simp [P, hw]⟩
    have hlt : ∑ x₀, #(A.filter fun v => v - x₀ ∈ U ∧ Q v + lam v = t) * z < ∑ x₀, c * #(P x₀) := by
      refine Finset.sum_lt_sum (fun x₀ _ => ?_) ⟨w, mem_univ _, hcon w hPw⟩
      rcases Nat.eq_zero_or_pos (#(P x₀)) with h0 | hpos
      · have : #(A.filter fun v => v - x₀ ∈ U ∧ Q v + lam v = t) = 0 := by
          rw [card_eq_zero] at h0 ⊢
          ext v; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ h1 h2
          have : v ∈ P x₀ := by simp [P, h1, h2]
          rw [h0] at this; simp at this
        simp [this]
      · exact (hcon x₀ hpos).le
    rw [← Finset.sum_mul, hsumA, ← Finset.mul_sum, hsumP] at hlt
    have : c * Nat.card U * z = c * (z * Nat.card U) := by ring
    omega
  -- the piece is an affine subspace
  obtain ⟨p, hp⟩ := card_pos.1 hPpos
  simp only [P, mem_filter, mem_univ, true_and] at hp
  set S := U ⊓ LinearMap.ker ((Q.polarBilin x₀ + lam)) with hS
  have hQx : ∀ u ∈ U, Q (x₀ + u) = Q x₀ + QuadraticMap.polar Q x₀ u := by
    intro u hu; rw [map_add', hU u hu, add_zero]
  have hmem : ∀ v, (v - x₀ ∈ U ∧ Q v + lam v = t) ↔ v - p ∈ S := by
    intro v
    have hpU := hp.1
    have hQp : Q p + lam p = t := hp.2
    have e1 : v - x₀ ∈ U ↔ v - p ∈ U := by
      constructor
      · intro h; have := U.sub_mem h hpU; simpa using this
      · intro h; have := U.add_mem h hpU; simpa using this
    rw [hS, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply,
      QuadraticMap.polarBilin_apply_apply, ← e1]
    refine and_congr_right fun hv => ?_
    have hv' : Q v = Q x₀ + QuadraticMap.polar Q x₀ (v - x₀) := by
      have := hQx _ hv; rwa [add_sub_cancel] at this
    have hp' : Q p = Q x₀ + QuadraticMap.polar Q x₀ (p - x₀) := by
      have := hQx _ hpU; rwa [add_sub_cancel] at this
    have hlin : QuadraticMap.polar Q x₀ (v - p) =
        QuadraticMap.polar Q x₀ (v - x₀) - QuadraticMap.polar Q x₀ (p - x₀) := by
      rw [← QuadraticMap.polar_sub_right]; congr 1; abel
    have hlam : lam (v - p) = lam v - lam p := map_sub lam v p
    rw [hlin, hlam, hv']
    constructor
    · intro h; rw [← hQp, hp'] at h; linear_combination h
    · intro h; rw [← hQp, hp']; linear_combination h
  have hPS : P x₀ = univ.filter fun v => v - p ∈ S := by
    ext v; simp only [P, mem_filter, mem_univ, true_and]; exact hmem v
  have hAS : (A.filter fun v => v - x₀ ∈ U ∧ Q v + lam v = t) = A.filter fun v => v - p ∈ S := by
    ext v; simp only [mem_filter]; rw [hmem v]
  refine ⟨p, S, ?_, fun v hv => ((hmem v).2 hv).2, ?_⟩
  · rw [card_submodule, card_submodule]
    have := finrank_le_inf_ker_add_one U ((Q.polarBilin x₀ + lam))
    rw [← hS] at this
    calc 3 ^ finrank (ZMod 3) U ≤ 3 ^ (finrank (ZMod 3) S + 1) :=
          Nat.pow_le_pow_right (by norm_num) this
      _ = 3 * 3 ^ finrank (ZMod 3) S := by rw [pow_succ, mul_comm]
  · rw [hPS, card_filter_sub_mem] at hratio
    rw [← hAS]
    linarith [hratio]

open Classical in
/-- **Biased quadric ⇒ increment.** For any quadratic form `Q`, set `A` and level `t`, there is an
affine subspace `p + S ⊆ {Q = t}` with `|3 · #{Q = 0} - |W|| ≤ 54 |S|` on which `A` is at least as
dense as on `{Q = t}`. So if `Q`'s zero count is biased by `ε |W|`, the codimension is at most
`log₃ (54/ε)`. -/
theorem biasedQuadric_increment (A : Finset W) (t : ZMod 3)
    (hz : 0 < #(univ.filter fun v => Q v = t)) :
    ∃ (p : W) (S : Submodule (ZMod 3) W),
      |3 * (#(univ.filter fun x => Q x = 0) : ℤ) - Fintype.card W| ≤ 54 * Nat.card S ∧
      (∀ v, v - p ∈ S → Q v = t) ∧
      #(A.filter fun v => Q v = t) * Nat.card S ≤
        #(A.filter fun v => v - p ∈ S) * #(univ.filter fun v => Q v = t) := by
  obtain ⟨U, hU, hb⟩ := exists_totallySingular_of_bias Q
  obtain ⟨p, S, hUS, hsub, hdens⟩ := levelSet_increment Q U hU A t hz
  refine ⟨p, S, ?_, hsub, hdens⟩
  have : (Nat.card U : ℤ) ≤ 3 * Nat.card S := by exact_mod_cast hUS
  linarith

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
/-- **Biased quadratic polynomial ⇒ increment.** As `biasedQuadric_increment`, for the level sets
of `Q + λ` with `λ` linear; the bias condition is still on the homogeneous part `Q`. -/
theorem biasedPoly_increment (lam : W →ₗ[ZMod 3] ZMod 3) (A : Finset W) (t : ZMod 3)
    (hz : 0 < #(univ.filter fun v => Q v + lam v = t)) :
    ∃ (p : W) (S : Submodule (ZMod 3) W),
      |3 * (#(univ.filter fun x => Q x = 0) : ℤ) - Fintype.card W| ≤ 54 * Nat.card S ∧
      (∀ v, v - p ∈ S → Q v + lam v = t) ∧
      #(A.filter fun v => Q v + lam v = t) * Nat.card S ≤
        #(A.filter fun v => v - p ∈ S) * #(univ.filter fun v => Q v + lam v = t) := by
  obtain ⟨U, hU, hb⟩ := exists_totallySingular_of_bias Q
  obtain ⟨p, S, hUS, hsub, hdens⟩ := levelSet_increment_poly Q lam U hU A t hz
  refine ⟨p, S, ?_, hsub, hdens⟩
  have : (Nat.card U : ℤ) ≤ 3 * Nat.card S := by exact_mod_cast hUS
  linarith

section Noisy

variable {Y : Type*} [AddCommGroup Y] [Module (ZMod 3) Y] [FiniteDimensional (ZMod 3) Y]
  [Fintype Y]

open Classical in
/-- **Noisy graphs.** Let `β : Y → 𝔽₃` be linear and `Qβ` a quadratic form on `W` (for a
quadratic map `N`, `Qβ = β ∘ N`, so the graph of `N` lies in `Z = {(x, y) : β y = Qβ x}`).
For any `A ⊆ W × Y` (e.g. a graph with noise, or a dense part of one) and any `U` totally singular
for `Qβ`, there is an affine subspace `p + S ⊆ Z` with `|U| · |Y| ≤ 3 |S|` on which `A` is at least
as dense as on `Z`. -/
theorem noisyGraph_increment (Qb : QuadraticForm (ZMod 3) W) (β : Y →ₗ[ZMod 3] ZMod 3)
    (U : Submodule (ZMod 3) W) (hU : TotallySingular Qb U) (A : Finset (W × Y))
    (hz : 0 < #(univ.filter fun v : W × Y => β v.2 = Qb v.1)) :
    ∃ (p : W × Y) (S : Submodule (ZMod 3) (W × Y)), Nat.card U * Fintype.card Y ≤ 3 * Nat.card S ∧
      (∀ v, v - p ∈ S → β v.2 = Qb v.1) ∧
      #(A.filter fun v => β v.2 = Qb v.1) * Nat.card S ≤
        #(A.filter fun v => v - p ∈ S) * #(univ.filter fun v : W × Y => β v.2 = Qb v.1) := by
  set Q' : QuadraticForm (ZMod 3) (W × Y) := -(Qb.comp (LinearMap.fst (ZMod 3) W Y))
  set lam : (W × Y) →ₗ[ZMod 3] ZMod 3 := β ∘ₗ LinearMap.snd (ZMod 3) W Y
  have hiff : ∀ v : W × Y, Q' v + lam v = 0 ↔ β v.2 = Qb v.1 := fun v => by
    have h1 : Q' v = -Qb v.1 := rfl
    have h2 : lam v = β v.2 := rfl
    rw [h1, h2, neg_add_eq_zero, eq_comm]
  have hfilt : ∀ B : Finset (W × Y), (B.filter fun v => Q' v + lam v = 0) =
      B.filter fun v => β v.2 = Qb v.1 := fun B => by
    ext v; simp only [mem_filter, hiff]
  set U' : Submodule (ZMod 3) (W × Y) := U.prod ⊤
  have hU' : TotallySingular Q' U' := by
    intro u hu
    simp only [U', Submodule.mem_prod] at hu
    simp [Q', hU _ hu.1]
  have hz' : 0 < #(univ.filter fun v => Q' v + lam v = 0) := by rwa [hfilt]
  obtain ⟨p, S, hUS, hsub, hdens⟩ := levelSet_increment_poly Q' lam U' hU' A 0 hz'
  refine ⟨p, S, ?_, fun v hv => (hiff v).1 (hsub v hv), ?_⟩
  · have hc : Nat.card U' = Nat.card U * Fintype.card Y := by
      let e : U' ≃ U × Y :=
        { toFun := fun x => (⟨x.1.1, (Submodule.mem_prod.1 x.2).1⟩, x.1.2)
          invFun := fun x => ⟨(x.1.1, x.2), Submodule.mem_prod.2 ⟨x.1.2, trivial⟩⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl }
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Y)]
    rw [← hc]; exact hUS
  · rw [← hfilt, ← hfilt univ]; exact hdens

end Noisy

end Erdos142Lean.Isotropic
