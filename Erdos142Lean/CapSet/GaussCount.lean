/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.JointBias
import Erdos142Lean.CapSet.LevelSetIncrement

/-!
# Level-set counts of a quadratic form: an exact second-moment identity

For a quadratic form `Q` on a finite `ZMod 3`-space `W` with radical `R = ker (polar Q)` and
level counts `z_t = #{Q = t}`:

`∑_t (3 z_t - |W|)² = 6 |W| |R|`   (`sum_sq_levels`).

This is the character-free form of `|∑_x ω^{Q x}|² = |W| |R|` (the Gauss-sum modulus). The proof
counts pairs `(x, x + h)` with `Q (x + h) = Q x`: for `h ∉ R` the condition is one non-trivial
linear equation in `x`, and for `h ∈ R` it always holds.

Consequences:
* low rank ⇔ biased levels, exactly: rank `r = codim R` gives `∑_t (3 z_t - |W|)² = 6 |W|² 3^{-r}`;
* `sq_card_le_sum_sq_levels`: if `Q` vanishes on `U`, then `6 |U|² ≤ ∑_t (3 z_t - |W|)²`, so
  some level `t` has `|3 z_t - |W|| ≥ √2 |U|` (`exists_level_bias`). This is the converse of
  the bias lemma `exists_totallySingular_of_bias`, for level sets. (For the zero level alone
  the converse fails: `Q = x₁²` vanishes on a hyperplane but `3 z_0 = |W|`.)
* `three_mul_sum_sq_levels_poly`: the same count for `P = Q + λ`; and
  `three_mul_card_level_poly`: if `λ` is non-zero somewhere on `R`, all three level sets of `P`
  have exactly `|W| / 3` points (so only `λ` vanishing on `R` can give biased levels).
* `levelBias_increment`: density on any level set of `Q + λ` passes to an affine subspace of
  codimension `≤ rank Q + 1` inside it, i.e. `≤ log₃(18/ε²)` when some level of `Q` is biased by
  `ε |W|` (the radical is totally singular, so `levelSet_increment_poly` applies to it).
-/

namespace Erdos142Lean.Isotropic

open Finset Module

variable {W : Type*} [AddCommGroup W] [Module (ZMod 3) W] [FiniteDimensional (ZMod 3) W]
  [Fintype W]

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
/-- Pairs at difference `h` with equal values: `|W|` if `h` is in the radical, else `|W|/3`. -/
lemma three_mul_card_pairs (Q : QuadraticForm (ZMod 3) W) (h : W) :
    3 * #(univ.filter fun x => Q (x + h) = Q x) =
      if h ∈ LinearMap.ker Q.polarBilin then 3 * Fintype.card W else Fintype.card W := by
  have hcond : ∀ x, Q (x + h) = Q x ↔ Q.polarBilin h x = -Q h := fun x => by
    rw [map_add', QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
    constructor
    · intro e; linear_combination e
    · intro e; linear_combination e
  have hf : (univ.filter fun x => Q (x + h) = Q x) =
      univ.filter fun x => Q.polarBilin h x = -Q h := by
    ext x; simp only [mem_filter, mem_univ, true_and]; exact hcond x
  rw [hf]
  split_ifs with hR
  · have hQ : Q h = 0 := radical_totallySingular Q h hR
    rw [LinearMap.mem_ker] at hR
    rw [hR, hQ]; simp
  · exact NormGraph.three_mul_card_fiber _ (by rwa [LinearMap.mem_ker] at hR) _

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
/-- **Second moment of the level counts.** `3 ∑_t z_t² = |W|² + 2 |W| |R|`. -/
theorem three_mul_sum_sq_levels (Q : QuadraticForm (ZMod 3) W) :
    3 * ∑ t : ZMod 3, #(univ.filter fun x => Q x = t) ^ 2 =
      Fintype.card W ^ 2 + 2 * Fintype.card W * Nat.card (LinearMap.ker Q.polarBilin) := by
  set z : ZMod 3 → ℕ := fun t => #(univ.filter fun x => Q x = t)
  -- `∑_t z_t² = ∑_x z_{Q x}`
  have h1 : ∑ t : ZMod 3, z t ^ 2 = ∑ x : W, z (Q x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun x => Q x)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => z t) (fun x hx => by rw [(mem_filter.1 hx).2]),
      sum_const, smul_eq_mul, sq]
  -- `z_{Q x} = #{h | Q (x + h) = Q x}`
  have h2 : ∀ x, z (Q x) = ∑ h : W, if Q (x + h) = Q x then 1 else 0 := fun x => by
    simp only [z, card_filter]
    exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h => rfl)).symm
  have h3 : ∑ x : W, z (Q x) = ∑ h : W, #(univ.filter fun x => Q (x + h) = Q x) := by
    simp_rw [h2, card_filter]; exact sum_comm
  rw [h1, h3, mul_sum]
  simp_rw [three_mul_card_pairs]
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  have hR := card_filter_mem (LinearMap.ker Q.polarBilin)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset W)) (fun x => x ∈ LinearMap.ker Q.polarBilin)
  rw [card_univ] at hsplit
  rw [hR] at hsplit ⊢
  have : #(univ.filter fun x => x ∉ LinearMap.ker Q.polarBilin) =
      Fintype.card W - Nat.card (LinearMap.ker Q.polarBilin) := by omega
  rw [this]
  have hle : Nat.card (LinearMap.ker Q.polarBilin) ≤ Fintype.card W := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left]; ring

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
/-- **Exact bias identity.** `∑_t (3 z_t - |W|)² = 6 |W| |R|`. -/
theorem sum_sq_levels (Q : QuadraticForm (ZMod 3) W) :
    ∑ t : ZMod 3, (3 * (#(univ.filter fun x => Q x = t) : ℤ) - Fintype.card W) ^ 2 =
      6 * (Fintype.card W : ℤ) * Nat.card (LinearMap.ker Q.polarBilin) := by
  have hm := three_mul_sum_sq_levels Q
  have hs : ∑ t : ZMod 3, #(univ.filter fun x => Q x = t) = Fintype.card W := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun x : W => Q x) (s := univ) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))
    rw [card_univ] at this; exact this.symm
  rw [sum_zmod_three] at hm hs ⊢
  have hm' : (3 : ℤ) * ((#(univ.filter fun x => Q x = 0) : ℤ) ^ 2 +
      (#(univ.filter fun x => Q x = 1) : ℤ) ^ 2 + (#(univ.filter fun x => Q x = 2) : ℤ) ^ 2) =
      (Fintype.card W : ℤ) ^ 2 + 2 * Fintype.card W * Nat.card (LinearMap.ker Q.polarBilin) := by
    exact_mod_cast hm
  have hs' : ((#(univ.filter fun x => Q x = 0) : ℤ) + #(univ.filter fun x => Q x = 1) +
      #(univ.filter fun x => Q x = 2)) = Fintype.card W := by exact_mod_cast hs
  linear_combination 3 * hm' - 6 * (Fintype.card W : ℤ) * hs'

open Classical in
/-- **Converse of the bias lemma, for level sets.** If `Q` vanishes on `U`, then
`6 |U|² ≤ ∑_t (3 z_t - |W|)²`. -/
theorem sq_card_le_sum_sq_levels (Q : QuadraticForm (ZMod 3) W) (U : Submodule (ZMod 3) W)
    (hU : TotallySingular Q U) :
    6 * (Nat.card U : ℤ) ^ 2 ≤
      ∑ t : ZMod 3, (3 * (#(univ.filter fun x => Q x = t) : ℤ) - Fintype.card W) ^ 2 := by
  rw [sum_sq_levels]
  have h2 := two_mul_finrank_le_radical Q U hU
  have hc : Nat.card U ^ 2 ≤ Fintype.card W * Nat.card (LinearMap.ker Q.polarBilin) := by
    rw [card_submodule, card_submodule, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card,
      ← pow_mul, ← pow_add, mul_comm]
    exact Nat.pow_le_pow_right (by norm_num) h2
  have hc' : (Nat.card U : ℤ) ^ 2 ≤ Fintype.card W * Nat.card (LinearMap.ker Q.polarBilin) := by
    exact_mod_cast hc
  linarith

open Classical in
/-- Some level of a form vanishing on `U` is biased by at least `√2 |U|`. -/
theorem exists_level_bias (Q : QuadraticForm (ZMod 3) W) (U : Submodule (ZMod 3) W)
    (hU : TotallySingular Q U) :
    ∃ t : ZMod 3, 2 * (Nat.card U : ℤ) ^ 2 ≤
      (3 * (#(univ.filter fun x => Q x = t) : ℤ) - Fintype.card W) ^ 2 := by
  have h := sq_card_le_sum_sq_levels Q U hU
  rw [sum_zmod_three] at h
  by_contra hc; push Not at hc
  linarith [hc 0, hc 1, hc 2]

/-! ### Quadratic polynomials `Q + λ` -/

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
lemma three_mul_card_pairs_poly (Q : QuadraticForm (ZMod 3) W) (lam : W →ₗ[ZMod 3] ZMod 3)
    (h : W) :
    3 * #(univ.filter fun x => Q (x + h) + lam (x + h) = Q x + lam x) =
      if h ∈ LinearMap.ker Q.polarBilin then (if lam h = 0 then 3 * Fintype.card W else 0)
      else Fintype.card W := by
  have hcond : ∀ x, Q (x + h) + lam (x + h) = Q x + lam x ↔
      Q.polarBilin h x = -(Q h + lam h) := fun x => by
    rw [map_add', map_add, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
    constructor
    · intro e; linear_combination e
    · intro e; linear_combination e
  have hf : (univ.filter fun x => Q (x + h) + lam (x + h) = Q x + lam x) =
      univ.filter fun x => Q.polarBilin h x = -(Q h + lam h) := by
    ext x; simp only [mem_filter, mem_univ, true_and]; exact hcond x
  rw [hf]
  split_ifs with hR hl
  · have hQ : Q h = 0 := radical_totallySingular Q h hR
    rw [LinearMap.mem_ker] at hR
    rw [hR, hQ, hl]; simp
  · have hQ : Q h = 0 := radical_totallySingular Q h hR
    rw [LinearMap.mem_ker] at hR
    rw [hR, hQ]; simp [hl]
  · exact NormGraph.three_mul_card_fiber _ (by rwa [LinearMap.mem_ker] at hR) _

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
/-- **Second moment for `P = Q + λ`.** With `K = #{h ∈ R | λ h = 0}`:
`3 ∑_t z_t² + |W| |R| = |W|² + 3 |W| K`. -/
theorem three_mul_sum_sq_levels_poly (Q : QuadraticForm (ZMod 3) W)
    (lam : W →ₗ[ZMod 3] ZMod 3) :
    3 * ∑ t : ZMod 3, #(univ.filter fun x => Q x + lam x = t) ^ 2 +
        Fintype.card W * Nat.card (LinearMap.ker Q.polarBilin) =
      Fintype.card W ^ 2 + 3 * Fintype.card W *
        #(univ.filter fun h => h ∈ LinearMap.ker Q.polarBilin ∧ lam h = 0) := by
  set z : ZMod 3 → ℕ := fun t => #(univ.filter fun x => Q x + lam x = t)
  have h1 : ∑ t : ZMod 3, z t ^ 2 = ∑ x : W, z (Q x + lam x) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun x => Q x + lam x)
      (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => z t) (fun x hx => by rw [(mem_filter.1 hx).2]),
      sum_const, smul_eq_mul, sq]
  have h2 : ∀ x, z (Q x + lam x) =
      ∑ h : W, if Q (x + h) + lam (x + h) = Q x + lam x then 1 else 0 := fun x => by
    simp only [z, card_filter]
    exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun h => rfl)).symm
  have h3 : ∑ x : W, z (Q x + lam x) =
      ∑ h : W, #(univ.filter fun x => Q (x + h) + lam (x + h) = Q x + lam x) := by
    simp_rw [h2, card_filter]; exact sum_comm
  rw [h1, h3, mul_sum]
  simp_rw [three_mul_card_pairs_poly]
  rw [sum_ite, sum_const, smul_eq_mul, Finset.sum_ite, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, mul_zero, add_zero, filter_filter]
  have hR := card_filter_mem (LinearMap.ker Q.polarBilin)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset W)) (fun x => x ∈ LinearMap.ker Q.polarBilin)
  rw [card_univ, hR] at hsplit
  rw [← hsplit]; ring

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
/-- **Equidistribution.** If `λ` is non-zero on the radical of `Q`, every level set of `Q + λ`
has exactly `|W| / 3` points. (E.g. the set `{β y = Q_β x}` containing a quadratic graph.) -/
theorem three_mul_card_level_poly (Q : QuadraticForm (ZMod 3) W) (lam : W →ₗ[ZMod 3] ZMod 3)
    (hlam : ∃ r ∈ LinearMap.ker Q.polarBilin, lam r ≠ 0) (t : ZMod 3) :
    3 * #(univ.filter fun x => Q x + lam x = t) = Fintype.card W := by
  obtain ⟨r, hr, hlr⟩ := hlam
  set R := LinearMap.ker Q.polarBilin
  -- `λ` restricted to `R` is a non-zero functional, so `3 K = |R|`
  have hK : 3 * #(univ.filter fun h => h ∈ R ∧ lam h = 0) = Nat.card R := by
    have := NormGraph.three_mul_card_fiber (lam ∘ₗ R.subtype)
      (fun h0 => hlr (by simpa using LinearMap.congr_fun h0 ⟨r, hr⟩)) 0
    rw [← Nat.card_eq_fintype_card] at this
    rw [← this]; congr 1
    refine Finset.card_bij (fun h hh => ⟨h, (mem_filter.1 hh).2.1⟩) ?_ ?_ ?_
    · intro h hh
      simp only [mem_filter, mem_univ, true_and]; exact (mem_filter.1 hh).2.2
    · intro a _ b _ e; simpa using e
    · intro y hy
      refine ⟨y, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨y.2, hy⟩
  have hm := three_mul_sum_sq_levels_poly Q lam
  have hs : ∑ s : ZMod 3, #(univ.filter fun x => Q x + lam x = s) = Fintype.card W := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun x : W => Q x + lam x) (s := univ)
      (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
    rw [card_univ] at this; exact this.symm
  rw [sum_zmod_three] at hm hs
  set a := #(univ.filter fun x => Q x + lam x = 0)
  set b := #(univ.filter fun x => Q x + lam x = 1)
  set c := #(univ.filter fun x => Q x + lam x = 2)
  set w := Fintype.card W
  -- `3 (a² + b² + c²) = w²` and `a + b + c = w` force `a = b = c`
  have hK' : (3 : ℤ) * (#(univ.filter fun h => h ∈ R ∧ lam h = 0) : ℤ) = Nat.card R := by
    exact_mod_cast hK
  have e1 : (3 : ℤ) * (a ^ 2 + b ^ 2 + c ^ 2) + w * Nat.card R =
      (w : ℤ) ^ 2 + 3 * w * #(univ.filter fun h => h ∈ R ∧ lam h = 0) := by
    exact_mod_cast hm
  have hs' : (a : ℤ) + b + c = w := by exact_mod_cast hs
  have hsq : ((3 : ℤ) * a - w) ^ 2 + (3 * b - w) ^ 2 + (3 * c - w) ^ 2 = 0 := by
    linear_combination 3 * e1 + 3 * (w : ℤ) * hK' - 6 * (w : ℤ) * hs'
  have z1 : ((3 : ℤ) * a - w) ^ 2 = 0 := le_antisymm
    (by linarith [sq_nonneg ((3 : ℤ) * b - w), sq_nonneg ((3 : ℤ) * c - w)]) (sq_nonneg _)
  have z2 : ((3 : ℤ) * b - w) ^ 2 = 0 := le_antisymm
    (by linarith [sq_nonneg ((3 : ℤ) * a - w), sq_nonneg ((3 : ℤ) * c - w)]) (sq_nonneg _)
  have z3 : ((3 : ℤ) * c - w) ^ 2 = 0 := le_antisymm
    (by linarith [sq_nonneg ((3 : ℤ) * a - w), sq_nonneg ((3 : ℤ) * b - w)]) (sq_nonneg _)
  have ha : (3 : ℤ) * a = w := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z1)
  have hb : (3 : ℤ) * b = w := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z2)
  have hc : (3 : ℤ) * c = w := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z3)
  have key : ∀ s : ZMod 3, (3 : ℤ) * #(univ.filter fun x => Q x + lam x = s) = w := by
    intro s; fin_cases s
    · exact ha
    · exact hb
    · exact hc
  exact_mod_cast key t

open Classical in
omit [FiniteDimensional (ZMod 3) W] in
/-- **Level-bias increment.** For `P = Q + λ`, any set `A` and any non-empty level `{P = t}`, there
is an affine subspace `p + S ⊆ {P = t}` on which `A` is at least as dense as on `{P = t}`, with
`∑_s (3 #{Q = s} - |W|)² ≤ 18 |W| |S|`. So the codimension is at most `rank Q + 1`, and a level
bias `max_s |3 #{Q = s} - |W|| ≥ ε |W|` gives codimension `≤ log₃(18/ε²)`; unlike
`biasedPoly_increment`, the bias may sit on any level of `Q`, not only on `{Q = 0}`. -/
theorem levelBias_increment (Q : QuadraticForm (ZMod 3) W) (lam : W →ₗ[ZMod 3] ZMod 3)
    (A : Finset W) (t : ZMod 3) (hz : 0 < #(univ.filter fun v => Q v + lam v = t)) :
    ∃ (p : W) (S : Submodule (ZMod 3) W),
      ∑ s : ZMod 3, (3 * (#(univ.filter fun x => Q x = s) : ℤ) - Fintype.card W) ^ 2 ≤
        18 * (Fintype.card W : ℤ) * Nat.card S ∧
      (∀ v, v - p ∈ S → Q v + lam v = t) ∧
      #(A.filter fun v => Q v + lam v = t) * Nat.card S ≤
        #(A.filter fun v => v - p ∈ S) * #(univ.filter fun v => Q v + lam v = t) := by
  obtain ⟨p, S, hRS, hsub, hdens⟩ :=
    levelSet_increment_poly Q lam _ (radical_totallySingular Q) A t hz
  refine ⟨p, S, ?_, hsub, hdens⟩
  rw [sum_sq_levels]
  have : (Nat.card (LinearMap.ker Q.polarBilin) : ℤ) ≤ 3 * Nat.card S := by exact_mod_cast hRS
  have hW : (0 : ℤ) ≤ Fintype.card W := by positivity
  nlinarith

end Erdos142Lean.Isotropic
