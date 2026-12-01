/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.BigJumpGeneral

/-!
# Towards the integer setting (`docs/BIGJUMP_GENERAL.md` §10, round 17)

* `sum_selfCorr_mul_smooth_le`: lossless energy refinement along an exactly smoothing chain
  `ν = σ * (τ ∘ τ)`, in any finite abelian group (so in `ℤ/N`, for Bohr-type measures).
* `threeAPFree_pairSet`, `card_pairDomain`, `selfOverlap_div_eq`: the pair lift. The set
  `P = {(x, y) ∈ A × A : x - y ∈ V}` is 3AP-free, lives in the subgroup `Δ_V` of size `|G||V|`,
  and has density `α² E_V` there. A relative step `V → V'` is exactly a density increment of `P`
  on the subgroup `Δ_{V'}`.
* `paid_chain_le`: a chain of steps with radius ratios `≤ 1/u` is paid (in the sense of
  `LogLogFreePaidStep`) only if the product of gains is `≥ (λ₀ u^s)^(1/C₀)`.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

section SelfCorr

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `x ↦ Σ_y f y f (y + x)` (real version of `autocorrR`). -/
def selfCorr (f : G → ℝ) (x : G) : ℝ := ∑ y, f y * f (y + x)

/-- Factorisation behind the lossless-refinement inequality. -/
lemma sum_selfCorr_mul_eq (g τ : G → ℝ) (s : G) :
    ∑ x, selfCorr g x * selfCorr τ (x - s) =
      ∑ d, (∑ y, g y * τ (y + d)) * (∑ u, g u * τ (u + d - s)) := by
  unfold selfCorr
  simp_rw [sum_mul, mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.subRight y)]
  conv_rhs => enter [2, z]; rw [← Equiv.sum_comp (Equiv.addLeft y)]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
  simp only [Equiv.subRight_apply, Equiv.coe_addLeft]
  have h1 : y + (z - y) = z := by abel
  have h2 : y + x + (z - y) - s = z + (x - s) := by abel
  rw [h1, h2]; ring

/-- **Translates never beat the origin.** For real `g`, `τ`, the pairing of `selfCorr g` with a
translate of `selfCorr τ` is at most the untranslated pairing. -/
theorem sum_selfCorr_mul_shift_le (g τ : G → ℝ) (s : G) :
    ∑ x, selfCorr g x * selfCorr τ (x - s) ≤ ∑ x, selfCorr g x * selfCorr τ x := by
  have h0 := sum_selfCorr_mul_eq g τ 0
  simp only [sub_zero] at h0
  rw [sum_selfCorr_mul_eq, h0]
  set H : G → ℝ := fun d => ∑ y, g y * τ (y + d) with hH
  have hshift : ∀ d, ∑ u, g u * τ (u + d - s) = H (d - s) := fun d => by
    simp only [hH]; refine sum_congr rfl fun u _ => ?_; congr 2; abel
  simp_rw [hshift]
  have hsq : ∑ d, H (d - s) ^ 2 = ∑ d, H d ^ 2 :=
    Equiv.sum_comp (Equiv.subRight s) (fun d => H d ^ 2)
  have : ∀ d, H d * H (d - s) ≤ (H d ^ 2 + H (d - s) ^ 2) / 2 := fun d => by
    nlinarith [sq_nonneg (H d - H (d - s))]
  calc ∑ d, H d * H (d - s) ≤ ∑ d, (H d ^ 2 + H (d - s) ^ 2) / 2 := sum_le_sum fun d _ => this d
    _ = ∑ d, H d * H d := by
      rw [← sum_div, sum_add_distrib, hsq]; simp_rw [sq]; ring

/-- **Lossless refinement for exactly smoothing chains.** If the coarse measure is
`ν = σ * selfCorr τ` (`σ` a probability), then the energy `⟨selfCorr g, ν⟩` is at most
`⟨selfCorr g, selfCorr τ⟩`: refining along an exact factorisation never loses energy. -/
theorem sum_selfCorr_mul_smooth_le (g τ σ : G → ℝ) (hσ : ∀ s, 0 ≤ σ s) (hσ1 : ∑ s, σ s = 1) :
    ∑ x, selfCorr g x * ∑ s, σ s * selfCorr τ (x - s) ≤ ∑ x, selfCorr g x * selfCorr τ x := by
  calc ∑ x, selfCorr g x * ∑ s, σ s * selfCorr τ (x - s)
      = ∑ s, σ s * ∑ x, selfCorr g x * selfCorr τ (x - s) := by
        simp_rw [mul_sum]; rw [Finset.sum_comm]
        refine sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring
    _ ≤ ∑ s, σ s * ∑ x, selfCorr g x * selfCorr τ x :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (sum_selfCorr_mul_shift_le g τ s) (hσ s)
    _ = ∑ x, selfCorr g x * selfCorr τ x := by rw [← sum_mul, hσ1, one_mul]

end SelfCorr

section PairLift

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable (V : AddSubgroup G) [DecidablePred (· ∈ V)] (A : Finset G)

omit [Fintype G] in
/-- The pair lift `{(x, y) ∈ A × A : x - y ∈ V}` of a 3AP-free set is 3AP-free. -/
theorem threeAPFree_pairSet (hA : ThreeAPFree (A : Set G)) :
    ThreeAPFree (((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ V) : Finset (G × G)) : Set (G × G)) := by
  intro a ha b hb c hc habc
  simp only [coe_filter, mem_product] at ha hb hc
  have h1 : a.1 + c.1 = b.1 + b.1 := congrArg Prod.fst habc
  have h2 : a.2 + c.2 = b.2 + b.2 := congrArg Prod.snd habc
  exact Prod.ext (hA ha.1.1 hb.1.1 hc.1.1 h1) (hA ha.1.2 hb.1.2 hc.1.2 h2)

/-- The ambient subgroup `Δ_V = {(x, y) : x - y ∈ V}` has `|G| |V|` elements. -/
theorem card_pairDomain :
    ((univ : Finset (G × G)).filter (fun p => p.1 - p.2 ∈ V)).card =
      Fintype.card G * (carrierFinset V).card := by
  rw [card_filter, ← univ_product_univ, sum_product]
  simp_rw [← card_filter, card_filter_sub_mem]
  simp

/-- Density of the pair lift in `Δ_V`: `count(V) / (|G||V|) = α² E_V`. -/
theorem selfOverlap_div_eq (hA : A.Nonempty) :
    (selfOverlap V A : ℝ) / (Fintype.card G * (carrierFinset V).card) =
      ((A.card : ℝ) / Fintype.card G) ^ 2 * energy V A := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hV : (0 : ℝ) < (carrierFinset V).card := by exact_mod_cast carrierFinset_card_pos V
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  unfold energy
  field_simp

end PairLift

/-- **Chains of narrow steps must pay with their gains.** If each of `s` steps has radius ratio
`λ_i ≤ 1/u` and the chain is paid, `λ₀ ∏ g_i^(-C₀) ≤ ∏ λ_i`, then `λ₀ u^s ≤ (∏ g_i)^C₀`. With
gains `g_i ≤ 1 + ε` this forces `s (log u - C₀ log (1+ε)) ≤ log (1/λ₀)`. -/
theorem paid_chain_le {ι : Type*} (s : Finset ι) (lam g : ι → ℝ) (lam₀ u : ℝ) (C₀ : ℕ)
    (hu : 0 < u) (hg : ∀ i ∈ s, 0 < g i) (hlam : ∀ i ∈ s, 0 ≤ lam i ∧ lam i ≤ u⁻¹)
    (hpaid : lam₀ * ((∏ i ∈ s, g i) ^ C₀)⁻¹ ≤ ∏ i ∈ s, lam i) :
    lam₀ * u ^ s.card ≤ (∏ i ∈ s, g i) ^ C₀ := by
  have hP : 0 < (∏ i ∈ s, g i) ^ C₀ := pow_pos (prod_pos hg) _
  have hlamP : ∏ i ∈ s, lam i ≤ (u⁻¹) ^ s.card := by
    rw [← prod_const]
    exact prod_le_prod (fun i hi => (hlam i hi).1) (fun i hi => (hlam i hi).2)
  have h := hpaid.trans hlamP
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hP] at h
  have hu' : 0 < u ^ s.card := pow_pos hu _
  calc lam₀ * u ^ s.card ≤ (u ^ s.card)⁻¹ * (∏ i ∈ s, g i) ^ C₀ * u ^ s.card :=
        mul_le_mul_of_nonneg_right h hu'.le
    _ = (∏ i ∈ s, g i) ^ C₀ := by field_simp

end Erdos142Lean.CapSet.BigJump
