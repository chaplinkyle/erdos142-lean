/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.ZMod.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Erdos142Lean.KelleyMeka.SalemSpencerBarriers

/-!
# Shrinkage and Product-Lift Barriers

Formalizes two barriers for 3AP-free sets in `ℤ/Nℤ`:

1. **Barrier 9 — Multi-scale Bohr / Brunn–Minkowski / EPI shrinkage**
   * `multiscale_bohr_jensen_shrinkage_barrier`: if positive weights `w i` (total `D`) and
     shrink factors `δ i` satisfy `∑ w i * δ i ≤ ε`, then
     `D * log (D / ε) ≤ ∑ w i * log (1 / δ i)`.
   * `brunn_minkowski_convex_shrinkage_barrier`: `(1 + δ) ^ d ≤ 1 + ε` forces
     `δ ≤ ε / d` and `d * log (d / ε) ≤ d * log (1 / δ)`.
   * `epi_gaussian_shrinkage_barrier`: `(d / 2) * log (1 + δ ^ 2) ≤ C` with `2 * C ≤ d`
     forces `δ ^ 2 ≤ 4 * C / d` and `(d / 2) * log (d / (4 * C)) ≤ d * log (1 / δ)`.
   * `j_step_shrinkage_accumulation_barrier`: per-step losses of at least
     `k * Δd * log (k * Δd / ε)` at step `k = 1, …, J` accumulate to at least
     `(J * (J + 1) / 2) * Δd * log (Δd / ε)`.

2. **Barrier 10 — Product-lift `L^p`-convolution invariance vs. reflection flip**
   * `productLift_density_eq`: `H × ℤ/Mℤ` has the same density as `H`.
   * `productLift_normConv_eq`: for every `c₁, c₂` with `c₂` a unit in `ℤ/Mℤ`, the
     normalized bilinear convolution `normConv · c₁ c₂` of the lift equals that of `H`
     pointwise on every fibre.
   * `productLift_lp_moment_eq`: hence all `L^p` moments agree.
   * `productLift_subset_reflectionSet`: every element of the lift is `2a - b` for
     distinct `a, b` in the lift.
   * `productLift_lp_invariance_and_reflection_flip_barrier` and
     `salemSpencer_productLift_lp_invariance_and_reflection_flip_barrier`: the combined
     statements, the latter for the strictly 3AP-free Salem–Spencer set.
-/

noncomputable section

namespace Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers

open Finset

/-! ### Barrier 9a: weighted Jensen multi-scale Bohr bound -/

/-- **Barrier 9a.** If positive weights `w i` with total `D = ∑ w i` and positive shrink
factors `δ i` satisfy `∑ w i * δ i ≤ ε`, then
`D * log (D / ε) ≤ ∑ w i * log (1 / δ i)`. -/
theorem multiscale_bohr_jensen_shrinkage_barrier {m : ℕ} (w δ : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) (hδ : ∀ i, 0 < δ i) {ε : ℝ} (hε : 0 < ε)
    (hD : 0 < ∑ i, w i) (hsum : ∑ i, w i * δ i ≤ ε) :
    (∑ i, w i) * Real.log ((∑ i, w i) / ε) ≤ ∑ i, w i * Real.log (1 / δ i) := by
  set D := ∑ i, w i with hDdef
  have hDε : 0 < D / ε := div_pos hD hε
  have key : ∀ i, w i * Real.log (D / ε) + w i * Real.log (δ i) ≤
      D / ε * (w i * δ i) - w i := by
    intro i
    have hpos : 0 < D / ε * δ i := mul_pos hDε (hδ i)
    have h := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_mul hDε.ne' (hδ i).ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h (hw i).le
    nlinarith [h2]
  have hsumkey := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, 
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← hDdef] at hsumkey
  have h3 : D / ε * ∑ i, w i * δ i ≤ D / ε * ε := mul_le_mul_of_nonneg_left hsum hDε.le
  have h4 : D / ε * ε = D := div_mul_cancel₀ D hε.ne'
  have hlog : ∀ i, Real.log (1 / δ i) = -Real.log (δ i) := fun i => by
    rw [one_div, Real.log_inv]
  have hneg : ∑ i, w i * Real.log (1 / δ i) = -∑ i, w i * Real.log (δ i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hlog, mul_neg]
  rw [hneg]
  linarith

/-! ### Barrier 9b: Brunn–Minkowski convex-body shrinkage -/

/-- **Barrier 9b.** If `(1 + δ) ^ d ≤ 1 + ε` with `d ≥ 1`, `δ > 0`, `ε > 0`, then
`δ ≤ ε / d` and `d * log (d / ε) ≤ d * log (1 / δ)`. -/
theorem brunn_minkowski_convex_shrinkage_barrier {d : ℕ} (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (h : (1 + δ) ^ d ≤ 1 + ε) :
    δ ≤ ε / (d : ℝ) ∧
      (d : ℝ) * Real.log ((d : ℝ) / ε) ≤ (d : ℝ) * Real.log (1 / δ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : 1 + (d : ℝ) * δ ≤ (1 + δ) ^ d := one_add_mul_le_pow (by linarith) d
  have h1 : (d : ℝ) * δ ≤ ε := by linarith
  have h2 : δ ≤ ε / (d : ℝ) := by
    rw [le_div_iff₀ hd0]
    linarith [mul_comm (d : ℝ) δ]
  refine ⟨h2, ?_⟩
  have h3 : (d : ℝ) / ε ≤ 1 / δ := by
    rw [div_le_div_iff₀ hε hδ]
    linarith
  have h4 : Real.log ((d : ℝ) / ε) ≤ Real.log (1 / δ) :=
    Real.log_le_log (div_pos hd0 hε) h3
  exact mul_le_mul_of_nonneg_left h4 hd0.le

/-! ### Barrier 9c: EPI / Gaussian shrinkage -/

/-- `exp x ≤ 1 + 2 * x` for `x ∈ [0, 1]`, by convexity of `exp` and `e < 3`. -/
theorem exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 - x) hx0 (by ring : (1 - x) + x = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  nlinarith

/-- **Barrier 9c.** If `(d / 2) * log (1 + δ ^ 2) ≤ C` with `d ≥ 1`, `0 < δ`, `0 < C`
and `2 * C ≤ d`, then `δ ^ 2 ≤ 4 * C / d` and
`(d / 2) * log (d / (4 * C)) ≤ d * log (1 / δ)`. -/
theorem epi_gaussian_shrinkage_barrier {d : ℕ} (hd : 1 ≤ d) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hCd : 2 * C ≤ (d : ℝ))
    (h : ((d : ℝ) / 2) * Real.log (1 + δ ^ 2) ≤ C) :
    δ ^ 2 ≤ 4 * C / (d : ℝ) ∧
      ((d : ℝ) / 2) * Real.log ((d : ℝ) / (4 * C)) ≤ (d : ℝ) * Real.log (1 / δ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : 0 < 1 + δ ^ 2 := by positivity
  have hlog : Real.log (1 + δ ^ 2) ≤ 2 * C / d := by
    rw [le_div_iff₀ hd0]
    linarith
  have hx1 : 2 * C / (d : ℝ) ≤ 1 := by
    rw [div_le_one hd0]
    exact hCd
  have hx0 : 0 ≤ 2 * C / (d : ℝ) := by positivity
  have h1 : 1 + δ ^ 2 ≤ Real.exp (2 * C / d) := by
    rw [← Real.exp_log hsq]
    exact Real.exp_le_exp.mpr hlog
  have h2 := exp_le_one_add_two_mul hx0 hx1
  have h3 : δ ^ 2 ≤ 4 * C / d := by
    have : 2 * (2 * C / (d : ℝ)) = 4 * C / d := by ring
    linarith
  refine ⟨h3, ?_⟩
  have hδ2 : 0 < δ ^ 2 := by positivity
  have h4 : (d : ℝ) / (4 * C) ≤ 1 / δ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hδ2]
    rw [le_div_iff₀ hd0] at h3
    linarith
  have h5 : Real.log ((d : ℝ) / (4 * C)) ≤ Real.log (1 / δ ^ 2) :=
    Real.log_le_log (by positivity) h4
  have h6 : Real.log (1 / δ ^ 2) = 2 * Real.log (1 / δ) := by
    rw [one_div, one_div, ← inv_pow, Real.log_pow]
    push_cast
    ring
  rw [h6] at h5
  nlinarith

/-! ### Barrier 9d: `J`-step accumulation -/

/-- **Barrier 9d.** If the loss at step `j` (`0 ≤ j < J`) is at least
`k * Δd * log (k * Δd / ε)` with `k = j + 1`, and `0 < ε ≤ Δd`, then the total loss is at
least `(J * (J + 1) / 2) * Δd * log (Δd / ε)`. -/
theorem j_step_shrinkage_accumulation_barrier {J : ℕ} {Δd ε : ℝ} (hΔ : 0 < Δd)
    (hε : 0 < ε)
    (hεΔ : ε ≤ Δd) (loss : Fin J → ℝ)
    (hloss : ∀ j : Fin J,
      (((j.1 : ℝ) + 1) * Δd) * Real.log ((((j.1 : ℝ) + 1) * Δd) / ε) ≤ loss j) :
    ((J : ℝ) * ((J : ℝ) + 1) / 2) * Δd * Real.log (Δd / ε) ≤ ∑ j : Fin J, loss j := by
  have hL : 0 ≤ Real.log (Δd / ε) := Real.log_nonneg ((one_le_div hε).mpr hεΔ)
  have hstep : ∀ j : Fin J, ((j.1 : ℝ) + 1) * (Δd * Real.log (Δd / ε)) ≤ loss j := by
    intro j
    have hk : (1 : ℝ) ≤ (j.1 : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      linarith
    have hkΔ : Δd / ε ≤ (((j.1 : ℝ) + 1) * Δd) / ε := by
      apply div_le_div_of_nonneg_right _ hε.le
      nlinarith
    have hlog : Real.log (Δd / ε) ≤ Real.log ((((j.1 : ℝ) + 1) * Δd) / ε) :=
      Real.log_le_log (div_pos hΔ hε) hkΔ
    have hpos : 0 < ((j.1 : ℝ) + 1) * Δd := by positivity
    have := mul_le_mul_of_nonneg_left hlog hpos.le
    have := hloss j
    nlinarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hstep j)
  rw [← Finset.sum_mul] at hsum
  have hcount : ∑ j : Fin J, ((j.1 : ℝ) + 1) = (J : ℝ) * ((J : ℝ) + 1) / 2 := by
    have hnat : ∀ n : ℕ, (∑ j : Fin n, (j.1 + 1)) * 2 = n * (n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [add_mul, ih]
        ring
    have hcast := congrArg (fun n : ℕ => (n : ℝ)) (hnat J)
    push_cast at hcast
    linarith
  rw [hcount] at hsum
  nlinarith [hsum]


/-! ### Barrier 10: product-lift `L^p` invariance and reflection flip -/

variable {G : Type*} [AddCommGroup G]

/-- The product lift `H × ℤ/Mℤ ⊆ G × ℤ/Mℤ`. -/
def productLift (H : Finset G) (M : ℕ) [NeZero M] : Finset (G × ZMod M) :=
  H ×ˢ Finset.univ

/-- The normalized bilinear convolution
`normConv A c₁ c₂ x = |{(a, b) ∈ A × A : c₁ • a + c₂ • b = x}| * |α| / |A| ^ 2`.
For `c₁ = c₂ = 1` this is the normalized sum convolution `μ_A * μ_A`; for `c₁ = 1`,
`c₂ = -2` it is the normalized reflection convolution `μ_A * μ_{-2A}`. -/
def normConv {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    (A : Finset α) (c₁ c₂ : ℤ) (x : α) : ℝ :=
  (((A ×ˢ A).filter (fun p => c₁ • p.1 + c₂ • p.2 = x)).card : ℝ) *
    (Fintype.card α : ℝ) / ((A.card : ℝ) ^ 2)

/-- The reflection set `R(A) = {2a - b : a, b ∈ A, a ≠ b}` in an additive commutative group. -/
def reflectionSet {α : Type*} [AddCommGroup α] [DecidableEq α] (A : Finset α) : Finset α :=
  ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).image (fun p => 2 • p.1 - p.2)

omit [AddCommGroup G] in
theorem mem_productLift {H : Finset G} {M : ℕ} [NeZero M] {z : G × ZMod M} :
    z ∈ productLift H M ↔ z.1 ∈ H := by
  simp [productLift]

omit [AddCommGroup G] in
theorem productLift_card (H : Finset G) (M : ℕ) [NeZero M] :
    (productLift H M).card = H.card * M := by
  simp [productLift, Finset.card_product, Finset.card_univ, ZMod.card]

omit [AddCommGroup G] in
/-- **Barrier 10, density invariance.** `H × ℤ/Mℤ` has exactly the density of `H`. -/
theorem productLift_density_eq [Fintype G] (H : Finset G) (M : ℕ) [NeZero M] :
    ((productLift H M).card : ℝ) / (Fintype.card (G × ZMod M) : ℝ) =
      (H.card : ℝ) / (Fintype.card G : ℝ) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [productLift_card, Fintype.card_prod, ZMod.card]
  push_cast
  rw [mul_div_mul_right _ _ hM]

/-- Fibre count: when `c₂` is a unit in `ℤ/Mℤ`, the pairs of the lift mapping to `(x, y)`
are equinumerous with `M` copies of the pairs of `H` mapping to `x`. -/
theorem productLift_normConv_card [DecidableEq G] (H : Finset G) (M : ℕ) [NeZero M]
    {c₁ c₂ : ℤ}
    (hc₂ : IsUnit (c₂ : ZMod M)) (x : G) (y : ZMod M) :
    (((productLift H M ×ˢ productLift H M).filter
        (fun p => c₁ • p.1 + c₂ • p.2 = (x, y))).card) =
      ((H ×ˢ H).filter (fun p => c₁ • p.1 + c₂ • p.2 = x)).card * M := by
  obtain ⟨u, hu⟩ := hc₂
  suffices h : (((productLift H M ×ˢ productLift H M).filter
        (fun p => c₁ • p.1 + c₂ • p.2 = (x, y))).card) =
      ((((H ×ˢ H).filter (fun p => c₁ • p.1 + c₂ • p.2 = x)) ×ˢ
        (Finset.univ : Finset (ZMod M))).card) by
    rw [h, Finset.card_product, Finset.card_univ, ZMod.card]
  symm
  refine Finset.card_bij
    (fun q _ => (((q.1.1, q.2) : G × ZMod M),
      ((q.1.2, (↑u⁻¹ : ZMod M) * (y - (c₁ : ZMod M) * q.2)) : G × ZMod M))) ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, t⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter] at hq ⊢
    obtain ⟨⟨⟨ha, hb⟩, hab⟩, _⟩ := hq
    refine ⟨⟨mem_productLift.mpr ha, mem_productLift.mpr hb⟩, ?_⟩
    refine Prod.ext hab ?_
    simp only [Prod.snd_add, Prod.smul_snd, zsmul_eq_mul]
    rw [← hu]
    have : (u : ZMod M) * ((↑u⁻¹ : ZMod M) * (y - (c₁ : ZMod M) * t)) =
        y - (c₁ : ZMod M) * t := by
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    rw [this]
    ring
  · rintro ⟨⟨a, b⟩, t⟩ _ ⟨⟨a', b'⟩, t'⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, _⟩⟩ := heq
    rfl
  · rintro ⟨⟨a, s⟩, ⟨b, t⟩⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    have ha' : a ∈ H := mem_productLift.mp ha
    have hb' : b ∈ H := mem_productLift.mp hb
    have h1 : c₁ • a + c₂ • b = x := congrArg Prod.fst hab
    have h2 : (c₁ : ZMod M) * s + (c₂ : ZMod M) * t = y := by
      have := congrArg Prod.snd hab
      simpa only [Prod.snd_add, Prod.smul_snd, zsmul_eq_mul] using this
    refine ⟨((a, b), s), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true]
      exact ⟨⟨ha', hb'⟩, h1⟩
    · have ht : t = (↑u⁻¹ : ZMod M) * (y - (c₁ : ZMod M) * s) := by
        have h3 : (c₂ : ZMod M) * t = y - (c₁ : ZMod M) * s := by linear_combination h2
        rw [← hu] at h3
        rw [← h3, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      simp only [ht]

/-- **Barrier 10, pointwise convolution invariance.** For any `c₁, c₂` with `c₂` a unit in
`ℤ/Mℤ`, `normConv (productLift H M) c₁ c₂ (x, y) = normConv H c₁ c₂ x`. -/
theorem productLift_normConv_eq [Fintype G] [DecidableEq G] (H : Finset G) (M : ℕ)
    [NeZero M] {c₁ c₂ : ℤ}
    (hc₂ : IsUnit (c₂ : ZMod M)) (z : G × ZMod M) :
    normConv (productLift H M) c₁ c₂ z = normConv H c₁ c₂ z.1 := by
  unfold normConv
  rw [productLift_normConv_card H M hc₂ z.1 z.2, productLift_card, Fintype.card_prod, ZMod.card]
  push_cast
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  field_simp

/-- **Barrier 10, `L^p`-moment invariance.** All `L^p` moments of `normConv · c₁ c₂` agree
between the lift and `H`, for every `p` and every `c₂` that is a unit in `ℤ/Mℤ`. -/
theorem productLift_lp_moment_eq [Fintype G] [DecidableEq G] (H : Finset G) (M : ℕ)
    [NeZero M] {c₁ c₂ : ℤ}
    (hc₂ : IsUnit (c₂ : ZMod M)) (p : ℕ) :
    (∑ z : G × ZMod M, (normConv (productLift H M) c₁ c₂ z) ^ p) /
        (Fintype.card (G × ZMod M) : ℝ) =
      (∑ x : G, (normConv H c₁ c₂ x) ^ p) / (Fintype.card G : ℝ) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hsum : ∑ z : G × ZMod M, (normConv (productLift H M) c₁ c₂ z) ^ p =
      (M : ℝ) * ∑ x : G, (normConv H c₁ c₂ x) ^ p := by
    rw [Fintype.sum_prod_type]
    simp_rw [productLift_normConv_eq H M hc₂]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  rw [hsum, Fintype.card_prod, ZMod.card]
  push_cast
  rw [mul_comm (Fintype.card G : ℝ) (M : ℝ), mul_div_mul_left _ _ hM]

/-- `1` is not `0` in `ℤ/Mℤ` when `2 ≤ M`. -/
theorem one_ne_zero_zmod {M : ℕ} (hM : 2 ≤ M) : (1 : ZMod M) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 1 M).mp (by exact_mod_cast h)
  have := Nat.le_of_dvd one_pos this
  omega

/-- **Barrier 10, reflection flip.** For `M ≥ 2`, every element of the lift is `2a - b` for
distinct `a, b` in the lift: the lift lies inside its own reflection set. -/
theorem productLift_subset_reflectionSet [DecidableEq G] (H : Finset G) (M : ℕ) [NeZero M]
    (hM : 2 ≤ M) :
    productLift H M ⊆ reflectionSet (productLift H M) := by
  intro z hz
  have hz1 : z.1 ∈ H := mem_productLift.mp hz
  simp only [reflectionSet, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  refine ⟨(((z.1, z.2 + 1) : G × ZMod M), ((z.1, z.2 + 2) : G × ZMod M)),
    ⟨⟨mem_productLift.mpr hz1, mem_productLift.mpr hz1⟩, ?_⟩, ?_⟩
  · intro heq
    have h : z.2 + 1 = z.2 + 2 := congrArg Prod.snd heq
    have h' : (1 : ZMod M) = 2 := add_left_cancel h
    apply one_ne_zero_zmod hM
    linear_combination -h'
  · refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.smul_fst]
      rw [two_smul]
      abel
    · simp only [Prod.snd_sub, Prod.smul_snd]
      rw [two_smul]
      ring

/-- `-2` is a unit in `ℤ/Mℤ` for odd `M`. -/
theorem isUnit_neg_two_zmod {M : ℕ} (hM : Odd M) : IsUnit ((-2 : ℤ) : ZMod M) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  have h2 : ¬ 2 ∣ M := by
    rw [Nat.odd_iff] at hM
    omega
  have : Nat.Coprime M 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
  exact (Nat.isCoprime_iff_coprime.mpr this).neg_right

theorem isUnit_one_zmod (M : ℕ) : IsUnit ((1 : ℤ) : ZMod M) := by
  simp


/-- **Barrier 10, master statement.** For every finite abelian group `G`, every `H ⊆ G` and
every `M ≥ 2`, the lift `H × ℤ/Mℤ` has the same density as `H`; its normalized sum
convolution (`c₁ = c₂ = 1`) and, when `M` is odd, its normalized reflection convolution
(`c₁ = 1`, `c₂ = -2`) agree pointwise with those of `H` on every fibre, hence so do all of
their `L^p` moments; yet the lift is contained in its own reflection set. -/
theorem productLift_lp_invariance_and_reflection_flip_barrier [Fintype G] [DecidableEq G]
    (H : Finset G) (M : ℕ) [NeZero M] (hM : 2 ≤ M) :
    ((productLift H M).card : ℝ) / (Fintype.card (G × ZMod M) : ℝ) =
        (H.card : ℝ) / (Fintype.card G : ℝ) ∧
      (∀ z : G × ZMod M, normConv (productLift H M) 1 1 z = normConv H 1 1 z.1) ∧
      (∀ p : ℕ,
        (∑ z : G × ZMod M, (normConv (productLift H M) 1 1 z) ^ p) /
            (Fintype.card (G × ZMod M) : ℝ) =
          (∑ x : G, (normConv H 1 1 x) ^ p) / (Fintype.card G : ℝ)) ∧
      (Odd M →
        (∀ z : G × ZMod M, normConv (productLift H M) 1 (-2) z = normConv H 1 (-2) z.1) ∧
          ∀ p : ℕ,
            (∑ z : G × ZMod M, (normConv (productLift H M) 1 (-2) z) ^ p) /
                (Fintype.card (G × ZMod M) : ℝ) =
              (∑ x : G, (normConv H 1 (-2) x) ^ p) / (Fintype.card G : ℝ)) ∧
      productLift H M ⊆ reflectionSet (productLift H M) :=
  ⟨productLift_density_eq H M,
    fun z => productLift_normConv_eq H M (isUnit_one_zmod M) z,
    fun p => productLift_lp_moment_eq H M (isUnit_one_zmod M) p,
    fun hodd =>
      ⟨fun z => productLift_normConv_eq H M (isUnit_neg_two_zmod hodd) z,
        fun p => productLift_lp_moment_eq H M (isUnit_neg_two_zmod hodd) p⟩,
    productLift_subset_reflectionSet H M hM⟩

/-- **Barrier 10 for the Salem–Spencer set.** For `S_k = salemSpencer k`, which is disjoint
from its reflection set, and every odd `M ≥ 3`, the lift `S_k × ℤ/Mℤ` has the same density
and the same `L^p` moments (for the sum and the reflection convolutions, all `p`) as `S_k`,
but is contained in its own reflection set. -/
theorem salemSpencer_productLift_lp_invariance_and_reflection_flip_barrier (k M : ℕ)
    [NeZero M] (hM : 3 ≤ M) (hodd : Odd M) :
    Disjoint (SalemSpencerBarriers.salemSpencer k)
        (SalemSpencerBarriers.reflectionSet (SalemSpencerBarriers.salemSpencer k)) ∧
      ((productLift (SalemSpencerBarriers.salemSpencer k) M).card : ℝ) /
          (Fintype.card (ZMod (3 ^ k) × ZMod M) : ℝ) =
        ((SalemSpencerBarriers.salemSpencer k).card : ℝ) /
          (Fintype.card (ZMod (3 ^ k)) : ℝ) ∧
      (∀ p : ℕ,
        (∑ z : ZMod (3 ^ k) × ZMod M,
            (normConv (productLift (SalemSpencerBarriers.salemSpencer k) M) 1 1 z) ^ p) /
            (Fintype.card (ZMod (3 ^ k) × ZMod M) : ℝ) =
          (∑ x : ZMod (3 ^ k), (normConv (SalemSpencerBarriers.salemSpencer k) 1 1 x) ^ p) /
            (Fintype.card (ZMod (3 ^ k)) : ℝ)) ∧
      (∀ p : ℕ,
        (∑ z : ZMod (3 ^ k) × ZMod M,
            (normConv (productLift (SalemSpencerBarriers.salemSpencer k) M) 1 (-2) z) ^ p) /
            (Fintype.card (ZMod (3 ^ k) × ZMod M) : ℝ) =
          (∑ x : ZMod (3 ^ k),
              (normConv (SalemSpencerBarriers.salemSpencer k) 1 (-2) x) ^ p) /
            (Fintype.card (ZMod (3 ^ k)) : ℝ)) ∧
      productLift (SalemSpencerBarriers.salemSpencer k) M ⊆
        reflectionSet (productLift (SalemSpencerBarriers.salemSpencer k) M) := by
  obtain ⟨_, _, hsum, hodd', hrefl⟩ :=
    productLift_lp_invariance_and_reflection_flip_barrier
      (SalemSpencerBarriers.salemSpencer k) M (by omega)
  exact ⟨SalemSpencerBarriers.salemSpencer_disjoint_reflectionSet k, ‹_›, hsum,
    (hodd' hodd).2, hrefl⟩

end Erdos142Lean.KelleyMeka.ShrinkageAndLiftBarriers
