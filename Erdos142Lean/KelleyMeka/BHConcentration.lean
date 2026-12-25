/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.FlatSpectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pointwise `(BH)` forbids small difference-set concentration

Formalizes Round 74's core reusable exclusion theorem (`docs/BIGJUMP_GENERAL.md` §134):
1. `bh_card_sq_le`: if `S ⊂ A ⊂ K` satisfies pointwise `L^∞` `(BH)` on `D = (S - S) \ {0}`
   (`∀ x ∈ D, rep x ≤ H α² |K|`) with `∑ x ∈ D, rep x = |S|² - |S|`, then
   `|S|² ≤ |S| + |D| · H α² |K|`.
2. `bh_forbids_small_difference_concentration`: for `|S| ≥ c |A|` (`|A| = α |K| > 0`, `H > 0`),
   pointwise `L^∞` `(BH)` forces `|D| / |K| ≥ (c² - c / |A|) / H`.
   This single theorem rules out Shao `arXiv:2611.29676`, asymptotic smooth Behrend shells,
   and sparse randomly thinned sets `A = S ∩ R_p` (`α_0 < c² / H`) from `(BH)`.
   *Explicit remaining gap:* connecting `|S - S| ≥ (c² / H) |K|` to `CombinedLedger` still
   requires using 3AP-freeness on `S` + Bohr geometry on `Γ` to extract a rank-1 or rank-0
   increment; `bh_forbids_small_difference_concentration` alone is a carrier-density lower bound.
3. `bh_carrier_density_ge`: corollary for any carrier `T ⊇ D` of density `α_T = |T| / |K|`.
4. `bh_height_ge_of_small_diff`: contrapositive — if `|D| ≤ α_0 |K|` and `|S| ≥ c |A|`, then
   `H ≥ (c² - c / |A|) / α_0` (matching `H_diff ≈ 1 / α_0` on thinned sets and `Θ(e^u)` on Shao).
5. `shao_1d_3ap_ratio_le`: compact verification of Shao (`arXiv:2611.29676`, Lemma 2.2)
   `(1 - 3η + 3η² - η²/2) / (1 - η)³ ≤ 1 - η²/4` for `0 ≤ η ≤ 1/4`.
6. `lp_sum_le_of_pointwise_bh`: for `0 ≤ g x ≤ H` on `s` and `p ≥ 1`,
   `∑ x ∈ s, (g x)^p ≤ H^(p - 1) · ∑ x ∈ s, g x`, confirming pointwise `(BH)` caps every
   `L^p` sifting moment by `H` rather than compressing KM `L^p` sifting rank.
-/

namespace Erdos142Lean.KelleyMeka.BHConcentration

open Finset Real

/-- Counting bound from pointwise `L^∞` `(BH)`: if `∑_{x ∈ D} rep(x) = S² - S` and
    `∀ x ∈ D, rep(x) ≤ H α² K`, then `S² ≤ S + |D| · H α² K`. -/
theorem bh_card_sq_le {ι : Type*} (D : Finset ι) (rep : ι → ℝ) {S H α K : ℝ}
    (hsum : ∑ x ∈ D, rep x = S ^ 2 - S)
    (hbh : ∀ x ∈ D, rep x ≤ H * α ^ 2 * K) :
    S ^ 2 ≤ S + (D.card : ℝ) * (H * α ^ 2 * K) := by
  have hle : ∑ x ∈ D, rep x ≤ (D.card : ℝ) * (H * α ^ 2 * K) := by
    calc ∑ x ∈ D, rep x
        ≤ ∑ _x ∈ D, (H * α ^ 2 * K) := sum_le_sum fun x hx => hbh x hx
      _ = (D.card : ℝ) * (H * α ^ 2 * K) := by simp
  linarith

/-- **Pointwise `(BH)` forbids small difference-set concentration.**
    If `A ⊂ K` (`|A| = α |K| > 0`) satisfies pointwise `L^∞` `(BH)` with constant `H > 0`
    on `D = (S - S) \ {0}`, and `S ⊂ A` has `|S| ≥ c |A|` (`0 ≤ c`), then
    `|D| / |K| ≥ (c² - c / |A|) / H`. -/
theorem bh_forbids_small_difference_concentration {ι : Type*} (D : Finset ι) (rep : ι → ℝ)
    {S A K α H c : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hH : 0 < H) (hc : 0 ≤ c)
    (hα : A = α * K)
    (hS : c * A ≤ S) (hS1 : 1 ≤ S)
    (hsum : ∑ x ∈ D, rep x = S ^ 2 - S)
    (hbh : ∀ x ∈ D, rep x ≤ H * α ^ 2 * K) :
    (c ^ 2 - c / A) / H ≤ (D.card : ℝ) / K := by
  have hsq : S ^ 2 ≤ S + (D.card : ℝ) * (H * α ^ 2 * K) :=
    bh_card_sq_le D rep hsum hbh
  have hS_sub : (c * A) ^ 2 - c * A ≤ S ^ 2 - S := by
    have hdiff : (S ^ 2 - S) - ((c * A) ^ 2 - c * A) = (S - c * A) * (S + c * A - 1) := by ring
    have h1 : 0 ≤ S - c * A := by linarith
    have h2 : 0 ≤ S + c * A - 1 := by nlinarith
    linarith [mul_nonneg h1 h2]
  have hcomb : (c * A) ^ 2 - c * A ≤ (D.card : ℝ) * (H * α ^ 2 * K) := by linarith
  have hA2 : H * α ^ 2 * K = H * (A ^ 2 / K) := by
    rw [hα]
    field_simp [ne_of_gt hK]
  rw [hA2] at hcomb
  have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hA
  have hHK : 0 < H * A ^ 2 := mul_pos hH hA2_pos
  have hdiv : ((c * A) ^ 2 - c * A) / (H * A ^ 2) ≤ (D.card : ℝ) / K := by
    rw [div_le_div_iff₀ hHK hK]
    have hmul : (D.card : ℝ) * (H * (A ^ 2 / K)) * K = (D.card : ℝ) * (H * A ^ 2) := by
      field_simp [ne_of_gt hK]
    have hle := mul_le_mul_of_nonneg_right hcomb (le_of_lt hK)
    linarith
  have hlhs : ((c * A) ^ 2 - c * A) / (H * A ^ 2) = (c ^ 2 - c / A) / H := by
    field_simp [ne_of_gt hA, ne_of_gt hH]
  rwa [hlhs] at hdiv

/-- Corollary: any carrier `T ⊇ (S - S) \ {0}` of density `α_T = |T| / |K|` must satisfy
    `α_T ≥ (c² - c / |A|) / H` under pointwise `L^∞` `(BH)`. -/
theorem bh_carrier_density_ge {ι : Type*} (D T : Finset ι) (rep : ι → ℝ)
    {S A K α H c : ℝ}
    (hDT : D ⊆ T)
    (hA : 0 < A) (hK : 0 < K) (hH : 0 < H) (hc : 0 ≤ c)
    (hα : A = α * K) (hS : c * A ≤ S) (hS1 : 1 ≤ S)
    (hsum : ∑ x ∈ D, rep x = S ^ 2 - S)
    (hbh : ∀ x ∈ D, rep x ≤ H * α ^ 2 * K) :
    (c ^ 2 - c / A) / H ≤ (T.card : ℝ) / K := by
  have h1 := bh_forbids_small_difference_concentration D rep hA hK hH hc hα hS hS1 hsum hbh
  have hcard : (D.card : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr (card_le_card hDT)
  exact le_trans h1 (div_le_div_of_nonneg_right hcard (le_of_lt hK))

/-- Contrapositive height lower bound: if `|D| ≤ α₀ |K|` (`α₀ > 0`), then pointwise `(BH)`
    forces `H ≥ (c² - c / |A|) / α₀` (explaining `H_diff ≈ 1 / α₀` on thinned sets `S ∩ R_p`
    and `H_diff = Θ(e^u)` on Shao `2611.29676` and asymptotic smooth Behrend shells). -/
theorem bh_height_ge_of_small_diff {ι : Type*} (D : Finset ι) (rep : ι → ℝ)
    {S A K α H c α₀ : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hH : 0 < H) (hc : 0 ≤ c) (hα₀ : 0 < α₀)
    (hα : A = α * K) (hS : c * A ≤ S) (hS1 : 1 ≤ S)
    (hD : (D.card : ℝ) ≤ α₀ * K)
    (hsum : ∑ x ∈ D, rep x = S ^ 2 - S)
    (hbh : ∀ x ∈ D, rep x ≤ H * α ^ 2 * K) :
    (c ^ 2 - c / A) / α₀ ≤ H := by
  have h1 := bh_forbids_small_difference_concentration D rep hA hK hH hc hα hS hS1 hsum hbh
  have h2 : (D.card : ℝ) / K ≤ α₀ := (div_le_iff₀ hK).mpr hD
  have h3 : (c ^ 2 - c / A) / H ≤ α₀ := le_trans h1 h2
  rw [div_le_iff₀ hα₀]
  have h4 := (div_le_iff₀ hH).mp h3
  linarith

/-- Shao (`arXiv:2611.29676`, Lemma 2.2) 1D punctured-circle 3AP ratio bound:
    for `0 ≤ η ≤ 1/4`, `(1 - 3η + 3η² - η²/2) / (1 - η)³ ≤ 1 - η²/4`. -/
theorem shao_1d_3ap_ratio_le {η : ℝ} (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4) :
    (1 - 3 * η + 3 * η ^ 2 - η ^ 2 / 2) / (1 - η) ^ 3 ≤ 1 - η ^ 2 / 4 := by
  have h1 : 0 < 1 - η := by linarith
  have h13 : 0 < (1 - η) ^ 3 := pow_pos h1 3
  rw [div_le_iff₀ h13]
  have hkey : (1 - η ^ 2 / 4) * (1 - η) ^ 3 - (1 - 3 * η + 3 * η ^ 2 - η ^ 2 / 2) =
      η ^ 2 * ((1 / 4 - η) + η * (3 / 4 - 3 * η / 4 + η ^ 2 / 4)) := by ring
  have hterm1 : 0 ≤ 1 / 4 - η := by linarith
  have hterm2 : 0 ≤ 3 / 4 - 3 * η / 4 + η ^ 2 / 4 := by nlinarith
  have hnonneg : 0 ≤ η ^ 2 * ((1 / 4 - η) + η * (3 / 4 - 3 * η / 4 + η ^ 2 / 4)) := by positivity
  linarith

/-- Pointwise `L^∞` `(BH)` caps every `L^p` sifting moment (`p ≥ 1`): if `0 ≤ g x ≤ H` on `s`,
    then `∑ x ∈ s, (g x) ^ p ≤ H ^ (p - 1) * ∑ x ∈ s, g x`. -/
theorem lp_sum_le_of_pointwise_bh {ι : Type*} (s : Finset ι) (g : ι → ℝ) {H : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hg0 : ∀ x ∈ s, 0 ≤ g x) (hgH : ∀ x ∈ s, g x ≤ H) :
    ∑ x ∈ s, (g x) ^ p ≤ H ^ (p - 1) * ∑ x ∈ s, g x := by
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
  conv_lhs => rw [hp_eq, pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg0 x hx) (hgH x hx) (p - 1)) (hg0 x hx)

/-!
## Sublinear-`p` Shao `L^p` barrier (`RES-98`)

Formalizes the universal counting-robust `p = o(u)` barrier for Path 2
(`‖f_A‖_{u / √(log u)} ≥ 1.125`) directly on top of `shao_1d_3ap_ratio_le`:

For the 1D punctured circle `I = [η, 1) ⊂ 𝕋` (`0 < η ≤ 1/4`), its normalized difference
convolution `f_I(x) = |I ∩ (I + x)| / |I|²` equals `(1 - η - |x|) / (1 - η)²` for `|x| ≤ η`
and `(1 - 2η) / (1 - η)²` for `η ≤ |x| ≤ 1/2`. Its exact `L^p` moment (`p ≥ 1`) is the
elementary closed-form expression `shao1DMoment η p`:
`(1-2η)((1-2η)/(1-η)²)^p + (2/(p+1))(1/(1-η)^(p-1) - (1-2η)^(p+1)/(1-η)^(2p))`.

1. `shao_1d_lp_moment_le`: for `0 ≤ η ≤ 1/4`, `1 ≤ p`, `p * η ≤ 1/2`,
   `shao1DMoment η p ≤ 1 + 6 * p ^ 2 * η ^ 3` (and hence `≤ Real.exp (6 * p ^ 2 * η ^ 3)`).
2. `shao_product_3ap_and_lp_bounds`: for the `m`-fold product `A = [η, 1)^m ⊂ 𝕋^m`,
   `Λ₃(A) = (shao1D3APRatio η)^m ≤ exp(-m η² / 4)` while
   `‖f_A‖_p = (shao1DMoment η p)^(m / p) ≤ exp(6 m p η³)`.
3. `shao_lp_barrier_at_sublinear_p`: setting `c = (log u)^(1/8)`, `η = c / u`,
   `m = ⌊u / η⌋`, `p = u / √(log u)`, for every `ε > 0` there exists `u₀` such that for all
   `u ≥ u₀`, `A = [η, 1)^m` has density `μ(A) = (1 - η)^m ∈ [exp(-2u), exp(-u + η)]`,
   3AP ratio `Λ₃(A) ≤ ε`, and `‖f_A‖_p < 9 / 8` (`= 1.125`), permanently sealing the
   counting-robust `p = o(u)` barrier.
-/

/-- Exact closed-form 1D `L^p` moment `𝔼[f_I^p]` of the normalized difference convolution
    `f_I(x) = |I ∩ (I + x)| / |I|²` for `I = [η, 1) ⊂ 𝕋`. -/
noncomputable def shao1DMoment (η p : ℝ) : ℝ :=
  (1 - 2 * η) * ((1 - 2 * η) / (1 - η) ^ 2) ^ p +
    (2 / (p + 1)) * (1 / (1 - η) ^ (p - 1) - (1 - 2 * η) ^ (p + 1) / (1 - η) ^ (2 * p))

/-- Elementary quadratic upper bound `exp z ≤ 1 + z + 2 z²` for all `z ≤ 1`. -/
theorem exp_le_one_add_add_two_sq {z : ℝ} (hz : z ≤ 1) :
    Real.exp z ≤ 1 + z + 2 * z ^ 2 := by
  by_cases h0 : z ≤ 0
  · have h1 : 0 < 1 - z := by linarith
    have hexp : 1 - z ≤ Real.exp (-z) := by
      have := Real.add_one_le_exp (-z)
      linarith
    have hinv : Real.exp z ≤ 1 / (1 - z) := by
      rw [le_div_iff₀ h1]
      have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.exp_pos z))
      have hprod : Real.exp z * Real.exp (-z) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have halg : 1 / (1 - z) ≤ 1 + z + 2 * z ^ 2 := by
      rw [div_le_iff₀ h1]
      have hdiff : (1 + z + 2 * z ^ 2) * (1 - z) - 1 = z ^ 2 * (1 - 2 * z) := by ring
      have hnn : 0 ≤ z ^ 2 * (1 - 2 * z) := by nlinarith
      linarith
    exact le_trans hinv halg
  · have h0' : 0 < z := lt_of_not_ge h0
    have hhalf : 0 < 1 - z / 2 := by linarith
    have hexp : 1 - z / 2 ≤ Real.exp (-(z / 2)) := by
      have := Real.add_one_le_exp (-(z / 2))
      linarith
    have hinv1 : Real.exp (z / 2) ≤ 1 / (1 - z / 2) := by
      rw [le_div_iff₀ hhalf]
      have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.exp_pos (z / 2)))
      have hprod : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    have hsq : Real.exp z ≤ 1 / (1 - z / 2) ^ 2 := by
      have h2 : Real.exp z = (Real.exp (z / 2)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [h2]
      have := sq_le_sq' (by linarith [Real.exp_pos (z / 2), div_pos one_pos hhalf]) hinv1
      simpa [div_pow] using this
    have hhalf2 : 0 < (1 - z / 2) ^ 2 := sq_pos_of_pos hhalf
    have halg : 1 / (1 - z / 2) ^ 2 ≤ 1 + z + 2 * z ^ 2 := by
      rw [div_le_iff₀ hhalf2]
      have hdiff : (1 + z + 2 * z ^ 2) * (1 - z / 2) ^ 2 - 1 =
          (z ^ 2 / 4) * ((1 - z) * (5 - 2 * z)) := by ring
      have h1z : 0 ≤ 1 - z := by linarith
      have h5z : 0 ≤ 5 - 2 * z := by linarith
      have hnn : 0 ≤ (z ^ 2 / 4) * ((1 - z) * (5 - 2 * z)) := by positivity
      linarith
    exact le_trans hsq halg

/-- Pointwise quadratic power bound: for `0 < x`, `0 ≤ p`, and `p * (x - 1) ≤ 1`,
    `x ^ p ≤ 1 + p * (x - 1) + 2 * p ^ 2 * (x - 1) ^ 2`. -/
theorem rpow_le_quadratic {x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p) (hpx : p * (x - 1) ≤ 1) :
    x ^ p ≤ 1 + p * (x - 1) + 2 * p ^ 2 * (x - 1) ^ 2 := by
  have hx_exp : x ≤ Real.exp (x - 1) := by
    have := Real.add_one_le_exp (x - 1)
    linarith
  have h1 : x ^ p ≤ (Real.exp (x - 1)) ^ p :=
    Real.rpow_le_rpow (le_of_lt hx) hx_exp hp
  have h2 : (Real.exp (x - 1)) ^ p = Real.exp (p * (x - 1)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have h3 := exp_le_one_add_add_two_sq hpx
  calc x ^ p ≤ Real.exp (p * (x - 1)) := h2 ▸ h1
    _ ≤ 1 + p * (x - 1) + 2 * (p * (x - 1)) ^ 2 := h3
    _ = 1 + p * (x - 1) + 2 * p ^ 2 * (x - 1) ^ 2 := by ring

/-- Integrated quadratic power bound on `[a, b]` (`0 < a ≤ b`, `0 ≤ p`, `p * (b - 1) ≤ 1`):
    `(b^(p+1) - a^(p+1)) / (p+1) ≤ (b-a) + (p/2)((b-1)² - (a-1)²) + (2p²/3)((b-1)³ - (a-1)³)`. -/
theorem rpow_avg_le_quadratic {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : 0 ≤ p)
    (hpb : p * (b - 1) ≤ 1) :
    (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) ≤
      (b - a) + (p / 2) * ((b - 1) ^ 2 - (a - 1) ^ 2) +
        (2 * p ^ 2 / 3) * ((b - 1) ^ 3 - (a - 1) ^ 3) := by
  let F : ℝ → ℝ := fun x =>
    x + (p / 2) * (x - 1) ^ 2 + (2 * p ^ 2 / 3) * (x - 1) ^ 3 - x ^ (p + 1) / (p + 1)
  have hp1 : p + 1 ≠ 0 := by linarith
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivAt F (1 + p * (x - 1) + 2 * p ^ 2 * (x - 1) ^ 2 - x ^ p) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have h2 : HasDerivAt (fun t : ℝ => (p / 2) * (t - 1) ^ 2) (p * (x - 1)) x := by
      have hd := (((hasDerivAt_id x).sub_const 1).pow 2).const_mul (p / 2)
      have hval : p / 2 * (2 * (x - 1)) = p * (x - 1) := by ring
      simpa [id, hval] using hd
    have h3 : HasDerivAt (fun t : ℝ => (2 * p ^ 2 / 3) * (t - 1) ^ 3)
        (2 * p ^ 2 * (x - 1) ^ 2) x := by
      have hd := (((hasDerivAt_id x).sub_const 1).pow 3).const_mul (2 * p ^ 2 / 3)
      have hval : 2 * p ^ 2 / 3 * (3 * (x - 1) ^ 2) = 2 * p ^ 2 * (x - 1) ^ 2 := by ring
      simpa [id, hval] using hd
    have h4 : HasDerivAt (fun t : ℝ => t ^ (p + 1) / (p + 1)) (x ^ p) x := by
      have hd := ((hasDerivAt_id x).rpow_const (p := p + 1) (Or.inl (ne_of_gt hxpos))).div_const
        (p + 1)
      have hval : (p + 1) * x ^ p / (p + 1) = x ^ p := by field_simp [hp1]
      simpa [id, hval] using hd
    exact ((h1.add h2).add h3).sub h4
  have hmono : MonotoneOn F (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hxpos : 0 < x := lt_of_lt_of_le ha hx'.1
      have hpx : p * (x - 1) ≤ 1 := by nlinarith [hx'.2]
      linarith [rpow_le_quadratic hxpos hp hpx]
  have hle : F a ≤ F b := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [F] at hle
  rw [sub_div]
  linarith

/-- Closed-form 1D `L^p` moment bound for Shao's punctured circle `I = [η, 1) ⊂ 𝕋`:
    for `0 ≤ η ≤ 1/4`, `1 ≤ p`, and `p * η ≤ 1/2`,
    `shao1DMoment η p ≤ 1 + 6 * p ^ 2 * η ^ 3`. -/
theorem shao_1d_lp_moment_le {η p : ℝ} (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4)
    (hp1 : 1 ≤ p) (hpη : p * η ≤ 1 / 2) :
    shao1DMoment η p ≤ 1 + 6 * p ^ 2 * η ^ 3 := by
  set a : ℝ := (1 - 2 * η) / (1 - η) ^ 2
  set b : ℝ := 1 / (1 - η)
  have h1η : 0 < 1 - η := by linarith
  have h12η : 0 < 1 - 2 * η := by linarith
  have ha : 0 < a := div_pos h12η (sq_pos_of_pos h1η)
  have hab : a ≤ b := by
    rw [div_le_div_iff₀ (sq_pos_of_pos h1η) h1η]
    nlinarith
  have hp0 : 0 ≤ p := by linarith
  have hpb : p * (b - 1) ≤ 1 := by
    have hb1 : b - 1 = η / (1 - η) := by
      simp only [b]
      field_simp [ne_of_gt h1η]
      ring
    rw [hb1, mul_div_assoc', div_le_iff₀ h1η]
    linarith
  have hpa : p * (a - 1) ≤ 1 := by nlinarith
  have hmoment_eq : shao1DMoment η p =
      (1 - 2 * η) * a ^ p + 2 * (1 - η) ^ 2 * ((b ^ (p + 1) - a ^ (p + 1)) / (p + 1)) := by
    unfold shao1DMoment
    have hbp : (1 - η) ^ 2 * b ^ (p + 1) = 1 / (1 - η) ^ (p - 1) := by
      simp only [b]
      rw [Real.div_rpow (by norm_num) (le_of_lt h1η), Real.one_rpow,
        one_div, one_div, ← Real.rpow_neg (le_of_lt h1η), ← Real.rpow_neg (le_of_lt h1η),
        ← Real.rpow_natCast (1 - η) 2, ← Real.rpow_add h1η]
      congr 1
      push_cast
      ring
    have hap : (1 - η) ^ 2 * a ^ (p + 1) = (1 - 2 * η) ^ (p + 1) / (1 - η) ^ (2 * p) := by
      simp only [a]
      rw [Real.div_rpow (le_of_lt h12η) (le_of_lt (sq_pos_of_pos h1η)),
        ← Real.rpow_natCast (1 - η) 2, ← Real.rpow_mul (le_of_lt h1η)]
      push_cast
      rw [mul_div_assoc', div_eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos h1η _))
        (ne_of_gt (Real.rpow_pos_of_pos h1η _))]
      have : (1 - η) ^ (2 : ℝ) * (1 - 2 * η) ^ (p + 1) * (1 - η) ^ (2 * p) =
          (1 - 2 * η) ^ (p + 1) * ((1 - η) ^ (2 : ℝ) * (1 - η) ^ (2 * p)) := by ring
      rw [this, ← Real.rpow_add h1η]
      congr 2
      ring
    have hsub : 2 * (1 - η) ^ 2 * ((b ^ (p + 1) - a ^ (p + 1)) / (p + 1)) =
        (2 / (p + 1)) * ((1 - η) ^ 2 * b ^ (p + 1) - (1 - η) ^ 2 * a ^ (p + 1)) := by ring
    rw [hsub, hbp, hap]
  rw [hmoment_eq]
  have h1 := rpow_le_quadratic ha hp0 hpa
  have h2 := rpow_avg_le_quadratic ha hab hp0 hpb
  have hcomb : (1 - 2 * η) * a ^ p + 2 * (1 - η) ^ 2 * ((b ^ (p + 1) - a ^ (p + 1)) / (p + 1)) ≤
      (1 - 2 * η) * (1 + p * (a - 1) + 2 * p ^ 2 * (a - 1) ^ 2) +
        2 * (1 - η) ^ 2 * ((b - a) + (p / 2) * ((b - 1) ^ 2 - (a - 1) ^ 2) +
          (2 * p ^ 2 / 3) * ((b - 1) ^ 3 - (a - 1) ^ 3)) := by
    have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt h12η)
    have hm2 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (1 - η) ^ 2)
    linarith
  have halg : (1 - 2 * η) * (1 + p * (a - 1) + 2 * p ^ 2 * (a - 1) ^ 2) +
        2 * (1 - η) ^ 2 * ((b - a) + (p / 2) * ((b - 1) ^ 2 - (a - 1) ^ 2) +
          (2 * p ^ 2 / 3) * ((b - 1) ^ 3 - (a - 1) ^ 3)) =
      1 + 2 * p ^ 2 * (η ^ 3 * (2 - 3 * η) / (3 * (1 - η) ^ 4)) := by
    simp only [a, b]
    field_simp [ne_of_gt h1η]
    ring
  rw [halg] at hcomb
  have hrat : η ^ 3 * (2 - 3 * η) / (3 * (1 - η) ^ 4) ≤ 3 * η ^ 3 := by
    have hden : 0 < 3 * (1 - η) ^ 4 := by positivity
    rw [div_le_iff₀ hden]
    have h4 : (3 / 4 : ℝ) ^ 4 ≤ (1 - η) ^ 4 := by
      gcongr
      linarith
    have hcoef : 2 - 3 * η ≤ 9 * (1 - η) ^ 4 := by nlinarith
    have hη3 : 0 ≤ η ^ 3 := by positivity
    nlinarith
  nlinarith

/-- Non-asymptotic `m`-fold product bounds for Shao's `A = [η, 1)^m ⊂ 𝕋^m`:
    both the 3AP ratio `Λ₃(A) ≤ exp(-m η² / 4)` and the `L^p` norm
    `‖f_A‖_p = (shao1DMoment η p)^(m / p) ≤ exp(6 m p η³)` hold simultaneously. -/
theorem shao_product_3ap_and_lp_bounds {η p : ℝ} (m : ℕ)
    (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4) (hp1 : 1 ≤ p) (hpη : p * η ≤ 1 / 2) :
    ((1 - 3 * η + 3 * η ^ 2 - η ^ 2 / 2) / (1 - η) ^ 3) ^ m ≤
        Real.exp (-((m : ℝ) * η ^ 2 / 4)) ∧
      (shao1DMoment η p) ^ ((m : ℝ) / p) ≤ Real.exp (6 * (m : ℝ) * p * η ^ 3) := by
  constructor
  · have h3ap := shao_1d_3ap_ratio_le hη0 hη4
    have h1η : 0 < 1 - η := by linarith
    have hnn : 0 ≤ (1 - 3 * η + 3 * η ^ 2 - η ^ 2 / 2) / (1 - η) ^ 3 := by
      refine div_nonneg ?_ (pow_nonneg (le_of_lt h1η) 3)
      nlinarith
    have hexp1 : 1 - η ^ 2 / 4 ≤ Real.exp (-(η ^ 2 / 4)) := by
      have := Real.add_one_le_exp (-(η ^ 2 / 4))
      linarith
    have hpow := pow_le_pow_left₀ hnn (le_trans h3ap hexp1) m
    rw [← Real.exp_nat_mul] at hpow
    have heq : (m : ℝ) * -(η ^ 2 / 4) = -((m : ℝ) * η ^ 2 / 4) := by ring
    rwa [heq] at hpow
  · have hmom := shao_1d_lp_moment_le hη0 hη4 hp1 hpη
    have hexp1 : 1 + 6 * p ^ 2 * η ^ 3 ≤ Real.exp (6 * p ^ 2 * η ^ 3) := by
      have := Real.add_one_le_exp (6 * p ^ 2 * η ^ 3)
      linarith
    have h1η : 0 < 1 - η := by linarith
    have h12η : 0 < 1 - 2 * η := by linarith
    have hmom_nn : 0 ≤ shao1DMoment η p := by
      unfold shao1DMoment
      have hterm1 : 0 ≤ (1 - 2 * η) * ((1 - 2 * η) / (1 - η) ^ 2) ^ p := by
        refine mul_nonneg (le_of_lt h12η) (Real.rpow_nonneg ?_ p)
        exact div_nonneg (le_of_lt h12η) (sq_nonneg _)
      have hterm2 : 0 ≤ 1 / (1 - η) ^ (p - 1) - (1 - 2 * η) ^ (p + 1) / (1 - η) ^ (2 * p) := by
        rw [sub_nonneg, div_le_div_iff₀ (Real.rpow_pos_of_pos h1η _) (Real.rpow_pos_of_pos h1η _)]
        have h1 : (1 - 2 * η) ^ (p + 1) ≤ (1 - η) ^ (p + 1) :=
          Real.rpow_le_rpow (le_of_lt h12η) (by linarith) (by linarith)
        have h2 : (1 - η) ^ (p + 1) * (1 - η) ^ (p - 1) = (1 - η) ^ (2 * p) := by
          rw [← Real.rpow_add h1η]
          congr 1
          ring
        nlinarith [Real.rpow_pos_of_pos h1η (p - 1)]
      exact add_nonneg hterm1 (mul_nonneg (by positivity) hterm2)
    have hp0 : 0 < p := by linarith
    have hmp0 : 0 ≤ (m : ℝ) / p := div_nonneg (Nat.cast_nonneg m) (le_of_lt hp0)
    have hrpow := Real.rpow_le_rpow hmom_nn (le_trans hmom hexp1) hmp0
    rw [← Real.exp_mul] at hrpow
    have heq : 6 * p ^ 2 * η ^ 3 * ((m : ℝ) / p) = 6 * (m : ℝ) * p * η ^ 3 := by
      field_simp [ne_of_gt hp0]
    rwa [heq] at hrpow

/-- **Universal counting-robust `p = o(u)` barrier (`shao_lp_barrier_at_sublinear_p`).**
    For every `ε > 0`, there exists `u₀` such that for all `u ≥ u₀`, Shao's punctured-torus
    product `A = [η, 1)^m` with `c = (log u)^(1/8)`, `η = c / u`, `m = ⌊u / η⌋`, and
    `p = u / √(log u)` satisfies:
    1. `0 < η ≤ 1/4`, `1 ≤ p`, and `p * η ≤ 1/2`,
    2. density `μ(A) = (1 - η)^m ∈ [exp(-2u), exp(-u + η)]`,
    3. 3AP ratio `Λ₃(A) = (shao1D3APRatio η)^m ≤ ε` (tending to `0`), and
    4. `‖f_A‖_p = (shao1DMoment η p)^(m / p) < 9 / 8` (`= 1.125`, tending to `1`).
    Hence no counting-robust inequality (holding for `Λ₃(A) ≤ ε`) can prove
    `‖f_A‖_{u / √(log u)} ≥ 1.125`. -/
theorem shao_lp_barrier_at_sublinear_p {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℝ, ∀ u ≥ u₀,
      let c := (Real.log u) ^ ((1 : ℝ) / 8)
      let η := c / u
      let m := Nat.floor (u / η)
      let p := u / Real.sqrt (Real.log u)
      0 < η ∧ η ≤ 1 / 4 ∧ 1 ≤ p ∧ p * η ≤ 1 / 2 ∧
        Real.exp (-2 * u) ≤ (1 - η) ^ m ∧
        (1 - η) ^ m ≤ Real.exp (-u + η) ∧
        ((1 - 3 * η + 3 * η ^ 2 - η ^ 2 / 2) / (1 - η) ^ 3) ^ m ≤ ε ∧
        (shao1DMoment η p) ^ ((m : ℝ) / p) < 9 / 8 := by
  let L₁ : ℝ := max (108 ^ 4 : ℝ) ((8 * max 1 (Real.log (1 / ε))) ^ 8)
  refine ⟨Real.exp L₁, fun u hu => ?_⟩
  have hL₁_ge : (108 ^ 4 : ℝ) ≤ L₁ := le_max_left _ _
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos L₁) hu
  have hL_ge : L₁ ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos L₁) hu
    rwa [Real.log_exp] at this
  set L : ℝ := Real.log u
  have hL_108 : (108 ^ 4 : ℝ) ≤ L := le_trans hL₁_ge hL_ge
  have hL_1 : 1 ≤ L := by linarith only [hL_108]
  have hL_pos : 0 < L := by linarith only [hL_1]
  have hu_ge_4L : 4 * L ≤ u := by
    have h1 : 1 + L / 2 ≤ Real.exp (L / 2) := by
      have := Real.add_one_le_exp (L / 2)
      linarith only [this]
    have h2 : (1 + L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 :=
      sq_le_sq' (by linarith only [Real.exp_pos (L / 2), hL_pos]) h1
    have h3 : (Real.exp (L / 2)) ^ 2 = u := by
      rw [sq, ← Real.exp_add]
      have : L / 2 + L / 2 = L := by ring
      rw [this, Real.exp_log hu_pos]
    nlinarith only [h2, h3, hL_108]
  set c : ℝ := L ^ ((1 : ℝ) / 8)
  set η : ℝ := c / u
  set m : ℕ := Nat.floor (u / η)
  set p : ℝ := u / Real.sqrt L
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hL_pos _
  have hc_le_L : c ≤ L := by
    calc c = L ^ ((1 : ℝ) / 8) := rfl
      _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_1 (by norm_num)
      _ = L := Real.rpow_one L
  have hη_pos : 0 < η := div_pos hc_pos hu_pos
  have hη4 : η ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hu_pos (by norm_num)]
    linarith only [hc_le_L, hu_ge_4L]
  have hsqrt_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsqrt_le_L : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left (le_of_lt hL_pos)]
    nlinarith only [hL_1]
  have hp1 : 1 ≤ p := by
    rw [one_le_div hsqrt_pos]
    linarith only [hsqrt_le_L, hu_ge_4L, hL_pos]
  have hL14_ge : (108 : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
    have h108 : ((108 : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = 108 := by
      rw [← Real.rpow_natCast (108 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← h108]
    exact Real.rpow_le_rpow (by positivity) hL_108 (by norm_num)
  have hc_sq : c ^ 2 = L ^ ((1 : ℝ) / 4) := by
    simp only [c, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (le_of_lt hL_pos)]
    norm_num
  have hpη_eq : p * η = c / Real.sqrt L := by
    simp only [p, η]
    field_simp [ne_of_gt hu_pos, ne_of_gt hsqrt_pos]
  have hpη : p * η ≤ 1 / 2 := by
    rw [hpη_eq, div_le_div_iff₀ hsqrt_pos (by norm_num)]
    have hsq : (2 * c) ^ 2 ≤ (Real.sqrt L) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hL_pos), mul_pow, hc_sq]
      set t : ℝ := L ^ ((1 : ℝ) / 4)
      have hL_eq : L = t ^ 4 := by
        simp only [t, ← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt hL_pos)]
        norm_num
      rw [hL_eq]
      have ht2 : 108 * t ≤ t ^ 2 := by nlinarith only [hL14_ge]
      have ht4 : t ^ 2 ≤ t ^ 4 := by nlinarith only [ht2, hL14_ge]
      linarith only [ht2, ht4, hL14_ge]
    nlinarith only [hsq, hsqrt_pos, hc_pos]
  have huη_ge : 2 ≤ u / η := by
    rw [le_div_iff₀ hη_pos]
    nlinarith only [hη4, hu_ge_4L, hL_1]
  have hm_le : (m : ℝ) ≤ u / η := Nat.floor_le (by linarith only [huη_ge])
  have hm_gt : u / η - 1 < (m : ℝ) := Nat.sub_one_lt_floor (u / η)
  have hm_ge : u / (2 * η) ≤ (m : ℝ) := by
    have : u / (2 * η) = (u / η) / 2 := by ring
    linarith only [this, hm_gt, huη_ge]
  have h1η_pos : 0 < 1 - η := by linarith only [hη4]
  have hdens_lo : Real.exp (-2 * u) ≤ (1 - η) ^ m := by
    have h1 : Real.exp (-2 * η) ≤ 1 - η := by
      have hexp2 : 1 + 2 * η ≤ Real.exp (2 * η) := by
        have := Real.add_one_le_exp (2 * η)
        linarith only [this]
      have hmul : 1 ≤ (1 - η) * (1 + 2 * η) := by nlinarith only [hη_pos, hη4]
      have hmul2 : 1 ≤ (1 - η) * Real.exp (2 * η) :=
        le_trans hmul (mul_le_mul_of_nonneg_left hexp2 (le_of_lt h1η_pos))
      have hprod : Real.exp (-2 * η) * Real.exp (2 * η) = 1 := by
        rw [← Real.exp_add]
        have : -2 * η + 2 * η = 0 := by ring
        rw [this, Real.exp_zero]
      have hmul3 := mul_le_mul_of_nonneg_left hmul2 (le_of_lt (Real.exp_pos (-2 * η)))
      have hcomm : Real.exp (-2 * η) * ((1 - η) * Real.exp (2 * η)) =
          (1 - η) * (Real.exp (-2 * η) * Real.exp (2 * η)) := by ring
      rw [mul_one, hcomm, hprod, mul_one] at hmul3
      exact hmul3
    have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 m
    rw [← Real.exp_nat_mul] at hpow
    have hexp_le : Real.exp (-2 * u) ≤ Real.exp ((m : ℝ) * (-2 * η)) := by
      apply Real.exp_le_exp.mpr
      have : (m : ℝ) * η ≤ u := (le_div_iff₀ hη_pos).mp hm_le
      linarith only [this]
    exact le_trans hexp_le hpow
  have hdens_hi : (1 - η) ^ m ≤ Real.exp (-u + η) := by
    have h1 : 1 - η ≤ Real.exp (-η) := by
      have := Real.add_one_le_exp (-η)
      linarith only [this]
    have hpow := pow_le_pow_left₀ (le_of_lt h1η_pos) h1 m
    rw [← Real.exp_nat_mul] at hpow
    have hexp_le : Real.exp ((m : ℝ) * (-η)) ≤ Real.exp (-u + η) := by
      apply Real.exp_le_exp.mpr
      have : u - η ≤ (m : ℝ) * η := by
        have := mul_le_mul_of_nonneg_right (le_of_lt hm_gt) (le_of_lt hη_pos)
        have hmul : (u / η - 1) * η = u - η := by field_simp [ne_of_gt hη_pos]
        linarith only [this, hmul]
      linarith only [this]
    exact le_trans hpow hexp_le
  have ⟨h3ap, hlp⟩ := shao_product_3ap_and_lp_bounds m (le_of_lt hη_pos) hη4 hp1 hpη
  have h3ap_eps : ((1 - 3 * η + 3 * η ^ 2 - η ^ 2 / 2) / (1 - η) ^ 3) ^ m ≤ ε := by
    have hc_ge : 8 * max 1 (Real.log (1 / ε)) ≤ c := by
      have hM : 0 ≤ 8 * max 1 (Real.log (1 / ε)) := by positivity
      have hL_M : (8 * max 1 (Real.log (1 / ε))) ^ 8 ≤ L :=
        le_trans (le_max_right _ _) hL_ge
      have hpow8 : ((8 * max 1 (Real.log (1 / ε))) ^ 8) ^ ((1 : ℝ) / 8) =
          8 * max 1 (Real.log (1 / ε)) := by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hM]
        norm_num
      rw [← hpow8]
      exact Real.rpow_le_rpow (by positivity) hL_M (by norm_num)
    have hlog_le : Real.log (1 / ε) ≤ c / 8 := by
      have := le_max_right 1 (Real.log (1 / ε))
      linarith only [this, hc_ge]
    have hmη2 : c / 8 ≤ (m : ℝ) * η ^ 2 / 4 := by
      have h1 : u * η / 2 ≤ (m : ℝ) * η ^ 2 := by
        have := mul_le_mul_of_nonneg_right hm_ge (sq_nonneg η)
        have hmul : u / (2 * η) * η ^ 2 = u * η / 2 := by field_simp [ne_of_gt hη_pos]
        linarith only [this, hmul]
      have h2 : u * η = c := by
        simp only [η]
        field_simp [ne_of_gt hu_pos]
      linarith only [h1, h2]
    have hexp_eps : Real.exp (-((m : ℝ) * η ^ 2 / 4)) ≤ ε := by
      have hneg : -((m : ℝ) * η ^ 2 / 4) ≤ Real.log ε := by
        have : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
        linarith only [this, hlog_le, hmη2]
      calc Real.exp (-((m : ℝ) * η ^ 2 / 4)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr hneg
        _ = ε := Real.exp_log hε
    exact le_trans h3ap hexp_eps
  have hlp_lt : (shao1DMoment η p) ^ ((m : ℝ) / p) < 9 / 8 := by
    have h6_eq : 6 * (m : ℝ) * p * η ^ 3 ≤ 6 / L ^ ((1 : ℝ) / 4) := by
      have hmη : (m : ℝ) * η ≤ u := (le_div_iff₀ hη_pos).mp hm_le
      have h1 : 6 * (m : ℝ) * p * η ^ 3 ≤ 6 * u * p * η ^ 2 := by
        have ha1 : 6 * (m : ℝ) * p * η ^ 3 = (6 * p * η ^ 2) * ((m : ℝ) * η) := by ring
        have ha2 : 6 * u * p * η ^ 2 = (6 * p * η ^ 2) * u := by ring
        rw [ha1, ha2]
        exact mul_le_mul_of_nonneg_left hmη (by positivity)
      have h2 : 6 * u * p * η ^ 2 = 6 * c ^ 2 / Real.sqrt L := by
        simp only [p, η]
        field_simp [ne_of_gt hu_pos, ne_of_gt hsqrt_pos]
      have h3 : 6 * c ^ 2 / Real.sqrt L = 6 / L ^ ((1 : ℝ) / 4) := by
        rw [hc_sq, Real.sqrt_eq_rpow]
        have hmul : L ^ ((1 : ℝ) / 2) = L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hL_pos]
          norm_num
        rw [hmul]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 4))]
      linarith only [h1, h2, h3]
    have h6_le : 6 / L ^ ((1 : ℝ) / 4) ≤ 1 / 18 := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _) (by norm_num)]
      linarith only [hL14_ge]
    have hexp_lt : Real.exp (1 / 18 : ℝ) < 9 / 8 := by
      have hle := exp_le_one_add_add_two_sq (z := 1 / 18) (by norm_num)
      linarith only [hle]
    exact lt_of_le_of_lt (le_trans hlp (Real.exp_le_exp.mpr (le_trans h6_eq h6_le))) hexp_lt
  exact ⟨hη_pos, hη4, hp1, hpη, hdens_lo, hdens_hi, h3ap_eps, hlp_lt⟩

end Erdos142Lean.KelleyMeka.BHConcentration
