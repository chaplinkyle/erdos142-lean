/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.WeightedUnbalancing
import Erdos142Lean.ForMathlib.Fourier.MomentComparison

/-!
# Hölder lifting against a positive-definite weight

The global Kelley–Meka step compares convolution and autocorrelation moments through Fourier
analysis: `∑ |f ∗ f|^(2m) ≤ ∑ |f ∘ f|^(2m)`. Relative to a Bohr set the moments have to be
weighted by `ν = λ ∘ λ` (e.g. `λ = 1_{B'}`). This file proves the weighted comparison in
physical space, with no loss:

  `|∑_c (λ ∘ λ)(c) (F ∗ F)(c)^k| ≤ ∑_x (λ ∘ λ)(x) (F ∘ F)(x)^k`

(`abs_sum_autocorrR_mul_convR_pow_le`)
for all real `λ, F` and every `k`. The left side is `∑_{w ∈ G^k} P(w) Q(w)` with
`P(w) = ∑_s λ(s) ∏ᵢ F(s - wᵢ)` and `Q(w) = ∑_t λ(t) ∏ᵢ F(wᵢ - t)`, and Cauchy–Schwarz applies
because `∑ P² = ∑ Q² = ∑_x (λ ∘ λ)(x) (F ∘ F)(x)^k`.

Combined with Hölder on a set `C` where `λ ∘ λ ≥ τ` (`relative_holder_lift`):
`τ |∑_{c ∈ C} (F ∗ F)(c)|^(2m+2) ≤ |C|^(2m+1) ∑_x (λ ∘ λ)(x) (F ∘ F)(x)^(2m+2)`. With `C = 2·A'`
this is the relative form of `Erdos142Lean.KelleyMeka.holder_balancedAutocorr`.

## References

* Z. Kelley, R. Meka, *Strong bounds for 3-progressions*, FOCS 2023.
* T. F. Bloom, O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essent. Number Theory 2 (2023).
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
/-- `(∑_w g(w))^k = ∑_{w ∈ G^k} ∏ᵢ g(wᵢ)`. -/
lemma sum_pow_eq_sum_prod (g : G → ℝ) (k : ℕ) :
    (∑ w, g w) ^ k = ∑ w : Fin k → G, ∏ i, g (w i) := by
  rw [← Fin.prod_const, Fintype.prod_sum]

/-- `∑_{s, s'} λ(s) λ(s') A(s' - s)^k = ∑_x (λ ∘ λ)(x) A(x)^k`. -/
lemma sum_sum_mul_pow_sub (l A : G → ℝ) (k : ℕ) :
    ∑ s, ∑ s', l s * l s' * A (s' - s) ^ k = ∑ x, autocorrR l x * A x ^ k := by
  simp only [autocorrR, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Fintype.sum_equiv (Equiv.subRight s) _ _ fun s' => by
    simp only [Equiv.subRight_apply, add_sub_cancel]

/-- `∑_{w ∈ G^k} (∑_s λ(s) ∏ᵢ F(s - wᵢ))² = ∑_x (λ ∘ λ)(x) (F ∘ F)(x)^k`. -/
lemma sum_P_sq (l F : G → ℝ) (k : ℕ) :
    ∑ w : Fin k → G, (∑ s, l s * ∏ i, F (s - w i)) ^ 2 =
      ∑ x, autocorrR l x * autocorrR F x ^ k := by
  rw [← sum_sum_mul_pow_sub]
  have hin : ∀ s s', ∑ w, F (s - w) * F (s' - w) = autocorrR F (s' - s) := by
    intro s s'
    rw [autocorrR]
    exact Fintype.sum_equiv (Equiv.subLeft s) _ _ fun w => by
      simp only [Equiv.subLeft_apply]; congr 1; abel_nf
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [← hin, sum_pow_eq_sum_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- `∑_{w ∈ G^k} (∑_t λ(t) ∏ᵢ F(wᵢ - t))² = ∑_x (λ ∘ λ)(x) (F ∘ F)(x)^k`. -/
lemma sum_Q_sq (l F : G → ℝ) (k : ℕ) :
    ∑ w : Fin k → G, (∑ t, l t * ∏ i, F (w i - t)) ^ 2 =
      ∑ x, autocorrR l x * autocorrR F x ^ k := by
  rw [← sum_sum_mul_pow_sub]
  have hin : ∀ t t', ∑ w, F (w - t) * F (w - t') = autocorrR F (t' - t) := by
    intro t t'
    rw [autocorrR]
    exact Fintype.sum_equiv (Equiv.subRight t') _ _ fun w => by
      simp only [Equiv.subRight_apply]; rw [mul_comm]; congr 2; abel
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [← hin, sum_pow_eq_sum_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- `∑_c (λ ∘ λ)(c) (F ∗ F)(c)^k = ∑_{w ∈ G^k} P(w) Q(w)` (see the module docstring). -/
lemma sum_autocorrR_mul_convR_pow_eq (l F : G → ℝ) (k : ℕ) :
    ∑ c, autocorrR l c * convR F c ^ k =
      ∑ w : Fin k → G, (∑ s, l s * ∏ i, F (s - w i)) * (∑ t, l t * ∏ i, F (w i - t)) := by
  rw [← sum_sum_mul_pow_sub]
  have hin : ∀ s t, ∑ w, F (s - w) * F (w - t) = convR F (s - t) := by
    intro s t
    rw [convR]
    exact Fintype.sum_equiv (Equiv.subLeft s) _ _ fun w => by
      simp only [Equiv.subLeft_apply]; congr 2; abel
  simp_rw [Finset.sum_mul_sum]
  conv_rhs => arg 2; ext w; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hin, sum_pow_eq_sum_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- **Weighted moment comparison.**
`|∑_c (λ ∘ λ)(c) (F ∗ F)(c)^k| ≤ ∑_x (λ ∘ λ)(x) (F ∘ F)(x)^k`. -/
theorem abs_sum_autocorrR_mul_convR_pow_le (l F : G → ℝ) (k : ℕ) :
    |∑ c, autocorrR l c * convR F c ^ k| ≤ ∑ x, autocorrR l x * autocorrR F x ^ k := by
  have hW := sum_autocorrR_mul_pow_nonneg F l k
  have cs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun w : Fin k → G => ∑ s, l s * ∏ i, F (s - w i))
    (fun w => ∑ t, l t * ∏ i, F (w i - t))
  rw [sum_P_sq, sum_Q_sq, ← sum_autocorrR_mul_convR_pow_eq, ← sq_abs] at cs
  exact (sq_le_sq₀ (abs_nonneg _) hW).1 (cs.trans_eq (by ring))

/-- **Relative Hölder lifting.** If `λ ≥ 0` and `λ ∘ λ ≥ τ` on `C`, then
`τ |∑_{c ∈ C} (F ∗ F)(c)|^(2m+2) ≤ |C|^(2m+1) ∑_x (λ ∘ λ)(x) (F ∘ F)(x)^(2m+2)`. -/
theorem relative_holder_lift (l F : G → ℝ) (hl : ∀ x, 0 ≤ l x) (C : Finset G) {τ : ℝ}
    (hν : ∀ c ∈ C, τ ≤ autocorrR l c) (m : ℕ) :
    τ * |∑ c ∈ C, convR F c| ^ (2 * m + 2) ≤
      (C.card : ℝ) ^ (2 * m + 1) * ∑ x, autocorrR l x * autocorrR F x ^ (2 * m + 2) := by
  have hν0 : ∀ x, 0 ≤ autocorrR l x := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hl y) (hl _)
  have hev : Even (2 * m + 2) := ⟨m + 1, by ring⟩
  have h1 : |∑ c ∈ C, convR F c| ^ (2 * m + 2) ≤
      (C.card : ℝ) ^ (2 * m + 1) * ∑ c ∈ C, |convR F c| ^ (2 * m + 2) := by
    calc |∑ c ∈ C, convR F c| ^ (2 * m + 2) ≤ (∑ c ∈ C, |convR F c|) ^ (2 * m + 2) :=
          pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
      _ ≤ _ := pow_sum_le_card_mul_sum_pow (fun _ _ => abs_nonneg _) _
  have h2 : ∑ c ∈ C, autocorrR l c * convR F c ^ (2 * m + 2) ≤
      ∑ x, autocorrR l x * autocorrR F x ^ (2 * m + 2) := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_sum_autocorrR_mul_convR_pow_le l F _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
      mul_nonneg (hν0 x) (hev.pow_nonneg _)
  rcases le_or_gt τ 0 with hτ | hτ
  · have : 0 ≤ (C.card : ℝ) ^ (2 * m + 1) * ∑ x, autocorrR l x * autocorrR F x ^ (2 * m + 2) :=
      mul_nonneg (by positivity) (sum_autocorrR_mul_pow_nonneg F l _)
    nlinarith [pow_nonneg (abs_nonneg (∑ c ∈ C, convR F c)) (2 * m + 2)]
  have h3 : τ * ∑ c ∈ C, |convR F c| ^ (2 * m + 2) ≤
      ∑ c ∈ C, autocorrR l c * convR F c ^ (2 * m + 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c hc => ?_
    rw [hev.pow_abs]
    exact mul_le_mul_of_nonneg_right (hν c hc) (hev.pow_nonneg _)
  have hC : (0 : ℝ) ≤ (C.card : ℝ) ^ (2 * m + 1) := by positivity
  calc τ * |∑ c ∈ C, convR F c| ^ (2 * m + 2)
      ≤ τ * ((C.card : ℝ) ^ (2 * m + 1) * ∑ c ∈ C, |convR F c| ^ (2 * m + 2)) :=
        mul_le_mul_of_nonneg_left h1 hτ.le
    _ = (C.card : ℝ) ^ (2 * m + 1) * (τ * ∑ c ∈ C, |convR F c| ^ (2 * m + 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h2) hC

end Erdos142Lean.KelleyMeka
