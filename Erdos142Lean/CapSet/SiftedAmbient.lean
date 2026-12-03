/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.Chang
import Erdos142Lean.ForMathlib.Fourier.ThreeAP

/-!
# Measured (non-Bohr) ambients (`docs/BIGJUMP_GENERAL.md` §59)

* `exp_le_renyi`, `chang_renyi`: **Chang's bound for an arbitrary probability weight, in
  Rényi-2 form.** If `w ≥ 0`, `∑ w = 1` and `‖∑ₓ w(x) γ(x)‖ ≥ δ` on a dissociated `Λ`, then
  `δ² |Λ| ≤ 2 log (|G| ∑ w²)`. No Bohr structure is assumed: this is the information cost of any
  window that sees `Λ`.
* `chang_minentropy`: the same with `w ≤ M` and cost `log (|G| M)`.
* `fhat_shift_sub`, `sum_shift_parseval`: **almost-periods in Fourier space.**
  `∑_ψ ‖ψ(t) - 1‖² ‖f̂(ψ)‖² = |G| ∑ₓ ‖f(x - t) - f(x)‖²`.
* `norm_sub_one_sq`, `re_sum_eq`: on the unit circle `‖z - 1‖² = 2 - 2 Re z`, so
  `Re ∑_{t∈T} ψ(t) = |T| - ½ ∑_{t∈T} ‖ψ(t) - 1‖²`.
* `sum_filter_lt_half_le`: Markov step: `∑_{r < 1/2} p ≤ 2 ∑ p (1 - r)` for `p ≥ 0`, `r ≤ 1`.
* `sum_mul_le_split`: level split `∑ a b ≤ ∑_{b ≥ t} a + t ∑ a` for `a ≥ 0`, `b ≤ 1`, `t ≥ 0`.
* `cumulative_cost_le`, `measured_iteration_cost_le`: bookkeeping for an iteration whose `j`-th
  step costs `c + j b` (new information plus a charge for accumulated structure): `n` steps with
  `α σⁿ ≤ 1` cost at most `S c + S² b / 2`, `S = log (1/α) / log σ`.
-/

namespace Erdos142Lean.CapSet.SiftedAmbient

open Finset Real ComplexConjugate Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Rényi-2 Chang, exponential form.** -/
theorem exp_le_renyi (w : G → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    {Λ : Finset (AddChar G ℂ)} (hΛ : Dissociated Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ γ ∈ Λ, δ ≤ ‖∑ x, (w x : ℂ) * γ x‖) :
    exp (δ ^ 2 / 2 * Λ.card) ≤ Fintype.card G * ∑ x, w x ^ 2 := by
  classical
  set s : AddChar G ℂ → ℂ := fun γ => ∑ x, (w x : ℂ) * γ x with hs
  let c : AddChar G ℂ → ℂ := fun γ => if s γ = 0 then 1 else conj (s γ) / (‖s γ‖ : ℂ)
  have hc : ∀ γ, ‖c γ‖ = 1 := by
    intro γ
    by_cases h : s γ = 0
    · simp [c, h]
    · have : ‖s γ‖ ≠ 0 := norm_ne_zero_iff.2 h
      simp only [c, h, if_false, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
      exact div_self this
  have hcs : ∀ γ, (c γ * s γ).re = ‖s γ‖ := by
    intro γ
    by_cases h : s γ = 0
    · simp [c, h]
    · have : (‖s γ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
      simp only [c, h, if_false]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self this, mul_one,
        Complex.ofReal_re]
  set F : G → ℝ := fun x => ∑ γ ∈ Λ, (c γ * γ x).re with hF
  have hsumF : δ * Λ.card ≤ ∑ x, w x * F x := by
    have : ∑ x, w x * F x = ∑ γ ∈ Λ, ‖s γ‖ := by
      simp only [hF, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← hcs γ, hs, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show c γ * ((w x : ℂ) * γ x) = (w x : ℂ) * (c γ * γ x) by ring, Complex.re_ofReal_mul]
    rw [this]
    have := Finset.card_nsmul_le_sum Λ (fun γ => ‖s γ‖) δ fun γ hγ => hspec γ hγ
    rw [nsmul_eq_mul] at this
    linarith
  have hjensen := (convexOn_exp).map_sum_le (t := Finset.univ) (w := w)
    (p := fun x => δ / 2 * F x) (fun x _ => hw0 x) hw1 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun x => exp (δ / 2 * F x))
  have hsq : ∀ x, exp (δ / 2 * F x) ^ 2 = exp (δ * F x) := by
    intro x; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hsq] at hcs2
  have hrudin : ∑ x, exp (δ * F x) ≤ Fintype.card G * exp (δ ^ 2 / 2 * Λ.card) := by
    simp only [hF]; exact sum_exp_le_of_dissociated hΛ c hc δ
  have h1 : δ ^ 2 / 2 * Λ.card ≤ ∑ x, w x * (δ / 2 * F x) := by
    have : ∑ x, w x * (δ / 2 * F x) = δ / 2 * ∑ x, w x * F x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this]
    nlinarith
  have hE : exp (δ ^ 2 * Λ.card) ≤ (∑ x, w x ^ 2) *
      (Fintype.card G * exp (δ ^ 2 / 2 * Λ.card)) := by
    have hpos : 0 ≤ exp (δ ^ 2 / 2 * Λ.card) := (exp_pos _).le
    calc exp (δ ^ 2 * Λ.card) = exp (δ ^ 2 / 2 * Λ.card) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (∑ x, w x * exp (δ / 2 * F x)) ^ 2 := by
          gcongr
          exact (exp_le_exp.2 h1).trans hjensen
      _ ≤ _ := hcs2
      _ ≤ _ := by gcongr
  have hsplit : exp (δ ^ 2 * Λ.card) = exp (δ ^ 2 / 2 * Λ.card) * exp (δ ^ 2 / 2 * Λ.card) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit] at hE
  have hp := exp_pos (δ ^ 2 / 2 * Λ.card)
  nlinarith

/-- **Chang's bound for any probability weight (Rényi-2 cost).** -/
theorem chang_renyi (w : G → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1)
    {Λ : Finset (AddChar G ℂ)} (hΛ : Dissociated Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ γ ∈ Λ, δ ≤ ‖∑ x, (w x : ℂ) * γ x‖) :
    δ ^ 2 * Λ.card ≤ 2 * log (Fintype.card G * ∑ x, w x ^ 2) := by
  have h := exp_le_renyi w hw0 hw1 hΛ hδ hspec
  have hpos : 0 < (Fintype.card G : ℝ) * ∑ x, w x ^ 2 := (exp_pos _).trans_le h
  have := (Real.le_log_iff_exp_le hpos).2 h
  linarith

/-- **Chang's bound for any probability weight (min-entropy cost).** -/
theorem chang_minentropy (w : G → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) {M : ℝ}
    (hM : ∀ x, w x ≤ M) {Λ : Finset (AddChar G ℂ)} (hΛ : Dissociated Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hspec : ∀ γ ∈ Λ, δ ≤ ‖∑ x, (w x : ℂ) * γ x‖) :
    δ ^ 2 * Λ.card ≤ 2 * log (Fintype.card G * M) := by
  have h := exp_le_renyi w hw0 hw1 hΛ hδ hspec
  have h2 : ∑ x, w x ^ 2 ≤ M := by
    calc ∑ x, w x ^ 2 ≤ ∑ x, M * w x :=
          Finset.sum_le_sum fun x _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hM x) (hw0 x)
      _ = M := by rw [← Finset.mul_sum, hw1, mul_one]
  have h3 : exp (δ ^ 2 / 2 * Λ.card) ≤ Fintype.card G * M :=
    h.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hpos : 0 < (Fintype.card G : ℝ) * M := (exp_pos _).trans_le h3
  have := (Real.le_log_iff_exp_le hpos).2 h3
  linarith

/-- Fourier coefficient of a shift difference: `(f(· - t) - f)^ = (ψ(t) - 1) f̂`. -/
theorem fhat_shift_sub (f : G → ℂ) (t : G) (ψ : AddChar G ℂ) :
    fhat (fun x => f (x - t) - f x) ψ = (ψ t - 1) * fhat f ψ := by
  simp only [fhat, sub_mul, Finset.sum_sub_distrib]
  have : ∑ x, f (x - t) * ψ x = ψ t * ∑ x, f x * ψ x := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun x => ?_
    simp only [Equiv.subRight_apply]
    rw [show x = (x - t) + t by abel, AddChar.map_add_eq_mul]
    simp only [add_sub_cancel_right]
    ring
  rw [this]; ring

/-- **Almost-periods in Fourier space (Parseval).** -/
theorem sum_shift_parseval (f : G → ℂ) (t : G) :
    ∑ ψ : AddChar G ℂ, ‖ψ t - 1‖ ^ 2 * ‖fhat f ψ‖ ^ 2 =
      Fintype.card G * ∑ x, ‖f (x - t) - f x‖ ^ 2 := by
  rw [← parseval]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [fhat_shift_sub, norm_mul, mul_pow]

/-- On the unit circle, `‖z - 1‖² = 2 - 2 Re z`. -/
theorem norm_sub_one_sq {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at this; exact this
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
  nlinarith

omit [Fintype G] in
/-- `Re ∑_{t∈T} ψ(t) = |T| - ½ ∑_{t∈T} ‖ψ(t) - 1‖²`. -/
theorem re_sum_eq [Finite G] (T : Finset G) (ψ : AddChar G ℂ) :
    (∑ t ∈ T, ψ t).re = T.card - (1 / 2) * ∑ t ∈ T, ‖ψ t - 1‖ ^ 2 := by
  rw [Complex.re_sum, Finset.mul_sum]
  simp_rw [norm_sub_one_sq (AddChar.norm_apply ψ _)]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  push_cast; ring

/-- **Markov step.** `∑_{r < 1/2} p ≤ 2 ∑ p (1 - r)` for `p ≥ 0` and `r ≤ 1`. -/
theorem sum_filter_lt_half_le {ι : Type*} (s : Finset ι) (p r : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hr : ∀ i ∈ s, r i ≤ 1) :
    ∑ i ∈ s.filter (fun i => r i < 1 / 2), p i ≤ 2 * ∑ i ∈ s, p i * (1 - r i) := by
  classical
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not s (fun i => r i < 1 / 2)
    (fun i => 2 * (p i * (1 - r i)))]
  have h1 : ∑ i ∈ s.filter (fun i => r i < 1 / 2), p i ≤
      ∑ i ∈ s.filter (fun i => r i < 1 / 2), 2 * (p i * (1 - r i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_filter] at hi
    have := hp i hi.1
    nlinarith [hi.2]
  have h2 : 0 ≤ ∑ i ∈ s.filter (fun i => ¬ r i < 1 / 2), 2 * (p i * (1 - r i)) := by
    refine Finset.sum_nonneg fun i hi => ?_
    rw [Finset.mem_filter] at hi
    have := hp i hi.1; have := hr i hi.1
    have : 0 ≤ 1 - r i := by linarith
    positivity
  linarith

/-- **Level split.** `∑ a b ≤ ∑_{b ≥ t} a + t ∑ a` for `a ≥ 0`, `b ≤ 1`, `t ≥ 0`. -/
theorem sum_mul_le_split {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, b i ≤ 1) :
    ∑ i ∈ s, a i * b i ≤ ∑ i ∈ s.filter (fun i => t ≤ b i), a i + t * ∑ i ∈ s, a i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => t ≤ b i)]
  have h1 : ∑ i ∈ s.filter (fun i => t ≤ b i), a i * b i ≤
      ∑ i ∈ s.filter (fun i => t ≤ b i), a i := by
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_filter] at hi
    exact mul_le_of_le_one_right (ha i hi.1) (hb i hi.1)
  have h2 : ∑ i ∈ s.filter (fun i => ¬ t ≤ b i), a i * b i ≤ t * ∑ i ∈ s, a i := by
    calc ∑ i ∈ s.filter (fun i => ¬ t ≤ b i), a i * b i
        ≤ ∑ i ∈ s.filter (fun i => ¬ t ≤ b i), t * a i := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_filter] at hi
          have := ha i hi.1
          rw [mul_comm t]
          exact mul_le_mul_of_nonneg_left (not_le.1 hi.2).le this
      _ = t * ∑ i ∈ s.filter (fun i => ¬ t ≤ b i), a i := by rw [Finset.mul_sum]
      _ ≤ t * ∑ i ∈ s, a i := by
          gcongr
          · intro i hi _
            exact ha i hi
          · exact Finset.filter_subset _ _
  linarith

/-- **Cumulative charge.** `∑_{j<n} (c + j b) ≤ n c + n² b / 2` for `b ≥ 0`. -/
theorem cumulative_cost_le (n : ℕ) (c b : ℝ) (hb : 0 ≤ b) :
    ∑ j ∈ range n, (c + j * b) ≤ n * c + (n : ℝ) ^ 2 * b / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

/-- **Measured-iteration bookkeeping.** If a density `α > 0` grows by `σ > 1` per step and stays
`≤ 1` after `n` steps, and step `j` costs `κ j ≤ c + j b`, then the total cost is at most
`S c + S² b / 2` with `S = log (1/α) / log σ`. -/
theorem measured_iteration_cost_le {α σ c b : ℝ} {n : ℕ} (κ : ℕ → ℝ) (hα : 0 < α) (hσ : 1 < σ)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hn : α * σ ^ n ≤ 1) (hκ : ∀ j < n, κ j ≤ c + j * b) :
    ∑ j ∈ range n, κ j ≤
      log (1 / α) / log σ * c + (log (1 / α) / log σ) ^ 2 * b / 2 := by
  have hlogσ : 0 < log σ := Real.log_pos hσ
  have hS : (n : ℝ) ≤ log (1 / α) / log σ := by
    rw [le_div_iff₀ hlogσ]
    have h1 : log (α * σ ^ n) ≤ 0 := Real.log_nonpos (by positivity) hn
    rw [Real.log_mul hα.ne' (by positivity), Real.log_pow] at h1
    rw [one_div, Real.log_inv]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∑ j ∈ range n, κ j ≤ ∑ j ∈ range n, (c + j * b) :=
        Finset.sum_le_sum fun j hj => hκ j (Finset.mem_range.1 hj)
    _ ≤ n * c + (n : ℝ) ^ 2 * b / 2 := cumulative_cost_le n c b hb
    _ ≤ _ := by
        have : (n : ℝ) ^ 2 ≤ (log (1 / α) / log σ) ^ 2 := by gcongr
        nlinarith [mul_le_mul_of_nonneg_right hS hc, mul_le_mul_of_nonneg_right this hb]

end Erdos142Lean.CapSet.SiftedAmbient
