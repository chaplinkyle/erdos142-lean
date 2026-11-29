/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Combinatorics.SamplingHoeffding

/-!
# Kelley–Meka, step 4 (first part): sampling a convolution

The Croot–Sisask almost-periodicity lemma starts by approximating a convolution
`(μ_A ∗ f)(x) = 𝔼_{a ∈ A} f (x - a)` by the empirical average `(1/m) ∑ⱼ f (x - aⱼ)` over a
random sample `a ∈ A^m`. By Hoeffding's inequality
(`Erdos142Lean.Sampling.card_abs_sum_ge_le`), for `0 ≤ f ≤ 1` and each `x` at most a
`2 exp(-m ε²/2)` fraction of samples are `ε`-bad at `x` (`card_bad_sample_le`). Double
counting then shows that most samples are `ε`-good at all but an `η` fraction of points
(`card_good_samples_ge`).

## References

* E. Croot, O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  GAFA 20 (2010).
* Z. Kelley, R. Meka, *Strong bounds for 3-progressions*, FOCS 2023, Section 6.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Sampling

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The empirical average `(1/m) ∑ⱼ f (x - aⱼ)` of a sample `a : Fin m → G`. -/
noncomputable def sampleAvg (f : G → ℝ) {m : ℕ} (a : Fin m → G) (x : G) : ℝ :=
  (∑ j, f (x - a j)) / m

/-- The average `𝔼_{b ∈ A} f (x - b) = (μ_A ∗ f)(x)`. -/
noncomputable def avgConv (A : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  (∑ b ∈ A, f (x - b)) / A.card

/-- The points where the sample `a` is not `ε`-close to `μ_A ∗ f`. -/
noncomputable def badSet (A : Finset G) (f : G → ℝ) {m : ℕ} (a : Fin m → G) (ε : ℝ) :
    Finset G :=
  univ.filter fun x => ε ≤ |sampleAvg f a x - avgConv A f x|

omit [Fintype G] in
/-- **Pointwise sampling bound.** For `0 ≤ f ≤ 1`, `m > 0` and `ε ≥ 0`, at most
`2 |A|^m exp(-m ε²/2)` samples `a ∈ A^m` have `|sampleAvg - μ_A ∗ f| ≥ ε` at a given `x`. -/
theorem card_bad_sample_le (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : G) {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 ≤ ε) :
    (((samples A m).filter fun a => ε ≤ |sampleAvg f a x - avgConv A f x|).card : ℝ) ≤
      2 * ((A.card : ℝ) ^ m * exp (-(m * ε ^ 2 / 2))) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hAR : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set c := avgConv A f x with hc
  have hc01 : 0 ≤ c ∧ c ≤ 1 := by
    rw [hc, avgConv]
    refine ⟨div_nonneg (Finset.sum_nonneg fun b _ => (hf _).1) hAR.le, ?_⟩
    rw [div_le_one hAR]
    calc ∑ b ∈ A, f (x - b) ≤ ∑ _b ∈ A, (1 : ℝ) := Finset.sum_le_sum fun b _ => (hf _).2
      _ = A.card := by simp
  set X : G → ℝ := fun ω => f (x - ω) - c with hXdef
  have hX : ∀ ω ∈ A, |X ω| ≤ 1 := fun ω _ => by
    have := hf (x - ω)
    rw [abs_le]; constructor <;> simp only [X] <;> linarith [hc01.1, hc01.2]
  have hmean : ∑ ω ∈ A, X ω = 0 := by
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hc, avgConv]
    field_simp
    ring
  have key := card_abs_sum_ge_le A X hX hmean hm (l := m * ε) (by positivity)
  have hsub : ((samples A m).filter fun a => ε ≤ |sampleAvg f a x - c|) ⊆
      (samples A m).filter fun a => m * ε ≤ |∑ j, X (a j)| := by
    intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    have hsum : ∑ j, X (a j) = m * (sampleAvg f a x - c) := by
      simp only [X, sampleAvg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hsum, abs_mul, abs_of_pos hmR]
    exact mul_le_mul_of_nonneg_left ha.2 hmR.le
  have hexp : (m * ε) ^ 2 / (2 * m) = m * ε ^ 2 / 2 := by field_simp
  rw [hexp] at key
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) key

/-- **Most samples are good.** For `0 ≤ f ≤ 1`, `m > 0`, `ε ≥ 0` and `η > 0`, all but
`2 |A|^m exp(-m ε²/2) / η` samples `a ∈ A^m` are `ε`-good at all but `η N` points. -/
theorem card_good_samples_ge (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) {m : ℕ} (hm : 0 < m) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) :
    (A.card : ℝ) ^ m - 2 * (A.card : ℝ) ^ m * exp (-(m * ε ^ 2 / 2)) / η ≤
      ((samples A m).filter fun a =>
        ((badSet A f a ε).card : ℝ) ≤ η * Fintype.card G).card := by
  classical
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set E := exp (-(m * ε ^ 2 / 2))
  -- double counting
  have hcount : ∑ a ∈ samples A m, ((badSet A f a ε).card : ℝ) =
      ∑ x, (((samples A m).filter fun a => ε ≤ |sampleAvg f a x - avgConv A f x|).card : ℝ) := by
    simp only [badSet, Finset.natCast_card_filter]
    rw [Finset.sum_comm]
  have hup : ∑ a ∈ samples A m, ((badSet A f a ε).card : ℝ) ≤
      N * (2 * ((A.card : ℝ) ^ m * E)) := by
    rw [hcount]
    calc _ ≤ ∑ _x : G, 2 * ((A.card : ℝ) ^ m * E) :=
          Finset.sum_le_sum fun x _ => card_bad_sample_le A hA f hf x hm hε
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Markov
  set B := (samples A m).filter fun a => ¬ ((badSet A f a ε).card : ℝ) ≤ η * N
  have hB : (B.card : ℝ) * (η * N) ≤ N * (2 * ((A.card : ℝ) ^ m * E)) := by
    refine le_trans ?_ hup
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _a ∈ B, η * N ≤ ∑ a ∈ B, ((badSet A f a ε).card : ℝ) :=
          Finset.sum_le_sum fun a ha => by
            have := (Finset.mem_filter.1 ha).2; push Not at this; exact this.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
  have hB' : (B.card : ℝ) ≤ 2 * (A.card : ℝ) ^ m * E / η := by
    rw [le_div_iff₀ hη]
    have h' : ((B.card : ℝ) * η) * N ≤ (2 * (A.card : ℝ) ^ m * E) * N := by
      have e1 : ((B.card : ℝ) * η) * N = (B.card : ℝ) * (η * N) := by ring
      have e2 : (2 * (A.card : ℝ) ^ m * E) * N = N * (2 * ((A.card : ℝ) ^ m * E)) := by ring
      rw [e1, e2]; exact hB
    exact le_of_mul_le_mul_right h' hN0
  have hsplit := Finset.card_filter_add_card_filter_not (s := samples A m)
    (fun a => ((badSet A f a ε).card : ℝ) ≤ η * N)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsplit
  have : ((A.card : ℝ) ^ m) = ((samples A m).filter fun a =>
      ((badSet A f a ε).card : ℝ) ≤ η * N).card + B.card := by
    exact_mod_cast hsplit.symm
  linarith

end Erdos142Lean.KelleyMeka
