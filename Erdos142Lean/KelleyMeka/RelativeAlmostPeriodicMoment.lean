/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Combinatorics.SamplingMoment
import Erdos142Lean.KelleyMeka.RelativeAlmostPeriodic

/-!
# Local Croot–Sisask in `L^p` with `p ε⁻²` samples

The local Croot–Sisask lemma of `RelativeAlmostPeriodic.lean` controls the sampling error
pointwise off an exceptional set of measure `(2ε)^p`, which needs `n ≍ ε⁻² p log(1/ε)` samples.
Here the error is controlled directly in `L^p` through the moment bound
`sum_rpow_abs_sum_le`, which needs only `p ≤ (n + 1) ε²`. This removes the `log(1/ε)` factor
from the sample count, and hence from the rank growth in the Kelley–Meka iteration.

## Main results

* `card_good_samples_moment`: at least half of all samples have `L^p(Y)` error
  `≤ (4 |Y| ε^p exp(-p/2))^(1/p)`;
* `croot_sisask_rel_moment`: the local Croot–Sisask lemma in `L^p` with `p ≤ (n + 1) ε²`;
* `CSSampleBound`, `croot_sisask_rel_Lp_nsmul_of_bound`: the iterated-sumset form under either
  sample-size hypothesis.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Sampling
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- **Pointwise moment bound.** For `0 ≤ f ≤ 1`, `m > 0`, `p > 0`, `ε > 0` and `p ≤ m ε²`,
`∑_{a ∈ A^m} |sampleAvg f a x - μ_A ∗ f (x)|^p ≤ 2 |A|^m ε^p exp(-p/2)`. -/
theorem sum_rpow_sampleErr_le (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : G) {m : ℕ} (hm : 0 < m) {p ε : ℝ} (hp : 0 < p)
    (hε : 0 < ε) (hpm : p ≤ m * ε ^ 2) :
    ∑ a ∈ samples A m, |sampleAvg f a x - avgConv A f x| ^ p ≤
      2 * ((A.card : ℝ) ^ m * (ε ^ p * exp (-(p / 2)))) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set c := avgConv A f x with hc
  have hc01 := avgConv_mem A hA f hf x
  set X : G → ℝ := fun ω => f (x - ω) - c with hXdef
  have hX : ∀ ω ∈ A, |X ω| ≤ 1 := fun ω _ => by
    have := hf (x - ω)
    rw [abs_le]; constructor <;> simp only [X] <;> linarith [hc01.1, hc01.2]
  have hmean : ∑ ω ∈ A, X ω = 0 := by
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hc, avgConv]
    field_simp
    ring
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
    (sum_rpow_abs_sum_le A X hX hmean hm hp hε hpm)
  have hsum : ∑ j, X (a j) = m * (sampleAvg f a x - c) := by
    simp only [X, sampleAvg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hsum, abs_mul, abs_of_pos hmR, mul_div_cancel_left₀ _ hmR.ne']

omit [Fintype G] [DecidableEq G] in
/-- **Most samples are good in `L^p(Y)`.** Under the hypotheses of `sum_rpow_sampleErr_le`, at
least half of all samples `a ∈ A^m` satisfy
`∑_{x ∈ Y} |sampleAvg f a x - μ_A ∗ f (x)|^p ≤ 4 |Y| ε^p exp(-p/2)`. -/
theorem card_good_samples_moment (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (Y : Finset G) {m : ℕ} (hm : 0 < m) {p ε : ℝ} (hp : 0 < p)
    (hε : 0 < ε) (hpm : p ≤ m * ε ^ 2) :
    (A.card : ℝ) ^ m / 2 ≤ ((samples A m).filter fun a =>
      ∑ x ∈ Y, |sampleAvg f a x - avgConv A f x| ^ p ≤
        4 * Y.card * (ε ^ p * exp (-(p / 2)))).card := by
  classical
  set B := ε ^ p * exp (-(p / 2)) with hB
  have hB0 : 0 < B := by positivity
  set E : (Fin m → G) → ℝ := fun a => ∑ x ∈ Y, |sampleAvg f a x - avgConv A f x| ^ p with hE
  have hE0 : ∀ a, 0 ≤ E a := fun a => Finset.sum_nonneg fun _ _ => by positivity
  have htot : ∑ a ∈ samples A m, E a ≤ Y.card * (2 * ((A.card : ℝ) ^ m * B)) := by
    simp only [E]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _x ∈ Y, 2 * ((A.card : ℝ) ^ m * B) :=
          Finset.sum_le_sum fun x _ => sum_rpow_sampleErr_le A hA f hf x hm hp hε hpm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  set Bad := (samples A m).filter fun a => ¬ E a ≤ 4 * Y.card * B with hBad
  have hBadsum : (Bad.card : ℝ) * (4 * Y.card * B) ≤ Y.card * (2 * ((A.card : ℝ) ^ m * B)) := by
    refine le_trans ?_ htot
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _a ∈ Bad, 4 * (Y.card : ℝ) * B ≤ ∑ a ∈ Bad, E a :=
          Finset.sum_le_sum fun a ha => (not_le.1 (Finset.mem_filter.1 ha).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun a _ _ => hE0 a
  have hBad2 : (Bad.card : ℝ) ≤ (A.card : ℝ) ^ m / 2 := by
    rcases Y.eq_empty_or_nonempty with hY | hY
    · have : Bad = ∅ := Finset.filter_false_of_mem fun a _ => by simp [E, hY]
      rw [this, Finset.card_empty, Nat.cast_zero]; positivity
    · have hY0 : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
      have h4 : 0 < 4 * (Y.card : ℝ) * B := by positivity
      refine le_of_mul_le_mul_right (hBadsum.trans (le_of_eq ?_)) h4
      ring
  have hsplit := Finset.card_filter_add_card_filter_not (s := samples A m)
    (fun a => E a ≤ 4 * Y.card * B)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsplit
  have hcast : ((samples A m).filter fun a => E a ≤ 4 * Y.card * B).card + Bad.card =
      A.card ^ m := hsplit
  have : ((A.card : ℝ) ^ m) = ((samples A m).filter fun a =>
      E a ≤ 4 * Y.card * B).card + Bad.card := by
    rw [← Nat.cast_pow, ← hcast, Nat.cast_add]
  linarith

omit [Fintype G] in
/-- **Local Croot–Sisask in `L^p` with `p ε⁻²` samples.** Let `A`, `S` be nonempty, `0 ≤ f ≤ 1`,
`ε > 0`, `p ≥ 1` with `p ≤ (n + 1) ε²`. There is `X ⊆ S` with
`|A|^(n+1) |S| ≤ 2 |A + S|^(n+1) |X|` such that for every `t ∈ X - X` and every region `Z` with
`Z ⊆ Y` and `Z - t ⊆ Y`,
`(∑_{z ∈ Z} |μ_A ∗ f (z) - μ_A ∗ f (z - t)|^p)^(1/p) ≤ (3 |Y|)^(1/p) 2ε`. -/
theorem croot_sisask_rel_moment [Finite G] (A S Y : Finset G) (hA : A.Nonempty)
    (hS : S.Nonempty) (f : G → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε p : ℝ}
    (hε : 0 < ε) (hp : 1 ≤ p) (hpn : p ≤ (n + 1 : ℕ) * ε ^ 2) :
    ∃ X ⊆ S, (A.card : ℝ) ^ (n + 1) * S.card ≤ 2 * ((A + S).card : ℝ) ^ (n + 1) * X.card ∧
      ∀ t ∈ X - X, ∀ Z : Finset G, (∀ z ∈ Z, z ∈ Y ∧ z - t ∈ Y) →
        (∑ z ∈ Z, |avgConv A f z - avgConv A f (z - t)| ^ p) ^ (1 / p) ≤
          (3 * Y.card) ^ (1 / p) * (2 * ε) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hp0 : 0 < p := by linarith
  set B := ε ^ p * exp (-(p / 2)) with hB
  set Good := (samples A (n + 1)).filter fun a =>
    ∑ x ∈ Y, |sampleAvg f a x - avgConv A f x| ^ p ≤ 4 * Y.card * B with hGood
  have hG2 := card_good_samples_moment A hA f hf Y (m := n + 1) (by omega) hp0 hε hpn
  obtain ⟨c, X, hXS, hcount, hXgood⟩ :=
    exists_shift_set_of_good A S hA hS Good (Finset.filter_subset _ _) hG2
  refine ⟨X, hXS, hcount, ?_⟩
  intro t ht Z hZ
  obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_sub.1 ht
  set a : Fin (n + 1) → G := fun j => c j - s
  set a' : Fin (n + 1) → G := fun j => c j - s'
  have hb := (Finset.mem_filter.1 (hXgood s hs)).2
  have hb' := (Finset.mem_filter.1 (hXgood s' hs')).2
  set u := s - s' with hu
  have hau : a' = fun j => a j + u := by funext j; simp only [a, a', hu]; abel
  set g := avgConv A f with hg
  -- the two sampling errors, each at most `4 |Y| B` in `L^p(Z)`
  have h1 : ∑ z ∈ Z, |g z - sampleAvg f a' z| ^ p ≤ 4 * Y.card * B := by
    refine le_trans ?_ hb'
    calc _ = ∑ z ∈ Z, |sampleAvg f a' z - g z| ^ p :=
          Finset.sum_congr rfl fun z _ => by rw [abs_sub_comm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (hZ z hz).1)
          fun _ _ _ => by positivity
  have h2 : ∑ z ∈ Z, |sampleAvg f a (z - u) - g (z - u)| ^ p ≤ 4 * Y.card * B := by
    rw [← Finset.sum_image (f := fun x => |sampleAvg f a x - g x| ^ p)
      (fun x _ y _ h => sub_left_injective h)]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) hb
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    exact (hZ z hz).2
  -- `4 |Y| B ≤ 3 |Y| ε^p`, so each error is at most `(3|Y|)^(1/p) ε`
  have hexp : exp (-(p / 2)) ≤ 3 / 4 := by
    have h := add_one_le_exp (p / 2)
    have h' : exp (-(p / 2)) * exp (p / 2) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos (-(p / 2))]
  have hroot : ∀ w : ℝ, 0 ≤ w → w ≤ 4 * Y.card * B → w ^ (1 / p) ≤ (3 * Y.card) ^ (1 / p) * ε := by
    intro w hw0 hw
    have hle : w ≤ 3 * Y.card * ε ^ p := by
      refine hw.trans ?_
      rw [hB]
      have : (0 : ℝ) ≤ Y.card * ε ^ p := by positivity
      nlinarith
    calc w ^ (1 / p) ≤ (3 * Y.card * ε ^ p) ^ (1 / p) := by gcongr
      _ = (3 * Y.card) ^ (1 / p) * ε := by
          rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hε.le,
            mul_one_div_cancel hp0.ne', rpow_one]
  have hmink := Real.Lp_add_le Z (fun z => g z - sampleAvg f a' z)
    (fun z => sampleAvg f a (z - u) - g (z - u)) hp
  calc (∑ z ∈ Z, |g z - g (z - u)| ^ p) ^ (1 / p)
      = (∑ z ∈ Z, |(g z - sampleAvg f a' z) + (sampleAvg f a (z - u) - g (z - u))| ^ p) ^
          (1 / p) := by
        congr 1; refine Finset.sum_congr rfl fun z _ => ?_
        rw [hau, sampleAvg_shift]; ring_nf
    _ ≤ _ := hmink
    _ ≤ (3 * Y.card) ^ (1 / p) * ε + (3 * Y.card) ^ (1 / p) * ε :=
        add_le_add (hroot _ (Finset.sum_nonneg fun _ _ => by positivity) h1)
          (hroot _ (Finset.sum_nonneg fun _ _ => by positivity) h2)
    _ = _ := by ring

/-- Sample-size hypothesis for the local `L^p` Croot–Sisask lemma: either the union-bound form
`4 exp(-(n+1) ε²/2) ≤ (2ε)^p` (`croot_sisask_rel_Lp_nsmul`) or the moment form
`p ≤ (n + 1) ε²` (`croot_sisask_rel_moment`). -/
def CSSampleBound (n : ℕ) (ε p : ℝ) : Prop :=
  4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ p ∨ p ≤ (n + 1 : ℕ) * ε ^ 2

omit [Fintype G] in
/-- **Local Croot–Sisask in `L^p` for iterated sumsets**, under either sample-size hypothesis
(`CSSampleBound`). The conclusion is that of `croot_sisask_rel_Lp_nsmul`. -/
theorem croot_sisask_rel_Lp_nsmul_of_bound [Finite G] (A S Y : Finset G) (hA : A.Nonempty)
    (hS : S.Nonempty) (hY : Y.Nonempty) (f : G → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ)
    {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p) (hsmall : CSSampleBound n ε p) :
    ∃ X ⊆ S, (A.card : ℝ) ^ (n + 1) * S.card ≤ 2 * ((A + S).card : ℝ) ^ (n + 1) * X.card ∧
      ∀ k : ℕ, ∀ t ∈ k • (X - X), ∀ Z : Finset G,
        (∀ z ∈ Z, ∀ j ≤ k, ∀ v ∈ j • (S - S), z - v ∈ Y) →
        (∑ z ∈ Z, |avgConv A f z - avgConv A f (z - t)| ^ p) ^ (1 / p) ≤
          k * ((3 * Y.card) ^ (1 / p) * (2 * ε)) := by
  rcases hsmall with h | h
  · exact croot_sisask_rel_Lp_nsmul A S Y hA hS hY f hf n hε hp h
  · obtain ⟨X, hXS, hcount, hbase⟩ := croot_sisask_rel_moment A S Y hA hS f hf n hε hp h
    exact ⟨X, hXS, hcount, lp_nsmul_of_base _ S (X - X) Y (Finset.sub_subset_sub hXS hXS) hp hbase⟩

end Erdos142Lean.KelleyMeka
