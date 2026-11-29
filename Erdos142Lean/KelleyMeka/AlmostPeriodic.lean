/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Sampling
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Kelley–Meka, step 4: Croot–Sisask almost periodicity

For `0 ≤ f ≤ 1` and a nonempty `A ⊆ G`, the convolution `μ_A ∗ f` has many *almost periods*:
there is a set `T ⊆ G` with `|T| ≥ |A|^(n+1) / (2 |A - A|^n)`, i.e. `|T| ≥ |A| / (2 K^n)` with
`K = |A - A| / |A|`, such that for every `t ∈ T` the translate `μ_A ∗ f (· - t)` is within `2ε`
of `μ_A ∗ f` at all but `2ηN` points, as soon as `4 exp(-(n+1) ε²/2) ≤ η`.

The proof is the Croot–Sisask argument: most samples `a ∈ A^(n+1)` are good
(`card_good_samples_ge`). Group good samples by their difference pattern
`(aⱼ₊₁ - a₀)ⱼ ∈ (A - A)^n`. Two samples with the same pattern differ by a constant shift `t`,
and the empirical averages of `a` and `a + t` are translates of each other. Cauchy–Schwarz over
the patterns gives many shifts.

This is the L^∞-off-a-small-set form of the lemma. Kelley–Meka and Bloom–Sisask use the `L^p`
form, iterated over `A` and a second set, to move from a large `L^p` norm to a density increment
on a Bohr set.

## Main results

* `Erdos142Lean.KelleyMeka.croot_sisask`: the almost-periodicity lemma.
* `Erdos142Lean.KelleyMeka.IsAlmostPeriod.add`, `Erdos142Lean.KelleyMeka.isAlmostPeriod_nsmul`:
  almost periods are closed under addition, with additive losses, so every element of the
  iterated sumset `k • T` is an almost period (`croot_sisask_nsmul`).

## References

* E. Croot, O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  GAFA 20 (2010).
* Z. Kelley, R. Meka, *Strong bounds for 3-progressions*, FOCS 2023, Section 6.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Sampling
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The difference pattern `(aⱼ₊₁ - a₀)ⱼ` of a sample. -/
def pattern {n : ℕ} (a : Fin (n + 1) → G) : Fin n → G := fun j => a j.succ - a 0

omit [Fintype G] [DecidableEq G] in
/-- Samples with the same pattern differ by the constant shift `a' 0 - a 0`. -/
lemma eq_add_of_pattern_eq {n : ℕ} {a a' : Fin (n + 1) → G} (h : pattern a = pattern a') :
    ∀ j, a' j = a j + (a' 0 - a 0) := by
  intro j
  refine Fin.cases (by abel) (fun i => ?_) j
  have := congrFun h i
  simp only [pattern] at this
  rw [sub_eq_sub_iff_sub_eq_sub] at this
  rw [← sub_eq_iff_eq_add', ← neg_sub, this, neg_sub]

omit [Fintype G] [DecidableEq G] in
/-- Shifting a sample by `t` translates its empirical average. -/
lemma sampleAvg_shift (f : G → ℝ) {m : ℕ} (a : Fin m → G) (t x : G) :
    sampleAvg f (fun j => a j + t) x = sampleAvg f a (x - t) := by
  simp only [sampleAvg]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by congr 1; abel

/-- **Croot–Sisask almost periodicity.** Let `A` be nonempty, `0 ≤ f ≤ 1`, `ε ≥ 0`, `η > 0`
with `4 exp(-(n+1) ε²/2) ≤ η`. There is `T ⊆ G` with `|A|^(n+1) ≤ 2 |A - A|^n |T|` such that
every `t ∈ T` satisfies `|μ_A ∗ f (x) - μ_A ∗ f (x - t)| < 2ε` for all but `2ηN` points `x`. -/
theorem croot_sisask (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ η) :
    ∃ T : Finset G, (A.card : ℝ) ^ (n + 1) ≤ 2 * ((A - A).card : ℝ) ^ n * T.card ∧
      ∀ t ∈ T, ((univ.filter fun x : G =>
        2 * ε ≤ |avgConv A f x - avgConv A f (x - t)|).card : ℝ) ≤ 2 * η * Fintype.card G := by
  classical
  set N : ℝ := (Fintype.card G : ℝ) with hN
  set Good := (samples A (n + 1)).filter fun a =>
    ((badSet A f a ε).card : ℝ) ≤ η * N with hGood
  set T := ((Good ×ˢ Good).filter fun p => pattern p.1 = pattern p.2).image
    (fun p => p.2 0 - p.1 0) with hT
  refine ⟨T, ?_, ?_⟩
  · -- counting
    have hGsize := card_good_samples_ge A hA f hf (m := n + 1) (by omega) hε hη
    rw [← hN, ← hGood] at hGsize
    have hAm : (0 : ℝ) ≤ (A.card : ℝ) ^ (n + 1) := by positivity
    have hE : 2 * (A.card : ℝ) ^ (n + 1) * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) / η ≤
        (A.card : ℝ) ^ (n + 1) / 2 := by
      rw [div_le_iff₀ hη]
      nlinarith [exp_pos (-((n + 1 : ℕ) * ε ^ 2 / 2))]
    have hG2 : (A.card : ℝ) ^ (n + 1) / 2 ≤ Good.card := by linarith
    -- fibres of the pattern map
    set img := Good.image pattern with himg
    have himg_card : (img.card : ℝ) ≤ ((A - A).card : ℝ) ^ n := by
      have hsub : img ⊆ samples (A - A) n := by
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
        have ha' := (Finset.mem_filter.1 ha).1
        rw [Fintype.mem_piFinset] at ha' ⊢
        intro j
        exact Finset.sub_mem_sub (ha' _) (ha' _)
      have := Finset.card_le_card hsub
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    set fib : (Fin n → G) → ℕ := fun y => (Good.filter fun a => pattern a = y).card with hfib
    have hsum1 : (Good.card : ℝ) = ∑ y ∈ img, (fib y : ℝ) := by
      rw [Finset.card_eq_sum_card_image pattern Good]; push_cast; rfl
    have hfibT : ∀ a ∈ Good, fib (pattern a) ≤ T.card := by
      intro a ha
      refine Finset.card_le_card_of_injOn (fun a' => a' 0 - a 0) ?_ ?_
      · intro a' ha'
        have ha'' := Finset.mem_filter.1 ha'
        rw [hT, Finset.mem_coe, Finset.mem_image]
        exact ⟨(a, a'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, ha''.1⟩, ha''.2.symm⟩,
          rfl⟩
      · intro a₁ ha₁ a₂ ha₂ h
        have h₁ := eq_add_of_pattern_eq (Finset.mem_filter.1 ha₁).2.symm
        have h₂ := eq_add_of_pattern_eq (Finset.mem_filter.1 ha₂).2.symm
        funext j
        rw [h₁ j, h₂ j]
        simp only at h
        rw [h]
    have hsum2 : ∑ y ∈ img, (fib y : ℝ) ^ 2 ≤ Good.card * T.card := by
      have h := Finset.sum_fiberwise_of_maps_to (s := Good) (t := img) (g := pattern)
        (fun a ha => Finset.mem_image_of_mem _ ha) (fun a => (fib (pattern a) : ℝ))
      have h' : ∀ y ∈ img, ∑ a ∈ Good.filter (fun a => pattern a = y), (fib (pattern a) : ℝ) =
          (fib y : ℝ) ^ 2 := by
        intro y _
        rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2],
          Finset.sum_const, nsmul_eq_mul, sq]
      rw [Finset.sum_congr rfl h'] at h
      rw [h, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun a ha => by exact_mod_cast hfibT a ha
    have hCS := sq_sum_le_card_mul_sum_sq (s := img) (f := fun y => (fib y : ℝ))
    rw [← hsum1] at hCS
    have hG0 : (0 : ℝ) ≤ Good.card := by positivity
    have hkey : (Good.card : ℝ) ^ 2 ≤ img.card * (Good.card * T.card) :=
      hCS.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
    rcases hG0.eq_or_lt with h0 | hpos
    · rw [← h0] at hG2
      have : (A.card : ℝ) ^ (n + 1) ≤ 0 := by linarith
      have hT0 : (0 : ℝ) ≤ 2 * ((A - A).card : ℝ) ^ n * T.card := by positivity
      linarith
    · have h3 : (Good.card : ℝ) ≤ img.card * T.card := by
        have : (Good.card : ℝ) * Good.card ≤ (img.card * T.card) * Good.card := by
          nlinarith [hkey]
        exact le_of_mul_le_mul_right this hpos
      have hT0 : (0 : ℝ) ≤ T.card := by positivity
      nlinarith [mul_le_mul_of_nonneg_right himg_card hT0]
  · -- almost periods
    intro t ht
    obtain ⟨⟨a, a'⟩, hp, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hpp, hpat⟩ := Finset.mem_filter.1 hp
    obtain ⟨ha, ha'⟩ := Finset.mem_product.1 hpp
    simp only at ha ha' hpat ⊢
    set s := a' 0 - a 0 with hs
    have ha'eq : a' = fun j => a j + s := funext (eq_add_of_pattern_eq hpat)
    have hsub : (univ.filter fun x : G => 2 * ε ≤ |avgConv A f x - avgConv A f (x - s)|) ⊆
        badSet A f a' ε ∪ (badSet A f a ε).image (· + s) := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      rw [Finset.mem_union]
      by_contra hcon
      push Not at hcon
      have h1 : ¬ ε ≤ |sampleAvg f a' x - avgConv A f x| := fun h =>
        hcon.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      have h2 : ¬ ε ≤ |sampleAvg f a (x - s) - avgConv A f (x - s)| := fun h =>
        hcon.2 (Finset.mem_image.2 ⟨x - s, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
          by abel⟩)
      push Not at h1 h2
      have h3 : sampleAvg f a' x = sampleAvg f a (x - s) := by
        rw [ha'eq, sampleAvg_shift]
      rw [h3] at h1
      have := abs_sub_le (avgConv A f x) (sampleAvg f a (x - s)) (avgConv A f (x - s))
      rw [abs_sub_comm] at h1
      linarith
    have hb1 := (Finset.mem_filter.1 ha').2
    have hb2 := (Finset.mem_filter.1 ha).2
    calc _ ≤ ((badSet A f a' ε ∪ (badSet A f a ε).image (· + s)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (badSet A f a' ε).card + ((badSet A f a ε).image (· + s)).card := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ (badSet A f a' ε).card + (badSet A f a ε).card := by
          have : ((badSet A f a ε).image (· + s)).card ≤ (badSet A f a ε).card :=
            Finset.card_image_le
          have h' : (((badSet A f a ε).image (· + s)).card : ℝ) ≤ (badSet A f a ε).card := by
            exact_mod_cast this
          linarith
      _ ≤ 2 * η * N := by linarith

/-- `t` is an `(e, d)`-almost period of `g`: `|g x - g (x - t)| < e` off a set of size `≤ d`. -/
def IsAlmostPeriod (g : G → ℝ) (e d : ℝ) (t : G) : Prop :=
  ((univ.filter fun x : G => e ≤ |g x - g (x - t)|).card : ℝ) ≤ d

omit [DecidableEq G] in
/-- **Almost periods add.** If `t` is an `(e₁, d₁)`- and `u` an `(e₂, d₂)`-almost period of `g`,
then `t + u` is an `(e₁ + e₂, d₁ + d₂)`-almost period. -/
theorem IsAlmostPeriod.add {g : G → ℝ} {e₁ e₂ d₁ d₂ : ℝ} {t u : G}
    (ht : IsAlmostPeriod g e₁ d₁ t) (hu : IsAlmostPeriod g e₂ d₂ u) :
    IsAlmostPeriod g (e₁ + e₂) (d₁ + d₂) (t + u) := by
  classical
  unfold IsAlmostPeriod at *
  have hsub : (univ.filter fun x : G => e₁ + e₂ ≤ |g x - g (x - (t + u))|) ⊆
      (univ.filter fun x : G => e₁ ≤ |g x - g (x - t)|) ∪
        (univ.filter fun x : G => e₂ ≤ |g x - g (x - u)|).image (· + t) := by
    intro x hx
    have hx' := (Finset.mem_filter.1 hx).2
    rw [Finset.mem_union]
    by_contra hcon
    push Not at hcon
    have h1 : ¬ e₁ ≤ |g x - g (x - t)| := fun h =>
      hcon.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    have h2 : ¬ e₂ ≤ |g (x - t) - g (x - t - u)| := fun h =>
      hcon.2 (Finset.mem_image.2 ⟨x - t, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
        by abel⟩)
    push Not at h1 h2
    have he : x - (t + u) = x - t - u := by abel
    rw [he] at hx'
    have := abs_sub_le (g x) (g (x - t)) (g (x - t - u))
    linarith
  have hcard : ((univ.filter fun x : G => e₂ ≤ |g x - g (x - u)|).image (· + t)).card ≤
      (univ.filter fun x : G => e₂ ≤ |g x - g (x - u)|).card := Finset.card_image_le
  calc _ ≤ (((univ.filter fun x : G => e₁ ≤ |g x - g (x - t)|) ∪
        (univ.filter fun x : G => e₂ ≤ |g x - g (x - u)|).image (· + t)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((univ.filter fun x : G => e₁ ≤ |g x - g (x - t)|).card : ℝ) +
        ((univ.filter fun x : G => e₂ ≤ |g x - g (x - u)|).image (· + t)).card := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ d₁ + d₂ := by
        have : (((univ.filter fun x : G => e₂ ≤ |g x - g (x - u)|).image (· + t)).card : ℝ) ≤
            (univ.filter fun x : G => e₂ ≤ |g x - g (x - u)|).card := by exact_mod_cast hcard
        linarith

omit [Fintype G] [DecidableEq G] in
/-- `0` is an almost period with no exceptions. -/
theorem isAlmostPeriod_zero [Fintype G] (g : G → ℝ) {e : ℝ} (he : 0 < e) :
    IsAlmostPeriod g e 0 0 := by
  classical
  unfold IsAlmostPeriod
  have : (univ.filter fun x : G => e ≤ |g x - g (x - 0)|) = ∅ := by
    ext x; simp only [sub_zero, sub_self, abs_zero, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.notMem_empty, iff_false, not_le]; exact he
  rw [this]; simp

/-- **Iterated almost periods.** If every element of `T` is an `(e, d)`-almost period of `g`,
every element of the `k`-fold sumset `k • T` is a `(k e, k d)`-almost period. This is how
Kelley–Meka pass from the Croot–Sisask set `T` to a large structured set (a Bohr set inside
`k • T`, via Chang's lemma) of almost periods. -/
theorem isAlmostPeriod_nsmul {g : G → ℝ} {e d : ℝ} (he : 0 < e) {T : Finset G}
    (hT : ∀ t ∈ T, IsAlmostPeriod g e d t) (k : ℕ) :
    ∀ t ∈ k • T, IsAlmostPeriod g ((k + 1 : ℕ) * e) ((k : ℝ) * d) t := by
  induction k with
  | zero =>
    intro t ht
    rw [zero_nsmul, Finset.mem_zero] at ht
    subst ht
    have h := isAlmostPeriod_zero g (e := ((0 + 1 : ℕ) : ℝ) * e) (by simpa using he)
    simpa using h
  | succ k ih =>
    intro t ht
    rw [succ_nsmul, Finset.mem_add] at ht
    obtain ⟨u, hu, v, hv, rfl⟩ := ht
    have h := (ih u hu).add (hT v hv)
    unfold IsAlmostPeriod at h ⊢
    have he' : ((k + 1 + 1 : ℕ) : ℝ) * e = ((k + 1 : ℕ) : ℝ) * e + e := by push_cast; ring
    rw [he']
    exact h.trans (le_of_eq (by push_cast; ring))

/-- **Croot–Sisask with iterated sumsets.** Under the hypotheses of `croot_sisask` with
`ε > 0`, there is `T` with `|A|^(n+1) ≤ 2 |A - A|^n |T|` such that every element of the
`k`-fold sumset `k • T` is a `(2(k+1)ε, 2kηN)`-almost period of `μ_A ∗ f`. -/
theorem croot_sisask_nsmul (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ η) (k : ℕ) :
    ∃ T : Finset G, (A.card : ℝ) ^ (n + 1) ≤ 2 * ((A - A).card : ℝ) ^ n * T.card ∧
      ∀ t ∈ k • T, IsAlmostPeriod (avgConv A f) ((k + 1 : ℕ) * (2 * ε))
        ((k : ℝ) * (2 * η * Fintype.card G)) t := by
  obtain ⟨T, hT1, hT2⟩ := croot_sisask A hA f hf n hε.le hη hsmall
  exact ⟨T, hT1, isAlmostPeriod_nsmul (by positivity) (fun t ht => hT2 t ht) k⟩

end Erdos142Lean.KelleyMeka
