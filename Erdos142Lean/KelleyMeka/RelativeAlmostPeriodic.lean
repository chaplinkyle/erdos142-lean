/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.AlmostPeriodicLp

/-!
# Relative Croot–Sisask almost periodicity

The Croot–Sisask lemma of `AlmostPeriodic.lean` measures the exceptional set in the whole group
and bounds the number of almost periods by `|A - A|`. To iterate Kelley–Meka inside Bohr sets
both have to be *local*:

* the exceptional set is measured inside a region `Y` (typically a Bohr set slightly larger than
  Bohr set one cares about), so the sample count `n` does not depend on `|G|/|Y|`;
* the almost periods form a difference set `X - X` with `X ⊆ S` for an arbitrary nonempty `S`
  (typically a much narrower Bohr set), and the size of `X` is controlled by the *relative
  doubling* `K = |A + S| / |A|`: `|X| ≥ |S| / (2 K^(n+1))`. Since `X` lies in `S` itself, a
  local Chang lemma for `X ⊆ S` loses only `log(|S|/|X|) ≲ n log K`.

For `A ⊆ B(Γ, ρ')` and `S = B(Γ, ρ'')` with `ρ''` small and `B(Γ, ρ')` regular,
`|A + S| ≤ 2 |B(Γ, ρ')|`, so `K ≤ 2/μ(A)` with no dependence on the rank.

## Main results

* `card_good_samples_ge_rel`: most samples are good at all but an `η` fraction of `Y`;
* `croot_sisask_rel`: the local Croot–Sisask lemma (`L^∞` off a small part of `Y`);
* `croot_sisask_rel_Lp_nsmul`: the local `L^p` form for iterated sumsets: every
  `t ∈ k • (X - X)`
  satisfies `(∑_{z ∈ Z} |μ_A ∗ f (z) - μ_A ∗ f (z - t)|^p)^(1/p) ≤ k (3|Y|)^(1/p) 2ε` for every
  region `Z` whose `j • (S - S)`-translates (`j ≤ k`) stay in `Y`.

## References

* E. Croot, O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*,
  GAFA 20 (2010).
* T. F. Bloom, O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essent. Number Theory 2 (2023).
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real Erdos142Lean.Sampling
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Most samples are good on `Y`.** For `0 ≤ f ≤ 1`, `m > 0`, `ε ≥ 0`, `η > 0` and nonempty
`Y`, all but `2 |A|^m exp(-m ε²/2) / η` samples `a ∈ A^m` are `ε`-good at all but `η |Y|`
points of `Y`. -/
theorem card_good_samples_ge_rel (A : Finset G) (hA : A.Nonempty) (f : G → ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (Y : Finset G) (hY : Y.Nonempty) {m : ℕ} (hm : 0 < m)
    {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 < η) :
    (A.card : ℝ) ^ m - 2 * (A.card : ℝ) ^ m * exp (-(m * ε ^ 2 / 2)) / η ≤
      ((samples A m).filter fun a =>
        ((badSet A f a ε ∩ Y).card : ℝ) ≤ η * Y.card).card := by
  classical
  set N : ℝ := (Y.card : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast hY.card_pos
  set E := exp (-(m * ε ^ 2 / 2))
  have hcount : ∑ a ∈ samples A m, ((badSet A f a ε ∩ Y).card : ℝ) =
      ∑ x ∈ Y, (((samples A m).filter fun a =>
        ε ≤ |sampleAvg f a x - avgConv A f x|).card : ℝ) := by
    have h1 : ∀ a : Fin m → G, ((badSet A f a ε ∩ Y).card : ℝ) =
        ∑ x ∈ Y, if ε ≤ |sampleAvg f a x - avgConv A f x| then (1 : ℝ) else 0 := by
      intro a
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
      congr 2
      ext x; simp [badSet, Finset.mem_inter, and_comm]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_one]
  have hup : ∑ a ∈ samples A m, ((badSet A f a ε ∩ Y).card : ℝ) ≤
      N * (2 * ((A.card : ℝ) ^ m * E)) := by
    rw [hcount]
    calc _ ≤ ∑ _x ∈ Y, 2 * ((A.card : ℝ) ^ m * E) :=
          Finset.sum_le_sum fun x _ => card_bad_sample_le A hA f hf x hm hε
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  set B := (samples A m).filter fun a => ¬ ((badSet A f a ε ∩ Y).card : ℝ) ≤ η * N
  have hB : (B.card : ℝ) * (η * N) ≤ N * (2 * ((A.card : ℝ) ^ m * E)) := by
    refine le_trans ?_ hup
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _a ∈ B, η * N ≤ ∑ a ∈ B, ((badSet A f a ε ∩ Y).card : ℝ) :=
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
    (fun a => ((badSet A f a ε ∩ Y).card : ℝ) ≤ η * N)
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsplit
  have : ((A.card : ℝ) ^ m) = ((samples A m).filter fun a =>
      ((badSet A f a ε ∩ Y).card : ℝ) ≤ η * N).card + B.card := by
    exact_mod_cast hsplit.symm
  linarith

omit [Fintype G] in
/-- **Shift sets from many good samples.** If `Good ⊆ A^m` contains at least half of all
samples, then for nonempty `S` there are `c` and `X ⊆ S` with
`|A|^m |S| ≤ 2 |A + S|^m |X|` such that `c - s ∈ Good` for every `s ∈ X`. This is the counting
half of the local Croot–Sisask lemma. -/
lemma exists_shift_set_of_good [Finite G] (A S : Finset G) (hA : A.Nonempty) (hS : S.Nonempty)
    {m : ℕ} (Good : Finset (Fin m → G)) (hGood : Good ⊆ samples A m)
    (hG2 : (A.card : ℝ) ^ m / 2 ≤ Good.card) :
    ∃ c : Fin m → G, ∃ X ⊆ S,
      (A.card : ℝ) ^ m * S.card ≤ 2 * ((A + S).card : ℝ) ^ m * X.card ∧
        ∀ s ∈ X, (fun j => c j - s) ∈ Good := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hA0 : (0 : ℝ) < (A.card : ℝ) ^ m := by
    have : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    positivity
  have hGne : Good.Nonempty := by
    rw [← Finset.card_pos]; have : (0 : ℝ) < Good.card := by linarith
    exact_mod_cast this
  set P := Good ×ˢ S with hP
  set φ : (Fin m → G) × G → (Fin m → G) := fun q j => q.1 j + q.2 with hφ
  set img := P.image φ with himg
  have hPne : P.Nonempty := hGne.product hS
  have himgne : img.Nonempty := hPne.image φ
  have himg_card : (img.card : ℝ) ≤ ((A + S).card : ℝ) ^ m := by
    have hsub : img ⊆ samples (A + S) m := by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
      have ha' := hGood hq1
      rw [Fintype.mem_piFinset] at ha' ⊢
      intro j
      exact Finset.add_mem_add (ha' _) hq2
    have := Finset.card_le_card hsub
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  set fib : (Fin m → G) → ℕ := fun c => (P.filter fun q => φ q = c).card with hfib
  have hsum1 : (P.card : ℝ) = ∑ c ∈ img, (fib c : ℝ) := by
    rw [Finset.card_eq_sum_card_image φ P]; push_cast; rfl
  have himg0 : (0 : ℝ) < img.card := by exact_mod_cast himgne.card_pos
  obtain ⟨c, -, hc⟩ := Finset.exists_le_of_sum_le himgne
    (f := fun _ => (P.card : ℝ) / img.card) (g := fun c => (fib c : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul, ← hsum1]; field_simp; rfl)
  set X := S.filter fun s => (fun j => c j - s) ∈ Good with hX
  have hfibX : fib c ≤ X.card := by
    refine Finset.card_le_card_of_injOn (fun q => q.2) ?_ ?_
    · intro q hq
      obtain ⟨hqP, hqφ⟩ := Finset.mem_filter.1 hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hqP
      rw [Finset.mem_coe, hX, Finset.mem_filter]
      refine ⟨hq2, ?_⟩
      have : (fun j => c j - q.2) = q.1 := by
        funext j; rw [← hqφ]; simp [hφ]
      simpa only [this] using hq1
    · intro q₁ hq₁ q₂ hq₂ h
      simp only at h
      have e1 := (Finset.mem_filter.1 hq₁).2
      have e2 := (Finset.mem_filter.1 hq₂).2
      have h1 : q₁.1 = q₂.1 := by
        funext j
        have a1 := congrFun e1 j
        have a2 := congrFun e2 j
        simp only [hφ] at a1 a2
        rw [h] at a1
        have := a1.trans a2.symm
        simpa using this
      exact Prod.ext h1 h
  refine ⟨c, X, Finset.filter_subset _ _, ?_, fun s hs => (Finset.mem_filter.1 hs).2⟩
  · have hPc : (P.card : ℝ) = Good.card * S.card := by
      rw [hP, Finset.card_product]; push_cast; ring
    have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have hX0 : (0 : ℝ) ≤ X.card := by positivity
    have h1 : (P.card : ℝ) ≤ img.card * X.card := by
      have h' : (P.card : ℝ) / img.card ≤ X.card := hc.trans (by exact_mod_cast hfibX)
      rw [div_le_iff₀ himg0] at h'; linarith
    have h4 : (A.card : ℝ) ^ m * S.card ≤ 2 * P.card := by
      rw [hPc]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right himg_card hX0]

omit [Fintype G] in
/-- **Local Croot–Sisask almost periodicity.** Let `A`, `S`, `Y` be nonempty, `0 ≤ f ≤ 1`,
`ε ≥ 0`, `η > 0` with `4 exp(-(n+1) ε²/2) ≤ η`. There is `X ⊆ S` with
`|A|^(n+1) |S| ≤ 2 |A + S|^(n+1) |X|` such that for every `t ∈ X - X` and every region `Z`
with `Z ⊆ Y` and `Z - t ⊆ Y`, at most `2η|Y|` points `z ∈ Z` have
`|μ_A ∗ f (z) - μ_A ∗ f (z - t)| ≥ 2ε`. -/
theorem croot_sisask_rel [Finite G] (A S Y : Finset G) (hA : A.Nonempty) (hS : S.Nonempty)
    (hY : Y.Nonempty) (f : G → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε η : ℝ}
    (hε : 0 ≤ ε) (hη : 0 < η) (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ η) :
    ∃ X ⊆ S, (A.card : ℝ) ^ (n + 1) * S.card ≤ 2 * ((A + S).card : ℝ) ^ (n + 1) * X.card ∧
      ∀ t ∈ X - X, ∀ Z : Finset G, (∀ z ∈ Z, z ∈ Y ∧ z - t ∈ Y) →
        ((Z.filter fun z => 2 * ε ≤ |avgConv A f z - avgConv A f (z - t)|).card : ℝ) ≤
          2 * η * Y.card := by
  classical
  have : Fintype G := Fintype.ofFinite G
  set Good := (samples A (n + 1)).filter fun a =>
    ((badSet A f a ε ∩ Y).card : ℝ) ≤ η * Y.card with hGood
  have hGsize := card_good_samples_ge_rel A hA f hf Y hY (m := n + 1) (by omega) hε hη
  rw [← hGood] at hGsize
  have hE : 2 * (A.card : ℝ) ^ (n + 1) * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) / η ≤
      (A.card : ℝ) ^ (n + 1) / 2 := by
    rw [div_le_iff₀ hη]
    have hAm : (0 : ℝ) ≤ (A.card : ℝ) ^ (n + 1) := by positivity
    nlinarith [exp_pos (-((n + 1 : ℕ) * ε ^ 2 / 2))]
  have hG2 : (A.card : ℝ) ^ (n + 1) / 2 ≤ Good.card := by push_cast at hGsize hE; linarith
  obtain ⟨c, X, hXS, hcount, hXgood⟩ :=
    exists_shift_set_of_good A S hA hS Good (Finset.filter_subset _ _) hG2
  refine ⟨X, hXS, hcount, ?_⟩
  · -- almost periods
    intro t ht Z hZ
    obtain ⟨s, hs, s', hs', rfl⟩ := Finset.mem_sub.1 ht
    have ha := hXgood s hs
    have ha' := hXgood s' hs'
    set a : Fin (n + 1) → G := fun j => c j - s
    set a' : Fin (n + 1) → G := fun j => c j - s'
    set u := s - s' with hu
    have hau : a' = fun j => a j + u := by funext j; simp only [a, a', hu]; abel
    have hsub : (Z.filter fun z => 2 * ε ≤ |avgConv A f z - avgConv A f (z - u)|) ⊆
        (badSet A f a' ε ∩ Y) ∪ (badSet A f a ε ∩ Y).image (· + u) := by
      intro x hx
      obtain ⟨hxZ, hx'⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxY, hxuY⟩ := hZ x hxZ
      rw [Finset.mem_union]
      by_contra hcon
      push Not at hcon
      have h1 : ¬ ε ≤ |sampleAvg f a' x - avgConv A f x| := fun h =>
        hcon.1 (Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, hxY⟩)
      have h2 : ¬ ε ≤ |sampleAvg f a (x - u) - avgConv A f (x - u)| := fun h =>
        hcon.2 (Finset.mem_image.2 ⟨x - u, Finset.mem_inter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, hxuY⟩, by abel⟩)
      push Not at h1 h2
      have h3 : sampleAvg f a' x = sampleAvg f a (x - u) := by
        rw [hau, sampleAvg_shift]
      rw [h3] at h1
      have := abs_sub_le (avgConv A f x) (sampleAvg f a (x - u)) (avgConv A f (x - u))
      rw [abs_sub_comm] at h1
      linarith
    have hb1 := (Finset.mem_filter.1 ha').2
    have hb2 := (Finset.mem_filter.1 ha).2
    have him : (((badSet A f a ε ∩ Y).image (· + u)).card : ℝ) ≤ (badSet A f a ε ∩ Y).card := by
      exact_mod_cast Finset.card_image_le
    calc _ ≤ (((badSet A f a' ε ∩ Y) ∪ (badSet A f a ε ∩ Y).image (· + u)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (badSet A f a' ε ∩ Y).card + ((badSet A f a ε ∩ Y).image (· + u)).card := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ 2 * η * Y.card := by linarith

omit [Fintype G] in
/-- Iterated sumsets are monotone: `T ⊆ U → k • T ⊆ k • U`. -/
lemma nsmul_subset_nsmul_of_subset {T U : Finset G} (h : T ⊆ U) (k : ℕ) : k • T ⊆ k • U := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact Finset.add_subset_add ih h

omit [Fintype G] in
/-- **Iterating an `L^p` almost period bound.** If every `v ∈ T ⊆ S - S` moves `g` by at most `C`
in `L^p` on every region `Z` with `Z, Z - v ⊆ Y`, then every `t ∈ k • T` moves `g` by at most
`k C` on every region `Z` with `Z - j • (S - S) ⊆ Y` for all `j ≤ k` (Minkowski). -/
lemma lp_nsmul_of_base (g : G → ℝ) (S T Y : Finset G) (hTS : T ⊆ S - S) {p C : ℝ}
    (hp : 1 ≤ p)
    (hbase : ∀ v ∈ T, ∀ Z : Finset G, (∀ z ∈ Z, z ∈ Y ∧ z - v ∈ Y) →
      (∑ z ∈ Z, |g z - g (z - v)| ^ p) ^ (1 / p) ≤ C) :
    ∀ k : ℕ, ∀ t ∈ k • T, ∀ Z : Finset G,
      (∀ z ∈ Z, ∀ j ≤ k, ∀ v ∈ j • (S - S), z - v ∈ Y) →
      (∑ z ∈ Z, |g z - g (z - t)| ^ p) ^ (1 / p) ≤ k * C := by
  have hp0 : 0 < p := by linarith
  intro k
  induction k with
  | zero =>
    intro t ht Z _
    rw [zero_nsmul, Finset.mem_zero] at ht
    subst ht
    simp only [sub_zero, sub_self, abs_zero, CharP.cast_eq_zero, zero_mul]
    rw [Real.zero_rpow hp0.ne', Finset.sum_const_zero, Real.zero_rpow (by positivity)]
  | succ k ih =>
    intro t ht Z hZ
    rw [succ_nsmul, Finset.mem_add] at ht
    obtain ⟨u, hu, v, hv, rfl⟩ := ht
    have h1 := ih u hu Z fun z hz j hj w hw => hZ z hz j (by omega) w hw
    have huS : u ∈ k • (S - S) := nsmul_subset_nsmul_of_subset hTS k hu
    have hvS : v ∈ S - S := hTS hv
    have h2 := hbase v hv (Z.image (· - u)) (by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      refine ⟨hZ z hz k (by omega) u huS, ?_⟩
      have := hZ z hz (k + 1) le_rfl (u + v) (by
        rw [succ_nsmul]; exact Finset.add_mem_add huS hvS)
      rwa [sub_sub])
    rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h)] at h2
    have hmink := Real.Lp_add_le Z (fun z => g z - g (z - u))
      (fun z => g (z - u) - g (z - u - v)) hp
    calc (∑ z ∈ Z, |g z - g (z - (u + v))| ^ p) ^ (1 / p)
        = (∑ z ∈ Z, |g z - g (z - u) + (g (z - u) - g (z - u - v))| ^ p) ^ (1 / p) := by
          congr 1; refine Finset.sum_congr rfl fun z _ => ?_
          rw [sub_add_sub_cancel, sub_sub]
      _ ≤ _ := hmink
      _ ≤ k * C + C :=
          add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * C := by push_cast; ring

omit [Fintype G] in
/-- **Local Croot–Sisask in `L^p` for iterated sumsets.** Let `A`, `S`, `Y` be nonempty,
`0 ≤ f ≤ 1`, `ε > 0`, `p ≥ 1` with `4 exp(-(n+1) ε²/2) ≤ (2ε)^p`. There is `X ⊆ S` with
`|A|^(n+1) |S| ≤ 2 |A + S|^(n+1) |X|` such that for every `k`, every `t ∈ k • (X - X)` and every
region `Z` with `Z - j • (S - S) ⊆ Y` for all `j ≤ k`,
`(∑_{z ∈ Z} |μ_A ∗ f (z) - μ_A ∗ f (z - t)|^p)^(1/p) ≤ k (3|Y|)^(1/p) 2ε`. -/
theorem croot_sisask_rel_Lp_nsmul [Finite G] (A S Y : Finset G) (hA : A.Nonempty) (hS : S.Nonempty)
    (hY : Y.Nonempty) (f : G → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (n : ℕ) {ε p : ℝ}
    (hε : 0 < ε) (hp : 1 ≤ p) (hsmall : 4 * exp (-((n + 1 : ℕ) * ε ^ 2 / 2)) ≤ (2 * ε) ^ p) :
    ∃ X ⊆ S, (A.card : ℝ) ^ (n + 1) * S.card ≤ 2 * ((A + S).card : ℝ) ^ (n + 1) * X.card ∧
      ∀ k : ℕ, ∀ t ∈ k • (X - X), ∀ Z : Finset G,
        (∀ z ∈ Z, ∀ j ≤ k, ∀ v ∈ j • (S - S), z - v ∈ Y) →
        (∑ z ∈ Z, |avgConv A f z - avgConv A f (z - t)| ^ p) ^ (1 / p) ≤
          k * ((3 * Y.card) ^ (1 / p) * (2 * ε)) := by
  classical
  have hp0 : 0 < p := by linarith
  have h2ε : (0 : ℝ) ≤ 2 * ε := by positivity
  have hη : 0 < (2 * ε) ^ p := rpow_pos_of_pos (by positivity) p
  obtain ⟨X, hXS, hT1, hT2⟩ := croot_sisask_rel A S Y hA hS hY f hf n hε.le hη hsmall
  refine ⟨X, hXS, hT1, ?_⟩
  set T := X - X with hT
  have hTS : T ⊆ S - S := Finset.sub_subset_sub hXS hXS
  set g := avgConv A f with hg
  -- the base case: one almost period on a region inside `Y`
  have hbase : ∀ v ∈ T, ∀ Z : Finset G, (∀ z ∈ Z, z ∈ Y ∧ z - v ∈ Y) →
      (∑ z ∈ Z, |g z - g (z - v)| ^ p) ^ (1 / p) ≤ (3 * Y.card) ^ (1 / p) * (2 * ε) := by
    intro v hv Z hZ
    set D : G → ℝ := fun x => |g x - g (x - v)| with hD
    have hD1 : ∀ x, D x ≤ 1 := fun x => by
      have h1 := avgConv_mem A hA f hf x
      have h2 := avgConv_mem A hA f hf (x - v)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hZY : Z.card ≤ Y.card := Finset.card_le_card fun z hz => (hZ z hz).1
    have hsplit := Finset.sum_filter_add_sum_filter_not Z (fun x => 2 * ε ≤ D x)
      (fun x => D x ^ p)
    have hbad : ∑ x ∈ Z.filter (fun x => 2 * ε ≤ D x), D x ^ p ≤ 2 * (2 * ε) ^ p * Y.card := by
      calc _ ≤ ∑ _x ∈ Z.filter (fun x => 2 * ε ≤ D x), (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => rpow_le_one (abs_nonneg _) (hD1 x) hp0.le
        _ = ((Z.filter fun x => 2 * ε ≤ D x).card : ℝ) := by simp
        _ ≤ _ := hT2 v hv Z hZ
    have hgood : ∑ x ∈ Z.filter (fun x => ¬ 2 * ε ≤ D x), D x ^ p ≤ Y.card * (2 * ε) ^ p := by
      calc _ ≤ ∑ _x ∈ Z.filter (fun x => ¬ 2 * ε ≤ D x), (2 * ε) ^ p :=
            Finset.sum_le_sum fun x hx => rpow_le_rpow (abs_nonneg _)
              (le_of_lt (not_le.1 (Finset.mem_filter.1 hx).2)) hp0.le
        _ ≤ ∑ _x ∈ Z, (2 * ε) ^ p := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => hη.le
        _ = Z.card * (2 * ε) ^ p := by simp
        _ ≤ Y.card * (2 * ε) ^ p :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hZY) hη.le
    have hsum : ∑ x ∈ Z, D x ^ p ≤ 3 * Y.card * (2 * ε) ^ p := by rw [← hsplit]; linarith
    calc (∑ z ∈ Z, D z ^ p) ^ (1 / p) ≤ (3 * Y.card * (2 * ε) ^ p) ^ (1 / p) :=
          rpow_le_rpow (Finset.sum_nonneg fun _ _ => by positivity) hsum (by positivity)
      _ = (3 * Y.card) ^ (1 / p) * (2 * ε) := by
          rw [mul_rpow (by positivity) (rpow_nonneg h2ε p), ← rpow_mul h2ε,
            mul_one_div_cancel hp0.ne', rpow_one]
  exact lp_nsmul_of_base g S T Y hTS hp hbase

end Erdos142Lean.KelleyMeka
