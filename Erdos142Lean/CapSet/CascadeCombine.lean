/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.MidTransfer

/-!
# Combining a dyadic cascade of small increments (`docs/BIGJUMP_GENERAL.md` §39)

Uniform bookkeeping for a faint scale profile: many levels with small shares `a_j ≥ 0`,
total `s = Σ a_j`.

* `apCount_add`, `apCount_sum`: the 3AP form is linear in each slot, so a Littlewood–Paley
  split `f = Σ_j f_j` expands `Λ(f)` as `Σ_{j,k,ℓ} Λ(f_j, f_k, f_ℓ)`.
* `one_add_le_one_add_div_pow`: `1 + s ≤ (1 + s/J)^J` (`s ≥ 0`, `J ≥ 1`), the gain of `J`
  equal increments of size `s/J`.
* `prod_one_add_le_pow_card`: `∏(1 + a_i) ≤ (1 + (Σ a)/#s)^{#s}` (AM-GM): among profiles with
  a fixed total, the product of density factors is maximised when the mass is equally spread.
* `sum_mul_weighted_eq`: a mixture `Σ w_j k_j` of test kernels correlates as the weighted
  average of the individual correlations (a sum of dyadic kernels sees the mean, not the sum).
* `sum_pow_filter_add`: 4-energy is additive over a partition of frequencies.
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem apCount_add (a a' b c : G → ℝ) :
    apCount (a + a') b c = apCount a b c + apCount a' b c := by
  simp only [apCount, Pi.add_apply]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  ring

theorem apCount_sum {ι : Type*} (s : Finset ι) (a : ι → G → ℝ) (b c : G → ℝ) :
    apCount (fun x => ∑ i ∈ s, a i x) b c = ∑ i ∈ s, apCount (a i) b c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [apCount]
  | insert j s hj ih =>
    simp only [sum_insert hj]
    have hfun : (fun x => a j x + ∑ i ∈ s, a i x) = a j + fun x => ∑ i ∈ s, a i x := rfl
    rw [hfun, apCount_add, ih]

omit [AddCommGroup G] [Fintype G] in
theorem one_add_le_one_add_div_pow {J : ℕ} {s : ℝ} (hJ : 1 ≤ J) (hs : 0 ≤ s) :
    1 + s ≤ (1 + s / J) ^ J := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast (Nat.succ_le_iff.mp hJ)
  have hx : -2 ≤ s / J := by
    have : 0 ≤ s / J := div_nonneg hs hJ0.le
    linarith
  have := one_add_mul_le_pow (n := J) hx
  have hJs : J * (s / J) = s := by field_simp
  rwa [hJs] at this

omit [AddCommGroup G] [Fintype G] in
theorem prod_one_add_le_pow_card {ι : Type*} (t : Finset ι) (ht : t.Nonempty) {a : ι → ℝ}
    (ha : ∀ i ∈ t, 0 ≤ a i) :
    ∏ i ∈ t, (1 + a i) ≤ (1 + (∑ i ∈ t, a i) / t.card) ^ t.card := by
  have hf : ∀ i ∈ t, 0 ≤ 1 + a i := fun i hi => by linarith [ha i hi]
  have hcard : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hw' : ∑ _i ∈ t, (1 : ℝ) / t.card = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted (s := t)
    (fun _ => (1 : ℝ) / t.card) (fun i => 1 + a i)
    (fun _ _ => div_nonneg zero_le_one hcard.le) hw' hf
  have hprod : ∏ i ∈ t, (1 + a i) ^ ((1 : ℝ) / t.card) =
      (∏ i ∈ t, (1 + a i)) ^ ((1 : ℝ) / t.card) :=
    Real.finsetProd_rpow t (fun i => 1 + a i) hf _
  have havg : ∑ i ∈ t, ((1 : ℝ) / t.card) * (1 + a i) = 1 + (∑ i ∈ t, a i) / t.card := by
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    field_simp
  rw [hprod, havg] at hgm
  have h0 : 0 ≤ ∏ i ∈ t, (1 + a i) := prod_nonneg fun i hi => hf i hi
  have h1 : 0 ≤ 1 + (∑ i ∈ t, a i) / t.card := by
    have : 0 ≤ (∑ i ∈ t, a i) / t.card :=
      div_nonneg (sum_nonneg fun i hi => ha i hi) hcard.le
    linarith
  have := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) hgm t.card
  rwa [← Real.rpow_natCast, ← Real.rpow_mul h0, one_div,
    inv_mul_cancel₀ (by exact_mod_cast ht.card_pos.ne'), Real.rpow_one] at this

omit [AddCommGroup G] [Fintype G] in
theorem sum_mul_weighted_eq {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (w : ι → ℝ) (k : ι → κ → ℝ) (f : κ → ℝ) :
    ∑ x ∈ t, f x * ∑ i ∈ s, w i * k i x = ∑ i ∈ s, w i * ∑ x ∈ t, f x * k i x := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring

omit [AddCommGroup G] [Fintype G] in
theorem sum_pow_filter_add {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (c : ι → ℝ) (n : ℕ) :
    ∑ i ∈ s.filter P, c i ^ n + ∑ i ∈ s.filter (fun i => ¬ P i), c i ^ n = ∑ i ∈ s, c i ^ n :=
  sum_filter_add_sum_filter_not s P (fun i => c i ^ n)

end Erdos142Lean.CapSet.BigJump
