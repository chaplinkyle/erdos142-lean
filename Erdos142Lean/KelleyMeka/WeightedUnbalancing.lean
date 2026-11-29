/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.SpectralPositivity

/-!
# Weighted spectral positivity and weighted unbalancing

The relative Kelley–Meka step measures moments of an autocorrelation against a weight
`ν = g ∘ g` (for instance `g = 1_{B'}` for a narrow Bohr set `B'`) instead of uniformly on `G`.
Two facts make the global argument go through for such weights.

* **Weighted spectral positivity** (`sum_autocorrR_mul_pow_nonneg`): for all real `f, g` and
  every `k`, `∑ₓ (g ∘ g)(x) (f ∘ f)(x)^k ≥ 0`. The proof is physical: the sum equals
  `∑_{d ∈ G^k} (∑_z g(z) ∏ᵢ f(z + dᵢ))²` (`sum_autocorrR_mul_pow_eq`).
* **Weighted unbalancing** (`unbalance_weighted`): `Erdos142Lean.KelleyMeka.unbalance` with the
  counting measure replaced by any nonnegative weight `w`.

## References

* T. F. Bloom, O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, Essent. Number Theory 2 (2023).
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `(f ∘ f)(x)^k = ∑_{y ∈ G^k} ∏ᵢ f(yᵢ) f(yᵢ + x)`. -/
lemma autocorrR_pow_eq (f : G → ℝ) (k : ℕ) (x : G) :
    autocorrR f x ^ k = ∑ y : Fin k → G, ∏ i, (f (y i) * f (y i + x)) := by
  rw [autocorrR, ← Fin.prod_const, Fintype.prod_sum]

/-- `∑ₓ (g ∘ g)(x) (f ∘ f)(x)^k = ∑_{d ∈ G^k} (∑_z g(z) ∏ᵢ f(z + dᵢ))²`. -/
theorem sum_autocorrR_mul_pow_eq (f g : G → ℝ) (k : ℕ) :
    ∑ x, autocorrR g x * autocorrR f x ^ k =
      ∑ d : Fin k → G, (∑ z, g z * ∏ i, f (z + d i)) ^ 2 := by
  set Φ : (Fin k → G) → G → ℝ := fun d w => g w * ∏ i, f (w + d i) with hΦ
  have h1 : ∀ x, autocorrR g x * autocorrR f x ^ k =
      ∑ z, ∑ d : Fin k → G, Φ d z * Φ d (z + x) := by
    intro x
    rw [autocorrR_pow_eq, autocorrR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft (fun _ => -z)) _ _ fun y => ?_
    simp only [hΦ, Equiv.coe_addLeft, Pi.add_apply]
    have e1 : ∀ i, z + (-z + y i) = y i := fun i => by abel
    have e2 : ∀ i, z + x + (-z + y i) = y i + x := fun i => by abel
    simp only [e1, e2, Finset.prod_mul_distrib]
    ring
  have h2 : ∀ d, (∑ z, Φ d z) ^ 2 = ∑ z, ∑ x, Φ d z * Φ d (z + x) := by
    intro d
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun z _ =>
      (Fintype.sum_equiv (Equiv.addLeft z) _ _ fun x => rfl).symm
  simp_rw [h1]
  calc ∑ x, ∑ z, ∑ d : Fin k → G, Φ d z * Φ d (z + x)
      = ∑ z, ∑ x, ∑ d : Fin k → G, Φ d z * Φ d (z + x) := Finset.sum_comm
    _ = ∑ z, ∑ d : Fin k → G, ∑ x, Φ d z * Φ d (z + x) :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ d : Fin k → G, ∑ z, ∑ x, Φ d z * Φ d (z + x) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => (h2 d).symm

/-- **Weighted spectral positivity.** `∑ₓ (g ∘ g)(x) (f ∘ f)(x)^k ≥ 0` for all real
`f, g` and every `k`. -/
theorem sum_autocorrR_mul_pow_nonneg (f g : G → ℝ) (k : ℕ) :
    0 ≤ ∑ x, autocorrR g x * autocorrR f x ^ k := by
  rw [sum_autocorrR_mul_pow_eq]
  positivity

/-- For odd `k` and `∑ w gᵏ ≥ 0`: `∑ w |g|ᵏ ≤ 2 ∑ w max(g, 0)ᵏ`. -/
theorem sum_weight_abs_pow_le {ι : Type*} (s : Finset ι) (w g : ι → ℝ) {k : ℕ}
    (hk : Odd k) (hpos : 0 ≤ ∑ i ∈ s, w i * g i ^ k) :
    ∑ i ∈ s, w i * |g i| ^ k ≤ 2 * ∑ i ∈ s, w i * max (g i) 0 ^ k := by
  have hpt : ∀ i, w i * |g i| ^ k + w i * g i ^ k = 2 * (w i * max (g i) 0 ^ k) := by
    intro i
    rcases le_or_gt 0 (g i) with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_neg h, max_eq_right h.le, hk.neg_pow, zero_pow hk.pos.ne']; ring
  have := Finset.sum_congr rfl fun i (_ : i ∈ s) => hpt i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
  linarith

/-- **Weighted unbalancing.** Let `w ≥ 0`, `-1 ≤ f ≤ L` on `s`, `k` odd with
`∑ w fᵏ ≥ 0`, `∑ w |f|ᵏ ≥ (∑ w) εᵏ` and `(3/4)^k ≤ 1/4`. If
`4 Lᵏ (1 + ε/2)^p ≤ εᵏ (1 + 3ε/4)^p`, then `∑ w (1 + f)^p ≥ (∑ w)(1 + ε/2)^p`. -/
theorem unbalance_weighted {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {k p : ℕ} {ε L : ℝ}
    (hε : 0 < ε) (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hlow : ∀ i ∈ s, -1 ≤ f i) (hup : ∀ i ∈ s, f i ≤ L)
    (hpos : 0 ≤ ∑ i ∈ s, w i * f i ^ k)
    (hbig : (∑ i ∈ s, w i) * ε ^ k ≤ ∑ i ∈ s, w i * |f i| ^ k)
    (hp : 4 * L ^ k * (1 + ε / 2) ^ p ≤ ε ^ k * (1 + 3 * ε / 4) ^ p) :
    (∑ i ∈ s, w i) * (1 + ε / 2) ^ p ≤ ∑ i ∈ s, w i * (1 + f i) ^ p := by
  classical
  set T := s.filter fun i => 3 * ε / 4 ≤ f i with hT
  set O := s.filter fun i => ¬ 3 * ε / 4 ≤ f i with hO
  set W := ∑ i ∈ s, w i with hW
  set WT := ∑ i ∈ T, w i with hWT
  have hplus := sum_weight_abs_pow_le s w f hk hpos
  have hWO : ∑ i ∈ O, w i ≤ W :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hw i hi
  have hout : ∑ i ∈ O, w i * max (f i) 0 ^ k ≤ (∑ i ∈ O, w i) * (3 * ε / 4) ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_filter.1 hi
    push Not at hi'
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right _ _) (max_le hi'.2.le (by positivity)) k) (hw i hi'.1)
  have hin : ∑ i ∈ T, w i * max (f i) 0 ^ k ≤ WT * L ^ k := by
    rw [hWT, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_filter.1 hi
    have hfi : 0 ≤ f i := le_trans (by positivity) hi'.2
    rw [max_eq_left hfi]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hfi (hup i hi'.1) k) (hw i hi'.1)
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i => 3 * ε / 4 ≤ f i)
    (fun i => w i * max (f i) 0 ^ k)
  rw [← hT, ← hO] at hsplit
  have h34 : (3 * ε / 4) ^ k = (3 / 4) ^ k * ε ^ k := by rw [← mul_pow]; ring
  have hεk : 0 < ε ^ k := by positivity
  have hW0 : 0 ≤ W := Finset.sum_nonneg hw
  have hO0 : 0 ≤ ∑ i ∈ O, w i := Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.1 hi).1
  have hTL : W * ε ^ k ≤ 4 * (WT * L ^ k) := by
    have h1 : (∑ i ∈ O, w i) * (3 * ε / 4) ^ k ≤ W * ε ^ k / 4 := by
      rw [h34]
      calc (∑ i ∈ O, w i) * ((3 / 4) ^ k * ε ^ k) ≤ W * ((1 / 4) * ε ^ k) := by gcongr
        _ = W * ε ^ k / 4 := by ring
    linarith
  have hTsum : WT * (1 + 3 * ε / 4) ^ p ≤ ∑ i ∈ s, w i * (1 + f i) ^ p := by
    calc WT * (1 + 3 * ε / 4) ^ p = ∑ i ∈ T, w i * (1 + 3 * ε / 4) ^ p := by
          rw [hWT, Finset.sum_mul]
      _ ≤ ∑ i ∈ T, w i * (1 + f i) ^ p := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_filter.1 hi
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith [hi'.2]) p) (hw i hi'.1)
      _ ≤ ∑ i ∈ s, w i * (1 + f i) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i hi _ => mul_nonneg (hw i hi) (pow_nonneg (by linarith [hlow i hi]) p)
  have hWT0 : 0 ≤ WT := Finset.sum_nonneg fun i hi => hw i (Finset.mem_filter.1 hi).1
  have hfin : W * ε ^ k * (1 + ε / 2) ^ p ≤ ε ^ k * (WT * (1 + 3 * ε / 4) ^ p) := by
    calc W * ε ^ k * (1 + ε / 2) ^ p ≤ 4 * (WT * L ^ k) * (1 + ε / 2) ^ p := by gcongr
      _ = WT * (4 * L ^ k * (1 + ε / 2) ^ p) := by ring
      _ ≤ WT * (ε ^ k * (1 + 3 * ε / 4) ^ p) := by gcongr
      _ = ε ^ k * (WT * (1 + 3 * ε / 4) ^ p) := by ring
  have : W * (1 + ε / 2) ^ p ≤ WT * (1 + 3 * ε / 4) ^ p := by
    rw [mul_assoc, mul_comm (ε ^ k), ← mul_assoc] at hfin
    exact le_of_mul_le_mul_right (by linarith) hεk
  linarith

end Erdos142Lean.KelleyMeka
