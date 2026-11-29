/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.MomentComparison
import Erdos142Lean.ForMathlib.Combinatorics.ThreeAPFreeAffine

/-!
# Kelley–Meka, step 1: a 3-AP-free set has a large balanced autocorrelation moment

Let `A` be a 3-AP-free subset of a finite abelian group `G` in which doubling is injective
(for instance `|G|` odd), with `N = |G|`. Counting the (only trivial) progressions
`a + c = 2b` as `∑_{b ∈ A} (1_A ∗ 1_A)(2b) = |A|`, Hölder's inequality over the doubled set
`2·A` and the convolution/autocorrelation comparison give, for every `m`,

  `(|A|³/N - |A|)^(2m+2) ≤ |A|^(2m+1) ∑_x |(1_A ∘ 1_A)(x) - |A|²/N|^(2m+2)`.

Normalising by `μ_A = 1_A / α` with `α = |A|/N`, and assuming `α² N ≥ 2`, this reads
`𝔼_x |μ_A ∘ μ_A - 1|^(2m+2) ≥ α / 4^(m+1)` (`sum_balancedAutocorr_pow_ge_of_dense`): the
`L^{2m+2}` norm of `μ_A ∘ μ_A - 1` is at least `1/4` once `2m + 2 ≥ log₂(1/α)`. This is the
starting point of the Kelley–Meka argument; the next steps (spectral positivity, unbalancing,
`Erdos142Lean.Fourier.sum_balancedAutocorr_pow_nonneg` and
`Erdos142Lean.Fourier.sum_abs_pow_le_two_mul_sum_posPart_pow`) turn it into a density
increment `‖μ_A ∘ μ_A‖_k ≥ 1 + c`.

## Main results

* `Erdos142Lean.KelleyMeka.convR_indR_double`: `(1_A ∗ 1_A)(2b) = 1` for `b ∈ A`.
* `Erdos142Lean.KelleyMeka.holder_balancedAutocorr`: the displayed inequality.
* `Erdos142Lean.KelleyMeka.sum_balancedAutocorr_pow_ge_of_dense`: its normalised form.
* `Erdos142Lean.KelleyMeka.rothNumberNat_balancedAutocorr`: the integer form, for a maximal
  3-AP-free subset of `{0, …, N-1}` embedded in `ZMod (2N+1)`.
* `Erdos142Lean.KelleyMeka.double_injective_of_odd_card`: doubling is injective when `|G|` is odd.

## References

* Z. Kelley, R. Meka, *Strong bounds for 3-progressions*, FOCS 2023, Section 3.
* T. F. Bloom, O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic
  progressions*, 2023.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The real indicator function of a finset. -/
def indR (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0

omit [DecidableEq G] in
/-- In a group of odd order, `x ↦ x + x` is injective. -/
lemma double_injective_of_odd_card (hG : Odd (Fintype.card G)) :
    Function.Injective fun x : G => x + x := by
  intro x y hxy
  have h2 : 2 • (x - y) = 0 := by
    simp only at hxy
    rw [two_nsmul, sub_add_sub_comm, hxy, sub_self]
  have hd : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hc : addOrderOf (x - y) ∣ Fintype.card G := addOrderOf_dvd_card
  have h1 : addOrderOf (x - y) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact h
    · rw [h] at hc; exact absurd (even_iff_two_dvd.2 hc) (Nat.not_even_iff_odd.2 hG)
  rw [← sub_eq_zero]; exact AddMonoid.addOrderOf_eq_one_iff.1 h1

omit [AddCommGroup G] in
/-- `∑_x 1_A(x) = |A|`. -/
lemma sum_indR (A : Finset G) : ∑ x, indR A x = A.card := by
  simp [indR, Finset.sum_ite_mem]

/-- In a 3-AP-free set, `(1_A ∗ 1_A)(b + b) = 1` for every `b ∈ A`: the only solution of
`a + c = b + b` with `a, c ∈ A` is `a = c = b`. -/
lemma convR_indR_double (A : Finset G) (hA : ThreeAPFree (A : Set G)) {b : G} (hb : b ∈ A) :
    convR (indR A) (b + b) = 1 := by
  rw [convR, Finset.sum_eq_single b]
  · simp [indR, hb]
  · intro a _ hab
    simp only [indR]
    split_ifs with h1 h2
    · exact absurd (hA h1 hb h2 (by abel)) hab
    · simp
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Kelley–Meka, Hölder step.** If `A` is 3-AP-free and doubling is injective, then
`(|A|³/N - |A|)^(2m+2) ≤ |A|^(2m+1) ∑_x |(1_A ∘ 1_A)(x) - |A|²/N|^(2m+2)`. -/
theorem holder_balancedAutocorr (hinj : Function.Injective fun x : G => x + x) (A : Finset G)
    (hA : ThreeAPFree (A : Set G)) (m : ℕ) :
    ((A.card : ℝ) ^ 3 / Fintype.card G - A.card) ^ (2 * (m + 1)) ≤
      (A.card : ℝ) ^ (2 * m + 1) *
        ∑ x, |autocorrR (indR A) x - (A.card : ℝ) ^ 2 / Fintype.card G| ^ (2 * (m + 1)) := by
  set c : ℝ := (A.card : ℝ) ^ 2 / Fintype.card G with hc
  set g : G → ℝ := fun x => convR (indR A) x - c with hg
  set C := A.image fun x => x + x with hC
  have hCcard : C.card = A.card := Finset.card_image_of_injective _ hinj
  have hsum : ∑ z ∈ C, g z = A.card - A.card * c := by
    rw [hC, Finset.sum_image fun x _ y _ h => hinj h]
    rw [Finset.sum_congr rfl fun b hb =>
      (show g (b + b) = 1 - c by simp only [hg]; rw [convR_indR_double A hA hb])]
    simp
  have hH := abs_sum_pow_le_card_pow_mul_sum C g (2 * m + 1)
  rw [hsum, hCcard, show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at hH
  have hcmp := sum_convR_sub_pow_le (indR A) (m + 1)
  rw [sum_indR] at hcmp
  have heq : ((A.card : ℝ) ^ 3 / Fintype.card G - A.card) = -(A.card - A.card * c) := by
    rw [hc]; ring
  rw [heq, ← (even_two_mul (m + 1)).pow_abs, abs_neg]
  calc |(A.card : ℝ) - A.card * c| ^ (2 * (m + 1))
      ≤ (A.card : ℝ) ^ (2 * m + 1) * ∑ x, |g x| ^ (2 * (m + 1)) := hH
    _ ≤ _ := by gcongr

/-- **Kelley–Meka, step 1 (normalised).** If `A` is 3-AP-free, doubling is injective and
`2N ≤ |A|²`, i.e. `α² N ≥ 2`, then with `μ_A ∘ μ_A = (N/|A|²) (1_A ∘ 1_A)`,
`∑_x |μ_A ∘ μ_A (x) - 1|^(2m+2) ≥ |A| / 4^(m+1)`, i.e. `𝔼_x |μ_A ∘ μ_A - 1|^(2m+2) ≥ α/4^(m+1)`.
-/
theorem sum_balancedAutocorr_pow_ge_of_dense (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdense : 2 * (Fintype.card G : ℝ) ≤ (A.card : ℝ) ^ 2) (m : ℕ) :
    (A.card : ℝ) / 4 ^ (m + 1) ≤
      ∑ x, |(Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * autocorrR (indR A) x - 1| ^ (2 * (m + 1))
    := by
  set N : ℝ := (Fintype.card G : ℝ) with hN
  set a : ℝ := (A.card : ℝ) with ha
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have ha0 : 0 < a := by
    by_contra h
    push Not at h
    have : a = 0 := le_antisymm h (by rw [ha]; positivity)
    rw [this] at hdense; norm_num at hdense; linarith
  have hH := holder_balancedAutocorr hinj A hA m
  rw [← hN, ← ha] at hH
  -- rescale the right-hand side
  have hscale : ∀ x, |N / a ^ 2 * autocorrR (indR A) x - 1| =
      N / a ^ 2 * |autocorrR (indR A) x - a ^ 2 / N| := by
    intro x
    rw [show N / a ^ 2 * autocorrR (indR A) x - 1 =
      N / a ^ 2 * (autocorrR (indR A) x - a ^ 2 / N) by field_simp, abs_mul,
      abs_of_pos (by positivity)]
  simp_rw [hscale, mul_pow, ← Finset.mul_sum]
  set S := ∑ x, |autocorrR (indR A) x - a ^ 2 / N| ^ (2 * (m + 1))
  have hlow : a ^ 3 / (2 * N) ≤ a ^ 3 / N - a := by
    rw [div_le_iff₀ (by positivity)]
    have : a ^ 3 / N * (2 * N) = 2 * a ^ 3 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hdense ha0.le]
  have hlow' : (a ^ 3 / (2 * N)) ^ (2 * (m + 1)) ≤ a ^ (2 * m + 1) * S :=
    (pow_le_pow_left₀ (by positivity) hlow _).trans hH
  -- now divide out
  have key : a / 4 ^ (m + 1) * a ^ (2 * m + 1) = (a ^ 3 / (2 * N)) ^ (2 * (m + 1)) *
      (N / a ^ 2) ^ (2 * (m + 1)) := by
    rw [← mul_pow]
    have : a ^ 3 / (2 * N) * (N / a ^ 2) = a / 2 := by field_simp
    rw [this, div_pow, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ]
    ring
  have hpos : 0 < a ^ (2 * m + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  rw [key]
  calc (a ^ 3 / (2 * N)) ^ (2 * (m + 1)) * (N / a ^ 2) ^ (2 * (m + 1))
      ≤ a ^ (2 * m + 1) * S * (N / a ^ 2) ^ (2 * (m + 1)) := by gcongr
    _ = (N / a ^ 2) ^ (2 * (m + 1)) * S * a ^ (2 * m + 1) := by ring

/-- **Kelley–Meka, step 1, for `r₃(N)`.** Let `r = rothNumberNat N` and `M = 2N + 1`. If
`2M ≤ r²`, a maximal 3-AP-free subset of `{0, …, N-1}`, embedded in `ZMod M`, is a 3-AP-free
set `A` with `|A| = r` and `∑_x |(M/r²)(1_A ∘ 1_A)(x) - 1|^(2m+2) ≥ r / 4^(m+1)`. -/
theorem rothNumberNat_balancedAutocorr (N m : ℕ)
    (hdense : 2 * ((2 * N + 1 : ℕ) : ℝ) ≤ (rothNumberNat N : ℝ) ^ 2) :
    ∃ A : Finset (ZMod (2 * N + 1)), A.card = rothNumberNat N ∧
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) ∧
      (rothNumberNat N : ℝ) / 4 ^ (m + 1) ≤
        ∑ x, |((2 * N + 1 : ℕ) : ℝ) / (rothNumberNat N : ℝ) ^ 2 * autocorrR (indR A) x - 1| ^
          (2 * (m + 1)) := by
  obtain ⟨B, hBsub, hBcard, hB⟩ := rothNumberNat_spec N
  have hBN : ∀ a ∈ B, a < N := fun a ha => Finset.mem_range.mp (hBsub ha)
  have hfree := threeAPFree_cast_zmod (M := 2 * N + 1) hBN (by omega) hB
  have hcard := card_image_cast_zmod (M := 2 * N + 1) (A := B)
    (fun a ha => by have := hBN a ha; omega)
  have hodd : Odd (Fintype.card (ZMod (2 * N + 1))) := by rw [ZMod.card]; exact ⟨N, rfl⟩
  refine ⟨_, hcard.trans hBcard, hfree, ?_⟩
  have key := sum_balancedAutocorr_pow_ge_of_dense (double_injective_of_odd_card hodd) _ hfree
    (by rw [ZMod.card, hcard, hBcard]; exact hdense) m
  rw [ZMod.card, hcard, hBcard] at key
  exact key

end Erdos142Lean.KelleyMeka
