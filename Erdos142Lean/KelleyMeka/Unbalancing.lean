/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Holder
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Kelley–Meka, step 2: unbalancing

From step 1 (`Erdos142Lean.KelleyMeka.sum_balancedAutocorr_pow_ge_of_dense`), the balanced
function `f = μ_A ∘ μ_A - 1` of a dense 3-AP-free set has a large even moment. Spectral
positivity makes its odd moments nonnegative, and an elementary unbalancing argument turns this
into a large moment of `μ_A ∘ μ_A` itself:

  `𝔼_x (μ_A ∘ μ_A)(x)^p ≥ (9/8)^p`,

i.e. `‖μ_A ∘ μ_A‖_p ≥ 1 + 1/8`, for `p ≳ log²(1/α)`. Kelley–Meka obtain `p ≍ log(1/α)` with a
sharper unbalancing step. Either version is the input to their sifting (dependent random
choice) step.

## Main results

* `Erdos142Lean.KelleyMeka.mean_pow_le_mean_pow`: monotonicity of normalised `ℓ^a` norms,
  `(𝔼 g^a)^b ≤ (𝔼 g^b)^a` for `g ≥ 0` and `1 ≤ a ≤ b`.
* `Erdos142Lean.KelleyMeka.unbalance`: a function `f ≥ -1` with `f ≤ L`, nonnegative `k`-th
  moment and `𝔼|f|^k ≥ ε^k` (`k` odd) has `𝔼 (1 + f)^p ≥ (1 + ε/2)^p` once
  `4 L^k (1 + ε/2)^p ≤ ε^k (1 + 3ε/4)^p`.
* `Erdos142Lean.KelleyMeka.sum_normAutocorr_pow_ge`: the unbalanced moment bound for 3-AP-free
  sets, and `Erdos142Lean.KelleyMeka.rothNumberNat_normAutocorr`, its integer form.

## References

* Z. Kelley, R. Meka, *Strong bounds for 3-progressions*, FOCS 2023, Section 4.
* T. F. Bloom, O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic
  progressions*, 2023.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Fourier

/-- **Monotonicity of normalised moments.** For `g ≥ 0` on a nonempty finset and
`1 ≤ a ≤ b`, `((∑ g^a)/|s|)^b ≤ ((∑ g^b)/|s|)^a`. -/
theorem mean_pow_le_mean_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((∑ i ∈ s, g i ^ a) / s.card) ^ b ≤ ((∑ i ∈ s, g i ^ b) / s.card) ^ a := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hp : (1 : ℝ) ≤ (b : ℝ) / a := by
    rw [le_div_iff₀ haR, one_mul]; exact_mod_cast hab
  have hJ := Real.rpow_arith_mean_le_arith_mean_rpow s (fun _ => (s.card : ℝ)⁻¹)
    (fun i => g i ^ a) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun i hi => pow_nonneg (hg i hi) a) hp
  have hz : ∀ i ∈ s, (g i ^ a) ^ ((b : ℝ) / a) = g i ^ b := by
    intro i hi
    rw [← Real.rpow_natCast (g i) a, ← Real.rpow_mul (hg i hi), mul_div_cancel₀ _ haR.ne',
      Real.rpow_natCast]
  replace hJ := hJ.trans_eq (Finset.sum_congr rfl fun i hi => by rw [hz i hi])
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hJ
  have hm : 0 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, g i ^ a :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi => pow_nonneg (hg i hi) a)
  have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hm _) hJ a
  rw [← Real.rpow_natCast (((s.card : ℝ)⁻¹ * ∑ i ∈ s, g i ^ a) ^ ((b : ℝ) / a)) a,
    ← Real.rpow_mul hm, div_mul_cancel₀ _ haR.ne', Real.rpow_natCast] at h2
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact h2

/-- **Unbalancing.** Let `f` on a finset of size `N > 0` satisfy `-1 ≤ f ≤ L`, let `k` be odd
with `∑ f^k ≥ 0`, `∑ |f|^k ≥ N ε^k` and `(3/4)^k ≤ 1/4`. If `4 L^k (1+ε/2)^p ≤ ε^k (1+3ε/4)^p`
then `∑ (1 + f)^p ≥ N (1 + ε/2)^p`. -/
theorem unbalance {ι : Type*} (s : Finset ι) (f : ι → ℝ) {k p : ℕ} {ε L : ℝ} (hε : 0 < ε)
    (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4) (hlow : ∀ i ∈ s, -1 ≤ f i)
    (hup : ∀ i ∈ s, f i ≤ L) (hpos : 0 ≤ ∑ i ∈ s, f i ^ k)
    (hbig : s.card * ε ^ k ≤ ∑ i ∈ s, |f i| ^ k)
    (hp : 4 * L ^ k * (1 + ε / 2) ^ p ≤ ε ^ k * (1 + 3 * ε / 4) ^ p) :
    s.card * (1 + ε / 2) ^ p ≤ ∑ i ∈ s, (1 + f i) ^ p := by
  classical
  set T := s.filter fun i => 3 * ε / 4 ≤ f i with hT
  have hplus := sum_abs_pow_le_two_mul_sum_posPart_pow s f hk hpos
  -- the positive part outside `T` is small
  have hout : ∑ i ∈ s.filter (fun i => ¬ 3 * ε / 4 ≤ f i), max (f i) 0 ^ k ≤
      (s.filter (fun i => ¬ 3 * ε / 4 ≤ f i)).card * (3 * ε / 4) ^ k := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := (Finset.mem_filter.1 hi).2
    push Not at hi'
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le hi'.le (by positivity)) k
  have hcard_out : ((s.filter (fun i => ¬ 3 * ε / 4 ≤ f i)).card : ℝ) ≤ s.card := by
    exact_mod_cast Finset.card_filter_le _ _
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i => 3 * ε / 4 ≤ f i)
    (fun i => max (f i) 0 ^ k)
  have h34 : (3 * ε / 4) ^ k = (3 / 4) ^ k * ε ^ k := by rw [← mul_pow]; ring
  -- so the positive part on `T` is large, and `|T| L^k ≥ N ε^k / 4`
  have hin : ∑ i ∈ T, max (f i) 0 ^ k ≤ T.card * L ^ k := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_filter.1 hi
    have hfi : 0 ≤ f i := le_trans (by positivity) hi'.2
    rw [max_eq_left hfi]
    exact pow_le_pow_left₀ hfi (hup i hi'.1) k
  have hεk : 0 < ε ^ k := by positivity
  have hTL : s.card * ε ^ k ≤ 4 * (T.card * L ^ k) := by
    have h1 : (s.filter (fun i => ¬ 3 * ε / 4 ≤ f i)).card * (3 * ε / 4) ^ k ≤
        s.card * ε ^ k / 4 := by
      rw [h34]
      calc ((s.filter (fun i => ¬ 3 * ε / 4 ≤ f i)).card : ℝ) * ((3 / 4) ^ k * ε ^ k)
          ≤ s.card * ((1 / 4) * ε ^ k) := by gcongr
        _ = s.card * ε ^ k / 4 := by ring
    linarith
  -- the moment of `1 + f` on `T`
  have hTsum : T.card * (1 + 3 * ε / 4) ^ p ≤ ∑ i ∈ s, (1 + f i) ^ p := by
    calc (T.card : ℝ) * (1 + 3 * ε / 4) ^ p = ∑ i ∈ T, (1 + 3 * ε / 4) ^ p := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, (1 + f i) ^ p := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact pow_le_pow_left₀ (by positivity) (by linarith [(Finset.mem_filter.1 hi).2]) p
      _ ≤ ∑ i ∈ s, (1 + f i) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i hi _ => pow_nonneg (by linarith [hlow i hi]) p
  -- combine
  have hq : 0 < (1 + 3 * ε / 4) ^ p := by positivity
  have hfin : s.card * ε ^ k * (1 + ε / 2) ^ p ≤ ε ^ k * (T.card * (1 + 3 * ε / 4) ^ p) := by
    have hcard0 : (0 : ℝ) ≤ s.card := by positivity
    calc s.card * ε ^ k * (1 + ε / 2) ^ p ≤ 4 * (T.card * L ^ k) * (1 + ε / 2) ^ p := by
          gcongr
      _ = T.card * (4 * L ^ k * (1 + ε / 2) ^ p) := by ring
      _ ≤ T.card * (ε ^ k * (1 + 3 * ε / 4) ^ p) := by gcongr
      _ = ε ^ k * (T.card * (1 + 3 * ε / 4) ^ p) := by ring
  have : s.card * (1 + ε / 2) ^ p ≤ T.card * (1 + 3 * ε / 4) ^ p := by
    rw [mul_assoc, mul_comm (ε ^ k), ← mul_assoc] at hfin
    exact le_of_mul_le_mul_right (by linarith) hεk
  linarith

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- `0 ≤ (1_A ∘ 1_A)(x) ≤ |A|`. -/
lemma autocorrR_indR_mem [DecidableEq G] (A : Finset G) (x : G) :
    0 ≤ autocorrR (indR A) x ∧ autocorrR (indR A) x ≤ A.card := by
  have h01 : ∀ y, 0 ≤ indR A y ∧ indR A y ≤ 1 := fun y => by
    unfold indR; split_ifs <;> norm_num
  refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg (h01 y).1 (h01 _).1, ?_⟩
  rw [← sum_indR A, autocorrR]
  exact Finset.sum_le_sum fun y _ =>
    mul_le_of_le_one_right (h01 y).1 (h01 _).2

/-- **Kelley–Meka, steps 1–2 combined.** Let `A` be 3-AP-free in a group where doubling is
injective, with `N = |G|`, `2N ≤ |A|²`, `N ≤ |A| 4^(m+1)` (i.e. `2m + 2 ≥ log₂(1/α)`) and
`m ≥ 1`. If `p` satisfies `4 (N/|A|)^(2m+3) (9/8)^p ≤ (1/4)^(2m+3) (19/16)^p`, then
`∑_x (μ_A ∘ μ_A)(x)^p ≥ N (9/8)^p`, where `μ_A ∘ μ_A = (N/|A|²)(1_A ∘ 1_A)`. -/
theorem sum_normAutocorr_pow_ge (hinj : Function.Injective fun x : G => x + x) (A : Finset G)
    (hA : ThreeAPFree (A : Set G)) (hdense : 2 * (Fintype.card G : ℝ) ≤ (A.card : ℝ) ^ 2)
    {m p : ℕ} (hm : 1 ≤ m) (hα : (Fintype.card G : ℝ) ≤ A.card * 4 ^ (m + 1))
    (hp : 4 * ((Fintype.card G : ℝ) / A.card) ^ (2 * m + 3) * (9 / 8) ^ p ≤
      (1 / 4) ^ (2 * m + 3) * (19 / 16) ^ p) :
    (Fintype.card G : ℝ) * (9 / 8) ^ p ≤
      ∑ x, ((Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 * autocorrR (indR A) x) ^ p := by
  set N : ℝ := (Fintype.card G : ℝ) with hN
  set a : ℝ := (A.card : ℝ) with ha
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have ha0 : 0 < a := by
    by_contra h
    push Not at h
    have : a = 0 := le_antisymm h (by rw [ha]; positivity)
    rw [this] at hdense; norm_num at hdense; linarith
  set f : G → ℝ := fun x => N / a ^ 2 * autocorrR (indR A) x - 1 with hf
  set k := 2 * m + 3 with hk
  have hkodd : Odd k := ⟨m + 1, by omega⟩
  -- spectral positivity
  have hpos : 0 ≤ ∑ x, f x ^ k := by
    have h := sum_balancedAutocorr_pow_nonneg (indR A) k
    rw [sum_indR] at h
    have heq : ∀ x, f x ^ k = (N / a ^ 2) ^ k * (autocorrR (indR A) x - a ^ 2 / N) ^ k := by
      intro x
      rw [← mul_pow]; congr 1; simp only [hf]; field_simp
    simp_rw [heq, ← Finset.mul_sum]
    exact mul_nonneg (by positivity) h
  -- the large even moment from step 1, then an odd one
  have h1 := sum_balancedAutocorr_pow_ge_of_dense hinj A hA hdense m
  rw [← hN, ← ha] at h1
  have hcard : ((Finset.univ : Finset G).card : ℝ) = N := by rw [Finset.card_univ]
  have heven : N * (1 / 4) ^ (2 * (m + 1)) ≤ ∑ x, |f x| ^ (2 * (m + 1)) := by
    refine le_trans ?_ h1
    rw [pow_mul, show ((1 : ℝ) / 4) ^ 2 = 1 / 16 by norm_num, div_pow, one_pow,
      show (4 : ℝ) ^ (m + 1) = 4 ^ (m + 1) from rfl]
    have h16 : (16 : ℝ) ^ (m + 1) = 4 ^ (m + 1) * 4 ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    rw [h16, le_div_iff₀ (by positivity)]
    calc N * (1 / (4 ^ (m + 1) * 4 ^ (m + 1))) * 4 ^ (m + 1) = N / 4 ^ (m + 1) := by
          field_simp
      _ ≤ a := by rw [div_le_iff₀ (by positivity)]; exact hα
  have hodd : N * (1 / 4) ^ k ≤ ∑ x, |f x| ^ k := by
    have hmono := mean_pow_le_mean_pow Finset.univ Finset.univ_nonempty (fun x => |f x|)
      (fun _ _ => abs_nonneg _) (a := 2 * (m + 1)) (b := k) (by omega) (by omega)
    rw [hcard] at hmono
    have hlo : ((1 / 4 : ℝ) ^ k) ^ (2 * (m + 1)) ≤ ((∑ x, |f x| ^ (2 * (m + 1))) / N) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by rw [le_div_iff₀ hN0]; linarith) k
    have := (pow_le_pow_iff_left₀ (by positivity)
      (div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) hN0.le)
      (by omega : 2 * (m + 1) ≠ 0)).1 (hlo.trans hmono)
    rw [le_div_iff₀ hN0] at this
    linarith
  -- bounds on `f`
  have hflow : ∀ x ∈ (Finset.univ : Finset G), -1 ≤ f x := fun x _ => by
    have := (autocorrR_indR_mem A x).1
    simp only [hf]; nlinarith [div_nonneg hN0.le (sq_nonneg a)]
  have hfup : ∀ x ∈ (Finset.univ : Finset G), f x ≤ N / a := fun x _ => by
    have := (autocorrR_indR_mem A x).2
    simp only [hf]
    have h2 : N / a ^ 2 * autocorrR (indR A) x ≤ N / a ^ 2 * a :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : N / a ^ 2 * a = N / a := by field_simp
    linarith
  have hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 5 ≤ k)).trans (by norm_num)
  have key := unbalance Finset.univ f (k := k) (p := p) (ε := 1 / 4) (L := N / a)
    (by norm_num) hkodd hk4 hflow hfup hpos (by rw [hcard]; exact hodd)
    (by norm_num; norm_num at hp; linarith)
  rw [hcard] at key
  norm_num at key
  refine key.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
  simp only [hf]; ring

/-- **Kelley–Meka, steps 1–2, for `r₃(N)`.** With `r = rothNumberNat N` and `M = 2N + 1`, if
`2M ≤ r²`, `M ≤ r 4^(m+1)`, `m ≥ 1` and `4 (M/r)^(2m+3) (9/8)^p ≤ (1/4)^(2m+3) (19/16)^p`,
there is a 3-AP-free `A ⊆ ZMod M` with `|A| = r` and `∑_x ((M/r²)(1_A ∘ 1_A)(x))^p ≥ M (9/8)^p`.
-/
theorem rothNumberNat_normAutocorr (N : ℕ) {m p : ℕ} (hm : 1 ≤ m)
    (hdense : 2 * ((2 * N + 1 : ℕ) : ℝ) ≤ (rothNumberNat N : ℝ) ^ 2)
    (hα : ((2 * N + 1 : ℕ) : ℝ) ≤ rothNumberNat N * 4 ^ (m + 1))
    (hp : 4 * (((2 * N + 1 : ℕ) : ℝ) / rothNumberNat N) ^ (2 * m + 3) * (9 / 8) ^ p ≤
      (1 / 4) ^ (2 * m + 3) * (19 / 16) ^ p) :
    ∃ A : Finset (ZMod (2 * N + 1)), A.card = rothNumberNat N ∧
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) ∧
      ((2 * N + 1 : ℕ) : ℝ) * (9 / 8) ^ p ≤
        ∑ x, (((2 * N + 1 : ℕ) : ℝ) / (rothNumberNat N : ℝ) ^ 2 * autocorrR (indR A) x) ^ p := by
  obtain ⟨B, hBsub, hBcard, hB⟩ := rothNumberNat_spec N
  have hBN : ∀ a ∈ B, a < N := fun a ha => Finset.mem_range.mp (hBsub ha)
  have hfree := threeAPFree_cast_zmod (M := 2 * N + 1) hBN (by omega) hB
  have hcard := card_image_cast_zmod (M := 2 * N + 1) (A := B)
    (fun a ha => by have := hBN a ha; omega)
  have hodd : Odd (Fintype.card (ZMod (2 * N + 1))) := by rw [ZMod.card]; exact ⟨N, rfl⟩
  refine ⟨_, hcard.trans hBcard, hfree, ?_⟩
  have key := sum_normAutocorr_pow_ge (double_injective_of_odd_card hodd) _ hfree
    (by rw [ZMod.card, hcard, hBcard]; exact hdense) hm
    (by rw [ZMod.card, hcard, hBcard]; exact hα) (by rw [ZMod.card, hcard, hBcard]; exact hp)
  rw [ZMod.card, hcard, hBcard] at key
  exact key

end Erdos142Lean.KelleyMeka
