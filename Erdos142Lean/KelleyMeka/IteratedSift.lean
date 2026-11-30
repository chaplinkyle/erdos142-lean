/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.RelativeSiftStep

/-!
# Iterated sifting (Raghavan)

Let `g = c · 1_A ∘ 1_A`. Sifting produces a set `X` most of whose differences `b - a`
(`a, b ∈ X`) lie where `g > θ`. Raghavan (arXiv:2603.27045, Lemma 3.3) observes that one may
also ask that the **average** of `g` over these differences is at most `4θ`: if it is larger,
sift again inside `X` itself at the level `θ' = (average)/2 > 2θ`. Since `g ≤ c|A|`, this stops
after `J` rounds once `2^J θ > c|A|`, and each round costs a density factor
`(θ/(c|A|))^(n+1)/4`.

## Main results

* `Erdos142Lean.KelleyMeka.sum_autocorrR_indR_mul`
* `Erdos142Lean.KelleyMeka.iter_sift_step`
* `Erdos142Lean.KelleyMeka.exists_iterated_sift`
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Real

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [AddCommGroup G] in
/-- `∑_y 1_X(y) f(y) = ∑_{y ∈ X} f(y)`. -/
lemma sum_indR_mul (X : Finset G) (f : G → ℝ) :
    ∑ y, indR X y * f y = ∑ y ∈ X, f y := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ X)]
  have h0 : ∑ y ∈ univ.filter (· ∉ X), indR X y * f y = 0 :=
    Finset.sum_eq_zero fun y hy => by simp [indR, (Finset.mem_filter.1 hy).2]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact Finset.sum_congr rfl fun y hy => by simp [indR, hy]

/-- `∑ₓ (1_X ∘ 1_X)(x) F x = ∑_{a, b ∈ X} F (b - a)`. -/
lemma sum_autocorrR_indR_mul (X : Finset G) (F : G → ℝ) :
    ∑ x, autocorrR (indR X) x * F x = ∑ a ∈ X, ∑ b ∈ X, F (b - a) := by
  unfold autocorrR
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]
  rw [← sum_indR_mul X]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← sum_indR_mul X]
  exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun x => by simp

/-- `(1_A ∘ 1_A)(x) ≤ |A|`. -/
lemma autocorrR_indR_le_card (A : Finset G) (x : G) : autocorrR (indR A) x ≤ A.card := by
  unfold autocorrR
  calc ∑ y, indR A y * indR A (y + x) ≤ ∑ y, indR A y := Finset.sum_le_sum fun y _ => by
        unfold indR; split_ifs <;> norm_num
    _ = A.card := by simp [indR]

/-- **One round of iterated sifting.** If the average of `g = c · 1_A ∘ 1_A` over the
differences of `X` exceeds `4θ`, then some `X' ⊆ X` of size `≥ |X| (θ/(c|A|))^(n+1)/4` has
fewer than `4η|X'|²` differences where `g ≤ θ'`, for a level `θ' > 2θ`. -/
theorem iter_sift_step (A X : Finset G) (hA : A.Nonempty) (hX : X.Nonempty) {c θ η : ℝ}
    (hc : 0 < c) (hθ : 0 < θ) (n : ℕ) (hη : (1 / 2 : ℝ) ^ (n + 1) ≤ η)
    (hbig : 4 * θ * (X.card : ℝ) ^ 2 < c * ∑ a ∈ X, ∑ b ∈ X, autocorrR (indR A) (b - a)) :
    ∃ X' ⊆ X, ∃ θ', 2 * θ < θ' ∧ X'.Nonempty ∧
      (X.card : ℝ) * (θ / (c * A.card)) ^ (n + 1) / 4 ≤ X'.card ∧
      ∑ a ∈ X', ∑ b ∈ X', (if b - a ∈ univ.filter (fun x => c * autocorrR (indR A) x ≤ θ')
        then (1 : ℝ) else 0) < 4 * η * (X'.card : ℝ) ^ 2 := by
  classical
  set SG := ∑ a ∈ X, ∑ b ∈ X, autocorrR (indR A) (b - a) with hSG
  have hX0 : (0 : ℝ) < X.card := Nat.cast_pos.2 hX.card_pos
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  set θ' := c * SG / (2 * (X.card : ℝ) ^ 2) with hθ'
  have hθ'2 : 2 * θ < θ' := by
    rw [hθ', lt_div_iff₀ (by positivity)]; nlinarith
  have hθ'0 : 0 < θ' := by linarith
  set T := univ.filter (fun x => c * autocorrR (indR A) x ≤ θ') with hT
  set Q := ∑ x, autocorrR (indR X) x * autocorrR (indR A) x ^ (n + 1) with hQ
  -- Jensen: `Q ≥ SG^(n+1) / (|X|²)^n`
  have hjen : SG ^ (n + 1) / ((X.card : ℝ) ^ 2) ^ n ≤ Q := by
    have h := pow_sum_div_card_le_sum_pow (s := X ×ˢ X)
      (f := fun p : G × G => autocorrR (indR A) (p.2 - p.1))
      (fun p _ => autocorrR_nonneg A _) n
    rw [Finset.sum_product, card_product] at h
    rw [hQ, sum_autocorrR_indR_mul X, hSG]
    rw [Finset.sum_product] at h
    push_cast at h
    simpa [sq] using h
  have hQ' : (2 * θ' / c) ^ (n + 1) * (X.card : ℝ) ^ 2 ≤ Q := by
    refine le_trans (le_of_eq ?_) hjen
    have hSGe : SG = 2 * θ' / c * (X.card : ℝ) ^ 2 := by
      rw [hθ']; field_simp
    have hXn : ((X.card : ℝ) ^ 2) ^ n ≠ 0 := by positivity
    calc (2 * θ' / c) ^ (n + 1) * (X.card : ℝ) ^ 2
        = (2 * θ' / c) ^ (n + 1) * ((X.card : ℝ) ^ 2) ^ (n + 1) / ((X.card : ℝ) ^ 2) ^ n := by
          rw [pow_succ ((X.card : ℝ) ^ 2) n]; field_simp
      _ = SG ^ (n + 1) / ((X.card : ℝ) ^ 2) ^ n := by rw [hSGe, mul_pow]
  -- the level-set part of the moment
  have hTle : ∑ x, autocorrR (indR X) x * ((if x ∈ T then (1 : ℝ) else 0) *
      autocorrR (indR A) x ^ (n + 1)) ≤ (θ' / c) ^ (n + 1) * (X.card : ℝ) ^ 2 := by
    rw [← sum_autocorrR_indR X, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [mul_comm ((θ' / c) ^ (n + 1))]
    refine mul_le_mul_of_nonneg_left ?_ (autocorrR_nonneg X x)
    by_cases hx : x ∈ T
    · rw [if_pos hx, one_mul]
      have : autocorrR (indR A) x ≤ θ' / c := by
        rw [le_div_iff₀ hc, mul_comm]; simpa [hT] using hx
      exact pow_le_pow_left₀ (autocorrR_nonneg A x) this _
    · rw [if_neg hx, zero_mul]; positivity
  have hTη : ∑ x, autocorrR (indR X) x * ((if x ∈ T then (1 : ℝ) else 0) *
      autocorrR (indR A) x ^ (n + 1)) ≤ η * Q := by
    refine hTle.trans ?_
    have h2 : (2 * θ' / c) ^ (n + 1) = 2 ^ (n + 1) * (θ' / c) ^ (n + 1) := by
      rw [← mul_pow, mul_div_assoc]
    have hb : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hpos : 0 ≤ (θ' / c) ^ (n + 1) * (X.card : ℝ) ^ 2 := by positivity
    calc (θ' / c) ^ (n + 1) * (X.card : ℝ) ^ 2
        = (1 / 2 : ℝ) ^ (n + 1) * ((2 * θ' / c) ^ (n + 1) * (X.card : ℝ) ^ 2) := by
          rw [h2, ← mul_assoc, ← mul_assoc, hb, one_mul]
      _ ≤ η * Q := mul_le_mul hη hQ' (by positivity) (le_trans (by positivity) hη)
  have hηpos : 0 < η := lt_of_lt_of_le (by positivity) hη
  obtain ⟨s, hs1, hs2⟩ := exists_relSift A X T (n + 1) hηpos hA hX hTη
  refine ⟨relSift A X s, relSift_subset A X s, θ', hθ'2, ?_, ?_, hs2⟩
  · have hpos : (0 : ℝ) < Q / (4 * (A.card : ℝ) ^ (n + 1) * X.card) := by
      have : 0 < Q := lt_of_lt_of_le (by positivity) hQ'
      positivity
    rw [← Finset.card_pos]; exact_mod_cast hpos.trans hs1
  · refine le_trans ?_ hs1.le
    rw [le_div_iff₀ (by positivity)]
    have hθθ : (4 * θ / c) ^ (n + 1) ≤ (2 * θ' / c) ^ (n + 1) :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hc.le) _
    have h4 : (4 : ℝ) ^ (n + 1) ≥ 4 := by
      calc (4 : ℝ) ^ (n + 1) ≥ 4 ^ 1 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4 := by norm_num
    have e : (X.card : ℝ) * (θ / (c * A.card)) ^ (n + 1) / 4 *
        (4 * (A.card : ℝ) ^ (n + 1) * X.card) =
        (θ / c) ^ (n + 1) * (X.card : ℝ) ^ 2 := by
      rw [div_mul_eq_div_div, div_pow (θ / c)]
      field_simp
    rw [e]
    have e2 : (4 * θ / c) ^ (n + 1) = 4 ^ (n + 1) * (θ / c) ^ (n + 1) := by
      rw [← mul_pow, mul_div_assoc]
    have h0 : 0 ≤ (θ / c) ^ (n + 1) * (X.card : ℝ) ^ 2 := by positivity
    calc (θ / c) ^ (n + 1) * (X.card : ℝ) ^ 2 ≤ (4 * θ / c) ^ (n + 1) * (X.card : ℝ) ^ 2 := by
          rw [e2, mul_assoc]; nlinarith
      _ ≤ (2 * θ' / c) ^ (n + 1) * (X.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hθθ (by positivity)
      _ ≤ Q := hQ'

/-- **Iterated sifting.** Start from `X` with fewer than `4η|X|²` differences where
`g = c · 1_A ∘ 1_A ≤ θ`, `θ ≥ θ₀ > 0`, and suppose `c|A| < 2^J θ`. Then some `X' ⊆ X` of size
`≥ |X| · min(1, (θ₀/(c|A|))^(n+1)/4)^J` and some level `θ' ≥ θ` satisfy: fewer than `4η|X'|²`
differences of `X'` lie where `g ≤ θ'`, and the average of `g` over the differences of `X'`
is at most `4θ'`. -/
theorem exists_iterated_sift (A : Finset G) (hA : A.Nonempty) {c θ₀ η : ℝ} (hc : 0 < c)
    (hθ₀ : 0 < θ₀) (n : ℕ) (hη : (1 / 2 : ℝ) ^ (n + 1) ≤ η) (J : ℕ) :
    ∀ (X : Finset G) (θ : ℝ), θ₀ ≤ θ → X.Nonempty → c * A.card < 2 ^ J * θ →
      ∑ a ∈ X, ∑ b ∈ X, (if b - a ∈ univ.filter (fun x => c * autocorrR (indR A) x ≤ θ)
        then (1 : ℝ) else 0) < 4 * η * (X.card : ℝ) ^ 2 →
      ∃ X' ⊆ X, ∃ θ', θ ≤ θ' ∧ X'.Nonempty ∧
        (X.card : ℝ) * min 1 ((θ₀ / (c * A.card)) ^ (n + 1) / 4) ^ J ≤ X'.card ∧
        ∑ a ∈ X', ∑ b ∈ X', (if b - a ∈ univ.filter (fun x => c * autocorrR (indR A) x ≤ θ')
          then (1 : ℝ) else 0) < 4 * η * (X'.card : ℝ) ^ 2 ∧
        c * ∑ a ∈ X', ∑ b ∈ X', autocorrR (indR A) (b - a) ≤ 4 * θ' * (X'.card : ℝ) ^ 2 := by
  classical
  set β := min 1 ((θ₀ / (c * A.card)) ^ (n + 1) / 4) with hβ
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have hβ0 : 0 ≤ β := le_min (by norm_num) (by positivity)
  have hβ1 : β ≤ 1 := min_le_left _ _
  induction J with
  | zero =>
    intro X θ hθ hX hJ hpb
    refine ⟨X, subset_rfl, θ, le_rfl, hX, by simp, hpb, ?_⟩
    have hle : ∑ a ∈ X, ∑ b ∈ X, autocorrR (indR A) (b - a) ≤ A.card * (X.card : ℝ) ^ 2 := by
      calc ∑ a ∈ X, ∑ b ∈ X, autocorrR (indR A) (b - a) ≤ ∑ _a ∈ X, ∑ _b ∈ X, (A.card : ℝ) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => autocorrR_indR_le_card A _
        _ = A.card * (X.card : ℝ) ^ 2 := by simp [Finset.sum_const]; ring
    have hθ0 : 0 < θ := lt_of_lt_of_le hθ₀ hθ
    simp only [pow_zero, one_mul] at hJ
    calc c * ∑ a ∈ X, ∑ b ∈ X, autocorrR (indR A) (b - a) ≤ c * (A.card * (X.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hle hc.le
      _ = c * A.card * (X.card : ℝ) ^ 2 := by ring
      _ ≤ θ * (X.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hJ.le (by positivity)
      _ ≤ 4 * θ * (X.card : ℝ) ^ 2 := by nlinarith [sq_nonneg (X.card : ℝ)]
  | succ J ih =>
    intro X θ hθ hX hJ hpb
    have hθ0 : 0 < θ := lt_of_lt_of_le hθ₀ hθ
    by_cases hstop : c * ∑ a ∈ X, ∑ b ∈ X, autocorrR (indR A) (b - a) ≤
        4 * θ * (X.card : ℝ) ^ 2
    · refine ⟨X, subset_rfl, θ, le_rfl, hX, ?_, hpb, hstop⟩
      have : β ^ (J + 1) ≤ 1 := pow_le_one₀ hβ0 hβ1
      have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
      nlinarith
    push Not at hstop
    obtain ⟨X₁, hX₁, θ₁, hθ₁, hX₁ne, hX₁card, hpb₁⟩ :=
      iter_sift_step A X hA hX hc hθ0 n hη hstop
    have hJ₁ : c * A.card < 2 ^ J * θ₁ := by
      have : (2 : ℝ) ^ (J + 1) * θ = 2 ^ J * (2 * θ) := by ring
      have h2 : (2 : ℝ) ^ J * (2 * θ) ≤ 2 ^ J * θ₁ :=
        mul_le_mul_of_nonneg_left hθ₁.le (by positivity)
      linarith
    obtain ⟨X', hX', θ', hθ', hX'ne, hX'card, hpb', hm'⟩ :=
      ih X₁ θ₁ (by linarith) hX₁ne hJ₁ hpb₁
    refine ⟨X', hX'.trans hX₁, θ', by linarith, hX'ne, ?_, hpb', hm'⟩
    have hb : β ≤ (θ / (c * A.card)) ^ (n + 1) / 4 := by
      refine (min_le_right _ _).trans ?_
      gcongr
    have hX0 : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
    calc (X.card : ℝ) * β ^ (J + 1) = (X.card * β) * β ^ J := by ring
      _ ≤ (X.card * ((θ / (c * A.card)) ^ (n + 1) / 4)) * β ^ J :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hX0) (pow_nonneg hβ0 _)
      _ ≤ X₁.card * β ^ J := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hβ0 _)
          calc (X.card : ℝ) * ((θ / (c * A.card)) ^ (n + 1) / 4) =
              (X.card : ℝ) * (θ / (c * A.card)) ^ (n + 1) / 4 := by ring
            _ ≤ _ := hX₁card
      _ ≤ X'.card := hX'card

end Erdos142Lean.KelleyMeka
