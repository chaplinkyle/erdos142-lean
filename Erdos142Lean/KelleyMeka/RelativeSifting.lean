/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Sifting
import Erdos142Lean.KelleyMeka.HolderLifting

/-!
# Relative sifting (dependent random choice inside a set `X`)

For `A, X ⊆ G` and shifts `s : Fin p → G` let `A_s^X = X ∩ ⋂ᵢ (A + sᵢ)`. Averaging over all `s`:

* `∑_s |A_s^X| = |X| |A|^p` (`sum_card_relSift`), and
* `∑_s #{(a, b) ∈ (A_s^X)² | b - a ∈ T} = ∑_{x ∈ T} (1_X ∘ 1_X)(x) (1_A ∘ 1_A)(x)^p`
  (`sum_pairs_relSift`).

So the moments measured by relative sifting are exactly the `ν = 1_X ∘ 1_X`-weighted moments
controlled by weighted spectral positivity, weighted unbalancing and the Hölder lifting
(`Erdos142Lean.KelleyMeka.relative_holder_lift`). The sifted set lies in `X` (for `X` a Bohr
set this gives the relative doubling `|A_s^X + S|/|A_s^X|` needed by the local almost-periodicity
step). `exists_relSift` is the dependent random choice lemma: if `T` carries at most an `η` share
of `Q = ∑ₓ ν(x)(1_A ∘ 1_A)(x)^p`, some `A_s^X` has `|A_s^X| > Q/(4|A|^p|X|)` and fewer than
`4η|A_s^X|²` pairs with difference in `T`.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The relative sifted set `A_s^X = {x ∈ X | ∀ i, x - sᵢ ∈ A}`. -/
def relSift (A X : Finset G) {p : ℕ} (s : Fin p → G) : Finset G :=
  X.filter fun x => ∀ i, x - s i ∈ A

omit [Fintype G] in
/-- `A_s^X ⊆ X`. -/
lemma relSift_subset (A X : Finset G) {p : ℕ} (s : Fin p → G) : relSift A X s ⊆ X :=
  Finset.filter_subset _ _

omit [Fintype G] in
/-- The membership indicator of `⋂ᵢ (A + sᵢ)` is a product of indicators. -/
lemma ite_relSift (A : Finset G) {p : ℕ} (s : Fin p → G) (x : G) :
    (if ∀ i, x - s i ∈ A then (1 : ℝ) else 0) = ∏ i, indR A (x - s i) := by
  simp only [indR]
  rw [Fintype.prod_boole]
  congr

/-- **Averaging identity for sizes.** `∑_s |A_s^X| = |X| |A|^p`. -/
theorem sum_card_relSift (A X : Finset G) (p : ℕ) :
    ∑ s : Fin p → G, ((relSift A X s).card : ℝ) = X.card * (A.card : ℝ) ^ p := by
  have h : ∀ s : Fin p → G, ((relSift A X s).card : ℝ) = ∑ x ∈ X, ∏ i, indR A (x - s i) := by
    intro s
    rw [relSift, Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun x _ => ite_relSift A s x
  simp_rw [h]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x _ => by rw [sum_pi_prod (fun t => indR A (x - t)), sum_indR_sub]]
  simp

/-- **Averaging identity for pairs.**
`∑_s #{(a, b) ∈ (A_s^X)² | b - a ∈ T} = ∑ₓ (1_X ∘ 1_X)(x) 1_T(x) (1_A ∘ 1_A)(x)^p`. -/
theorem sum_pairs_relSift (A X T : Finset G) (p : ℕ) :
    ∑ s : Fin p → G, ∑ a ∈ relSift A X s, ∑ b ∈ relSift A X s,
        (if b - a ∈ T then (1 : ℝ) else 0) =
      ∑ x, autocorrR (indR X) x * ((if x ∈ T then (1 : ℝ) else 0) *
        autocorrR (indR A) x ^ p) := by
  have h1 : ∀ s : Fin p → G, ∑ a ∈ relSift A X s, ∑ b ∈ relSift A X s,
      (if b - a ∈ T then (1 : ℝ) else 0) =
      ∑ a, ∑ b, indR X a * indR X b * ((if b - a ∈ T then (1 : ℝ) else 0) *
        ∏ i, (indR A (a - s i) * indR A (b - s i))) := by
    intro s
    simp only [relSift, Finset.sum_filter, Finset.prod_mul_distrib, ← ite_relSift]
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ X)]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h0 : ∑ a ∈ univ.filter (fun a => a ∉ X), ∑ b, indR X a * indR X b *
        ((if b - a ∈ T then (1 : ℝ) else 0) * ((if ∀ i, a - s i ∈ A then 1 else 0) *
          (if ∀ i, b - s i ∈ A then 1 else 0))) = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by
        simp [indR, (Finset.mem_filter.1 ha).2]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_filter_add_sum_filter_not univ (· ∈ X), Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    have h0' : ∑ b ∈ univ.filter (fun b => b ∉ X), indR X a * indR X b *
        ((if b - a ∈ T then (1 : ℝ) else 0) * ((if ∀ i, a - s i ∈ A then 1 else 0) *
          (if ∀ i, b - s i ∈ A then 1 else 0))) = 0 :=
      Finset.sum_eq_zero fun b hb => by simp [indR, (Finset.mem_filter.1 hb).2]
    rw [h0', add_zero]
    split_ifs with hA
    · refine Finset.sum_congr rfl fun b hb => ?_
      split_ifs <;> simp [indR, ha, hb]
    · exact (Finset.sum_eq_zero fun b hb => by simp).symm
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h3 : ∀ a : G, ∑ s : Fin p → G, ∑ b, indR X a * indR X b *
      ((if b - a ∈ T then (1 : ℝ) else 0) * ∏ i, (indR A (a - s i) * indR A (b - s i))) =
      ∑ b, indR X a * indR X b * ((if b - a ∈ T then (1 : ℝ) else 0) *
        autocorrR (indR A) (b - a) ^ p) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum,
      sum_pi_prod (fun t => indR A (a - t) * indR A (b - t)), sum_indR_sub_mul]
  simp_rw [h3]
  have := sum_sum_mul_pow_sub (indR X)
    (fun x => (if x ∈ T then (1 : ℝ) else 0) * autocorrR (indR A) x ^ p) 1
  simp only [pow_one] at this
  rw [← this]

omit [DecidableEq G] in
/-- `(1_A ∘ 1_A)(0) = |A|`. -/
lemma autocorrR_indR_zero [DecidableEq G] (A : Finset G) : autocorrR (indR A) 0 = A.card := by
  rw [autocorrR, ← sum_indR A]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [add_zero, indR]; split_ifs <;> norm_num

/-- **Relative dependent random choice.** With `ν = 1_X ∘ 1_X` and
`Q = ∑ₓ ν(x)(1_A ∘ 1_A)(x)^p`: if `∑ₓ ν(x) 1_T(x)(1_A ∘ 1_A)(x)^p ≤ η Q`, then some
`A_s^X ⊆ X` has `|A_s^X| > Q/(4|A|^p|X|)` and fewer than `4η|A_s^X|²` pairs `(a, b)` with
`b - a ∈ T`. -/
theorem exists_relSift (A X T : Finset G) (p : ℕ) {η : ℝ} (hη : 0 < η) (hA : A.Nonempty)
    (hX : X.Nonempty)
    (hT : ∑ x, autocorrR (indR X) x * ((if x ∈ T then (1 : ℝ) else 0) *
        autocorrR (indR A) x ^ p) ≤
      η * ∑ x, autocorrR (indR X) x * autocorrR (indR A) x ^ p) :
    ∃ s : Fin p → G,
      (∑ x, autocorrR (indR X) x * autocorrR (indR A) x ^ p) /
          (4 * (A.card : ℝ) ^ p * X.card) < (relSift A X s).card ∧
      ∑ a ∈ relSift A X s, ∑ b ∈ relSift A X s, (if b - a ∈ T then (1 : ℝ) else 0) <
        4 * η * ((relSift A X s).card : ℝ) ^ 2 := by
  classical
  set Q := ∑ x, autocorrR (indR X) x * autocorrR (indR A) x ^ p with hQ
  set L := (A.card : ℝ) ^ p with hL
  have hX0 : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hL0 : 0 < L := by rw [hL]; exact pow_pos (by exact_mod_cast hA.card_pos) p
  have hQ0 : 0 < Q := by
    have h0 : 0 < autocorrR (indR X) 0 * autocorrR (indR A) 0 ^ p := by
      rw [autocorrR_indR_zero, autocorrR_indR_zero]
      exact mul_pos hX0 (pow_pos (by exact_mod_cast hA.card_pos) p)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun x _ => mul_nonneg
      (autocorrR_nonneg X x) (pow_nonneg (autocorrR_nonneg A x) p)) (Finset.mem_univ 0))
  have hsq : ∑ s : Fin p → G, ((relSift A X s).card : ℝ) ^ 2 = Q := by
    have h := sum_pairs_relSift A X univ p
    simp only [Finset.mem_univ, if_true, Finset.sum_const, nsmul_eq_mul, mul_one,
      one_mul] at h
    rw [hQ, ← h]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hbad := sum_pairs_relSift A X T p
  have hlin := sum_card_relSift A X p
  set P : (Fin p → G) → ℝ := fun s =>
    ∑ a ∈ relSift A X s, ∑ b ∈ relSift A X s, (if b - a ∈ T then (1 : ℝ) else 0) with hP
  have hP0 : ∀ s, 0 ≤ P s := fun s =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hsum : ∑ s : Fin p → G, (0 : ℝ) < ∑ s : Fin p → G,
      (((relSift A X s).card : ℝ) ^ 2 - P s / (4 * η) -
        Q / (4 * L * X.card) * (relSift A X s).card) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      hsq, hbad, hlin, Finset.sum_const_zero]
    have h1 : (∑ x, autocorrR (indR X) x * ((if x ∈ T then (1 : ℝ) else 0) *
        autocorrR (indR A) x ^ p)) / (4 * η) ≤ Q / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : Q / (4 * L * X.card) * (X.card * L) = Q / 4 := by field_simp
    rw [← hL, h2]
    linarith
  obtain ⟨s, -, hs⟩ := Finset.exists_lt_of_sum_lt hsum
  refine ⟨s, ?_, ?_⟩
  · set c : ℝ := ((relSift A X s).card : ℝ)
    have hc0 : 0 ≤ c := by positivity
    have hPs := hP0 s
    have h3 : Q / (4 * L * X.card) * c < c ^ 2 := by
      have : 0 ≤ P s / (4 * η) := by positivity
      linarith
    have hcpos : 0 < c := by
      by_contra h
      push Not at h
      have : c = 0 := le_antisymm h hc0
      rw [this] at h3; simp at h3
    nlinarith
  · have : P s / (4 * η) < ((relSift A X s).card : ℝ) ^ 2 := by
      have : 0 ≤ Q / (4 * L * X.card) * (relSift A X s).card := by positivity
      linarith
    rw [div_lt_iff₀ (by positivity)] at this
    simpa [hP, mul_comm] using this

end Erdos142Lean.KelleyMeka
