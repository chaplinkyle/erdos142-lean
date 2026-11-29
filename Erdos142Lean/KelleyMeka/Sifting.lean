/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Unbalancing

/-!
# Kelley–Meka, step 3: sifting (dependent random choice)

For `A ⊆ G` and shifts `s : Fin p → G`, let `A_s = ⋂ᵢ (A + sᵢ)`. Averaging over all `s`:

* `∑_s |A_s| = N |A|^p`, and
* `∑_s #{(a, b) ∈ A_s² | b - a ∈ T} = N ∑_{x ∈ T} (1_A ∘ 1_A)(x)^p` for every `T ⊆ G`.

So a large `p`-th moment of `1_A ∘ 1_A` produces a large set `A_s` almost all of whose
differences avoid any `T` carrying a small share of that moment (`exists_sifted`). With
`T = {μ_A ∘ μ_A ≤ 17/16}` and step 2 this gives the Kelley–Meka sifting conclusion
(`exists_sifted_of_threeAPFree`): a set `A'` of size `≥ N (9α/8)^p / 4` with at most a
`4 (17/18)^p` proportion of its difference pairs in `T`.

## Main results

* `Erdos142Lean.KelleyMeka.sum_card_siftSet`, `Erdos142Lean.KelleyMeka.sum_pairs_siftSet`: the
  two averaging identities.
* `Erdos142Lean.KelleyMeka.exists_sifted`: the dependent random choice lemma.
* `Erdos142Lean.KelleyMeka.exists_sifted_of_threeAPFree`: sifting for 3-AP-free sets, and
  `Erdos142Lean.KelleyMeka.rothNumberNat_sifted`, its integer form.

## References

* Z. Kelley, R. Meka, *Strong bounds for 3-progressions*, FOCS 2023, Section 5.
* T. F. Bloom, O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic
  progressions*, 2023.
-/

namespace Erdos142Lean.KelleyMeka

open Finset Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The sifted set `A_s = {x | ∀ i, x - sᵢ ∈ A} = ⋂ᵢ (A + sᵢ)`. -/
def siftSet (A : Finset G) {p : ℕ} (s : Fin p → G) : Finset G :=
  univ.filter fun x => ∀ i, x - s i ∈ A

/-- The membership indicator of `A_s` is a product of indicators. -/
lemma ite_mem_siftSet (A : Finset G) {p : ℕ} (s : Fin p → G) (x : G) :
    (if x ∈ siftSet A s then (1 : ℝ) else 0) = ∏ i, indR A (x - s i) := by
  simp only [siftSet, Finset.mem_filter, Finset.mem_univ, true_and, indR]
  rw [Fintype.prod_boole]
  congr

omit [AddCommGroup G] [DecidableEq G] in
/-- `∑_t g(t)^p` over `t : Fin p → G` of products: `∑_s ∏ᵢ F (s i) = (∑_t F t)^p`. -/
lemma sum_pi_prod {p : ℕ} (F : G → ℝ) : ∑ s : Fin p → G, ∏ i, F (s i) = (∑ t, F t) ^ p := by
  rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma card_siftSet (A : Finset G) {p : ℕ} (s : Fin p → G) :
    ((siftSet A s).card : ℝ) = ∑ x, ∏ i, indR A (x - s i) := by
  rw [siftSet, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← ite_mem_siftSet]
  simp only [siftSet, Finset.mem_filter, Finset.mem_univ, true_and]

lemma sum_indR_sub (A : Finset G) (x : G) : ∑ t, indR A (x - t) = A.card := by
  rw [← sum_indR A]
  exact Fintype.sum_equiv (Equiv.subLeft x) _ _ fun t => rfl

/-- **Averaging identity for sizes.** `∑_s |A_s| = N |A|^p`. -/
theorem sum_card_siftSet (A : Finset G) (p : ℕ) :
    ∑ s : Fin p → G, ((siftSet A s).card : ℝ) = Fintype.card G * (A.card : ℝ) ^ p := by
  simp_rw [card_siftSet]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x _ => by rw [sum_pi_prod (fun t => indR A (x - t)), sum_indR_sub]]
  simp

/-- `∑_t 1_A(a - t) 1_A(b - t) = (1_A ∘ 1_A)(b - a)`. -/
lemma sum_indR_sub_mul (A : Finset G) (a b : G) :
    ∑ t, indR A (a - t) * indR A (b - t) = autocorrR (indR A) (b - a) := by
  rw [autocorrR]
  refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun t => ?_
  simp only [Equiv.subLeft_apply]
  congr 2; abel

/-- **Averaging identity for pairs.** For `T ⊆ G`,
`∑_s #{(a, b) ∈ A_s² | b - a ∈ T} = N ∑_{x ∈ T} (1_A ∘ 1_A)(x)^p`. -/
theorem sum_pairs_siftSet (A T : Finset G) (p : ℕ) :
    ∑ s : Fin p → G, ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s,
        (if b - a ∈ T then (1 : ℝ) else 0) =
      Fintype.card G * ∑ x ∈ T, autocorrR (indR A) x ^ p := by
  have hP : ∀ (s : Fin p → G) (x : G),
      ∏ i, indR A (x - s i) = if ∀ i, x - s i ∈ A then 1 else 0 := by
    intro s x
    rw [← ite_mem_siftSet]
    simp only [siftSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : ∀ s : Fin p → G, ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s,
      (if b - a ∈ T then (1 : ℝ) else 0) =
      ∑ a, ∑ b, (if b - a ∈ T then (1 : ℝ) else 0) *
        ∏ i, (indR A (a - s i) * indR A (b - s i)) := by
    intro s
    simp_rw [Finset.prod_mul_distrib, hP, siftSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : ∀ i, a - s i ∈ A
    · rw [if_pos ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : ∀ i, b - s i ∈ A
      · simp [hb, ha]
      · simp [hb]
    · simp [ha]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h3 : ∀ a b : G, ∑ s : Fin p → G, (if b - a ∈ T then (1 : ℝ) else 0) *
      ∏ i, (indR A (a - s i) * indR A (b - s i)) =
      (if b - a ∈ T then (1 : ℝ) else 0) * autocorrR (indR A) (b - a) ^ p := by
    intro a b
    rw [← Finset.mul_sum, sum_pi_prod (fun t => indR A (a - t) * indR A (b - t)),
      sum_indR_sub_mul]
  have h2 : ∀ a : G, ∑ b, (if b - a ∈ T then (1 : ℝ) else 0) * autocorrR (indR A) (b - a) ^ p =
      ∑ x ∈ T, autocorrR (indR A) x ^ p := by
    intro a
    rw [Fintype.sum_equiv (Equiv.subRight a)
      (fun b => (if b - a ∈ T then (1 : ℝ) else 0) * autocorrR (indR A) (b - a) ^ p)
      (fun x => (if x ∈ T then (1 : ℝ) else 0) * autocorrR (indR A) x ^ p) fun b => rfl]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl fun a _ => by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => h3 a b, h2 a]]
  simp

omit [DecidableEq G] in
lemma autocorrR_nonneg [DecidableEq G] (A : Finset G) (x : G) : 0 ≤ autocorrR (indR A) x :=
  (autocorrR_indR_mem A x).1

/-- **Dependent random choice (sifting).** Let `A` be nonempty and let `T ⊆ G` carry at most an
`η` share of the `p`-th moment of `1_A ∘ 1_A`. Then some sifted set `A_s` has
`|A_s| > ∑_x (1_A ∘ 1_A)(x)^p / (4 |A|^p)` and fewer than `4η |A_s|²` pairs `(a, b) ∈ A_s²`
with `b - a ∈ T`. -/
theorem exists_sifted (A T : Finset G) (p : ℕ) {η : ℝ} (hη : 0 < η) (hA : A.Nonempty)
    (hT : ∑ x ∈ T, autocorrR (indR A) x ^ p ≤ η * ∑ x, autocorrR (indR A) x ^ p) :
    ∃ s : Fin p → G, (∑ x, autocorrR (indR A) x ^ p) / (4 * (A.card : ℝ) ^ p) <
        (siftSet A s).card ∧
      ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s, (if b - a ∈ T then (1 : ℝ) else 0) <
        4 * η * ((siftSet A s).card : ℝ) ^ 2 := by
  classical
  set Q := ∑ x, autocorrR (indR A) x ^ p with hQ
  set L := (A.card : ℝ) ^ p with hL
  set N : ℝ := (Fintype.card G : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hL0 : 0 < L := by rw [hL]; exact pow_pos (by exact_mod_cast hA.card_pos) p
  have hQ0 : 0 < Q := by
    have h0 : 0 < autocorrR (indR A) 0 ^ p := by
      refine pow_pos ?_ p
      have : autocorrR (indR A) 0 = A.card := by
        rw [autocorrR, ← sum_indR A]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [add_zero, indR]; split_ifs <;> norm_num
      rw [this]; exact_mod_cast hA.card_pos
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun x _ => pow_nonneg
      (autocorrR_nonneg A x) p) (Finset.mem_univ 0))
  -- the three averages
  have hsq : ∑ s : Fin p → G, ((siftSet A s).card : ℝ) ^ 2 = N * Q := by
    have h := sum_pairs_siftSet A univ p
    simp only [Finset.mem_univ, if_true, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [hN, hQ, ← h]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hbad := sum_pairs_siftSet A T p
  have hlin := sum_card_siftSet A p
  set P : (Fin p → G) → ℝ := fun s =>
    ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s, (if b - a ∈ T then (1 : ℝ) else 0) with hP
  have hP0 : ∀ s, 0 ≤ P s := fun s =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  -- an averaging argument
  have hsum : ∑ s : Fin p → G, (0 : ℝ) < ∑ s : Fin p → G,
      (((siftSet A s).card : ℝ) ^ 2 - P s / (4 * η) - Q / (4 * L) * (siftSet A s).card) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      hsq, hbad, hlin, ← hN, Finset.sum_const_zero]
    set ST := ∑ x ∈ T, autocorrR (indR A) x ^ p
    have h1 : N * ST / (4 * η) ≤ N * Q / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hT hN0.le
      nlinarith
    have h2 : Q / (4 * L) * (N * L) = N * Q / 4 := by field_simp
    rw [h2]
    nlinarith [mul_pos hN0 hQ0]
  obtain ⟨s, -, hs⟩ := Finset.exists_lt_of_sum_lt hsum
  refine ⟨s, ?_, ?_⟩
  · set c : ℝ := ((siftSet A s).card : ℝ)
    have hc0 : 0 ≤ c := by positivity
    have hPs := hP0 s
    have h3 : Q / (4 * L) * c < c ^ 2 := by
      have : 0 ≤ P s / (4 * η) := by positivity
      linarith
    have hcpos : 0 < c := by
      by_contra h
      push Not at h
      have : c = 0 := le_antisymm h hc0
      rw [this] at h3; simp at h3
    nlinarith
  · have : P s / (4 * η) < ((siftSet A s).card : ℝ) ^ 2 := by
      have : 0 ≤ Q / (4 * L) * (siftSet A s).card := by positivity
      linarith
    rw [div_lt_iff₀ (by positivity)] at this
    simpa [hP, mul_comm] using this

/-- **Kelley–Meka, steps 1–3, for 3-AP-free sets.** Under the hypotheses of
`sum_normAutocorr_pow_ge` (3-AP-free `A`, `2N ≤ |A|²`, `N ≤ |A| 4^(m+1)`, `m ≥ 1`, and
`4 (N/|A|)^(2m+3) (9/8)^p ≤ (1/4)^(2m+3) (19/16)^p`), let
`T = {x | μ_A ∘ μ_A (x) ≤ 17/16}` be the set of non-popular differences. Some sifted set `A'`
has `|A'| > N (9α/8)^p / 4` (`α = |A|/N`) and fewer than `4 (17/18)^p |A'|²` pairs
`(a, b) ∈ A'²` with `b - a ∈ T`. -/
theorem exists_sifted_of_threeAPFree (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdense : 2 * (Fintype.card G : ℝ) ≤ (A.card : ℝ) ^ 2)
    {m p : ℕ} (hm : 1 ≤ m) (hα : (Fintype.card G : ℝ) ≤ A.card * 4 ^ (m + 1))
    (hp : 4 * ((Fintype.card G : ℝ) / A.card) ^ (2 * m + 3) * (9 / 8) ^ p ≤
      (1 / 4) ^ (2 * m + 3) * (19 / 16) ^ p) :
    ∃ s : Fin p → G,
      (Fintype.card G : ℝ) * (9 / 8 * (A.card / Fintype.card G)) ^ p / 4 < (siftSet A s).card ∧
      ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s,
          (if b - a ∈ univ.filter (fun x => (Fintype.card G : ℝ) / (A.card : ℝ) ^ 2 *
            autocorrR (indR A) x ≤ 17 / 16) then (1 : ℝ) else 0) <
        4 * (17 / 18) ^ p * ((siftSet A s).card : ℝ) ^ 2 := by
  have hstep := sum_normAutocorr_pow_ge hinj A hA hdense hm hα hp
  set N : ℝ := (Fintype.card G : ℝ) with hN
  set a : ℝ := (A.card : ℝ) with ha
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have ha0 : 0 < a := by
    by_contra h
    push Not at h
    have : a = 0 := le_antisymm h (by rw [ha]; positivity)
    rw [this] at hdense; norm_num at hdense; linarith
  have hAne : A.Nonempty := by
    rw [← Finset.card_pos]; exact Nat.cast_pos.mp ha0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = a ^ 2 / N := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos (pow_pos ha0 2) hN0
  have hac : ∀ x, autocorrR (indR A) x = c * (N / a ^ 2 * autocorrR (indR A) x) := by
    intro x; rw [hc]; field_simp
  obtain ⟨T, hT⟩ : ∃ T : Finset G,
      T = univ.filter (fun x => N / a ^ 2 * autocorrR (indR A) x ≤ 17 / 16) := ⟨_, rfl⟩
  have hQ : c ^ p * (N * (9 / 8) ^ p) ≤ ∑ x, autocorrR (indR A) x ^ p := by
    rw [Finset.sum_congr rfl fun x _ => by rw [hac x, mul_pow], ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hstep (by positivity)
  have hST : ∑ x ∈ T, autocorrR (indR A) x ^ p ≤ N * (c * (17 / 16)) ^ p := by
    calc ∑ x ∈ T, autocorrR (indR A) x ^ p ≤ ∑ x ∈ T, (c * (17 / 16)) ^ p := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' := (Finset.mem_filter.1 (hT ▸ hx)).2
          rw [hac x]
          exact pow_le_pow_left₀ (mul_nonneg hc0.le (mul_nonneg
            (div_nonneg hN0.le (sq_nonneg a)) (autocorrR_nonneg A x)))
            (mul_le_mul_of_nonneg_left hx' hc0.le) p
      _ = T.card * (c * (17 / 16)) ^ p := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (c * (17 / 16)) ^ p := by
          gcongr
          rw [hN]; exact_mod_cast Finset.card_le_univ T
  have hη : ∑ x ∈ T, autocorrR (indR A) x ^ p ≤
      (17 / 18) ^ p * ∑ x, autocorrR (indR A) x ^ p := by
    refine hST.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hQ (by positivity)))
    rw [mul_pow]
    have : ((17 : ℝ) / 18) ^ p * (9 / 8) ^ p = (17 / 16) ^ p := by rw [← mul_pow]; norm_num
    have h2 : (17 / 18 : ℝ) ^ p * (c ^ p * (N * (9 / 8) ^ p)) = N * (c ^ p * (17 / 16) ^ p) := by
      rw [← this]; ring
    exact h2.ge
  obtain ⟨s, hs1, hs2⟩ := exists_sifted A T p (by positivity) hAne hη
  refine ⟨s, lt_of_le_of_lt ?_ hs1, hT ▸ hs2⟩
  rw [le_div_iff₀ (by have := pow_pos ha0 p; linarith)]
  have hfin : N * (9 / 8 * (a / N)) ^ p / 4 * (4 * a ^ p) = c ^ p * (N * (9 / 8) ^ p) := by
    rw [hc, mul_pow, div_pow, div_pow, div_pow]
    field_simp
    ring
  rw [hfin]
  exact hQ

/-- **Kelley–Meka, steps 1–3, for `r₃(N)`.** With `r = rothNumberNat N` and `M = 2N + 1`, under
the hypotheses of `rothNumberNat_normAutocorr` there is a 3-AP-free `A ⊆ ZMod M` with `|A| = r`
and shifts `s` such that `A' = ⋂ᵢ (A + sᵢ)` has `|A'| > M (9r/(8M))^p / 4` and fewer than
`4 (17/18)^p |A'|²` pairs whose difference lies in `{x | (M/r²)(1_A ∘ 1_A)(x) ≤ 17/16}`. -/
theorem rothNumberNat_sifted (N : ℕ) {m p : ℕ} (hm : 1 ≤ m)
    (hdense : 2 * ((2 * N + 1 : ℕ) : ℝ) ≤ (rothNumberNat N : ℝ) ^ 2)
    (hα : ((2 * N + 1 : ℕ) : ℝ) ≤ rothNumberNat N * 4 ^ (m + 1))
    (hp : 4 * (((2 * N + 1 : ℕ) : ℝ) / rothNumberNat N) ^ (2 * m + 3) * (9 / 8) ^ p ≤
      (1 / 4) ^ (2 * m + 3) * (19 / 16) ^ p) :
    ∃ A : Finset (ZMod (2 * N + 1)), A.card = rothNumberNat N ∧
      ThreeAPFree (A : Set (ZMod (2 * N + 1))) ∧ ∃ s : Fin p → ZMod (2 * N + 1),
      ((2 * N + 1 : ℕ) : ℝ) * (9 / 8 * (rothNumberNat N / ((2 * N + 1 : ℕ) : ℝ))) ^ p / 4 <
        (siftSet A s).card ∧
      ∑ a ∈ siftSet A s, ∑ b ∈ siftSet A s,
          (if b - a ∈ univ.filter (fun x => ((2 * N + 1 : ℕ) : ℝ) / (rothNumberNat N : ℝ) ^ 2 *
            autocorrR (indR A) x ≤ 17 / 16) then (1 : ℝ) else 0) <
        4 * (17 / 18) ^ p * ((siftSet A s).card : ℝ) ^ 2 := by
  obtain ⟨B, hBsub, hBcard, hB⟩ := rothNumberNat_spec N
  have hBN : ∀ a ∈ B, a < N := fun a ha => Finset.mem_range.mp (hBsub ha)
  have hfree := threeAPFree_cast_zmod (M := 2 * N + 1) hBN (by omega) hB
  have hcard := card_image_cast_zmod (M := 2 * N + 1) (A := B)
    (fun a ha => by have := hBN a ha; omega)
  have hodd : Odd (Fintype.card (ZMod (2 * N + 1))) := by rw [ZMod.card]; exact ⟨N, rfl⟩
  refine ⟨_, hcard.trans hBcard, hfree, ?_⟩
  have key := exists_sifted_of_threeAPFree (double_injective_of_odd_card hodd) _ hfree
    (by rw [ZMod.card, hcard, hBcard]; exact hdense) hm
    (by rw [ZMod.card, hcard, hBcard]; exact hα) (by rw [ZMod.card, hcard, hBcard]; exact hp)
  rw [ZMod.card, hcard, hBcard] at key
  exact key

end Erdos142Lean.KelleyMeka
