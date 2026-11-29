/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Analysis.Subadditive

/-!
# Erdős 142 — structural building blocks for `r k N = Set.IsAPOfLengthFree.maxCard k N`

Unconditional facts (no `sorry`). These do NOT prove any open target in
`FormalConjectures/ErdosProblems/142.lean`.
-/

namespace Erdos142Board

open Set Set.IsAPOfLengthFree

abbrev cards (k N : ℕ) : Set ℕ :=
  {x | ∃ S : Finset ℕ, ∃ (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = x}

lemma empty_free (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  have : t = ∅ := Set.subset_empty_iff.mp ht
  subst this
  have h := hAP.card
  simp at h
  simp [← h]

lemma cards_nonempty (k N : ℕ) : (cards k N).Nonempty :=
  ⟨0, ∅, Finset.empty_subset _, by simpa using empty_free k, rfl⟩

lemma cards_bdd (k N : ℕ) : BddAbove (cards k N) := by
  refine ⟨N, ?_⟩
  rintro x ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

lemma card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ maxCard k N :=
  le_csSup (cards_bdd k N) ⟨S, hS, hfree, rfl⟩

lemma exists_maxCard (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = maxCard k N := by
  obtain ⟨S, hS, hf, h⟩ := Nat.sSup_mem (cards_nonempty k N) (cards_bdd k N)
  exact ⟨S, hS, hf, h⟩

lemma maxCard_eq (k N : ℕ) : maxCard k N = sSup (cards k N) := rfl

/-- **Brick 1 (upper bound).** `r k N ≤ N`. -/
theorem maxCard_le (k N : ℕ) : maxCard k N ≤ N := by
  obtain ⟨S, hS, -, h⟩ := exists_maxCard k N
  rw [← h]; simpa using Finset.card_le_card hS

/-- **Brick 2 (monotonicity in N).** `N ≤ M → r k N ≤ r k M`. -/
theorem maxCard_mono (k : ℕ) {N M : ℕ} (hNM : N ≤ M) : maxCard k N ≤ maxCard k M := by
  obtain ⟨S, hS, hf, h⟩ := exists_maxCard k N
  rw [← h]
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc le_rfl hNM)) hf

theorem maxCard_monotone (k : ℕ) : Monotone (maxCard k) := fun _ _ h => maxCard_mono k h

/-- **Brick 3 (k = 2).** A 2-AP is any pair of distinct naturals, so a 2-AP-free set has at most
one element: `r 2 N = min N 1`. -/
theorem maxCard_two (N : ℕ) : maxCard 2 N = min N 1 := by
  -- a 2-AP-free set of naturals has card ≤ 1
  have key : ∀ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree 2 → S.card ≤ 1 := by
    intro S hf
    by_contra hc
    replace hc : 1 < S.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    rcases lt_or_gt_of_ne hab with h | h
    · have := hf {a, b} (by
        intro x hx; rcases hx with rfl | rfl <;> simpa) (Nat.isAPOfLength_pair h)
      exact absurd this (by decide)
    · have := hf {b, a} (by
        intro x hx; rcases hx with rfl | rfl <;> simpa) (Nat.isAPOfLength_pair h)
      exact absurd this (by decide)
  apply le_antisymm
  · obtain ⟨S, hS, hf, h⟩ := exists_maxCard 2 N
    rw [← h]
    exact le_min (by simpa using Finset.card_le_card hS) (key S hf)
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [min_eq_right hN]
      have hsing : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 2 := by
        intro t ht hAP
        exfalso
        have hc := hAP.card
        have hfin : t.encard ≤ 1 := by
          calc t.encard ≤ ({1} : Set ℕ).encard := Set.encard_le_encard (by simpa using ht)
            _ = 1 := by simp
        rw [ENat.card_coe_set_eq] at hc
        rw [hc] at hfin
        exact absurd hfin (by decide)
      have := card_le_maxCard (k := 2) (N := N) (S := {1})
        (by intro x hx; simp at hx; simp [hx]; omega) hsing
      simpa using this

/-- Freeness is inherited by subsets. -/
lemma free_mono {s s' : Set ℕ} {l : ℕ∞} (h : s ⊆ s') (hf : s'.IsAPOfLengthFree l) :
    s.IsAPOfLengthFree l :=
  fun t ht hAP => hf t (ht.trans h) hAP

/-! ### Brick 4: `N < k → r k N = N` -/

/-- If `N < k`, the whole interval `[1, N]` is `k`-AP-free (no room for `k` distinct terms). -/
lemma Icc_free_of_lt {k N : ℕ} (hNk : N < k) :
    ((Finset.Icc 1 N : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  exfalso
  have hc := hAP.card
  rw [ENat.card_coe_set_eq] at hc
  have h1 : t.encard ≤ ((Finset.Icc 1 N : Finset ℕ) : Set ℕ).encard := Set.encard_le_encard ht
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc, hc] at h1
  have : k ≤ N + 1 - 1 := by exact_mod_cast h1
  omega

theorem maxCard_of_lt {k N : ℕ} (hNk : N < k) : maxCard k N = N := by
  apply le_antisymm (maxCard_le k N)
  have := card_le_maxCard (le_refl _) (Icc_free_of_lt hNk)
  simpa using this

/-! ### Brick 5: monotonicity in `k` (for `k ≥ 2`) -/

/-- An arithmetic progression in `ℕ` with nonzero step `d` and `l` terms really is an
`l`-AP in the sense of `IsAPOfLength`. -/
lemma isAPOfLength_of_ne_zero (a d k : ℕ) (hd : d ≠ 0) :
    ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < k), a + n • d = x} : Set ℕ).IsAPOfLength k := by
  refine ⟨a, d, ?_, rfl⟩
  have hset : ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < k), a + n • d = x} : Set ℕ)
      = (fun n => a + n • d) '' ((Finset.range k : Finset ℕ) : Set ℕ) := by
    ext x; simp
  have hinj : Function.Injective (fun n : ℕ => a + n • d) := by
    intro m n h
    simp only [smul_eq_mul] at h
    have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd) (Nat.add_left_cancel h)
    exact this
  rw [hset, ENat.card_coe_set_eq, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
  simp

/-- For `k ≥ 2`, a `k`-AP-free set of naturals is `(k+1)`-AP-free: any `(k+1)`-AP contains
its first `k` terms, which form a `k`-AP. -/
lemma free_succ {s : Set ℕ} {k : ℕ} (hk : 2 ≤ k) (hf : s.IsAPOfLengthFree k) :
    s.IsAPOfLengthFree (k + 1 : ℕ) := by
  intro t ht hAP
  exfalso
  obtain ⟨a, d, hc, heq⟩ := hAP
  -- the step is nonzero, else `t ⊆ {a}` has ≤ 1 element
  have hd : d ≠ 0 := by
    rintro rfl
    have hsub : t ⊆ {a} := by
      rw [heq]; rintro x ⟨n, -, rfl⟩; simp
    have h1 := Set.encard_le_encard hsub
    rw [Set.encard_singleton, ← ENat.card_coe_set_eq, hc] at h1
    have : k + 1 ≤ 1 := by exact_mod_cast h1
    omega
  have hsub : ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < k), a + n • d = x} : Set ℕ) ⊆ s := by
    refine Set.Subset.trans ?_ ht
    rw [heq]
    rintro x ⟨n, hn, rfl⟩
    refine ⟨n, ?_, rfl⟩
    have : n < k := by exact_mod_cast hn
    exact_mod_cast (by omega : n < k + 1)
  have := hf _ hsub (isAPOfLength_of_ne_zero a d k hd)
  have : k ≤ 1 := by exact_mod_cast this
  omega

theorem maxCard_le_maxCard_succ {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    maxCard k N ≤ maxCard (k + 1) N := by
  obtain ⟨S, hS, hf, h⟩ := exists_maxCard k N
  rw [← h]
  exact card_le_maxCard hS (by exact_mod_cast free_succ hk hf)

/-- Monotone in `k` on `k ≥ 2`. -/
theorem maxCard_mono_k {k k' : ℕ} (hk : 2 ≤ k) (hkk : k ≤ k') (N : ℕ) :
    maxCard k N ≤ maxCard k' N := by
  induction k', hkk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (maxCard_le_maxCard_succ (hk.trans hm) N)

/-! ### Brick 6: subadditivity `r k (M+N) ≤ r k M + r k N` -/

/-- Translating an AP in `ℕ` by `c` gives an AP of the same length. -/
lemma isAPOfLength_add {t : Set ℕ} {l : ℕ∞} (c : ℕ) (h : t.IsAPOfLength l) :
    ((· + c) '' t).IsAPOfLength l := by
  obtain ⟨a, d, hc, heq⟩ := h
  refine ⟨a + c, d, ?_, ?_⟩
  · rw [ENat.card_coe_set_eq, (add_left_injective c).encard_image, ← ENat.card_coe_set_eq, hc]
  · rw [heq]; ext x
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩; exact ⟨n, hn, Nat.add_right_comm _ _ _⟩
    · rintro ⟨n, hn, rfl⟩; exact ⟨a + n • d, ⟨n, hn, rfl⟩, Nat.add_right_comm _ _ _⟩

theorem maxCard_add_le (k M N : ℕ) : maxCard k (M + N) ≤ maxCard k M + maxCard k N := by
  obtain ⟨S, hS, hf, h⟩ := exists_maxCard k (M + N)
  rw [← h, ← Finset.card_filter_add_card_filter_not (p := fun x => x ≤ M)]
  apply add_le_add
  · -- lower part lies in [1, M]
    apply card_le_maxCard
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have := hS hx.1; simp only [Finset.mem_Icc] at this ⊢; omega
    · refine free_mono ?_ hf
      intro x hx
      exact (Finset.mem_filter.mp hx).1
  · -- upper part, shifted down by M, lies in [1, N]
    set T := (Finset.Icc 1 N).filter (fun x => x + M ∈ S) with hT
    have himg : T.image (· + M) = S.filter (fun x => ¬ x ≤ M) := by
      ext y; simp only [hT, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨x, ⟨⟨h1, -⟩, hx⟩, rfl⟩; exact ⟨hx, by omega⟩
      · rintro ⟨hy, hyM⟩
        have := hS hy; simp only [Finset.mem_Icc] at this
        exact ⟨y - M, ⟨⟨by omega, by omega⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩,
          Nat.sub_add_cancel (by omega)⟩
    rw [← himg, Finset.card_image_of_injective _ (add_left_injective M)]
    apply card_le_maxCard (Finset.filter_subset _ _)
    intro t ht hAP
    apply hf ((· + M) '' t) _ (isAPOfLength_add M hAP)
    rintro _ ⟨x, hx, rfl⟩
    have := ht hx
    exact (Finset.mem_filter.mp this).2

/-! ### Brick 7: Fekete — `r k N / N` converges (to some limit `≥ 0`) -/

open Filter Topology in
theorem tendsto_maxCard_div (k : ℕ) :
    ∃ L : ℝ, Tendsto (fun N : ℕ => (maxCard k N : ℝ) / N) atTop (𝓝 L) := by
  have hsub : Subadditive (fun N : ℕ => (maxCard k N : ℝ)) := by
    intro m n
    show (maxCard k (m + n) : ℝ) ≤ maxCard k m + maxCard k n
    exact_mod_cast maxCard_add_le k m n
  refine ⟨hsub.lim, hsub.tendsto_lim ⟨0, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  positivity

end Erdos142Board
