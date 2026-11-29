/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board.More

/-!
# Erdős 142 — translation invariance, windows, Fekete consequences, small values

No `sorry`. All facts are about the board's `r = Set.IsAPOfLengthFree.maxCard`.
-/

namespace Erdos142Board

open Set Set.IsAPOfLengthFree Asymptotics Filter Topology

/- ### Translation invariance -/

/-- Translating down an AP of naturals all of whose terms are `≥ c` gives an AP. -/
lemma isAPOfLength_sub {t : Set ℕ} {l : ℕ∞} (c : ℕ) (hc : ∀ x ∈ t, c ≤ x)
    (h : t.IsAPOfLength l) : ((· - c) '' t).IsAPOfLength l := by
  obtain ⟨a, d, hcard, heq⟩ := h
  have hinj : Set.InjOn (· - c) t := by
    intro x hx y hy hxy
    have := hc x hx; have := hc y hy
    simp only at hxy; omega
  refine ⟨a - c, d, ?_, ?_⟩
  · rw [ENat.card_coe_set_eq, hinj.encard_image, ← ENat.card_coe_set_eq, hcard]
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyc := hc y hy
      rw [heq] at hy
      obtain ⟨n, hn, rfl⟩ := hy
      have ha : c ≤ a := by
        have : a ∈ t := by rw [heq]; exact ⟨0, lt_of_le_of_lt bot_le hn, by simp⟩
        exact hc a this
      exact ⟨n, hn, by simp only [smul_eq_mul] at *; omega⟩
    · rintro ⟨n, hn, rfl⟩
      have ha : c ≤ a := by
        have : a ∈ t := by rw [heq]; exact ⟨0, lt_of_le_of_lt bot_le hn, by simp⟩
        exact hc a this
      refine ⟨a + n • d, by rw [heq]; exact ⟨n, hn, rfl⟩, ?_⟩
      simp only [smul_eq_mul]; omega

/-- **Translation invariance of AP-freeness** in `ℕ`. -/
theorem isAPOfLengthFree_image_add_iff {s : Set ℕ} {l : ℕ∞} (c : ℕ) :
    ((· + c) '' s).IsAPOfLengthFree l ↔ s.IsAPOfLengthFree l := by
  constructor
  · intro hf t ht hAP
    exact hf _ (Set.image_mono ht) (isAPOfLength_add c hAP)
  · intro hf t ht hAP
    have hc : ∀ x ∈ t, c ≤ x := by
      intro x hx; obtain ⟨y, -, hy⟩ := ht hx; simp only at hy; omega
    refine hf _ ?_ (isAPOfLength_sub c hc hAP)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := ht hx
    simpa using hy

/- ### Windows `[a+1, a+N]` -/

/-- Any `k`-AP-free subset of any window of length `N` has at most `r k N` elements. -/
theorem card_le_maxCard_window {k a N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc (a + 1) (a + N))
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ maxCard k N := by
  set T := S.image (· - a) with hT
  have hinj : Set.InjOn (· - a) (S : Set ℕ) := by
    intro x hx y hy hxy
    have := Finset.mem_Icc.mp (hS hx); have := Finset.mem_Icc.mp (hS hy)
    simp only at hxy; omega
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_maxCard
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Icc.mp (hS hy)
    simp only [Finset.mem_Icc]; omega
  · rw [Finset.coe_image, ← isAPOfLengthFree_image_add_iff a]
    refine free_mono ?_ hf
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have := Finset.mem_Icc.mp (hS hy)
    simpa [Nat.sub_add_cancel (by omega : a ≤ y)] using hy

/-- …and that bound is attained in every window. -/
theorem exists_maxCard_window (k a N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc (a + 1) (a + N) ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = maxCard k N := by
  obtain ⟨S, hS, hf, h⟩ := exists_maxCard k N
  refine ⟨S.image (· + a), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Icc.mp (hS hy)
    simp only [Finset.mem_Icc]; omega
  · rw [Finset.coe_image]; exact (isAPOfLengthFree_image_add_iff a).mpr hf
  · rw [Finset.card_image_of_injective _ (add_left_injective a), h]

/- ### Block decomposition and Fekete consequences -/

/-- **Block bound:** `r k (m * n + q) ≤ m * r k n + r k q`. -/
theorem maxCard_mul_add_le (k m n q : ℕ) :
    maxCard k (m * n + q) ≤ m * maxCard k n + maxCard k q := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc maxCard k ((m + 1) * n + q) = maxCard k (n + (m * n + q)) := by ring_nf
      _ ≤ maxCard k n + maxCard k (m * n + q) := maxCard_add_le k _ _
      _ ≤ maxCard k n + (m * maxCard k n + maxCard k q) := by omega
      _ = (m + 1) * maxCard k n + maxCard k q := by ring

/-- **Explicit transfer from one size to all sizes:** for `n ≥ 1`,
`r k N ≤ (N / n) * r k n + N % n`. -/
theorem maxCard_le_div_mul_add_mod (k N n : ℕ) :
    maxCard k N ≤ (N / n) * maxCard k n + N % n := by
  calc maxCard k N = maxCard k (N / n * n + N % n) := by rw [Nat.div_add_mod']
    _ ≤ _ := maxCard_mul_add_le k (N / n) n (N % n)
    _ ≤ _ := by have := maxCard_le k (N % n); omega

lemma subadditive_maxCard (k : ℕ) : Subadditive (fun N : ℕ => (maxCard k N : ℝ)) := by
  intro m n
  show (maxCard k (m + n) : ℝ) ≤ maxCard k m + maxCard k n
  exact_mod_cast maxCard_add_le k m n

lemma bddBelow_maxCard_div (k : ℕ) :
    BddBelow (Set.range fun N : ℕ => (maxCard k N : ℝ) / N) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩

/-- **One size suffices (Fekete).** If `r k n < ε n` for a single `n ≥ 1`, then
`r k N < ε N` for all sufficiently large `N`. -/
theorem eventually_maxCard_lt_of_lt {k n : ℕ} {ε : ℝ} (hn : n ≠ 0)
    (h : (maxCard k n : ℝ) / n < ε) :
    ∀ᶠ N : ℕ in atTop, (maxCard k N : ℝ) / N < ε :=
  (subadditive_maxCard k).eventually_div_lt_of_div_lt hn h

/-- **Szemerédi-for-`k` criterion.** `r k N = o(N)` iff for every `ε > 0` there is a
*single* `n ≥ 1` with `r k n < ε n`. -/
theorem maxCard_isLittleO_iff (k : ℕ) :
    (fun N : ℕ => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, n ≠ 0 ∧ (maxCard k n : ℝ) / n < ε := by
  constructor
  · intro h ε hε
    have ht := h.tendsto_div_nhds_zero
    obtain ⟨n, hn, hlt⟩ :=
      ((ht.eventually (gt_mem_nhds hε)).and (eventually_ne_atTop 0)).exists
    exact ⟨n, hlt, hn⟩
  · intro h
    rw [isLittleO_iff_tendsto (by
      intro x hx
      have hx0 : x = 0 := by exact_mod_cast hx
      subst hx0; simp [maxCard_zero_right])]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn, hlt⟩ := h ε hε
    filter_upwards [eventually_maxCard_lt_of_lt hn hlt] with N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hN

/-- The Fekete limit `δ_k = lim r k N / N` is a lower bound for every ratio. -/
theorem lim_le_maxCard_div (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    (subadditive_maxCard k).lim ≤ (maxCard k n : ℝ) / n :=
  (subadditive_maxCard k).lim_le_div (bddBelow_maxCard_div k) hn

/-- **Roth, as a limit:** `r 3 N / N → 0` for the board's `r`. -/
theorem tendsto_r_three_div :
    Tendsto (fun N : ℕ => (Erdos142.r 3 N : ℝ) / N) atTop (𝓝 0) :=
  maxCard_three_isLittleO.tendsto_div_nhds_zero

/-- The Fekete density `δ_3` is exactly `0`. -/
theorem lim_three_eq_zero : (subadditive_maxCard 3).lim = 0 :=
  tendsto_nhds_unique ((subadditive_maxCard 3).tendsto_lim (bddBelow_maxCard_div 3))
    tendsto_r_three_div

/- ### Exact small values of `r 3` -/

lemma free_three_of_threeAPFree {S : Finset ℕ} (h : ThreeAPFree (S : Set ℕ)) :
    (S : Set ℕ).IsAPOfLengthFree (3 : ℕ) := by
  exact_mod_cast isAPOfLengthFree_three_iff.mpr h

theorem maxCard_three_four : maxCard 3 4 = 3 := by
  apply le_antisymm
  · have := maxCard_succ_le 3 3; rw [maxCard_three_three] at this; exact this
  · have hfree : ThreeAPFree (({1, 2, 4} : Finset ℕ) : Set ℕ) := by
      rw [threeAPFree_iff_eq_right]
      intro a ha b hb c hc habc
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl <;> omega
    have := card_le_maxCard (k := 3) (N := 4) (S := {1, 2, 4}) (by decide)
      (free_three_of_threeAPFree hfree)
    simpa using this

theorem maxCard_three_five : maxCard 3 5 = 4 := by
  apply le_antisymm
  · have := maxCard_succ_le 3 4; rw [maxCard_three_four] at this; exact this
  · have hfree : ThreeAPFree (({1, 2, 4, 5} : Finset ℕ) : Set ℕ) := by
      rw [threeAPFree_iff_eq_right]
      intro a ha b hb c hc habc
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb hc
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl <;> omega
    have := card_le_maxCard (k := 3) (N := 5) (S := {1, 2, 4, 5}) (by decide)
      (free_three_of_threeAPFree hfree)
    simpa using this

/-- `r 3 6 = 4` (upper bound from subadditivity `r 3 6 ≤ r 3 3 + r 3 3`). -/
theorem maxCard_three_six : maxCard 3 6 = 4 := by
  apply le_antisymm
  · have := maxCard_add_le 3 3 3; rw [maxCard_three_three] at this; exact this
  · rw [← maxCard_three_five]; exact maxCard_mono 3 (by norm_num)

/- ### Further Mathlib transfers (cyclic groups `Fin (n+1)`) -/

/-- 3-AP-free sets in an initial segment of `ℤ/(n+1)` are bounded by `r 3`. -/
theorem fin_addRothNumber_le_maxCard_three {n : ℕ} (k : Fin (n + 1)) :
    addRothNumber (Finset.Iio k : Finset (Fin n.succ)) ≤ maxCard 3 k := by
  rw [maxCard_three_eq_rothNumberNat]; exact Fin.addRothNumber_le_rothNumberNat k

/-- …with equality when there is no wrap-around (`2k ≤ n`). -/
theorem fin_addRothNumber_eq_maxCard_three {n : ℕ} {k : Fin (n + 1)} (hkn : 2 * k ≤ n) :
    addRothNumber (Finset.Iio k : Finset (Fin n.succ)) = maxCard 3 k := by
  rw [maxCard_three_eq_rothNumberNat]; exact Fin.addRothNumber_eq_rothNumberNat hkn

end Erdos142Board
