/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.Chang

/-!
# Rank and pigeonhole for a full-rank cascade (`docs/BIGJUMP_GENERAL.md` §40)

* `exists_max_sum_card`: a `k`-element subset of maximal weight exists among the
  `k`-subsets of a finite set.
* `sum_max_card_ge`: the heaviest `k` parts sum to at least `(k / n)` of the total
  (a sum-over-directions pigeonhole). A constant share on `O(D/J)` directions needs
  `k ≥ c n` parts when the mass is uniform, and only `k = O(1)` when it is concentrated.
* `Dissociated.subset`: a subset of a dissociated set of characters is dissociated.
* `exists_relation_of_not_dissociated`: a non-dissociated set of characters admits a
  nontrivial `{0, ±1}`-relation (the first step of a Freiman analysis of the spectrum).
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset

theorem exists_max_sum_card {ι : Type*} (t : Finset ι) (f : ι → ℝ) {k : ℕ}
    (hk : k ≤ t.card) :
    ∃ s ⊆ t, s.card = k ∧ ∀ u ⊆ t, u.card = k → ∑ i ∈ u, f i ≤ ∑ i ∈ s, f i := by
  classical
  have hne : (t.powersetCard k).Nonempty := powersetCard_nonempty.mpr hk
  obtain ⟨s, hs, hmax⟩ :=
    exists_max_image (t.powersetCard k) (fun s => ∑ i ∈ s, f i) hne
  rw [mem_powersetCard] at hs
  exact ⟨s, hs.1, hs.2, fun u hu huK => hmax u (mem_powersetCard.mpr ⟨hu, huK⟩)⟩

theorem sum_max_card_ge {ι : Type*} (t : Finset ι) (f : ι → ℝ) {k : ℕ}
    (hk : 0 < k) (hle : k ≤ t.card) :
    ∃ s ⊆ t, s.card = k ∧ (t.card : ℝ) * ∑ i ∈ s, f i ≥ k * ∑ i ∈ t, f i := by
  classical
  obtain ⟨s, hs, hsk, hmax⟩ := exists_max_sum_card t f hle
  refine ⟨s, hs, hsk, ?_⟩
  set n := t.card
  have hsum : ∑ i ∈ t, f i = ∑ i ∈ s, f i + ∑ i ∈ t \ s, f i := by
    rw [← sum_sdiff hs, add_comm]
  rw [hsum]
  by_cases hEq : t \ s = ∅
  · have hts : t = s := by rw [← union_sdiff_of_subset hs, hEq, union_empty]
    have hkN : (k : ℝ) = n := by
      have : k = n := by
        have hn : n = t.card := rfl
        rw [hn, ← hsk, hts]
      exact_mod_cast this
    simp [hEq, hkN]
  · have hR : (t \ s).Nonempty := nonempty_iff_ne_empty.mpr hEq
    have hS : s.Nonempty := by
      rw [← card_pos, hsk]
      exact hk
    have hdom : ∀ a ∈ s, ∀ b ∈ t \ s, f b ≤ f a := by
      intro a ha b hb
      by_contra hba
      simp only [not_le] at hba
      have hbT : b ∈ t := (mem_sdiff.mp hb).1
      have hbns : b ∉ s := (mem_sdiff.mp hb).2
      let s' := insert b (s.erase a)
      have hs't : s' ⊆ t := by
        intro x hx
        rcases mem_insert.mp hx with h | h
        · rw [h]; exact hbT
        · exact hs (erase_subset a s h)
      have hbner : b ∉ s.erase a := fun h => hbns (erase_subset a s h)
      have hcard : s'.card = k := by
        rw [card_insert_of_notMem hbner, card_erase_of_mem ha, hsk,
          Nat.sub_add_cancel hk]
      have hsum' : ∑ i ∈ s', f i = ∑ i ∈ s, f i - f a + f b := by
        rw [sum_insert hbner, ← add_sum_erase (s := s) (f := f) ha]
        ring
      have : ∑ i ∈ s, f i < ∑ i ∈ s', f i := by
        rw [hsum']
        linarith
      exact (not_lt_of_ge (hmax s' hs't hcard)) this
    by_contra hcon
    have hcon' : (n : ℝ) * ∑ i ∈ s, f i < k * (∑ i ∈ s, f i + ∑ i ∈ t \ s, f i) :=
      lt_of_not_ge hcon
    have hlt : (n - k : ℝ) * ∑ i ∈ s, f i < k * ∑ i ∈ t \ s, f i := by linarith
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hnK : (0 : ℝ) < n - k := by
      have hltN : k < n := by
        rw [← hsk]
        have hss : s ⊂ t := hs.ssubset_of_not_subset (fun hst =>
          hEq (sdiff_eq_empty_iff_subset.mpr hst))
        exact card_lt_card hss
      exact_mod_cast Nat.sub_pos_of_lt hltN
    obtain ⟨a, ha, hamin⟩ := exists_min_image s f hS
    obtain ⟨b, hb, hbmax⟩ := exists_max_image (t \ s) f hR
    have hab : f b ≤ f a := hdom a ha b hb
    have havgS : (k : ℝ) * f a ≤ ∑ i ∈ s, f i := by
      have := card_nsmul_le_sum s (fun i => f i) (f a) (fun i hi => hamin i hi)
      simpa [nsmul_eq_mul, mul_comm, hsk] using this
    have havgR : ∑ i ∈ t \ s, f i ≤ (n - k : ℝ) * f b := by
      have hc : ((t \ s).card : ℝ) = n - k := by
        rw [card_sdiff_of_subset hs, hsk]
        exact_mod_cast (rfl : (n - k : ℕ) = n - k)
      have := sum_le_card_nsmul (s := t \ s) (f := fun i => f i) (n := f b)
        (fun i hi => hbmax i hi)
      simpa [nsmul_eq_mul, mul_comm, hc] using this
    have : (n - k : ℝ) * ∑ i ∈ s, f i ≥ k * ∑ i ∈ t \ s, f i := by
      have h1 : (n - k : ℝ) * (k * f a) ≤ (n - k) * ∑ i ∈ s, f i :=
        mul_le_mul_of_nonneg_left havgS hnK.le
      have h2 : k * ∑ i ∈ t \ s, f i ≤ k * ((n - k) * f b) :=
        mul_le_mul_of_nonneg_left havgR hkR.le
      have h3 : (n - k : ℝ) * (k * f b) ≤ (n - k) * (k * f a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab hkR.le) hnK.le
      linarith
    exact not_lt_of_ge this hlt

open Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem Dissociated.subset {Λ S : Finset (AddChar G ℂ)} (hΛ : Dissociated Λ)
    (hS : S ⊆ Λ) : Dissociated S := by
  intro A hA T hT h1
  exact hΛ A (hA.trans hS) T hT h1

omit [Fintype G] in
theorem exists_relation_of_not_dissociated {Λ : Finset (AddChar G ℂ)}
    (h : ¬ Dissociated Λ) :
    ∃ S ⊆ Λ, ∃ T ⊆ S, S ≠ ∅ ∧ ∀ x, patt S T x = 1 := by
  unfold Dissociated at h
  by_contra hno
  refine h (fun S hS T hT hx => ?_)
  by_contra hSne
  exact hno ⟨S, hS, T, hT, hSne, hx⟩

end Erdos142Lean.CapSet.BigJump
