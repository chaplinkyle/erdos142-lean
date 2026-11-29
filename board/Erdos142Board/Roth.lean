/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board.Basic
import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Erdős 142 — bridge to Mathlib's Roth number

* `isAPOfLengthFree_three_iff` : for `s : Set ℕ`, being free of non-trivial 3-APs in the
  formal-conjectures sense is exactly Mathlib's `ThreeAPFree s`.
* `maxCard_three_eq_rothNumberNat` : `r 3 N = rothNumberNat N` (the `{1..N}` vs `{0..N-1}` shift).
* `maxCard_three_isLittleO` : Roth's theorem for Erdős 142's `r 3`: `r 3 N = o(N)`.
* `maxCard_two_isLittleO` : the `k = 2` instance of `erdos_142.variants.lower`.
-/

namespace Erdos142Board

open Set Set.IsAPOfLengthFree Finset Asymptotics Filter Topology

lemma isAPOfLengthFree_three_iff {s : Set ℕ} : s.IsAPOfLengthFree 3 ↔ ThreeAPFree s := by
  constructor
  · intro hf
    rw [threeAPFree_iff_eq_right]
    intro a ha b hb c hc habc
    by_contra hac
    -- WLOG-free: build the AP starting at min a c with step |b - a|
    rcases lt_or_gt_of_ne hac with h | h
    · have hab : a < b := by omega
      have hsub : ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (3 : ℕ)), a + n • (b - a) = x} : Set ℕ) ⊆ s := by
        rintro x ⟨n, hn, rfl⟩
        have : n < 3 := by exact_mod_cast hn
        interval_cases n
        · simpa using ha
        · simpa [Nat.add_sub_cancel' hab.le] using hb
        · have : a + 2 • (b - a) = c := by simp only [smul_eq_mul]; omega
          rw [this]; exact hc
      have := hf _ hsub (isAPOfLength_of_ne_zero a (b - a) 3 (by omega))
      exact absurd this (by decide)
    · have hcb : c < b := by omega
      have hsub : ({x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < (3 : ℕ)), c + n • (b - c) = x} : Set ℕ) ⊆ s := by
        rintro x ⟨n, hn, rfl⟩
        have : n < 3 := by exact_mod_cast hn
        interval_cases n
        · simpa using hc
        · simpa [Nat.add_sub_cancel' hcb.le] using hb
        · have : c + 2 • (b - c) = a := by simp only [smul_eq_mul]; omega
          rw [this]; exact ha
      have := hf _ hsub (isAPOfLength_of_ne_zero c (b - c) 3 (by omega))
      exact absurd this (by decide)
  · intro h3 t ht hAP
    exfalso
    obtain ⟨a, d, hc, heq⟩ := hAP
    have mem : ∀ n : ℕ, n < 3 → a + n * d ∈ s := fun n hn =>
      ht (by rw [heq]; exact ⟨n, by exact_mod_cast hn, by simp⟩)
    have hd : d ≠ 0 := by
      rintro rfl
      have hsub : t ⊆ {a} := by rw [heq]; rintro x ⟨n, -, rfl⟩; simp
      have h1 := Set.encard_le_encard hsub
      rw [Set.encard_singleton, ← ENat.card_coe_set_eq, hc] at h1
      exact absurd h1 (by decide)
    have := h3 (mem 0 (by norm_num)) (mem 1 (by norm_num)) (mem 2 (by norm_num)) (by ring)
    simp at this
    exact hd this

lemma threeAPFree_image_sub_one {S : Finset ℕ} (hS : ∀ x ∈ S, 1 ≤ x)
    (h : ThreeAPFree (S : Set ℕ)) : ThreeAPFree ((S.image (· - 1) : Finset ℕ) : Set ℕ) := by
  rw [threeAPFree_iff_eq_right] at h ⊢
  simp only [coe_image, Set.mem_image, mem_coe]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ habc
  have h1 := hS a ha; have h2 := hS b hb; have h3 := hS c hc
  have := h ha hb hc (by omega)
  omega

lemma threeAPFree_image_add_one {T : Finset ℕ}
    (h : ThreeAPFree (T : Set ℕ)) : ThreeAPFree ((T.image (· + 1) : Finset ℕ) : Set ℕ) := by
  rw [threeAPFree_iff_eq_right] at h ⊢
  simp only [coe_image, Set.mem_image, mem_coe]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ habc
  have := h ha hb hc (by omega)
  omega

/-- **Bridge.** Erdős 142's `r 3 N` is Mathlib's `rothNumberNat N`. -/
theorem maxCard_three_eq_rothNumberNat (N : ℕ) : maxCard 3 N = rothNumberNat N := by
  apply le_antisymm
  · obtain ⟨S, hS, hf, h⟩ := exists_maxCard 3 N
    rw [← h]
    have hS1 : ∀ x ∈ S, 1 ≤ x ∧ x ≤ N := fun x hx => by simpa using hS hx
    have hinj : Set.InjOn (· - 1) (S : Set ℕ) := by
      intro x hx y hy hxy
      have := hS1 x hx; have := hS1 y hy
      simp only at hxy; omega
    rw [← Finset.card_image_of_injOn hinj]
    refine ThreeAPFree.le_rothNumberNat _ (threeAPFree_image_sub_one (fun x hx => (hS1 x hx).1)
      (by exact_mod_cast isAPOfLengthFree_three_iff.mp hf)) ?_ rfl
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := hS1 y hy; omega
  · obtain ⟨T, hT, hc, hf⟩ := rothNumberNat_spec N
    rw [← hc, ← Finset.card_image_of_injective _ (add_left_injective 1)]
    apply card_le_maxCard
    · intro x hx
      simp only [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := Finset.mem_range.mp (hT hy)
      simp only [Finset.mem_Icc]; omega
    · exact_mod_cast isAPOfLengthFree_three_iff.mpr (threeAPFree_image_add_one hf)

/-- **Roth's theorem for Erdős 142's `r`:** `r 3 N = o(N)` (via Mathlib's
`rothNumberNat_isLittleO_id`, proved there from the corners theorem / triangle removal). -/
theorem maxCard_three_isLittleO :
    (fun N : ℕ => (maxCard 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ)) := by
  simpa only [maxCard_three_eq_rothNumberNat] using rothNumberNat_isLittleO_id

/-- `N / log N → ∞` along the naturals. -/
lemma tendsto_nat_div_log :
    Tendsto (fun N : ℕ => (N : ℝ) / Real.log N) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hpos : ∀ᶠ x : ℝ in atTop, Real.log x / x ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (by linarith)
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩
  have h2 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have := h1.inv_tendsto_nhdsGT_zero
    refine this.congr' (Eventually.of_forall fun x => ?_)
    simp [inv_div]
  exact h2.comp tendsto_natCast_atTop_atTop

/-- **The `k = 2` instance of `erdos_142.variants.lower`:** `r 2 N = o(N / log N)`. -/
theorem maxCard_two_isLittleO :
    (fun N : ℕ => (maxCard 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  have hO : (fun N : ℕ => (maxCard 2 N : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun N => ?_)
    rw [maxCard_two]
    simp only [Real.norm_natCast, norm_one, one_mul]
    exact_mod_cast min_le_right N 1
  refine hO.trans_isLittleO ?_
  rw [isLittleO_const_left]
  right
  exact (tendsto_abs_atTop_atTop.comp tendsto_nat_div_log).congr'
    (Eventually.of_forall fun N => by simp only [Function.comp, Real.norm_eq_abs])

end Erdos142Board
