/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.ConvCertificate

/-!
# The relative-oscillation form of (G1) (`BIGJUMP_GENERAL.md` §83)

* `indicator_drop`, `threshold_drop_le`: the one-sided random-threshold step. Averaged over `m`
  thresholds spaced by `η`, the loss `⟨ν, 1_{g ≥ c}⟩ − ⟨τ∗ν, 1_{g ≥ c}⟩` is at most
  `P_{x∼ν, t∼τ}(g(x) − g(x+t) ≥ η) + 1/m`: only *drops* of the level function count.
* `exists_threshold_le`: some threshold does at least as well as the average.
* `level_mass_antitone`: level sets are nested, so one sifting at the top threshold serves all
  lower thresholds (random thresholds are compatible with the Kelley–Meka sifting).
* `clip_level_iff`, `clip_sub_le`: only the clipped level function matters, and clipping does not
  increase oscillation (so `g = −∞` off the support is harmless).
* `conv_le_of_le`, `kl_conv_le_log`: if `φᵢ ≤ Rᵢ νᵢ` then `φ₁∘φ₂ ≤ R₁R₂ ν₁∘ν₂` and
  `KL(φ₁∘φ₂ ‖ ν₁∘ν₂) ≤ log(R₁R₂)`, with no dimension: the relative density of `μ_{A₁}∘μ_{A₂}`
  against the window is at most `1/(α₁α₂)`.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

theorem indicator_drop (a b c η : ℝ) :
    (if c ≤ a then (1 : ℝ) else 0) - (if c ≤ b then 1 else 0) ≤
      (if η ≤ a - b then 1 else 0) + (if c ≤ a ∧ a < c + η then 1 else 0) := by
  rcases le_or_gt c a with h1 | h1
  · rw [if_pos (show c ≤ a from h1)]
    by_cases h4 : a < c + η
    · rw [if_pos (show c ≤ a ∧ a < c + η from ⟨h1, h4⟩)]
      split_ifs <;> norm_num
    · rw [if_neg (show ¬(c ≤ a ∧ a < c + η) from fun h => h4 h.2)]
      by_cases h2 : c ≤ b
      · rw [if_pos (show c ≤ b from h2)]; split_ifs <;> norm_num
      · rw [if_neg (show ¬c ≤ b from h2)]
        have : η ≤ a - b := by push Not at h2 h4; linarith
        rw [if_pos (show η ≤ a - b from this)]; norm_num
  · rw [if_neg (show ¬c ≤ a from not_le.mpr h1),
      if_neg (show ¬(c ≤ a ∧ a < c + η) from fun h => absurd h.1 (not_le.mpr h1))]
    split_ifs <;> norm_num

theorem exists_threshold_le (L : ℕ → ℝ) (B : ℝ) (m : ℕ) (hm : 0 < m)
    (h : ∑ k ∈ Finset.range m, L k ≤ B) : ∃ k ∈ Finset.range m, L k ≤ B / m := by
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
  refine Finset.exists_le_of_sum_le hne ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [mul_div_cancel₀ _ this]
  exact h

theorem clip_level_iff (g lo hi c : ℝ) (hlo : lo < c) (hhi : c ≤ hi) :
    c ≤ max lo (min g hi) ↔ c ≤ g := by
  constructor
  · intro h
    rcases le_total g hi with hg | hg
    · rw [min_eq_left hg] at h
      rcases le_total lo g with hl | hl
      · rwa [max_eq_right hl] at h
      · rw [max_eq_left hl] at h; linarith
    · linarith
  · intro h
    exact le_max_of_le_right (le_min h hhi)

theorem clip_sub_le (a b lo hi : ℝ) :
    |max lo (min a hi) - max lo (min b hi)| ≤ |a - b| := by
  calc |max lo (min a hi) - max lo (min b hi)| = |max (min a hi) lo - max (min b hi) lo| := by
        rw [max_comm lo, max_comm lo]
    _ ≤ |min a hi - min b hi| := abs_max_sub_max_le_abs _ _ _
    _ ≤ |a - b| := by simpa using abs_min_sub_min_le_max a hi b hi

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem threshold_drop_le (ν τ g : G → ℝ) (hν : ∀ x, 0 ≤ ν x) (hτ : ∀ t, 0 ≤ τ t)
    (hτ1 : ∑ t, τ t = 1) (c0 η : ℝ) (hη : 0 < η) (m : ℕ) :
    ∑ k ∈ Finset.range m, ∑ x, ν x * ((if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
        ∑ t, τ t * (if c0 + k * η ≤ g (x + t) then 1 else 0)) ≤
      m * ∑ x, ∑ t, ν x * τ t * (if η ≤ g x - g (x + t) then 1 else 0) + ∑ x, ν x := by
  rw [Finset.sum_comm]
  have hx : ∀ x, ∑ k ∈ Finset.range m, ν x * ((if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
        ∑ t, τ t * (if c0 + k * η ≤ g (x + t) then 1 else 0)) ≤
      m * ∑ t, ν x * τ t * (if η ≤ g x - g (x + t) then 1 else 0) + ν x := by
    intro x
    have inner : ∀ k : ℕ, (if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
        ∑ t, τ t * (if c0 + k * η ≤ g (x + t) then 1 else 0) =
        ∑ t, τ t * ((if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
          (if c0 + k * η ≤ g (x + t) then 1 else 0)) := by
      intro k
      rw [Finset.sum_congr rfl fun t _ => mul_sub (τ t) _ _, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hτ1, one_mul]
    have bound : ∀ k : ℕ, (if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
        ∑ t, τ t * (if c0 + k * η ≤ g (x + t) then 1 else 0) ≤
        ∑ t, τ t * (if η ≤ g x - g (x + t) then 1 else 0) +
          (if c0 + k * η ≤ g x ∧ g x < c0 + k * η + η then 1 else 0) := by
      intro k
      rw [inner k]
      calc ∑ t, τ t * ((if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
            (if c0 + k * η ≤ g (x + t) then 1 else 0))
          ≤ ∑ t, τ t * ((if η ≤ g x - g (x + t) then 1 else 0) +
            (if c0 + k * η ≤ g x ∧ g x < c0 + k * η + η then 1 else 0)) :=
            Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
              (indicator_drop _ _ _ _) (hτ t)
        _ = _ := by
            rw [Finset.sum_congr rfl fun t _ => mul_add (τ t) _ _, Finset.sum_add_distrib,
              ← Finset.sum_mul, hτ1, one_mul]
    calc ∑ k ∈ Finset.range m, ν x * ((if c0 + k * η ≤ g x then (1 : ℝ) else 0) -
          ∑ t, τ t * (if c0 + k * η ≤ g (x + t) then 1 else 0))
        ≤ ∑ k ∈ Finset.range m, ν x * (∑ t, τ t * (if η ≤ g x - g (x + t) then 1 else 0) +
          (if c0 + k * η ≤ g x ∧ g x < c0 + k * η + η then 1 else 0)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (bound k) (hν x)
      _ = m * ∑ t, ν x * τ t * (if η ≤ g x - g (x + t) then 1 else 0) +
          ν x * ∑ k ∈ Finset.range m,
            (if c0 + k * η ≤ g x ∧ g x < c0 + k * η + η then (1 : ℝ) else 0) := by
          rw [Finset.sum_congr rfl fun k _ => mul_add (ν x) _ _, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          congr 1
          refine congrArg (fun z => (m : ℝ) * z) ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ ≤ m * ∑ t, ν x * τ t * (if η ≤ g x - g (x + t) then 1 else 0) + ν x * 1 := by
          gcongr
          · exact hν x
          · exact card_band_le_one _ _ _ hη m
      _ = _ := by ring
  refine (Finset.sum_le_sum fun x _ => hx x).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

omit [AddCommGroup G] in
theorem level_mass_antitone (ν g : G → ℝ) (hν : ∀ x, 0 ≤ ν x) (c c' : ℝ) (hc : c ≤ c') :
    ∑ x, ν x * (if c' ≤ g x then (1 : ℝ) else 0) ≤
      ∑ x, ν x * (if c ≤ g x then (1 : ℝ) else 0) := by
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hν x)
  split_ifs with h1 h2 <;> first | exact absurd (hc.trans h1) h2 | norm_num

theorem conv_le_of_le (φ₁ φ₂ ν₁ ν₂ : G → ℝ) (R₁ R₂ : ℝ) (hφ₁ : ∀ x, 0 ≤ φ₁ x)
    (hφ₂ : ∀ x, 0 ≤ φ₂ x) (h₁ : ∀ x, φ₁ x ≤ R₁ * ν₁ x) (h₂ : ∀ x, φ₂ x ≤ R₂ * ν₂ x) (z : G) :
    ∑ x, φ₁ x * φ₂ (x - z) ≤ R₁ * R₂ * ∑ x, ν₁ x * ν₂ (x - z) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc φ₁ x * φ₂ (x - z) ≤ (R₁ * ν₁ x) * (R₂ * ν₂ (x - z)) :=
        mul_le_mul (h₁ x) (h₂ _) (hφ₂ _) ((hφ₁ x).trans (h₁ x))
    _ = R₁ * R₂ * (ν₁ x * ν₂ (x - z)) := by ring

theorem kl_conv_le_log (φ₁ φ₂ ν₁ ν₂ : G → ℝ) (R₁ R₂ : ℝ) (hφ₁ : ∀ x, 0 ≤ φ₁ x)
    (hφ₂ : ∀ x, 0 ≤ φ₂ x) (h₁ : ∀ x, φ₁ x ≤ R₁ * ν₁ x) (h₂ : ∀ x, φ₂ x ≤ R₂ * ν₂ x)
    (hf1 : ∑ z, ∑ x, φ₁ x * φ₂ (x - z) = 1) (hν : ∀ z, 0 < ∑ x, ν₁ x * ν₂ (x - z)) :
    ∑ z, (∑ x, φ₁ x * φ₂ (x - z)) *
        Real.log ((∑ x, φ₁ x * φ₂ (x - z)) / ∑ x, ν₁ x * ν₂ (x - z)) ≤
      Real.log (R₁ * R₂) :=
  kl_le_log_of_le (fun z => ∑ x, φ₁ x * φ₂ (x - z)) (fun z => ∑ x, ν₁ x * ν₂ (x - z)) _
    (fun _ => Finset.sum_nonneg fun x _ => mul_nonneg (hφ₁ x) (hφ₂ _)) hf1 hν
    (conv_le_of_le φ₁ φ₂ ν₁ ν₂ R₁ R₂ hφ₁ hφ₂ h₁ h₂)

end Group

end Erdos142Lean.KelleyMeka
