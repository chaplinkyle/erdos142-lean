/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Dyadic scale profiles and joint-peak gains (`docs/BIGJUMP_GENERAL.md` §30)

* `exists_level_ratio_ge`: if a positive profile grows by `G` over `J` levels, some level grows
  by `G^{1/J}` (in the form `G ≤ ratio^J`). Splitting one shrink `λ` into `J` dyadic shrinks
  splits the gain the same way (cost-neutral pigeonhole, §30 angle 1).
* `one_add_sum_le_prod`: `1 + Σ aᵢ ≤ ∏ (1 + aᵢ)` for `aᵢ ≥ 0`, the first-order joint-peak
  (Riesz product) gain (§30 angle 6).
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset

theorem prod_range_ratio {f : ℕ → ℝ} (hf : ∀ j, 0 < f j) (J : ℕ) :
    ∏ j ∈ range J, f (j + 1) / f j = f J / f 0 := by
  induction J with
  | zero => simp [(hf 0).ne']
  | succ J ih =>
    rw [prod_range_succ, ih]
    have h1 := (hf J).ne'
    have h0 := (hf 0).ne'
    field_simp

theorem exists_level_ratio_ge {f : ℕ → ℝ} (hf : ∀ j, 0 < f j) {J : ℕ} (hJ : 1 ≤ J) {G : ℝ}
    (hG : 0 < G) (hgrow : G * f 0 ≤ f J) :
    ∃ j ∈ range J, G ≤ (f (j + 1) / f j) ^ J := by
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  have hlt : ∏ j ∈ range J, (f (j + 1) / f j) ^ J < ∏ _j ∈ range J, G :=
    prod_lt_prod_of_nonempty (fun j _ => pow_pos (div_pos (hf _) (hf _)) _) h
      (nonempty_range_iff.mpr (by omega))
  rw [prod_pow, prod_range_ratio hf J, prod_const, card_range] at hlt
  have hle : G ≤ f J / f 0 := by rw [le_div_iff₀ (hf 0)]; exact hgrow
  have := pow_le_pow_left₀ hG.le hle J
  linarith

theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have h1 := ih fun i hi => ha i (mem_insert_of_mem hi)
    have h2 := ha j (mem_insert_self j s)
    have h3 : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => ha i (mem_insert_of_mem hi)
    nlinarith

end Erdos142Lean.CapSet.BigJump
