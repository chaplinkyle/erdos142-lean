/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Big jumps, the moment ladder and amortisation (`docs/BIGJUMP_GENERAL.md` §55)

* `card_big_mul_log_le`: if `σ_j ≥ 1` and `Σ log σ_j ≤ L`, at most `L / log T` steps have
  `σ_j ≥ T`.
* `small_steps_exist`: the potential alone does not bound small-gain steps: `⌊L/log(1+ε)⌋`
  steps of gain `1+ε` fit under `Σ log σ ≤ L`.
* `log_le_of_gain`: `d/c ≤ σ^{C₀}` gives `log(d/c) ≤ C₀ log σ` (a big jump pays its
  narrowing).
* `unpaid_sum_le`: the unpaid narrowing over a set `U` of steps is at most `|U|·D·log(D/c)`.
* `high_level_moment_le`, `ladder_tail_le`: the moment ladder. If `Σ w h^q ≤ Λ^q` and
  `p ≤ q`, the part of the `p`-th moment above level `λ` is at most `λ^{p−q} Λ^q`; at
  `q = 3p`, `λ = Λ²` it is at most `Λ^{-p}`.
-/

namespace Erdos142Lean.CapSet.BigJumpLadder

open Finset Real

/-- Big steps are few: `#{σ_j ≥ T} · log T ≤ Σ log σ_j`. -/
theorem card_big_mul_log_le {ι : Type*} (s : Finset ι) (σ : ι → ℝ) {T L : ℝ} (hT : 1 < T)
    (hσ : ∀ i ∈ s, 1 ≤ σ i) (hL : ∑ i ∈ s, log (σ i) ≤ L) :
    ((s.filter fun i => T ≤ σ i).card : ℝ) * log T ≤ L := by
  have h1 : ((s.filter fun i => T ≤ σ i).card : ℝ) * log T =
      ∑ i ∈ s.filter (fun i => T ≤ σ i), log T := by
    rw [sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ s.filter (fun i => T ≤ σ i), log T ≤
      ∑ i ∈ s.filter (fun i => T ≤ σ i), log (σ i) :=
    sum_le_sum fun i hi => log_le_log (by linarith) (mem_filter.1 hi).2
  have h3 : ∑ i ∈ s.filter (fun i => T ≤ σ i), log (σ i) ≤ ∑ i ∈ s, log (σ i) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ =>
      log_nonneg (hσ i hi)
  linarith

/-- The potential `Σ log σ ≤ L` allows `⌊L / log(1+ε)⌋` steps of gain `1+ε`, more than
`L/log(1+ε) − 1` of them. -/
theorem small_steps_exist {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    let n := ⌊L / log (1 + ε)⌋₊
    (∑ _j ∈ range n, log (1 + ε)) ≤ L ∧ L / log (1 + ε) - 1 < n := by
  intro n
  have hlog : 0 < log (1 + ε) := log_pos (by linarith)
  refine ⟨?_, ?_⟩
  · rw [sum_const, card_range, nsmul_eq_mul]
    have := Nat.floor_le (div_nonneg hL hlog.le)
    calc (n : ℝ) * log (1 + ε) ≤ L / log (1 + ε) * log (1 + ε) :=
          mul_le_mul_of_nonneg_right this hlog.le
      _ = L := div_mul_cancel₀ _ hlog.ne'
  · have := Nat.lt_floor_add_one (L / log (1 + ε))
    linarith

/-- A big jump pays its narrowing: `d/c ≤ σ^{C₀}` gives `log(d/c) ≤ C₀ log σ`. -/
theorem log_le_of_gain {d c σ : ℝ} {C₀ : ℕ} (hdc : 0 < d / c) (h : d / c ≤ σ ^ C₀) :
    log (d / c) ≤ C₀ * log σ := by
  rw [← log_pow]
  exact log_le_log hdc h

/-- The unpaid narrowing over a set `U` of steps, each with rank `d_j ≤ D`. -/
theorem unpaid_sum_le {ι : Type*} (U : Finset ι) (d : ι → ℝ) {c D : ℝ} (hc : 0 < c)
    (hd : ∀ j ∈ U, c ≤ d j) (hD : ∀ j ∈ U, d j ≤ D) :
    ∑ j ∈ U, d j * log (d j / c) ≤ U.card * (D * log (D / c)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  have h1 : 0 ≤ log (d j / c) := log_nonneg (by rw [le_div_iff₀ hc]; linarith [hd j hj])
  have hdj : 0 < d j := lt_of_lt_of_le hc (hd j hj)
  have h2 : log (d j / c) ≤ log (D / c) :=
    log_le_log (div_pos hdj hc) (div_le_div_of_nonneg_right (hD j hj) hc.le)
  calc d j * log (d j / c) ≤ D * log (d j / c) := mul_le_mul_of_nonneg_right (hD j hj) h1
    _ ≤ D * log (D / c) := mul_le_mul_of_nonneg_left h2 (le_trans hdj.le (hD j hj))

/-- **Moment ladder, truncation.** For `h ≥ 0`, `p ≤ q`, the part of the `p`-th moment on
`{h ≥ λ}` satisfies `λ^{q−p} Σ_{h ≥ λ} w h^p ≤ Σ w h^q`. -/
theorem high_level_moment_le {ι : Type*} (s : Finset ι) (w h : ι → ℝ) {lam : ℝ} {p q : ℕ}
    (hpq : p ≤ q) (hw : ∀ i ∈ s, 0 ≤ w i) (hh : ∀ i ∈ s, 0 ≤ h i) (hlam : 0 ≤ lam) :
    lam ^ (q - p) * ∑ i ∈ s.filter (fun i => lam ≤ h i), w i * h i ^ p ≤
      ∑ i ∈ s, w i * h i ^ q := by
  rw [mul_sum]
  calc ∑ i ∈ s.filter (fun i => lam ≤ h i), lam ^ (q - p) * (w i * h i ^ p)
      ≤ ∑ i ∈ s.filter (fun i => lam ≤ h i), w i * h i ^ q := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨his, hli⟩ := mem_filter.1 hi
        have hq : h i ^ q = h i ^ p * h i ^ (q - p) := by
          rw [← pow_add, Nat.add_sub_cancel' hpq]
        rw [hq]
        have : lam ^ (q - p) ≤ h i ^ (q - p) := pow_le_pow_left₀ hlam hli _
        have hwp : 0 ≤ w i * h i ^ p := mul_nonneg (hw i his) (pow_nonneg (hh i his) _)
        nlinarith
    _ ≤ ∑ i ∈ s, w i * h i ^ q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ =>
          mul_nonneg (hw i hi) (pow_nonneg (hh i hi) _)

/-- **Moment ladder at `q = 3p`, level `Λ²`.** If `Σ w h^{3p} ≤ Λ^{3p}` (`Λ > 0`), the part
of the `p`-th moment above `Λ²` is at most `Λ^{-p}`. -/
theorem ladder_tail_le {ι : Type*} (s : Finset ι) (w h : ι → ℝ) {Λ : ℝ} {p : ℕ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hh : ∀ i ∈ s, 0 ≤ h i) (hΛ : 0 < Λ)
    (hmom : ∑ i ∈ s, w i * h i ^ (3 * p) ≤ Λ ^ (3 * p)) :
    ∑ i ∈ s.filter (fun i => Λ ^ 2 ≤ h i), w i * h i ^ p ≤ 1 / Λ ^ p := by
  have key := high_level_moment_le s w h (lam := Λ ^ 2) (p := p) (q := 3 * p) (by omega) hw hh
    (by positivity)
  have hsub : 3 * p - p = 2 * p := by omega
  rw [hsub] at key
  have hpos : 0 < (Λ ^ 2) ^ (2 * p) := by positivity
  have e : (Λ ^ 2) ^ (2 * p) = Λ ^ p * Λ ^ (3 * p) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [le_div_iff₀ (by positivity)]
  have h3 : (Λ ^ 2) ^ (2 * p) * ∑ i ∈ s.filter (fun i => Λ ^ 2 ≤ h i), w i * h i ^ p
      ≤ Λ ^ (3 * p) := le_trans key hmom
  rw [e] at h3
  have hp3 : 0 < Λ ^ (3 * p) := by positivity
  nlinarith [h3]

end Erdos142Lean.CapSet.BigJumpLadder
