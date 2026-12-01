/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LogLog

/-!
# The annulus case (O1): what anisotropic shrinks cost (`docs/BIGJUMP_GENERAL.md` §25)

Annulus mass sits on frequencies `ξ_j` with weights `w_j`. Shrinking a theta-Bohr measure by a
positive matrix `S` (in the frequency metric) moves `ξ_j` towards the high branch when
`⟪u_j, S u_j⟫` is small, with `u_j = ξ_j/|ξ_j|`.

* `sum_frame_quad_eq`: **frame identity.** If the weighted directions form a tight frame,
  `∑_j w_j u_j(i) u_j(i') = c·[i = i']`, then `∑_j w_j ⟪u_j, S u_j⟫ = c · tr S` for every `S`.
* `captured_weight_le`: **partial capture.** If `∑ w_j q_j = ρW` with `q_j ≥ 0` (`W` the total
  weight), then the weight with `q_j ≥ 1 − δ` is at most `ρW/(1 − δ)`. For the orthogonal
  projection onto an `r`-dimensional subspace and a tight frame in dimension `d`, `ρ = r/d`.
* `trace_le_of_frame`, `sum_log_inv_diag_ge_of_frame`: **isotropic annulus mass costs `d log`.**
  If every `⟪u_j, S u_j⟫ ≤ τ`, then `tr S ≤ dτ`, and the diagonal log-volume cost satisfies
  `∑ log(1/Sᵢᵢ) ≥ d log(1/τ)` (via `sum_log_inv_ge_of_sum_le`; with Hadamard's inequality the
  same bounds `−log det S`). This is the AM–GM bound R3 of `docs/LOGLOG.md` §0.3, now forced
  by the frame.
* `exists_shell_mass_ge`: **dyadic pigeonhole.** Masses over `J` shells with total `≥ m`:
  some shell carries `≥ m/J`.
-/

open Finset Real

namespace Erdos142Lean.CapSet.BigJump

/-- **Frame identity.** -/
theorem sum_frame_quad_eq {ι : Type*} {d : ℕ} (s : Finset ι) (w : ι → ℝ)
    (u : ι → Fin d → ℝ) (S : Fin d → Fin d → ℝ) {c : ℝ}
    (hframe : ∀ i i', ∑ j ∈ s, w j * (u j i * u j i') = if i = i' then c else 0) :
    ∑ j ∈ s, w j * ∑ i, ∑ i', u j i * S i i' * u j i' = c * ∑ i, S i i := by
  have h1 : ∑ j ∈ s, w j * ∑ i, ∑ i', u j i * S i i' * u j i'
      = ∑ i, ∑ i', S i i' * ∑ j ∈ s, w j * (u j i * u j i') := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [h1]
  simp_rw [hframe, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- **Partial capture (Markov).** -/
theorem captured_weight_le {ι : Type*} (s : Finset ι) (w q : ι → ℝ) {ρ W δ : ℝ}
    (hw : ∀ j ∈ s, 0 ≤ w j) (hq : ∀ j ∈ s, 0 ≤ q j) (hδ : δ < 1)
    (havg : ∑ j ∈ s, w j * q j = ρ * W) :
    ∑ j ∈ s.filter (fun j => 1 - δ ≤ q j), w j ≤ ρ * W / (1 - δ) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : (∑ j ∈ s.filter (fun j => 1 - δ ≤ q j), w j) * (1 - δ)
      ≤ ∑ j ∈ s.filter (fun j => 1 - δ ≤ q j), w j * q j := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun j hj =>
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hj).2
        (hw j (Finset.mem_filter.mp hj).1))
  have h2 : ∑ j ∈ s.filter (fun j => 1 - δ ≤ q j), w j * q j ≤ ∑ j ∈ s, w j * q j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j hj _ => mul_nonneg (hw j hj) (hq j hj))
  linarith

/-- **Trace bound from a tight frame.** If `c > 0`, `∑ w = W = c·d` and every quadratic form
is `≤ τ`, then `tr S ≤ d τ`. -/
theorem trace_le_of_frame {ι : Type*} {d : ℕ} (s : Finset ι) (w : ι → ℝ)
    (u : ι → Fin d → ℝ) (S : Fin d → Fin d → ℝ) {c τ : ℝ} (hc : 0 < c)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hW : ∑ j ∈ s, w j = c * d)
    (hframe : ∀ i i', ∑ j ∈ s, w j * (u j i * u j i') = if i = i' then c else 0)
    (hτ : ∀ j ∈ s, ∑ i, ∑ i', u j i * S i i' * u j i' ≤ τ) :
    ∑ i, S i i ≤ d * τ := by
  have h := sum_frame_quad_eq s w u S hframe
  have h2 : ∑ j ∈ s, w j * ∑ i, ∑ i', u j i * S i i' * u j i' ≤ ∑ j ∈ s, w j * τ :=
    Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hτ j hj) (hw j hj))
  rw [← Finset.sum_mul, hW, h] at h2
  have : c * ∑ i, S i i ≤ c * (d * τ) := by linarith
  exact le_of_mul_le_mul_left this hc

/-- **Isotropic annulus mass costs `d log(1/τ)`** (diagonal form of the log-volume). -/
theorem sum_log_inv_diag_ge_of_frame {ι : Type*} {d : ℕ} (s : Finset ι) (w : ι → ℝ)
    (u : ι → Fin d → ℝ) (S : Fin d → Fin d → ℝ) {c τ : ℝ} (hc : 0 < c) (hτ0 : 0 < τ)
    (hd : 0 < d) (hw : ∀ j ∈ s, 0 ≤ w j) (hW : ∑ j ∈ s, w j = c * d)
    (hframe : ∀ i i', ∑ j ∈ s, w j * (u j i * u j i') = if i = i' then c else 0)
    (hτ : ∀ j ∈ s, ∑ i, ∑ i', u j i * S i i' * u j i' ≤ τ) (hS : ∀ i, 0 < S i i) :
    (d : ℝ) * log (1 / τ) ≤ ∑ i, log (1 / S i i) := by
  have htr := trace_le_of_frame s w u S hc hw hW hframe hτ
  have hdτ : 0 < (d : ℝ) * τ := mul_pos (by exact_mod_cast hd) hτ0
  have := Erdos142Lean.KelleyMeka.sum_log_inv_ge_of_sum_le (Finset.univ : Finset (Fin d))
    (fun i => S i i) (fun i _ => hS i) hdτ htr
  rw [Finset.card_univ, Fintype.card_fin] at this
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [show (d : ℝ) / (d * τ) = 1 / τ by field_simp] at this
  exact this

/-- **Dyadic pigeonhole.** -/
theorem exists_shell_mass_ge {J : ℕ} (hJ : 0 < J) (m : ℕ → ℝ) {M : ℝ}
    (hsum : M ≤ ∑ j ∈ range J, m j) : ∃ j < J, M / J ≤ m j := by
  by_contra h
  push Not at h
  have hlt : ∑ j ∈ range J, m j < ∑ j ∈ range J, M / J :=
    Finset.sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hJ.ne')
      (fun j hj => h j (mem_range.mp hj))
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at hlt
  have hJ' : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  rw [mul_div_cancel₀ _ hJ'] at hlt
  linarith

end Erdos142Lean.CapSet.BigJump
