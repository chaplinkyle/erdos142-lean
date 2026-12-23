/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.GiantLedger

/-!
# Parallelogram-law obstruction for quadratic shells, soft tilts, and iterated rank-0 slabs

Formalizes the three Round-71 results (`docs/BIGJUMP_GENERAL.md` §131):
1. **Hard quadratic shell obstruction** (`parallelogram_sq_sum`, `hard_shell_step_le`,
   `hard_shell_no_3ap_of_step_gt`): any 3AP `(u, (u+w)/2, w)` inside `[R², R² + Δ]` satisfies
   `‖u - w‖₂² ≤ 4 Δ`, so thin hard shells destroy large-step 3APs (Behrend's obstruction).
2. **Soft quadratic tilt 3AP distortion** (`soft_tilt_3ap_ratio`,
   `soft_tilt_3ap_distortion_ge`): for `w_t(v) = exp(-(t/2) ‖v‖₂²)`, every 3AP obeys
   `w_t(u) w_t(w) = w_t(y)² · exp(-(t/4) ‖u - w‖₂²)`, so outward tilts `t < 0` with `|t| ≫ 1/d`
   distort typical 3APs (`‖u - w‖₂² = Θ(d)`) by `exp(Θ(d))`.
3. **Iterated rank-0 slab volume bound** (`iter_rank0_volume_le`): `t` sequential rank-0 steps
   of volume loss `≤ C` and gain `≥ 1 + κ` (`κ ≥ c / d`) pay total log-volume
   `≤ (2 log C / c) · d · log(∏ g_j)`.
-/

namespace Erdos142Lean.KelleyMeka.QuadTilt

open Finset

/-- Coordinatewise parallelogram identity summed over a finite index set `s`. -/
theorem parallelogram_sq_sum {ι : Type*} (s : Finset ι) (u w : ι → ℝ) :
    (∑ i ∈ s, (u i) ^ 2) + (∑ i ∈ s, (w i) ^ 2) =
      2 * (∑ i ∈ s, ((u i + w i) / 2) ^ 2) + 2 * (∑ i ∈ s, ((u i - w i) / 2) ^ 2) := by
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Hard quadratic shell 3AP obstruction: if `u, w, (u+w)/2` all lie in the shell
    `R2 ≤ ‖·‖₂² ≤ R2 + Δ`, then `‖u - w‖₂² ≤ 4 Δ`. -/
theorem hard_shell_step_le {ι : Type*} (s : Finset ι) (u w : ι → ℝ) {R2 Δ : ℝ}
    (hu : ∑ i ∈ s, (u i) ^ 2 ≤ R2 + Δ)
    (hw : ∑ i ∈ s, (w i) ^ 2 ≤ R2 + Δ)
    (hy : R2 ≤ ∑ i ∈ s, ((u i + w i) / 2) ^ 2) :
    ∑ i ∈ s, (u i - w i) ^ 2 ≤ 4 * Δ := by
  have hpar := parallelogram_sq_sum s u w
  have hhalf : 2 * (∑ i ∈ s, ((u i - w i) / 2) ^ 2) = (1 / 2) * ∑ i ∈ s, (u i - w i) ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  linarith

/-- No 3AP of step `‖u - w‖₂² > 4 Δ` can lie inside a hard quadratic shell of thickness `Δ`. -/
theorem hard_shell_no_3ap_of_step_gt {ι : Type*} (s : Finset ι) (u w : ι → ℝ) {R2 Δ : ℝ}
    (hu : ∑ i ∈ s, (u i) ^ 2 ≤ R2 + Δ)
    (hw : ∑ i ∈ s, (w i) ^ 2 ≤ R2 + Δ)
    (hy : R2 ≤ ∑ i ∈ s, ((u i + w i) / 2) ^ 2)
    (hstep : 4 * Δ < ∑ i ∈ s, (u i - w i) ^ 2) : False :=
  not_le.mpr hstep (hard_shell_step_le s u w hu hw hy)

/-- Soft quadratic tilt weight `w_t(v) = exp(-(t / 2) * ∑_{i ∈ s} v_i²)`. -/
noncomputable def quadTilt {ι : Type*} (s : Finset ι) (t : ℝ) (v : ι → ℝ) : ℝ :=
  Real.exp (-(t / 2) * ∑ i ∈ s, (v i) ^ 2)

/-- Exact 3AP weight identity for soft quadratic tilts:
    `w_t(u) * w_t(w) = w_t((u+w)/2)² * exp(-(t/4) * ‖u - w‖₂²)`. -/
theorem soft_tilt_3ap_ratio {ι : Type*} (s : Finset ι) (t : ℝ) (u w : ι → ℝ) :
    quadTilt s t u * quadTilt s t w =
      (quadTilt s t (fun i => (u i + w i) / 2)) ^ 2 *
        Real.exp (-(t / 4) * ∑ i ∈ s, (u i - w i) ^ 2) := by
  unfold quadTilt
  rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hpar := parallelogram_sq_sum s u w
  have hhalf : 2 * (∑ i ∈ s, ((u i - w i) / 2) ^ 2) = (1 / 2) * ∑ i ∈ s, (u i - w i) ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  have hsum : (∑ i ∈ s, (u i) ^ 2) + (∑ i ∈ s, (w i) ^ 2) =
      2 * (∑ i ∈ s, ((u i + w i) / 2) ^ 2) + (1 / 2) * ∑ i ∈ s, (u i - w i) ^ 2 := by linarith
  calc -(t / 2) * (∑ i ∈ s, (u i) ^ 2) + -(t / 2) * (∑ i ∈ s, (w i) ^ 2)
      = -(t / 2) * ((∑ i ∈ s, (u i) ^ 2) + (∑ i ∈ s, (w i) ^ 2)) := by ring
    _ = -(t / 2) * (2 * (∑ i ∈ s, ((u i + w i) / 2) ^ 2) +
          (1 / 2) * ∑ i ∈ s, (u i - w i) ^ 2) := by rw [hsum]
    _ = -(t / 2) * (∑ i ∈ s, ((u i + w i) / 2) ^ 2) +
          -(t / 2) * (∑ i ∈ s, ((u i + w i) / 2) ^ 2) +
          -(t / 4) * ∑ i ∈ s, (u i - w i) ^ 2 := by ring

/-- Outward soft quadratic tilt (`t ≤ 0`) distortion lower bound on any 3AP with
    `D ≤ ‖u - w‖₂²`: `exp((-t)/4 * D) ≤ w_t(u) * w_t(w) / w_t((u+w)/2)²`. -/
theorem soft_tilt_3ap_distortion_ge {ι : Type*} (s : Finset ι) {t D : ℝ} (u w : ι → ℝ)
    (ht : t ≤ 0) (hD : D ≤ ∑ i ∈ s, (u i - w i) ^ 2) :
    Real.exp ((-t) / 4 * D) ≤
      quadTilt s t u * quadTilt s t w /
        (quadTilt s t (fun i => (u i + w i) / 2)) ^ 2 := by
  have hpos : 0 < (quadTilt s t (fun i => (u i + w i) / 2)) ^ 2 :=
    sq_pos_of_pos (Real.exp_pos _)
  rw [soft_tilt_3ap_ratio, mul_div_cancel_left₀ _ (ne_of_gt hpos)]
  apply Real.exp_le_exp.mpr
  have hnt : 0 ≤ (-t) / 4 := by linarith
  have hmul : (-t) / 4 * D ≤ (-t) / 4 * ∑ i ∈ s, (u i - w i) ^ 2 :=
    mul_le_mul_of_nonneg_left hD hnt
  linarith

/-- Iterated rank-0 slab volume bound: `m` sequential rank-0 steps with gain `g_j ≥ 1 + κ`
    (`0 < κ ≤ 1`, `c / d ≤ κ`) and volume loss `≤ C` (`1 ≤ C`) pay total log-volume
    `m * log C ≤ (2 * log C / c) * d * log (∏ g_j)`. -/
theorem iter_rank0_volume_le {m : ℕ} {g : ℕ → ℝ} {C κ c d : ℝ}
    (hC : 1 ≤ C) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hc : 0 < c) (hd : 0 < d)
    (hcd : c / d ≤ κ) (hg : ∀ j ∈ range m, 1 + κ ≤ g j) :
    (m : ℝ) * Real.log C ≤
      (2 * Real.log C / c) * d * Real.log (∏ j ∈ range m, g j) := by
  have hgpos : ∀ j ∈ range m, 0 < g j := fun j hj => by linarith [hg j hj]
  have hlogprod : Real.log (∏ j ∈ range m, g j) = ∑ j ∈ range m, Real.log (g j) :=
    Real.log_prod fun j hj => ne_of_gt (hgpos j hj)
  have hhalf : κ / 2 ≤ Real.log (1 + κ) :=
    Erdos142Lean.KelleyMeka.LevelLedger.half_le_log_one_add (le_of_lt hκ) hκ1
  have hsum : (m : ℝ) * (κ / 2) ≤ ∑ j ∈ range m, Real.log (g j) := by
    calc (m : ℝ) * (κ / 2)
        = ∑ _j ∈ range m, (κ / 2) := by simp
      _ ≤ ∑ j ∈ range m, Real.log (g j) := by
          refine sum_le_sum fun j hj => ?_
          exact le_trans hhalf (Real.log_le_log (by linarith) (hg j hj))
  have hprice := Erdos142Lean.KelleyMeka.GiantLedger.rank0_slab_pricing hC hc hd hcd
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hstep1 : (m : ℝ) * Real.log C ≤ (2 * Real.log C / κ) * ∑ j ∈ range m, Real.log (g j) := by
    have h1 : (2 * Real.log C / κ) * ((m : ℝ) * (κ / 2)) = (m : ℝ) * Real.log C := by
      field_simp [ne_of_gt hκ]
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hsum (div_nonneg (by linarith) (le_of_lt hκ))
  have hsum_nn : 0 ≤ ∑ j ∈ range m, Real.log (g j) :=
    le_trans (mul_nonneg (Nat.cast_nonneg m) (by linarith)) hsum
  rw [hlogprod]
  exact le_trans hstep1 (mul_le_mul_of_nonneg_right hprice hsum_nn)

end Erdos142Lean.KelleyMeka.QuadTilt
