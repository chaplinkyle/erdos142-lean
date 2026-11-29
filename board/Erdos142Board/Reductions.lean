/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Board.Target

/-!
# Erdős 142 — reductions between the variants

Small, sorry-free reductions recording what each variant of `Erdos142.erdos_142` needs.

* `Erdos142Board.lower_of_le`: `variants.lower` at `k` implies it at every `2 ≤ k' ≤ k`.
* `Erdos142Board.isLittleO_div_log_of_isBigO_rpow`: any bound `r k N = O(N / (log N)^(1+c))`
  with `c > 0` gives the `variants.lower` statement `r k N = o(N / log N)`. For `k = 3` this is
  exactly the shape of the Kelley–Meka bound `N exp(-c (log N)^(1/12))` (and of every bound
  `N / (log N)^(1+c)`), which is what the Kelley–Meka modules in `Erdos142Lean` are building
  towards.
-/

namespace Erdos142Board

open Asymptotics Filter

/-- **Downward reduction in `k`.** If `r k N = o(N / log N)` then `r k' N = o(N / log N)` for
every `2 ≤ k' ≤ k`, since `r` is monotone in `k` on `k ≥ 2`. -/
theorem lower_of_le {k k' : ℕ} (hk' : 2 ≤ k') (hkk : k' ≤ k)
    (h : (fun N => (Erdos142.r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)) :
    (fun N => (Erdos142.r k' N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  refine IsBigO.trans_isLittleO ?_ h
  refine IsBigO.of_bound 1 (Eventually.of_forall fun N => ?_)
  simp only [Real.norm_natCast, one_mul]
  exact_mod_cast maxCard_mono_k hk' hkk N

/-- `N / (log N)^(1+c) = o(N / log N)` for `c > 0`. -/
lemma isLittleO_div_rpow_div_log {c : ℝ} (hc : 0 < c) :
    (fun N : ℕ => (N : ℝ) / (N : ℝ).log ^ (1 + c)) =o[atTop]
      (fun N : ℕ => (N : ℝ) / (N : ℝ).log) := by
  have hlog : Tendsto (fun N : ℕ => (N : ℝ).log) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun N : ℕ => (N : ℝ).log ^ (-c)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hc).comp hlog
  have hlo : (fun N : ℕ => (N : ℝ) / (N : ℝ).log * (N : ℝ).log ^ (-c)) =o[atTop]
      (fun N : ℕ => (N : ℝ) / (N : ℝ).log * 1) :=
    (isBigO_refl _ _).mul_isLittleO (isLittleO_one_iff ℝ |>.mpr h0)
  simp only [mul_one] at hlo
  refine hlo.congr' ?_ EventuallyEq.rfl
  filter_upwards [hlog.eventually_gt_atTop 0] with N hN
  rw [Real.rpow_add hN, Real.rpow_one, Real.rpow_neg hN.le]
  field_simp

/-- **What `variants.lower` needs.** A bound `r k N = O(N / (log N)^(1+c))` for some `c > 0`
implies `r k N = o(N / log N)`. -/
theorem isLittleO_div_log_of_isBigO_rpow {k : ℕ} {c : ℝ} (hc : 0 < c)
    (h : (fun N => (Erdos142.r k N : ℝ)) =O[atTop]
      (fun N : ℕ => (N : ℝ) / (N : ℝ).log ^ (1 + c))) :
    (fun N => (Erdos142.r k N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) :=
  h.trans_isLittleO (isLittleO_div_rpow_div_log hc)

end Erdos142Board
