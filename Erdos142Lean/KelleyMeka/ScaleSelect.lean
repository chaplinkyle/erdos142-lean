/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.SiftEnergy

/-!
# Maximal-scale selection for scale mixtures, and averaged semigroup annihilation
(`BIGJUMP_GENERAL.md` §97)

Scales are indexed by `u : ℕ` (scale `s₀ + u·b`); `D u` is the density of `A` on the exponential
(geometric) scale mixture of theta windows starting at `u`, with ratio `r = e^{-b/δ}`.

* `geom_restart`: the exact restart identity `r·Σ_{u<n} α(u+1)rᵘ = Σ_{u≤n} α(u)rᵘ − α(0)`.
* `iter_step_ge`: if `r·D(u+1) ≤ D u` for all `u` (true for every geometric mixture with `α ≥ 0`)
  then `rʲ·D(u+j) ≤ D u`.
* `max_scale_marginal`: if `m` maximises `D·w` on `[0, n]`, then for `j ≤ k ≤ m` the shifted
  marginals of the mixture started at `m − k` satisfy
  `r^{k−j}·(w(m−k)/w(m))·D(m−k) ≤ D(m−k+j)`. This bound is dimension-free.
* `potential_count`: a potential that starts at `x₀ > 0`, stays `≤ 1` and gains a factor `1+η` per
  step gives `(1+η)ⁿ·x₀ ≤ 1`.
* `shift_tv_antitone`: for an antitone weight, `Σ_{u<n} |π(u+1) − π(u)| = π(0) − π(n)`. This is the
  dimension-free total variation of a mixture shift (`μ_π ∗ θ_b = μ_{π(·−b)}`).
* `semigroup_annihilate`: if `e^{−sq} ≥ κ` then `1 − e^{−s'q} ≤ (s'/s)·log(1/κ)`. This is the
  averaged annihilation of a frame-near frequency by a theta window, with no dimension factor.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

theorem geom_restart (α : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    r * ∑ u ∈ Finset.range n, α (u + 1) * r ^ u =
      ∑ u ∈ Finset.range (n + 1), α u * r ^ u - α 0 := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun u _ => by ring

theorem iter_step_ge (D : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r) (hD : ∀ u, r * D (u + 1) ≤ D u)
    (u j : ℕ) : r ^ j * D (u + j) ≤ D u := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    calc r ^ (j + 1) * D (u + (j + 1)) = r ^ j * (r * D ((u + j) + 1)) := by
          rw [pow_succ, show u + (j + 1) = u + j + 1 by omega]; ring
      _ ≤ r ^ j * D (u + j) := mul_le_mul_of_nonneg_left (hD _) (pow_nonneg hr _)
      _ ≤ D u := ih u

theorem max_scale_marginal (D w : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hD : ∀ u, r * D (u + 1) ≤ D u) (hw : ∀ u, 0 < w u) (n m : ℕ) (hmn : m ≤ n)
    (hmax : ∀ u ≤ n, D u * w u ≤ D m * w m) (k j : ℕ) (hk : k ≤ m) (hj : j ≤ k) :
    r ^ (k - j) * (w (m - k) / w m) * D (m - k) ≤ D (m - k + j) := by
  have h1 : r ^ (k - j) * D m ≤ D (m - k + j) := by
    have := iter_step_ge D r hr hD (m - k + j) (k - j)
    rwa [show m - k + j + (k - j) = m by omega] at this
  have h2 : (w (m - k) / w m) * D (m - k) ≤ D m := by
    have hm := hmax (m - k) (by omega)
    rw [div_mul_eq_mul_div, div_le_iff₀ (hw m)]
    linarith
  calc r ^ (k - j) * (w (m - k) / w m) * D (m - k)
      = r ^ (k - j) * ((w (m - k) / w m) * D (m - k)) := by ring
    _ ≤ r ^ (k - j) * D m := mul_le_mul_of_nonneg_left h2 (pow_nonneg hr _)
    _ ≤ D (m - k + j) := h1

theorem potential_count (x : ℕ → ℝ) (η : ℝ) (hη : 0 ≤ η) (n : ℕ)
    (hstep : ∀ i < n, (1 + η) * x i ≤ x (i + 1)) (htop : x n ≤ 1) :
    (1 + η) ^ n * x 0 ≤ 1 := by
  have key : ∀ i ≤ n, (1 + η) ^ i * x 0 ≤ x i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      calc (1 + η) ^ (i + 1) * x 0 = (1 + η) * ((1 + η) ^ i * x 0) := by ring
        _ ≤ (1 + η) * x i := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
        _ ≤ x (i + 1) := hstep i (by omega)
  exact (key n le_rfl).trans htop

theorem shift_tv_antitone (π : ℕ → ℝ) (hπ : Antitone π) (n : ℕ) :
    ∑ u ∈ Finset.range n, |π (u + 1) - π u| = π 0 - π n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, abs_of_nonpos (by linarith [hπ (Nat.le_succ n)])]
    ring

theorem semigroup_annihilate (q s s' κ : ℝ) (hs : 0 < s) (hs' : 0 ≤ s')
    (hκ : 0 < κ) (hk : κ ≤ Real.exp (-(s * q))) :
    1 - Real.exp (-(s' * q)) ≤ s' / s * Real.log (1 / κ) := by
  have hlog : s * q ≤ Real.log (1 / κ) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hκ hk
    rw [Real.log_exp] at this
    linarith
  have h1 : 1 - Real.exp (-(s' * q)) ≤ s' * q := by
    linarith [Real.add_one_le_exp (-(s' * q))]
  calc 1 - Real.exp (-(s' * q)) ≤ s' * q := h1
    _ = s' / s * (s * q) := by field_simp
    _ ≤ s' / s * Real.log (1 / κ) :=
        mul_le_mul_of_nonneg_left hlog (div_nonneg hs' hs.le)

end Erdos142Lean.KelleyMeka
