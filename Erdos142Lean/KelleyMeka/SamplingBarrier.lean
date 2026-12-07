/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.LocalHKL

/-!
# Per-shift barrier for local HKL sampling; mixture certificate (`BIGJUMP_GENERAL.md` §81)

* `sum_sq_sqrt_shift_eq`: `∑ (√π(x−t) − √π(x))² = 2 − 2·BC(π, τₜπ)` for a probability `π`.
* `affinity_le_of_le`: if `π ≤ R ν` then `BC(π, τₜπ) ≤ R · BC(ν, τₜν)`.
* `le_exp_mul_of_tilt`: a Lee tilt `π = ν eʰ / Z` with `0 ≤ h ≤ λ` satisfies `π ≤ e^λ ν`.
* `per_shift_forces_window_affinity`: so any shift certified in HKL's Lemma 9 sense,
  `‖τₜ√π − √π‖₂ ≤ η`, has `1 − η²/2 ≤ e^λ · BC(ν, τₜν)`. On a `d`-dimensional window the
  certified shifts therefore lie in the ball where the window's own per-shift affinity is
  `≥ e^{−λ}/2`, whatever the sampling design: for a Gaussian window `|t|² ≤ 8(λ + log 2)`.
* `tv_mixture_le`: for mixtures `∑ᵤ ρ(u) Kᵤ` of probability kernels, total variation is at most
  the total variation of the mixing weights (data processing). With `τ∗Kᵤ = K_{u+r²}` this is
  the dimension-free convolution certificate for scale mixtures.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Shift

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem sum_sub_shift_eq (f : G → ℝ) (t : G) : ∑ x, f (x - t) = ∑ x, f x :=
  Fintype.sum_equiv (Equiv.subRight t) _ _ (fun _ => rfl)

theorem sum_sq_sqrt_shift_eq (π : G → ℝ) (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (t : G) :
    ∑ x, (Real.sqrt (π (x - t)) - Real.sqrt (π x)) ^ 2 =
      2 - 2 * ∑ x, Real.sqrt (π (x - t)) * Real.sqrt (π x) := by
  have e : ∀ x, (Real.sqrt (π (x - t)) - Real.sqrt (π x)) ^ 2 =
      π (x - t) + π x - 2 * (Real.sqrt (π (x - t)) * Real.sqrt (π x)) := fun x => by
    rw [sub_sq, Real.sq_sqrt (hπ _), Real.sq_sqrt (hπ _)]; ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_sub_shift_eq π t, hπ1]
  ring

theorem affinity_le_of_le (π ν : G → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hle : ∀ x, π x ≤ R * ν x) (t : G) :
    ∑ x, Real.sqrt (π (x - t)) * Real.sqrt (π x) ≤
      R * ∑ x, Real.sqrt (ν (x - t)) * Real.sqrt (ν x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : Real.sqrt (π (x - t)) ≤ Real.sqrt R * Real.sqrt (ν (x - t)) := by
    rw [← Real.sqrt_mul hR]; exact Real.sqrt_le_sqrt (hle _)
  have h2 : Real.sqrt (π x) ≤ Real.sqrt R * Real.sqrt (ν x) := by
    rw [← Real.sqrt_mul hR]; exact Real.sqrt_le_sqrt (hle _)
  calc Real.sqrt (π (x - t)) * Real.sqrt (π x)
      ≤ (Real.sqrt R * Real.sqrt (ν (x - t))) * (Real.sqrt R * Real.sqrt (ν x)) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    _ = R * (Real.sqrt (ν (x - t)) * Real.sqrt (ν x)) := by
        rw [show (Real.sqrt R * Real.sqrt (ν (x - t))) * (Real.sqrt R * Real.sqrt (ν x)) =
          (Real.sqrt R * Real.sqrt R) * (Real.sqrt (ν (x - t)) * Real.sqrt (ν x)) by ring,
          Real.mul_self_sqrt hR]

omit [AddCommGroup G] in
theorem le_exp_mul_of_tilt (ν h π : G → ℝ) (Z lam : ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x = 1) (hh0 : ∀ x, 0 ≤ h x) (hhl : ∀ x, h x ≤ lam)
    (hZ : Z = ∑ x, ν x * Real.exp (h x)) (hπ : ∀ x, π x = ν x * Real.exp (h x) / Z) (x : G) :
    π x ≤ Real.exp lam * ν x := by
  have hZ1 : 1 ≤ Z := by
    rw [hZ, ← hν1]
    refine Finset.sum_le_sum fun y _ => ?_
    exact le_mul_of_one_le_right (hν y) (Real.one_le_exp (hh0 y))
  rw [hπ, div_le_iff₀ (by linarith)]
  calc ν x * Real.exp (h x) ≤ ν x * Real.exp lam :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hhl x)) (hν x)
    _ = Real.exp lam * ν x * 1 := by ring
    _ ≤ Real.exp lam * ν x * Z :=
        mul_le_mul_of_nonneg_left hZ1 (mul_nonneg (Real.exp_pos _).le (hν x))

theorem per_shift_forces_window_affinity (π ν : G → ℝ) (R η : ℝ) (hR : 0 ≤ R)
    (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1) (hle : ∀ x, π x ≤ R * ν x) (t : G)
    (hcert : ∑ x, (Real.sqrt (π (x - t)) - Real.sqrt (π x)) ^ 2 ≤ η ^ 2) :
    1 - η ^ 2 / 2 ≤ R * ∑ x, Real.sqrt (ν (x - t)) * Real.sqrt (ν x) := by
  rw [sum_sq_sqrt_shift_eq π hπ hπ1 t] at hcert
  have := affinity_le_of_le π ν R hR hle t
  linarith

end Shift

section Mixture

variable {U Y : Type*} [Fintype U] [Fintype Y]

theorem tv_mixture_le (ρ ρ' : U → ℝ) (K : U → Y → ℝ) (hK : ∀ u y, 0 ≤ K u y)
    (hK1 : ∀ u, ∑ y, K u y = 1) :
    ∑ y, |∑ u, ρ' u * K u y - ∑ u, ρ u * K u y| ≤ ∑ u, |ρ' u - ρ u| := by
  calc ∑ y, |∑ u, ρ' u * K u y - ∑ u, ρ u * K u y|
      = ∑ y, |∑ u, (ρ' u - ρ u) * K u y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_sub_distrib]
        simp only [sub_mul]
    _ ≤ ∑ y, ∑ u, |ρ' u - ρ u| * K u y :=
        Finset.sum_le_sum fun y _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun u _ => by rw [abs_mul, abs_of_nonneg (hK u y)]))
    _ = ∑ u, |ρ' u - ρ u| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_sum, hK1, mul_one]

end Mixture

end Erdos142Lean.KelleyMeka
