/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Covariant (Mehler) moves at the level of measures (`docs/BIGJUMP_GENERAL.md` §18, round 22)

On a finite abelian group, a coupling of the ambient `τ ∗ σ` with itself by a *shared centre*
`t ~ τ` and independent offsets `a, a' ~ σ` is the measure-level form of a Mehler move. For
Gaussians every self-coupling with correlation `r` arises this way (`Var t = r`), so no contraction
of `ℤ/N` is needed.

* `sum_conv_mul_eq`, `piece_mean_mul_add_cov`: the pairing against `τ ∗ σ` is the `τ`-average of
  piece pairings, and each piece pairing is (mean × mean) + within-piece covariance.
* `exists_piece_mean_ge`, `exists_piece_increment`: **reduction.** If `φ` gains `(1 + 2ε)` against
  `ψ ≥ 0` on the ambient and the within-piece covariance is at most `ε` of the baseline, then `φ`
  gains `(1 + ε)` on a single piece `t + σ`. With `σ` a Gaussian of relative width `s`, this is a
  step with constant shrink `s`.
* `PieceSupply`, `PieceSupply.exists_increment`: the reduction packaged as an interface.
* `mehler_exponent_symm`: for `s² + x² = 1`, `x²|v|² + |v' − s v|² = |v|² + |v'|² − 2s⟨v, v'⟩`,
  symmetric in `v, v'`. This is why the discrete Gaussian kernel `v ↦ D_{Λ, x, s v}` on a lifted
  lattice is reversible for `D_{Λ,1}` up to its normalising theta factor.
* `sq_sub_le_of_shell`: **counting barrier for any centre.** If `x + z = 2y`, `|x − c|²` and
  `|z − c|²` are `≤ R + δ` and `|y − c|² ≥ R − δ`, then `|z − x|² ≤ 8δ`. Re-centring the ambient
  does not move this barrier.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Pairing against `τ ∗ σ` is the `τ`-average of the pairings on the pieces `t + σ`. -/
theorem sum_conv_mul_eq (τ σ f : G → ℝ) :
    ∑ z, (∑ t, τ t * σ (z - t)) * f z = ∑ t, τ t * ∑ a, σ a * f (t + a) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight t) (fun i => σ (i - t) * f i)
    (fun a => σ a * f (t + a)) (fun z => by simp)

/-- On one piece with `∑ σ = 1`: pairing = product of means + covariance. -/
theorem piece_mean_mul_add_cov (σ φ ψ : G → ℝ) (hσ : ∑ a, σ a = 1) (t : G) :
    ∑ a, σ a * (φ (t + a) * ψ (t + a)) =
      (∑ a, σ a * φ (t + a)) * (∑ a, σ a * ψ (t + a)) +
        ∑ a, σ a * ((φ (t + a) - ∑ b, σ b * φ (t + b)) *
          (ψ (t + a) - ∑ b, σ b * ψ (t + b))) := by
  set mφ := ∑ b, σ b * φ (t + b)
  set mψ := ∑ b, σ b * ψ (t + b)
  have e : ∀ a, σ a * ((φ (t + a) - mφ) * (ψ (t + a) - mψ)) =
      σ a * (φ (t + a) * ψ (t + a)) - mψ * (σ a * φ (t + a)) - mφ * (σ a * ψ (t + a)) +
        mφ * mψ * σ a := fun a => by ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hσ]
  ring

end Group

/-- If `∑ τ mφ mψ ≥ (1+ε) M ∑ τ mψ` with `τ, mψ ≥ 0` and `∑ τ mψ > 0`, some `t` with
`τ t > 0` has `mφ t ≥ (1+ε) M`. -/
theorem exists_piece_mean_ge {ι : Type*} (s : Finset ι) (τ mφ mψ : ι → ℝ) {c : ℝ}
    (hτ : ∀ t ∈ s, 0 ≤ τ t) (hψ : ∀ t ∈ s, 0 ≤ mψ t) (hpos : 0 < ∑ t ∈ s, τ t * mψ t)
    (h : c * ∑ t ∈ s, τ t * mψ t ≤ ∑ t ∈ s, τ t * (mφ t * mψ t)) :
    ∃ t ∈ s, 0 < τ t ∧ c ≤ mφ t := by
  by_contra hcon
  push Not at hcon
  have hle : ∀ t ∈ s, τ t * (mφ t * mψ t) ≤ c * (τ t * mψ t) := by
    intro t ht
    rcases (hτ t ht).lt_or_eq with hτp | hτ0
    · have := (hcon t ht hτp).le
      have h0 : 0 ≤ τ t * mψ t := mul_nonneg (hτ t ht) (hψ t ht)
      nlinarith
    · rw [← hτ0]; simp
  have hstrict : ∃ t ∈ s, τ t * (mφ t * mψ t) < c * (τ t * mψ t) := by
    by_contra hno
    push Not at hno
    have : ∑ t ∈ s, τ t * mψ t ≤ 0 := by
      refine Finset.sum_nonpos fun t ht => ?_
      have h1 := hno t ht
      have h2 := hle t ht
      rcases (hτ t ht).lt_or_eq with hτp | hτ0
      · have hlt := hcon t ht hτp
        by_contra hpos'
        push Not at hpos'
        have : τ t * (mφ t * mψ t) < c * (τ t * mψ t) := by nlinarith
        linarith
      · rw [← hτ0]; simp
    linarith
  have := Finset.sum_lt_sum hle hstrict
  rw [← Finset.mul_sum] at this
  linarith

/-- **Measure-level Mehler reduction.** With `∑ σ = 1`, `ψ ≥ 0`, `τ ≥ 0`: if `φ` gains
`(1 + 2ε)M` against `ψ` on the ambient `τ ∗ σ`, and the `τ`-averaged within-piece covariance is
`≤ ε M` times the baseline `∑ τ ⟨ψ⟩_t`, then some piece `t + σ` has `⟨φ⟩_t ≥ (1 + ε) M`. -/
theorem exists_piece_increment {G : Type*} [AddCommGroup G] [Fintype G] (τ σ φ ψ : G → ℝ)
    {ε M : ℝ} (hσ : ∑ a, σ a = 1) (hσ0 : ∀ a, 0 ≤ σ a) (hτ : ∀ t, 0 ≤ τ t) (hψ : ∀ z, 0 ≤ ψ z)
    (hbase : 0 < ∑ t, τ t * ∑ a, σ a * ψ (t + a))
    (hgain : (1 + 2 * ε) * M * ∑ t, τ t * ∑ a, σ a * ψ (t + a) ≤
      ∑ z, (∑ t, τ t * σ (z - t)) * (φ z * ψ z))
    (hcov : ∑ t, τ t * ∑ a, σ a * ((φ (t + a) - ∑ b, σ b * φ (t + b)) *
        (ψ (t + a) - ∑ b, σ b * ψ (t + b))) ≤ ε * M * ∑ t, τ t * ∑ a, σ a * ψ (t + a)) :
    ∃ t, 0 < τ t ∧ (1 + ε) * M ≤ ∑ a, σ a * φ (t + a) := by
  rw [sum_conv_mul_eq τ σ (fun z => φ z * ψ z)] at hgain
  simp_rw [piece_mean_mul_add_cov σ φ ψ hσ, mul_add, Finset.sum_add_distrib] at hgain
  obtain ⟨t, -, ht, hge⟩ := exists_piece_mean_ge univ τ (fun t => ∑ a, σ a * φ (t + a))
    (fun t => ∑ a, σ a * ψ (t + a)) (c := (1 + ε) * M) (fun t _ => hτ t)
    (fun t _ => Finset.sum_nonneg fun a _ => mul_nonneg (hσ0 a) (hψ _)) hbase (by linarith)
  exact ⟨t, ht, hge⟩

/-- **Piece supply** (the measure-level form of missing lemma 2, offered as the interface for
§17): the `τ`-averaged within-piece covariance of `φ` and `ψ` is at most `ε M` times the
baseline. -/
structure PieceSupply {G : Type*} [AddCommGroup G] [Fintype G] (τ σ φ ψ : G → ℝ) (ε M : ℝ) :
    Prop where
  cov : ∑ t, τ t * ∑ a, σ a * ((φ (t + a) - ∑ b, σ b * φ (t + b)) *
      (ψ (t + a) - ∑ b, σ b * ψ (t + b))) ≤ ε * M * ∑ t, τ t * ∑ a, σ a * ψ (t + a)

/-- A piece supply turns an ambient gain `(1 + 2ε)M` into a gain `(1 + ε)M` on one piece. -/
theorem PieceSupply.exists_increment {G : Type*} [AddCommGroup G] [Fintype G]
    {τ σ φ ψ : G → ℝ} {ε M : ℝ} (h : PieceSupply τ σ φ ψ ε M) (hσ : ∑ a, σ a = 1)
    (hσ0 : ∀ a, 0 ≤ σ a) (hτ : ∀ t, 0 ≤ τ t) (hψ : ∀ z, 0 ≤ ψ z)
    (hbase : 0 < ∑ t, τ t * ∑ a, σ a * ψ (t + a))
    (hgain : (1 + 2 * ε) * M * ∑ t, τ t * ∑ a, σ a * ψ (t + a) ≤
      ∑ z, (∑ t, τ t * σ (z - t)) * (φ z * ψ z)) :
    ∃ t, 0 < τ t ∧ (1 + ε) * M ≤ ∑ a, σ a * φ (t + a) :=
  exists_piece_increment τ σ φ ψ hσ hσ0 hτ hψ hbase hgain h.cov

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Discrete Mehler symmetry.** For `s² + x² = 1`,
`x²‖v‖² + ‖v' − s v‖² = ‖v‖² + ‖v'‖² − 2s⟪v, v'⟫`, which is symmetric in `v, v'`. -/
theorem mehler_exponent_symm (v v' : E) {s x : ℝ} (h : s ^ 2 + x ^ 2 = 1) :
    x ^ 2 * ‖v‖ ^ 2 + ‖v' - s • v‖ ^ 2 = ‖v‖ ^ 2 + ‖v'‖ ^ 2 - 2 * s * inner ℝ v v' := by
  rw [@norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have : x ^ 2 = 1 - s ^ 2 := by linarith
  rw [this]; ring

/-- **Counting barrier, any centre.** If `x + z = 2y`, `‖x − c‖², ‖z − c‖² ≤ R + δ` and
`‖y − c‖² ≥ R − δ`, then `‖z − x‖² ≤ 8δ`. -/
theorem sq_sub_le_of_shell (x y z c : E) {R δ : ℝ} (hap : x + z = (2 : ℝ) • y)
    (hx : ‖x - c‖ ^ 2 ≤ R + δ) (hz : ‖z - c‖ ^ 2 ≤ R + δ) (hy : R - δ ≤ ‖y - c‖ ^ 2) :
    ‖z - x‖ ^ 2 ≤ 8 * δ := by
  have hpar := parallelogram_law_with_norm ℝ (x - c) (z - c)
  have h1 : x - c + (z - c) = (2 : ℝ) • (y - c) := by
    rw [smul_sub, ← hap]; module
  have h2 : x - c - (z - c) = x - z := by abel
  rw [h1, h2, norm_smul, mul_pow, Real.norm_two] at hpar
  have h3 : ‖x - z‖ = ‖z - x‖ := norm_sub_rev x z
  rw [h3] at hpar
  nlinarith

end Inner

end Erdos142Lean.CapSet.BigJump
