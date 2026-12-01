/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.CovariantPeriods

/-!
# Within-piece covariance: kernel form, positivity, spectral tails (`docs/BIGJUMP_GENERAL.md` §21)

Pieces `t + σ` with centres `t` uniform on a finite abelian group `G`.

* `sum_piece_means_eq_kernel`: `Σ_t m_φ(t) m_ψ(t) = ⟨φ, K ψ⟩`, `K = σ ∗ σ̃`,
  `(K ψ)(z) = Σ_w (Σ_a σ a σ (a + w)) ψ (z + w)`.
* `sum_within_cov_eq_kernel`: **within-piece covariance = `⟨φ, (δ − σ ∗ σ̃) ψ⟩`.** On `ZMod N`
  this is `(1/N) Σ_ξ φ̂ ψ̂̄ (1 − |σ̂|²)`, the spectral mass where `σ̂` is not `≈ 1`.
* `sum_within_cov_self_nonneg`: positivity for `φ = ψ`.
* `abs_sum_within_cov_le`: weighted Cauchy–Schwarz, `|Cov| ≤ √(Var φ) √(Var ψ)` after averaging
  over the centres.
* `sum_spectral_tail_le`: **spectral tail with a `k`-fold power.** If `b ≤ η²` wherever `w > ν`,
  then `Σ a bᵏ w ≤ ν Σ a bᵏ + η^(2k) Σ a`. With `b = |μ̂|²` for a measure captured by a local
  Chang ball and `w = 1 − |σ̂|²` this bounds the within-piece covariance of `(μ ∘ μ)^{∗k}`.
* `PieceOrPaid`, `PieceOrPaid.exists_paid`: the final interface is a **dichotomy**: a piece supply,
  or a step `g M ≤ ⟨φ⟩` on a copy of shrink `c` with `λ ≤ c g` (paid with `C₀ = 1`). The piece
  branch is also paid with `C₀ = 1` once `λ ≤ s`.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

section Group

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Averaging a piece mean over uniform centres gives the plain sum (`Σ σ = 1`). -/
theorem sum_piece_mean_eq (σ f : G → ℝ) (hσ : ∑ a, σ a = 1) :
    ∑ t, ∑ a, σ a * f (t + a) = ∑ z, f z := by
  rw [Finset.sum_comm]
  have e : ∀ a, ∑ t, σ a * f (t + a) = σ a * ∑ z, f z := fun a => by
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
  simp_rw [e, ← Finset.sum_mul, hσ, one_mul]

/-- **Kernel form of the between-piece pairing.** -/
theorem sum_piece_means_eq_kernel (σ φ ψ : G → ℝ) :
    ∑ t, (∑ a, σ a * φ (t + a)) * (∑ b, σ b * ψ (t + b)) =
      ∑ z, φ z * ∑ w, (∑ a, σ a * σ (a + w)) * ψ (z + w) := by
  have lhs : ∑ t, (∑ a, σ a * φ (t + a)) * (∑ b, σ b * ψ (t + b)) =
      ∑ a, ∑ t, ∑ b, σ a * σ b * (φ (t + a) * ψ (t + b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have rhs : ∑ z, φ z * ∑ w, (∑ a, σ a * σ (a + w)) * ψ (z + w) =
      ∑ a, ∑ z, ∑ w, σ a * σ (a + w) * (φ z * ψ (z + w)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [lhs, rhs]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Fintype.sum_equiv (Equiv.addRight a) _ _ fun t => ?_)
  refine (Fintype.sum_equiv (Equiv.subRight a) _ _ fun b => ?_)
  simp only [Equiv.coe_addRight, Equiv.subRight_apply]
  rw [add_sub_cancel, show t + a + (b - a) = t + b by abel]

/-- **Within-piece covariance is `⟨φ, (δ − σ ∗ σ̃) ψ⟩`** (uniform centres). -/
theorem sum_within_cov_eq_kernel (σ φ ψ : G → ℝ) (hσ : ∑ a, σ a = 1) :
    ∑ t, ∑ a, σ a * ((φ (t + a) - ∑ b, σ b * φ (t + b)) *
        (ψ (t + a) - ∑ b, σ b * ψ (t + b))) =
      ∑ z, φ z * (ψ z - ∑ w, (∑ a, σ a * σ (a + w)) * ψ (z + w)) := by
  have h := fun t => piece_mean_mul_add_cov σ φ ψ hσ t
  have hs : ∑ t, ∑ a, σ a * (φ (t + a) * ψ (t + a)) = ∑ z, φ z * ψ z :=
    sum_piece_mean_eq σ (fun z => φ z * ψ z) hσ
  simp_rw [h, Finset.sum_add_distrib, sum_piece_means_eq_kernel] at hs
  have e : ∑ z, φ z * (ψ z - ∑ w, (∑ a, σ a * σ (a + w)) * ψ (z + w)) =
      ∑ z, φ z * ψ z - ∑ z, φ z * ∑ w, (∑ a, σ a * σ (a + w)) * ψ (z + w) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [e]
  linarith

/-- Positivity: the within-piece self-covariance is nonnegative, so `⟨φ, σ ∗ σ̃ φ⟩ ≤ ⟨φ, φ⟩`. -/
theorem sum_within_cov_self_nonneg (σ φ : G → ℝ) (hσ0 : ∀ a, 0 ≤ σ a) :
    0 ≤ ∑ t, ∑ a, σ a * ((φ (t + a) - ∑ b, σ b * φ (t + b)) *
        (φ (t + a) - ∑ b, σ b * φ (t + b))) :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (hσ0 a) (mul_self_nonneg _)

end Group

/-- Weighted Cauchy–Schwarz: `|Σ w u v| ≤ √(Σ w u²) √(Σ w v²)` for `w ≥ 0`. -/
theorem abs_sum_wmul_le {ι : Type*} (s : Finset ι) (w u v : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    |∑ i ∈ s, w i * (u i * v i)| ≤
      Real.sqrt (∑ i ∈ s, w i * u i ^ 2) * Real.sqrt (∑ i ∈ s, w i * v i ^ 2) := by
  have key := Real.sum_mul_le_sqrt_mul_sqrt s (fun i => Real.sqrt (w i) * |u i|)
    (fun i => Real.sqrt (w i) * |v i|)
  have e1 : ∀ i ∈ s, (Real.sqrt (w i) * |u i|) ^ 2 = w i * u i ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hw i hi), sq_abs]
  have e2 : ∀ i ∈ s, (Real.sqrt (w i) * |v i|) ^ 2 = w i * v i ^ 2 := fun i hi => by
    rw [mul_pow, Real.sq_sqrt (hw i hi), sq_abs]
  have e3 : ∀ i ∈ s, Real.sqrt (w i) * |u i| * (Real.sqrt (w i) * |v i|) =
      |w i * (u i * v i)| := fun i hi => by
    rw [abs_mul, abs_mul, abs_of_nonneg (hw i hi)]
    have := Real.mul_self_sqrt (hw i hi)
    calc Real.sqrt (w i) * |u i| * (Real.sqrt (w i) * |v i|)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * (|u i| * |v i|) := by ring
      _ = _ := by rw [this]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at key
  exact (Finset.abs_sum_le_sum_abs _ _).trans key

/-- **Averaged Cauchy–Schwarz for within-piece covariances.** If `|C t| ≤ √(V t) √(W t)` then
`|Σ τ C| ≤ √(Σ τ V) √(Σ τ W)`. -/
theorem abs_sum_within_cov_le {ι : Type*} (s : Finset ι) (τ C V W : ι → ℝ)
    (hτ : ∀ i ∈ s, 0 ≤ τ i) (hV : ∀ i ∈ s, 0 ≤ V i) (hW : ∀ i ∈ s, 0 ≤ W i)
    (hC : ∀ i ∈ s, |C i| ≤ Real.sqrt (V i) * Real.sqrt (W i)) :
    |∑ i ∈ s, τ i * C i| ≤ Real.sqrt (∑ i ∈ s, τ i * V i) * Real.sqrt (∑ i ∈ s, τ i * W i) := by
  have h1 : |∑ i ∈ s, τ i * C i| ≤
      ∑ i ∈ s, τ i * (Real.sqrt (V i) * Real.sqrt (W i)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_of_nonneg (hτ i hi)]
    exact mul_le_mul_of_nonneg_left (hC i hi) (hτ i hi)
  have h2 := abs_sum_wmul_le s τ (fun i => Real.sqrt (V i)) (fun i => Real.sqrt (W i)) hτ
  have eV : ∀ i ∈ s, τ i * Real.sqrt (V i) ^ 2 = τ i * V i := fun i hi => by
    rw [Real.sq_sqrt (hV i hi)]
  have eW : ∀ i ∈ s, τ i * Real.sqrt (W i) ^ 2 = τ i * W i := fun i hi => by
    rw [Real.sq_sqrt (hW i hi)]
  rw [Finset.sum_congr rfl eV, Finset.sum_congr rfl eW] at h2
  exact h1.trans ((le_abs_self _).trans h2)

/-- **Spectral tail with a `k`-fold power.** If `0 ≤ ν`, `0 ≤ b`, `w ≤ 1`, and `b ≤ η²` wherever
`w > ν`, then `Σ a bᵏ w ≤ ν Σ a bᵏ + η^(2k) Σ a` for `a ≥ 0`. -/
theorem sum_spectral_tail_le {ι : Type*} (s : Finset ι) (a b w : ι → ℝ) (k : ℕ) {ν η : ℝ}
    (hν : 0 ≤ ν) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) (hw : ∀ i ∈ s, w i ≤ 1)
    (hcap : ∀ i ∈ s, ν < w i → b i ≤ η ^ 2) :
    ∑ i ∈ s, a i * b i ^ k * w i ≤ ν * ∑ i ∈ s, a i * b i ^ k + η ^ (2 * k) * ∑ i ∈ s, a i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hab : 0 ≤ a i * b i ^ k := mul_nonneg (ha i hi) (pow_nonneg (hb i hi) k)
  have hη : 0 ≤ η ^ (2 * k) * a i := by
    rw [pow_mul]; exact mul_nonneg (pow_nonneg (sq_nonneg η) k) (ha i hi)
  rcases le_or_gt (w i) ν with h | h
  · have : a i * b i ^ k * w i ≤ ν * (a i * b i ^ k) := by
      rw [mul_comm ν]; exact mul_le_mul_of_nonneg_left h hab
    linarith
  · have hbk : b i ^ k ≤ η ^ (2 * k) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (hb i hi) (hcap i hi h) k
    have h1 : a i * b i ^ k * w i ≤ a i * b i ^ k := by
      simpa using mul_le_mul_of_nonneg_left (hw i hi) hab
    have h2 : a i * b i ^ k ≤ η ^ (2 * k) * a i := by
      rw [mul_comm (η ^ _)]; exact mul_le_mul_of_nonneg_left hbk (ha i hi)
    have h3 : 0 ≤ ν * (a i * b i ^ k) := mul_nonneg hν hab
    linarith

section Interface

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **The §21 interface: piece supply, or a paid step with `C₀ = 1`.** `copy c` is the piece
measure of relative shrink `c`; the second branch is a gain `g` on a translate of `copy c` with
`λ ≤ c g`. -/
def PieceOrPaid (τ σ φ ψ : G → ℝ) (ε M lam : ℝ) (copy : ℝ → G → ℝ) : Prop :=
  PieceSupply τ σ φ ψ ε M ∨ ∃ c g t, 0 < c ∧ lam ≤ c * g ∧ g * M ≤ ∑ a, copy c a * φ (t + a)

/-- Both branches of `PieceOrPaid` give a step paid with `C₀ = 1`, provided the pieces are
`σ = copy s` with `λ ≤ s`. -/
theorem PieceOrPaid.exists_paid {τ σ φ ψ : G → ℝ} {ε M lam s : ℝ} {copy : ℝ → G → ℝ}
    (h : PieceOrPaid τ σ φ ψ ε M lam copy) (hcopy : copy s = σ) (hs : 0 < s) (hls : lam ≤ s)
    (hε : 0 ≤ ε) (hσ : ∑ a, σ a = 1) (hσ0 : ∀ a, 0 ≤ σ a) (hτ : ∀ t, 0 ≤ τ t)
    (hψ : ∀ z, 0 ≤ ψ z) (hbase : 0 < ∑ t, τ t * ∑ a, σ a * ψ (t + a))
    (hgain : (1 + 2 * ε) * M * ∑ t, τ t * ∑ a, σ a * ψ (t + a) ≤
      ∑ z, (∑ t, τ t * σ (z - t)) * (φ z * ψ z)) :
    ∃ c g t, 0 < c ∧ lam ≤ c * g ∧ g * M ≤ ∑ a, copy c a * φ (t + a) := by
  rcases h with h | h
  · obtain ⟨t, -, ht⟩ := h.exists_increment hσ hσ0 hτ hψ hbase hgain
    refine ⟨s, 1 + ε, t, hs, by nlinarith, ?_⟩
    rw [hcopy]; exact ht
  · exact h

end Interface

end Erdos142Lean.CapSet.BigJump
