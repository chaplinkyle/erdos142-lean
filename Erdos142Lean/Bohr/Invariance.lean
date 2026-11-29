/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.ChangBogolyubov

/-!
# Iterated averages are almost invariant under a low-rank Bohr set

Let `T` be nonempty with `τ = |T|/N`, and let `h = (μ_T ∗)^k g` be the `k`-fold average of
`g : G → ℂ` over translates by `T`. Its Fourier coefficients are `(T̂(ψ)/|T|)^k ĝ(ψ)`, which
are at most `ε^k |ĝ(ψ)|` off the `ε`-large spectrum of `T`. With Chang's lemma
(`Erdos142Lean.Bohr.chang_bohr`) this gives a Bohr set `B(Λ, ρ/(|Λ|+1))` with
`|Λ| ≤ 2 ε⁻² log (1/τ)` such that every `y` in it moves `h` in `L²` by at most
`(ρ² + 4 ε^(2k))^(1/2) ‖g‖₂` (`bohr_invariance`).

This is the `L²` form of the Bloom–Sisask step that turns a set `T` of almost periods (of
density `exp(-polylog(1/α))`, from `croot_sisask_Lp_nsmul`) into a Bohr set of polylogarithmic
rank on which the relevant convolution is nearly constant.

## Main results

* `Erdos142Lean.Bohr.fhat_avgT`: `(μ_T ∗ g)^ = (T̂/|T|) ĝ`.
* `Erdos142Lean.Bohr.bohr_invariance`.

## References

* T. F. Bloom, O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic
  progressions*, 2023.
* T. Sanders, *On Roth's theorem on progressions*, Ann. of Math. 174 (2011).
-/

namespace Erdos142Lean.Bohr

open Finset Real Erdos142Lean.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The average `(μ_T ∗ g)(x) = |T|⁻¹ ∑_{t ∈ T} g (x - t)`. -/
noncomputable def avgT (T : Finset G) (g : G → ℂ) (x : G) : ℂ :=
  (∑ t ∈ T, g (x - t)) / T.card

lemma sum_translate_mul_char (g : G → ℂ) (t : G) (ψ : AddChar G ℂ) :
    ∑ x, g (x - t) * ψ x = ψ t * fhat g ψ := by
  rw [fhat, Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.subRight t) _ (fun z => g z * ψ (z + t))
    fun x => by simp).trans (Finset.sum_congr rfl fun z _ => ?_)
  rw [AddChar.map_add_eq_mul]; ring

/-- `(μ_T ∗ g)^(ψ) = (T̂(ψ)/|T|) ĝ(ψ)`. -/
lemma fhat_avgT (T : Finset G) (g : G → ℂ) (ψ : AddChar G ℂ) :
    fhat (avgT T g) ψ = (∑ t ∈ T, ψ t) / T.card * fhat g ψ := by
  simp only [fhat, avgT, div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun t _ => sum_translate_mul_char g t ψ

lemma fhat_avgT_iterate (T : Finset G) (g : G → ℂ) (k : ℕ) (ψ : AddChar G ℂ) :
    fhat ((avgT T)^[k] g) ψ = ((∑ t ∈ T, ψ t) / T.card) ^ k * fhat g ψ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', fhat_avgT, ih]; ring

/-- **Iterated averages are almost invariant under a low-rank Bohr set.** For nonempty `T`,
`ε > 0`, `ρ ≥ 0` and `k : ℕ` there is `Λ` with `ε² |Λ| ≤ 2 log (N / |T|)` such that for every
`y ∈ B(Λ, ρ/(|Λ|+1))`, `h = (μ_T ∗)^k g` satisfies
`∑ₓ ‖h x - h (x - y)‖² ≤ (ρ² + 4 ε^(2k)) ∑ₓ ‖g x‖²`. -/
theorem bohr_invariance (T : Finset G) (hT : T.Nonempty) (g : G → ℂ) {ε : ℝ}
    (hε : 0 < ε) {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    ∃ Λ : Finset (AddChar G ℂ), ε ^ 2 * Λ.card ≤ 2 * log (Fintype.card G / T.card) ∧
      ∀ y ∈ bohr Λ (ρ / (Λ.card + 1)),
        ∑ x, ‖(avgT T)^[k] g x - (avgT T)^[k] g (x - y)‖ ^ 2 ≤
          (ρ ^ 2 + 4 * ε ^ (2 * k)) * ∑ x, ‖g x‖ ^ 2 := by
  classical
  set Γ := univ.filter fun ψ : AddChar G ℂ => ε * T.card ≤ ‖∑ x ∈ T, ψ x‖ with hΓ
  obtain ⟨Λ, hcard, hsub⟩ := chang_bohr T hT hε hρ Γ fun ψ hψ => (Finset.mem_filter.1 hψ).2
  refine ⟨Λ, hcard, fun y hy => ?_⟩
  have hN0 : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hT0 : (0 : ℝ) < T.card := Nat.cast_pos.2 hT.card_pos
  set h := (avgT T)^[k] g
  have key := sum_norm_sub_translate_le h Γ (hsub hy)
  -- the multiplier
  have hm : ∀ ψ : AddChar G ℂ, ‖fhat h ψ‖ ^ 2 =
      (‖(∑ t ∈ T, ψ t) / T.card‖ ^ 2) ^ k * ‖fhat g ψ‖ ^ 2 := fun ψ => by
    rw [fhat_avgT_iterate, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
  have hm1 : ∀ ψ : AddChar G ℂ, ‖(∑ t ∈ T, ψ t) / T.card‖ ≤ 1 := fun ψ => by
    rw [norm_div, Complex.norm_natCast, div_le_one hT0]
    calc ‖∑ t ∈ T, ψ t‖ ≤ ∑ t ∈ T, ‖ψ t‖ := norm_sum_le _ _
      _ = T.card := by simp [AddChar.norm_apply]
  have hall : ∑ ψ, ‖fhat h ψ‖ ^ 2 ≤ ∑ ψ, ‖fhat g ψ‖ ^ 2 :=
    Finset.sum_le_sum fun ψ _ => by
      rw [hm]
      exact mul_le_of_le_one_left (by positivity)
        (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (hm1 ψ)))
  have hoff : ∑ ψ ∈ univ.filter (· ∉ Γ), ‖fhat h ψ‖ ^ 2 ≤ ε ^ (2 * k) * ∑ ψ, ‖fhat g ψ‖ ^ 2 := by
    calc ∑ ψ ∈ univ.filter (· ∉ Γ), ‖fhat h ψ‖ ^ 2
        ≤ ∑ ψ ∈ univ.filter (· ∉ Γ), ε ^ (2 * k) * ‖fhat g ψ‖ ^ 2 :=
          Finset.sum_le_sum fun ψ hψ => by
            rw [hm]
            have hlt : ‖(∑ t ∈ T, ψ t) / T.card‖ < ε := by
              have h1 := (Finset.mem_filter.1 hψ).2
              rw [hΓ, Finset.mem_filter, not_and_or] at h1
              rcases h1 with h1 | h1
              · exact absurd (Finset.mem_univ ψ) h1
              rw [not_le] at h1
              rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hT0]; linarith
            gcongr
            rw [pow_mul]
            gcongr
      _ ≤ ∑ ψ, ε ^ (2 * k) * ‖fhat g ψ‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => by positivity
      _ = _ := by rw [Finset.mul_sum]
  rw [parseval g] at hall hoff
  have h2 : Fintype.card G * ∑ x, ‖h x - h (x - y)‖ ^ 2 ≤
      Fintype.card G * ((ρ ^ 2 + 4 * ε ^ (2 * k)) * ∑ x, ‖g x‖ ^ 2) := by
    have hg0 : 0 ≤ ∑ x, ‖g x‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    nlinarith [sq_nonneg ρ]
  exact le_of_mul_le_mul_left h2 hN0

end Erdos142Lean.Bohr
