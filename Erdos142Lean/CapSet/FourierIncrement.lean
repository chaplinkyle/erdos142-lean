/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Erdos142Lean.CapSet.GaussianChangIter
import Erdos142Lean.CapSet.RelationControl

/-!
# Fourier content of the Gaussian local Chang step (`docs/BIGJUMP_GENERAL.md` §19)

Finite-group analytic pieces of Theorem GLC (§17), for a finite commutative ring `R` (for
example `ZMod N`) with a primitive additive character `ψ` (for example `ZMod.stdAddChar`).

* `sum_char_mulShift`, `sum_char_mul`, `sum_sub_shift`: orthogonality and shift invariance.
* `sum_norm_sq_charSum`: **Parseval.** `Σ_s ‖Σ_ζ A(ζ) ψ(ζ s)‖² = |R| Σ_ζ ‖A(ζ)‖²`.
* `sum_norm_sq_charSum_ge`: keeping only `ζ = ±1`. The other frequencies (the aliasing or
  wrap-around terms) enter with non-negative weight.
* `exists_phase_increment`: **the per-step increment with aliasing.** If
  `g(y) = Σ_ζ Ψ(ζ) ψ(ζ y) ≥ 0` with `Ψ ≥ 0`, `Ψ(±1) ≥ w` and `g ≤ M`, and `ν` is a probability
  with `ν(X) = ξ`, then some phase `s` has `U(s) > ξ(1+κ) Z(s)`. Here
  `U(s) = Σ_{x∈X} ν(x) g(θx − s)`, `Z(s) = Σ_x ν(x) g(θx − s)`, and `κ` is any number in
  `[0, 1]` with `ξ² M κ Ψ(0) < w² ‖ĉ(θ)‖²`, where `c = (1_X − ξ)ν`.
  `exists_phase_increment_zmod` is the case `R = ZMod N`, `N ≥ 3`, `ψ = ZMod.stdAddChar`.
* `sum_subgroup_char`, `twisted_periodization_pos`: **finite quotient mixture lemma.** A
  character sums over a subgroup to `0` or `|H|`. Hence the twisted periodization
  `y ↦ Σ_{ℓ∈H} f(y+ℓ) ψ(−aℓ)` of a function with non-negative Fourier coefficients again has
  non-negative coefficients, so it is a non-negative mixture of characters.
* `normaliser_sub_one_le`, `normaliser_sub_one_le_theta`: **phase-uniform normaliser.** For any
  unimodular phases, `|Σ_k e^{−q(k)} χ(k) − 1|` is at most the off-origin theta mass, which
  `theta_tail_le` bounds.
-/

open Finset Complex

namespace Erdos142Lean.CapSet.BigJump

variable {R : Type*} [CommRing R] [Fintype R]

/-- Orthogonality: `Σ_y ψ(y b) = |R|` if `b = 0` and `0` otherwise. -/
theorem sum_char_mulShift [DecidableEq R] (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (b : R) :
    ∑ y, ψ (y * b) = if b = 0 then (Fintype.card R : ℂ) else 0 := by
  have := AddChar.sum_mulShift b hψ
  split_ifs at this ⊢ <;> simpa using this

/-- **Parseval for a primitive character.** `Σ_s ‖Σ_ζ A ζ ψ(ζ s)‖² = |R| Σ_ζ ‖A ζ‖²`. -/
theorem sum_norm_sq_charSum (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (A : R → ℂ) :
    ∑ s, ‖∑ ζ, A ζ * ψ (ζ * s)‖ ^ 2 = Fintype.card R * ∑ ζ, ‖A ζ‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul_sum]
  have hconj : ∀ ζ s, (starRingEnd ℂ) (ψ (ζ * s)) = ψ (-(ζ * s)) :=
    fun ζ s => (AddChar.map_neg_eq_conj ψ _).symm
  simp_rw [hconj]
  rw [sum_comm]
  have hinner : ∀ ζ η : R, ∑ s, A ζ * ψ (ζ * s) * ((starRingEnd ℂ) (A η) * ψ (-(η * s))) =
      A ζ * (starRingEnd ℂ) (A η) * (if ζ - η = 0 then (Fintype.card R : ℂ) else 0) := by
    intro ζ η
    rw [← sum_char_mulShift ψ hψ (ζ - η), mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have : ψ (ζ * s) * ψ (-(η * s)) = ψ (s * (ζ - η)) := by
      rw [← AddChar.map_add_eq_mul]; ring_nf
    rw [← this]; ring
  rw [mul_sum]
  refine sum_congr rfl fun ζ _ => ?_
  rw [sum_comm]
  simp_rw [hinner, sub_eq_zero]
  simp [mul_comm]

/-- Keeping only `ζ = 1` and `ζ = −1` (distinct when `1 ≠ −1`): the remaining (aliasing)
terms are non-negative. -/
theorem sum_norm_sq_charSum_ge (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (h1 : (1 : R) ≠ -1)
    (A : R → ℂ) :
    Fintype.card R * (‖A 1‖ ^ 2 + ‖A (-1)‖ ^ 2) ≤ ∑ s, ‖∑ ζ, A ζ * ψ (ζ * s)‖ ^ 2 := by
  classical
  rw [sum_norm_sq_charSum ψ hψ]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hsub : ({1, -1} : Finset R) ⊆ univ := subset_univ _
  calc ‖A 1‖ ^ 2 + ‖A (-1)‖ ^ 2 = ∑ ζ ∈ ({1, -1} : Finset R), ‖A ζ‖ ^ 2 := by
        rw [sum_pair h1]
    _ ≤ ∑ ζ, ‖A ζ‖ ^ 2 := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

/-- Orthogonality: `Σ_y ψ(ζ y) = |R|` if `ζ = 0` and `0` otherwise. -/
theorem sum_char_mul [DecidableEq R] (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (ζ : R) :
    ∑ y, ψ (ζ * y) = if ζ = 0 then (Fintype.card R : ℂ) else 0 := by
  rw [← sum_char_mulShift ψ hψ ζ]
  exact sum_congr rfl fun y _ => by rw [mul_comm]

/-- `Σ_s g(a − s) = Σ_y g(y)`. -/
theorem sum_sub_shift (g : R → ℝ) (a : R) : ∑ s, g (a - s) = ∑ y, g y :=
  Fintype.sum_equiv (Equiv.subLeft a) _ _ fun _ => rfl

/-- **The per-step increment with aliasing terms.** Let `g(y) = Σ_ζ Ψ(ζ) ψ(ζ y)` be a
non-negative function with `g ≤ M`, `Ψ(±1) ≥ w ≥ 0`. Let `ν` be a probability on `R` with
`ν(X) = ξ > 0`, and `c = (1_X − ξ)ν`. If `0 ≤ κ ≤ 1` and
`ξ² M κ Ψ(0) < w² ‖Σ_x c(x) ψ(θ x)‖²`, then some phase `s` has `Z(s) > 0` and
`ξ (1 + κ) Z(s) < U(s)`, where `Z(s) = Σ_x ν(x) g(θx − s)` and `U(s) = Σ_{x∈X} ν(x) g(θx − s)`.
With `‖Σ c ψ(θ·)‖ = ξ |μ̂(θ) − ν̂(θ)| ≥ ξη/2` this is §17.2(a) with `κ = w²η²/(4 M Ψ(0))`. -/
theorem exists_phase_increment [DecidableEq R] (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive)
    (h1 : (1 : R) ≠ -1) (ν g Ψ : R → ℝ) (X : Finset R) (θ : R) {ξ M w κ : ℝ} (hν : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x = 1) (hξ : ∑ x ∈ X, ν x = ξ) (hξ0 : 0 < ξ)
    (hg : ∀ y, (g y : ℂ) = ∑ ζ, (Ψ ζ : ℂ) * ψ (ζ * y)) (hg0 : ∀ y, 0 ≤ g y)
    (hgM : ∀ y, g y ≤ M) (hw : 0 ≤ w) (hw1 : w ≤ Ψ 1) (hw2 : w ≤ Ψ (-1))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : ξ ^ 2 * M * κ * Ψ 0 <
      w ^ 2 * ‖∑ x, ((((if x ∈ X then 1 else 0) - ξ) * ν x : ℝ) : ℂ) * ψ (θ * x)‖ ^ 2) :
    ∃ s, 0 < ∑ x, ν x * g (θ * x - s) ∧
      ξ * (1 + κ) * ∑ x, ν x * g (θ * x - s) < ∑ x ∈ X, ν x * g (θ * x - s) := by
  set c : R → ℝ := fun x => ((if x ∈ X then 1 else 0) - ξ) * ν x with hc
  set U : R → ℝ := fun s => ∑ x ∈ X, ν x * g (θ * x - s) with hU
  set Z : R → ℝ := fun s => ∑ x, ν x * g (θ * x - s) with hZ
  set ch : R → ℂ := fun φ => ∑ x, ((c x : ℝ) : ℂ) * ψ (φ * x) with hch
  -- total mass of `g`
  have hG : ∑ y, g y = Fintype.card R * Ψ 0 := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [hg]
    rw [sum_comm]
    simp_rw [← mul_sum, sum_char_mul ψ hψ]
    simp [mul_comm]
  have hZsum : ∑ s, Z s = Fintype.card R * Ψ 0 := by
    simp only [hZ]
    rw [sum_comm]
    simp_rw [← mul_sum, sum_sub_shift g, ← sum_mul, hν1, one_mul, hG]
  have hUsum : ∑ s, U s = ξ * ∑ s, Z s := by
    rw [hZsum]
    simp only [hU]
    rw [sum_comm]
    simp_rw [← mul_sum, sum_sub_shift g, ← sum_mul, hξ, hG]
  -- the defect as a character sum
  have hf : ∀ s, ((U s - ξ * Z s : ℝ) : ℂ) =
      ∑ ζ, ((Ψ ζ : ℂ) * ch (ζ * θ)) * ψ (ζ * (-s)) := by
    intro s
    have h1' : U s - ξ * Z s = ∑ x, c x * g (θ * x - s) := by
      have hpt : ∀ x, c x * g (θ * x - s) =
          (if x ∈ X then ν x * g (θ * x - s) else 0) - ξ * (ν x * g (θ * x - s)) := by
        intro x; simp only [hc]; split_ifs <;> ring
      simp_rw [hpt]
      rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, univ_inter]
    rw [h1']
    push_cast
    simp_rw [hg, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun ζ _ => ?_
    simp only [hch, mul_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    have : ψ (ζ * (θ * x - s)) = ψ (ζ * θ * x) * ψ (ζ * -s) := by
      rw [← AddChar.map_add_eq_mul]; ring_nf
    rw [this]; ring
  -- Parseval lower bound
  have hpar : Fintype.card R * (‖(Ψ 1 : ℂ) * ch θ‖ ^ 2 + ‖(Ψ (-1) : ℂ) * ch (-θ)‖ ^ 2) ≤
      ∑ s, (U s - ξ * Z s) ^ 2 := by
    have hP := sum_norm_sq_charSum_ge ψ hψ h1 (fun ζ => (Ψ ζ : ℂ) * ch (ζ * θ))
    simp only [one_mul, neg_one_mul] at hP
    refine hP.trans (le_of_eq ?_)
    rw [← Fintype.sum_equiv (Equiv.neg R) _ _ (fun _ => rfl)]
    refine sum_congr rfl fun s _ => ?_
    rw [Equiv.neg_apply, ← hf, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hconj : ‖ch (-θ)‖ = ‖ch θ‖ := by
    have : ch (-θ) = (starRingEnd ℂ) (ch θ) := by
      simp only [hch, map_sum, map_mul, Complex.conj_ofReal]
      refine sum_congr rfl fun x _ => ?_
      rw [← AddChar.map_neg_eq_conj, neg_mul]
    rw [this, Complex.norm_conj]
  have hcard : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 2 * ξ ^ 2 * M * κ * ∑ s, Z s < ∑ s, (U s - ξ * Z s) ^ 2 := by
    refine lt_of_lt_of_le ?_ hpar
    rw [hZsum, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, hconj]
    have hΨ1 : w ^ 2 ≤ |Ψ 1| ^ 2 := by
      rw [sq_abs]; exact pow_le_pow_left₀ hw hw1 2
    have hΨ2 : w ^ 2 ≤ |Ψ (-1)| ^ 2 := by
      rw [sq_abs]; exact pow_le_pow_left₀ hw hw2 2
    have hc2 : 0 ≤ ‖ch θ‖ ^ 2 := by positivity
    have key : 2 * (ξ ^ 2 * M * κ * Ψ 0) < 2 * (w ^ 2 * ‖ch θ‖ ^ 2) := by
      have := hκ; simp only [hch, hc] at this ⊢; linarith
    have : 2 * (w ^ 2 * ‖ch θ‖ ^ 2) ≤ (|Ψ 1| * ‖ch θ‖) ^ 2 + (|Ψ (-1)| * ‖ch θ‖) ^ 2 := by
      rw [mul_pow, mul_pow]; nlinarith
    nlinarith
  obtain ⟨s, hs, hgain⟩ := exists_phase_gain U Z hξ0 hκ0 hκ1
    (fun s => sum_nonneg fun x _ => mul_nonneg (hν x) (hg0 _))
    (fun s => sum_le_sum_of_subset_of_nonneg (subset_univ X)
      fun x _ _ => mul_nonneg (hν x) (hg0 _))
    (fun s => by
      calc Z s ≤ ∑ x, ν x * M := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hgM _) (hν x)
        _ = M := by rw [← sum_mul, hν1, one_mul])
    hUsum hD
  exact ⟨s, hs, hgain⟩

/-- In `ZMod N` with `N ≥ 3`, `1 ≠ −1`. -/
theorem one_ne_neg_one_zmod {N : ℕ} (hN : 2 < N) : (1 : ZMod N) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by
    push_cast; linear_combination h
  rw [CharP.cast_eq_zero_iff (ZMod N) N] at h2
  exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)

/-- `exists_phase_increment` on `ZMod N` (`N ≥ 3`) with the standard character `e(·/N)`. -/
theorem exists_phase_increment_zmod {N : ℕ} [NeZero N] (hN : 2 < N) (ν g Ψ : ZMod N → ℝ)
    (X : Finset (ZMod N)) (θ : ZMod N) {ξ M w κ : ℝ} (hν : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x = 1) (hξ : ∑ x ∈ X, ν x = ξ) (hξ0 : 0 < ξ)
    (hg : ∀ y, (g y : ℂ) = ∑ ζ, (Ψ ζ : ℂ) * ZMod.stdAddChar (ζ * y)) (hg0 : ∀ y, 0 ≤ g y)
    (hgM : ∀ y, g y ≤ M) (hw : 0 ≤ w) (hw1 : w ≤ Ψ 1) (hw2 : w ≤ Ψ (-1))
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκ : ξ ^ 2 * M * κ * Ψ 0 < w ^ 2 *
      ‖∑ x, ((((if x ∈ X then 1 else 0) - ξ) * ν x : ℝ) : ℂ) * ZMod.stdAddChar (θ * x)‖ ^ 2) :
    ∃ s, 0 < ∑ x, ν x * g (θ * x - s) ∧
      ξ * (1 + κ) * ∑ x, ν x * g (θ * x - s) < ∑ x ∈ X, ν x * g (θ * x - s) :=
  exists_phase_increment ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar N) (one_ne_neg_one_zmod hN)
    ν g Ψ X θ hν hν1 hξ hξ0 hg hg0 hgM hw hw1 hw2 hκ0 hκ1 hκ

/-! ### Finite quotient mixture lemma -/

/-- **A character sums over a subgroup to `0` or `|H|`.** -/
theorem sum_subgroup_char {G : Type*} [AddCommGroup G] (H : AddSubgroup G) [Fintype H]
    (χ : AddChar G ℂ) :
    ∑ ℓ : H, χ ℓ = 0 ∨ ∑ ℓ : H, χ ℓ = Fintype.card H := by
  classical
  have := AddChar.sum_eq_ite (χ.compAddMonoidHom H.subtype)
  split_ifs at this
  · right; simpa using this
  · left; simpa using this

/-- **Twisted periodization preserves non-negative Fourier coefficients** (finite form of the
quotient mixture lemma, §17.2(b)). If `f(y) = Σ_ζ F(ζ) ψ(ζ y)` with `F ≥ 0`, then for every
subgroup `H` and phase `a`, `y ↦ Σ_{ℓ∈H} f(y + ℓ) ψ(−aℓ)` equals `Σ_ζ C(ζ) ψ(ζ y)` with
`C ≥ 0`: it is a non-negative combination of characters. -/
theorem twisted_periodization_pos (ψ : AddChar R ℂ) (F : R → ℝ) (hF : ∀ ζ, 0 ≤ F ζ)
    (H : AddSubgroup R) [Fintype H] (a : R) :
    ∃ C : R → ℝ, (∀ ζ, 0 ≤ C ζ) ∧ ∀ y,
      ∑ ℓ : H, (∑ ζ, (F ζ : ℂ) * ψ (ζ * (y + ℓ))) * ψ (-(a * ℓ)) =
        ∑ ζ, (C ζ : ℂ) * ψ (ζ * y) := by
  set S : R → ℂ := fun ζ => ∑ ℓ : H, (ψ.mulShift (ζ - a)) ℓ with hS
  have hSre : ∀ ζ, S ζ = ((S ζ).re : ℂ) ∧ 0 ≤ (S ζ).re := by
    intro ζ
    rcases sum_subgroup_char H (ψ.mulShift (ζ - a)) with h | h
    · simp only [hS]; rw [h]; simp
    · simp only [hS]; rw [h]; simp
  refine ⟨fun ζ => F ζ * (S ζ).re, fun ζ => mul_nonneg (hF ζ) (hSre ζ).2, fun y => ?_⟩
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ζ _ => ?_
  push_cast
  rw [← (hSre ζ).1]
  simp only [hS, AddChar.mulShift_apply, mul_sum]
  rw [sum_mul]
  refine sum_congr rfl fun ℓ _ => ?_
  have : ψ (ζ * (y + ℓ)) * ψ (-(a * ℓ)) = ψ (ζ * y) * ψ ((ζ - a) * ℓ) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; ring_nf
  rw [mul_assoc, this]; ring

/-! ### Phase-uniform normaliser -/

/-- **Phases cannot cancel the origin term.** If `0 ∈ S`, `q 0 = 0`, `χ 0 = 1` and `‖χ‖ ≤ 1`,
then `‖Σ_{k∈S} e^{−q k} χ k − 1‖ ≤ Σ_{k∈S, k≠0} e^{−q k}`. -/
theorem normaliser_sub_one_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (o : ι) (ho : o ∈ S)
    (q : ι → ℝ) (hq : q o = 0) (χ : ι → ℂ) (hχo : χ o = 1) (hχ : ∀ k, ‖χ k‖ ≤ 1) :
    ‖∑ k ∈ S, (Real.exp (-q k) : ℂ) * χ k - 1‖ ≤ ∑ k ∈ S.erase o, Real.exp (-q k) := by
  rw [← add_sum_erase S _ ho, hq, hχo]
  simp only [neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hχ k)

/-- **Normaliser of a phase-shifted theta-Bohr measure.** For relations `S ⊆ ℤⁿ` all of weighted
length `≥ T` off the origin and any unimodular phases `χ`, the normaliser `Σ_{k∈S} e^{−q(k)} χ(k)`
is within `e^{−T²/2} ∏ᵢ (1 + 2rᵢ/(1−rᵢ))` of `1` (`theta_tail_le`), uniformly in the phases. -/
theorem normaliser_sub_one_le_theta {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (S : Finset (Fin n → ℤ)) (h0 : (0 : Fin n → ℤ) ∈ S) (T : ℝ)
    (hT : ∀ k ∈ S, k ≠ 0 → T ^ 2 ≤ ∑ i, a i * (k i : ℝ) ^ 2) (χ : (Fin n → ℤ) → ℂ)
    (hχo : χ 0 = 1) (hχ : ∀ k, ‖χ k‖ ≤ 1) :
    ‖∑ k ∈ S, (Real.exp (-∑ i, a i * (k i : ℝ) ^ 2) : ℂ) * χ k - 1‖ ≤
      Real.exp (-(T ^ 2 / 2)) *
        ∏ i, (1 + 2 * (Real.exp (-(a i / 2)) / (1 - Real.exp (-(a i / 2))))) :=
  (normaliser_sub_one_le S 0 h0 (fun k => ∑ i, a i * (k i : ℝ) ^ 2) (by simp) χ hχo hχ).trans
    (theta_tail_le a ha S T hT)

end Erdos142Lean.CapSet.BigJump
