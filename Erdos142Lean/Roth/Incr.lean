/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.ForMathlib.Fourier.ThreeAPBalanced
import Erdos142Lean.Roth.Int

/-!
# Roth's theorem on the integers: the density increment on progressions

## Main definitions

* `Erdos142Lean.Roth.expPhase`: the phase `x ↦ exp(2πi θ x)`.
* `Erdos142Lean.Roth.progSum`: sums of a function along the progression `y, y + q, …`.
* `Erdos142Lean.Roth.bal`: the balanced function `1_A - c` of `A ⊆ [0, n)`.

## Main results

* `Erdos142Lean.Roth.threeAPSum_ind_range_ge`: an interval embedded in `ZMod M` contains many
  genuine three-term progressions.
* `Erdos142Lean.Roth.exists_good_progression`: a large exponential sum of a balanced function
  forces a long progression on which the function has large mean.
* `Erdos142Lean.Roth.roth_increment`: the density increment. If a 3AP-free `A ⊆ [0, n)` has
  fewer elements than its expected progression count predicts, then some progression
  `a, a + q, …, a + q(ℓ - 1)` in `[0, n)` with `0 < q ≤ L` contains an explicitly larger
  proportion of `A` than `|A|/n`.

## References

* K. F. Roth, *On certain sets of integers*, J. London Math. Soc. 28 (1953), 104–109.
-/

namespace Erdos142Lean.Roth

open Finset Erdos142Lean.Fourier

/- ### Counting genuine progressions in an interval inside `ZMod M` -/

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `threeAPSum(1_B)` is the number of pairs `(x, d)` with `x, x+d, x+2d ∈ B`. -/
lemma threeAPSum_ind_eq_card (B : Finset G) :
    threeAPSum (ind B) (ind B) (ind B) =
      (((Finset.univ : Finset (G × G)).filter
        (fun p => p.1 ∈ B ∧ p.1 + p.2 ∈ B ∧ p.1 + 2 • p.2 ∈ B)).card : ℂ) := by
  unfold threeAPSum ind
  rw [Finset.card_filter]
  push_cast
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases h1 : x ∈ B <;> by_cases h2 : x + d ∈ B <;> by_cases h3 : x + 2 • d ∈ B <;> simp [*]

/-- **Many genuine progressions.** If `B ⊇ {0,…,n-1}` inside `ZMod M` with `n ≤ M`, then
`‖threeAPSum(1_B)‖ ≥ (n/2)(n/4)`. -/
theorem threeAPSum_ind_range_ge {M n : ℕ} [NeZero M] (hnM : n ≤ M) (B : Finset (ZMod M))
    (hB : ∀ x : ℕ, x < n → (x : ZMod M) ∈ B) :
    ((n / 2 * (n / 4) : ℕ) : ℝ) ≤ ‖threeAPSum (ind B) (ind B) (ind B)‖ := by
  rw [threeAPSum_ind_eq_card, Complex.norm_natCast]
  have hinj : Set.InjOn (fun p : ℕ × ℕ => ((p.1 : ZMod M), (p.2 : ZMod M)))
      ((Finset.range (n / 2) ×ˢ Finset.range (n / 4) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨x, d⟩ hxd ⟨x', d'⟩ hxd' h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hxd hxd'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h1 h2
    rw [h1, h2]
  have hsub : (Finset.range (n / 2) ×ˢ Finset.range (n / 4)).image
      (fun p : ℕ × ℕ => ((p.1 : ZMod M), (p.2 : ZMod M))) ⊆
      (Finset.univ : Finset (ZMod M × ZMod M)).filter
        (fun p => p.1 ∈ B ∧ p.1 + p.2 ∈ B ∧ p.1 + 2 • p.2 ∈ B) := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨x, d⟩, ⟨hx, hd⟩, rfl⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hB x (by omega), ?_, ?_⟩
    · have := hB (x + d) (by omega); push_cast at this; exact this
    · have := hB (x + 2 * d) (by omega); push_cast at this
      rw [two_nsmul]; rw [two_mul] at this; exact this
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
    Finset.card_range] at this
  exact_mod_cast this

/- ### Averaging over all progressions `{y + q j : j < ℓ}` -/

/-- **Averaging identity.** For `F` supported on `[0, n)`, summing `F` over all progressions
`{y + q j : j < ℓ}` with `y ∈ [-qℓ, n)` counts every point exactly `ℓ` times. -/
theorem sum_progressions {M : Type*} [AddCommMonoid M] (F : ℤ → M) (n q ℓ : ℕ)
    (hF : ∀ x, x ∉ Finset.Ico (0 : ℤ) n → F x = 0) :
    ∑ y ∈ Finset.Ico (-(q * ℓ : ℤ)) n, ∑ j ∈ Finset.range ℓ, F (y + q * j) =
      ℓ • ∑ x ∈ Finset.Ico (0 : ℤ) n, F x := by
  rw [Finset.sum_comm]
  rw [show ℓ • ∑ x ∈ Finset.Ico (0 : ℤ) n, F x =
      ∑ _j ∈ Finset.range ℓ, ∑ x ∈ Finset.Ico (0 : ℤ) n, F x by simp]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : (j : ℤ) < ℓ := by exact_mod_cast Finset.mem_range.mp hj
  -- shift the window
  have hshift : ∑ y ∈ Finset.Ico (-(q * ℓ : ℤ)) n, F (y + q * j) =
      ∑ x ∈ Finset.Ico (-(q * ℓ : ℤ) + q * j) (n + q * j), F x := by
    refine Finset.sum_nbij' (fun y => y + q * j) (fun x => x - q * j) ?_ ?_ ?_ ?_ ?_
    · intro y hy; simp only [Finset.mem_Ico] at hy ⊢; omega
    · intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
    · intro y _; simp
    · intro x _; simp
    · intro y _; rfl
  rw [hshift]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Ico] at hx ⊢
    have : (0 : ℤ) ≤ q * j := by positivity
    have : (q : ℤ) * j ≤ q * ℓ := by
      exact mul_le_mul_of_nonneg_left hj'.le (by positivity)
    omega
  · intro x _ hx; exact hF x hx

/-- `expPhase(θ x) = exp(2π i θ x)`. -/
noncomputable def expPhase (θ : ℝ) (x : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ * x))

/-- `expPhase θ x` has norm one. -/
lemma norm_expPhase (θ : ℝ) (x : ℤ) : ‖expPhase θ x‖ = 1 := by
  unfold expPhase; rw [Complex.norm_exp]; simp

/-- Progression sums `progSum_y = ∑_{j<ℓ} g(y + q j)`. -/
def progSum (g : ℤ → ℝ) (q ℓ : ℕ) (y : ℤ) : ℝ := ∑ j ∈ Finset.range ℓ, g (y + q * j)

/-- **Approximation step.** With `δ = |qθ - m|`, the exponential sum of `g` is approximated by
the progression sums:
`‖∑_y expPhase(θ y) progSum_y‖ ≥ ℓ ‖∑_x g x expPhase(θ x)‖ - 2π ℓ² δ ∑ |g|`. -/
theorem norm_sum_expPhase_progSum_ge (g : ℤ → ℝ) (n q ℓ : ℕ)
    (hg : ∀ x, x ∉ Finset.Ico (0 : ℤ) n → g x = 0) (θ : ℝ) (m : ℤ) :
    ℓ * ‖∑ x ∈ Finset.Ico (0 : ℤ) n, (g x : ℂ) * expPhase θ x‖ -
        2 * Real.pi * ℓ ^ 2 * |q * θ - m| * ∑ x ∈ Finset.Ico (0 : ℤ) n, |g x| ≤
      ‖∑ y ∈ Finset.Ico (-(q * ℓ : ℤ)) n, expPhase θ y * (progSum g q ℓ y : ℂ)‖ := by
  set Y := Finset.Ico (-(q * ℓ : ℤ)) n
  have h1 := sum_progressions (fun x => (g x : ℂ) * expPhase θ x) n q ℓ
    (fun x hx => by simp [hg x hx])
  have h2 := sum_progressions (fun x => |g x|) n q ℓ (fun x hx => by simp [hg x hx])
  rw [nsmul_eq_mul] at h1 h2
  have hdiff : ‖∑ y ∈ Y, ∑ j ∈ Finset.range ℓ, (g (y + q * j) : ℂ) * expPhase θ (y + q * j) -
      ∑ y ∈ Y, expPhase θ y * (progSum g q ℓ y : ℂ)‖ ≤
      2 * Real.pi * ℓ * |q * θ - m| * ∑ y ∈ Y, ∑ j ∈ Finset.range ℓ, |g (y + q * j)| := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    unfold progSum
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjl : (j : ℝ) ≤ ℓ := by exact_mod_cast (Finset.mem_range.mp hj).le
    rw [show (g (y + q * j) : ℂ) * expPhase θ (y + q * j) - expPhase θ y * (g (y + q * j) : ℂ) =
        (g (y + q * j) : ℂ) * (expPhase θ (y + q * j) - expPhase θ y) by ring, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
    have hb := norm_exp_progression_sub_le θ y q m j
    have hb' : ‖expPhase θ (y + q * j) - expPhase θ y‖ ≤ 2 * Real.pi * |(j : ℝ)| * |q * θ - m| := by
      unfold expPhase; push_cast at hb ⊢; exact hb
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ j)] at hb'
    have hab := abs_nonneg (g (y + q * j))
    calc |g (y + q * j)| * ‖expPhase θ (y + q * j) - expPhase θ y‖
        ≤ |g (y + q * j)| * (2 * Real.pi * j * |q * θ - m|) :=
          mul_le_mul_of_nonneg_left hb' hab
      _ ≤ |g (y + q * j)| * (2 * Real.pi * ℓ * |q * θ - m|) := by
          gcongr
      _ = _ := by ring
  rw [h1, h2] at *
  have hnorm : ‖(ℓ : ℂ) * ∑ x ∈ Finset.Ico (0 : ℤ) n, (g x : ℂ) * expPhase θ x‖ =
      ℓ * ‖∑ x ∈ Finset.Ico (0 : ℤ) n, (g x : ℂ) * expPhase θ x‖ := by
    rw [norm_mul, Complex.norm_natCast]
  have tri := norm_sub_norm_le ((ℓ : ℂ) * ∑ x ∈ Finset.Ico (0 : ℤ) n, (g x : ℂ) * expPhase θ x)
    (∑ y ∈ Y, expPhase θ y * (progSum g q ℓ y : ℂ))
  rw [hnorm] at tri
  have : 2 * Real.pi * ℓ * |q * θ - m| * (ℓ * ∑ x ∈ Finset.Ico (0 : ℤ) n, |g x|) =
      2 * Real.pi * ℓ ^ 2 * |q * θ - m| * ∑ x ∈ Finset.Ico (0 : ℤ) n, |g x| := by ring
  linarith

/-- The progression sums have total `ℓ ∑ g`. -/
lemma sum_progSum (g : ℤ → ℝ) (n q ℓ : ℕ) (hg : ∀ x, x ∉ Finset.Ico (0 : ℤ) n → g x = 0) :
    ∑ y ∈ Finset.Ico (-(q * ℓ : ℤ)) n, progSum g q ℓ y = ℓ * ∑ x ∈ Finset.Ico (0 : ℤ) n, g x := by
  unfold progSum
  rw [sum_progressions g n q ℓ hg, nsmul_eq_mul]

/-- If `∑ progSum = 0` then `∑ max(progSum, 0) ≥ ‖∑ expPhase(θ y) progSum_y‖ / 2`. -/
lemma sum_pos_part_ge {ι : Type*} (s : Finset ι) (d : ι → ℝ) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ = 1)
    (hsum : ∑ i ∈ s, d i = 0) :
    ‖∑ i ∈ s, w i * (d i : ℂ)‖ / 2 ≤ ∑ i ∈ s, max (d i) 0 := by
  have h1 : ‖∑ i ∈ s, w i * (d i : ℂ)‖ ≤ ∑ i ∈ s, |d i| := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, hw, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ∑ i ∈ s, |d i| = 2 * ∑ i ∈ s, max (d i) 0 - ∑ i ∈ s, d i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total (d i) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [hsum] at h2
  linarith

/-- **Good progression.** Let `g` be supported on `[0,n)`, `|g| ≤ 1`, `∑ g = 0`, `qℓ ≤ n`, and
`X = (ℓ ‖∑ g expPhase(θ·)‖ - 2π ℓ² |qθ - m| n) / 2`. If `X > 2qℓ²`, some progression
`{y + q j : j < ℓ} ⊆ [0, n)` (i.e. `0 ≤ y < n - qℓ`) has `n · progSum_y ≥ X - 2qℓ²`. -/
theorem exists_good_progression (g : ℤ → ℝ) (n q ℓ : ℕ)
    (hg : ∀ x, x ∉ Finset.Ico (0 : ℤ) n → g x = 0) (hg1 : ∀ x, |g x| ≤ 1)
    (hsum : ∑ x ∈ Finset.Ico (0 : ℤ) n, g x = 0) (hqℓ : q * ℓ ≤ n) (θ : ℝ) (m : ℤ)
    (hX : 2 * q * ℓ ^ 2 < (ℓ * ‖∑ x ∈ Finset.Ico (0 : ℤ) n, (g x : ℂ) * expPhase θ x‖ -
        2 * Real.pi * ℓ ^ 2 * |q * θ - m| * n) / 2) :
    ∃ y ∈ Finset.Ico (0 : ℤ) (n - q * ℓ),
      (ℓ * ‖∑ x ∈ Finset.Ico (0 : ℤ) n, (g x : ℂ) * expPhase θ x‖ -
        2 * Real.pi * ℓ ^ 2 * |q * θ - m| * n) / 2 - 2 * q * ℓ ^ 2 ≤ n * progSum g q ℓ y := by
  set X := (ℓ * ‖∑ x ∈ Finset.Ico (0 : ℤ) n, (g x : ℂ) * expPhase θ x‖ -
        2 * Real.pi * ℓ ^ 2 * |q * θ - m| * n) / 2
  set Y := Finset.Ico (-(q * ℓ : ℤ)) n
  set I := Finset.Ico (0 : ℤ) (n - q * ℓ)
  -- total positive part
  have habs : ∑ x ∈ Finset.Ico (0 : ℤ) n, |g x| ≤ n := by
    have := Finset.sum_le_card_nsmul (Finset.Ico (0 : ℤ) n) (fun x => |g x|) 1
      (fun x _ => hg1 x)
    simpa using this
  have happrox := norm_sum_expPhase_progSum_ge g n q ℓ hg θ m
  have hD0 : ∑ y ∈ Y, progSum g q ℓ y = 0 := by rw [sum_progSum g n q ℓ hg, hsum, mul_zero]
  have hpos := sum_pos_part_ge Y (progSum g q ℓ) (expPhase θ) (norm_expPhase θ) hD0
  have hδ : 0 ≤ 2 * Real.pi * ℓ ^ 2 * |q * θ - m| := by positivity
  have hXle : X ≤ ∑ y ∈ Y, max (progSum g q ℓ y) 0 := by
    have : 2 * Real.pi * ℓ ^ 2 * |q * θ - m| * ∑ x ∈ Finset.Ico (0 : ℤ) n, |g x| ≤
        2 * Real.pi * ℓ ^ 2 * |q * θ - m| * n := mul_le_mul_of_nonneg_left habs hδ
    simp only [X]; linarith
  -- boundary contribution
  have hIY : I ⊆ Y := by
    intro y hy; simp only [I, Y, Finset.mem_Ico] at hy ⊢; constructor <;> omega
  have hDle : ∀ y, progSum g q ℓ y ≤ ℓ := by
    intro y; unfold progSum
    have := Finset.sum_le_card_nsmul (Finset.range ℓ) (fun j => g (y + q * j)) 1
      (fun j _ => (le_abs_self _).trans (hg1 _))
    simpa using this
  have hcard : ((Y \ I).card : ℝ) = 2 * q * ℓ := by
    rw [Finset.card_sdiff_of_subset hIY]
    simp only [Y, I, Int.card_Ico]
    have h1 : ((n : ℤ) - -(q * ℓ : ℤ)).toNat = n + q * ℓ := by omega
    have h2 : ((n : ℤ) - (q * ℓ : ℤ) - 0).toNat = n - q * ℓ := by omega
    rw [h1, h2, Nat.cast_sub (by omega : n - q * ℓ ≤ n + q * ℓ), Nat.cast_sub hqℓ]
    push_cast; ring
  have hbd : ∑ y ∈ Y \ I, max (progSum g q ℓ y) 0 ≤ 2 * q * ℓ * ℓ := by
    have := Finset.sum_le_card_nsmul (Y \ I) (fun y => max (progSum g q ℓ y) 0) ℓ
      (fun y _ => max_le (hDle y) (by positivity))
    rw [nsmul_eq_mul, hcard] at this; exact this
  have hsplit := Finset.sum_sdiff hIY (f := fun y => max (progSum g q ℓ y) 0)
  have hIsum : X - 2 * q * ℓ ^ 2 ≤ ∑ y ∈ I, max (progSum g q ℓ y) 0 := by
    have : (2 : ℝ) * q * ℓ * ℓ = 2 * q * ℓ ^ 2 := by ring
    linarith
  -- pigeonhole
  have hIne : I.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hIsum
    linarith
  obtain ⟨y, hy, hmax⟩ := I.exists_max_image (fun y => max (progSum g q ℓ y) 0) hIne
  refine ⟨y, hy, ?_⟩
  have hle : ∑ y ∈ I, max (progSum g q ℓ y) 0 ≤ I.card * max (progSum g q ℓ y) 0 := by
    have := Finset.sum_le_card_nsmul I (fun y => max (progSum g q ℓ y) 0) _ hmax
    rwa [nsmul_eq_mul] at this
  have hIcard : (I.card : ℝ) ≤ n := by
    simp only [I, Int.card_Ico]
    have : ((n : ℤ) - (q * ℓ : ℤ) - 0).toNat ≤ n := by omega
    exact_mod_cast this
  have hDpos : 0 < max (progSum g q ℓ y) 0 := by
    by_contra h; push Not at h
    have : (I.card : ℝ) * max (progSum g q ℓ y) 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hDy : max (progSum g q ℓ y) 0 = progSum g q ℓ y := by
    rcases le_total (progSum g q ℓ y) 0 with h | h
    · rw [max_eq_right h] at hDpos ⊢; linarith
    · exact max_eq_left h
  rw [hDy] at hle hDpos
  have : (I.card : ℝ) * progSum g q ℓ y ≤ n * progSum g q ℓ y :=
    mul_le_mul_of_nonneg_right hIcard hDpos.le
  linarith

/- ### The balanced function of `A ⊆ [0, n)` and its transfer to `ZMod M` -/

/-- Balanced function `1_A - c·1_[0,n)` on `ℤ`, for `A ⊆ ℕ`. -/
noncomputable def bal (A : Finset ℕ) (n : ℕ) (c : ℝ) (x : ℤ) : ℝ :=
  if 0 ≤ x ∧ x < n then (if x.toNat ∈ A then 1 else 0) - c else 0

/-- The balanced function is supported on `[0, n)`. -/
lemma bal_supp (A : Finset ℕ) (n : ℕ) (c : ℝ) :
    ∀ x, x ∉ Finset.Ico (0 : ℤ) n → bal A n c x = 0 := by
  intro x hx; simp only [Finset.mem_Ico] at hx; simp [bal, hx]

/-- The balanced function takes values in `[-1, 1]` when `0 ≤ c ≤ 1`. -/
lemma abs_bal_le (A : Finset ℕ) (n : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℤ) :
    |bal A n c x| ≤ 1 := by
  unfold bal
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- A sum over the integer interval `[0, n)` equals the sum over `range n`. -/
lemma sum_Ico_int_eq_range {β : Type*} [AddCommMonoid β] (F : ℤ → β) (n : ℕ) :
    ∑ x ∈ Finset.Ico (0 : ℤ) n, F x = ∑ x ∈ Finset.range n, F x := by
  symm
  refine Finset.sum_nbij' (fun x : ℕ => (x : ℤ)) (fun x => x.toNat) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_range] at hx; simp only [Finset.mem_Ico]; omega
  · intro x hx; simp only [Finset.mem_Ico] at hx; simp only [Finset.mem_range]; omega
  · intro x _; simp
  · intro x hx; simp only [Finset.mem_Ico] at hx; simp; omega
  · intro x _; rfl

/-- Value of the balanced function at a natural number `x < n`. -/
lemma bal_natCast (A : Finset ℕ) (n : ℕ) (c : ℝ) {x : ℕ} (hx : x < n) :
    bal A n c x = (if x ∈ A then 1 else 0) - c := by
  simp [bal, hx]

/-- The balanced function `1_A - (|A| / n)` has zero sum over `[0, n)`. -/
lemma sum_bal (A : Finset ℕ) (n : ℕ) (hAn : ∀ a ∈ A, a < n) (hn : 0 < n) :
    ∑ x ∈ Finset.Ico (0 : ℤ) n, bal A n ((A.card : ℝ) / n) x = 0 := by
  rw [sum_Ico_int_eq_range]
  rw [Finset.sum_congr rfl fun x hx => bal_natCast A n _ (Finset.mem_range.mp hx)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.range n).filter (· ∈ A) = A := by
    ext a; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hAn a h, h⟩⟩
  rw [this]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp; ring

/-- **Transfer of the balanced coefficient.** For `n ≤ M`, a character `ψ = expPhase(r·/M)` of
`ZMod M`, the Fourier coefficient of `1_{A'} - c 1_{B'}` (images of `A` and `[0,n)`) equals the
integer exponential sum of the balanced function. -/
theorem fhat_bal_eq (A : Finset ℕ) (n M : ℕ) [NeZero M] (hAn : ∀ a ∈ A, a < n) (hnM : n ≤ M)
    (c : ℝ) (ψ : AddChar (ZMod M) ℂ) (r : ℕ)
    (hr : ∀ y : ℤ, ψ (y : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * (r * y / M))) :
    fhat (ind (A.image (fun a : ℕ => (a : ZMod M))) -
        (c : ℂ) • ind ((Finset.range n).image (fun a : ℕ => (a : ZMod M))) : ZMod M → ℂ) ψ =
      ∑ x ∈ Finset.Ico (0 : ℤ) n, (bal A n c x : ℂ) * expPhase ((r : ℝ) / M) x := by
  set B' := (Finset.range n).image (fun a : ℕ => (a : ZMod M))
  set A' := A.image (fun a : ℕ => (a : ZMod M))
  have hinj : Set.InjOn (fun a : ℕ => (a : ZMod M)) (Finset.range n : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_range, Set.mem_Iio] at hx hy
    simp only at hxy
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hxy
    exact hxy
  have hAB : A' ⊆ B' := by
    intro z hz; simp only [A', B', Finset.mem_image, Finset.mem_range] at hz ⊢
    obtain ⟨a, ha, rfl⟩ := hz; exact ⟨a, hAn a ha, rfl⟩
  unfold fhat
  rw [← Finset.sum_subset (Finset.subset_univ B')]
  swap
  · intro z _ hz
    have hzA : z ∉ A' := fun h => hz (hAB h)
    simp [ind, hz, hzA]
  rw [Finset.sum_image hinj, sum_Ico_int_eq_range]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxn := Finset.mem_range.mp hx
  have hxB : (x : ZMod M) ∈ B' := Finset.mem_image_of_mem _ hx
  have hxA : (x : ZMod M) ∈ A' ↔ x ∈ A := by
    constructor
    · intro h
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp h
      have : a = x := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (hAn a ha)))
        (Finset.mem_coe.mpr hx) hax
      rwa [← this]
    · intro h; exact Finset.mem_image_of_mem _ h
  rw [bal_natCast A n c hxn]
  have hψ : ψ (x : ZMod M) = expPhase ((r : ℝ) / M) (x : ℤ) := by
    have := hr (x : ℤ)
    push_cast at this
    rw [this]; unfold expPhase; congr 1; push_cast; ring
  rw [hψ]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ind, hxB, if_true]
  by_cases h : x ∈ A
  · have : (x : ZMod M) ∈ A' := hxA.mpr h
    simp [this, h]
  · have : (x : ZMod M) ∉ A' := fun h' => h (hxA.mp h')
    simp [this, h]

/-- Progression sums of the balanced function count elements of `A` on the progression. -/
lemma progSum_bal_natCast (A : Finset ℕ) (n : ℕ) (c : ℝ) {q ℓ a : ℕ} (hq : 0 < q)
    (ha : a + q * ℓ ≤ n) :
    progSum (bal A n c) q ℓ (a : ℤ) =
      ((Finset.range ℓ).filter (fun j => a + q * j ∈ A)).card - c * ℓ := by
  unfold progSum
  have : ∀ j ∈ Finset.range ℓ, bal A n c ((a : ℤ) + q * j) =
      (if a + q * j ∈ A then 1 else 0) - c := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    have : q * j < q * ℓ := Nat.mul_lt_mul_of_pos_left hj hq
    have := bal_natCast A n c (x := a + q * j) (by omega)
    push_cast at this; exact this
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

/-- **Roth density increment on a progression (integers).** Let `A ⊆ [0, n)` be 3-AP-free with
density `c = |A|/n`, let `L, ℓ ≥ 1` with `Lℓ ≤ n`, let `T = ⌊n/2⌋⌊n/4⌋`,
`η = (c³ T - |A|)/(3|A|)` and `X₀ = (ℓ η - 2π ℓ² n/(L+1))/2`. If `|A| < c³ T` and
`2Lℓ² < X₀`, then some progression `{a + q j : j < ℓ} ⊆ [0, n)` with `1 ≤ q ≤ L` contains at
least `c ℓ + (X₀ - 2Lℓ²)/n` elements of `A`. -/
theorem roth_increment (A : Finset ℕ) (n : ℕ) (hn : 0 < n) (hAn : ∀ a ∈ A, a < n)
    (hA : ThreeAPFree (A : Set ℕ)) (L ℓ : ℕ) (hL : 0 < L) (hLℓ : L * ℓ ≤ n)
    (hgain : (A.card : ℝ) < ((A.card : ℝ) / n) ^ 3 * ((n / 2 * (n / 4) : ℕ) : ℝ))
    (hX : 2 * L * ℓ ^ 2 < (ℓ * ((((A.card : ℝ) / n) ^ 3 * ((n / 2 * (n / 4) : ℕ) : ℝ) -
        A.card) / (3 * A.card)) - 2 * Real.pi * ℓ ^ 2 * n / (L + 1)) / 2) :
    ∃ a q : ℕ, 0 < q ∧ q ≤ L ∧ a + q * ℓ ≤ n ∧
      ((A.card : ℝ) / n) * ℓ + ((ℓ * ((((A.card : ℝ) / n) ^ 3 * ((n / 2 * (n / 4) : ℕ) : ℝ) -
        A.card) / (3 * A.card)) - 2 * Real.pi * ℓ ^ 2 * n / (L + 1)) / 2 - 2 * L * ℓ ^ 2) / n ≤
        ((Finset.range ℓ).filter (fun j => a + q * j ∈ A)).card := by
  set c : ℝ := (A.card : ℝ) / n with hc
  set T : ℝ := ((n / 2 * (n / 4) : ℕ) : ℝ)
  set η := (c ^ 3 * T - A.card) / (3 * A.card)
  set X₀ := (ℓ * η - 2 * Real.pi * ℓ ^ 2 * n / (L + 1)) / 2
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hApos : (0 : ℝ) < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · rw [hc, h] at hgain; simp at hgain
    · exact_mod_cast h
  have hc0 : 0 ≤ c := by positivity
  have hAle : A.card ≤ n := by
    have : A ⊆ Finset.range n := fun a ha => Finset.mem_range.mpr (hAn a ha)
    simpa using Finset.card_le_card this
  have hc1 : c ≤ 1 := by rw [hc, div_le_one hnR]; exact_mod_cast hAle
  -- the cyclic group
  set M := 2 * n + 1
  have : NeZero M := ⟨by omega⟩
  have hodd : Odd (Fintype.card (ZMod M)) := by rw [ZMod.card]; exact ⟨n, rfl⟩
  have hM : 2 * n ≤ M := by omega
  set A' := A.image (fun a : ℕ => (a : ZMod M))
  set B' := (Finset.range n).image (fun a : ℕ => (a : ZMod M))
  have hAM : ∀ a ∈ A, a < M := fun a ha => by have := hAn a ha; omega
  have hcardA : A'.card = A.card := card_image_cast_zmod hAM
  have hcardB : B'.card = n := by
    rw [card_image_cast_zmod (fun a ha => by simp at ha; omega), Finset.card_range]
  have hAB : A' ⊆ B' := by
    intro z hz; simp only [A', B', Finset.mem_image, Finset.mem_range] at hz ⊢
    obtain ⟨a, ha, rfl⟩ := hz; exact ⟨a, hAn a ha, rfl⟩
  have hA' := threeAPFree_cast_zmod hAn hM hA
  have hT := threeAPSum_ind_range_ge (by omega : n ≤ M) B' (fun x hx => Finset.mem_image_of_mem _
    (Finset.mem_range.mpr hx))
  have hc3 : 0 ≤ c ^ 3 := by positivity
  have hgain' : (A'.card : ℝ) < ((A'.card : ℝ) / B'.card) ^ 3 *
      ‖threeAPSum (ind B') (ind B') (ind B')‖ := by
    rw [hcardA, hcardB]
    exact hgain.trans_le (mul_le_mul_of_nonneg_left hT hc3)
  obtain ⟨ψ, -, hbig⟩ := exists_large_balanced_coeff' hodd hAB hA' hgain'
  rw [hcardA, hcardB] at hbig
  obtain ⟨r, hr⟩ := addChar_zmod_eq_exp ψ
  rw [fhat_bal_eq A n M hAn (by omega) _ ψ r hr] at hbig
  set E := ‖∑ x ∈ Finset.Ico (0 : ℤ) n, (bal A n c x : ℂ) * expPhase ((r : ℝ) / M) x‖
  have hηE : η ≤ E := by
    refine le_trans ?_ hbig
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hT hc3]
  -- Dirichlet
  obtain ⟨q, hq0, hqL, m, hqm⟩ := dirichlet_zmod (r : ℤ) M L hL
  push_cast at hqm
  have hqℓ : q * ℓ ≤ n := le_trans (Nat.mul_le_mul_right ℓ hqL) hLℓ
  have hδ : 2 * Real.pi * ℓ ^ 2 * |q * ((r : ℝ) / M) - m| * n ≤
      2 * Real.pi * ℓ ^ 2 * n / (L + 1) := by
    rw [div_eq_mul_one_div _ ((L : ℝ) + 1)]
    have : 0 ≤ 2 * Real.pi * ℓ ^ 2 * n := by positivity
    nlinarith
  have hqR : (q : ℝ) ≤ L := by exact_mod_cast hqL
  have hℓ2 : (0 : ℝ) ≤ ℓ ^ 2 := by positivity
  have hXX : X₀ ≤ (ℓ * E - 2 * Real.pi * ℓ ^ 2 * |q * ((r : ℝ) / M) - m| * n) / 2 := by
    have : (ℓ : ℝ) * η ≤ ℓ * E := mul_le_mul_of_nonneg_left hηE (by positivity)
    simp only [X₀]; linarith
  have hqL2 : 2 * (q : ℝ) * ℓ ^ 2 ≤ 2 * L * ℓ ^ 2 := by nlinarith
  obtain ⟨y, hy, hyD⟩ := exists_good_progression (bal A n c) n q ℓ (bal_supp A n c)
    (abs_bal_le A n hc0 hc1) (sum_bal A n hAn hn) hqℓ ((r : ℝ) / M) m (by linarith)
  simp only [Finset.mem_Ico] at hy
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, y = a := ⟨y.toNat, by omega⟩
  refine ⟨a, q, hq0, hqL, by omega, ?_⟩
  rw [progSum_bal_natCast A n c hq0 (by omega)] at hyD
  have : X₀ - 2 * L * ℓ ^ 2 ≤
      n * ((((Finset.range ℓ).filter (fun j => a + q * j ∈ A)).card : ℝ) - c * ℓ) := by
    linarith
  rw [div_le_iff₀ hnR] at *
  have h2 : (X₀ - 2 * L * ℓ ^ 2) / n ≤
      ((Finset.range ℓ).filter (fun j => a + q * j ∈ A)).card - c * ℓ := by
    rw [div_le_iff₀ hnR]; linarith
  linarith

end Erdos142Lean.Roth
