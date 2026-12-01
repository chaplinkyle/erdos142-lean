/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The density-increment Gaussian local Chang iteration (`docs/BIGJUMP_GENERAL.md` §17)

Finite skeleton of the §17 iteration.

* `ReachIn`, `exists_terminal_reachIn`, `iter_count_le`: **termination.** If every refinable
  state has a successor whose potential is larger by the factor `1 + κ`, and potentials are
  `≤ 1`, then from a state of potential `≥ ξ` a non-refinable state is reached in `m` steps
  with `ξ (1+κ)^m ≤ 1`, so `m ≤ 2 log(1/ξ)/κ` when `κ ≤ 1`.
* `exists_phase_gain`: **best phase.** If `0 ≤ U ≤ Z ≤ M` over a finite set of phases,
  `Σ U = ξ Σ Z` and the defect `Σ (U − ξ Z)²` exceeds `2 ξ² M s Σ Z` (`0 ≤ s ≤ 1`), then some
  phase has `U > ξ(1+s) Z`. There is no `L^∞`-to-`L¹` loss in `ξ`.
* `exists_short_of_mass`, `one_sub_le_exp_neg`: **final radius.** A coset carrying Gaussian
  mass `≥ τ`, with half-weight mass `≤ Θ`, has a point with `q ≤ 2 log(Θ/τ)`; and
  `c² R² ≤ ν` gives `exp(−c² R²) ≥ 1 − ν`.
* `IsPeriodSet`, `isPeriodSet_mono`, `avg_period_le`, `card_good_ge`: **the per-element
  interface.** Per-element almost periods pass to subsets and to every probability measure on
  them (Jensen, any `p`); an averaged defect gives a per-element set by Markov.
* `prod_const_shrink_ge`: constant shrink `c` per step gives total shrink `≥ c^K`.
-/

open Finset Real

namespace Erdos142Lean.CapSet.BigJump

/-! ### Termination of the refinement iteration -/

/-- `ReachIn R m s t`: `t` is reached from `s` by exactly `m` steps of `R`. -/
def ReachIn {σ : Type*} (R : σ → σ → Prop) : ℕ → σ → σ → Prop
  | 0, s, t => s = t
  | m + 1, s, t => ∃ u, R s u ∧ ReachIn R m u t

/-- **Iteration skeleton.** Each refinable (`bad`) state has an `R`-successor with potential
larger by `1 + κ`; potentials are `≤ 1`. Starting from potential `≥ ξ`, if `(1+κ)^n ξ > 1`
then a non-refinable state is reached in `m < n` steps, with potential `≥ ξ (1+κ)^m`. -/
theorem exists_terminal_reachIn {σ : Type*} (R : σ → σ → Prop) (bad : σ → Prop) (P : σ → ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hP1 : ∀ s, P s ≤ 1)
    (hstep : ∀ s, bad s → ∃ t, R s t ∧ (1 + κ) * P s ≤ P t) :
    ∀ (n : ℕ) (s : σ) (ξ : ℝ), 0 ≤ ξ → ξ ≤ P s → 1 < (1 + κ) ^ n * ξ →
      ∃ m < n, ∃ t, ReachIn R m s t ∧ ¬ bad t ∧ ξ * (1 + κ) ^ m ≤ P t := by
  intro n
  induction n with
  | zero =>
    intro s ξ _ hξ h1
    simp only [pow_zero, one_mul] at h1
    linarith [hP1 s]
  | succ n ih =>
    intro s ξ hξ0 hξ h1
    by_cases hb : bad s
    · obtain ⟨t, hR, ht⟩ := hstep s hb
      have h1' : 1 < (1 + κ) ^ n * ((1 + κ) * ξ) := by
        rw [pow_succ] at h1; linarith
      obtain ⟨m, hm, u, hu, hnb, hPu⟩ :=
        ih t ((1 + κ) * ξ) (by positivity)
          (le_trans (mul_le_mul_of_nonneg_left hξ (by linarith)) ht) h1'
      refine ⟨m + 1, by omega, u, ⟨t, hR, hu⟩, hnb, ?_⟩
      rw [pow_succ]; linarith
    · exact ⟨0, by omega, s, rfl, hb, by simpa using hξ⟩

/-- **Step count.** If `0 < ξ`, `0 < κ` and `ξ (1+κ)^m ≤ 1`, then
`m log(1+κ) ≤ log(1/ξ)`; and `m ≤ 2 log(1/ξ)/κ` when also `κ ≤ 1`. -/
theorem iter_count_le {ξ κ : ℝ} (m : ℕ) (hξ : 0 < ξ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (h : ξ * (1 + κ) ^ m ≤ 1) :
    (m : ℝ) * log (1 + κ) ≤ log (1 / ξ) ∧ (m : ℝ) ≤ 2 * log (1 / ξ) / κ := by
  have hpos : 0 < ξ * (1 + κ) ^ m := by positivity
  have h1 : (m : ℝ) * log (1 + κ) ≤ log (1 / ξ) := by
    have := Real.log_le_log hpos h
    rw [Real.log_mul hξ.ne' (by positivity), Real.log_pow, Real.log_one] at this
    rw [one_div, Real.log_inv]; linarith
  refine ⟨h1, ?_⟩
  have hlog : κ / 2 ≤ log (1 + κ) := by
    have h2 : log (1 / (1 + κ)) ≤ 1 / (1 + κ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [one_div, Real.log_inv] at h2
    have h3 : 1 / (1 + κ) - 1 = -(κ / (1 + κ)) := by field_simp; ring
    have h4 : κ / 2 ≤ κ / (1 + κ) := div_le_div_of_nonneg_left hκ.le (by linarith) (by linarith)
    rw [one_div] at h3
    linarith
  rw [le_div_iff₀ hκ]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-! ### Best phase -/

/-- **Best-phase increment.** Over a finite set of phases, let `0 ≤ U ≤ Z ≤ M` with
`Σ U = ξ Σ Z` (`ξ > 0`). If `2 ξ² M s Σ Z < Σ (U − ξ Z)²` for some `0 ≤ s ≤ 1`, then some phase
has `Z > 0` and `ξ (1 + s) Z < U`: the relative density goes up by the factor `1 + s`. -/
theorem exists_phase_gain {α : Type*} [Fintype α] (U Z : α → ℝ) {ξ M s : ℝ} (hξ : 0 < ξ)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hU : ∀ a, 0 ≤ U a) (hUZ : ∀ a, U a ≤ Z a)
    (hZM : ∀ a, Z a ≤ M) (hsum : ∑ a, U a = ξ * ∑ a, Z a)
    (hD : 2 * ξ ^ 2 * M * s * ∑ a, Z a < ∑ a, (U a - ξ * Z a) ^ 2) :
    ∃ a, 0 < Z a ∧ ξ * (1 + s) * Z a < U a := by
  by_contra hcon
  push Not at hcon
  have hup : ∀ a, U a - ξ * Z a ≤ s * ξ * Z a := by
    intro a
    by_cases hz : 0 < Z a
    · nlinarith [hcon a hz]
    · have hZa : Z a = 0 := le_antisymm (not_lt.mp hz) ((hU a).trans (hUZ a))
      have hUa : U a = 0 := le_antisymm (hZa ▸ hUZ a) (hU a)
      rw [hZa, hUa]; simp
  have hZ0 : ∀ a, 0 ≤ Z a := fun a => (hU a).trans (hUZ a)
  have hpt : ∀ a, (U a - ξ * Z a) ^ 2 ≤
      ξ * M * (2 * max (U a - ξ * Z a) 0 - (U a - ξ * Z a)) := by
    intro a
    have hlo : -(ξ * Z a) ≤ U a - ξ * Z a := by linarith [hU a]
    have hhi : U a - ξ * Z a ≤ ξ * Z a := by
      have := hup a; nlinarith [hZ0 a]
    have hZM' : ξ * Z a ≤ ξ * M := mul_le_mul_of_nonneg_left (hZM a) hξ.le
    rcases le_total 0 (U a - ξ * Z a) with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; nlinarith
  have hmax : ∀ a, max (U a - ξ * Z a) 0 ≤ s * ξ * Z a := fun a =>
    max_le (hup a) (by have := hZ0 a; positivity)
  have hsum0 : ∑ a, (U a - ξ * Z a) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, hsum]; ring
  have hM0 : 0 ≤ M := by
    rcases isEmpty_or_nonempty α with hα | ⟨⟨b⟩⟩
    · simp at hD
    · exact (hZ0 b).trans (hZM b)
  have hbound : ∑ a, (U a - ξ * Z a) ^ 2 ≤ 2 * ξ ^ 2 * M * s * ∑ a, Z a := by
    calc ∑ a, (U a - ξ * Z a) ^ 2
        ≤ ∑ a, ξ * M * (2 * max (U a - ξ * Z a) 0 - (U a - ξ * Z a)) :=
          sum_le_sum fun a _ => hpt a
      _ = ξ * M * (2 * ∑ a, max (U a - ξ * Z a) 0) := by
          rw [← mul_sum, sum_sub_distrib, hsum0, ← mul_sum, sub_zero]
      _ ≤ ξ * M * (2 * ∑ a, s * ξ * Z a) :=
          mul_le_mul_of_nonneg_left
            (by linarith [sum_le_sum (fun a (_ : a ∈ univ) => hmax a)])
            (mul_nonneg hξ.le hM0)
      _ = 2 * ξ ^ 2 * M * s * ∑ a, Z a := by rw [← mul_sum]; ring
  linarith

/-! ### Final radius -/

/-- **Short point from Gaussian mass.** If `Σ_{k∈F} e^{−q k} ≥ τ > 0` and
`Σ_{k∈F} e^{−q k / 2} ≤ Θ`, some `k ∈ F` has `q k ≤ 2 log(Θ/τ)`. -/
theorem exists_short_of_mass {ι : Type*} (F : Finset ι) (q : ι → ℝ) {τ Θ : ℝ} (hτ : 0 < τ)
    (hmass : τ ≤ ∑ k ∈ F, exp (-q k)) (hhalf : ∑ k ∈ F, exp (-(q k / 2)) ≤ Θ) :
    ∃ k ∈ F, q k ≤ 2 * log (Θ / τ) := by
  by_contra hcon
  push Not at hcon
  have hF : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hmass; linarith
  have hΘ : 0 < Θ := lt_of_lt_of_le (sum_pos (fun _ _ => exp_pos _) hF) hhalf
  have hpt : ∀ k ∈ F, exp (-q k) < τ / Θ * exp (-(q k / 2)) := by
    intro k hk
    have h1 : log (Θ / τ) < q k / 2 := by linarith [hcon k hk]
    have h2 : exp (-(q k / 2)) < τ / Θ := by
      rw [← exp_log (div_pos hτ hΘ), exp_lt_exp, Real.log_div hτ.ne' hΘ.ne',
        Real.log_div hΘ.ne' hτ.ne'] at *
      linarith
    have h3 : exp (-q k) = exp (-(q k / 2)) * exp (-(q k / 2)) := by
      rw [← exp_add]; ring_nf
    rw [h3]
    exact mul_lt_mul_of_pos_right h2 (exp_pos _)
  have := sum_lt_sum_of_nonempty hF hpt
  rw [← mul_sum] at this
  have h4 : τ / Θ * ∑ k ∈ F, exp (-(q k / 2)) ≤ τ := by
    calc τ / Θ * ∑ k ∈ F, exp (-(q k / 2)) ≤ τ / Θ * Θ :=
          mul_le_mul_of_nonneg_left hhalf (div_pos hτ hΘ).le
      _ = τ := div_mul_cancel₀ τ hΘ.ne'
  linarith

/-- `c² R² ≤ ν` gives `exp(−c² R²) ≥ 1 − ν`: a dual ball of radius `R` is captured with
defect `ν` after shrinking every width by `c`. -/
theorem one_sub_le_exp_neg {c R ν : ℝ} (h : c ^ 2 * R ^ 2 ≤ ν) :
    1 - ν ≤ exp (-(c ^ 2 * R ^ 2)) := by
  have := add_one_le_exp (-(c ^ 2 * R ^ 2)); linarith

/-! ### The per-element almost-periodicity interface -/

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `X` is a set of **per-element** `(ε, p)`-almost periods of `F` in `L^p(w)`. -/
def IsPeriodSet (w F : G → ℝ) (p : ℕ) (ε : ℝ) (X : Finset G) : Prop :=
  ∀ t ∈ X, ∑ x, w x * |F (x + t) - F x| ^ p ≤ ε ^ p

/-- Per-element almost periods pass to subsets. -/
theorem isPeriodSet_mono {w F : G → ℝ} {p : ℕ} {ε : ℝ} {X Y : Finset G} (hY : Y ⊆ X)
    (hX : IsPeriodSet w F p ε X) : IsPeriodSet w F p ε Y := fun t ht => hX t (hY ht)

/-- **Every probability measure on per-element periods averages to a period.** If each
`τ i` (`i ∈ T`) is an `(ε, p)`-almost period in `L^p(w)` (`w ≥ 0`, any `p : ℕ`) and `wt` is a
probability on `T`, then `Σ_x w(x) |Σ_i wt(i) F(x + τ i) − F x|^p ≤ ε^p`. With `T = Fin k → G`,
`τ = Σ`, and `wt = μ^{⊗k}` this is the `k`-fold convolution `μ^{(k)}` of any probability `μ`
on `X` whose `k`-fold sums are periods. -/
theorem avg_period_le {ι : Type*} (T : Finset ι) (wt : ι → ℝ) (τ : ι → G) (w F : G → ℝ)
    {p : ℕ} {ε : ℝ} (hw : ∀ x, 0 ≤ w x) (hwt : ∀ i ∈ T, 0 ≤ wt i)
    (hwt1 : ∑ i ∈ T, wt i = 1)
    (hper : ∀ i ∈ T, ∑ x, w x * |F (x + τ i) - F x| ^ p ≤ ε ^ p) :
    ∑ x, w x * |∑ i ∈ T, wt i * F (x + τ i) - F x| ^ p ≤ ε ^ p := by
  have hpt : ∀ x, |∑ i ∈ T, wt i * F (x + τ i) - F x| ^ p ≤
      ∑ i ∈ T, wt i * |F (x + τ i) - F x| ^ p := by
    intro x
    have heq : ∑ i ∈ T, wt i * F (x + τ i) - F x = ∑ i ∈ T, wt i * (F (x + τ i) - F x) := by
      simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, hwt1, one_mul]
    rw [heq]
    calc |∑ i ∈ T, wt i * (F (x + τ i) - F x)| ^ p
        ≤ (∑ i ∈ T, wt i * |F (x + τ i) - F x|) ^ p := by
          gcongr
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i hi => ?_))
          rw [abs_mul, abs_of_nonneg (hwt i hi)]
      _ ≤ ∑ i ∈ T, wt i * |F (x + τ i) - F x| ^ p :=
          (convexOn_pow p).map_sum_le hwt hwt1 (fun i _ => abs_nonneg _)
  calc ∑ x, w x * |∑ i ∈ T, wt i * F (x + τ i) - F x| ^ p
      ≤ ∑ x, w x * ∑ i ∈ T, wt i * |F (x + τ i) - F x| ^ p :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw x)
    _ = ∑ i ∈ T, wt i * ∑ x, w x * |F (x + τ i) - F x| ^ p := by
        simp_rw [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by ring
    _ ≤ ∑ i ∈ T, wt i * ε ^ p :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hper i hi) (hwt i hi)
    _ = ε ^ p := by rw [← sum_mul, hwt1, one_mul]

omit [AddCommGroup G] in
/-- **Markov: averaged defect gives per-element periods.** If `Σ_t ν(t) d(t) ≤ δ` with
`ν, d ≥ 0`, then the good set `{d ≤ 2δ/ν₀}` has `ν`-mass `≥ Σ ν − ν₀/2`. -/
theorem card_good_ge (ν d : G → ℝ) {δ ν₀ : ℝ} (hν : ∀ t, 0 ≤ ν t) (hd : ∀ t, 0 ≤ d t)
    (hν₀ : 0 < ν₀) (havg : ∑ t, ν t * d t ≤ δ) [DecidablePred fun t => d t ≤ 2 * δ / ν₀] :
    ∑ t, ν t - ν₀ / 2 ≤ ∑ t ∈ univ.filter (fun t => d t ≤ 2 * δ / ν₀), ν t := by
  set S := univ.filter (fun t => d t ≤ 2 * δ / ν₀)
  have hsplit := sum_filter_add_sum_filter_not univ (fun t => d t ≤ 2 * δ / ν₀) ν
  have hδ : 0 ≤ δ := (sum_nonneg fun t _ => mul_nonneg (hν t) (hd t)).trans havg
  have hbad : 2 * δ / ν₀ * ∑ t ∈ univ.filter (fun t => ¬ d t ≤ 2 * δ / ν₀), ν t ≤ δ := by
    calc 2 * δ / ν₀ * ∑ t ∈ univ.filter (fun t => ¬ d t ≤ 2 * δ / ν₀), ν t
        = ∑ t ∈ univ.filter (fun t => ¬ d t ≤ 2 * δ / ν₀), 2 * δ / ν₀ * ν t := mul_sum _ _ _
      _ ≤ ∑ t ∈ univ.filter (fun t => ¬ d t ≤ 2 * δ / ν₀), ν t * d t := by
          refine sum_le_sum fun t ht => ?_
          rw [mem_filter] at ht
          nlinarith [hν t, not_le.mp ht.2]
      _ ≤ ∑ t, ν t * d t :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun t _ _ => mul_nonneg (hν t) (hd t)
      _ ≤ δ := havg
  by_cases hδ0 : δ = 0
  · -- every `t` with `ν t > 0` has `d t = 0`
    have : ∑ t ∈ univ.filter (fun t => ¬ d t ≤ 2 * δ / ν₀), ν t = 0 := by
      refine sum_eq_zero fun t ht => ?_
      rw [mem_filter, hδ0] at ht
      have hdpos : 0 < d t := by simp at ht; linarith
      have : ν t * d t ≤ 0 := by
        rw [← hδ0]
        exact le_trans (single_le_sum (f := fun t => ν t * d t)
          (fun t _ => mul_nonneg (hν t) (hd t)) (mem_univ t)) havg
      nlinarith [hν t]
    linarith
  · have hδp : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    have hc : 0 < 2 * δ / ν₀ := by positivity
    have : ∑ t ∈ univ.filter (fun t => ¬ d t ≤ 2 * δ / ν₀), ν t ≤ ν₀ / 2 := by
      rw [← mul_le_mul_iff_of_pos_left hc]
      calc 2 * δ / ν₀ * _ ≤ δ := hbad
        _ = 2 * δ / ν₀ * (ν₀ / 2) := by field_simp
    linarith

/-! ### Shrink bookkeeping -/

/-- **Constant shrink per step.** If each of `K` steps shrinks a width by `x j ≥ c ≥ 0`, the
total shrink is `≥ c^K`: a paid step with `C₀ = 0` and `λ₀ = c`. -/
theorem prod_const_shrink_ge {K : ℕ} {c : ℝ} (x : ℕ → ℝ) (hc : 0 ≤ c)
    (hx : ∀ j < K, c ≤ x j) : c ^ K ≤ ∏ j ∈ range K, x j := by
  calc c ^ K = ∏ _j ∈ range K, c := by rw [prod_const, card_range]
    _ ≤ ∏ j ∈ range K, x j :=
        prod_le_prod (fun _ _ => hc) fun j hj => hx j (mem_range.mp hj)

end Erdos142Lean.CapSet.BigJump
