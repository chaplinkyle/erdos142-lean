/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.BigJumpBohr
import Erdos142Lean.KelleyMeka.LogLogPaid

/-!
# Relation control for Gaussian Bohr measures (`docs/BIGJUMP_GENERAL.md` §12)

* `exp_tail_le_halving`, `sum_exp_neg_sq_int_le`, `sum_piFinset_exp_eq_prod`,
  `theta_tail_le`: a lattice-free smoothing bound. If every nonzero relation `k` in a finite set
  `S ⊆ ℤⁿ` has `Σ aᵢ kᵢ² ≥ T²`, then
  `Σ_{k ∈ S, k ≠ 0} exp(-Σ aᵢ kᵢ²) ≤ exp(-T²/2) ∏ᵢ (1 + 2rᵢ/(1-rᵢ))` with `rᵢ = exp(-aᵢ/2)`.
  This is the theta-series bound behind "no short relations ⇒ the measure is smooth".
* `relation_dilate_iff`: relations are invariant under dilating all frequencies by a unit, so
  random dilations cannot remove short relations.
* `sum_coset_selfCorr_le`: coset sums of an autocorrelation are largest on the subgroup itself (the
  finite-group form of `θ_L(y) ≤ θ_L(0)`, used in the quotient-smoothing fibre bound).
* `chain_cost_le`, `chain_cost_shrink_eq`: the log-size bookkeeping. One-time costs per frequency
  (birth width, quotienting a relation) add up linearly, while shrinking every surviving frequency
  at every step adds up quadratically in the number of steps.
* `km_card_lt_exp_of_paid_supply_polylog`: the exact effect of a radius ratio of
  `(1 + log u)^(-c)` per step in the paid iteration. The `log log` becomes `c · log (1 + log u)`, so
  a `(log d)^(O(d))` loss per step is not enough to remove it.
-/

open Finset Real

namespace Erdos142Lean.CapSet.BigJump

/-! ### Smoothing bound for theta series of relations -/

/-- **Halving trick.** Off the origin, `exp(-q) ≤ exp(-T²/2) exp(-q/2)` when `q ≥ T²`. -/
theorem exp_tail_le_halving {ι : Type*} [DecidableEq ι] (S : Finset ι) (o : ι) (q : ι → ℝ)
    (T : ℝ) (hq : ∀ k ∈ S, k ≠ o → T ^ 2 ≤ q k) :
    ∑ k ∈ S.erase o, exp (-q k) ≤ exp (-(T ^ 2 / 2)) * ∑ k ∈ S, exp (-(q k / 2)) := by
  rw [mul_sum]
  calc ∑ k ∈ S.erase o, exp (-q k) ≤ ∑ k ∈ S.erase o, exp (-(T ^ 2 / 2)) * exp (-(q k / 2)) := by
        refine sum_le_sum fun k hk => ?_
        rw [← exp_add]
        refine exp_le_exp.2 ?_
        have := hq k (mem_of_mem_erase hk) (ne_of_mem_erase hk)
        linarith
    _ ≤ ∑ k ∈ S, exp (-(T ^ 2 / 2)) * exp (-(q k / 2)) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity

/-- Geometric bound on a one-sided Gaussian sum over distinct positive integers. -/
lemma sum_exp_pos_le (a : ℝ) (ha : 0 < a) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) :
    ∑ n ∈ S, exp (-(a * (n : ℝ) ^ 2)) ≤ exp (-a) / (1 - exp (-a)) := by
  set r := exp (-a)
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hle : ∀ n ∈ S, exp (-(a * (n : ℝ) ^ 2)) ≤ r ^ n := fun n hn => by
    rw [← exp_nat_mul]
    refine exp_le_exp.2 ?_
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hS n hn
    have h2 : a * n ≤ a * n ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) ha.le
    linarith
  calc ∑ n ∈ S, exp (-(a * (n : ℝ) ^ 2)) ≤ ∑ n ∈ S, r ^ n := sum_le_sum hle
    _ ≤ ∑ n ∈ Ico 1 (S.sup id + 1), r ^ n := by
        refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => by positivity
        rw [mem_Ico]
        exact ⟨hS n hn, Nat.lt_succ_of_le (le_sup (f := id) hn)⟩
    _ ≤ r ^ 1 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
    _ = r / (1 - r) := by rw [pow_one]

/-- **One-dimensional theta bound.** For any finite `S ⊆ ℤ` and `a > 0`,
`Σ_{m ∈ S} exp(-a m²) ≤ 1 + 2r/(1-r)` with `r = exp(-a)`. -/
theorem sum_exp_neg_sq_int_le (a : ℝ) (ha : 0 < a) (S : Finset ℤ) :
    ∑ m ∈ S, exp (-(a * (m : ℝ) ^ 2)) ≤ 1 + 2 * (exp (-a) / (1 - exp (-a))) := by
  set f : ℤ → ℝ := fun m => exp (-(a * (m : ℝ) ^ 2))
  have hpos : ∀ T : Finset ℤ, (∀ m ∈ T, m ≠ 0) →
      (∀ x ∈ T, ∀ y ∈ T, x.natAbs = y.natAbs → x = y) →
      ∑ m ∈ T, f m ≤ exp (-a) / (1 - exp (-a)) := fun T hT hinj => by
    calc ∑ m ∈ T, f m = ∑ n ∈ T.image (fun m : ℤ => m.natAbs), exp (-(a * (n : ℝ) ^ 2)) := by
          rw [sum_image fun x hx y hy h => hinj x hx y hy h]
          refine sum_congr rfl fun m _ => ?_
          simp only [f, Nat.cast_natAbs, Int.cast_abs, sq_abs]
      _ ≤ _ := sum_exp_pos_le a ha _ fun n hn => by
          obtain ⟨m, hm, rfl⟩ := mem_image.1 hn
          exact Int.natAbs_pos.2 (hT m hm)
  have h0 : ∑ m ∈ S.filter (· = 0), f m ≤ 1 := by
    calc ∑ m ∈ S.filter (· = 0), f m ≤ ∑ m ∈ ({0} : Finset ℤ), f m :=
          sum_le_sum_of_subset_of_nonneg (fun m hm => by
            simp only [mem_filter] at hm; simp [hm.2]) fun _ _ _ => (exp_pos _).le
      _ = 1 := by simp [f]
  have hsame : ∀ x y : ℤ, x.natAbs = y.natAbs → (0 < x ↔ 0 < y) → x = y := fun x y h hs => by
    rcases Int.natAbs_eq_natAbs_iff.1 h with h | h
    · exact h
    · subst h; omega
  have hP := hpos ((S.filter (¬ · = 0)).filter (0 < ·))
    (fun m hm => by simp only [mem_filter] at hm; exact hm.1.2)
    (fun x hx y hy h => by
      simp only [mem_filter] at hx hy; exact hsame x y h ⟨fun _ => hy.2, fun _ => hx.2⟩)
  have hN := hpos ((S.filter (¬ · = 0)).filter (¬ 0 < ·))
    (fun m hm => by simp only [mem_filter] at hm; exact hm.1.2)
    (fun x hx y hy h => by
      simp only [mem_filter] at hx hy
      exact hsame x y h ⟨fun h' => absurd h' hx.2, fun h' => absurd h' hy.2⟩)
  rw [← sum_filter_add_sum_filter_not S (· = 0),
    ← sum_filter_add_sum_filter_not (S.filter (¬ · = 0)) (0 < ·)]
  linarith

/-- Box sums of a diagonal Gaussian factor over coordinates. -/
theorem sum_piFinset_exp_eq_prod {n : ℕ} (a : Fin n → ℝ) (B : Fin n → Finset ℤ) :
    ∑ k ∈ Fintype.piFinset B, exp (-∑ i, a i * (k i : ℝ) ^ 2) =
      ∏ i, ∑ m ∈ B i, exp (-(a i * (m : ℝ) ^ 2)) := by
  rw [prod_univ_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_neg_distrib, exp_sum]

/-- **Theta-series smoothing bound.** If every nonzero `k` in a finite set `S ⊆ ℤⁿ` of relations
has weighted length `Σ aᵢ kᵢ² ≥ T²`, the off-origin theta sum is at most
`exp(-T²/2) ∏ᵢ (1 + 2rᵢ/(1-rᵢ))`, `rᵢ = exp(-aᵢ/2)`. So `θ_S(0) ≤ 1 + ε` once
`T² ≥ 2 (Σᵢ log(1 + 2rᵢ/(1-rᵢ)) + log(1/ε))`: no lattice reduction is needed. -/
theorem theta_tail_le {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i) (S : Finset (Fin n → ℤ))
    (T : ℝ) (hT : ∀ k ∈ S, k ≠ 0 → T ^ 2 ≤ ∑ i, a i * (k i : ℝ) ^ 2) :
    ∑ k ∈ S.erase 0, exp (-∑ i, a i * (k i : ℝ) ^ 2) ≤
      exp (-(T ^ 2 / 2)) * ∏ i, (1 + 2 * (exp (-(a i / 2)) / (1 - exp (-(a i / 2))))) := by
  refine (exp_tail_le_halving S 0 (fun k => ∑ i, a i * (k i : ℝ) ^ 2) T hT).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  set B : Fin n → Finset ℤ := fun i => S.image (fun k => k i)
  have hsub : S ⊆ Fintype.piFinset B := fun k hk =>
    Fintype.mem_piFinset.2 fun i => mem_image.2 ⟨k, hk, rfl⟩
  calc ∑ k ∈ S, exp (-((∑ i, a i * (k i : ℝ) ^ 2) / 2))
      ≤ ∑ k ∈ Fintype.piFinset B, exp (-∑ i, (a i / 2) * (k i : ℝ) ^ 2) := by
        refine (sum_le_sum fun k _ => le_of_eq ?_).trans
          (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (exp_pos _).le)
        congr 1; rw [sum_div]; congr 1; refine sum_congr rfl fun i _ => by ring
    _ = ∏ i, ∑ m ∈ B i, exp (-((a i / 2) * (m : ℝ) ^ 2)) := sum_piFinset_exp_eq_prod _ B
    _ ≤ ∏ i, (1 + 2 * (exp (-(a i / 2)) / (1 - exp (-(a i / 2))))) :=
        prod_le_prod (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le)
          fun i _ => sum_exp_neg_sq_int_le (a i / 2) (by linarith [ha i]) (B i)

/-! ### Dilations do not change relations -/

/-- **Random dilations cannot remove relations.** Multiplying every frequency by a unit `t` leaves
the set of integer relations `Σ kᵢ γᵢ = 0` unchanged. -/
theorem relation_dilate_iff {R ι : Type*} [CommRing R] [Fintype ι] (γ : ι → R) (k : ι → ℤ)
    {t : R} (ht : IsUnit t) :
    ∑ i, k i • (t * γ i) = 0 ↔ ∑ i, k i • γ i = 0 := by
  have h : ∑ i, k i • (t * γ i) = t * ∑ i, k i • γ i := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; simp only [zsmul_eq_mul]; ring
  rw [h, ht.mul_right_eq_zero]

/-! ### Coset sums of autocorrelations -/

section Coset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The autocorrelation of the indicator of a subgroup is `|H|` times the indicator. -/
lemma selfCorr_indicator (H : AddSubgroup G) [DecidablePred (· ∈ H)] (x : G) :
    selfCorr (fun y => if y ∈ H then (1 : ℝ) else 0) x =
      if x ∈ H then ((univ.filter (· ∈ H)).card : ℝ) else 0 := by
  unfold selfCorr
  split_ifs with hx
  · rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ H
    · simp [hy, H.add_mem hy hx]
    · simp [hy]
  · refine sum_eq_zero fun y _ => ?_
    by_cases hy : y ∈ H
    · have : y + x ∉ H := fun h => hx (by simpa using H.sub_mem h hy)
      simp [hy, this]
    · simp [hy]

/-- **Coset sums of an autocorrelation peak at the subgroup.** For real `g` and a subgroup `H`,
`Σ_{x ∈ H} (g ∘ g)(x + s) ≤ Σ_{x ∈ H} (g ∘ g)(x)`: the finite analogue of `θ_L(y) ≤ θ_L(0)`. -/
theorem sum_coset_selfCorr_le (H : AddSubgroup G) [DecidablePred (· ∈ H)] (g : G → ℝ) (s : G) :
    ∑ x ∈ univ.filter (· ∈ H), selfCorr g (x + s) ≤ ∑ x ∈ univ.filter (· ∈ H), selfCorr g x := by
  have key := sum_selfCorr_mul_shift_le g (fun y => if y ∈ H then (1 : ℝ) else 0) s
  simp only [selfCorr_indicator] at key
  set c : ℝ := ((univ.filter (· ∈ H)).card : ℝ)
  have hc : 0 < c := by
    have : (0 : G) ∈ univ.filter (· ∈ H) := by simp [H.zero_mem]
    exact Nat.cast_pos.2 (card_pos.2 ⟨0, this⟩)
  have hL : ∑ x, selfCorr g x * (if x - s ∈ H then c else 0) =
      c * ∑ x ∈ univ.filter (· ∈ H), selfCorr g (x + s) := by
    rw [mul_sum, sum_filter]
    rw [← Equiv.sum_comp (Equiv.addRight s)]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    split_ifs <;> ring
  have hR : ∑ x, selfCorr g x * (if x ∈ H then c else 0) =
      c * ∑ x ∈ univ.filter (· ∈ H), selfCorr g x := by
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hL, hR] at key
  exact le_of_mul_le_mul_left key hc

end Coset

/-! ### Log-size bookkeeping of a refinement chain -/

/-- **One-time costs are linear, uniform shrinking is quadratic.** Step `i < s` adds `M i`
frequencies at birth cost `b` each, quotients `r i` dimensions at cost `t` each, and shrinks each of
the `≤ Σ_{j<i} M j` surviving frequencies at cost `κ`. The total log-size cost is at most
`(b + t) Σ M + κ s Σ M`, given `Σ r ≤ Σ M`. -/
theorem chain_cost_le (s : ℕ) (M r : ℕ → ℕ) (b t κ : ℝ) (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (hr : ∑ i ∈ range s, r i ≤ ∑ i ∈ range s, M i) :
    ∑ i ∈ range s, ((M i : ℝ) * b + (r i : ℝ) * t + κ * ∑ j ∈ range i, (M j : ℝ)) ≤
      (b + t) * ∑ i ∈ range s, (M i : ℝ) + κ * s * ∑ i ∈ range s, (M i : ℝ) := by
  have hrR : (∑ i ∈ range s, (r i : ℝ)) ≤ ∑ i ∈ range s, (M i : ℝ) := by exact_mod_cast hr
  have hpart : ∀ i ∈ range s, ∑ j ∈ range i, (M j : ℝ) ≤ ∑ j ∈ range s, (M j : ℝ) :=
    fun i hi => sum_le_sum_of_subset_of_nonneg
      (fun j hj => mem_range.2 (lt_of_lt_of_le (mem_range.1 hj) (mem_range.1 hi).le))
      fun _ _ _ => Nat.cast_nonneg _
  have h3 : ∑ i ∈ range s, κ * ∑ j ∈ range i, (M j : ℝ) ≤
      ∑ _i ∈ range s, κ * ∑ j ∈ range s, (M j : ℝ) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpart i hi) hκ
  rw [sum_const, card_range, nsmul_eq_mul] at h3
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
  have h2 : (∑ i ∈ range s, (r i : ℝ)) * t ≤ (∑ i ∈ range s, (M i : ℝ)) * t :=
    mul_le_mul_of_nonneg_right hrR ht
  nlinarith

/-- With `M` new frequencies per step and no quotienting, shrinking all surviving frequencies by a
factor `e^(-κ)` per step costs exactly `κ M s(s-1)/2`: quadratic in the number of steps. -/
theorem chain_cost_shrink_eq (s M : ℕ) (κ : ℝ) :
    ∑ i ∈ range s, κ * ∑ _j ∈ range i, (M : ℝ) = κ * M * ((s * (s - 1) / 2 : ℕ) : ℝ) := by
  simp only [sum_const, card_range, nsmul_eq_mul]
  rw [← Finset.sum_range_id s, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => by ring

/-! ### A polylogarithmic radius loss per step -/

open Erdos142Lean.KelleyMeka in
/-- **`(log d)^(O(d))` per step is not enough.** If every step has radius ratio at least
`λ₀ = (1 + log u)^(-c)`, the paid iteration gives
`|G| < exp(10⁶⁰ (a+1)(1 + c log(1 + log u) + C₀) u^(a+2))`. Compared with a constant `λ₀`, the
extra factor is `c · log(1 + log u)`, an iterated logarithm of `log |G|`, not a constant. -/
theorem km_card_lt_exp_of_paid_supply_polylog {G : Type*} [AddCommGroup G] [Fintype G]
    (a ℓ M J C₀ c : ℕ) (hJ0 : 0 < J) {lam : ℝ}
    (hM : (M : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ a)
    (hJ : (J : ℝ) ≤ 72002 * (((kmIt ℓ + 1) * M : ℕ) : ℝ))
    (hlam : (1 + log ((ℓ : ℝ) + 1)) ^ (-(c : ℝ)) ≤ lam) (hlam1 : lam ≤ 1)
    (hsup : KmStepSupplyPaid (G := G) ℓ M ((kmIt ℓ + 1) * M) J C₀ lam)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp (10 ^ 60 * ((a : ℝ) + 1) *
      (1 + c * log (1 + log ((ℓ : ℝ) + 1)) + C₀) * ((ℓ : ℝ) + 1) ^ (a + 2)) := by
  have hu : (1 : ℝ) ≤ (ℓ : ℝ) + 1 := by have : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ; linarith
  have hb : (1 : ℝ) ≤ 1 + log ((ℓ : ℝ) + 1) := by have := log_nonneg hu; linarith
  have hb0 : (0 : ℝ) < 1 + log ((ℓ : ℝ) + 1) := by linarith
  have hl0 : 0 < (1 + log ((ℓ : ℝ) + 1)) ^ (-(c : ℝ)) := rpow_pos_of_pos hb0 _
  have h := km_card_lt_exp_of_paid_supply a ℓ M J C₀ hJ0 hl0 hM hJ hlam hlam1 hsup A hA hdens
  have hlog : log (1 / (1 + log ((ℓ : ℝ) + 1)) ^ (-(c : ℝ))) =
      c * log (1 + log ((ℓ : ℝ) + 1)) := by
    rw [one_div, ← rpow_neg hb0.le, neg_neg, log_rpow hb0]
  rwa [hlog] at h

end Erdos142Lean.CapSet.BigJump
