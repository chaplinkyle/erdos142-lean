/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# The mixed per-direction ledger; amortising old-width shrinks; slicing a box into slabs

Round 59 (BJ §119). In the width-vector ledger (`WidthLedger.widthRate`) a Kelley–Meka step costs
a fixed `P` (new frequencies, the paid part of the old-width shrink) plus `Q · b_j`, where
`b_j = log(1/extra shrink of the old widths)` and `Q ≍ D log 81 / log 2`. A slab step adds one
direction, leaves the old widths alone (`centred_box_eq`, `OffsetSlab`), and costs its exact
relative volume `log(1/(1 - t_j)) ≤ C_s ℓ_j`.

* `mixed_total`: `Σ s_j ≤ |J| P + (Q C₀ + C_s) U + Q Σ_{j ∈ J} b_j`;
* `mixed_budget`: if `Σ_J b_j ≤ β K` the extra is `Q β K`, so what must be shown is
  `Σ_j b_j = O(K)` (the old `R B ≤ κ K` is the case `b_j ∈ {0, B}`);
* `slab_keep_gain`: a deficit region with `F(D) ≤ t - κ/2` leaves a keep region of relative
  density `≥ 1 + κ/2`;
* `slab_count_le_of_kappa`: slab steps of gain `≥ 1 + κ/2` number at most `4U/κ`, so they fit a
  rank budget `D'` once `κ ≥ 4U/D'` (with `U ≍ u`, `D' ≍ M₀u⁵`: `κ ≳ u⁻⁴`);

* `sum_b_le_of_big_gain`: costly steps with `b_j ≤ c ℓ_j` (big gain) total `≤ c U = O(K)`;
* `slab_paid_shrink`: with `θ = 1` the paid-shrink condition holds at every `C₀`;
* `card_costly_mul_le`: if non-negative per-step costs `b_j` sum to at most `B`, at most `B / M`
  steps cost more than `M` (Markov counting).
* `costly_card_mul_le`: the density potential. Per-step log-density gains `g ≥ 0` sum to at most
  `L = log(1/α)`; steps of gain `≥ g₀` number at most `(L - Σ_{other} g) / g₀`.
* `paid_iff_increment`: a keep region of relative mass `1 - t` carrying relative density
  `1 + δ` is paid at exponent `C`, i.e. `(1 - t)^{C-1} ≤ ((1 - t)(1 + δ))^C`, iff
  `1 ≤ (1 - t)(1 + δ)^C`; so the paid exponent is `C ≥ log(1/(1 - t)) / log(1 + δ)`.
* `exists_le_ratio` (mediant): `Σ a ≤ A`, `B ≤ Σ b`, `B > 0` give an index with `B a_i ≤ A b_i`
  and `b_i > 0`. Applied to `a_j = log(1/(1 - t_j))`, `b_j = log(1 + δ_j)` along the slabs of a
  box, some single slab is paid at an exponent no larger than the whole box's.
* `prod_ratio_telescope`: the relative masses of nested slabs multiply to the box's relative mass,
  so slicing a box into slabs is cost-neutral in the mass ledger.
* `exists_factor_ge_root`: if `r` positive factors multiply to at least `1 + ε`, one factor is at
  least `(1 + ε)^{1/r}`.
-/

namespace Erdos142Lean.KelleyMeka.Amortise

open Finset

variable {ι : Type*}

theorem card_costly_mul_le (s : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (M : ℝ) :
    M * (s.filter fun i => M < c i).card ≤ ∑ i ∈ s, c i := by
  calc M * (s.filter fun i => M < c i).card = ∑ _i ∈ s.filter (fun i => M < c i), M := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ s.filter (fun i => M < c i), c i :=
        sum_le_sum fun i hi => (mem_filter.1 hi).2.le
    _ ≤ ∑ i ∈ s, c i :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hc i hi

theorem costly_card_mul_le [DecidableEq ι] (s K : Finset ι) (hK : K ⊆ s) (g : ι → ℝ)
    {L g₀ : ℝ} (hsum : ∑ i ∈ s, g i ≤ L) (hcost : ∀ i ∈ K, g₀ ≤ g i) :
    g₀ * K.card ≤ L - ∑ i ∈ s \ K, g i := by
  have hsplit : ∑ i ∈ s, g i = ∑ i ∈ s \ K, g i + ∑ i ∈ K, g i := by
    rw [sum_sdiff hK]
  have hK' : g₀ * K.card ≤ ∑ i ∈ K, g i := by
    calc g₀ * K.card = ∑ _i ∈ K, g₀ := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ K, g i := sum_le_sum hcost
  linarith

theorem paid_iff_increment {t δ : ℝ} (ht : t < 1) {C : ℕ} (hC : 1 ≤ C) :
    (1 - t) ^ (C - 1) ≤ ((1 - t) * (1 + δ)) ^ C ↔ 1 ≤ (1 - t) * (1 + δ) ^ C := by
  have hx : 0 < 1 - t := by linarith
  have e : ((1 - t) * (1 + δ)) ^ C = (1 - t) ^ (C - 1) * ((1 - t) * (1 + δ) ^ C) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hC]
  rw [e]
  have hp : 0 < (1 - t) ^ (C - 1) := pow_pos hx _
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have : (1 - t) ^ (C - 1) * ((1 - t) * (1 + δ) ^ C) < (1 - t) ^ (C - 1) * 1 :=
      mul_lt_mul_of_pos_left hlt hp
    linarith
  · intro h
    calc (1 - t) ^ (C - 1) = (1 - t) ^ (C - 1) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h hp.le

theorem exists_le_ratio (s : Finset ι) (a b : ι → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hsa : ∑ i ∈ s, a i ≤ A) (hsb : B ≤ ∑ i ∈ s, b i) :
    ∃ i ∈ s, 0 < b i ∧ B * a i ≤ A * b i := by
  by_contra hcon
  push Not at hcon
  have hle : ∀ i ∈ s, A * b i ≤ B * a i := by
    intro i hi
    rcases (hb i hi).lt_or_eq with h | h
    · exact (hcon i hi h).le
    · rw [← h, mul_zero]; exact mul_nonneg hB.le (ha i hi)
  have hpos : 0 < ∑ i ∈ s, b i := lt_of_lt_of_le hB hsb
  obtain ⟨j, hj, hbj⟩ : ∃ j ∈ s, 0 < b j := by
    by_contra h
    push Not at h
    have : ∑ i ∈ s, b i ≤ 0 := sum_nonpos h
    linarith
  have hlt : ∑ i ∈ s, A * b i < ∑ i ∈ s, B * a i :=
    sum_lt_sum hle ⟨j, hj, hcon j hj hbj⟩
  rw [← mul_sum, ← mul_sum] at hlt
  have h1 : B * ∑ i ∈ s, a i ≤ B * A := mul_le_mul_of_nonneg_left hsa hB.le
  have h2 : A * B ≤ A * ∑ i ∈ s, b i := mul_le_mul_of_nonneg_left hsb hA
  nlinarith

theorem prod_ratio_telescope (m : ℕ → ℝ) (hm : ∀ j, m j ≠ 0) (r : ℕ) :
    ∏ j ∈ range r, (m (j + 1) / m j) = m r / m 0 := by
  induction r with
  | zero => simp [hm 0]
  | succ n ih =>
    rw [prod_range_succ, ih]
    field_simp [hm n]

theorem exists_factor_ge_root (r : ℕ) (hr : 0 < r) (x : ℕ → ℝ) (hx : ∀ j ∈ range r, 0 < x j)
    {ε : ℝ} (h : 1 + ε ≤ ∏ j ∈ range r, x j) (hε : 0 < 1 + ε) :
    ∃ j ∈ range r, 1 + ε ≤ x j ^ r := by
  by_contra hcon
  push Not at hcon
  have hne : (range r).Nonempty := nonempty_range_iff.2 hr.ne'
  have hlt : ∏ j ∈ range r, x j ^ r < ∏ _j ∈ range r, (1 + ε) :=
    prod_lt_prod_of_nonempty (fun j hj => pow_pos (hx j hj) r) hcon hne
  rw [prod_pow, prod_const, card_range] at hlt
  have : (1 + ε) ^ r ≤ (∏ j ∈ range r, x j) ^ r := pow_le_pow_left₀ hε.le h r
  linarith

theorem mixed_total {K : ℕ} (s ℓ b : ℕ → ℝ) (J : Finset ℕ) {P Q C₀ Cs U : ℝ} (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hC₀ : 0 ≤ C₀) (hCs : 0 ≤ Cs)
    (hKM : ∀ j ∈ range K, j ∈ J → s j ≤ P + Q * (C₀ * ℓ j + b j))
    (hS : ∀ j ∈ range K, j ∉ J → s j ≤ Cs * ℓ j) (hℓ : ∀ j ∈ range K, 0 ≤ ℓ j)
    (hU : ∑ j ∈ range K, ℓ j ≤ U) :
    ∑ j ∈ range K, s j ≤
      J.card * P + (Q * C₀ + Cs) * U + Q * ∑ j ∈ (range K).filter (· ∈ J), b j := by
  have hstep : ∀ j ∈ range K,
      s j ≤ (if j ∈ J then P + Q * b j else 0) + (Q * C₀ + Cs) * ℓ j := by
    intro j hj
    have h0 := hℓ j hj
    by_cases hJ : j ∈ J
    · rw [if_pos hJ]; have := hKM j hj hJ; nlinarith [mul_nonneg hCs h0]
    · rw [if_neg hJ]; have := hS j hj hJ; nlinarith [mul_nonneg (mul_nonneg hQ hC₀) h0]
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero, sum_add_distrib, sum_const,
    nsmul_eq_mul, ← mul_sum]
  have hc : (((range K).filter (· ∈ J)).card : ℝ) ≤ J.card := by
    exact_mod_cast card_le_card fun j hj => (mem_filter.1 hj).2
  have hQC : 0 ≤ Q * C₀ + Cs := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hU hQC, mul_le_mul_of_nonneg_right hc hP]

theorem mixed_budget {K : ℕ} (s ℓ b : ℕ → ℝ) (J : Finset ℕ) {P Q C₀ Cs U β : ℝ} (hP : 0 ≤ P)
    (hQ : 0 ≤ Q) (hC₀ : 0 ≤ C₀) (hCs : 0 ≤ Cs)
    (hKM : ∀ j ∈ range K, j ∈ J → s j ≤ P + Q * (C₀ * ℓ j + b j))
    (hS : ∀ j ∈ range K, j ∉ J → s j ≤ Cs * ℓ j) (hℓ : ∀ j ∈ range K, 0 ≤ ℓ j)
    (hU : ∑ j ∈ range K, ℓ j ≤ U) (hb : ∑ j ∈ (range K).filter (· ∈ J), b j ≤ β * K) :
    ∑ j ∈ range K, s j ≤ J.card * P + (Q * C₀ + Cs) * U + Q * β * K := by
  have := mixed_total s ℓ b J hP hQ hC₀ hCs hKM hS hℓ hU
  have := mul_le_mul_of_nonneg_left hb hQ
  nlinarith

theorem slab_keep_gain {t F κ : ℝ} (ht0 : 0 ≤ t) (ht : t < 1) (hκ : 0 ≤ κ)
    (hF : F ≤ t - κ / 2) : 1 + κ / 2 ≤ (1 - F) / (1 - t) := by
  have hx : 0 < 1 - t := by linarith
  rw [le_div_iff₀ hx]
  nlinarith

theorem slab_count_le_of_kappa (n : ℕ) {U κ D' : ℝ} (hκ : 0 < κ) (hκ2 : κ ≤ 2)
    (h : n * Real.log (1 + κ / 2) ≤ U) (hD : 4 * U ≤ κ * D') : (n : ℝ) ≤ D' := by
  have hpos : 0 < 1 + κ / 2 := by linarith
  have hlog : κ / 4 ≤ Real.log (1 + κ / 2) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : κ / 4 ≤ 1 - (1 + κ / 2)⁻¹ := by
      rw [show 1 - (1 + κ / 2)⁻¹ = (κ / 2) / (1 + κ / 2) by field_simp; ring]
      rw [le_div_iff₀ hpos]; nlinarith
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (n : ℝ) * (κ / 4) ≤ U := le_trans (mul_le_mul_of_nonneg_left hlog hn) h
  nlinarith

/-- A slab step leaves the old widths alone (`θ = 1`); the paid-shrink condition of
`WidthStepAt`, `λ₀ (α/α′)^{C₀} ≤ θ`, then holds at every `C₀`, so `b_j = 0`. -/
theorem slab_paid_shrink {α α' lam₀ : ℝ} (hα : 0 < α) (hαα : α ≤ α')
    (hl1 : lam₀ ≤ 1) (C₀ : ℕ) : lam₀ * (α / α') ^ C₀ ≤ 1 := by
  have h1 : α / α' ≤ 1 := (div_le_one (hα.trans_le hαα)).2 hαα
  have h0 : 0 ≤ α / α' := div_nonneg hα.le (hα.le.trans hαα)
  calc lam₀ * (α / α') ^ C₀ ≤ 1 * 1 :=
        mul_le_mul hl1 (pow_le_one₀ h0 h1) (pow_nonneg h0 _) zero_le_one
    _ = 1 := one_mul 1

/-- **Big-gain costly steps pay for themselves.** If every costly step's extra shrink is at most
`c` times its own log-gain (`b_j ≤ c ℓ_j`, the moment-ladder case), the costly extras total at
most `c U`, which is `O(K)` because `U ≤ K log(1 + g_max)`. -/
theorem sum_b_le_of_big_gain {K : ℕ} (ℓ b : ℕ → ℝ) (J : Finset ℕ) {c U : ℝ} (hc : 0 ≤ c)
    (hℓ : ∀ j ∈ range K, 0 ≤ ℓ j) (hU : ∑ j ∈ range K, ℓ j ≤ U)
    (hb : ∀ j ∈ (range K).filter (· ∈ J), b j ≤ c * ℓ j) :
    ∑ j ∈ (range K).filter (· ∈ J), b j ≤ c * U := by
  calc ∑ j ∈ (range K).filter (· ∈ J), b j ≤ ∑ j ∈ (range K).filter (· ∈ J), c * ℓ j :=
        sum_le_sum hb
    _ = c * ∑ j ∈ (range K).filter (· ∈ J), ℓ j := by rw [mul_sum]
    _ ≤ c * ∑ j ∈ range K, ℓ j := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => hℓ j hj) hc
    _ ≤ c * U := mul_le_mul_of_nonneg_left hU hc

end Erdos142Lean.KelleyMeka.Amortise
