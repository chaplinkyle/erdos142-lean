/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.RadiusLedger
import Erdos142Lean.KelleyMeka.SiftCase

/-!
# Two-tier radius budgets and exact Cotlar decay bounds (`docs/BIGJUMP_GENERAL.md` §129)

This file formalises the two main structural reductions from Round 69:

1. **Two-tier / giant-step radius budgets** (§128(7) angles #1 and #8, building on `RadiusLedger`):
   - `two_tier_radius_budget`: if calls split into cheap steps (`c j ≤ a * g j`) and costly steps
     (`c j ≤ a * g j + b`, `g_big ≤ g j`), then `∑ c ≤ (a + b / g_big) * U`.
   - `giant_step_radius_budget`: when `b ≤ g_big` (e.g. `σ_j ≥ (d ℒ)^C` on costly steps),
     `∑ c ≤ (a + 1) * U`, removing the fixed `b ≍ log(d ℒ)` factor completely.
   - `few_costly_radius_budget`: alternatively, if `#costly * b ≤ C * U` (Path 5:
     `#costly = O(ℒ / log ℒ)`), then `∑ c ≤ (a + C) * U`.

2. **Exact Cotlar bounds for Sanders' Lemma 4.12** (§128(7) angle #2, building on `SiftCase`):
   - `cotlar_geom_le`: on `Fin k → Fin 3` (representing `{-1, 0, 1}^k` with Hamming weight `wt m`),
     geometric decay `b m ≤ r ^ wt m` gives `∑ (1/2)^(wt m) b m ^ L ≤ (1 + r^L)^k`.
   - `cotlar_geom_le_two`: if `k * r^L ≤ log 2` (i.e. `L = O(log k)`), that sum is `≤ 2`.
   - `cotlar_floor_le`: under a uniform off-origin noise floor `b m ≤ ε` (`m ≠ m₀`),
     `∑ w m b m ^ L ≤ w m₀ + ε ^ L * ∑_{m ≠ m₀} w m`.

3. **Bounded-height cap on sifting gain** (`sigma_le_of_bounded_height`): if a function `f` is
   bounded pointwise by `H` on `s`, its average against any probability distribution `ν` on `s`
   is at most `H`. In Raghavan's Lemma 4.5, bounded height `‖μ_A ∘ μ_A‖_∞ ≤ H μ(B)⁻¹` therefore
   caps `σ' ≤ H = O(1)` before local Chang.

No improvement is claimed.
-/

namespace Erdos142Lean.KelleyMeka.GiantCotlar

open Finset Real

variable {ι : Type*}

/-- **Two-tier radius budget.** Cheap steps pay `a * g j`; costly steps pay `a * g j + b` and
achieve log-gain at least `g_big`. -/
theorem two_tier_radius_budget [DecidableEq ι] (cheap costly : Finset ι)
    (hdisj : Disjoint cheap costly) (g c : ι → ℝ) {g_big U a b : ℝ}
    (hgbig : 0 < g_big) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hgnonneg : ∀ j ∈ cheap, 0 ≤ g j)
    (hgcost : ∀ j ∈ costly, g_big ≤ g j)
    (hU : ∑ j ∈ cheap ∪ costly, g j ≤ U)
    (hcheap : ∀ j ∈ cheap, c j ≤ a * g j)
    (hcost : ∀ j ∈ costly, c j ≤ a * g j + b) :
    ∑ j ∈ cheap ∪ costly, c j ≤ (a + b / g_big) * U := by
  have hsum_g : ∑ j ∈ cheap ∪ costly, g j = ∑ j ∈ cheap, g j + ∑ j ∈ costly, g j :=
    sum_union hdisj
  have hsum_c : ∑ j ∈ cheap ∪ costly, c j = ∑ j ∈ cheap, c j + ∑ j ∈ costly, c j :=
    sum_union hdisj
  have hcost_sum : ∑ j ∈ costly, g j ≤ U := by
    have hch0 : 0 ≤ ∑ j ∈ cheap, g j := sum_nonneg hgnonneg
    linarith
  have hcard : (costly.card : ℝ) ≤ U / g_big :=
    RadiusLedger.card_calls_le costly g hgbig hgcost hcost_sum
  have hc1 : ∑ j ∈ cheap, c j ≤ a * ∑ j ∈ cheap, g j := by
    calc ∑ j ∈ cheap, c j ≤ ∑ j ∈ cheap, a * g j := sum_le_sum hcheap
      _ = a * ∑ j ∈ cheap, g j := by rw [← mul_sum]
  have hc2 : ∑ j ∈ costly, c j ≤ a * ∑ j ∈ costly, g j + costly.card * b := by
    calc ∑ j ∈ costly, c j ≤ ∑ j ∈ costly, (a * g j + b) := sum_le_sum hcost
      _ = a * ∑ j ∈ costly, g j + costly.card * b := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have haU : a * (∑ j ∈ cheap, g j + ∑ j ∈ costly, g j) ≤ a * U :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have hbU : (costly.card : ℝ) * b ≤ b / g_big * U := by
    calc (costly.card : ℝ) * b ≤ U / g_big * b := mul_le_mul_of_nonneg_right hcard hb
      _ = b / g_big * U := by ring
  nlinarith

/-- **Giant-step radius budget.** If every costly step has log-gain `≥ b`, the fixed cost `b` adds
at most `U` to the total log-radius (no `log(d ℒ)` factor). -/
theorem giant_step_radius_budget [DecidableEq ι] (cheap costly : Finset ι)
    (hdisj : Disjoint cheap costly) (g c : ι → ℝ) {g_big U a b : ℝ}
    (hgbig : 0 < g_big) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbg : b ≤ g_big) (hU0 : 0 ≤ U)
    (hgnonneg : ∀ j ∈ cheap, 0 ≤ g j)
    (hgcost : ∀ j ∈ costly, g_big ≤ g j)
    (hU : ∑ j ∈ cheap ∪ costly, g j ≤ U)
    (hcheap : ∀ j ∈ cheap, c j ≤ a * g j)
    (hcost : ∀ j ∈ costly, c j ≤ a * g j + b) :
    ∑ j ∈ cheap ∪ costly, c j ≤ (a + 1) * U := by
  have h := two_tier_radius_budget cheap costly hdisj g c hgbig ha hb hgnonneg hgcost hU
    hcheap hcost
  have hdiv : b / g_big ≤ 1 := (div_le_one hgbig).2 hbg
  nlinarith

/-- **Few-costly-steps radius budget** (Path 5). If at most `C * U / b` costly steps occur, the
total log-radius is at most `(a + C) * U`. -/
theorem few_costly_radius_budget [DecidableEq ι] (cheap costly : Finset ι)
    (hdisj : Disjoint cheap costly) (g c : ι → ℝ) {U a b C : ℝ}
    (ha : 0 ≤ a) (hU : ∑ j ∈ cheap ∪ costly, g j ≤ U)
    (hcheap : ∀ j ∈ cheap, c j ≤ a * g j)
    (hcost : ∀ j ∈ costly, c j ≤ a * g j + b)
    (hfew : (costly.card : ℝ) * b ≤ C * U) :
    ∑ j ∈ cheap ∪ costly, c j ≤ (a + C) * U := by
  have hsum_g : ∑ j ∈ cheap ∪ costly, g j = ∑ j ∈ cheap, g j + ∑ j ∈ costly, g j :=
    sum_union hdisj
  have hsum_c : ∑ j ∈ cheap ∪ costly, c j = ∑ j ∈ cheap, c j + ∑ j ∈ costly, c j :=
    sum_union hdisj
  have hc1 : ∑ j ∈ cheap, c j ≤ a * ∑ j ∈ cheap, g j := by
    calc ∑ j ∈ cheap, c j ≤ ∑ j ∈ cheap, a * g j := sum_le_sum hcheap
      _ = a * ∑ j ∈ cheap, g j := by rw [← mul_sum]
  have hc2 : ∑ j ∈ costly, c j ≤ a * ∑ j ∈ costly, g j + costly.card * b := by
    calc ∑ j ∈ costly, c j ≤ ∑ j ∈ costly, (a * g j + b) := sum_le_sum hcost
      _ = a * ∑ j ∈ costly, g j + costly.card * b := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have haU : a * (∑ j ∈ cheap, g j + ∑ j ∈ costly, g j) ≤ a * U :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  nlinarith

/-- Hamming weight on `Fin k → Fin 3` (number of nonzero coordinates). -/
def hammingWt {k : ℕ} (m : Fin k → Fin 3) : ℕ :=
  (univ.filter fun i : Fin k => m i ≠ 0).card

private theorem sum_pow_hammingWt (k : ℕ) (x : ℝ) :
    ∑ m : Fin k → Fin 3, x ^ hammingWt m = (1 + 2 * x) ^ k := by
  have hprod : ∀ m : Fin k → Fin 3,
      x ^ hammingWt m = ∏ i : Fin k, if m i = 0 then (1 : ℝ) else x := by
    intro m
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hammingWt]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (a : Fin 3) => if a = 0 then (1 : ℝ) else x)]
  have h3 : (∑ a : Fin 3, if a = 0 then (1 : ℝ) else x) = 1 + 2 * x := by
    rw [Fin.sum_univ_three]; simp [Fin.ext_iff]; ring
  simp only [h3, prod_const, card_univ, Fintype.card_fin]

/-- **Geometric-decay Cotlar bound.** If `b m ≤ r ^ wt m` on `{-1, 0, 1}^k`, then
`∑ (1/2)^(wt m) * b m ^ L ≤ (1 + r^L)^k`. -/
theorem cotlar_geom_le (k L : ℕ) (b : (Fin k → Fin 3) → ℝ) {r : ℝ}
    (hb0 : ∀ m, 0 ≤ b m) (hbr : ∀ m, b m ≤ r ^ hammingWt m) :
    ∑ m : Fin k → Fin 3, (1 / 2 : ℝ) ^ hammingWt m * b m ^ L ≤ (1 + r ^ L) ^ k := by
  calc ∑ m : Fin k → Fin 3, (1 / 2 : ℝ) ^ hammingWt m * b m ^ L
      ≤ ∑ m : Fin k → Fin 3, ((1 / 2 : ℝ) * r ^ L) ^ hammingWt m := by
        refine sum_le_sum fun m _ => ?_
        rw [mul_pow, ← pow_mul, mul_comm L, pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb0 m) (hbr m) L) (by positivity)
    _ = (1 + 2 * ((1 / 2 : ℝ) * r ^ L)) ^ k := sum_pow_hammingWt k _
    _ = (1 + r ^ L) ^ k := by ring_nf

/-- **Logarithmic `L` suffices under geometric decay.** If `k * r^L ≤ log 2`, then
`∑ (1/2)^(wt m) * b m ^ L ≤ 2`. -/
theorem cotlar_geom_le_two (k L : ℕ) (b : (Fin k → Fin 3) → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hb0 : ∀ m, 0 ≤ b m) (hbr : ∀ m, b m ≤ r ^ hammingWt m)
    (hL : (k : ℝ) * r ^ L ≤ Real.log 2) :
    ∑ m : Fin k → Fin 3, (1 / 2 : ℝ) ^ hammingWt m * b m ^ L ≤ 2 := by
  calc ∑ m : Fin k → Fin 3, (1 / 2 : ℝ) ^ hammingWt m * b m ^ L
      ≤ (1 + r ^ L) ^ k := cotlar_geom_le k L b hb0 hbr
    _ ≤ (Real.exp (r ^ L)) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        linarith [Real.add_one_le_exp (r ^ L)]
    _ = Real.exp ((k : ℝ) * r ^ L) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hL
    _ = 2 := Real.exp_log (by norm_num)

/-- **Uniform noise-floor Cotlar bound.** If `b m ≤ ε` off `m₀`, then
`∑ w m * b m ^ L ≤ w m₀ + ε ^ L * ∑_{m ≠ m₀} w m`. -/
theorem cotlar_floor_le {μ : Type*} [DecidableEq μ] (M : Finset μ) {m₀ : μ} (hm₀ : m₀ ∈ M)
    (w b : μ → ℝ) (L : ℕ) {ε : ℝ} (hw : ∀ m ∈ M, 0 ≤ w m)
    (hb0 : ∀ m ∈ M, 0 ≤ b m) (hbm₀ : b m₀ ≤ 1)
    (hfloor : ∀ m ∈ M, m ≠ m₀ → b m ≤ ε) :
    ∑ m ∈ M, w m * b m ^ L ≤ w m₀ + ε ^ L * ∑ m ∈ M.erase m₀, w m := by
  rw [← add_sum_erase M _ hm₀]
  have h0 : w m₀ * b m₀ ^ L ≤ w m₀ := by
    have := pow_le_one₀ (hb0 m₀ hm₀) hbm₀ (n := L)
    nlinarith [hw m₀ hm₀, pow_nonneg (hb0 m₀ hm₀) L]
  have h1 : ∑ m ∈ M.erase m₀, w m * b m ^ L ≤ ε ^ L * ∑ m ∈ M.erase m₀, w m := by
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hne, hmM⟩ := mem_erase.1 hm
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hb0 m hmM) (hfloor m hmM hne) L)
      (hw m hmM)
  linarith

/-- **Bounded-height cap on sifting gain.** If `f x ≤ H` on `s` and `ν` is a probability
distribution on `s`, then `∑ x ∈ s, ν x * f x ≤ H`. -/
theorem sigma_le_of_bounded_height {α : Type*} (s : Finset α) (ν f : α → ℝ) {H : ℝ}
    (hν0 : ∀ x ∈ s, 0 ≤ ν x) (hν1 : ∑ x ∈ s, ν x = 1) (hf : ∀ x ∈ s, f x ≤ H) :
    ∑ x ∈ s, ν x * f x ≤ H := by
  calc ∑ x ∈ s, ν x * f x ≤ ∑ x ∈ s, ν x * H :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hf x hx) (hν0 x hx)
    _ = (∑ x ∈ s, ν x) * H := by rw [← sum_mul]
    _ = H := by rw [hν1, one_mul]

end Erdos142Lean.KelleyMeka.GiantCotlar
