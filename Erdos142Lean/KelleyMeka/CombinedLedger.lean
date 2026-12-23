/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.QuadTilt

/-!
# Closing combined ledger: rank-1 slabs, rank-0 halvings, and `O(ℒ / log ℒ)` giant KM steps

Formalizes Round 72's closing combined ledger (`docs/BIGJUMP_GENERAL.md` §132), gated on the
finite-`N` survival of the joint `(rank-1 ∨ rank-0)` dichotomy (`item12_test.out`, 8/8 SURVIVES):
1. `rank1_slab_count_le`: sequential rank-1 slabs with gain `≥ 1 + κ₁` (`0 < κ₁ ≤ 1`) satisfy
   `n₁ ≤ 2 U / κ₁`.
2. `combined_rank_le`: combining `n₁` rank-1 slabs (`+1` freq), `n₀` rank-0 halvings (`+0` freqs),
   and `R ≤ U_km / g_big` giant KM steps (`+M` freqs) gives
   `D₀ + n₁ + R * M ≤ D₀ + 2 U₁ / κ₁ + (U_km / g_big) * M`.
3. `combined_log_volume_le`: total log-volume across all three step types is bounded by
   `n₁ log C₁ + (2 log C₀ / c₀) · D · U₀ + D · ((a + b / g_big) · U_km)`.
4. `card_lt_of_combined_ledger`: wires the combined 3-tier budget into `|G| < T · exp(V)`.
5. `combined_sixth_exponent_budget`: for `1 ≤ u` and `1 ≤ L` (`L ≍ log u`), when rank-1 slabs
   satisfy `κ₁ ≥ c₁ L / u⁴`, giant KM steps satisfy `g_big ≥ c₂ L` and `M ≤ A₂ u⁴`, initial rank
   `D₀ ≤ A₀ u⁵ / L`, and KM radius constants satisfy `a ≤ A₃ L`, `b ≤ A₄ L²`, every `L` factor
   cancels completely, yielding an **`L`-free `O(u⁶)`** log-volume bound (no `log log`).
6. `exists_u2_coeff_ge_of_trilinear`: `U²` Fourier control of trilinear 3AP sums — any deficit
   `D ≤ |∑ f(ξ)² g(ξ)|` with `∑ f(ξ)² ≤ E` forces `∃ ξ ∈ s, D / E ≤ |g(ξ)|`.
-/

namespace Erdos142Lean.KelleyMeka.CombinedLedger

open Finset Real

/-- Count bound for rank-1 slabs: `n₁` steps each gaining `≥ 1 + κ₁` (`0 < κ₁ ≤ 1`) with
    cumulative log-gain `≤ U` satisfy `n₁ ≤ 2 U / κ₁`. -/
theorem rank1_slab_count_le {n₁ : ℕ} {g : ℕ → ℝ} {κ₁ U : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1)
    (hg : ∀ j ∈ range n₁, 1 + κ₁ ≤ g j)
    (hU : ∑ j ∈ range n₁, log (g j) ≤ U) :
    (n₁ : ℝ) ≤ 2 * U / κ₁ := by
  have hhalf : κ₁ / 2 ≤ log (1 + κ₁) :=
    Erdos142Lean.KelleyMeka.LevelLedger.half_le_log_one_add (le_of_lt hκ₁) hκ₁1
  have hsum : (n₁ : ℝ) * (κ₁ / 2) ≤ U := by
    calc (n₁ : ℝ) * (κ₁ / 2)
        = ∑ _j ∈ range n₁, (κ₁ / 2) := by simp
      _ ≤ ∑ j ∈ range n₁, log (g j) := by
          refine sum_le_sum fun j hj => ?_
          exact le_trans hhalf (log_le_log (by linarith) (hg j hj))
      _ ≤ U := hU
  rw [le_div_iff₀ hκ₁]
  linarith

/-- Combined rank bound across rank-1 slabs (`+1` freq), rank-0 halvings (`+0` freqs), and
    `R` giant KM steps (`+M` freqs each). -/
theorem combined_rank_le {D₀ n₁ R M κ₁ U₁ U_km g_big : ℝ}
    (hM : 0 ≤ M) (hn₁ : n₁ ≤ 2 * U₁ / κ₁) (hR : R ≤ U_km / g_big) :
    D₀ + n₁ + R * M ≤ D₀ + 2 * U₁ / κ₁ + (U_km / g_big) * M := by
  have hRM : R * M ≤ (U_km / g_big) * M := mul_le_mul_of_nonneg_right hR hM
  linarith

/-- Combined log-volume bound summing:
    (i) `n₁` rank-1 slabs at cost `log C₁`,
    (ii) `n₀` rank-0 single-coordinate halvings (`κ₀ ≥ c₀ / D`) at cost `log C₀`, and
    (iii) giant KM steps with radius budget `∑ c_j ≤ (a + b / g_big) * U_km` at rank `D`. -/
theorem combined_log_volume_le {n₁ n₀ : ℕ} {g₀ : ℕ → ℝ}
    {C₁ C₀ κ₀ c₀ D U₀ U_km a b g_big sumC : ℝ}
    (hC₁ : 1 ≤ C₁) (hC₀ : 1 ≤ C₀)
    (hκ₀ : 0 < κ₀) (hκ₀1 : κ₀ ≤ 1) (hc₀ : 0 < c₀) (hD : 0 < D) (hcd : c₀ / D ≤ κ₀)
    (hg₀ : ∀ j ∈ range n₀, 1 + κ₀ ≤ g₀ j)
    (hU₀ : log (∏ j ∈ range n₀, g₀ j) ≤ U₀)
    (hsumC : sumC ≤ (a + b / g_big) * U_km) :
    (n₁ : ℝ) * log C₁ + (n₀ : ℝ) * log C₀ + D * sumC ≤
      (n₁ : ℝ) * log C₁ + (2 * log C₀ / c₀) * D * U₀ +
        D * ((a + b / g_big) * U_km) := by
  have hiter := Erdos142Lean.KelleyMeka.QuadTilt.iter_rank0_volume_le
    hC₀ hκ₀ hκ₀1 hc₀ hD hcd hg₀
  have hcoeff_nn : 0 ≤ (2 * log C₀ / c₀) * D :=
    mul_nonneg (div_nonneg (by linarith [log_nonneg hC₀]) (le_of_lt hc₀)) (le_of_lt hD)
  have hr0 : (n₀ : ℝ) * log C₀ ≤ (2 * log C₀ / c₀) * D * U₀ :=
    le_trans hiter (mul_le_mul_of_nonneg_left hU₀ hcoeff_nn)
  have hkm : D * sumC ≤ D * ((a + b / g_big) * U_km) :=
    mul_le_mul_of_nonneg_left hsumC (le_of_lt hD)
  have _ := log_nonneg hC₁
  linarith

/-- Group cardinality bound from a combined log-volume budget `V`:
    if `G < T * exp(V_actual)` and `V_actual ≤ V`, then `G < T * exp(V)`. -/
theorem card_lt_of_combined_ledger {G T V_actual V : ℝ}
    (hT : 0 < T) (hG : G < T * exp V_actual) (hV : V_actual ≤ V) :
    G < T * exp V :=
  lt_of_lt_of_le hG (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hV) (le_of_lt hT))

/-- Log-log-free `O(u⁶)` exponent cancellation for the combined 3-tier ledger:
    for `1 ≤ u` and `1 ≤ L` (`L ≍ log u`), when rank-1 slabs have `κ₁ ≥ c₁ L / u⁴`,
    giant KM steps have `g_big ≥ c₂ L` and `M ≤ A₂ u⁴`, initial rank `D₀ ≤ A₀ u⁵ / L`,
    and KM radius constants satisfy `a ≤ A₃ L`, `b ≤ A₄ L²`, every `L` cancels cleanly,
    yielding an `L`-free `O(u⁶)` total log-volume bound. -/
theorem combined_sixth_exponent_budget
    {u L c₁ c₂ A₀ A₂ A₃ A₄ logC₁ logC₀ c₀ D n₁ : ℝ}
    (hu : 1 ≤ u) (hL : 1 ≤ L) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₀ : 0 < c₀)
    (hlogC₁ : 0 ≤ logC₁) (hlogC₀ : 0 ≤ logC₀) (hA₀ : 0 ≤ A₀) (hA₂ : 0 ≤ A₂)
    (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄)
    (hn₁ : n₁ ≤ 2 * u / (c₁ * L / u ^ 4))
    (hD : D ≤ A₀ * u ^ 5 / L + 2 * u / (c₁ * L / u ^ 4) + (u / (c₂ * L)) * (A₂ * u ^ 4)) :
    n₁ * logC₁ + (2 * logC₀ / c₀) * D * u +
        D * ((A₃ * L + (A₄ * L ^ 2) / (c₂ * L)) * u) ≤
      ((2 / c₁) * logC₁ +
        (A₀ + 2 / c₁ + A₂ / c₂) * (2 * logC₀ / c₀ + A₃ + A₄ / c₂)) * u ^ 6 := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have h1 : 2 * u / (c₁ * L / u ^ 4) = (2 / c₁) * (u ^ 5 / L) := by
    field_simp [ne_of_gt hc₁, ne_of_gt hL0]
  have h2 : (u / (c₂ * L)) * (A₂ * u ^ 4) = (A₂ / c₂) * (u ^ 5 / L) := by
    field_simp [ne_of_gt hc₂, ne_of_gt hL0]
  have hD_simp : D ≤ (A₀ + 2 / c₁ + A₂ / c₂) * (u ^ 5 / L) := by
    have hD' : D ≤ A₀ * (u ^ 5 / L) + (2 / c₁) * (u ^ 5 / L) + (A₂ / c₂) * (u ^ 5 / L) := by
      rw [← h1, ← h2]
      have h0 : A₀ * (u ^ 5 / L) = A₀ * u ^ 5 / L := by ring
      linarith
    linarith
  have hu56 : u ^ 5 ≤ u ^ 6 := by
    have : u ^ 5 * 1 ≤ u ^ 5 * u := mul_le_mul_of_nonneg_left hu (pow_nonneg (le_of_lt hu0) 5)
    simpa [pow_succ] using this
  have hdivL : u ^ 5 / L ≤ u ^ 5 := div_le_self (pow_nonneg (le_of_lt hu0) 5) hL
  have hdivL6 : u ^ 5 / L ≤ u ^ 6 := le_trans hdivL hu56
  have hterm1 : n₁ * logC₁ ≤ (2 / c₁) * logC₁ * u ^ 6 := by
    have hn₁' : n₁ ≤ (2 / c₁) * (u ^ 5 / L) := by linarith
    calc n₁ * logC₁
        ≤ ((2 / c₁) * (u ^ 5 / L)) * logC₁ := mul_le_mul_of_nonneg_right hn₁' hlogC₁
      _ = (2 / c₁) * logC₁ * (u ^ 5 / L) := by ring
      _ ≤ (2 / c₁) * logC₁ * u ^ 6 :=
          mul_le_mul_of_nonneg_left hdivL6
            (mul_nonneg (div_nonneg (by norm_num) (le_of_lt hc₁)) hlogC₁)
  have hAB_nn : 0 ≤ A₀ + 2 / c₁ + A₂ / c₂ := by positivity
  have hterm2 : (2 * logC₀ / c₀) * D * u ≤
      (A₀ + 2 / c₁ + A₂ / c₂) * (2 * logC₀ / c₀) * u ^ 6 := by
    have hcoeff : 0 ≤ 2 * logC₀ / c₀ := div_nonneg (by linarith) (le_of_lt hc₀)
    have hDu : D * u ≤ (A₀ + 2 / c₁ + A₂ / c₂) * u ^ 6 := by
      calc D * u
          ≤ ((A₀ + 2 / c₁ + A₂ / c₂) * (u ^ 5 / L)) * u :=
            mul_le_mul_of_nonneg_right hD_simp (le_of_lt hu0)
        _ = (A₀ + 2 / c₁ + A₂ / c₂) * (u ^ 6 / L) := by ring
        _ ≤ (A₀ + 2 / c₁ + A₂ / c₂) * u ^ 6 :=
            mul_le_mul_of_nonneg_left (div_le_self (pow_nonneg (le_of_lt hu0) 6) hL) hAB_nn
    calc (2 * logC₀ / c₀) * D * u
        = (2 * logC₀ / c₀) * (D * u) := by ring
      _ ≤ (2 * logC₀ / c₀) * ((A₀ + 2 / c₁ + A₂ / c₂) * u ^ 6) :=
          mul_le_mul_of_nonneg_left hDu hcoeff
      _ = (A₀ + 2 / c₁ + A₂ / c₂) * (2 * logC₀ / c₀) * u ^ 6 := by ring
  have hterm3 : D * ((A₃ * L + (A₄ * L ^ 2) / (c₂ * L)) * u) ≤
      (A₀ + 2 / c₁ + A₂ / c₂) * (A₃ + A₄ / c₂) * u ^ 6 := by
    have hrad : A₃ * L + (A₄ * L ^ 2) / (c₂ * L) = (A₃ + A₄ / c₂) * L := by
      field_simp [ne_of_gt hc₂, ne_of_gt hL0]
    have hA34 : 0 ≤ A₃ + A₄ / c₂ := by positivity
    rw [hrad]
    calc D * (((A₃ + A₄ / c₂) * L) * u)
        ≤ ((A₀ + 2 / c₁ + A₂ / c₂) * (u ^ 5 / L)) * (((A₃ + A₄ / c₂) * L) * u) :=
          mul_le_mul_of_nonneg_right hD_simp (by positivity)
      _ = (A₀ + 2 / c₁ + A₂ / c₂) * (A₃ + A₄ / c₂) * u ^ 6 := by
          field_simp [ne_of_gt hL0]
  linarith

/-- `U²` Fourier control of trilinear 3AP sums: if `D ≤ |∑_{ξ ∈ s} f(ξ)² g(ξ)|` and
    `∑_{ξ ∈ s} f(ξ)² ≤ E` with `0 < E` and `0 < D`, then some `ξ ∈ s` satisfies
    `D / E ≤ |g(ξ)|`. -/
theorem exists_u2_coeff_ge_of_trilinear {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {D E : ℝ}
    (hD : 0 < D) (hE : 0 < E)
    (htri : D ≤ |∑ ξ ∈ s, (f ξ) ^ 2 * g ξ|)
    (hEn : ∑ ξ ∈ s, (f ξ) ^ 2 ≤ E) :
    ∃ ξ ∈ s, D / E ≤ |g ξ| := by
  by_contra h
  push Not at h
  have hsum_le : |∑ ξ ∈ s, (f ξ) ^ 2 * g ξ| ≤ ∑ ξ ∈ s, (f ξ) ^ 2 * |g ξ| := by
    calc |∑ ξ ∈ s, (f ξ) ^ 2 * g ξ|
        ≤ ∑ ξ ∈ s, |(f ξ) ^ 2 * g ξ| := abs_sum_le_sum_abs _ _
      _ = ∑ ξ ∈ s, (f ξ) ^ 2 * |g ξ| := by
          refine sum_congr rfl fun ξ _ => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hstrict : ∑ ξ ∈ s, (f ξ) ^ 2 * |g ξ| < (D / E) * ∑ ξ ∈ s, (f ξ) ^ 2 := by
    by_cases hzero : ∑ ξ ∈ s, (f ξ) ^ 2 = 0
    · exfalso
      have hfz : ∀ ξ ∈ s, (f ξ) ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun ξ _ => sq_nonneg (f ξ)).mp hzero
      have htz : ∑ ξ ∈ s, (f ξ) ^ 2 * g ξ = 0 :=
        sum_eq_zero fun ξ hξ => by rw [hfz ξ hξ, zero_mul]
      rw [htz, abs_zero] at htri
      linarith
    · have hpos : ∃ ξ ∈ s, 0 < (f ξ) ^ 2 := by
        by_contra hall
        push Not at hall
        apply hzero
        exact sum_eq_zero fun ξ hξ => le_antisymm (hall ξ hξ) (sq_nonneg _)
      rw [mul_comm (D / E), sum_mul]
      exact sum_lt_sum (fun ξ hξ => mul_le_mul_of_nonneg_left (le_of_lt (h ξ hξ)) (sq_nonneg _))
        (let ⟨ξ, hξ, hξp⟩ := hpos; ⟨ξ, hξ, mul_lt_mul_of_pos_left (h ξ hξ) hξp⟩)
  have hbound : (D / E) * ∑ ξ ∈ s, (f ξ) ^ 2 ≤ D := by
    have h1 : (D / E) * E = D := div_mul_cancel₀ D (ne_of_gt hE)
    calc (D / E) * ∑ ξ ∈ s, (f ξ) ^ 2
        ≤ (D / E) * E := mul_le_mul_of_nonneg_left hEn (div_nonneg (le_of_lt hD) (le_of_lt hE))
      _ = D := h1
  linarith

end Erdos142Lean.KelleyMeka.CombinedLedger
