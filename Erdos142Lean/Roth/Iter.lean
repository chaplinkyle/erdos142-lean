/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Erdos142Lean.Roth.Incr

/-!
# Roth's theorem with the classical bound `N / log log N`

Iterating the density increment of `Erdos142Lean.Roth.roth_increment`.

## Main definitions

* `Erdos142Lean.Roth.dens`: the density `rothNumberNat M / M`.

## Main results

* `Erdos142Lean.Roth.roth_step`: if `2500 ≤ δ² √M` with `δ = dens M`, then some
  `ℓ ≥ δ² √M / 5000` has `dens ℓ ≥ δ + δ²/384`.
* `Erdos142Lean.Roth.iter_claim`: iterating `roth_step`, a density bounded below by `c` forces
  `log M` to be bounded in terms of `c`.
* `Erdos142Lean.Roth.rothNumberNat_mul_log_log_le`:
  `rothNumberNat N · log log N ≤ 1100 N` for every `N`.

## References

* K. F. Roth, *On certain sets of integers*, J. London Math. Soc. 28 (1953), 104–109.
-/

namespace Erdos142Lean.Roth

open Finset Erdos142Lean.Fourier

/-- Density `r₃(M)/M` (as `rothNumberNat`). -/
noncomputable def dens (M : ℕ) : ℝ := (rothNumberNat M : ℝ) / M

/-- The density `r₃(M) / M` is non-negative. -/
lemma dens_nonneg (M : ℕ) : 0 ≤ dens M := by unfold dens; positivity

/-- The density `r₃(M) / M` is at most one. -/
lemma dens_le_one (M : ℕ) : dens M ≤ 1 := by
  unfold dens
  rcases Nat.eq_zero_or_pos M with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast rothNumberNat_le M

/-- **One Roth step.** If `d = r₃(M)/M` satisfies `d² ⌊√M⌋ ≥ 2500`, there is `ℓ ≥ d² ⌊√M⌋/5000`
with `r₃(ℓ)/ℓ ≥ d + d²/384`. -/
theorem roth_step (M : ℕ) (h : 2500 ≤ dens M ^ 2 * Nat.sqrt M) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ dens M ^ 2 * Nat.sqrt M / 5000 ≤ ℓ ∧
      dens M + dens M ^ 2 / 384 ≤ dens ℓ := by
  obtain ⟨c, hcdef⟩ : ∃ c, c = dens M := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L, L = Nat.sqrt M := ⟨_, rfl⟩
  rw [← hcdef, ← hLdef] at h ⊢
  have hc0 : 0 ≤ c := hcdef ▸ dens_nonneg M
  have hc1 : c ≤ 1 := hcdef ▸ dens_le_one M
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hLR : (2500 : ℝ) ≤ L := by nlinarith
  have hL2 : L ^ 2 ≤ M := hLdef ▸ Nat.sqrt_le' M
  have hL2R : (L : ℝ) ^ 2 ≤ M := by exact_mod_cast hL2
  have hL : 0 < L := by exact_mod_cast (by linarith : (0 : ℝ) < L)
  have hMR : (2500 : ℝ) * 2500 ≤ M := by nlinarith
  have hM : 0 < M := by exact_mod_cast (by linarith : (0 : ℝ) < M)
  have hMR0 : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨A, hAsub, hAcard, hA⟩ := rothNumberNat_spec M
  have hAn : ∀ a ∈ A, a < M := fun a ha => Finset.mem_range.mp (hAsub ha)
  have hcA : c = (A.card : ℝ) / M := by rw [hcdef, dens, hAcard]
  have hAc : (A.card : ℝ) = c * M := by rw [hcA]; field_simp
  have hc2L : 2500 ≤ c ^ 2 * L := h
  have hcpos : 0 < c := by
    rcases hc0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hc2L; simp at hc2L; linarith
  have hApos : (0 : ℝ) < A.card := by rw [hAc]; positivity
  -- the length ℓ
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = c ^ 2 * L / 2500 := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by rw [hxdef]; rw [le_div_iff₀ (by norm_num)]; linarith
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℕ, ℓ = ⌊x⌋₊ := ⟨_, rfl⟩
  have hℓx : (ℓ : ℝ) ≤ x := hℓdef ▸ Nat.floor_le (by linarith)
  have hxℓ : x < ℓ + 1 := hℓdef ▸ Nat.lt_floor_add_one x
  have hℓ1 : (1 : ℝ) ≤ ℓ := by
    have : 1 ≤ ℓ := hℓdef ▸ Nat.le_floor (by exact_mod_cast hx1)
    exact_mod_cast this
  have hℓpos : 0 < ℓ := by exact_mod_cast (by linarith : (0 : ℝ) < ℓ)
  -- T ≥ M²/16
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ((M / 2 * (M / 4) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hT : (M : ℝ) ^ 2 / 16 ≤ T := by
    have h2 : M ≤ 2 * (M / 2) + 1 := by omega
    have h4 : M ≤ 4 * (M / 4) + 3 := by omega
    have h2R : (M : ℝ) ≤ 2 * ((M / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    have h4R : (M : ℝ) ≤ 4 * ((M / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h4
    rw [hTdef, Nat.cast_mul]
    have ha : (0 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) ≤ ((M / 4 : ℕ) : ℝ) := by positivity
    nlinarith
  have hcM : 2500 ≤ c ^ 2 * M := by
    have : (L : ℝ) ≤ M := by nlinarith
    nlinarith
  have hgainT : c ^ 2 * M / 16 * A.card ≤ c ^ 3 * T := by
    rw [hAc]
    have : c ^ 3 * ((M : ℝ) ^ 2 / 16) ≤ c ^ 3 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    nlinarith
  have hgain : (A.card : ℝ) < ((A.card : ℝ) / M) ^ 3 * ((M / 2 * (M / 4) : ℕ) : ℝ) := by
    rw [← hcA, ← hTdef]
    have : (A.card : ℝ) < c ^ 2 * M / 16 * A.card := by
      have : (1 : ℝ) < c ^ 2 * M / 16 := by linarith
      nlinarith
    linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = (c ^ 3 * T - A.card) / (3 * A.card) := ⟨_, rfl⟩
  have hη : c ^ 2 * M / 96 ≤ η := by
    rw [hηdef, le_div_iff₀ (by linarith : (0 : ℝ) < 3 * A.card)]
    have : c ^ 2 * M / 96 * (3 * A.card) = c ^ 2 * M / 32 * A.card := by ring
    rw [this]
    have : c ^ 2 * M / 32 * A.card + A.card ≤ c ^ 2 * M / 16 * A.card := by
      have : (1 : ℝ) ≤ c ^ 2 * M / 32 := by linarith
      nlinarith
    linarith
  have hηpos : 0 < η := by linarith [show 0 < c ^ 2 * M / 96 by positivity]
  -- error terms
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have hLR0 : (0 : ℝ) < L := by linarith
  have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
  have hE1 : 2 * Real.pi * ℓ ^ 2 * M / (L + 1) ≤ ℓ * η / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < L + 1)]
    have h1 : 8 * Real.pi * ℓ * M ≤ c ^ 2 * L * M / 96 := by
      have h1a : (ℓ : ℝ) * M ≤ x * M := mul_le_mul_of_nonneg_right hℓx hMR0.le
      have h1b : 8 * Real.pi * (ℓ * M) ≤ 8 * 3.15 * (x * M) := by
        apply mul_le_mul (by linarith) h1a (by positivity) (by norm_num)
      rw [hxdef] at h1b
      have h1c : 0 ≤ c ^ 2 * L * M := by positivity
      have e1 : 8 * Real.pi * (ℓ * M) = 8 * Real.pi * ℓ * M := by ring
      have e2 : 8 * 3.15 * (c ^ 2 * L / 2500 * M) = (8 * 3.15 / 2500) * (c ^ 2 * L * M) := by ring
      rw [e1, e2] at h1b
      linarith
    have h2 : c ^ 2 * L * M / 96 ≤ η * (L + 1) := by
      have h2a := mul_le_mul_of_nonneg_right hη (by positivity : (0 : ℝ) ≤ L + 1)
      have h2b : 0 ≤ c ^ 2 * M := by positivity
      have e : c ^ 2 * M / 96 * (L + 1) = c ^ 2 * L * M / 96 + c ^ 2 * M / 96 := by ring
      rw [e] at h2a
      linarith
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ ℓ / 4)
    have e1 : (ℓ : ℝ) / 4 * (8 * Real.pi * ℓ * M) = 2 * Real.pi * ℓ ^ 2 * M := by ring
    have e2 : (ℓ : ℝ) / 4 * (η * (L + 1)) = ℓ * η / 4 * (L + 1) := by ring
    rw [e1, e2] at h3
    exact h3
  have hE2 : 2 * L * ℓ ^ 2 ≤ ℓ * η / 8 := by
    have h1 : 16 * L * ℓ ≤ η := by
      have : (L : ℝ) * ℓ ≤ L * x := mul_le_mul_of_nonneg_left hℓx hLR0.le
      have : (L : ℝ) * x = c ^ 2 * L ^ 2 / 2500 := by rw [hxdef]; ring
      have : c ^ 2 * (L : ℝ) ^ 2 ≤ c ^ 2 * M := mul_le_mul_of_nonneg_left hL2R (by positivity)
      have : (0 : ℝ) ≤ c ^ 2 * M := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ℓ / 8)
    have e1 : (ℓ : ℝ) / 8 * (16 * L * ℓ) = 2 * L * ℓ ^ 2 := by ring
    have e2 : (ℓ : ℝ) / 8 * η = ℓ * η / 8 := by ring
    rw [e1, e2] at h3
    exact h3
  have hLℓ : L * ℓ ≤ M := by
    have : (L : ℝ) * ℓ ≤ M := by
      have : (L : ℝ) * ℓ ≤ L * x := mul_le_mul_of_nonneg_left hℓx hLR0.le
      have : (L : ℝ) * x = c ^ 2 * L ^ 2 / 2500 := by rw [hxdef]; ring
      have : c ^ 2 * (L : ℝ) ^ 2 ≤ L ^ 2 := by
        have := mul_le_mul_of_nonneg_right hc2 (by positivity : (0 : ℝ) ≤ L ^ 2)
        linarith
      have : (0 : ℝ) ≤ L ^ 2 := by positivity
      linarith
    exact_mod_cast this
  have hℓη : 0 < (ℓ : ℝ) * η := by positivity
  obtain ⟨X₀, hX₀def⟩ : ∃ X₀ : ℝ, X₀ = (ℓ * η - 2 * Real.pi * ℓ ^ 2 * M / (L + 1)) / 2 :=
    ⟨_, rfl⟩
  have hX' : 2 * L * ℓ ^ 2 < X₀ := by rw [hX₀def]; linarith
  have hX : 2 * L * ℓ ^ 2 < (ℓ * ((((A.card : ℝ) / M) ^ 3 * ((M / 2 * (M / 4) : ℕ) : ℝ) -
        A.card) / (3 * A.card)) - 2 * Real.pi * ℓ ^ 2 * M / (L + 1)) / 2 := by
    rw [← hcA, ← hTdef, ← hηdef, ← hX₀def]; exact hX'
  obtain ⟨a, q, hq0, hqL, haM, hcount⟩ := roth_increment A M hM hAn hA L ℓ hL hLℓ hgain hX
  rw [← hcA, ← hTdef, ← hηdef, ← hX₀def] at hcount
  set S := (Finset.range ℓ).filter (fun j => a + q * j ∈ A)
  have hS : ThreeAPFree (S : Set ℕ) := by
    refine (threeAPFree_preimage_affine hA a hq0).mono ?_
    intro j hj; simp only [S, Finset.coe_filter, Set.mem_ofPred_eq] at hj
    exact hj.2
  have hSr : S.card ≤ rothNumberNat ℓ :=
    hS.le_rothNumberNat S (fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1) rfl
  have hSrR : (S.card : ℝ) ≤ rothNumberNat ℓ := by exact_mod_cast hSr
  refine ⟨ℓ, hℓpos, ?_, ?_⟩
  · have : x / 2 ≤ ℓ := by linarith
    rw [hxdef] at this; linarith
  · have hinc : c ^ 2 * ℓ / 384 ≤ (X₀ - 2 * L * ℓ ^ 2) / M := by
      rw [le_div_iff₀ hMR0]
      have ha : ℓ * η / 4 ≤ X₀ - 2 * L * ℓ ^ 2 := by
        rw [hX₀def]; linarith only [hE1, hE2]
      have : c ^ 2 * ℓ / 384 * M = ℓ * (c ^ 2 * M / 96) / 4 := by ring
      rw [this]
      have hb : (ℓ : ℝ) * (c ^ 2 * M / 96) ≤ ℓ * η :=
        mul_le_mul_of_nonneg_left hη hℓ0
      linarith only [ha, hb]
    have hd : dens ℓ = (rothNumberNat ℓ : ℝ) / ℓ := rfl
    rw [hd, le_div_iff₀ (by linarith only [hℓ1] : (0 : ℝ) < ℓ)]
    have e : (c + c ^ 2 / 384) * ℓ = c * ℓ + c ^ 2 * ℓ / 384 := by ring
    rw [e]
    have hcS : c * ℓ + (X₀ - 2 * L * ℓ ^ 2) / M ≤ S.card := hcount
    linarith only [hcS, hinc, hSrR]

/-- The density at `0` is `0`. -/
lemma dens_zero : dens 0 = 0 := by simp [dens]

/-- `1/d'` drops by `1/768` when `d' ≥ d + d²/384`, `0 < d ≤ 1`. -/
lemma inv_step {d d' : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (h : d + d ^ 2 / 384 ≤ d') :
    1 / d' ≤ 1 / d - 1 / 768 := by
  have hd'0 : 0 < d + d ^ 2 / 384 := by positivity
  calc 1 / d' ≤ 1 / (d + d ^ 2 / 384) := one_div_le_one_div_of_le hd'0 h
    _ ≤ 1 / d - 1 / 768 := by
      rw [div_le_iff₀ hd'0]
      have : (1 / d - 1 / 768) * (d + d ^ 2 / 384) = 1 + d / 768 - d ^ 2 / (768 * 384) := by
        field_simp; ring
      rw [this]
      have : d ^ 2 ≤ d := by nlinarith
      have : d ^ 2 / (768 * 384) ≤ d / 768 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
      linarith

/-- **The iteration.** Fix `0 < c ≤ 1` and `B = 4 log(10⁴/c²)`. If `r₃(M)/M ≥ c` and
`M/r₃(M) < 1 + k/768`, then `log M < 4^k B`. -/
theorem iter_claim {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∀ k : ℕ, ∀ M : ℕ, c ≤ dens M → 1 / dens M < 1 + k / 768 →
      Real.log M < 4 ^ k * (4 * Real.log (10 ^ 4 / c ^ 2)) := by
  have hK1 : (1 : ℝ) < 10 ^ 4 / c ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    have : c ^ 2 ≤ 1 := by nlinarith
    linarith
  have hlogK : 0 < Real.log (10 ^ 4 / c ^ 2) := Real.log_pos hK1
  intro k
  induction k with
  | zero =>
    intro M hcM hinv
    have hd0 : 0 < dens M := lt_of_lt_of_le hc0 hcM
    have : 1 ≤ 1 / dens M := by rw [le_div_iff₀ hd0]; linarith [dens_le_one M]
    simp only [Nat.cast_zero, zero_div, add_zero] at hinv; linarith
  | succ k ih =>
    intro M hcM hinv
    have hd0 : 0 < dens M := lt_of_lt_of_le hc0 hcM
    have hd1 := dens_le_one M
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · rw [h, dens_zero] at hd0; exact absurd hd0 (lt_irrefl 0)
      · exact h
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hsq : M < (Nat.sqrt M + 1) ^ 2 := Nat.lt_succ_sqrt' M
    have hsqR : (M : ℝ) < ((Nat.sqrt M : ℝ) + 1) ^ 2 := by exact_mod_cast hsq
    have hpow : (1 : ℝ) ≤ 4 ^ (k + 1) := one_le_pow₀ (by norm_num)
    have hc2 : c ^ 2 ≤ dens M ^ 2 := by nlinarith
    by_cases hstep : 2500 ≤ dens M ^ 2 * Nat.sqrt M
    · obtain ⟨ℓ, hℓ0, hℓbig, hdℓ⟩ := roth_step M hstep
      have hcℓ : c ≤ dens ℓ := by
        have : 0 ≤ dens M ^ 2 / 384 := by positivity
        linarith
      have hinvℓ : 1 / dens ℓ < 1 + k / 768 := by
        have := inv_step hd0 hd1 hdℓ
        push_cast at hinv
        linarith
      have ihℓ := ih ℓ hcℓ hinvℓ
      have hs1 : (1 : ℝ) ≤ Nat.sqrt M := by
        have : dens M ^ 2 ≤ 1 := by nlinarith
        by_contra hlt; push Not at hlt
        have : dens M ^ 2 * Nat.sqrt M < 1 := by
          calc dens M ^ 2 * Nat.sqrt M ≤ 1 * Nat.sqrt M :=
                mul_le_mul_of_nonneg_right this (by positivity)
            _ < 1 := by linarith
        linarith
      have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
      -- M < (2 √M)² ≤ (10⁴ ℓ / c²)²
      have h2s : (Nat.sqrt M : ℝ) + 1 ≤ 10 ^ 4 / c ^ 2 * ℓ := by
        have h1 : c ^ 2 * Nat.sqrt M / 5000 ≤ ℓ := by
          have : c ^ 2 * Nat.sqrt M ≤ dens M ^ 2 * Nat.sqrt M :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)
          linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      have hMlt : (M : ℝ) < (10 ^ 4 / c ^ 2 * ℓ) ^ 2 :=
        lt_of_lt_of_le hsqR (pow_le_pow_left₀ (by positivity) h2s 2)
      have hlogM : Real.log M < 2 * (Real.log (10 ^ 4 / c ^ 2) + Real.log ℓ) := by
        have := Real.log_lt_log hMR hMlt
        rw [Real.log_pow, Real.log_mul (by positivity) hℓR.ne'] at this
        push_cast at this; exact this
      rw [pow_succ]
      have : (4 : ℝ) ^ k * (4 * Real.log (10 ^ 4 / c ^ 2)) ≥ 4 * Real.log (10 ^ 4 / c ^ 2) := by
        have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
        nlinarith
      nlinarith
    · push Not at hstep
      have hs : c ^ 2 * Nat.sqrt M < 2500 := by
        have : c ^ 2 * Nat.sqrt M ≤ dens M ^ 2 * Nat.sqrt M :=
          mul_le_mul_of_nonneg_right hc2 (by positivity)
        linarith
      have hsK : (Nat.sqrt M : ℝ) + 1 ≤ 10 ^ 4 / c ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have : c ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hMlt : (M : ℝ) < (10 ^ 4 / c ^ 2) ^ 2 :=
        lt_of_lt_of_le hsqR (pow_le_pow_left₀ (by positivity) hsK 2)
      have hlogM : Real.log M < 2 * Real.log (10 ^ 4 / c ^ 2) := by
        have := Real.log_lt_log hMR hMlt
        rw [Real.log_pow] at this; push_cast at this; exact this
      nlinarith

/-- **Roth's theorem with the classical bound**: `r₃(N) · log log N ≤ 1100 N` for every `N`. -/
theorem rothNumberNat_mul_log_log_le (N : ℕ) :
    (rothNumberNat N : ℝ) * Real.log (Real.log N) ≤ 1100 * N := by
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; simp
  have hN : 0 < N := lt_of_lt_of_le hpos (rothNumberNat_le N)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set c := dens N with hcdef
  have hc0 : 0 < c := by
    rw [hcdef, dens]; exact div_pos (by exact_mod_cast hpos) hNR
  have hc1 : c ≤ 1 := dens_le_one N
  have hr : (rothNumberNat N : ℝ) = c * N := by rw [hcdef, dens]; field_simp
  rw [hr]
  rcases le_or_gt (Real.log (Real.log N)) 0 with hll | hll
  · have : c * N * Real.log (Real.log N) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hll
    linarith [show (0 : ℝ) ≤ 1100 * N by positivity]
  have hlogN : 0 < Real.log N := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 := Real.log_nonneg h1
    by_contra h; push Not at h
    have h3 : Real.log N = 0 := le_antisymm h h2
    rw [h3, Real.log_zero] at hll; exact lt_irrefl 0 hll
  -- choose k = ⌈768/c⌉
  set k := ⌈768 / c⌉₊ with hkdef
  have hk1 : 768 / c ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < 768 / c + 1 := Nat.ceil_lt_add_one (by positivity)
  have hinv : 1 / dens N < 1 + k / 768 := by
    rw [← hcdef]
    have : 1 / c ≤ k / 768 := by
      rw [div_le_div_iff₀ hc0 (by norm_num)]
      rw [div_le_iff₀ hc0] at hk1; linarith
    linarith
  have hclaim := iter_claim hc0 hc1 k N le_rfl hinv
  set K := 10 ^ 4 / c ^ 2 with hKdef
  have hK1 : (1 : ℝ) < K := by
    rw [hKdef, lt_div_iff₀ (by positivity)]
    have : c ^ 2 ≤ 1 := by nlinarith
    linarith
  have hlogK : 0 < Real.log K := Real.log_pos hK1
  -- log log N < k log 4 + log (4 log K)
  have hll' : Real.log (Real.log N) < k * Real.log 4 + Real.log (4 * Real.log K) := by
    have := Real.log_lt_log hlogN hclaim
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    exact this
  -- bounds on the constants
  have hlog4 : Real.log 4 < 1.3863 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9]
  have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog40k : Real.log 40000 < 11 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have : Real.exp 11 = Real.exp 1 ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (40000 : ℝ) < 2.7 ^ 11 := by norm_num
      _ ≤ Real.exp 1 ^ 11 := pow_le_pow_left₀ (by norm_num) he.le 11
  -- log (4 log K) ≤ log (4 K) = log 40000 + 2 log (1/c) ≤ 11 + 2/c
  have hB : Real.log (4 * Real.log K) ≤ 11 + 2 / c := by
    have h1 : Real.log K < K := (Real.log_le_sub_one_of_pos (by linarith)).trans_lt (by linarith)
    have h2 : Real.log (4 * Real.log K) ≤ Real.log (4 * K) :=
      Real.log_le_log (by positivity) (by linarith)
    have h3 : Real.log (4 * K) = Real.log 40000 + 2 * Real.log (1 / c) := by
      rw [hKdef, show (4 : ℝ) * (10 ^ 4 / c ^ 2) = 40000 * (1 / c) ^ 2 by field_simp; norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have h4 : Real.log (1 / c) ≤ 1 / c := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 / c by positivity); linarith
    rw [one_div] at h4 h3
    rw [div_eq_mul_inv]
    linarith
  -- assemble: c log log N < c(768/c + 1) log 4 + c(11 + 2/c) ≤ 1100
  have hfin : c * Real.log (Real.log N) ≤ 1100 := by
    have e1 : c * ((768 / c + 1) * Real.log 4) = (768 + c) * Real.log 4 := by
      field_simp
    have e2 : c * (11 + 2 / c) = 11 * c + 2 := by field_simp
    have hkl : (k : ℝ) * Real.log 4 ≤ (768 / c + 1) * Real.log 4 :=
      mul_le_mul_of_nonneg_right hk2.le hlog4pos.le
    have : c * Real.log (Real.log N) ≤ c * ((768 / c + 1) * Real.log 4) + c * (11 + 2 / c) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
    rw [e1, e2] at this
    nlinarith
  have : c * N * Real.log (Real.log N) = (c * Real.log (Real.log N)) * N := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hfin hNR.le

end Erdos142Lean.Roth
