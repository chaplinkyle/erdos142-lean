/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bourgain.Iter

/-!
# Iterating the Bohr-set increment with a moving density floor

`Erdos142Lean.Bourgain.exists_dense_bohr` runs `Erdos142Lean.Bourgain.bourgain_step` with the
*initial* density `a` as the floor throughout, so every step gains only `a²/4096` and `≍ a⁻²` steps
are needed. Here the floor is reset at every step to the current lower bound `β` for the density, so
a step gains `β²/4096`. Equivalently (and this is how the bookkeeping is done), the potential `1/β`
drops by at least `1/8192` per step, so the density doubles from `β` within `4096/β` steps and the
whole iteration stops after `S(a) = ⌈8192/a⌉` steps: total rank and step count `≍ a⁻¹` instead of
`a⁻²`. The regularity constant `β²/8192` only becomes weaker as `β` grows, so regular Bohr sets
produced at one step remain admissible at the next.

## Main results

* `inv_add_sq_le`: `1/(β + β²/4096) ≤ 1/β - 1/8192` for `0 < β ≤ 1`;
* `exists_dense_bohr_doubling`: the invariant after `k ≤ S(a)` steps;
* `card_lt_of_threeAPFree_doubling`: `|G| < (64/a²) L(a)^(2S(S+1))` with `L = 128 J³`,
  `J = ⌈73728 (S + 1)/a²⌉`.

## References

* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), no. 5,
  968–984.
-/

namespace Erdos142Lean.Bourgain

open Finset Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Number of steps with a moving floor: `S(a) = ⌈8192/a⌉`. -/
noncomputable def dSteps (a : ℝ) : ℕ := ⌈8192 / a⌉₊

/-- Regularity parameter: `J(a) = ⌈73728 (S(a) + 1)/a²⌉`. -/
noncomputable def dReg (a : ℝ) : ℕ := ⌈73728 * ((dSteps a : ℝ) + 1) / a ^ 2⌉₊

/-- Radius-loss factor `L(a) = 128 J(a)³`. -/
noncomputable def dLoss (a : ℝ) : ℝ := 128 * (dReg a : ℝ) ^ 3

/-- The regularity parameter of the moving-floor iteration is positive. -/
lemma dReg_pos {a : ℝ} (ha : 0 < a) : 0 < dReg a := by
  unfold dReg; exact Nat.ceil_pos.mpr (by positivity)

/-- The radius loss of the moving-floor iteration is at least `1`. -/
lemma one_le_dLoss {a : ℝ} (ha : 0 < a) : 1 ≤ dLoss a := by
  have : (1 : ℝ) ≤ dReg a := by exact_mod_cast dReg_pos ha
  unfold dLoss; nlinarith [pow_le_pow_left₀ zero_le_one this 3]

/-- The potential `1/β` drops by `1/8192` when `β` grows to `β + β²/4096`. -/
lemma inv_add_sq_le {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) :
    1 / (β + β ^ 2 / 4096) ≤ 1 / β - 1 / 8192 := by
  have h1 : 0 < β + β ^ 2 / 4096 := by positivity
  rw [div_le_iff₀ h1]
  have : (1 / β - 1 / 8192) * (β + β ^ 2 / 4096) = 1 + β / 4096 - β / 8192 - β ^ 2 / 33554432 := by
    field_simp; ring
  rw [this]
  nlinarith

/-- Size loss along the iteration, for a general regularity parameter `J`. -/
lemma size_loss_le {J S k d : ℕ} (hJ : 0 < J) {ρ : ℝ} (hρ1 : ρ ≤ 1) (hd : d ≤ k) (hk : k < S)
    (hρ : 1 / (128 * (J : ℝ) ^ 3) ^ k ≤ ρ) :
    1 / (128 * (J : ℝ) ^ 3) ^ (2 * S * (S + 1)) ≤ (ρ / (44 * J)) ^ (2 * d) := by
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hL : (1 : ℝ) ≤ 128 * (J : ℝ) ^ 3 := by nlinarith [pow_le_pow_left₀ zero_le_one hJ1 3]
  have hLpos : (0 : ℝ) < 128 * (J : ℝ) ^ 3 := by linarith
  have h44 : 44 * (J : ℝ) ≤ 128 * (J : ℝ) ^ 3 := by
    have h2 : (J : ℝ) ≤ (J : ℝ) ^ 2 := by nlinarith
    have : (J : ℝ) ^ 3 = (J : ℝ) ^ 2 * J := by ring
    nlinarith
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hb : 1 / (128 * (J : ℝ) ^ 3) ^ (k + 1) ≤ ρ / (44 * J) := by
    rw [pow_succ, ← div_div]
    calc 1 / (128 * (J : ℝ) ^ 3) ^ k / (128 * (J : ℝ) ^ 3) ≤ ρ / (128 * (J : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right hρ hLpos.le
      _ ≤ ρ / (44 * J) := div_le_div_of_nonneg_left hρ0 (by positivity) h44
  have hb1 : ρ / (44 * J) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hb0 : 0 < 1 / (128 * (J : ℝ) ^ 3) ^ (k + 1) := by positivity
  calc 1 / (128 * (J : ℝ) ^ 3) ^ (2 * S * (S + 1))
      ≤ 1 / (128 * (J : ℝ) ^ 3) ^ ((k + 1) * (2 * k)) := by
        apply one_div_le_one_div_of_le (by positivity)
        apply pow_le_pow_right₀ hL
        have : k + 1 ≤ S + 1 := by omega
        have : 2 * k ≤ 2 * S := by omega
        calc (k + 1) * (2 * k) ≤ (S + 1) * (2 * S) := Nat.mul_le_mul ‹_› ‹_›
          _ = 2 * S * (S + 1) := by ring
    _ = (1 / (128 * (J : ℝ) ^ 3) ^ (k + 1)) ^ (2 * k) := by rw [one_div_pow, ← pow_mul]
    _ ≤ (ρ / (44 * J)) ^ (2 * k) := pow_le_pow_left₀ hb0.le hb _
    _ ≤ (ρ / (44 * J)) ^ (2 * d) := pow_le_pow_of_le_one (by positivity) hb1 (by omega)

omit [DecidableEq G] in
/-- **Iteration with a moving floor.** Let `G` have odd order, `0 < a`, and `A ⊆ G`
3-AP-free with `|A| ≥ a|G|`, and assume `|G| ≥ (64/a²) L(a)^(2S(S+1))`. For every
`k ≤ S(a)` there are a regular Bohr set `B(Γ, ρ)` of rank `≤ k`, radius `ρ ≥ L(a)^{-k}`, a
density floor `β ≥ a` with `1/β ≤ 1/a - k/8192`, and a 3-AP-free `A' ⊆ B(Γ, ρ)` with
`|A'| ≥ β |B(Γ, ρ)|`. -/
theorem exists_dense_bohr_doubling (hodd : Odd (Fintype.card G)) {a : ℝ} (ha : 0 < a)
    (A : Finset G) (hfree : ThreeAPFree (A : Set G))
    (hdens : a * Fintype.card G ≤ A.card)
    (hG : 64 / a ^ 2 * dLoss a ^ (2 * dSteps a * (dSteps a + 1)) ≤ Fintype.card G) :
    ∀ k ≤ dSteps a, ∃ (Γ : Finset (AddChar G ℂ)) (ρ β : ℝ) (A' : Finset G), Γ.card ≤ k ∧
      1 / dLoss a ^ k ≤ ρ ∧ ρ ≤ 1 ∧ a ≤ β ∧ 1 / β ≤ 1 / a - k / 8192 ∧
      IsRegularRadius Γ ρ (ρ / (2 * dReg a)) (β ^ 2 / 8192) ∧ A' ⊆ bohr Γ ρ ∧
      ThreeAPFree (A' : Set G) ∧ β * (bohr Γ ρ).card ≤ A'.card := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, 1, a, A, le_rfl, by simp, le_rfl, le_rfl, by simp, ?_, by simp [bohr_empty],
      hfree, ?_⟩
    · unfold IsRegularRadius; rw [bohr_empty, bohr_empty]
      have : (0 : ℝ) ≤ a ^ 2 / 8192 * (univ : Finset G).card := by positivity
      linarith
    · rw [bohr_empty, Finset.card_univ]; exact hdens
  | succ k ih =>
    intro hk
    obtain ⟨Γ, ρ, β, A', hΓ, hρl, hρ1, haβ, hpot, hreg, hA'B, hfree', hdens'⟩ := ih (by omega)
    have hL := one_le_dLoss ha
    have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρl
    have hβ : 0 < β := lt_of_lt_of_le ha haβ
    have hBpos : (0 : ℝ) < (bohr Γ ρ).card := by
      exact_mod_cast (bohr_nonempty Γ hρ.le).card_pos
    have hβ1 : β ≤ 1 := by
      have : (A'.card : ℝ) ≤ (bohr Γ ρ).card := by exact_mod_cast Finset.card_le_card hA'B
      nlinarith
    have hΓJ : 9 * ((Γ.card : ℝ) + 1) ≤ β ^ 2 / 8192 * dReg a := by
      have h1 : 73728 * ((dSteps a : ℝ) + 1) / a ^ 2 ≤ dReg a := Nat.le_ceil _
      have h2 : ((Γ.card : ℝ) + 1) ≤ dSteps a + 1 := by
        have : Γ.card ≤ dSteps a := by omega
        exact_mod_cast Nat.add_le_add_right this 1
      rw [div_le_iff₀ (by positivity)] at h1
      have h3 : a ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ ha.le haβ 2
      have h4 : (0 : ℝ) ≤ dReg a := Nat.cast_nonneg _
      have h5 : a ^ 2 * (dReg a : ℝ) ≤ β ^ 2 * dReg a := mul_le_mul_of_nonneg_right h3 h4
      nlinarith
    have hsize : 64 / β ^ 2 ≤ (ρ / (44 * dReg a)) ^ (2 * Γ.card) * Fintype.card G := by
      have hs := size_loss_le (dReg_pos ha) hρ1 hΓ (show k < dSteps a by omega) hρl
      rw [← dLoss] at hs
      have hLp : 0 < dLoss a ^ (2 * dSteps a * (dSteps a + 1)) := by positivity
      have h64 : 64 / β ^ 2 ≤ 64 / a ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ ha.le haβ 2)
      calc 64 / β ^ 2 ≤ 64 / a ^ 2 := h64
        _ = 1 / dLoss a ^ (2 * dSteps a * (dSteps a + 1)) *
            (64 / a ^ 2 * dLoss a ^ (2 * dSteps a * (dSteps a + 1))) := by
              field_simp
        _ ≤ (ρ / (44 * dReg a)) ^ (2 * Γ.card) * Fintype.card G :=
            mul_le_mul hs hG (by positivity) (by positivity)
    obtain ⟨Γ', ρ', A'', hΓ', hρ'l, hρ'u, hreg', hA''B, hfree'', hdens''⟩ :=
      bourgain_step hodd hβ hβ1 (dReg_pos ha) Γ hΓJ hρ hρ1 hreg A' hA'B hfree' hdens' hsize
    refine ⟨Γ', ρ', β + β ^ 2 / 4096, A'', by omega, ?_, hρ'u.trans hρ1, ?_, ?_, ?_, hA''B,
      hfree'', ?_⟩
    · have : 1 / dLoss a ^ (k + 1) ≤ ρ / dLoss a := by
        rw [pow_succ, ← div_div]
        exact div_le_div_of_nonneg_right hρl (by linarith)
      exact this.trans hρ'l
    · have : 0 ≤ β ^ 2 / 4096 := by positivity
      linarith
    · have := inv_add_sq_le hβ hβ1
      push_cast; linarith
    · refine hreg'.mono le_rfl ?_
      have : β ^ 2 ≤ (β + β ^ 2 / 4096) ^ 2 :=
        pow_le_pow_left₀ hβ.le (le_add_of_nonneg_right (by positivity)) 2
      linarith
    · have hα : β ≤ (A'.card : ℝ) / (bohr Γ ρ).card := by
        rw [le_div_iff₀ hBpos]; exact hdens'
      have : (β + β ^ 2 / 4096) * (bohr Γ' ρ').card ≤
          ((A'.card : ℝ) / (bohr Γ ρ).card + β ^ 2 / 4096) * (bohr Γ' ρ').card :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact this.trans hdens''

omit [DecidableEq G] in
/-- **Bound with a moving floor.** If `G` has odd order and `A ⊆ G` is 3-AP-free with
`|A| ≥ a|G|`, `0 < a`, then `|G| < (64/a²) L(a)^(2S(a)(S(a)+1))`. -/
theorem card_lt_of_threeAPFree_doubling (hodd : Odd (Fintype.card G)) {a : ℝ} (ha : 0 < a)
    (A : Finset G) (hfree : ThreeAPFree (A : Set G))
    (hdens : a * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 64 / a ^ 2 * dLoss a ^ (2 * dSteps a * (dSteps a + 1)) := by
  classical
  by_contra hG
  push Not at hG
  obtain ⟨Γ, ρ, β, A', -, -, -, haβ, hpot, -, -, -, -⟩ :=
    exists_dense_bohr_doubling hodd ha A hfree hdens hG (dSteps a) le_rfl
  have hβ : 0 < β := lt_of_lt_of_le ha haβ
  have hS : 8192 / a ≤ dSteps a := Nat.le_ceil _
  have h1 : 1 / a - (dSteps a : ℝ) / 8192 ≤ 0 := by
    have : 1 / a = 8192 / a / 8192 := by field_simp
    rw [this]; linarith
  have : 0 < 1 / β := by positivity
  linarith

end Erdos142Lean.Bourgain
