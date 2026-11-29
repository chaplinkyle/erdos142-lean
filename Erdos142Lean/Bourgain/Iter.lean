/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bourgain.Step

/-!
# Iterating the Bohr-set density increment

Starting from a 3-AP-free set `A` of density `a` in a finite abelian group `G` of odd order
(viewed inside the trivial Bohr set `B(∅, 1) = G`), we apply `Erdos142Lean.Bourgain.bourgain_step`
`K = ⌈4096/a²⌉` times. Each step raises the relative density by `a²/4096`, raises the rank by at
most one and shrinks the radius by at most `L = 128 J³`. Since densities never exceed `1`, the
iteration cannot be carried out `K` times, which forces

`|G| < (64/a²) · L^(2K(K+1))`   (`card_lt_of_threeAPFree`).

## Main results

* `Erdos142Lean.Bourgain.exists_dense_bohr`: the invariant after `k ≤ K` steps.
* `Erdos142Lean.Bourgain.card_lt_of_threeAPFree`: the resulting bound on `|G|`.

## References

* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), no. 5,
  968–984.
-/

namespace Erdos142Lean.Bourgain

open Finset Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Number of increment steps: `K(a) = ⌈4096/a²⌉`. -/
noncomputable def numSteps (a : ℝ) : ℕ := ⌈4096 / a ^ 2⌉₊

/-- Regularity parameter: `J(a) = ⌈73728 (K(a) + 1)/a²⌉`. -/
noncomputable def regParam (a : ℝ) : ℕ := ⌈73728 * ((numSteps a : ℝ) + 1) / a ^ 2⌉₊

/-- The radius-loss factor `L(a) = 128 J(a)³`. -/
noncomputable def radLoss (a : ℝ) : ℝ := 128 * (regParam a : ℝ) ^ 3

omit [Fintype G] [DecidableEq G] in
/-- The Bohr set with no frequencies is everything. -/
lemma bohr_empty (ρ : ℝ) [Fintype G] : bohr (∅ : Finset (AddChar G ℂ)) ρ = univ := by
  ext x; simp [mem_bohr]

/-- The regularity parameter is positive. -/
lemma regParam_pos {a : ℝ} (ha : 0 < a) : 0 < regParam a := by
  unfold regParam; exact Nat.ceil_pos.mpr (by positivity)

/-- The radius loss per step is at least `1`. -/
lemma one_le_radLoss {a : ℝ} (ha : 0 < a) : 1 ≤ radLoss a := by
  have : (1 : ℝ) ≤ regParam a := by exact_mod_cast regParam_pos ha
  unfold radLoss; nlinarith [pow_le_pow_left₀ zero_le_one this 3]

/-- The regularity parameter is large enough for `exists_isRegularRadius` at every rank. -/
lemma nine_le_regParam {a : ℝ} (ha : 0 < a) {d : ℕ} (hd : d + 1 ≤ numSteps a + 1) :
    9 * ((d : ℝ) + 1) ≤ a ^ 2 / 8192 * regParam a := by
  have h1 : 73728 * ((numSteps a : ℝ) + 1) / a ^ 2 ≤ regParam a := Nat.le_ceil _
  have h2 : ((d : ℝ) + 1) ≤ numSteps a + 1 := by exact_mod_cast hd
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith

/-- The size loss of the Bohr sets over the whole iteration is controlled by `radLoss`. -/
lemma sizeLoss_le {a : ℝ} (ha : 0 < a) {ρ : ℝ} (hρ1 : ρ ≤ 1) {k d : ℕ} (hd : d ≤ k)
    (hk : k < numSteps a) (hρ : 1 / radLoss a ^ k ≤ ρ) :
    1 / radLoss a ^ (2 * numSteps a * (numSteps a + 1)) ≤
      (ρ / (44 * regParam a)) ^ (2 * d) := by
  have hL := one_le_radLoss ha
  have hJ : (1 : ℝ) ≤ regParam a := by exact_mod_cast regParam_pos ha
  have hLpos : 0 < radLoss a := by linarith
  have h44 : 44 * (regParam a : ℝ) ≤ radLoss a := by
    unfold radLoss
    have : (regParam a : ℝ) ≤ (regParam a : ℝ) ^ 3 := by
      have h2 : (regParam a : ℝ) ≤ (regParam a : ℝ) ^ 2 := by nlinarith
      have : (regParam a : ℝ) ^ 3 = (regParam a : ℝ) ^ 2 * regParam a := by ring
      nlinarith
    linarith
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
  have hb : 1 / radLoss a ^ (k + 1) ≤ ρ / (44 * regParam a) := by
    rw [pow_succ, ← div_div]
    calc 1 / radLoss a ^ k / radLoss a ≤ ρ / radLoss a :=
          div_le_div_of_nonneg_right hρ hLpos.le
      _ ≤ ρ / (44 * regParam a) := div_le_div_of_nonneg_left hρ0 (by positivity) h44
  have hb1 : ρ / (44 * regParam a) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hb0 : 0 < 1 / radLoss a ^ (k + 1) := by positivity
  calc 1 / radLoss a ^ (2 * numSteps a * (numSteps a + 1))
      ≤ 1 / radLoss a ^ ((k + 1) * (2 * k)) := by
        apply one_div_le_one_div_of_le (by positivity)
        apply pow_le_pow_right₀ hL
        have : k + 1 ≤ numSteps a + 1 := by omega
        have : 2 * k ≤ 2 * numSteps a := by omega
        calc (k + 1) * (2 * k) ≤ (numSteps a + 1) * (2 * numSteps a) := Nat.mul_le_mul ‹_› ‹_›
          _ = 2 * numSteps a * (numSteps a + 1) := by ring
    _ = (1 / radLoss a ^ (k + 1)) ^ (2 * k) := by rw [one_div_pow, ← pow_mul]
    _ ≤ (ρ / (44 * regParam a)) ^ (2 * k) := pow_le_pow_left₀ hb0.le hb _
    _ ≤ (ρ / (44 * regParam a)) ^ (2 * d) :=
        pow_le_pow_of_le_one (by positivity) hb1 (by omega)

omit [DecidableEq G] in
/-- **The iteration.** If `G` has odd order, `0 < a ≤ 1`, `A ⊆ G` is 3-AP-free with
`|A| ≥ a|G|` and `|G| ≥ (64/a²) L^(2K(K+1))`, then for every `k ≤ K` there is a regular Bohr set
`B(Γ, ρ)` of rank `≤ k` and radius `ρ ≥ L^{-k}` containing a 3-AP-free set of relative density
`≥ a + k a²/4096`. -/
theorem exists_dense_bohr (hodd : Odd (Fintype.card G)) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (A : Finset G) (hfree : ThreeAPFree (A : Set G)) (hdens : a * Fintype.card G ≤ A.card)
    (hG : 64 / a ^ 2 * radLoss a ^ (2 * numSteps a * (numSteps a + 1)) ≤ Fintype.card G) :
    ∀ k ≤ numSteps a, ∃ (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (A' : Finset G), Γ.card ≤ k ∧
      1 / radLoss a ^ k ≤ ρ ∧ ρ ≤ 1 ∧
      IsRegularRadius Γ ρ (ρ / (2 * regParam a)) (a ^ 2 / 8192) ∧ A' ⊆ bohr Γ ρ ∧
      ThreeAPFree (A' : Set G) ∧ (a + k * (a ^ 2 / 4096)) * (bohr Γ ρ).card ≤ A'.card := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨∅, 1, A, le_rfl, by simp, le_rfl, ?_, by simp [bohr_empty], hfree, ?_⟩
    · unfold IsRegularRadius; rw [bohr_empty, bohr_empty]
      have : (0 : ℝ) ≤ a ^ 2 / 8192 * (univ : Finset G).card := by positivity
      linarith
    · rw [bohr_empty, Finset.card_univ]; simpa using hdens
  | succ k ih =>
    intro hk
    obtain ⟨Γ, ρ, A', hΓ, hρl, hρ1, hreg, hA'B, hfree', hdens'⟩ := ih (by omega)
    have hL := one_le_radLoss ha
    have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρl
    have hBpos : (0 : ℝ) < (bohr Γ ρ).card := by
      exact_mod_cast (bohr_nonempty Γ hρ.le).card_pos
    have hdensa : a * (bohr Γ ρ).card ≤ A'.card := by
      have : a * ((bohr Γ ρ).card : ℝ) ≤ (a + k * (a ^ 2 / 4096)) * (bohr Γ ρ).card :=
        mul_le_mul_of_nonneg_right (by have : (0 : ℝ) ≤ k * (a ^ 2 / 4096) := by positivity
                                       linarith) hBpos.le
      linarith
    have hΓJ := nine_le_regParam ha (d := Γ.card) (by omega)
    have hsize : 64 / a ^ 2 ≤ (ρ / (44 * regParam a)) ^ (2 * Γ.card) * Fintype.card G := by
      have hs := sizeLoss_le ha hρ1 hΓ (by omega) hρl
      have hLp : 0 < radLoss a ^ (2 * numSteps a * (numSteps a + 1)) := by positivity
      calc 64 / a ^ 2 = 1 / radLoss a ^ (2 * numSteps a * (numSteps a + 1)) *
            (64 / a ^ 2 * radLoss a ^ (2 * numSteps a * (numSteps a + 1))) := by
              field_simp
        _ ≤ (ρ / (44 * regParam a)) ^ (2 * Γ.card) * Fintype.card G :=
            mul_le_mul hs hG (by positivity) (by positivity)
    obtain ⟨Γ', ρ', A'', hΓ', hρ'l, hρ'u, hreg', hA''B, hfree'', hdens''⟩ :=
      bourgain_step hodd ha ha1 (regParam_pos ha) Γ hΓJ hρ hρ1 hreg A' hA'B hfree' hdensa hsize
    refine ⟨Γ', ρ', A'', by omega, ?_, hρ'u.trans hρ1, hreg', hA''B, hfree'', ?_⟩
    · have : 1 / radLoss a ^ (k + 1) ≤ ρ / radLoss a := by
        rw [pow_succ, ← div_div]
        exact div_le_div_of_nonneg_right hρl (by linarith)
      exact this.trans hρ'l
    · have hα : a + k * (a ^ 2 / 4096) ≤ (A'.card : ℝ) / (bohr Γ ρ).card := by
        rw [le_div_iff₀ hBpos]; exact hdens'
      have : (a + ((k + 1 : ℕ) : ℝ) * (a ^ 2 / 4096)) * (bohr Γ' ρ').card ≤
          ((A'.card : ℝ) / (bohr Γ ρ).card + a ^ 2 / 4096) * (bohr Γ' ρ').card := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        push_cast; linarith
      exact this.trans hdens''

omit [DecidableEq G] in
/-- **Bourgain-type bound in a finite abelian group of odd order.** If `A ⊆ G` is 3-AP-free
with `|A| ≥ a|G|` (`0 < a ≤ 1`), then `|G| < (64/a²) L(a)^(2K(a)(K(a)+1))`. -/
theorem card_lt_of_threeAPFree (hodd : Odd (Fintype.card G)) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (A : Finset G) (hfree : ThreeAPFree (A : Set G))
    (hdens : a * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 64 / a ^ 2 * radLoss a ^ (2 * numSteps a * (numSteps a + 1)) := by
  classical
  by_contra hG
  push Not at hG
  obtain ⟨Γ, ρ, A', -, hρl, -, -, hA'B, -, hdens'⟩ :=
    exists_dense_bohr hodd ha ha1 A hfree hdens hG (numSteps a) le_rfl
  have hL := one_le_radLoss ha
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρl
  have hBpos : (0 : ℝ) < (bohr Γ ρ).card := by
    exact_mod_cast (bohr_nonempty Γ hρ.le).card_pos
  have hK : 4096 / a ^ 2 ≤ numSteps a := Nat.le_ceil _
  have hK' : 1 ≤ (numSteps a : ℝ) * (a ^ 2 / 4096) := by
    rw [div_le_iff₀ (by positivity)] at hK; nlinarith
  have hcard : (A'.card : ℝ) ≤ (bohr Γ ρ).card := by exact_mod_cast Finset.card_le_card hA'B
  nlinarith

end Erdos142Lean.Bourgain
