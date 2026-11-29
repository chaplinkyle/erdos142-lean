/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bourgain.Iter
import Erdos142Lean.ForMathlib.Combinatorics.ThreeAPFreeAffine

/-!
# A Bourgain-type bound `r₃(N) ≪ N / (log N)^(1/5)`

Consequences of the Bohr-set density increment `Erdos142Lean.Bourgain.card_lt_of_threeAPFree`,
run with a fixed density floor (`≍ a⁻²` steps). The exponent `1/5` is superseded by
`Erdos142Lean.Bourgain.Sharp`. It is kept because it is the simplest complete form of the
iteration.

## Main results

* `Erdos142Lean.Bourgain.pow_five_mul_log_card_lt`: a 3AP-free set of density `a` in a finite
  abelian group `G` of odd order satisfies `a⁵ log |G| < 2³⁴`.
* `Erdos142Lean.Bourgain.rothNumberNat_pow_five_mul_log_le`:
  `r₃(N)⁵ · log(2N + 1) ≤ 2³⁴ (2N + 1)⁵`.
* `Erdos142Lean.Bourgain.rothNumberNat_le_div`: `r₃(N) ≤ 335 N / (log N)^(1/5)` for `N ≥ 2`.

## References

* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), no. 5,
  968–984.
-/

namespace Erdos142Lean.Bourgain

open Asymptotics Filter Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `numSteps a ≤ 4097 / a²` (with `u = 1 / a ≥ 1`). -/
lemma numSteps_le {a u : ℝ} (ha : 0 < a) (hu : u = 1 / a) (hu1 : 1 ≤ u) :
    (numSteps a : ℝ) ≤ 4097 * u ^ 2 := by
  have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4096 / a ^ 2)
  have : 4096 / a ^ 2 = 4096 * u ^ 2 := by rw [hu]; field_simp
  unfold numSteps; nlinarith

/-- `regParam a ≤ 2²⁹ / a⁴` (with `u = 1 / a ≥ 1`). -/
lemma regParam_le {a u : ℝ} (ha : 0 < a) (hu : u = 1 / a) (hu1 : 1 ≤ u) :
    (regParam a : ℝ) ≤ 2 ^ 29 * u ^ 4 := by
  have hK := numSteps_le ha hu hu1
  have h := Nat.ceil_lt_add_one
    (by positivity : (0 : ℝ) ≤ 73728 * ((numSteps a : ℝ) + 1) / a ^ 2)
  have : 73728 * ((numSteps a : ℝ) + 1) / a ^ 2 = 73728 * ((numSteps a : ℝ) + 1) * u ^ 2 := by
    rw [hu]; field_simp
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  have hu4 : u ^ 4 = u ^ 2 * u ^ 2 := by ring
  unfold regParam
  nlinarith

/-- `radLoss a ≤ (2 / a)⁹⁴` (with `u = 1 / a ≥ 1`). -/
lemma radLoss_le {a u : ℝ} (ha : 0 < a) (hu : u = 1 / a) (hu1 : 1 ≤ u) :
    radLoss a ≤ (2 * u) ^ 94 := by
  have hJ := regParam_le ha hu hu1
  have hJ0 : (0 : ℝ) ≤ regParam a := Nat.cast_nonneg _
  have h1 : (regParam a : ℝ) ^ 3 ≤ (2 ^ 29 * u ^ 4) ^ 3 := pow_le_pow_left₀ hJ0 hJ 3
  have h2 : u ^ 12 ≤ u ^ 94 := pow_le_pow_right₀ hu1 (by norm_num)
  unfold radLoss
  calc 128 * (regParam a : ℝ) ^ 3 ≤ 128 * (2 ^ 29 * u ^ 4) ^ 3 := by linarith
    _ = 2 ^ 94 * u ^ 12 := by ring
    _ ≤ 2 ^ 94 * u ^ 94 := by linarith
    _ = (2 * u) ^ 94 := by ring

omit [DecidableEq G] in
/-- **Bourgain-type bound in a group.** If `G` has odd order and `A ⊆ G` is 3-AP-free with
`|A| ≥ a|G|`, `0 < a ≤ 1`, then `a⁵ log |G| < 2³⁴`. -/
theorem pow_five_mul_log_card_lt (hodd : Odd (Fintype.card G)) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) (A : Finset G) (hfree : ThreeAPFree (A : Set G))
    (hdens : a * Fintype.card G ≤ A.card) :
    a ^ 5 * Real.log (Fintype.card G) < 2 ^ 34 := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / a := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ ha]; linarith
  have hau : a * u = 1 := by rw [hu]; field_simp
  have hlt := card_lt_of_threeAPFree hodd ha ha1 A hfree hdens
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * numSteps a * (numSteps a + 1) := ⟨_, rfl⟩
  rw [← hE] at hlt
  have hK := numSteps_le ha hu hu1
  have hEle : (E : ℝ) ≤ 2 ^ 26 * u ^ 4 := by
    rw [hE]; push_cast
    have hK0 : (0 : ℝ) ≤ numSteps a := Nat.cast_nonneg _
    have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
    have h1 : (numSteps a : ℝ) + 1 ≤ 4098 * u ^ 2 := by linarith
    have h2 : 2 * (numSteps a : ℝ) * ((numSteps a : ℝ) + 1) ≤ 2 * (4097 * u ^ 2) * (4098 * u ^ 2) :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    nlinarith
  have hL := radLoss_le ha hu hu1
  have hL1 := one_le_radLoss ha
  have h64 : 64 / a ^ 2 ≤ (2 * u) ^ 6 := by
    have : 64 / a ^ 2 = 64 * u ^ 2 := by rw [hu]; field_simp
    rw [this]
    have : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
    nlinarith
  have hP : 64 / a ^ 2 * radLoss a ^ E ≤ (2 * u) ^ (6 + 94 * E) := by
    rw [pow_add, pow_mul]
    exact mul_le_mul h64 (pow_le_pow_left₀ (by linarith) hL E) (by positivity) (by positivity)
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hlog : Real.log (Fintype.card G) < (6 + 94 * E) * (2 * u) := by
    have h1 : Real.log (Fintype.card G) < Real.log ((2 * u) ^ (6 + 94 * E)) :=
      Real.log_lt_log hGpos (hlt.trans_le hP)
    rw [Real.log_pow] at h1
    have h2 : Real.log (2 * u) ≤ 2 * u - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : (0 : ℝ) ≤ ((6 + 94 * E : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    push_cast at h1 h4 ⊢
    nlinarith
  have hbound : (6 + 94 * (E : ℝ)) * (2 * u) ≤ 2 ^ 34 * u ^ 5 := by
    have hu5 : u ≤ u ^ 5 := by
      have := pow_le_pow_right₀ hu1 (by norm_num : 1 ≤ 5); simpa using this
    have h1 : (6 + 94 * (E : ℝ)) * (2 * u) = 12 * u + 188 * (E * u) := by ring
    have h2 : (E : ℝ) * u ≤ 2 ^ 26 * u ^ 4 * u := mul_le_mul_of_nonneg_right hEle (by linarith)
    have h3 : 2 ^ 26 * u ^ 4 * u = 2 ^ 26 * u ^ 5 := by ring
    nlinarith
  have ha5 : 0 < a ^ 5 := by positivity
  have hau5 : a ^ 5 * u ^ 5 = 1 := by rw [← mul_pow, hau, one_pow]
  have := mul_lt_mul_of_pos_left (hlog.trans_le hbound) ha5
  nlinarith

/-- **Bourgain-type bound for `rothNumberNat`.** `r₃(N)⁵ · log(2N + 1) ≤ 2³⁴ (2N + 1)⁵`. -/
theorem rothNumberNat_pow_five_mul_log_le (N : ℕ) :
    (rothNumberNat N : ℝ) ^ 5 * Real.log (2 * N + 1) ≤ 2 ^ 34 * (2 * N + 1) ^ 5 := by
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]; positivity
  obtain ⟨A, hAsub, hAcard, hA⟩ := rothNumberNat_spec N
  have hAN : ∀ a ∈ A, a < N := fun a ha => Finset.mem_range.mp (hAsub ha)
  set M := 2 * N + 1 with hM
  have hfree := Erdos142Lean.threeAPFree_cast_zmod (M := M) hAN (by omega) hA
  have hcard := Erdos142Lean.card_image_cast_zmod (M := M) (A := A)
    (fun a ha => by have := hAN a ha; omega)
  have hodd : Odd (Fintype.card (ZMod M)) := by rw [ZMod.card]; exact ⟨N, rfl⟩
  have hMR : (0 : ℝ) < M := by positivity
  have hNle : (rothNumberNat N : ℝ) ≤ N := by exact_mod_cast rothNumberNat_le N
  have hpR : (0 : ℝ) < rothNumberNat N := by exact_mod_cast hpos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = rothNumberNat N / M := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one hMR, hM]; push_cast; linarith
  have hdens : a * Fintype.card (ZMod M) ≤ (A.image fun a : ℕ => (a : ZMod M)).card := by
    rw [ZMod.card, hcard, hAcard, ha, div_mul_cancel₀ _ hMR.ne']
  have key := pow_five_mul_log_card_lt hodd ha0 ha1 _ hfree hdens
  rw [ZMod.card] at key
  have hMcast : ((M : ℕ) : ℝ) = 2 * N + 1 := by rw [hM]; push_cast; ring
  rw [hMcast] at key
  rw [ha, div_pow] at key
  have hM5 : (0 : ℝ) < (2 * N + 1) ^ 5 := by positivity
  rw [hMcast] at key
  have := (div_mul_eq_mul_div ((rothNumberNat N : ℝ) ^ 5) ((2 * N + 1 : ℝ) ^ 5)
    (Real.log (2 * N + 1))) ▸ key
  rw [div_lt_iff₀ hM5] at this
  linarith

/-- **`r₃(N) ≤ 335 N / (log N)^(1/5)`** for `N ≥ 2`. -/
theorem rothNumberNat_le_div (N : ℕ) (hN : 2 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 335 * N / Real.log N ^ (1 / 5 : ℝ) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hℓ : 0 < Real.log N := Real.log_pos (by linarith)
  have hℓ' : Real.log N ≤ Real.log (2 * N + 1) := Real.log_le_log (by linarith) (by linarith)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.log N ^ (1 / 5 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs5 : s ^ 5 = Real.log N := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]; norm_num
  rw [← hs, le_div_iff₀ hs0]
  have ht0 : (0 : ℝ) ≤ rothNumberNat N := Nat.cast_nonneg _
  have key := rothNumberNat_pow_five_mul_log_le N
  have h1 : ((rothNumberNat N : ℝ) * s) ^ 5 ≤ (335 * N) ^ 5 := by
    rw [mul_pow, hs5]
    have h2 : (rothNumberNat N : ℝ) ^ 5 * Real.log N ≤
        (rothNumberNat N : ℝ) ^ 5 * Real.log (2 * N + 1) :=
      mul_le_mul_of_nonneg_left hℓ' (by positivity)
    have h3 : (2 * (N : ℝ) + 1) ^ 5 ≤ (3 * N) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    have h4 : (2 : ℝ) ^ 34 * (3 * N) ^ 5 ≤ (335 * N) ^ 5 := by
      have : (0 : ℝ) ≤ (N : ℝ) ^ 5 := by positivity
      nlinarith
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1

end Erdos142Lean.Bourgain
