/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bourgain.Doubling
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Erdos142Lean.Bourgain.Bound

/-!
# Bourgain's bound `r₃(N) ≪ N (log log N / log N)^(1/2)`

Consequences of the moving-floor iteration
`Erdos142Lean.Bourgain.card_lt_of_threeAPFree_doubling` (`≍ a⁻¹` steps, each costing a factor
polynomial in `a` in the radius).

## Main results

* `Erdos142Lean.Bourgain.sq_mul_log_card_lt`: a 3AP-free set of density `a` in a finite abelian
  group `G` of odd order satisfies `a² log |G| < 2³⁵ (1 + log (1/a))`.
* `Erdos142Lean.Bourgain.cube_mul_log_card_lt`: hence `a³ log |G| < 2³⁵`.
* `Erdos142Lean.Bourgain.rothNumberNat_le_div_cbrt`: `r₃(N) ≤ 9754 N / (log N)^(1/3)` for
  `N ≥ 2`.
* `Erdos142Lean.Bourgain.rothNumberNat_sq_mul_log_le`:
  `r₃(N)² · log N ≤ 9 · 2³⁵ N² log log N` for `N ≥ 1024`.
* `Erdos142Lean.Bourgain.rothNumberNat_le_sqrt`:
  `r₃(N) ≤ 556092 N √(log log N / log N)` for `N ≥ 1024` (Bourgain's 1999 exponent).

## References

* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), no. 5,
  968–984.
-/

namespace Erdos142Lean.Bourgain

open Asymptotics Filter Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `S(a) ≤ 8193/a`. -/
lemma dSteps_le {a u : ℝ} (ha : 0 < a) (hu : u = 1 / a) (hu1 : 1 ≤ u) :
    (dSteps a : ℝ) ≤ 8193 * u := by
  have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 8192 / a)
  have : 8192 / a = 8192 * u := by rw [hu]; field_simp
  unfold dSteps; linarith

/-- `J(a) ≤ 2³⁰/a³`. -/
lemma dReg_le {a u : ℝ} (ha : 0 < a) (hu : u = 1 / a) (hu1 : 1 ≤ u) :
    (dReg a : ℝ) ≤ 2 ^ 30 * u ^ 3 := by
  have hS := dSteps_le ha hu hu1
  have h := Nat.ceil_lt_add_one
    (by positivity : (0 : ℝ) ≤ 73728 * ((dSteps a : ℝ) + 1) / a ^ 2)
  have : 73728 * ((dSteps a : ℝ) + 1) / a ^ 2 = 73728 * ((dSteps a : ℝ) + 1) * u ^ 2 := by
    rw [hu]; field_simp
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have h3 : u ^ 3 = u * u ^ 2 := by ring
  have hS1 : (dSteps a : ℝ) + 1 ≤ 8194 * u := by linarith
  have h4 : ((dSteps a : ℝ) + 1) * u ^ 2 ≤ 8194 * u * u ^ 2 :=
    mul_le_mul_of_nonneg_right hS1 (by positivity)
  unfold dReg
  nlinarith

/-- `L(a) ≤ 2⁹⁷/a⁹`. -/
lemma dLoss_le {a u : ℝ} (ha : 0 < a) (hu : u = 1 / a) (hu1 : 1 ≤ u) :
    dLoss a ≤ 2 ^ 97 * u ^ 9 := by
  have hJ := dReg_le ha hu hu1
  have h1 : (dReg a : ℝ) ^ 3 ≤ (2 ^ 30 * u ^ 3) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hJ 3
  unfold dLoss
  calc 128 * (dReg a : ℝ) ^ 3 ≤ 128 * (2 ^ 30 * u ^ 3) ^ 3 := by linarith
    _ = 2 ^ 97 * u ^ 9 := by ring

omit [DecidableEq G] in
/-- **Bourgain's bound in a group.** If `G` has odd order and `A ⊆ G` is 3-AP-free with
`|A| ≥ a|G|`, `0 < a ≤ 1`, then `a² log |G| < 2³⁵ (1 + log (1/a))`. -/
theorem sq_mul_log_card_lt (hodd : Odd (Fintype.card G)) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (A : Finset G) (hfree : ThreeAPFree (A : Set G)) (hdens : a * Fintype.card G ≤ A.card) :
    a ^ 2 * Real.log (Fintype.card G) < 2 ^ 35 * (1 + Real.log (1 / a)) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / a := ⟨_, rfl⟩
  rw [← hu]
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ ha]; linarith
  have hu0 : 0 < u := by linarith
  have hau : a * u = 1 := by rw [hu]; field_simp
  have hlt := card_lt_of_threeAPFree_doubling hodd ha A hfree hdens
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * dSteps a * (dSteps a + 1) := ⟨_, rfl⟩
  rw [← hE] at hlt
  have hS := dSteps_le ha hu hu1
  have hEle : (E : ℝ) ≤ 2 ^ 28 * u ^ 2 := by
    rw [hE]; push_cast
    have hS0 : (0 : ℝ) ≤ dSteps a := Nat.cast_nonneg _
    have h1 : (dSteps a : ℝ) + 1 ≤ 8194 * u := by linarith
    have h2 : 2 * (dSteps a : ℝ) * ((dSteps a : ℝ) + 1) ≤ 2 * (8193 * u) * (8194 * u) :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    nlinarith
  have hL1 := one_le_dLoss ha
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hℓ0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlog2 := Real.log_two_lt_d9
  -- log of the right-hand side
  have hlogP : Real.log (64 / a ^ 2 * dLoss a ^ E) =
      Real.log 64 + 2 * Real.log u + E * Real.log (dLoss a) := by
    have h64 : 64 / a ^ 2 = 64 * u ^ 2 := by rw [hu]; field_simp
    rw [h64, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num)
      (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog64 : Real.log 64 < 5 := by
    have : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hlogL : Real.log (dLoss a) ≤ 68 + 9 * Real.log u := by
    have h1 : Real.log (dLoss a) ≤ Real.log (2 ^ 97 * u ^ 9) :=
      Real.log_le_log (by linarith) (dLoss_le ha hu hu1)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have h1 : Real.log (Fintype.card G) < Real.log 64 + 2 * Real.log u + E * Real.log (dLoss a) := by
    rw [← hlogP]; exact Real.log_lt_log hGpos hlt
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have h2 : (E : ℝ) * Real.log (dLoss a) ≤ 2 ^ 28 * u ^ 2 * (68 + 9 * Real.log u) := by
    have hlL : 0 ≤ Real.log (dLoss a) := Real.log_nonneg hL1
    calc (E : ℝ) * Real.log (dLoss a) ≤ 2 ^ 28 * u ^ 2 * Real.log (dLoss a) :=
          mul_le_mul_of_nonneg_right hEle hlL
      _ ≤ 2 ^ 28 * u ^ 2 * (68 + 9 * Real.log u) :=
          mul_le_mul_of_nonneg_left hlogL (by positivity)
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  have h3 : Real.log (Fintype.card G) < 2 ^ 35 * u ^ 2 * (1 + Real.log u) := by
    have h4 : 5 + 2 * Real.log u ≤ u ^ 2 * (5 + 2 * Real.log u) := by
      have : 0 ≤ 5 + 2 * Real.log u := by linarith
      nlinarith
    nlinarith
  have ha2 : 0 < a ^ 2 := by positivity
  have hau2 : a ^ 2 * u ^ 2 = 1 := by rw [← mul_pow, hau, one_pow]
  have := mul_lt_mul_of_pos_left h3 ha2
  calc a ^ 2 * Real.log (Fintype.card G) < a ^ 2 * (2 ^ 35 * u ^ 2 * (1 + Real.log u)) := this
    _ = 2 ^ 35 * (1 + Real.log u) * (a ^ 2 * u ^ 2) := by ring
    _ = 2 ^ 35 * (1 + Real.log u) := by rw [hau2, mul_one]

omit [DecidableEq G] in
/-- **Cube form in a group.** Under the same hypotheses, `a³ log |G| < 2³⁵`. -/
theorem cube_mul_log_card_lt (hodd : Odd (Fintype.card G)) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (A : Finset G) (hfree : ThreeAPFree (A : Set G)) (hdens : a * Fintype.card G ≤ A.card) :
    a ^ 3 * Real.log (Fintype.card G) < 2 ^ 35 := by
  classical
  have h := sq_mul_log_card_lt hodd ha ha1 A hfree hdens
  have hl : 1 + Real.log (1 / a) ≤ 1 / a := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / a); linarith
  have h2 : a ^ 2 * Real.log (Fintype.card G) < 2 ^ 35 * (1 / a) :=
    h.trans_le (mul_le_mul_of_nonneg_left hl (by norm_num))
  have := mul_lt_mul_of_pos_left h2 ha
  have e1 : a * (a ^ 2 * Real.log (Fintype.card G)) = a ^ 3 * Real.log (Fintype.card G) := by
    ring
  have e2 : a * (2 ^ 35 * (1 / a)) = 2 ^ 35 := by field_simp
  linarith

/-- Transfer to `ZMod (2N + 1)`: a 3-AP-free `A ⊆ [0, N)` of size `r₃(N)` gives the data
for the group bounds, with density `a = r₃(N)/(2N + 1)`. -/
lemma exists_zmod_data (N : ℕ) :
    ∃ A : Finset (ZMod (2 * N + 1)), ThreeAPFree (A : Set (ZMod (2 * N + 1))) ∧
      (rothNumberNat N : ℝ) / (2 * N + 1) * Fintype.card (ZMod (2 * N + 1)) ≤ A.card ∧
      Odd (Fintype.card (ZMod (2 * N + 1))) := by
  obtain ⟨A, hAsub, hAcard, hA⟩ := rothNumberNat_spec N
  have hAN : ∀ a ∈ A, a < N := fun a ha => Finset.mem_range.mp (hAsub ha)
  have hfree := Erdos142Lean.threeAPFree_cast_zmod (M := 2 * N + 1) hAN (by omega) hA
  have hcard := Erdos142Lean.card_image_cast_zmod (M := 2 * N + 1) (A := A)
    (fun a ha => by have := hAN a ha; omega)
  refine ⟨_, hfree, ?_, by rw [ZMod.card]; exact ⟨N, rfl⟩⟩
  rw [ZMod.card, hcard, hAcard]
  have hM : (0 : ℝ) < 2 * N + 1 := by positivity
  push_cast
  rw [div_mul_cancel₀ _ hM.ne']

/-- **Cube form for `rothNumberNat`.** `r₃(N)³ · log(2N + 1) ≤ 2³⁵ (2N + 1)³`. -/
theorem rothNumberNat_cube_mul_log_le (N : ℕ) :
    (rothNumberNat N : ℝ) ^ 3 * Real.log (2 * N + 1) ≤ 2 ^ 35 * (2 * N + 1) ^ 3 := by
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]; positivity
  obtain ⟨A, hfree, hdens, hodd⟩ := exists_zmod_data N
  have hM : (0 : ℝ) < 2 * N + 1 := by positivity
  have hNle : (rothNumberNat N : ℝ) ≤ N := by exact_mod_cast rothNumberNat_le N
  have hpR : (0 : ℝ) < rothNumberNat N := by exact_mod_cast hpos
  have ha0 : 0 < (rothNumberNat N : ℝ) / (2 * N + 1) := by positivity
  have ha1 : (rothNumberNat N : ℝ) / (2 * N + 1) ≤ 1 := by rw [div_le_one hM]; linarith
  have key := cube_mul_log_card_lt hodd ha0 ha1 A hfree hdens
  rw [ZMod.card] at key
  push_cast at key
  rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at key
  linarith

/-- **`r₃(N) ≤ 9754 N / (log N)^(1/3)`** for `N ≥ 2`. -/
theorem rothNumberNat_le_div_cbrt (N : ℕ) (hN : 2 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 9754 * N / Real.log N ^ (1 / 3 : ℝ) := by
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hℓ : 0 < Real.log N := Real.log_pos (by linarith)
  have hℓ' : Real.log N ≤ Real.log (2 * N + 1) := Real.log_le_log (by linarith) (by linarith)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.log N ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs3 : s ^ 3 = Real.log N := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hℓ.le]; norm_num
  rw [← hs, le_div_iff₀ hs0]
  have key := rothNumberNat_cube_mul_log_le N
  have h1 : ((rothNumberNat N : ℝ) * s) ^ 3 ≤ (9754 * N) ^ 3 := by
    rw [mul_pow, hs3]
    have h2 : (rothNumberNat N : ℝ) ^ 3 * Real.log N ≤
        (rothNumberNat N : ℝ) ^ 3 * Real.log (2 * N + 1) :=
      mul_le_mul_of_nonneg_left hℓ' (by positivity)
    have h3 : (2 * (N : ℝ) + 1) ^ 3 ≤ (3 * N) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h4 : (2 : ℝ) ^ 35 * (3 * N) ^ 3 ≤ (9754 * N) ^ 3 := by
      have : (0 : ℝ) ≤ (N : ℝ) ^ 3 := by positivity
      nlinarith
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1

/-- `m log 2 ≤ log N` when `2^m ≤ N`. -/
lemma log_two_pow_ge {N : ℕ} {m : ℕ} (hN : 2 ^ m ≤ N) : m * Real.log 2 ≤ Real.log N := by
  have h : (2 : ℝ) ^ m ≤ N := by exact_mod_cast hN
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_pow] at this

/-- `e ≤ log N` for `N ≥ 1024`. -/
lemma exp_one_le_log {N : ℕ} (hN : 1024 ≤ N) : Real.exp 1 ≤ Real.log N := by
  have h := log_two_pow_ge (m := 10) (N := N) (by norm_num; omega)
  have := Real.log_two_gt_d9
  have := Real.exp_one_lt_d9
  push_cast at h; linarith

/-- `e² ≤ log(2N + 1)` for `N ≥ 1024`. -/
lemma exp_two_le_log {N : ℕ} (hN : 1024 ≤ N) : Real.exp 2 ≤ Real.log (2 * N + 1) := by
  have h := log_two_pow_ge (m := 11) (N := 2 * N + 1) (by norm_num; omega)
  have := Real.log_two_gt_d9
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  push_cast at h
  nlinarith

/-- `r₃(N)² · log(2N + 1) ≤ 2³⁵ (2N + 1)² · log log(2N + 1)` for `N ≥ 1024`. -/
theorem rothNumberNat_sq_mul_log_le_aux (N : ℕ) (hN : 1024 ≤ N) :
    (rothNumberNat N : ℝ) ^ 2 * Real.log (2 * N + 1) ≤
      2 ^ 35 * (2 * N + 1) ^ 2 * Real.log (Real.log (2 * N + 1)) := by
  have hX := exp_two_le_log hN
  have hX0 : 0 < Real.log (2 * N + 1) := lt_of_lt_of_le (Real.exp_pos 2) hX
  have hY : 2 ≤ Real.log (Real.log (2 * N + 1)) := by
    have := Real.log_le_log (Real.exp_pos 2) hX
    rwa [Real.log_exp] at this
  rcases Nat.eq_zero_or_pos (rothNumberNat N) with h0 | hpos
  · rw [h0]; simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]; positivity
  obtain ⟨A, hfree, hdens, hodd⟩ := exists_zmod_data N
  have hM : (0 : ℝ) < 2 * N + 1 := by positivity
  have hNle : (rothNumberNat N : ℝ) ≤ N := by exact_mod_cast rothNumberNat_le N
  have hpR : (0 : ℝ) < rothNumberNat N := by exact_mod_cast hpos
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = rothNumberNat N / (2 * N + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hM]; linarith
  rw [← ha] at hdens
  have key := sq_mul_log_card_lt hodd ha0 ha1 A hfree hdens
  rw [ZMod.card] at key
  push_cast at key
  obtain ⟨X, hXd⟩ : ∃ X, X = Real.log (2 * N + 1) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = Real.log X := ⟨_, rfl⟩
  rw [← hXd] at key hX0 ⊢
  rw [← hXd, ← hYd] at hY
  rw [← hYd]
  have hclaim : a ^ 2 * X ≤ 2 ^ 35 * Y := by
    by_cases h : a ^ 2 * X ≤ 1
    · linarith
    · push Not at h
      have h1 : 1 / a ^ 2 < X := by rw [div_lt_iff₀ (by positivity)]; linarith
      have h2 : Real.log (1 / a ^ 2) < Y := by
        rw [hYd]; exact Real.log_lt_log (by positivity) h1
      have h3 : Real.log (1 / a ^ 2) = 2 * Real.log (1 / a) := by
        rw [show 1 / a ^ 2 = (1 / a) ^ 2 by ring, Real.log_pow]; push_cast; ring
      nlinarith
  have hsq : (rothNumberNat N : ℝ) ^ 2 = a ^ 2 * (2 * N + 1) ^ 2 := by
    rw [ha]; field_simp
  rw [hsq]
  have : 0 ≤ (2 * (N : ℝ) + 1) ^ 2 := by positivity
  nlinarith

/-- **Bourgain's bound, polynomial form.** `r₃(N)² · log N ≤ 9 · 2³⁵ N² · log log N` for
`N ≥ 1024`. -/
theorem rothNumberNat_sq_mul_log_le (N : ℕ) (hN : 1024 ≤ N) :
    (rothNumberNat N : ℝ) ^ 2 * Real.log N ≤ 9 * 2 ^ 35 * N ^ 2 * Real.log (Real.log N) := by
  have hNR : (1024 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 := exp_one_le_log hN
  have hX := exp_two_le_log hN
  have hlN : 0 < Real.log N := lt_of_lt_of_le (Real.exp_pos 1) h1
  have hlM : Real.log N ≤ Real.log (2 * N + 1) := Real.log_le_log (by linarith) (by linarith)
  have hanti : Real.log (Real.log (2 * N + 1)) / Real.log (2 * N + 1) ≤
      Real.log (Real.log N) / Real.log N :=
    Real.log_div_self_antitoneOn (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr (h1.trans hlM)) hlM
  have hX0 : 0 < Real.log (2 * N + 1) := hlN.trans_le hlM
  have aux := rothNumberNat_sq_mul_log_le_aux N hN
  have h2 : (rothNumberNat N : ℝ) ^ 2 ≤
      2 ^ 35 * (2 * N + 1) ^ 2 * (Real.log (Real.log (2 * N + 1)) / Real.log (2 * N + 1)) := by
    rw [mul_div_assoc', le_div_iff₀ hX0]; linarith
  have hll : 0 ≤ Real.log (Real.log N) / Real.log N := by
    have : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by
      have := Real.add_one_le_exp 1; linarith)
    positivity
  have h3 : (2 * (N : ℝ) + 1) ^ 2 ≤ 9 * N ^ 2 := by nlinarith
  have h4 : (rothNumberNat N : ℝ) ^ 2 ≤
      9 * 2 ^ 35 * N ^ 2 * (Real.log (Real.log N) / Real.log N) :=
    calc (rothNumberNat N : ℝ) ^ 2 ≤
        2 ^ 35 * (2 * N + 1) ^ 2 * (Real.log (Real.log (2 * N + 1)) / Real.log (2 * N + 1)) := h2
      _ ≤ 2 ^ 35 * (9 * N ^ 2) * (Real.log (Real.log N) / Real.log N) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) hanti
            (div_nonneg (Real.log_nonneg (by
              have : (1 : ℝ) ≤ Real.log (2 * N + 1) := by
                have := Real.add_one_le_exp 2; linarith
              exact this)) hX0.le) (by positivity)
      _ = 9 * 2 ^ 35 * N ^ 2 * (Real.log (Real.log N) / Real.log N) := by ring
  rw [mul_div_assoc', le_div_iff₀ hlN] at h4
  linarith

/-- **`r₃(N) ≤ 556092 N √(log log N / log N)`** for `N ≥ 1024`. -/
theorem rothNumberNat_le_sqrt (N : ℕ) (hN : 1024 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 556092 * N * Real.sqrt (Real.log (Real.log N) / Real.log N) := by
  have h1 := exp_one_le_log hN
  have hlN : 0 < Real.log N := lt_of_lt_of_le (Real.exp_pos 1) h1
  have hll : 0 ≤ Real.log (Real.log N) / Real.log N := by
    have : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by
      have := Real.add_one_le_exp 1; linarith)
    positivity
  have key := rothNumberNat_sq_mul_log_le N hN
  have h2 : (rothNumberNat N : ℝ) ^ 2 ≤
      9 * 2 ^ 35 * N ^ 2 * (Real.log (Real.log N) / Real.log N) := by
    rw [mul_div_assoc', le_div_iff₀ hlN]; linarith
  have h3 : (rothNumberNat N : ℝ) ^ 2 ≤
      (556092 * N * Real.sqrt (Real.log (Real.log N) / Real.log N)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hll]
    have : (0 : ℝ) ≤ N ^ 2 * (Real.log (Real.log N) / Real.log N) := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp h3

end Erdos142Lean.Bourgain
