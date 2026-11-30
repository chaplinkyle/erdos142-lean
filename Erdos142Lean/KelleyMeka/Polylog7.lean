/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Polylog9
import Erdos142Lean.KelleyMeka.GroupBound7

/-!
# The Kelley–Meka bound with iterated sifting: exponent `7`

With iterated sifting (Raghavan, arXiv:2603.27045) the localised step needs only `kk₇ = 12`
smoothing iterations, so the Croot–Sisask sample count is `n = O(Q₇) = O(u²)` and the rank
growth per step is `M₇ = O(n Q₇) = O(u⁴)` (`kmM7_le_u4`) instead of `O(u⁶)`. The widths are
those of `Polylog9` (relative to the density), so `log (1/λ) = O(u)`. With `D = O(u M₇)` and
`K = O(u)`: `log |G| ≲ D · K · log (1/λ) ≲ u · u⁴ · u · u = u⁷`, giving `km_card_lt_exp_7`.
-/

namespace Erdos142Lean.KelleyMeka

open Real

/-- `D₇ = (K + 1) M₇ ≥ 1`. -/
lemma kmD7_pos (ℓ : ℕ) : 1 ≤ kmD7 ℓ := by
  unfold kmD7; exact Nat.mul_pos (Nat.succ_pos _) (kmM7_pos ℓ)

/-- `Q₇ ≤ 1210 u²`. -/
lemma kmQ7_le_nat (ℓ : ℕ) : kmQ7 ℓ ≤ 1210 * (ℓ + 1) ^ 2 := by
  unfold kmQ7 kmQ kmP kmK; nlinarith

/-- `M₇ ≤ 10¹⁶ u⁴`. -/
lemma kmM7_le_nat (ℓ : ℕ) : kmM7 ℓ ≤ 10 ^ 16 * (ℓ + 1) ^ 4 := by
  have hQ := kmQ7_le_nat ℓ
  have hN : kmN7 ℓ ≤ 368640000 * (1210 * (ℓ + 1) ^ 2) := by
    unfold kmN7 kmKK7; omega
  have hNQ : kmN7 ℓ * kmQ7 ℓ ≤ 368640000 * (1210 * (ℓ + 1) ^ 2) * (1210 * (ℓ + 1) ^ 2) :=
    Nat.mul_le_mul hN hQ
  have h1 : 1 ≤ (ℓ + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  unfold kmM7; nlinarith

/-- `M₇ ≤ 10¹⁶ u⁴` (real form). -/
lemma kmM7_le_u4 (ℓ : ℕ) : (kmM7 ℓ : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 4 := by
  exact_mod_cast kmM7_le_nat ℓ

/-- `M₇ ≤ e^(80 + 9u)`. -/
lemma kmM7_le_exp' (ℓ : ℕ) : (kmM7 ℓ : ℝ) ≤ exp (80 + 9 * ((ℓ : ℝ) + 1)) := by
  have hc : (10 : ℝ) ^ 16 ≤ exp 54 := le_exp_of_le_two_pow 54 (by norm_num)
  have hu := one_le_u ℓ
  have hp := pow_le_exp_mul (by linarith : (0 : ℝ) ≤ (ℓ : ℝ) + 1) 4
  calc (kmM7 ℓ : ℝ) ≤ 10 ^ 16 * ((ℓ : ℝ) + 1) ^ 4 := kmM7_le_u4 ℓ
    _ ≤ exp 54 * exp ((4 : ℕ) * ((ℓ : ℝ) + 1)) := mul_le_mul hc hp (by positivity) (by positivity)
    _ = exp (54 + 4 * ((ℓ : ℝ) + 1)) := by rw [← exp_add]; push_cast; ring_nf
    _ ≤ _ := exp_le_exp.2 (by linarith)

/-- `kk₇ ≤ M₇`. -/
lemma kmKK7_le_M7 (ℓ : ℕ) : (kmKK7 ℓ : ℝ) ≤ kmM7 ℓ := by
  have : kmKK7 ℓ ≤ kmM7 ℓ := by unfold kmKK7 kmM7; omega
  exact_mod_cast this

/-- The rank budget: `D₇ ≤ 2001 u M₇`. -/
lemma kmD7_le_u (ℓ : ℕ) : (kmD7 ℓ : ℝ) ≤ 2001 * ((ℓ : ℝ) + 1) * kmM7 ℓ := by
  have hu := one_le_u ℓ
  have hM : (0 : ℝ) ≤ kmM7 ℓ := Nat.cast_nonneg _
  unfold kmD7 kmIt; push_cast; nlinarith

/-- `D₇ ≤ e^(94 + 10u)`. -/
lemma kmD7_le_exp' (ℓ : ℕ) : (kmD7 ℓ : ℝ) ≤ exp (94 + 10 * ((ℓ : ℝ) + 1)) := by
  have hD := kmD7_le_u ℓ
  have hM := kmM7_le_exp' ℓ
  have hu := one_le_u ℓ
  have hu' : (ℓ : ℝ) + 1 ≤ exp ((ℓ : ℝ) + 1) := le_exp_self
  have hc : (2001 : ℝ) ≤ exp 14 := le_exp_of_le_two_pow 14 (by norm_num)
  calc (kmD7 ℓ : ℝ) ≤ 2001 * ((ℓ : ℝ) + 1) * kmM7 ℓ := hD
    _ ≤ exp 14 * exp ((ℓ : ℝ) + 1) * exp (80 + 9 * ((ℓ : ℝ) + 1)) := by gcongr
    _ = exp (94 + 10 * ((ℓ : ℝ) + 1)) := by simp only [← exp_add]; ring_nf

/-- `J₇ ≤ e^(110 + 11u)`. -/
lemma kmJ7_le_exp' (ℓ : ℕ) : (kmJ7 ℓ : ℝ) ≤ exp (110 + 11 * ((ℓ : ℝ) + 1)) := by
  have hD := kmD7_le_exp' ℓ
  have hD1 : (1 : ℝ) ≤ kmD7 ℓ := by exact_mod_cast kmD7_pos ℓ
  have h2 : (2 : ℝ) ^ ℓ ≤ exp ℓ := two_pow_le_exp ℓ
  have hc : (36001 : ℝ) ≤ exp 16 := le_exp_of_le_two_pow 16 (by norm_num)
  have hJ : (kmJ7 ℓ : ℝ) ≤ 36001 * kmD7 ℓ * 2 ^ ℓ := by
    unfold kmJ7; push_cast; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := ℓ)]
  calc (kmJ7 ℓ : ℝ) ≤ 36001 * kmD7 ℓ * 2 ^ ℓ := hJ
    _ ≤ exp 16 * exp (94 + 10 * ((ℓ : ℝ) + 1)) * exp ℓ := by gcongr
    _ = exp (110 + 10 * ((ℓ : ℝ) + 1) + ℓ) := by simp only [← exp_add]; ring_nf
    _ ≤ _ := exp_le_exp.2 (by linarith)

/-- `r = 2^(-(ℓ+1))/(1600 M)`, the Chang radius relative to the density. -/
noncomputable def kmR7 (ℓ : ℕ) : ℝ := (1 / 2 : ℝ) ^ (ℓ + 1) / (1600 * kmM7 ℓ)

lemma kmR7_pos (ℓ : ℕ) : 0 < kmR7 ℓ := by
  have : (0 : ℝ) < kmM7 ℓ := by exact_mod_cast kmM7_pos ℓ
  unfold kmR7; positivity

lemma kmR7_le (ℓ : ℕ) : kmR7 ℓ ≤ 1 := by
  have hM : (1 : ℝ) ≤ kmM7 ℓ := by exact_mod_cast kmM7_pos ℓ
  have : (1 / 2 : ℝ) ^ (ℓ + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold kmR7; rw [div_le_one (by positivity)]; linarith

/-- The relative widths are small: `4κ₂ + M r = 2^(-(ℓ+1))/800 ≤ 2^(-(ℓ+1))/400`. -/
lemma km_width7_le (ℓ : ℕ) :
    4 * kmKappa9 ℓ + kmM7 ℓ * kmR7 ℓ ≤ (1 / 2 : ℝ) ^ (ℓ + 1) / 400 := by
  have hM : (0 : ℝ) < kmM7 ℓ := by exact_mod_cast kmM7_pos ℓ
  have hr : (kmM7 ℓ : ℝ) * kmR7 ℓ = (1 / 2 : ℝ) ^ (ℓ + 1) / 1600 := by
    unfold kmR7; field_simp
  have : (0 : ℝ) ≤ (1 / 2) ^ (ℓ + 1) := by positivity
  rw [hr]; unfold kmKappa9; linarith

/-- `J₂ = ⌈9D/κ₂⌉ + 1` with the relative constant `κ₂ = kmKappa9 ℓ`. -/
noncomputable def kmJ27 (ℓ : ℕ) : ℕ := ⌈9 * (kmD7 ℓ : ℝ) / kmKappa9 ℓ⌉₊ + 1

/-- `J₀ = 4 J₁ M J₂` for the polynomial-width local Chang lemma with relative widths. -/
noncomputable def kmJ0P7 (ℓ : ℕ) : ℕ := 4 * kmJ17 ℓ * kmM7 ℓ * kmJ27 ℓ

lemma kmJ27_spec (ℓ : ℕ) : 9 * (kmD7 ℓ : ℝ) ≤ kmKappa9 ℓ * kmJ27 ℓ := by
  have hk := kmKappa9_pos ℓ
  have h1 := Nat.le_ceil (9 * (kmD7 ℓ : ℝ) / kmKappa9 ℓ)
  rw [div_le_iff₀ hk] at h1
  unfold kmJ27; push_cast; nlinarith

lemma kmJ0P7_pos (ℓ : ℕ) : 0 < kmJ0P7 ℓ := by
  unfold kmJ0P7 kmJ17 kmJ27; have := kmM7_pos ℓ; positivity

/-- **The Kelley–Meka group bound with relative widths.** As `km_group_bound_poly`, with
`λ = kmLamW7 (kmR7 ℓ) ℓ J (kmJ0P7 ℓ)`, where `log (1/λ) = O(u)`. -/
theorem km_group_bound_7 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
      ((kmLamW7 (kmR7 ℓ) ℓ (kmJ7 ℓ) (kmJ0P7 ℓ) ^ kmIt ℓ / (4 * kmJ7 ℓ)) / 11) ^ (2 * kmD7 ℓ) := by
  classical
  exact km_group_bound_of7 ℓ hinj (kmJ0P7_pos ℓ) (changSupply_poly7 ℓ (kmKappa9_le ℓ)
    (kmR7_pos ℓ).le (Nat.succ_pos _) (kmJ17_spec ℓ) (Nat.succ_pos _) (kmJ27_spec ℓ) le_rfl)
    (kmR7_pos ℓ) (kmR7_le ℓ) (by have := kmKappa9_pos ℓ; positivity) (km_width7_le ℓ) A hA hdens

/-- `J₂ ≤ 70400 D 2^u`. -/
lemma kmJ27_le (ℓ : ℕ) : (kmJ27 ℓ : ℝ) ≤ 70400 * kmD7 ℓ * 2 ^ (ℓ + 1) := by
  have hD1 : (1 : ℝ) ≤ kmD7 ℓ := by exact_mod_cast kmD7_pos ℓ
  have hk := kmKappa9_pos ℓ
  have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 9 * (kmD7 ℓ : ℝ) / kmKappa9 ℓ)
  have he : 9 * (kmD7 ℓ : ℝ) / kmKappa9 ℓ = 57600 * kmD7 ℓ * 2 ^ (ℓ + 1) := by
    unfold kmKappa9; rw [div_pow, one_pow]; field_simp; ring
  have h1 : (1 : ℝ) ≤ 2 ^ (ℓ + 1) := one_le_pow₀ (by norm_num)
  have h2 := one_le_mul_of_one_le_of_one_le hD1 h1
  unfold kmJ27; push_cast; rw [he] at hc ⊢; nlinarith

/-- `J₀ = 4 J₁ M J₂ ≤ e^(300 + 30u)`. -/
lemma kmJ0P7_le_exp (ℓ : ℕ) : (kmJ0P7 ℓ : ℝ) ≤ exp (300 + 30 * ((ℓ : ℝ) + 1)) := by
  have hD := kmD7_le_exp' ℓ
  have hM := kmM7_le_exp' ℓ
  have hD1 : (1 : ℝ) ≤ kmD7 ℓ := by exact_mod_cast kmD7_pos ℓ
  have h2 := two_pow_succ_le_exp ℓ
  have hJ1 : (kmJ17 ℓ : ℝ) ≤ 37 * kmD7 ℓ := by unfold kmJ17; push_cast; linarith
  have hJ2 := kmJ27_le ℓ
  have h24 : (4 * 37 * 70400 : ℝ) ≤ exp 24 := le_exp_of_le_two_pow 24 (by norm_num)
  have hJ0 : (kmJ0P7 ℓ : ℝ) ≤ (4 * 37 * 70400) * kmD7 ℓ * kmM7 ℓ * kmD7 ℓ * 2 ^ (ℓ + 1) := by
    unfold kmJ0P7; push_cast
    have hM0 : (0 : ℝ) ≤ kmM7 ℓ := Nat.cast_nonneg _
    calc 4 * (kmJ17 ℓ : ℝ) * kmM7 ℓ * kmJ27 ℓ ≤
        4 * (37 * kmD7 ℓ) * kmM7 ℓ * (70400 * kmD7 ℓ * 2 ^ (ℓ + 1)) := by gcongr
      _ = _ := by ring
  calc (kmJ0P7 ℓ : ℝ) ≤ (4 * 37 * 70400) * kmD7 ℓ * kmM7 ℓ * kmD7 ℓ * 2 ^ (ℓ + 1) := hJ0
    _ ≤ exp 24 * exp (94 + 10 * ((ℓ : ℝ) + 1)) * exp (80 + 9 * ((ℓ : ℝ) + 1)) *
        exp (94 + 10 * ((ℓ : ℝ) + 1)) * exp ((ℓ : ℝ) + 1) := by gcongr
    _ = exp (292 + 30 * ((ℓ : ℝ) + 1)) := by simp only [← exp_add]; ring_nf
    _ ≤ _ := exp_le_exp.2 (by linarith)

/-- `r = 2^(-(ℓ+1))/(1600 M) ≥ e^(-(91 + 10u))`. -/
lemma kmR7_ge_exp (ℓ : ℕ) : exp (-(91 + 10 * ((ℓ : ℝ) + 1))) ≤ kmR7 ℓ := by
  have hM := kmM7_le_exp' ℓ
  have hM0 : (0 : ℝ) < kmM7 ℓ := by exact_mod_cast kmM7_pos ℓ
  have h2 := two_pow_succ_le_exp ℓ
  have h11 : (1600 : ℝ) ≤ exp 11 := le_exp_of_le_two_pow 11 (by norm_num)
  unfold kmR7
  rw [div_pow, one_pow, div_div, le_div_iff₀ (by positivity)]
  calc exp (-(91 + 10 * ((ℓ : ℝ) + 1))) * (2 ^ (ℓ + 1) * (1600 * kmM7 ℓ)) ≤
      exp (-(91 + 10 * ((ℓ : ℝ) + 1))) *
        (exp ((ℓ : ℝ) + 1) * (exp 11 * exp (80 + 9 * ((ℓ : ℝ) + 1)))) := by gcongr
    _ = 1 := by simp only [← exp_add]; rw [exp_eq_one_iff]; ring

/-- The radius ratio of one step with relative widths: `λ ≥ e^(-1100 u)`. -/
lemma kmLam7_ge_exp (ℓ : ℕ) :
    exp (-(1100 * ((ℓ : ℝ) + 1))) ≤ kmLamW7 (kmR7 ℓ) ℓ (kmJ7 ℓ) (kmJ0P7 ℓ) := by
  have hJ := kmJ7_le_exp' ℓ
  have hJ0 := kmJ0P7_le_exp ℓ
  have hkk : (kmKK7 ℓ : ℝ) ≤ exp (80 + 9 * ((ℓ : ℝ) + 1)) := (kmKK7_le_M7 ℓ).trans (kmM7_le_exp' ℓ)
  have h16 : (65536 : ℝ) ≤ exp 16 := le_exp_of_le_two_pow 16 (by norm_num)
  have hJ4 : (kmJ7 ℓ : ℝ) ^ 4 ≤ exp (110 + 11 * ((ℓ : ℝ) + 1)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hJ 4
  have hR := kmR7_ge_exp ℓ
  have hu := one_le_u ℓ
  have hden0 : (0 : ℝ) < 65536 * (kmJ7 ℓ : ℝ) ^ 4 * kmKK7 ℓ * kmJ0P7 ℓ := by
    have h1 : (0 : ℝ) < kmJ7 ℓ := by exact_mod_cast (show 0 < kmJ7 ℓ by unfold kmJ7; omega)
    have h2 : (0 : ℝ) < kmKK7 ℓ := by exact_mod_cast kmKK7_pos ℓ
    have h3 : (0 : ℝ) < kmJ0P7 ℓ := by exact_mod_cast kmJ0P7_pos ℓ
    positivity
  have hden : 65536 * (kmJ7 ℓ : ℝ) ^ 4 * kmKK7 ℓ * kmJ0P7 ℓ ≤
      exp 16 * exp (110 + 11 * ((ℓ : ℝ) + 1)) ^ 4 * exp (80 + 9 * ((ℓ : ℝ) + 1)) *
        exp (300 + 30 * ((ℓ : ℝ) + 1)) := by gcongr
  unfold kmLamW7
  rw [le_div_iff₀ hden0]
  refine le_trans (mul_le_mul_of_nonneg_left hden (by positivity)) (le_trans ?_ hR)
  rw [← exp_nat_mul]
  simp only [← exp_add]
  refine exp_le_exp.2 ?_
  push_cast
  nlinarith

/-- **Kelley–Meka, quasipolynomial form, exponent `9`** (Bloom–Sisask). If `G` has odd order
and contains a 3-AP-free set of density at least `2^(-ℓ)`, then `|G| < exp((8192(ℓ + 1))^7)`. -/
theorem km_card_lt_exp_7 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp ((8192 * ((ℓ : ℝ) + 1)) ^ 7) := by
  classical
  have hG := km_group_bound_7 ℓ hinj A hA hdens
  have hlam := kmLam7_ge_exp ℓ
  have hJ := kmJ7_le_exp' ℓ
  have hD := kmD7_le_u ℓ
  have hM4 := kmM7_le_u4 ℓ
  have hu := one_le_u ℓ
  have hJ0 : (0 : ℝ) < kmJ7 ℓ := by exact_mod_cast (show 0 < kmJ7 ℓ by unfold kmJ7; omega)
  set lam := kmLamW7 (kmR7 ℓ) ℓ (kmJ7 ℓ) (kmJ0P7 ℓ)
  set J : ℝ := (kmJ7 ℓ : ℝ)
  set M : ℝ := (kmM7 ℓ : ℝ)
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  have hK : ((kmIt ℓ : ℕ) : ℝ) = 2000 * u := by unfold kmIt; push_cast; ring
  set K := kmIt ℓ
  have hnum : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ exp (4 * u) := by
    have e : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 = 2 ^ (2 * ℓ + 4) := by
      rw [div_eq_iff (by positivity), ← pow_mul, pow_add, show 2 * ℓ = ℓ * 2 by ring,
        mul_right_comm, ← mul_pow]
      norm_num
    rw [e]
    refine (two_pow_le_exp _).trans (exp_le_exp.2 ?_)
    push_cast; linarith
  have hbase : exp (-(23 * 10 ^ 5 * u ^ 2)) ≤ lam ^ K / (4 * J) / 11 := by
    have h44 : (44 : ℝ) ≤ exp 6 := le_exp_of_le_two_pow 6 (by norm_num)
    have hlK : exp (-(1100 * u)) ^ K ≤ lam ^ K := pow_le_pow_left₀ (by positivity) hlam K
    rw [← exp_nat_mul] at hlK
    rw [div_div, le_div_iff₀ (by positivity)]
    have hJ44 : 4 * J * 11 ≤ exp 6 * exp (110 + 11 * u) := by
      have := mul_le_mul h44 hJ (by positivity) (by positivity); linarith
    calc exp (-(23 * 10 ^ 5 * u ^ 2)) * (4 * J * 11) ≤
        exp (-(23 * 10 ^ 5 * u ^ 2)) * (exp 6 * exp (110 + 11 * u)) :=
          mul_le_mul_of_nonneg_left hJ44 (by positivity)
      _ = exp (-(23 * 10 ^ 5 * u ^ 2) + 6 + (110 + 11 * u)) := by simp only [exp_add]; ring
      _ ≤ exp (K * -(1100 * u)) := by
          refine exp_le_exp.2 ?_
          rw [hK]
          have hu2 : u ≤ u ^ 2 := le_self_pow₀ hu (by norm_num)
          nlinarith
      _ ≤ lam ^ K := hlK
  have hpow : exp (-(23 * 10 ^ 5 * u ^ 2)) ^ (2 * kmD7 ℓ) ≤
      (lam ^ K / (4 * J) / 11) ^ (2 * kmD7 ℓ) := pow_le_pow_left₀ (by positivity) hbase _
  rw [← exp_nat_mul] at hpow
  calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
        (lam ^ K / (4 * J) / 11) ^ (2 * kmD7 ℓ) := hG
    _ ≤ exp (4 * u) / exp (((2 * kmD7 ℓ : ℕ) : ℝ) * -(23 * 10 ^ 5 * u ^ 2)) := by gcongr
    _ = exp (4 * u + 46 * 10 ^ 5 * (kmD7 ℓ : ℝ) * u ^ 2) := by
        rw [← exp_sub]; congr 1; push_cast; ring
    _ ≤ exp ((8192 * u) ^ 7) := by
        refine exp_le_exp.2 ?_
        have hM0 : 0 ≤ M := Nat.cast_nonneg _
        have hDu : (kmD7 ℓ : ℝ) ≤ 2001 * u * (10 ^ 16 * u ^ 4) :=
          hD.trans (mul_le_mul_of_nonneg_left hM4 (by positivity))
        have hu9 : u ≤ u ^ 7 := le_self_pow₀ hu (by norm_num)
        have e : (8192 * u) ^ 7 = 8192 ^ 7 * u ^ 7 := by ring
        have h3 : (kmD7 ℓ : ℝ) * u ^ 2 ≤ 2001 * u * (10 ^ 16 * u ^ 4) * u ^ 2 :=
          mul_le_mul_of_nonneg_right hDu (by positivity)
        have e3 : 2001 * u * (10 ^ 16 * u ^ 4) * u ^ 2 = 2001 * 10 ^ 16 * u ^ 7 := by ring
        nlinarith

end Erdos142Lean.KelleyMeka
