/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.GroupBound

/-!
# The Kelley–Meka bound in quasipolynomial form

With `u = ℓ + 1`, the parameters of `km_group_bound` satisfy `Q ≤ 1180u²`, `kk ≤ 5902u²`,
`n ≤ 10¹⁸u⁶b`, `M ≤ 10²²u⁸b` with `b = 25 + 2 log₂ u` (so `M² ≤ 10⁴⁷u¹⁷`), `D ≤ 2001uM`,
`J, J₀ ≤ e^(2M)` and `λ ≥ e^(-17M)`. Since the iteration has `K = 2000u` steps,
`log |G| ≲ D·K·M ≲ u²M² ≲ u¹⁹`, giving `km_card_lt_exp_19`: an odd-order group with a 3-AP-free
set of density `≥ 2^(-ℓ)` has `|G| < exp((4096(ℓ + 1))^19)`.
-/

namespace Erdos142Lean.KelleyMeka
open Real

/-- `400^Q ≤ e^(7Q)`. -/
lemma four_hundred_pow_le (Q : ℕ) : (400 : ℝ) ^ Q ≤ exp (7 * Q) := by
  have : (400 : ℝ) ≤ exp 7 := by
    have h1 := exp_one_gt_d9
    have h2 : exp 7 = exp 1 ^ 7 := by rw [← exp_nat_mul]; norm_num
    rw [h2]
    calc (400 : ℝ) ≤ 2.7 ^ 7 := by norm_num
      _ ≤ exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
  calc (400 : ℝ) ^ Q ≤ exp 7 ^ Q := pow_le_pow_left₀ (by norm_num) this Q
    _ = exp (7 * Q) := by rw [← exp_nat_mul]; ring_nf

lemma two_pow_le_exp (ℓ : ℕ) : (2 : ℝ) ^ ℓ ≤ exp ℓ := by
  rw [← exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) ℓ

lemma le_exp_of_le_two_pow {c : ℝ} (n : ℕ) (hc : c ≤ 2 ^ n) : c ≤ exp n :=
  hc.trans (two_pow_le_exp n)

lemma J0_aux {D M A : ℝ} (Q : ℕ) (hD1 : 1 ≤ D) (hM : 0 ≤ M) (hDT : D ≤ exp A) :
    ((⌈9 * D / (exp (-(M / 2)) * (1 / 400 : ℝ) ^ Q / 8)⌉₊ + 1 : ℕ) : ℝ) ≤
      exp (7 + A + M / 2 + 7 * Q) := by
  have hk : 0 < exp (-(M / 2)) * (1 / 400 : ℝ) ^ Q / 8 := by positivity
  have hX : 9 * D / (exp (-(M / 2)) * (1 / 400 : ℝ) ^ Q / 8) =
      72 * (D * exp (M / 2) * 400 ^ Q) := by
    rw [div_eq_iff hk.ne']
    have h1 : exp (M / 2) * exp (-(M / 2)) = 1 := by rw [← exp_add]; simp
    have h3 : (400 : ℝ) ^ Q * (1 / 400) ^ Q = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-9 * D * ((400 : ℝ) ^ Q * (1 / 400) ^ Q)) * h1 + (-9 * D) * h3
  have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 9 * D /
    (exp (-(M / 2)) * (1 / 400 : ℝ) ^ Q / 8))
  rw [hX] at hceil
  have hE : (1 : ℝ) ≤ exp (M / 2) := one_le_exp (by positivity)
  have h4 : (1 : ℝ) ≤ 400 ^ Q := one_le_pow₀ (by norm_num)
  have hP : 1 ≤ D * exp (M / 2) * 400 ^ Q :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD1 hE) h4
  have h74 : (74 : ℝ) ≤ exp 7 := le_exp_of_le_two_pow 7 (by norm_num)
  have hQ := four_hundred_pow_le Q
  rw [hX]
  push_cast
  calc (⌈72 * (D * exp (M / 2) * 400 ^ Q)⌉₊ : ℝ) + 1 ≤ 74 * (D * exp (M / 2) * 400 ^ Q) := by
        linarith
    _ ≤ exp 7 * (exp A * exp (M / 2) * exp (7 * Q)) := by gcongr
    _ = exp (7 + A + M / 2 + 7 * Q) := by simp only [← exp_add]; ring_nf

lemma kmR_ge_exp (ℓ : ℕ) : exp (-(7 * (kmQ ℓ : ℝ) + 4 * kmM ℓ)) ≤ kmR ℓ := by
  have hM : (0 : ℝ) < kmM ℓ := by exact_mod_cast kmM_pos ℓ
  have hQ := four_hundred_pow_le (kmQ ℓ)
  have h4M : 4 * (kmM ℓ : ℝ) ≤ exp (4 * kmM ℓ) := by linarith [add_one_le_exp (4 * (kmM ℓ : ℝ))]
  unfold kmR
  rw [le_div_iff₀ (by positivity), one_div_pow, neg_add, exp_add]
  have e1 : exp (-(7 * (kmQ ℓ : ℝ))) * (400 : ℝ) ^ kmQ ℓ ≤ 1 := by
    calc exp (-(7 * (kmQ ℓ : ℝ))) * (400 : ℝ) ^ kmQ ℓ ≤
        exp (-(7 * (kmQ ℓ : ℝ))) * exp (7 * kmQ ℓ) := by gcongr
      _ = 1 := by rw [← exp_add]; simp
  have e2 : exp (-(4 * (kmM ℓ : ℝ))) * (4 * kmM ℓ) ≤ 1 := by
    calc exp (-(4 * (kmM ℓ : ℝ))) * (4 * kmM ℓ) ≤
        exp (-(4 * (kmM ℓ : ℝ))) * exp (4 * kmM ℓ) := by gcongr
      _ = 1 := by rw [← exp_add]; simp
  rw [le_div_iff₀ (by positivity)]
  calc exp (-(7 * (kmQ ℓ : ℝ))) * exp (-(4 * (kmM ℓ : ℝ))) * (4 * kmM ℓ) * 400 ^ kmQ ℓ =
      (exp (-(7 * (kmQ ℓ : ℝ))) * 400 ^ kmQ ℓ) *
        (exp (-(4 * (kmM ℓ : ℝ))) * (4 * kmM ℓ)) := by ring
    _ ≤ 1 * 1 := mul_le_mul e1 e2 (by positivity) (by norm_num)
    _ = 1 := by norm_num

/-- `u = ℓ + 1 ≥ 1`. -/
lemma one_le_u (ℓ : ℕ) : (1 : ℝ) ≤ ℓ + 1 := by
  have := (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ); linarith

/-- `D ≥ 1`. -/
lemma kmD_pos (ℓ : ℕ) : 1 ≤ kmD ℓ := by
  unfold kmD; exact Nat.mul_pos (Nat.succ_pos _) (kmM_pos ℓ)

/-- `p = 25(16u + 31)`. -/
lemma kmP_cast (ℓ : ℕ) : (kmP ℓ : ℝ) = 25 * (16 * ((ℓ : ℝ) + 1) + 31) := by
  unfold kmP kmK; push_cast; ring

/-- `Q = up + 5`. -/
lemma kmQ_cast (ℓ : ℕ) : (kmQ ℓ : ℝ) = ((ℓ : ℝ) + 1) * kmP ℓ + 5 := by
  unfold kmQ; push_cast; ring

/-- `Q ≤ 1180u²`. -/
lemma kmQ_le_u (ℓ : ℕ) : (kmQ ℓ : ℝ) ≤ 1180 * ((ℓ : ℝ) + 1) ^ 2 := by
  have hu := one_le_u ℓ
  rw [kmQ_cast, kmP_cast]; nlinarith

/-- `Q ≥ 1175u`. -/
lemma kmQ_ge_u (ℓ : ℕ) : 1175 * ((ℓ : ℝ) + 1) ≤ kmQ ℓ := by
  have hu := one_le_u ℓ
  rw [kmQ_cast, kmP_cast]; nlinarith

/-- `kk ≤ 5902u²`. -/
lemma kmKK_le_u (ℓ : ℕ) : (kmKK ℓ : ℝ) ≤ 5902 * ((ℓ : ℝ) + 1) ^ 2 := by
  have hu : (1 : ℝ) ≤ (ℓ + 1) ^ 2 := one_le_pow₀ (one_le_u ℓ)
  have := kmQ_le_u ℓ
  unfold kmKK; push_cast; linarith

/-- `25 ≤ b`. -/
lemma kmB_ge (ℓ : ℕ) : (25 : ℝ) ≤ kmB ℓ := by
  exact_mod_cast (show 25 ≤ kmB ℓ by unfold kmB; omega)

/-- The number of Croot–Sisask samples: `n ≤ 2·10¹⁷u⁶`. -/
lemma kmN_le_u6 (ℓ : ℕ) : (kmN ℓ : ℝ) ≤ 2 * 10 ^ 17 * ((ℓ : ℝ) + 1) ^ 6 := by
  set v : ℝ := ((ℓ : ℝ) + 1) ^ 2 with hv
  have hv1 : 1 ≤ v := one_le_pow₀ (one_le_u ℓ)
  have hk := kmKK_le_u ℓ
  have hq := kmQ_le_u ℓ
  rw [← hv] at hk hq
  have e : ((ℓ : ℝ) + 1) ^ 6 = v ^ 3 := by rw [hv, ← pow_mul]
  rw [e]
  have hk0 : (0 : ℝ) ≤ kmKK ℓ := Nat.cast_nonneg _
  have h1 : (1600 * (kmKK ℓ : ℝ)) ^ 2 ≤ (1600 * 5902 * v) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have h3 := mul_le_mul h1 hq (Nat.cast_nonneg _) (by positivity)
  have e2 : (1600 * 5902 * v) ^ 2 * (1180 * v) = (1600 * 5902) ^ 2 * 1180 * v ^ 3 := by ring
  have hv3 : (0 : ℝ) ≤ v ^ 3 := by positivity
  unfold kmN; push_cast
  nlinarith

/-- The number of Croot–Sisask samples: `n ≤ 10¹⁸u⁶b` (a weaker form of `kmN_le_u6`). -/
lemma kmN_le_u (ℓ : ℕ) : (kmN ℓ : ℝ) ≤ 10 ^ 18 * ((ℓ : ℝ) + 1) ^ 6 * kmB ℓ := by
  have h := kmN_le_u6 ℓ
  have hb := kmB_ge ℓ
  have hu6 : (0 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 6 := by positivity
  nlinarith

/-- `n ≥ 10⁷`. -/
lemma kmN_ge (ℓ : ℕ) : (10 ^ 7 : ℝ) ≤ kmN ℓ := by
  have hk : (1 : ℝ) ≤ kmKK ℓ := by exact_mod_cast kmKK_pos ℓ
  have hq := kmQ_ge_u ℓ
  have hu := one_le_u ℓ
  have h1 : (1600 : ℝ) ^ 2 ≤ (1600 * kmKK ℓ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  unfold kmN; push_cast; nlinarith

/-- `M = 8(3 + nQ)`. -/
lemma kmM_cast (ℓ : ℕ) : (kmM ℓ : ℝ) = 8 * (3 + kmN ℓ * kmQ ℓ) := by
  unfold kmM; push_cast; ring

/-- The rank growth per step: `M ≤ 10²²u⁸b`. -/
lemma kmM_le_u (ℓ : ℕ) : (kmM ℓ : ℝ) ≤ 10 ^ 22 * ((ℓ : ℝ) + 1) ^ 8 * kmB ℓ := by
  have hu := one_le_u ℓ
  have hn := kmN_le_u ℓ
  have hq := kmQ_le_u ℓ
  have hb := kmB_ge ℓ
  have h := mul_le_mul hn hq (Nat.cast_nonneg _) (by positivity)
  have e : (10 ^ 18 * ((ℓ : ℝ) + 1) ^ 6 * kmB ℓ) * (1180 * ((ℓ : ℝ) + 1) ^ 2) =
      1180 * 10 ^ 18 * (((ℓ : ℝ) + 1) ^ 8 * kmB ℓ) := by ring
  have h8 : (25 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 8 * kmB ℓ := by nlinarith [one_le_pow₀ hu (n := 8)]
  rw [kmM_cast]; nlinarith

/-- `M² ≤ 10⁴⁷u¹⁷`, using `b² ≤ 625u`. -/
lemma kmM_sq_le_u (ℓ : ℕ) : (kmM ℓ : ℝ) ^ 2 ≤ 10 ^ 47 * ((ℓ : ℝ) + 1) ^ 17 := by
  have hu := one_le_u ℓ
  have hM := pow_le_pow_left₀ (Nat.cast_nonneg _) (kmM_le_u ℓ) 2
  have hb : (kmB ℓ : ℝ) ^ 2 ≤ 625 * ((ℓ : ℝ) + 1) := by exact_mod_cast kmB_sq_le ℓ
  have hu16 : (0 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 16 := by positivity
  have h := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ 10 ^ 44 * ((ℓ : ℝ) + 1) ^ 16 by positivity)
  have e : (10 ^ 22 * ((ℓ : ℝ) + 1) ^ 8 * kmB ℓ) ^ 2 =
      10 ^ 44 * ((ℓ : ℝ) + 1) ^ 16 * (kmB ℓ : ℝ) ^ 2 := by ring
  have e2 : 10 ^ 44 * ((ℓ : ℝ) + 1) ^ 16 * (625 * ((ℓ : ℝ) + 1)) =
      625 * 10 ^ 44 * ((ℓ : ℝ) + 1) ^ 17 := by ring
  have h17 : (0 : ℝ) ≤ ((ℓ : ℝ) + 1) ^ 17 := by positivity
  nlinarith

/-- `M ≥ 8·10⁷Q`. -/
lemma kmM_ge_Q (ℓ : ℕ) : 8 * 10 ^ 7 * (kmQ ℓ : ℝ) ≤ kmM ℓ := by
  have := mul_le_mul_of_nonneg_right (kmN_ge ℓ) (Nat.cast_nonneg (kmQ ℓ))
  rw [kmM_cast]; nlinarith

/-- `M ≥ 4·10¹⁰u`. -/
lemma kmM_ge_u (ℓ : ℕ) : 4 * 10 ^ 10 * ((ℓ : ℝ) + 1) ≤ kmM ℓ := by
  have := kmM_ge_Q ℓ; have := kmQ_ge_u ℓ; nlinarith

/-- `kk ≤ M`. -/
lemma kmKK_le_M (ℓ : ℕ) : (kmKK ℓ : ℝ) ≤ kmM ℓ := by
  have h := kmM_ge_Q ℓ
  have hq : (1 : ℝ) ≤ kmQ ℓ := by exact_mod_cast kmQ_pos ℓ
  unfold kmKK; push_cast; nlinarith

/-- The rank budget: `D ≤ 2001uM`. -/
lemma kmD_le_u (ℓ : ℕ) : (kmD ℓ : ℝ) ≤ 2001 * ((ℓ : ℝ) + 1) * kmM ℓ := by
  have hu := one_le_u ℓ
  have hM : (0 : ℝ) ≤ kmM ℓ := Nat.cast_nonneg _
  unfold kmD kmIt; push_cast; nlinarith

/-- `x² ≤ 2eˣ` for `x ≥ 0`. -/
lemma sq_le_two_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ 2 * exp x := by
  have := quadratic_le_exp_of_nonneg hx; nlinarith

/-- `D ≤ e^(12 + M)`. -/
lemma kmD_le_exp (ℓ : ℕ) : (kmD ℓ : ℝ) ≤ exp (12 + kmM ℓ) := by
  have hu := one_le_u ℓ
  have hM := kmM_ge_u ℓ
  have hD := kmD_le_u ℓ
  have hsq := sq_le_two_exp (Nat.cast_nonneg (kmM ℓ) : (0 : ℝ) ≤ kmM ℓ)
  have h9 : (4002 : ℝ) ≤ exp 12 := le_exp_of_le_two_pow 12 (by norm_num)
  have h1 : (kmD ℓ : ℝ) ≤ 2001 * (kmM ℓ : ℝ) ^ 2 := by nlinarith
  rw [exp_add]; nlinarith [exp_pos (kmM ℓ : ℝ)]

/-- `x ≤ eˣ`. -/
lemma le_exp_self {x : ℝ} : x ≤ exp x := by linarith [add_one_le_exp x]

/-- `J ≤ e^(2M)`. -/
lemma kmJ_le_exp (ℓ : ℕ) : (kmJ ℓ : ℝ) ≤ exp (2 * kmM ℓ) := by
  have hu := one_le_u ℓ
  have hM := kmM_ge_u ℓ
  have hD := kmD_le_u ℓ
  have hsq := sq_le_two_exp (Nat.cast_nonneg (kmM ℓ) : (0 : ℝ) ≤ kmM ℓ)
  have h2 : (2 : ℝ) ^ ℓ ≤ exp ℓ := two_pow_le_exp ℓ
  have hc : (36001 * 2001 * 2 : ℝ) ≤ exp 28 := le_exp_of_le_two_pow 28 (by norm_num)
  have hD1 : (1 : ℝ) ≤ kmD ℓ := by exact_mod_cast kmD_pos ℓ
  have hJ : (kmJ ℓ : ℝ) ≤ 36001 * kmD ℓ * 2 ^ ℓ := by
    unfold kmJ; push_cast; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := ℓ)]
  have h1 : (kmD ℓ : ℝ) ≤ 2001 * (kmM ℓ : ℝ) ^ 2 := by nlinarith
  calc (kmJ ℓ : ℝ) ≤ 36001 * (2001 * 2 * exp (kmM ℓ)) * exp ℓ := by
        refine hJ.trans (mul_le_mul (by nlinarith) h2 (by positivity) (by positivity))
    _ = (36001 * 2001 * 2) * exp (kmM ℓ) * exp ℓ := by ring
    _ ≤ exp 28 * exp (kmM ℓ) * exp ℓ := by gcongr
    _ = exp (28 + kmM ℓ + ℓ) := by simp only [exp_add]
    _ ≤ exp (2 * kmM ℓ) := exp_le_exp.2 (by linarith)

/-- `J₀ ≤ e^(2M)`. -/
lemma kmJ0_le_exp (ℓ : ℕ) : (kmJ0 ℓ : ℝ) ≤ exp (2 * kmM ℓ) := by
  have hD1 : (1 : ℝ) ≤ kmD ℓ := by exact_mod_cast kmD_pos ℓ
  have := J0_aux (kmQ ℓ) hD1 (Nat.cast_nonneg (kmM ℓ)) (kmD_le_exp ℓ)
  have hM := kmM_ge_Q ℓ
  have hM' := kmM_ge_u ℓ
  have hu := one_le_u ℓ
  unfold kmJ0 kmKappa0 kmEta
  exact this.trans (exp_le_exp.2 (by linarith))

/-- The radius ratio of one step: `λ ≥ e^(-17M)`. -/
lemma kmLam_ge_exp (ℓ : ℕ) : exp (-(17 * (kmM ℓ : ℝ))) ≤ kmLam ℓ (kmJ ℓ) (kmJ0 ℓ) := by
  have hJ := kmJ_le_exp ℓ
  have hJ0 := kmJ0_le_exp ℓ
  have hkk : (kmKK ℓ : ℝ) ≤ exp (kmM ℓ) := (kmKK_le_M ℓ).trans le_exp_self
  have h16 : (65536 : ℝ) ≤ exp 16 := le_exp_of_le_two_pow 16 (by norm_num)
  have hJ4 : (kmJ ℓ : ℝ) ^ 4 ≤ exp (2 * kmM ℓ) ^ 4 := pow_le_pow_left₀ (by positivity) hJ 4
  have hR := kmR_ge_exp ℓ
  have hM := kmM_ge_Q ℓ
  have hM' := kmM_ge_u ℓ
  have hu := one_le_u ℓ
  have hden : 65536 * (kmJ ℓ : ℝ) ^ 4 * kmKK ℓ * kmJ0 ℓ ≤
      exp 16 * exp (2 * kmM ℓ) ^ 4 * exp (kmM ℓ) * exp (2 * kmM ℓ) := by gcongr
  have hden0 : (0 : ℝ) < 65536 * (kmJ ℓ : ℝ) ^ 4 * kmKK ℓ * kmJ0 ℓ := by
    have h1 : (0 : ℝ) < kmJ ℓ := by exact_mod_cast (show 0 < kmJ ℓ by unfold kmJ; omega)
    have h2 : (0 : ℝ) < kmKK ℓ := by exact_mod_cast kmKK_pos ℓ
    have h3 : (0 : ℝ) < kmJ0 ℓ := by exact_mod_cast (show 0 < kmJ0 ℓ by unfold kmJ0; omega)
    positivity
  unfold kmLam
  rw [le_div_iff₀ hden0]
  refine le_trans (mul_le_mul_of_nonneg_left hden (by positivity)) (le_trans ?_ hR)
  rw [← exp_nat_mul]
  simp only [← exp_add]
  exact exp_le_exp.2 (by push_cast; linarith)

/-- **Kelley–Meka, quasipolynomial form.** If `G` has odd order and contains a 3-AP-free set
of density at least `2^(-ℓ)`, then `|G| < exp((4096(ℓ + 1))^19)`. -/
theorem km_card_lt_exp_19 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp ((4096 * ((ℓ : ℝ) + 1)) ^ 19) := by
  have hG := km_group_bound ℓ hinj A hA hdens
  have hlam := kmLam_ge_exp ℓ
  have hJ := kmJ_le_exp ℓ
  have hD := kmD_le_u ℓ
  have hMu := kmM_sq_le_u ℓ
  have hM := kmM_ge_u ℓ
  have hu := one_le_u ℓ
  have hJ0 : (0 : ℝ) < kmJ ℓ := by exact_mod_cast (show 0 < kmJ ℓ by unfold kmJ; omega)
  set lam := kmLam ℓ (kmJ ℓ) (kmJ0 ℓ)
  set J : ℝ := (kmJ ℓ : ℝ)
  set M : ℝ := (kmM ℓ : ℝ)
  set u : ℝ := (ℓ : ℝ) + 1 with hudef
  have hK : ((kmIt ℓ : ℕ) : ℝ) = 2000 * u := by unfold kmIt; push_cast; ring
  set K := kmIt ℓ
  -- the numerator
  have hnum : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ exp (4 * u) := by
    have e : 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 = 2 ^ (2 * ℓ + 4) := by
      rw [div_eq_iff (by positivity), ← pow_mul, pow_add, show 2 * ℓ = ℓ * 2 by ring,
        mul_right_comm, ← mul_pow]
      norm_num
    rw [e]
    refine (two_pow_le_exp _).trans (exp_le_exp.2 ?_)
    push_cast; linarith
  -- the base
  have hbase : exp (-(20 * M * K)) ≤ lam ^ K / (4 * J) / 11 := by
    have h44 : (44 : ℝ) ≤ exp 6 := le_exp_of_le_two_pow 6 (by norm_num)
    have hlK : exp (-(17 * M)) ^ K ≤ lam ^ K := pow_le_pow_left₀ (by positivity) hlam K
    rw [← exp_nat_mul] at hlK
    rw [div_div, le_div_iff₀ (by positivity)]
    have hJ44 : 4 * J * 11 ≤ exp 6 * exp (2 * M) := by
      have := mul_le_mul h44 hJ (by positivity) (by positivity); linarith
    calc exp (-(20 * M * K)) * (4 * J * 11) ≤ exp (-(20 * M * K)) * (exp 6 * exp (2 * M)) :=
          mul_le_mul_of_nonneg_left hJ44 (by positivity)
      _ = exp (-(20 * M * K) + 6 + 2 * M) := by simp only [exp_add]; ring
      _ ≤ exp (K * -(17 * M)) := by
          refine exp_le_exp.2 ?_
          rw [hK]; nlinarith
      _ ≤ lam ^ K := hlK
  have hpow : exp (-(20 * M * K)) ^ (2 * kmD ℓ) ≤ (lam ^ K / (4 * J) / 11) ^ (2 * kmD ℓ) :=
    pow_le_pow_left₀ (by positivity) hbase _
  rw [← exp_nat_mul] at hpow
  calc (Fintype.card G : ℝ) < 16 / ((1 / 2 : ℝ) ^ ℓ) ^ 2 /
        (lam ^ K / (4 * J) / 11) ^ (2 * kmD ℓ) := hG
    _ ≤ exp (4 * u) / exp (((2 * kmD ℓ : ℕ) : ℝ) * -(20 * M * K)) := by gcongr
    _ = exp (4 * u + 40 * (kmD ℓ : ℝ) * M * K) := by
        rw [← exp_sub]; congr 1; push_cast; ring
    _ ≤ exp ((4096 * u) ^ 19) := by
        refine exp_le_exp.2 ?_
        rw [hK]
        have hM0 : 0 ≤ M := Nat.cast_nonneg _
        have hDM : (kmD ℓ : ℝ) * M * (2000 * u) ≤ 2001 * u * M * M * (2000 * u) := by
          have := mul_le_mul_of_nonneg_right hD hM0; nlinarith
        have hu19 : u ≤ u ^ 19 := le_self_pow₀ hu (by norm_num)
        have e : (4096 * u) ^ 19 = 4096 ^ 19 * u ^ 19 := by ring
        have e2 : 2001 * u * M * M * (2000 * u) = 4002000 * (u ^ 2 * M ^ 2) := by ring
        have h3 : u ^ 2 * M ^ 2 ≤ u ^ 2 * (10 ^ 47 * u ^ 17) :=
          mul_le_mul_of_nonneg_left hMu (by positivity)
        have e3 : u ^ 2 * (10 ^ 47 * u ^ 17) = 10 ^ 47 * u ^ 19 := by ring
        nlinarith

/-- **Kelley–Meka, quasipolynomial form** with the intermediate exponent `22` (a corollary of
`km_card_lt_exp_19`). -/
theorem km_card_lt_exp_22 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp ((4096 * ((ℓ : ℝ) + 1)) ^ 22) := by
  refine (km_card_lt_exp_19 ℓ hinj A hA hdens).trans_le (exp_le_exp.2 ?_)
  have : (1 : ℝ) ≤ 4096 * ((ℓ : ℝ) + 1) := by have := one_le_u ℓ; linarith
  exact pow_le_pow_right₀ this (by norm_num)

/-- **Kelley–Meka, quasipolynomial form** with the intermediate exponent `32` (a corollary of
`km_card_lt_exp_22`). -/
theorem km_card_lt_exp_32 {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp (((4096 * (ℓ + 1) : ℕ) : ℝ) ^ 32) := by
  refine (km_card_lt_exp_22 ℓ hinj A hA hdens).trans_le (exp_le_exp.2 ?_)
  push_cast
  have : (1 : ℝ) ≤ 4096 * ((ℓ : ℝ) + 1) := by have := one_le_u ℓ; linarith
  exact pow_le_pow_right₀ this (by norm_num)

/-- **Kelley–Meka, quasipolynomial form** (the earlier, weaker exponent `48`; a corollary of
`km_card_lt_exp_22`). -/
theorem km_card_lt_exp {G : Type*} [AddCommGroup G] [Fintype G] (ℓ : ℕ)
    (hinj : Function.Injective fun x : G => x + x)
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < exp (((4096 * (ℓ + 1) : ℕ) : ℝ) ^ 48) := by
  refine (km_card_lt_exp_22 ℓ hinj A hA hdens).trans_le (exp_le_exp.2 ?_)
  push_cast
  have : (1 : ℝ) ≤ 4096 * ((ℓ : ℝ) + 1) := by have := one_le_u ℓ; linarith
  exact pow_le_pow_right₀ this (by norm_num)

end Erdos142Lean.KelleyMeka
