/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.PrimeField.ExpP

/-!
# Kelley–Meka over `𝔽_pⁿ` and over finite fields of odd characteristic

Corollaries of `Erdos142Lean.KelleyMeka.km_card_lt_pow_5_oddExp` for vector spaces.

* Over `ZMod p`, `p ≥ 3` odd (prime or not): a 3AP-free `A ⊆ V` of density `≥ 2^(-ℓ)` forces
  `|V| < p ^ (5·10¹⁹ (ℓ+1)⁵)`.
* Over a finite field `K` with `ringChar K ≠ 2`: the same with `p = ringChar K`, and
  `dim_K V < 5·10¹⁹ (ℓ+1)⁵`.
* Density form: if `5·10¹⁹ (ℓ+1)⁵ ≤ dim V` then every 3AP-free `A ⊆ V` has `|A| < 2^(-ℓ) |V|`,
  i.e. `|A| ≤ exp(-c n^(1/5)) |V|` with `n = dim V`.

This is the shape of R. Raghavan, arXiv:2603.27045, Theorem 1.5 (`q ≥ 3` prime, `N = qⁿ`,
`|A| ≤ exp(-Ω(log(N)^(1/5))) N`), with the dimension `n = log N / log q` in place of `log N`.
Much stronger bounds over `𝔽_qⁿ` are known from the polynomial method (Ellenberg–Gijswijt).
-/

namespace Erdos142Lean.PrimeField

open Module Erdos142Lean.KelleyMeka

/-- In a `ZMod p`-module, `p • x = 0`. -/
lemma nsmul_char_eq_zero_zmod {p : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (x : V) : p • x = 0 := by
  have h : ((p : ℕ) : ZMod p) • x = 0 := by rw [ZMod.natCast_self, zero_smul]
  rwa [Nat.cast_smul_eq_nsmul] at h

/-- **Kelley–Meka over `ZMod p`-vector spaces, `p ≥ 3` odd.** -/
theorem card_lt_pow_zmod (p : ℕ) (hp : Odd p) (hp3 : 3 ≤ p) (V : Type*) [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] (ℓ : ℕ) (A : Finset V) (hA : ThreeAPFree (A : Set V))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card V ≤ A.card) :
    Fintype.card V < p ^ (5 * 10 ^ 19 * (ℓ + 1) ^ 5) :=
  km_card_lt_pow_5_oddExp ℓ hp hp3 nsmul_char_eq_zero_zmod A hA hdens

/-- The ZMod 3 case: `|V| < 3 ^ (5·10¹⁹ (ℓ+1)⁵)` (compare `kelley_meka_zmod3_5`). -/
theorem card_lt_pow_zmod3 (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
    (ℓ : ℕ) (A : Finset V) (hA : ThreeAPFree (A : Set V))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card V ≤ A.card) :
    Fintype.card V < 3 ^ (5 * 10 ^ 19 * (ℓ + 1) ^ 5) :=
  card_lt_pow_zmod 3 (by decide) le_rfl V ℓ A hA hdens

section Field

variable {K : Type*} [Field K] [Finite K] {V : Type*} [AddCommGroup V] [Module K V]

omit [Finite K] in
/-- In a vector space over `K`, `(ringChar K) • x = 0`. -/
lemma nsmul_ringChar_eq_zero (x : V) : ringChar K • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul K, ringChar.Nat.cast_ringChar, zero_smul]

lemma ringChar_prime : (ringChar K).Prime := by
  have := ringChar.charP K
  exact CharP.char_is_prime K (ringChar K)

lemma ringChar_le_card : ringChar K ≤ Nat.card K := by
  have := ringChar.charP K
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  rw [hn]
  exact Nat.le_self_pow (PNat.ne_zero n) _

variable [Fintype V]

/-- **Kelley–Meka over a finite field of odd characteristic `p`, power form.** If
`A ⊆ V` is 3AP-free with `2^(-ℓ) |V| ≤ |A|`, then `|V| < p ^ (5·10¹⁹ (ℓ+1)⁵)`. -/
theorem card_lt_pow_ringChar (hK : ringChar K ≠ 2) (ℓ : ℕ) (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card V ≤ A.card) :
    Fintype.card V < ringChar K ^ (5 * 10 ^ 19 * (ℓ + 1) ^ 5) := by
  have hp := ringChar_prime (K := K)
  have h3 : 3 ≤ ringChar K := by have := hp.two_le; omega
  exact km_card_lt_pow_5_oddExp ℓ (hp.odd_of_ne_two hK) h3 (nsmul_ringChar_eq_zero (K := K))
    A hA hdens

/-- **Kelley–Meka over a finite field of odd characteristic, dimension form.** If `A ⊆ V` is
3AP-free with `2^(-ℓ) |V| ≤ |A|`, then `dim_K V < 5·10¹⁹ (ℓ+1)⁵`. -/
theorem finrank_lt_of_threeAPFree (hK : ringChar K ≠ 2) (ℓ : ℕ) (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card V ≤ A.card) :
    finrank K V < 5 * 10 ^ 19 * (ℓ + 1) ^ 5 := by
  have h := card_lt_pow_ringChar hK ℓ A hA hdens
  have hp := ringChar_prime (K := K)
  have := Fintype.ofFinite K
  rw [card_eq_pow_finrank (K := K)] at h
  have hc : ringChar K ≤ Fintype.card K := Nat.card_eq_fintype_card (α := K) ▸ ringChar_le_card
  have h' : ringChar K ^ finrank K V < ringChar K ^ (5 * 10 ^ 19 * (ℓ + 1) ^ 5) :=
    (Nat.pow_le_pow_left hc _).trans_lt h
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 h'

/-- **Density form over a finite field of odd characteristic.** If `5·10¹⁹ (ℓ+1)⁵ ≤ dim_K V`,
every 3AP-free `A ⊆ V` has `|A| < 2^(-ℓ) |V|`. -/
theorem card_lt_of_le_finrank (hK : ringChar K ≠ 2) (ℓ : ℕ)
    (hn : 5 * 10 ^ 19 * (ℓ + 1) ^ 5 ≤ finrank K V) (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) :
    (A.card : ℝ) < (1 / 2 : ℝ) ^ ℓ * Fintype.card V := by
  by_contra h
  exact (finrank_lt_of_threeAPFree hK ℓ A hA (not_lt.1 h)).not_ge hn

end Field

/-- **Kelley–Meka over `𝔽_pⁿ`, `p` an odd prime, dimension form**: a 3AP-free subset of
`Fin n → ZMod p` of density `≥ 2^(-ℓ)` forces `n < 5·10¹⁹ (ℓ+1)⁵`. -/
theorem dim_lt_of_threeAPFree_zmod (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n ℓ : ℕ)
    (A : Finset (Fin n → ZMod p)) (hA : ThreeAPFree (A : Set (Fin n → ZMod p)))
    (hdens : (1 / 2 : ℝ) ^ ℓ * (p : ℝ) ^ n ≤ A.card) :
    n < 5 * 10 ^ 19 * (ℓ + 1) ^ 5 := by
  have hK : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have h := finrank_lt_of_threeAPFree hK ℓ A hA (by simpa using hdens)
  simpa using h

end Erdos142Lean.PrimeField
