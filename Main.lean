/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.Meshulam
import Erdos142Lean.Roth.Iter
import Erdos142Lean.Bourgain.Sharp
import Erdos142Lean.KelleyMeka.Roth
import Erdos142Lean.KelleyMeka.Roth7
import Erdos142Lean.KelleyMeka.Roth6
import Erdos142Lean.KelleyMeka.ExponentTradeoff
import Erdos142Lean.KelleyMeka.Exp3
import Erdos142Lean.PrimeField.FiniteField

/-!
# Headline theorems

This file states the main results of the project using only standard Mathlib notions
(`Finset`, `ZMod`, `Module.finrank`, `ThreeAPFree`, `rothNumberNat`, `Real.log`), so that a reader
can check the statements without reading any project-specific definition.

## Main results

* `Erdos142Lean.meshulam_capset`: **Meshulam's theorem** for `𝔽₃`-vector spaces. A cap set in a
  finite `ZMod 3`-vector space `V` of dimension `d` has at most `3 ^ (d + 1) / (d + 1)` elements.
* `Erdos142Lean.roth_explicit`: **Roth's theorem** with the classical bound,
  `r₃(N) · log log N ≤ 1100 N`, where `r₃ = rothNumberNat`.
* `Erdos142Lean.rothNumberNat_isBigO`: `r₃(N) = O(N / log log N)`.
* `Erdos142Lean.bourgain_explicit`: **Bourgain's bound**,
  `r₃(N) ≤ 556092 N √(log log N / log N)` for `N ≥ 1024`.
* `Erdos142Lean.rothNumberNat_isBigO_bourgain`: `r₃(N) = O(N √(log log N / log N))`.
* `Erdos142Lean.bourgain_group`: the finite-group form. A 3AP-free set of density `α` in a finite
  abelian group `G` of odd order satisfies `α² log |G| < 2³⁵ (1 + log (1/α))`.
* `Erdos142Lean.kelley_meka_explicit_6`: a **Kelley–Meka-type bound with exponent `1/6`**,
  `r₃(N) ≤ 12 N exp(-(log N / log log N)^(1/6) / 24000)` for `N ≥ 16`, the shape of Raghavan's
  bound (arXiv:2603.27045): iterated sifting plus radius control.
* `Erdos142Lean.kelley_meka_explicit_7`: a **Kelley–Meka-type bound with exponent `1/7`**,
  `r₃(N) ≤ 12 N exp(-(log N)^(1/7) / 12000)` for every `N`, using the iterated sifting of
  Raghavan (arXiv:2603.27045) on top of Bloom–Sisask bootstrapping.
* `Erdos142Lean.kelley_meka_explicit_9`: the **Kelley–Meka bound with the improvement of
  Bloom–Sisask**, `r₃(N) ≤ 12 N exp(-(log N)^(1/9) / 6000)` for every `N`.
  `kelley_meka_explicit_12` is the same with Kelley–Meka's exponent `1/12`; the earlier exponents
  `1/10`, `1/13`, `1/19`, `1/22` and `1/48` are `kelley_meka_explicit_10`,
  `kelley_meka_explicit_13`, `kelley_meka_explicit_19`, `kelley_meka_explicit_22`,
  `kelley_meka_explicit`. This formalization is independent; an earlier Lean proof of the
  Kelley–Meka bound is in `plby/lean-proofs` (see the README).
* `Erdos142Lean.rothNumberNat_isLittleO_div_log`: `r₃(N) = o(N / log N)`.
* `Erdos142Lean.kelley_meka_group_6`: `|G| < exp(T⁶ log T)`, `T = 16384 (ℓ + 1)`, under the
  same hypotheses as `kelley_meka_group_9`.
* `Erdos142Lean.kelley_meka_group_7`: `|G| < exp((8192 (ℓ + 1))^7)` under the same hypotheses
  as `kelley_meka_group_9`.
* `Erdos142Lean.kelley_meka_group_9`: the finite-group form. A 3AP-free set of density
  `≥ 2^(-ℓ)` in a finite abelian group `G` of odd order forces `|G| < exp((4096 (ℓ + 1))^9)`
  (`kelley_meka_group_10`, `kelley_meka_group_12`, `kelley_meka_group_13` are the earlier
  exponents).

## References

* Z. Kelley, R. Meka, *Strong bounds for 3-progressions*, FOCS 2023, arXiv:2302.05537.
* K. F. Roth, *On certain sets of integers*, J. London Math. Soc. 28 (1953), 104–109.
* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9 (1999), no. 5,
  968–984.
* R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  J. Combin. Theory Ser. A 71 (1995), 168–172.
-/

namespace Erdos142Lean

open Module Asymptotics Filter

/-- **Meshulam's theorem.** If `A` is a 3AP-free subset (a cap set) of a finite vector space `V`
over `ZMod 3`, then `|A| · (dim V + 1) ≤ 3 ^ (dim V + 1)`. -/
theorem meshulam_capset (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Finite V]
    (A : Finset V) (hA : ThreeAPFree (A : Set V)) :
    A.card * (finrank (ZMod 3) V + 1) ≤ 3 ^ (finrank (ZMod 3) V + 1) :=
  Meshulam.meshulam_finrank _ V rfl A hA

/-- **Meshulam's theorem** for `(ZMod 3)ⁿ`: a cap set has at most `3 · 3ⁿ / (n + 1)` elements. -/
theorem meshulam_capset_pi (n : ℕ) (A : Finset (Fin n → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    (A.card : ℝ) ≤ 3 * 3 ^ n / (n + 1) := by
  have h : (A.card : ℝ) * (n + 1) ≤ 3 ^ (n + 1) := by exact_mod_cast Meshulam.meshulam n A hA
  rw [le_div_iff₀ (by positivity)]
  linarith [pow_succ (3 : ℝ) n]

/-- **Roth's theorem with the classical bound.** For every `N`,
`rothNumberNat N · log log N ≤ 1100 N`. -/
theorem roth_explicit (N : ℕ) :
    (rothNumberNat N : ℝ) * Real.log (Real.log N) ≤ 1100 * N :=
  Roth.rothNumberNat_mul_log_log_le N

/-- **Roth's theorem, asymptotic form.** `rothNumberNat N = O(N / log log N)`. -/
theorem rothNumberNat_isBigO :
    (fun N ↦ (rothNumberNat N : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) / Real.log (Real.log N) := by
  refine IsBigO.of_bound 1100 ?_
  filter_upwards [eventually_ge_atTop 16] with N hN
  have hNR : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 < Real.log N := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hll : 0 < Real.log (Real.log N) := Real.log_pos hlog
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_div_assoc',
    le_div_iff₀ hll]
  exact roth_explicit N

/-- **Bourgain's bound.** For `N ≥ 1024`,
`rothNumberNat N ≤ 556092 · N · √(log log N / log N)`. -/
theorem bourgain_explicit (N : ℕ) (hN : 1024 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 556092 * N * √(Real.log (Real.log N) / Real.log N) :=
  Bourgain.rothNumberNat_le_sqrt N hN

/-- **Bourgain's bound, asymptotic form.** `rothNumberNat N = O(N √(log log N / log N))`. -/
theorem rothNumberNat_isBigO_bourgain :
    (fun N ↦ (rothNumberNat N : ℝ)) =O[atTop]
      fun N : ℕ ↦ (N : ℝ) * √(Real.log (Real.log N) / Real.log N) := by
  refine IsBigO.of_bound 556092 ?_
  filter_upwards [eventually_ge_atTop 1024] with N hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact bourgain_explicit N hN

/-- **Bourgain's bound in a finite abelian group of odd order.** If `A ⊆ G` is 3AP-free and
`α |G| ≤ |A|` with `0 < α ≤ 1`, then `α² log |G| < 2³⁵ (1 + log (1/α))`. -/
theorem bourgain_group {G : Type*} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G))
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : α * Fintype.card G ≤ A.card) :
    α ^ 2 * Real.log (Fintype.card G) < 2 ^ 35 * (1 + Real.log (1 / α)) :=
  Bourgain.sq_mul_log_card_lt hodd hα hα1 A hA hdens

/-- **A Kelley–Meka-type bound with iterated sifting and radius control, exponent `1/6`**
(Kelley–Meka with Bloom–Sisask bootstrapping and the iterated sifting and radius control of
Raghavan, arXiv:2603.27045). For every `N ≥ 16`,
`rothNumberNat N ≤ 12 · N · exp(-(log N / log log N)^(1/6) / 24000)`. -/
theorem kelley_meka_explicit_6 (N : ℕ) (hN : 16 ≤ N) :
    (rothNumberNat N : ℝ) ≤
      12 * N * Real.exp (-((Real.log N / Real.log (Real.log N)) ^ (1 / 6 : ℝ) / 24000)) :=
  KelleyMeka.rothNumberNat_le_km_6 N hN

/-- **`log log`-free bound at every exponent `θ < 1/6`** (an immediate corollary of
`kelley_meka_explicit_6`; Raghavan's Theorem 1.4 states `exp(-log(N)^(1/6 - o(1)))`). For every
`N ≥ 16`, `rothNumberNat N ≤ 12 · N · exp(-(1 - 6θ)^(1/6) (log N)^θ / 24000)`. -/
theorem kelley_meka_explicit_lt_sixth {θ : ℝ} (hθ : θ < 1 / 6) (N : ℕ) (hN : 16 ≤ N) :
    (rothNumberNat N : ℝ) ≤
      12 * N * Real.exp (-((1 - 6 * θ) ^ (1 / 6 : ℝ) * Real.log N ^ θ / 24000)) :=
  KelleyMeka.ExponentTradeoff.rothNumberNat_le_of_lt_sixth hθ N hN

/-- **A Kelley–Meka-type bound with iterated sifting, exponent `1/7`** (Kelley–Meka with the
iterated sifting of Raghavan, arXiv:2603.27045, without his radius control). For every `N`,
`rothNumberNat N ≤ 12 · N · exp(-(log N)^(1/7) / 12000)`. -/
theorem kelley_meka_explicit_7 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 7 : ℝ) / 12000)) :=
  KelleyMeka.rothNumberNat_le_km_7 N

/-- **The Kelley–Meka bound with the Bloom–Sisask improvement, exponent `1/9`.** For every `N`,
`rothNumberNat N ≤ 12 · N · exp(-(log N)^(1/9) / 6000)`. -/
theorem kelley_meka_explicit_9 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 9 : ℝ) / 6000)) :=
  KelleyMeka.rothNumberNat_le_km_9 N

/-- **A Kelley–Meka-type bound, exponent `1/10`** (Kelley–Meka with Bloom–Sisask
bootstrapping). For every `N`, `rothNumberNat N ≤ 12 · N · exp(-(log N)^(1/10) / 6000)`. -/
theorem kelley_meka_explicit_10 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 10 : ℝ) / 6000)) :=
  KelleyMeka.rothNumberNat_le_km_10 N

/-- **The Kelley–Meka bound, exponent `1/12`.** For every `N`,
`rothNumberNat N ≤ 12 · N · exp(-(log N)^(1/12) / 6000)`. -/
theorem kelley_meka_explicit_12 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 12 : ℝ) / 6000)) :=
  KelleyMeka.rothNumberNat_le_km_12 N

/-- **A Kelley–Meka-type bound, exponent `1/13`.** For every `N`,
`rothNumberNat N ≤ 12 · N · exp(-(log N)^(1/13) / 6000)`. -/
theorem kelley_meka_explicit_13 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 13 : ℝ) / 6000)) :=
  KelleyMeka.rothNumberNat_le_km_13 N

/-- **A Kelley–Meka-type bound** (the earlier exponent `1/19`). For every `N`,
`rothNumberNat N ≤ 12 · N · exp(-(log N)^(1/19) / 6000)`. -/
theorem kelley_meka_explicit_19 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 19 : ℝ) / 6000)) :=
  KelleyMeka.rothNumberNat_le_km_19 N

/-- **A Kelley–Meka-type bound** (the earlier exponent `1/22`). For every `N`,
`rothNumberNat N ≤ 12 · N · exp(-(log N)^(1/22) / 6000)`. -/
theorem kelley_meka_explicit_22 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 22 : ℝ) / 6000)) :=
  KelleyMeka.rothNumberNat_le_km_22 N

/-- **A Kelley–Meka-type bound** (the earlier exponent `1/48`). For every `N`,
`rothNumberNat N ≤ 12 · N · exp(-(log N)^(1/48) / 6000)`. -/
theorem kelley_meka_explicit (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 48 : ℝ) / 6000)) :=
  KelleyMeka.rothNumberNat_le_km N

/-- **`rothNumberNat N = o(N / log N)`.** -/
theorem rothNumberNat_isLittleO_div_log :
    (fun N ↦ (rothNumberNat N : ℝ)) =o[atTop] fun N : ℕ ↦ (N : ℝ) / Real.log N :=
  KelleyMeka.rothNumberNat_isLittleO_div_log

/-- **The Kelley–Meka-type bound in a finite abelian group of odd order.** If `A ⊆ G` is
3AP-free with `2^(-ℓ) |G| ≤ |A|`, then `|G| < exp((4096 (ℓ + 1))^48)`. -/
theorem kelley_meka_group {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (ℓ : ℕ) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < Real.exp (((4096 * (ℓ + 1) : ℕ) : ℝ) ^ 48) :=
  KelleyMeka.km_card_lt_exp ℓ (KelleyMeka.double_injective_of_odd_card hodd) A hA hdens

/-- **The Kelley–Meka bound with iterated sifting and radius control in a finite abelian group
of odd order.** If `A ⊆ G` is 3AP-free with `2^(-ℓ) |G| ≤ |A|`, then `|G| < exp(T⁶ log T)` with
`T = 16384 (ℓ + 1)`. -/
theorem kelley_meka_group_6 {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (ℓ : ℕ) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) <
      Real.exp ((16384 * ((ℓ : ℝ) + 1)) ^ 6 * Real.log (16384 * ((ℓ : ℝ) + 1))) :=
  KelleyMeka.km_card_lt_exp_6 ℓ (KelleyMeka.double_injective_of_odd_card hodd) A hA hdens

/-- **Kelley–Meka over `ZMod 3`-vector spaces, exponent `5`** (the `𝔽_qⁿ` shape of Raghavan's
argument, arXiv:2603.27045, Theorem 1.5; much stronger cap-set bounds are known from the
polynomial method). If `A ⊆ V` is 3AP-free with `2^(-ℓ) |V| ≤ |A|`, then
`|V| < exp(5·10¹⁹ (ℓ + 1)⁵)`. -/
theorem kelley_meka_zmod3_5 (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Fintype V]
    (ℓ : ℕ) (A : Finset V) (hA : ThreeAPFree (A : Set V))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card V ≤ A.card) :
    (Fintype.card V : ℝ) < Real.exp (5 * 10 ^ 19 * ((ℓ : ℝ) + 1) ^ 5) := by
  refine KelleyMeka.km_card_lt_exp_5_exp3 ℓ (fun x => ?_) A hA hdens
  have h : ((3 : ℕ) : ZMod 3) • x = 0 := by rw [ZMod.natCast_self, zero_smul]
  rw [Nat.cast_smul_eq_nsmul] at h
  rw [← h, succ_nsmul, succ_nsmul, one_nsmul]

/-- **Kelley–Meka over finite fields of odd characteristic, exponent `5`** (the `𝔽_qⁿ` shape of
Raghavan's argument, arXiv:2603.27045, Theorem 1.5, with the dimension in place of `log N`;
much stronger bounds are known from the polynomial method). If `K` is a finite field with
`ringChar K ≠ 2` and `A ⊆ V` is 3AP-free with `2^(-ℓ) |V| ≤ |A|`, then
`dim_K V < 5·10¹⁹ (ℓ + 1)⁵`; equivalently a 3AP-free set has density `< 2^(-ℓ)` once
`dim_K V ≥ 5·10¹⁹ (ℓ + 1)⁵`. -/
theorem kelley_meka_finiteField_5 {K : Type*} [Field K] [Finite K] (hK : ringChar K ≠ 2)
    (V : Type*) [AddCommGroup V] [Module K V] [Fintype V] (ℓ : ℕ) (A : Finset V)
    (hA : ThreeAPFree (A : Set V)) (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card V ≤ A.card) :
    Module.finrank K V < 5 * 10 ^ 19 * (ℓ + 1) ^ 5 :=
  PrimeField.finrank_lt_of_threeAPFree hK ℓ A hA hdens

/-- **Kelley–Meka over `𝔽_pⁿ`, `p` an odd prime, exponent `5`.** A 3AP-free subset of
`(ZMod p)ⁿ` of size at least `2^(-ℓ) pⁿ` forces `n < 5·10¹⁹ (ℓ + 1)⁵`. -/
theorem kelley_meka_zmod_5 (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n ℓ : ℕ)
    (A : Finset (Fin n → ZMod p)) (hA : ThreeAPFree (A : Set (Fin n → ZMod p)))
    (hdens : (1 / 2 : ℝ) ^ ℓ * (p : ℝ) ^ n ≤ A.card) :
    n < 5 * 10 ^ 19 * (ℓ + 1) ^ 5 :=
  PrimeField.dim_lt_of_threeAPFree_zmod p hp n ℓ A hA hdens

/-- **The Kelley–Meka bound with iterated sifting in a finite abelian group of odd order,
exponent `7`.** If `A ⊆ G` is 3AP-free with `2^(-ℓ) |G| ≤ |A|`, then
`|G| < exp((8192 (ℓ + 1))^7)`. -/
theorem kelley_meka_group_7 {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (ℓ : ℕ) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < Real.exp ((8192 * ((ℓ : ℝ) + 1)) ^ 7) :=
  KelleyMeka.km_card_lt_exp_7 ℓ (KelleyMeka.double_injective_of_odd_card hodd) A hA hdens

/-- **The Kelley–Meka bound in a finite abelian group of odd order, exponent `9`.** If
`A ⊆ G` is 3AP-free with `2^(-ℓ) |G| ≤ |A|`, then `|G| < exp((4096 (ℓ + 1))^9)`. -/
theorem kelley_meka_group_9 {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (ℓ : ℕ) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < Real.exp ((4096 * ((ℓ : ℝ) + 1)) ^ 9) :=
  KelleyMeka.km_card_lt_exp_9 ℓ (KelleyMeka.double_injective_of_odd_card hodd) A hA hdens

/-- **The Kelley–Meka bound in a finite abelian group of odd order, exponent `10`.** If
`A ⊆ G` is 3AP-free with `2^(-ℓ) |G| ≤ |A|`, then `|G| < exp((4096 (ℓ + 1))^10)`. -/
theorem kelley_meka_group_10 {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (ℓ : ℕ) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < Real.exp ((4096 * ((ℓ : ℝ) + 1)) ^ 10) :=
  KelleyMeka.km_card_lt_exp_10 ℓ (KelleyMeka.double_injective_of_odd_card hodd) A hA hdens

/-- **The Kelley–Meka bound in a finite abelian group of odd order, exponent `12`.** If
`A ⊆ G` is 3AP-free with `2^(-ℓ) |G| ≤ |A|`, then `|G| < exp((4096 (ℓ + 1))^12)`. -/
theorem kelley_meka_group_12 {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (ℓ : ℕ) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < Real.exp ((4096 * ((ℓ : ℝ) + 1)) ^ 12) :=
  KelleyMeka.km_card_lt_exp_12 ℓ (KelleyMeka.double_injective_of_odd_card hodd) A hA hdens

/-- **The Kelley–Meka-type bound in a finite abelian group of odd order, exponent `13`.** If
`A ⊆ G` is 3AP-free with `2^(-ℓ) |G| ≤ |A|`, then `|G| < exp((4096 (ℓ + 1))^13)`. -/
theorem kelley_meka_group_13 {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (ℓ : ℕ) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < Real.exp ((4096 * ((ℓ : ℝ) + 1)) ^ 13) :=
  KelleyMeka.km_card_lt_exp_13 ℓ (KelleyMeka.double_injective_of_odd_card hodd) A hA hdens

/-- **The Kelley–Meka-type bound in a finite abelian group of odd order** (earlier exponent
`19`). If
`A ⊆ G` is 3AP-free with `2^(-ℓ) |G| ≤ |A|`, then `|G| < exp((4096 (ℓ + 1))^19)`. -/
theorem kelley_meka_group_19 {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (ℓ : ℕ) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < Real.exp ((4096 * ((ℓ : ℝ) + 1)) ^ 19) :=
  KelleyMeka.km_card_lt_exp_19 ℓ (KelleyMeka.double_injective_of_odd_card hodd) A hA hdens

/-- **The Kelley–Meka-type bound in a finite abelian group of odd order** (earlier exponent
`22`). If `A ⊆ G` is 3AP-free with `2^(-ℓ) |G| ≤ |A|`, then `|G| < exp((4096 (ℓ + 1))^22)`. -/
theorem kelley_meka_group_22 {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (ℓ : ℕ) (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) < Real.exp ((4096 * ((ℓ : ℝ) + 1)) ^ 22) :=
  KelleyMeka.km_card_lt_exp_22 ℓ (KelleyMeka.double_injective_of_odd_card hodd) A hA hdens

/-! ### Sanity checks on the statements -/

/-- `ThreeAPFree` is Mathlib's definition: it unfolds definitionally to the usual condition. -/
example {G : Type*} [AddMonoid G] (s : Set G) :
    ThreeAPFree s ↔ ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ ⦃c⦄, c ∈ s → a + c = b + b → a = b :=
  Iff.rfl

/-- The hypothesis has content: `ZMod 3` itself is not 3AP-free, as `0 + 2 = 1 + 1`. -/
example : ¬ ThreeAPFree (Set.univ : Set (ZMod 3)) := fun h ↦ by
  have := h (Set.mem_univ 0) (Set.mem_univ 1) (Set.mem_univ 2) rfl
  cases this

/-- The hypothesis is satisfiable: `{0, 1} ⊆ ZMod 3` is 3AP-free. -/
example : ThreeAPFree ({0, 1} : Set (ZMod 3)) := by
  rintro a (rfl | rfl) b (rfl | rfl) c (rfl | rfl) h <;> first | rfl | cases h

/-- In dimension 8 the bound `3 ^ 9 / 9 = 2187` beats the trivial bound `3 ^ 8 = 6561`. -/
example (A : Finset (Fin 8 → ZMod 3)) (hA : ThreeAPFree (A : Set (Fin 8 → ZMod 3))) :
    A.card ≤ 2187 := by
  have := meshulam_capset (Fin 8 → ZMod 3) A hA
  simp only [finrank_fin_fun] at this
  omega

/-- The hypothesis `1024 ≤ N` of `bourgain_explicit` is satisfiable: the bound applies at
`N = 1024`. -/
example : (rothNumberNat 1024 : ℝ) ≤
    556092 * 1024 * √(Real.log (Real.log 1024) / Real.log 1024) := by
  exact_mod_cast bourgain_explicit 1024 le_rfl

/-- The finite-group form applies to `ZMod (2N + 1)`, which has odd order. -/
example (N : ℕ) : Odd (Fintype.card (ZMod (2 * N + 1))) := by
  rw [ZMod.card]; exact odd_two_mul_add_one N

end Erdos142Lean
