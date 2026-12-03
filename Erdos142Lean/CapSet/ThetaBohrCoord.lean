/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Completing a primitive vector of `ℤⁿ` to a basis
(`docs/BIGJUMP_GENERAL.md` §42)

* `intPairing w x` is the integer pairing `∑ wᵢ xᵢ`.
* `exists_int_pairing_eq_gcd`: Mathlib's Bézout identity
  `Finset.gcd_eq_sum_mul` produces a dual vector with `intPairing w v = gcd(v)`.
* A vector is primitive (`Finset.univ.gcd v = 1`) iff it has a dual with
  pairing `1`.
* `exists_basis_of_primitive`: a primitive `v ∈ ℤⁿ` is the first vector of some
  `ℤ`-basis of `ℤⁿ`. The complement is a `Submodule.basisOfPid` of the kernel of
  the dual pairing, assembled with `Basis.mkFinCons` and reindexed so the first
  index is `0`.
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset Module

noncomputable section

/-- Integer pairing `∑ᵢ wᵢ xᵢ`. -/
def intPairing {n : ℕ} (w : Fin n → ℤ) : (Fin n → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i, w i * x i
  map_add' x y := by
    simp [mul_add, sum_add_distrib]
  map_smul' c x := by
    simp [mul_left_comm, mul_sum]

theorem intPairing_apply {n : ℕ} (w x : Fin n → ℤ) :
    intPairing w x = ∑ i, w i * x i :=
  rfl

/-- Bézout: the coordinate gcd is realised as a pairing. -/
theorem exists_int_pairing_eq_gcd {n : ℕ} (v : Fin n → ℤ) :
    ∃ w, intPairing w v = univ.gcd v := by
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul (univ : Finset (Fin n)) v
  refine ⟨g, ?_⟩
  rw [intPairing_apply, hg]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- A primitive vector admits a dual vector of pairing `1`. -/
theorem exists_int_pairing_eq_one {n : ℕ} (v : Fin n → ℤ) (hv : univ.gcd v = 1) :
    ∃ w, intPairing w v = 1 := by
  obtain ⟨w, hw⟩ := exists_int_pairing_eq_gcd v
  exact ⟨w, hw.trans hv⟩

/-- Primitivity is equivalent to the existence of a dual of pairing `1`. -/
theorem gcd_eq_one_iff_exists_pairing {n : ℕ} (v : Fin n → ℤ) :
    univ.gcd v = 1 ↔ ∃ w, intPairing w v = 1 := by
  refine ⟨exists_int_pairing_eq_one v, ?_⟩
  rintro ⟨w, hw⟩
  have hdvd : univ.gcd v ∣ (1 : ℤ) := by
    rw [← hw, intPairing_apply]
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (gcd_dvd (mem_univ i)) _
  exact Int.eq_one_of_dvd_one Int.finsetGcd_nonneg hdvd

/-- A primitive vector of `ℤⁿ` (`n ≥ 1`) is the first vector of some `ℤ`-basis. -/
theorem exists_basis_of_primitive {n : ℕ} [NeZero n] (v : Fin n → ℤ)
    (hv : univ.gcd v = 1) :
    ∃ b : Basis (Fin n) ℤ (Fin n → ℤ), b 0 = v := by
  obtain ⟨w, hw⟩ := exists_int_pairing_eq_one v hv
  let N := LinearMap.ker (intPairing w)
  let bN := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) N
  let bcons := Basis.mkFinCons (R := ℤ) (M := Fin n → ℤ) v bN.2
    (fun c x hx hc => by
      have hφ : intPairing w (c • v + x) = 0 := by
        rw [hc, map_zero]
      rw [map_add, map_smul, LinearMap.mem_ker.mp hx, hw, smul_eq_mul, mul_one,
        add_zero] at hφ
      exact hφ)
    (fun z =>
      ⟨-intPairing w z, by
        rw [LinearMap.mem_ker, map_add, map_smul, smul_eq_mul, hw, mul_one,
          add_neg_cancel]⟩)
  let e0 := bcons.indexEquiv (Pi.basisFun ℤ (Fin n))
  let e := e0.trans (Equiv.swap (e0 0) 0)
  refine ⟨bcons.reindex e, ?_⟩
  have h0 : e.symm 0 = 0 := by
    change (e0.trans (Equiv.swap (e0 0) 0)).symm 0 = 0
    rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right,
      Equiv.symm_apply_apply]
  rw [Basis.reindex_apply, h0, Basis.coe_mkFinCons, Fin.cons_zero]

end

end Erdos142Lean.CapSet.BigJump
