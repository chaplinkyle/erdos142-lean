/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.ThetaBohrForm
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Analysis.Matrix.LDL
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
* `matrixForm_eq_gq`, `FormCoords.ofPosDef`: Mathlib's `Matrix.LDL` writes a real
  positive-definite matrix as `L D Lᵀ`; normalising the diagonal of `L` puts the
  quadratic form in the `gq` coordinates of §37.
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

/-! ### Transport of Mathlib's LDL factorisation into `gq` coordinates -/

open Matrix

/-- The quadratic form of a real symmetric matrix, on real vectors. -/
def realForm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (S *ᵥ x)

/-- The quadratic form of a real symmetric matrix, on `ℤⁿ`. -/
def matrixForm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (k : Fin n → ℤ) : ℝ :=
  realForm S fun i => (k i : ℝ)

theorem lowerInv_isLowerTriangular {n : Type*} [LinearOrder n] [WellFoundedLT n]
    [LocallyFiniteOrderBot n] [Fintype n] {S : Matrix n n ℝ} (hS : S.PosDef) :
    (LDL.lowerInv hS).IsLowerTriangular := by
  intro i j hij
  exact LDL.lowerInv_triangular hS (OrderDual.toDual_lt_toDual.mp hij)

theorem lower_isLowerTriangular {n : Type*} [LinearOrder n] [WellFoundedLT n]
    [LocallyFiniteOrderBot n] [Fintype n] {S : Matrix n n ℝ} (hS : S.PosDef) :
    (LDL.lower hS).IsLowerTriangular := by
  simpa [LDL.lower] using
    (blockTriangular_inv_of_blockTriangular (lowerInv_isLowerTriangular hS))

instance lower_invertible {n : Type*} [LinearOrder n] [WellFoundedLT n]
    [LocallyFiniteOrderBot n] [Fintype n] {S : Matrix n n ℝ} (hS : S.PosDef) :
    Invertible (LDL.lower hS) := by
  rw [LDL.lower]
  infer_instance

theorem lower_transpose_isUnit_det {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : IsUnit ((LDL.lower hS)ᵀ).det :=
  @isUnit_det_of_invertible _ _ _ _ _ (LDL.lower hS)ᵀ
    (@invertibleTranspose _ _ _ _ _ (LDL.lower hS) (lower_invertible hS))


theorem lower_diag_ne_zero {n : Type*} [LinearOrder n] [WellFoundedLT n]
    [LocallyFiniteOrderBot n] [Fintype n] {S : Matrix n n ℝ}
    (hS : S.PosDef) (i : n) : LDL.lower hS i i ≠ 0 := by
  classical
  have hdet : (LDL.lower hS).det ≠ 0 := (isUnit_det_of_invertible _).ne_zero
  rw [det_of_isLowerTriangular _ (lower_isLowerTriangular hS)] at hdet
  exact fun hi => hdet (prod_eq_zero (mem_univ i) hi)

/-- `xᵀ S x = Σᵢ Dᵢ (Lᵀ x)ᵢ²` for the LDL factorisation of a real `PosDef` matrix. -/
theorem realForm_eq_ldl {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : Fin n → ℝ) :
    realForm S x =
      ∑ i, LDL.diagEntries hS i * (((LDL.lower hS)ᵀ *ᵥ x) i) ^ 2 := by
  have hS' : S = LDL.lower hS * LDL.diag hS * (LDL.lower hS)ᵀ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (LDL.lower_conj_diag hS).symm
  unfold realForm
  have hmul :
      (LDL.lower hS * LDL.diag hS * (LDL.lower hS)ᵀ) *ᵥ x =
        LDL.lower hS *ᵥ (LDL.diag hS *ᵥ ((LDL.lower hS)ᵀ *ᵥ x)) := by
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  conv_lhs => rw [hS', hmul]
  set y := LDL.diag hS *ᵥ ((LDL.lower hS)ᵀ *ᵥ x)
  have hswap : x ⬝ᵥ (LDL.lower hS *ᵥ y) = ((LDL.lower hS)ᵀ *ᵥ x) ⬝ᵥ y := by
    have h :=
      dotProduct_transpose_mulVec (A := (LDL.lower hS)ᵀ) (x := x) (y := y)
    rw [transpose_transpose] at h
    exact h.trans (dotProduct_comm _ _)
  rw [hswap]
  change ((LDL.lower hS)ᵀ *ᵥ x) ⬝ᵥ
      (LDL.diag hS *ᵥ ((LDL.lower hS)ᵀ *ᵥ x)) = _
  rw [LDL.diag]
  simp only [dotProduct, mulVec_diagonal, sq]
  refine sum_congr rfl fun i _ => ?_
  ring

theorem diagEntries_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (i : Fin n) : 0 < LDL.diagEntries hS i := by
  let z : Fin n → ℝ := Pi.single i 1
  let x : Fin n → ℝ := ((LDL.lower hS)ᵀ)⁻¹ *ᵥ z
  have hz : z ≠ 0 := by
    intro h
    have : (1 : ℝ) = 0 := by
      simpa [z, Pi.single_eq_same] using congr_fun h i
    exact one_ne_zero this
  have hx : x ≠ 0 := by
    intro hx
    have hz' : z = 0 := by
      calc
        z = (LDL.lower hS)ᵀ *ᵥ x := by
          change z = (LDL.lower hS)ᵀ *ᵥ (((LDL.lower hS)ᵀ)⁻¹ *ᵥ z)
          rw [mulVec_mulVec, mul_nonsing_inv _ (lower_transpose_isUnit_det hS), one_mulVec]
        _ = 0 := by rw [hx, mulVec_zero]
    exact hz hz'
  have hpos : 0 < realForm S x := by
    have h := hS.re_dotProduct_pos hx
    simpa [realForm] using h
  have heq : realForm S x = LDL.diagEntries hS i := by
    have hLx : (LDL.lower hS)ᵀ *ᵥ x = z := by
      change (LDL.lower hS)ᵀ *ᵥ (((LDL.lower hS)ᵀ)⁻¹ *ᵥ z) = z
      rw [mulVec_mulVec, mul_nonsing_inv _ (lower_transpose_isUnit_det hS), one_mulVec]
    rw [realForm_eq_ldl hS, hLx]
    simp [z, Pi.single_apply]
  rwa [heq] at hpos


/-- Diagonal coefficients of the unitriangular `U D Uᵀ` form of a real `PosDef` matrix. -/
def formDiag {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (i : Fin n) : ℝ :=
  LDL.diagEntries hS i * LDL.lower hS i i ^ 2

/-- Off-diagonal (unitriangular) coefficients of the `U D Uᵀ` form. -/
def formOff {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (i j : Fin n) : ℝ :=
  if i < j then LDL.lower hS j i / LDL.lower hS i i else 0

theorem formDiag_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (i : Fin n) :
    0 < formDiag hS i :=
  mul_pos (diagEntries_pos hS i) (sq_pos_of_ne_zero (lower_diag_ne_zero hS i))

theorem sum_off_zero {n : ℕ} (L : Fin (n + 1) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    ∑ j, (if (0 : Fin (n + 1)) < j then L 0 j else 0) * x j =
      ∑ j : Fin n, L 0 j.succ * x j.succ := by
  rw [Fin.sum_univ_succ]
  simp

theorem sum_off_succ {n : ℕ} (i : Fin n) (L : Fin (n + 1) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    ∑ j, (if i.succ < j then L i.succ j else 0) * x j =
      ∑ j : Fin n, (if i < j then L i.succ j.succ else 0) * x j.succ := by
  rw [Fin.sum_univ_succ]
  have h0 : ¬ i.succ < 0 := not_lt.mpr (Fin.zero_le _)
  simp [h0, Fin.succ_lt_succ_iff]

/-- Expansion of `gq` as an explicit sum of completed squares. -/
theorem gq_eq_sum :
    ∀ (n : ℕ) (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (k : Fin n → ℤ),
      gq n c L k =
        ∑ i, c i * ((k i : ℝ) +
          ∑ j, (if i < j then L i j else 0) * (k j : ℝ)) ^ 2
  | 0, _, _, _ => by simp [gq]
  | n + 1, c, L, k => by
    rw [gq, Fin.sum_univ_succ, gq_eq_sum]
    congr 1
    · congr 3
      exact (sum_off_zero L fun j => (k j : ℝ)).symm
    · refine sum_congr rfl fun i _ => ?_
      congr 3
      exact (sum_off_succ i L fun j => (k j : ℝ)).symm

theorem lower_transpose_mulVec {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (x : Fin n → ℝ) (i : Fin n) :
    ((LDL.lower hS)ᵀ *ᵥ x) i =
      LDL.lower hS i i * x i +
        ∑ j, (if i < j then LDL.lower hS j i else 0) * x j := by
  have htri := lower_isLowerTriangular hS
  have hsum : ((LDL.lower hS)ᵀ *ᵥ x) i = ∑ j, LDL.lower hS j i * x j := by
    rw [mulVec, dotProduct]
    exact sum_congr rfl fun j _ => rfl
  have hpt : ∀ j, LDL.lower hS j i * x j =
      (if j = i then LDL.lower hS i i * x i else 0) +
        (if i < j then LDL.lower hS j i else 0) * x j := by
    intro j
    by_cases hji : j = i
    · simp [hji]
    · by_cases hij : i < j
      · simp [hji, hij]
      · have hlt : j < i := lt_of_le_of_ne (le_of_not_gt hij) hji
        have h0 : LDL.lower hS j i = 0 :=
          htri (OrderDual.toDual_lt_toDual.mpr hlt)
        simp [hji, hij, h0]
  rw [hsum]
  refine (sum_congr rfl fun j _ => hpt j).trans ?_
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ i)]

theorem sum_formOff_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (i : Fin n) (x : Fin n → ℝ) :
    ∑ j, formOff hS i j * x j =
      ∑ j, (if i < j then formOff hS i j else 0) * x j := by
  refine sum_congr rfl fun j _ => ?_
  unfold formOff
  split_ifs <;> simp

/-- Mathlib's LDL factorisation of a real `PosDef` matrix is a `gq` form. -/
theorem matrixForm_eq_gq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (k : Fin n → ℤ) : matrixForm S k = gq n (formDiag hS) (formOff hS) k := by
  rw [matrixForm, gq_eq_sum, realForm_eq_ldl hS]
  refine sum_congr rfl fun i _ => ?_
  have hii := lower_diag_ne_zero hS i
  have hvec := lower_transpose_mulVec hS (fun j => (k j : ℝ)) i
  have hfac :
      ((LDL.lower hS)ᵀ *ᵥ fun j => (k j : ℝ)) i =
        LDL.lower hS i i *
          ((k i : ℝ) + ∑ j, formOff hS i j * (k j : ℝ)) := by
    rw [hvec]
    have hsplit :
        ∑ j, (if i < j then LDL.lower hS j i else 0) * (k j : ℝ) =
          LDL.lower hS i i *
            ∑ j, formOff hS i j * (k j : ℝ) := by
      unfold formOff
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rw [← mul_assoc, mul_div_cancel₀ _ hii]
      · rw [zero_mul, mul_zero]
    rw [hsplit]
    ring
  rw [hfac, formDiag, mul_pow, sum_formOff_eq hS]
  ring


/-- The `U D Uᵀ` coordinates of a real positive-definite matrix. -/
structure FormCoords (n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosDef) where
  c : Fin n → ℝ
  L : Fin n → Fin n → ℝ
  c_pos : ∀ i, 0 < c i
  form_eq : ∀ k, matrixForm S k = gq n c L k

/-- Any real `PosDef` matrix has `gq` coordinates, via Mathlib's LDL factorisation. -/
noncomputable def FormCoords.ofPosDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) : FormCoords n S hS where
  c := formDiag hS
  L := formOff hS
  c_pos := formDiag_pos hS
  form_eq := matrixForm_eq_gq hS

end

end Erdos142Lean.CapSet.BigJump
