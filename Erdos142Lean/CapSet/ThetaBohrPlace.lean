/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.ThetaBohrCoord
import Erdos142Lean.CapSet.ThetaBohrQuotient
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Placing a short relation and the fibre quotient for Theorem Q
(`docs/BIGJUMP_GENERAL.md` §48)

* `gqUpper`, `gqMatrix`: the Gram matrix of a `gq` form, as `Uᵀ D U` with `U`
  upper unitriangular. It is positive definite, and `matrixForm (gqMatrix c L) = gq`.
* `basisMat`: the real matrix of a `ℤ`-basis of `ℤⁿ`. A congruence `Pᵀ S P` stays
  positive definite (`congrMat_posDef`).
* `FormData.rebasis`: rewrite a datum in a unimodular basis via
  `FormCoords.ofPosDef`. If the first basis vector `v` is a relation, the new
  first frequency vanishes (`rebasis_gamma0`). The new leading coefficient is
  the old form of `v` (`rebasis_c0`).
* `FormData.dropFirst`: the fibre (or direct quotient) obtained by dropping the
  first coordinate. When `γ 0 = 0`, `wt_fibre` is the mixture identity, and
  `exists_fibre_ratio` picks a single lower-rank tail with no loss of relative
  mass, by `exists_relRatio_ge_of_tsum_mixture`.
* `formDetSize`: the product `∏ √cᵢ`. After a fibre drop it shrinks by `√c₀`,
  and if `π c₀ ≤ T²` this is at least a factor `√π / T`. This is not yet a
  `gColl` bound.
* `glc_form_sized`: Theorem GLC with size on `FormData`, conditional on
  `FormCoordQ`. The remaining field is still `FormCoordQ` (the construction of
  `requot` with smoothness, relative mass, and a useful `gColl` factor `K`).
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset Matrix Real Module

noncomputable section

variable {N : ℕ} [NeZero N]

/-! ### The Gram matrix of a `gq` form -/

/-- Upper unitriangular matrix with off-diagonal entries `Lᵢⱼ` for `i < j`. -/
def gqUpper {n : ℕ} (L : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 1 else if i < j then L i j else 0

theorem gqUpper_isUpperTriangular {n : ℕ} (L : Fin n → Fin n → ℝ) :
    (gqUpper L).IsUpperTriangular := by
  intro i j hij
  have hne : i ≠ j := ne_of_gt hij
  have hlt : ¬ i < j := not_lt.mpr (le_of_lt hij)
  simp [gqUpper, hne, hlt]

theorem gqUpper_diag {n : ℕ} (L : Fin n → Fin n → ℝ) (i : Fin n) :
    (gqUpper L) i i = 1 := by
  simp [gqUpper]

theorem gqUpper_det {n : ℕ} (L : Fin n → Fin n → ℝ) : (gqUpper L).det = 1 := by
  rw [det_of_isUpperTriangular (gqUpper_isUpperTriangular L)]
  simp [gqUpper_diag]

theorem gqUpper_mulVec_injective {n : ℕ} (L : Fin n → Fin n → ℝ) :
    Function.Injective (gqUpper L).mulVec :=
  mulVec_injective_of_det_ne_zero (by simp [gqUpper_det])

/-- The Gram matrix of a `gq` form: `S = Uᵀ D U`. -/
def gqMatrix {n : ℕ} (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (gqUpper L)ᵀ * diagonal c * gqUpper L

theorem gqMatrix_posDef {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) : (gqMatrix c L).PosDef := by
  simpa [gqMatrix, conjTranspose_eq_transpose_of_trivial] using
    (PosDef.diagonal hc).conjTranspose_mul_mul_same (gqUpper_mulVec_injective L)

theorem gqUpper_mulVec {n : ℕ} (L : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (i : Fin n) :
    (gqUpper L *ᵥ x) i =
      x i + ∑ j, (if i < j then L i j else 0) * x j := by
  have hsplit :
      ∑ j, (if i = j then (1 : ℝ) else if i < j then L i j else 0) * x j =
        ∑ j, ((if i = j then (1 : ℝ) else 0) +
          (if i < j then L i j else 0)) * x j := by
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · by_cases hlt : i < j
      · simp [hij, hlt]
      · simp [hij, hlt]
  have hadd :
      ∑ j, ((if i = j then (1 : ℝ) else 0) +
          (if i < j then L i j else 0)) * x j =
        ∑ j, (if i = j then (1 : ℝ) else 0) * x j +
          ∑ j, (if i < j then L i j else 0) * x j := by
    simp_rw [add_mul]
    exact sum_add_distrib
  have hdiag : ∑ j, (if i = j then (1 : ℝ) else 0) * x j = x i := by
    rw [sum_eq_single i]
    · simp
    · intro j _ hne
      simp [Ne.symm hne]
    · intro h
      exact (h (mem_univ i)).elim
  have hsum :
      ∑ j, (if i = j then (1 : ℝ) else if i < j then L i j else 0) * x j =
        x i + ∑ j, (if i < j then L i j else 0) * x j := by
    rw [hsplit, hadd, hdiag]
  simpa [gqUpper, mulVec, dotProduct] using hsum

theorem realForm_gqMatrix {n : ℕ} (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) :
    realForm (gqMatrix c L) x =
      ∑ i, c i * (x i + ∑ j, (if i < j then L i j else 0) * x j) ^ 2 := by
  unfold realForm gqMatrix
  have hmul :
      ((gqUpper L)ᵀ * diagonal c * gqUpper L) *ᵥ x =
        (gqUpper L)ᵀ *ᵥ (diagonal c *ᵥ (gqUpper L *ᵥ x)) := by
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hmul]
  set y := diagonal c *ᵥ (gqUpper L *ᵥ x)
  have hswap : x ⬝ᵥ ((gqUpper L)ᵀ *ᵥ y) = (gqUpper L *ᵥ x) ⬝ᵥ y :=
    (dotProduct_transpose_mulVec (A := gqUpper L) (x := x) (y := y)).trans
      (dotProduct_comm _ _)
  rw [hswap]
  change (gqUpper L *ᵥ x) ⬝ᵥ (diagonal c *ᵥ (gqUpper L *ᵥ x)) = _
  simp only [dotProduct, mulVec_diagonal, sq, gqUpper_mulVec]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- The Gram matrix realises the `gq` form on `ℤⁿ`. -/
theorem matrixForm_gqMatrix {n : ℕ} (c : Fin n → ℝ) (L : Fin n → Fin n → ℝ)
    (k : Fin n → ℤ) : matrixForm (gqMatrix c L) k = gq n c L k := by
  rw [matrixForm, realForm_gqMatrix, gq_eq_sum]

omit [NeZero N] in
theorem gq_single_zero {n : ℕ} (c : Fin (n + 1) → ℝ)
    (L : Fin (n + 1) → Fin (n + 1) → ℝ) :
    gq (n + 1) c L (Pi.single 0 1) = c 0 := by
  set e0 : Fin (n + 1) → ℤ := Pi.single 0 1
  have hk0 : (e0 0 : ℝ) = 1 := by simp [e0]
  have hs : ∀ j : Fin n, (e0 j.succ : ℝ) = 0 := fun j => by
    have : e0 j.succ = 0 := Pi.single_eq_of_ne (Fin.succ_ne_zero j) 1
    simp [this]
  have hsum : ∑ j : Fin n, L 0 j.succ * (e0 j.succ : ℝ) = 0 := by
    simp [hs]
  have htail : gq n (fun i => c i.succ) (fun i j => L i.succ j.succ)
      (fun i => e0 i.succ) = 0 := by
    have heq : (fun i : Fin n => e0 i.succ) = (0 : Fin n → ℤ) := by
      funext i
      exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) 1
    rw [heq, gq_zero]
  change c 0 * ((e0 0 : ℝ) + ∑ j : Fin n, L 0 j.succ * (e0 j.succ : ℝ)) ^ 2 +
      gq n (fun i => c i.succ) (fun i j => L i.succ j.succ)
        (fun i => e0 i.succ) = c 0
  rw [hk0, hsum, htail]
  ring

theorem gq_eq_c0 {n : ℕ} [h : NeZero n] (c : Fin n → ℝ)
    (L : Fin n → Fin n → ℝ) : gq n c L (Pi.single 0 1) = c 0 := by
  match n, h with
  | 0, h => exact (h.out rfl).elim
  | _n + 1, _ => exact gq_single_zero c L

/-! ### Unimodular congruence -/

/-- The integer matrix of a `ℤ`-basis of `ℤⁿ`, in the standard basis. -/
def basisMatℤ {n : ℕ} (b : Basis (Fin n) ℤ (Fin n → ℤ)) :
    Matrix (Fin n) (Fin n) ℤ :=
  (Pi.basisFun ℤ (Fin n)).toMatrix b

/-- The same matrix, with real entries. -/
def basisMat {n : ℕ} (b : Basis (Fin n) ℤ (Fin n → ℤ)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (basisMatℤ b).map Int.cast

theorem basisMatℤ_det_isUnit {n : ℕ} (b : Basis (Fin n) ℤ (Fin n → ℤ)) :
    IsUnit (basisMatℤ b).det := by
  have h := Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun ℤ (Fin n)) b
  unfold basisMatℤ
  have hdet : ((Pi.basisFun ℤ (Fin n)).toMatrix b).det *
      (b.toMatrix (Pi.basisFun ℤ (Fin n))).det = 1 := by
    rw [← det_mul, h, det_one]
  exact IsUnit.of_mul_eq_one _ hdet

theorem basisMat_det {n : ℕ} (b : Basis (Fin n) ℤ (Fin n → ℤ)) :
    (basisMat b).det = ((basisMatℤ b).det : ℝ) := by
  unfold basisMat
  have hmap : (basisMatℤ b).map Int.cast =
      (Int.castRingHom ℝ).mapMatrix (basisMatℤ b) := rfl
  rw [hmap]
  exact ((Int.castRingHom ℝ).map_det (basisMatℤ b)).symm

theorem basisMat_mulVec_injective {n : ℕ} (b : Basis (Fin n) ℤ (Fin n → ℤ)) :
    Function.Injective (basisMat b).mulVec :=
  mulVec_injective_of_det_ne_zero (by
    rw [basisMat_det]
    exact_mod_cast (basisMatℤ_det_isUnit b).ne_zero)

/-- Congruence of a Gram matrix by a unimodular basis change. -/
def congrMat {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (b : Basis (Fin n) ℤ (Fin n → ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  (basisMat b)ᵀ * S * basisMat b

theorem congrMat_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (b : Basis (Fin n) ℤ (Fin n → ℤ)) : (congrMat S b).PosDef := by
  simpa [congrMat, conjTranspose_eq_transpose_of_trivial] using
    hS.conjTranspose_mul_mul_same (basisMat_mulVec_injective b)

theorem basisMat_mulVec_single {n : ℕ} [NeZero n]
    (b : Basis (Fin n) ℤ (Fin n → ℤ)) :
    basisMat b *ᵥ (fun i => ((Pi.single (0 : Fin n) (1 : ℤ) : Fin n → ℤ) i : ℝ)) =
      fun i => (b 0 i : ℝ) := by
  funext i
  set e0 : Fin n → ℤ := Pi.single 0 1
  have hsum : ∑ j, (b j i : ℝ) * (e0 j : ℝ) = (b 0 i : ℝ) := by
    rw [sum_eq_single (0 : Fin n)]
    · simp [e0, Pi.single_eq_same]
    · intro j _ hne
      simp [e0, Pi.single_eq_of_ne hne]
    · intro h
      exact (h (mem_univ 0)).elim
  have htm : ∀ j, basisMat b i j = (b j i : ℝ) := fun j => rfl
  calc (basisMat b *ᵥ fun k => (e0 k : ℝ)) i
      = ∑ j, basisMat b i j * (e0 j : ℝ) := rfl
    _ = ∑ j, (b j i : ℝ) * (e0 j : ℝ) := by
        refine sum_congr rfl fun j _ => ?_
        rw [htm]
    _ = (b 0 i : ℝ) := hsum

theorem matrixForm_congrMat {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (b : Basis (Fin n) ℤ (Fin n → ℤ)) (k : Fin n → ℤ) :
    matrixForm (congrMat S b) k =
      realForm S (basisMat b *ᵥ fun i => (k i : ℝ)) := by
  unfold matrixForm realForm congrMat
  have hmul :
      ((basisMat b)ᵀ * S * basisMat b) *ᵥ (fun i => (k i : ℝ)) =
        (basisMat b)ᵀ *ᵥ (S *ᵥ (basisMat b *ᵥ fun i => (k i : ℝ))) := by
    rw [mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hmul]
  exact (dotProduct_transpose_mulVec (A := basisMat b)
      (x := fun i => (k i : ℝ))
      (y := S *ᵥ (basisMat b *ᵥ fun i => (k i : ℝ)))).trans
    (dotProduct_comm _ _)

/-! ### Placing a relation as the first frequency -/

/-- The Gram matrix of a `FormData`. -/
def FormData.gram (d : FormData N) : Matrix (Fin d.n) (Fin d.n) ℝ :=
  gqMatrix d.c d.L

omit [NeZero N] in
theorem FormData.gram_posDef (d : FormData N) : d.gram.PosDef :=
  gqMatrix_posDef d.c_pos d.L

/-- Re-express a datum in a unimodular basis, via `FormCoords.ofPosDef`. -/
def FormData.rebasis (d : FormData N)
    (b : Basis (Fin d.n) ℤ (Fin d.n → ℤ)) : FormData N :=
  let hS := congrMat_posDef d.gram_posDef b
  let coords := FormCoords.ofPosDef hS
  { n := d.n
    γ := fun j => ∑ i, (b j i : ZMod N) * d.γ i
    c := coords.c
    L := coords.L
    a := fun j => ∑ i, (b j i : ℝ) * d.a i
    c_pos := coords.c_pos }

omit [NeZero N] in
/-- If the first basis vector is a relation, the new first frequency is `0`. -/
theorem FormData.rebasis_gamma0 (d : FormData N) [NeZero d.n]
    (b : Basis (Fin d.n) ℤ (Fin d.n → ℤ)) {v : Fin d.n → ℤ}
    (hb : b 0 = v) (hrel : ∑ i, (v i : ZMod N) * d.γ i = 0) :
    (d.rebasis b).γ (0 : Fin d.n) = 0 := by
  change ∑ i, (b 0 i : ZMod N) * d.γ i = 0
  rw [hb, hrel]

omit [NeZero N] in
/-- A primitive relation can be placed as the first frequency. -/
theorem FormData.exists_rebasis_relation (d : FormData N) [NeZero d.n]
    (v : Fin d.n → ℤ) (hv : univ.gcd v = 1)
    (hrel : ∑ i, (v i : ZMod N) * d.γ i = 0) :
    ∃ b : Basis (Fin d.n) ℤ (Fin d.n → ℤ),
      (d.rebasis b).γ (0 : Fin d.n) = 0 ∧ b 0 = v := by
  obtain ⟨b, hb⟩ := exists_basis_of_primitive v hv
  exact ⟨b, d.rebasis_gamma0 b hb hrel, hb⟩

omit [NeZero N] in
/-- After the change of basis, the leading `gq` coefficient is the old form of
the first basis vector. -/
theorem FormData.rebasis_c0 (d : FormData N) [NeZero d.n]
    (b : Basis (Fin d.n) ℤ (Fin d.n → ℤ)) :
    (d.rebasis b).c (0 : Fin d.n) = gq d.n d.c d.L (b 0) := by
  have hS := congrMat_posDef d.gram_posDef b
  have hform := (FormCoords.ofPosDef hS).form_eq (Pi.single 0 1)
  have hc0 := gq_eq_c0 (FormCoords.ofPosDef hS).c (FormCoords.ofPosDef hS).L
  have hcong : matrixForm (congrMat d.gram b) (Pi.single 0 1) =
      matrixForm d.gram (b 0) := by
    rw [matrixForm_congrMat, basisMat_mulVec_single]
    rfl
  have hgram : matrixForm d.gram (b 0) = gq d.n d.c d.L (b 0) :=
    matrixForm_gqMatrix d.c d.L (b 0)
  change (FormCoords.ofPosDef hS).c (0 : Fin d.n) = _
  calc (FormCoords.ofPosDef hS).c (0 : Fin d.n)
      = gq d.n (FormCoords.ofPosDef hS).c (FormCoords.ofPosDef hS).L
          (Pi.single 0 1) := hc0.symm
    _ = matrixForm (congrMat d.gram b) (Pi.single 0 1) := hform.symm
    _ = gq d.n d.c d.L (b 0) := hcong.trans hgram

/-! ### Fibre drop and the direct quotient -/

omit [NeZero N] in
theorem FormData.n_eq_pred_succ (d : FormData N) [NeZero d.n] :
    d.n = d.n.pred + 1 :=
  (Nat.succ_pred_eq_of_ne_zero (NeZero.ne d.n)).symm

/-- The lower-rank form on a fibre of the first coordinate. This is also the
direct quotient by that coordinate (`S ≠ 0` without a `β → ∞` limit). -/
def FormData.dropFirst (d : FormData N) [NeZero d.n] (m : ℤ) : FormData N :=
  let hn := d.n_eq_pred_succ
  { n := d.n.pred
    γ := fun j => d.γ (Fin.cast hn.symm j.succ)
    c := fun j => d.c (Fin.cast hn.symm j.succ)
    L := fun i j => d.L (Fin.cast hn.symm i.succ) (Fin.cast hn.symm j.succ)
    a := fun j => d.a (Fin.cast hn.symm j.succ) -
      d.L (Fin.cast hn.symm 0) (Fin.cast hn.symm j.succ) *
        ((m : ℝ) + d.a (Fin.cast hn.symm 0))
    c_pos := fun j => d.c_pos (Fin.cast hn.symm j.succ) }

/-- Direct quotient by the first coordinate: the `m = 0` fibre. -/
def FormData.quotFirst (d : FormData N) [NeZero d.n] : FormData N :=
  d.dropFirst 0

/-- Unpacked fibre component, when the rank is definitionally `n + 1`. -/
def fibreTailSucc {n : ℕ} (c : Fin (n + 1) → ℝ)
    (L : Fin (n + 1) → Fin (n + 1) → ℝ) (a : Fin (n + 1) → ℝ)
    (γ : Fin (n + 1) → ZMod N) (hc : ∀ i, 0 < c i) (m : ℤ) : FormData N where
  n := n
  γ := fun j => γ j.succ
  c := fun j => c j.succ
  L := fun i j => L i.succ j.succ
  a := fun j => a j.succ - L 0 j.succ * ((m : ℝ) + a 0)
  c_pos := fun j => hc j.succ

theorem formTheta_cast {n m : ℕ} (h : n = m) (c : Fin n → ℝ)
    (L : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    formTheta n c L u =
      formTheta m (c ∘ Fin.cast h.symm)
        (fun i j => L (Fin.cast h.symm i) (Fin.cast h.symm j))
        (u ∘ Fin.cast h.symm) := by
  subst h
  rfl

theorem formTheta_le_mass {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    formTheta n c L u ≤ ∑' k, Real.exp (-(π * gq n c L k)) := by
  have hs := summable_formTermC hc L u
  have h := formTheta_eq_re hc L u
  have hre : formTheta n c L u ≤ ‖∑' k, formTermC n c L u k‖ := by
    rw [h]
    exact Complex.re_le_norm _
  refine hre.trans ((norm_tsum_le_tsum_norm hs.norm).trans (le_of_eq ?_))
  refine tsum_congr fun k => ?_
  rw [formTermC, norm_cexp_real]

omit [NeZero N] in
theorem wt_fibre_succ {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ i, 0 < c i)
    (L : Fin (n + 1) → Fin (n + 1) → ℝ) (a : Fin (n + 1) → ℝ)
    (γ : Fin (n + 1) → ZMod N) (hγ : γ 0 = 0) (x : ZMod N) :
    formTheta (n + 1) c L (fun i => ((γ i * x).val : ℝ) / N - a i) =
      (c 0 ^ (1 / 2 : ℝ))⁻¹ *
        ∑' m : ℤ, Real.exp (-(π / c 0 * ((m : ℝ) + a 0) ^ 2)) *
          (fibreTailSucc c L a γ hc m).wt x :=
  formTheta_fibre_relation hc L a γ hγ x

omit [NeZero N] in
theorem FormData.dropFirst_c (d : FormData N) [NeZero d.n] (m₁ m₂ : ℤ) :
    (d.dropFirst m₁).c = (d.dropFirst m₂).c := by
  simp [FormData.dropFirst]

omit [NeZero N] in
theorem FormData.dropFirst_L (d : FormData N) [NeZero d.n] (m₁ m₂ : ℤ) :
    (d.dropFirst m₁).L = (d.dropFirst m₂).L := by
  simp [FormData.dropFirst]

omit [NeZero N] in
theorem Fin.cast_zero_of_eq {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) :
    Fin.cast h (0 : Fin n) = 0 := by
  cases h
  rfl

omit [NeZero N] in
/-- Fibre merge packaged on `FormData`: when the first frequency is a relation,
the weight is an `x`-independent mixture of lower-rank `FormData` weights. -/
theorem FormData.wt_fibre (d : FormData N) [NeZero d.n] (hγ : d.γ 0 = 0)
    (x : ZMod N) :
    d.wt x =
      (d.c 0 ^ (1 / 2 : ℝ))⁻¹ *
        ∑' m : ℤ, Real.exp (-(π / d.c 0 * ((m : ℝ) + d.a 0) ^ 2)) *
          (d.dropFirst m).wt x := by
  have hn := d.n_eq_pred_succ
  have hz : Fin.cast hn.symm (0 : Fin (d.n.pred + 1)) = 0 :=
    Fin.cast_zero_of_eq hn.symm
  have hc : ∀ i : Fin (d.n.pred + 1), 0 < (d.c ∘ Fin.cast hn.symm) i :=
    fun i => d.c_pos _
  have hγ' : (d.γ ∘ Fin.cast hn.symm) 0 = 0 := by
    simp [Function.comp, hz, hγ]
  have hcast := formTheta_cast hn d.c d.L
    (fun i => ((d.γ i * x).val : ℝ) / N - d.a i)
  have hu :
      ((fun i => ((d.γ i * x).val : ℝ) / N - d.a i) ∘ Fin.cast hn.symm) =
        fun i => ((d.γ (Fin.cast hn.symm i) * x).val : ℝ) / N -
          d.a (Fin.cast hn.symm i) := rfl
  have hsucc := wt_fibre_succ hc
    (fun i j => d.L (Fin.cast hn.symm i) (Fin.cast hn.symm j))
    (d.a ∘ Fin.cast hn.symm) (d.γ ∘ Fin.cast hn.symm) hγ' x
  have hc0 : (d.c ∘ Fin.cast hn.symm) 0 = d.c 0 := by
    simp [Function.comp, hz]
  have ha0 : (d.a ∘ Fin.cast hn.symm) 0 = d.a 0 := by
    simp [Function.comp, hz]
  have htail : ∀ m,
      (fibreTailSucc (d.c ∘ Fin.cast hn.symm)
        (fun i j => d.L (Fin.cast hn.symm i) (Fin.cast hn.symm j))
        (d.a ∘ Fin.cast hn.symm) (d.γ ∘ Fin.cast hn.symm) hc m).wt x =
      (d.dropFirst m).wt x := by
    intro m
    rfl
  have hu' :
      (fun i => ((d.γ ∘ Fin.cast hn.symm) i * x).val / N -
        (d.a ∘ Fin.cast hn.symm) i) =
      (fun i => ((d.γ (Fin.cast hn.symm i) * x).val : ℝ) / N -
        d.a (Fin.cast hn.symm i)) := rfl
  unfold FormData.wt at hcast hsucc ⊢
  rw [hcast, hu, ← hu', hsucc, hc0, ha0]
  refine congrArg _ (tsum_congr fun m => ?_)
  have h := htail m
  simp only [FormData.wt] at h ⊢
  rw [h]


/-- Some fibre has relative mass on `X` at least that of the original datum. -/
theorem FormData.exists_fibre_ratio (X : Finset (ZMod N)) (d : FormData N)
    [NeZero d.n] (hγ : d.γ 0 = 0) (hZ : 0 < ∑ x, d.wt x) :
    ∃ m : ℤ, relRatio X d.wt ≤ relRatio X (d.dropFirst m).wt := by
  set p : ℤ → ℝ := fun m =>
    (d.c 0 ^ (1 / 2 : ℝ))⁻¹ *
      Real.exp (-(π / d.c 0 * ((m : ℝ) + d.a 0) ^ 2))
  have hp : ∀ m, 0 ≤ p m := fun m =>
    mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (d.c_pos 0).le _))
      (Real.exp_pos _).le
  have hfj : ∀ m x, 0 ≤ (d.dropFirst m).wt x := fun m x =>
    formTheta_nonneg (d.dropFirst m).c_pos (d.dropFirst m).L _
  have hmass : ∀ m x,
      (d.dropFirst m).wt x ≤
        ∑' k : Fin d.n.pred → ℤ,
          Real.exp (-(π * gq d.n.pred (d.dropFirst m).c (d.dropFirst m).L k)) :=
    fun m x => formTheta_le_mass (d.dropFirst m).c_pos (d.dropFirst m).L
      (fun i => ((d.dropFirst m).γ i * x).val / N - (d.dropFirst m).a i)
  have hmass0 : ∀ m x,
      (d.dropFirst m).wt x ≤
        ∑' k : Fin d.n.pred → ℤ,
          Real.exp (-(π * gq d.n.pred (d.dropFirst 0).c (d.dropFirst 0).L k)) := by
    intro m x
    have hc := d.dropFirst_c m 0
    have hL := d.dropFirst_L m 0
    simpa [hc, hL] using hmass m x
  have hg : Summable p := by
    have h := summable_gauss_shift (inv_pos.mpr (d.c_pos 0)) (d.a 0)
    refine (h.mul_left (d.c 0 ^ (1 / 2 : ℝ))⁻¹).congr fun m => ?_
    unfold p
    simp [div_eq_mul_inv]
  have hs : ∀ x, Summable fun m : ℤ => p m * (d.dropFirst m).wt x := by
    intro x
    refine Summable.of_nonneg_of_le
      (fun m => mul_nonneg (hp m) (hfj m x))
      (fun m => mul_le_mul_of_nonneg_left (hmass0 m x) (hp m))
      (hg.mul_right _)
  have hdec : ∀ x, d.wt x = ∑' j, p j * (d.dropFirst j).wt x := by
    intro x
    rw [d.wt_fibre hγ, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    unfold p
    ring
  obtain ⟨m, -, -, hm⟩ := exists_relRatio_ge_of_tsum_mixture X d.wt p
    (fun m => (d.dropFirst m).wt) hp hfj hs hdec hZ
  exact ⟨m, hm⟩

/-! ### Product packing size -/

/-- Product of square roots of the `gq` diagonal coefficients. -/
def formDetSize {n : ℕ} (c : Fin n → ℝ) : ℝ :=
  ∏ i, (c i) ^ (1 / 2 : ℝ)

theorem formDetSize_succ {n : ℕ} (c : Fin (n + 1) → ℝ) :
    formDetSize c = (c 0) ^ (1 / 2 : ℝ) * formDetSize (fun i => c i.succ) := by
  simp [formDetSize, Fin.prod_univ_succ]

theorem formDetSize_drop {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : ∀ i, 0 < c i) :
    formDetSize (fun i => c i.succ) =
      formDetSize c / (c 0) ^ (1 / 2 : ℝ) := by
  have hpos : 0 < (c 0) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (hc 0) _
  rw [formDetSize_succ, mul_div_cancel_left₀ _ hpos.ne']

/-- If `π c ≤ T²` with `c, T > 0`, then `1/√c` is at least `√π / T`. -/
theorem inv_sqrt_c_ge {T c : ℝ} (hT : 0 < T) (hc : 0 < c)
    (h : π * c ≤ T ^ 2) :
    √π / T ≤ (c ^ (1 / 2 : ℝ))⁻¹ := by
  have hπ : 0 < π := Real.pi_pos
  have hsq : √(π * c) ≤ T := by
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hT.le] at this
  rw [Real.sqrt_mul hπ.le] at hsq
  have hcr : c ^ (1 / 2 : ℝ) = √c := (Real.sqrt_eq_rpow c).symm
  rw [hcr, inv_eq_one_div, div_le_div_iff₀ hT (Real.sqrt_pos.mpr hc), one_mul]
  exact hsq

omit [NeZero N] in
theorem formDetSize_cast {n m : ℕ} (h : n = m) (c : Fin n → ℝ) :
    formDetSize c = formDetSize (c ∘ Fin.cast h.symm) := by
  cases h
  rfl

omit [NeZero N] in
theorem FormData.dropFirst_formDetSize (d : FormData N) [NeZero d.n] (m : ℤ) :
    formDetSize (d.dropFirst m).c =
      formDetSize d.c / (d.c 0) ^ (1 / 2 : ℝ) := by
  have hn := d.n_eq_pred_succ
  have hz : Fin.cast hn.symm (0 : Fin (d.n.pred + 1)) = 0 :=
    Fin.cast_zero_of_eq hn.symm
  have hc : ∀ i : Fin (d.n.pred + 1), 0 < (d.c ∘ Fin.cast hn.symm) i :=
    fun i => d.c_pos _
  have hcast : formDetSize d.c =
      formDetSize (d.c ∘ Fin.cast hn.symm) :=
    formDetSize_cast hn d.c
  have hdrop : formDetSize (d.dropFirst m).c =
      formDetSize (fun i : Fin (d.n.pred) =>
        (d.c ∘ Fin.cast hn.symm) i.succ) := by
    rfl
  have h0 : (d.c ∘ Fin.cast hn.symm) 0 = d.c 0 := by
    simp [Function.comp, hz]
  rw [hdrop, formDetSize_drop hc, hcast, h0]

/-! ### Theorem GLC on `FormData`, conditional on `FormCoordQ` -/

namespace FormCoordQ

variable {X : Finset (ZMod N)} {ε ct K : ℝ} (Q : FormCoordQ N X ε ct K)

/-- One step: birth of a smooth form datum, followed by re-smoothing. -/
def Step (d t : FormData N) : Prop :=
  gSmooth N ε ct (GData.ofForm d) ∧ ∃ θ s, t = Q.requot d θ s

def SStep (d t : {d : FormData N // gSmooth N ε ct (GData.ofForm d)}) :
    Prop := Q.Step d.1 t.1

theorem reachIn_val : ∀ (m : ℕ)
    (d t : {d : FormData N // gSmooth N ε ct (GData.ofForm d)}),
    ReachIn Q.SStep m d t → ReachIn Q.Step m d.1 t.1
  | 0, d, t, h => by
    change d = t at h
    subst h; rfl
  | m + 1, d, t, ⟨u, hu, h⟩ => ⟨u.1, hu, reachIn_val m u t h⟩

theorem reachIn_size (hK : 0 ≤ K) : ∀ (m : ℕ) (d t : FormData N),
    ReachIn Q.Step m d t →
      K ^ m * gColl (GData.ofForm d) ≤ gColl (GData.ofForm t)
  | 0, d, t, h => by
    change d = t at h
    subst h; simp
  | m + 1, d, t, ⟨u, ⟨hd, θ, s, hu⟩, h⟩ => by
    subst hu
    calc K ^ (m + 1) * gColl (GData.ofForm d)
        = K ^ m * (K * gColl (GData.ofForm d)) := by ring
      _ ≤ K ^ m * gColl (GData.ofForm (Q.requot d θ s)) :=
          mul_le_mul_of_nonneg_left (Q.size d θ s hd) (pow_nonneg hK m)
      _ ≤ gColl (GData.ofForm t) := reachIn_size hK m _ t h

end FormCoordQ

/-- **Theorem GLC with size on `FormData`, conditional only on `FormCoordQ`.** -/
theorem glc_form_sized (hN : 2 < N) (X : Finset (ZMod N)) {ε ct ν η ξ K : ℝ}
    (Q : FormCoordQ N X ε ct K) (hK : 0 ≤ K)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεν : ε ≤ ν / 2)
    (hc0 : 0 < ct) (hc1 : ct ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : ct ^ 2 * (2 * Real.log (2 * (1 + ε) / ((1 - ε) * η))) ≤ ν / 2)
    (d₀ : FormData N) (hd₀ : gSmooth N ε ct (GData.ofForm d₀))
    (hξ0 : 0 < ξ) (hξ : ξ ≤ relRatio X d₀.wt) :
    ∃ m : ℕ, ∃ d : FormData N, ReachIn Q.Step m d₀ d ∧
      gSmooth N ε ct (GData.ofForm d) ∧
      ξ * (1 + glcKappa0 * η ^ 2) ^ m ≤ relRatio X d.wt ∧
      K ^ m * gColl (GData.ofForm d₀) ≤ gColl (GData.ofForm d) ∧
      (m : ℝ) ≤ 2 * Real.log (1 / ξ) / (glcKappa0 * η ^ 2) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ → η / 2 ≤ ‖nrmHat d.wt φ‖) ∧
      (∀ φ, η ≤ ‖relHat X d.wt φ‖ →
        1 - ν ≤ (nrmHat ((GData.ofForm d).pfwt (ct ^ 2)) φ).re) := by
  set κ := glcKappa0 * η ^ 2 with hκdef
  have hκ : 0 < κ := by have := glcKappa0_pos; positivity
  have hκ1 : κ ≤ 1 := by
    have h1 := glcKappa0_le_one
    have h2 : η ^ 2 ≤ 1 := by nlinarith
    calc κ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := by ring
  let P : {d : FormData N // gSmooth N ε ct (GData.ofForm d)} → ℝ :=
    fun d => relRatio X d.1.wt
  let bad : {d : FormData N // gSmooth N ε ct (GData.ofForm d)} → Prop :=
    fun d => ∃ θ, η ≤ ‖relHat X d.1.wt θ‖ ∧ ‖nrmHat d.1.wt θ‖ < η / 2
  have hP1 : ∀ d, P d ≤ 1 := fun d =>
    relRatio_le_one X (GData.ofForm d.1).wt_nonneg
      ((GData.ofForm d.1).sum_wt_pos hε1 d.2)
  have hstep : ∀ d, bad d → ∃ t, Q.SStep d t ∧ (1 + κ) * P d ≤ P t := by
    rintro ⟨d, hd⟩ ⟨θ, hμ, hν⟩
    obtain ⟨s, -, hs⟩ := glc_step hN (GData.ofForm d).wt
      (GData.ofForm d).wt_nonneg ((GData.ofForm d).sum_wt_pos hε1 hd)
      X θ hη hη1 hμ hν
    exact ⟨⟨Q.requot d θ s, Q.smooth d θ s hd⟩, ⟨hd, θ, s, rfl⟩,
      hs.le.trans (Q.ratio d θ s hd)⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ξ) (by linarith : (1 : ℝ) < 1 + κ)
  have hn' : 1 < (1 + κ) ^ n * ξ := by
    rw [div_lt_iff₀ hξ0] at hn; linarith
  obtain ⟨m, -, ⟨d, hd⟩, hR, hgood, hgain⟩ :=
    exists_terminal_reachIn Q.SStep bad P hκ.le hP1 hstep n ⟨d₀, hd₀⟩
      ξ hξ0.le hξ hn'
  have hspec : ∀ φ, η ≤ ‖relHat X d.wt φ‖ → η / 2 ≤ ‖nrmHat d.wt φ‖ := by
    intro φ hφ
    by_contra hlt
    exact hgood ⟨φ, hφ, lt_of_not_ge hlt⟩
  exact ⟨m, d, Q.reachIn_val m _ _ hR, hd, hgain,
    FormCoordQ.reachIn_size Q hK m d₀ d (Q.reachIn_val m _ _ hR),
    (iter_count_le m hξ0 hκ hκ1 (hgain.trans (hP1 _))).2, hspec, fun φ hφ =>
    (GData.ofForm d).final_radius hd hε0 hε1 hεν hη hc0 hc1 hc φ
      (hspec φ hφ)⟩

end

end Erdos142Lean.CapSet.BigJump
