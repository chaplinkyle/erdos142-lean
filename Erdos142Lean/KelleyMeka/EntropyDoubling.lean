/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.DoublingBarrier
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropic doubling of product measures (`docs/BIGJUMP_GENERAL.md` §73)

Entropic doubling `H(X+Y) − H(X)` (Ruzsa/Tao entropy sumset theory, the currency of the
Gowers–Green–Manners–Tao PFR proofs) for finitely supported weights on a finite abelian group.

* `ent p = Σ_x −p(x) log p(x)`, `prodPmf p q (x,y) = p x · q y`, `conv p q z = Σ_x p x q (z − x)`.
* `ent_prodPmf`: entropy is additive on products of probability vectors.
* `sum_conv`, `conv_prodPmf`: convolution preserves mass and commutes with products.
* `entDoubling_prodPmf`: **entropic doubling is additive over coordinates**. Iterating over the
  `d` coordinates of a product (box-type) ambient, the doubling is `d` times the one-coordinate
  doubling; this is the entropy analogue of the set barrier `pow_doubling_le_card_piFinset_add`.
* `ent_eq_crossEnt_sub_relEnt`, `entDoubling_eq_drift_sub_relEnt`: for any reference `p`,
  `H(r) − H(p) = (E_r[−log p] − E_p[−log p]) − KL(r ‖ p)`, i.e. doubling = log-density *drift*
  minus relative entropy. For a scale-mixture ambient the KL term is `d`-free (data processing)
  while the drift is extensive (§73).
-/

namespace Erdos142Lean.KelleyMeka

open Finset Real

/-- Shannon entropy (in nats) of a weight function on a finite type. -/
noncomputable def ent {α : Type*} [Fintype α] (p : α → ℝ) : ℝ := ∑ x, negMulLog (p x)

/-- Product of two weight functions. -/
def prodPmf {α β : Type*} (p : α → ℝ) (q : β → ℝ) : α × β → ℝ := fun z => p z.1 * q z.2

/-- Convolution of two weight functions on a finite additive group. -/
def conv {G : Type*} [AddCommGroup G] [Fintype G] (p q : G → ℝ) : G → ℝ :=
  fun z => ∑ x, p x * q (z - x)

/-- **Entropy is additive on products** of probability vectors. -/
theorem ent_prodPmf {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ) (q : β → ℝ)
    (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) : ent (prodPmf p q) = ent p + ent q := by
  have h1 : ∀ x, ∑ y, negMulLog (p x * q y) = negMulLog (p x) + p x * ∑ y, negMulLog (q y) := by
    intro x
    simp_rw [negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hq, one_mul]
  unfold ent prodPmf
  simp only [Fintype.sum_prod_type]
  simp_rw [h1]
  rw [sum_add_distrib, ← sum_mul, hp, one_mul]

/-- Convolution multiplies masses. -/
theorem sum_conv {G : Type*} [AddCommGroup G] [Fintype G] (p q : G → ℝ) :
    ∑ z, conv p q z = (∑ x, p x) * ∑ y, q y := by
  unfold conv
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ => rfl

/-- Convolution commutes with products. -/
theorem conv_prodPmf {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
    (p p' : G → ℝ) (q q' : H → ℝ) :
    conv (prodPmf p q) (prodPmf p' q') = prodPmf (conv p p') (conv q q') := by
  funext z
  unfold conv prodPmf
  simp only [Fintype.sum_prod_type, Prod.fst_sub, Prod.snd_sub]
  rw [sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- **Entropic doubling is additive over coordinates.** For probability vectors,
`H((X₁,X₂)+(Y₁,Y₂)) − H(X₁,X₂) = (H(X₁+Y₁) − H(X₁)) + (H(X₂+Y₂) − H(X₂))`. -/
theorem entDoubling_prodPmf {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H]
    [Fintype H] (p p' : G → ℝ) (q q' : H → ℝ) (hp : ∑ x, p x = 1) (hp' : ∑ x, p' x = 1)
    (hq : ∑ y, q y = 1) (hq' : ∑ y, q' y = 1) :
    ent (conv (prodPmf p q) (prodPmf p' q')) - ent (prodPmf p q) =
      (ent (conv p p') - ent p) + (ent (conv q q') - ent q) := by
  have hc1 : ∑ z, conv p p' z = 1 := by rw [sum_conv, hp, hp', one_mul]
  have hc2 : ∑ z, conv q q' z = 1 := by rw [sum_conv, hq, hq', one_mul]
  rw [conv_prodPmf, ent_prodPmf _ _ hc1 hc2, ent_prodPmf _ _ hp hq]
  ring

/-- **Entropy = cross-entropy − relative entropy** (for any reference weights `p`):
`H(r) = Σ r(−log p) − Σ r (log r − log p)`. -/
theorem ent_eq_crossEnt_sub_relEnt {α : Type*} [Fintype α] (r p : α → ℝ) :
    ent r = ∑ x, r x * (-log (p x)) - ∑ x, r x * (log (r x) - log (p x)) := by
  unfold ent
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [negMulLog]
  ring

/-- **Doubling = drift − KL.** `H(r) − H(p) = (E_r[−log p] − E_p[−log p]) − KL(r ‖ p)`. -/
theorem entDoubling_eq_drift_sub_relEnt {α : Type*} [Fintype α] (r p : α → ℝ) :
    ent r - ent p = (∑ x, r x * (-log (p x)) - ∑ x, p x * (-log (p x))) -
      ∑ x, r x * (log (r x) - log (p x)) := by
  have hp : ent p = ∑ x, p x * (-log (p x)) := by
    unfold ent
    exact sum_congr rfl fun x _ => by rw [negMulLog]; ring
  rw [ent_eq_crossEnt_sub_relEnt r p, hp]
  ring

end Erdos142Lean.KelleyMeka
