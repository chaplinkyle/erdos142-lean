/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.ThetaWindow

/-!
# Three-term progression forms: pair constraints, product sets, positive pair terms
(`BIGJUMP_GENERAL.md` §90)

For `u : G → ℝ` (an indicator or weight) write `ap3 u = Σ_x Σ_t u(x) u(x+t) u(x+t+t)` and
`autoc u t = Σ_x u(x) u(x+t)`.

* `pair_sum_le_pointwise`, `pair_sum_le`: for `0 ≤ u ≤ 1`,
  `autoc u t + autoc u (t+t) ≤ Σ u + Σ_x u(x)u(x+t)u(x+t+t)`. So for a 3AP-free set
  `|A ∩ (A − t)| + |A ∩ (A − 2t)| ≤ |A|` at every step `t ≠ 0`: a 3AP-free set cannot be close to
  invariant under small steps.
* `ap3_prod`, `autoc_prod`: for a product weight `u(x) = u₁(x.1) u₂(x.2)` on `G₁ × G₂`, both forms
  factor. `ap3_of_free`: a `0/1` indicator with no nontrivial 3APs has `ap3 u = Σ u`. Together these
  give the *transplant*: `A = A₁ × R` with `R` 3AP-free has `ap3 = ap3(A₁)·|R|` while its
  autocorrelation is `autoc(A₁) ⊗ autoc(R)`.
* `three_point_expand`: `Σ p (a+u)(b+v)(c+w)` expanded into the mean term, the three pair terms
  and the trilinear term.
* `pd_quadratic_nonneg`: `Σ_x Σ_z f(x) f(z) k(x − z)` is a nonnegative real when `k` has
  nonnegative Fourier coefficients (`PosChar`). So the pair terms of a 3AP form over steps drawn
  from a positive-definite (theta) window are `≥ 0`.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section AP3

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The three-term progression form. -/
def ap3 (u : G → ℝ) : ℝ := ∑ x, ∑ t, u x * u (x + t) * u (x + t + t)

/-- The autocorrelation at step `t`. -/
def autoc (u : G → ℝ) (t : G) : ℝ := ∑ x, u x * u (x + t)

omit [AddCommGroup G] [Fintype G] in
theorem pair_sum_le_pointwise (a b c : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hc : c ≤ 1) :
    a * b + a * c ≤ a + a * b * c := by
  nlinarith [mul_nonneg ha (mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hc))]

theorem pair_sum_le (u : G → ℝ) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) (t : G) :
    autoc u t + autoc u (t + t) ≤ ∑ x, u x + ∑ x, u x * u (x + t) * u (x + t + t) := by
  unfold autoc
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← add_assoc x t t]
  exact pair_sum_le_pointwise _ _ _ (hu0 x) (hu1 _) (hu1 _)

theorem ap3_of_free (u : G → ℝ) (h01 : ∀ x, u x = 0 ∨ u x = 1)
    (hfree : ∀ x t, t ≠ 0 → u x * u (x + t) * u (x + t + t) = 0) :
    ap3 u = ∑ x, u x := by
  unfold ap3
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (0 : G)]
  · simp only [add_zero]
    rcases h01 x with h | h <;> rw [h] <;> ring
  · intro t _ ht; exact hfree x t ht
  · intro h; exact absurd (Finset.mem_univ _) h

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem ap3_prod (u₁ : G → ℝ) (u₂ : H → ℝ) :
    ap3 (fun x : G × H => u₁ x.1 * u₂ x.2) = ap3 u₁ * ap3 u₂ := by
  unfold ap3
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
  simp only [Prod.fst_add, Prod.snd_add]
  ring

theorem autoc_prod (u₁ : G → ℝ) (u₂ : H → ℝ) (t : G × H) :
    autoc (fun x : G × H => u₁ x.1 * u₂ x.2) t = autoc u₁ t.1 * autoc u₂ t.2 := by
  unfold autoc
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- The transplant: crossing with a 3AP-free factor multiplies the 3AP form by `|R|` only. -/
theorem ap3_transplant (u₁ : G → ℝ) (u₂ : H → ℝ) (h01 : ∀ y, u₂ y = 0 ∨ u₂ y = 1)
    (hfree : ∀ y t, t ≠ 0 → u₂ y * u₂ (y + t) * u₂ (y + t + t) = 0) :
    ap3 (fun x : G × H => u₁ x.1 * u₂ x.2) = ap3 u₁ * ∑ y, u₂ y := by
  rw [ap3_prod, ap3_of_free u₂ h01 hfree]

end AP3

section Expand

variable {Ω : Type*} [Fintype Ω]

theorem three_point_expand (p u v w : Ω → ℝ) (a b c : ℝ) :
    ∑ x, p x * (a + u x) * (b + v x) * (c + w x) =
      a * b * c * ∑ x, p x + a * b * ∑ x, p x * w x + a * c * ∑ x, p x * v x +
        b * c * ∑ x, p x * u x + a * ∑ x, p x * v x * w x + b * ∑ x, p x * u x * w x +
        c * ∑ x, p x * u x * v x + ∑ x, p x * u x * v x * w x := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

end Expand

section PD

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem pd_quadratic_nonneg {k : G → ℂ} (hk : PosChar k) (f : G → ℝ) :
    (∑ x, ∑ z, (f x : ℂ) * f z * k (x - z)).im = 0 ∧
      0 ≤ (∑ x, ∑ z, (f x : ℂ) * f z * k (x - z)).re := by
  obtain ⟨ι, _, χ, c, hc, he⟩ := hk
  have hpt : ∀ x z, (f x : ℂ) * f z * k (x - z) =
      ∑ i, (c i : ℂ) * (((f x : ℂ) * χ i x) * (starRingEnd ℂ) ((f z : ℂ) * χ i z)) := by
    intro x z
    rw [he, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, map_mul,
      Complex.conj_ofReal]
    ring
  have key : ∑ x, ∑ z, (f x : ℂ) * f z * k (x - z) =
      ∑ i, (((c i * Complex.normSq (∑ x, (f x : ℂ) * χ i x)) : ℝ) : ℂ) := by
    have hi : ∀ i, (((c i * Complex.normSq (∑ x, (f x : ℂ) * χ i x)) : ℝ) : ℂ) =
        ∑ x, ∑ z, (c i : ℂ) * (((f x : ℂ) * χ i x) * (starRingEnd ℂ) ((f z : ℂ) * χ i z)) := by
      intro i
      rw [Complex.ofReal_mul, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
    simp_rw [hi, hpt]
    exact (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
  rw [key, ← Complex.ofReal_sum, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (Complex.normSq_nonneg _)⟩

end PD

end Erdos142Lean.KelleyMeka
