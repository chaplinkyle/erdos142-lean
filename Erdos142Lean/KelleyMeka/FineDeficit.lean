/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.SmoothSift

/-!
# Fine deficits, the concentration branch, symmetric sifting, and the PD error bound
(`BIGJUMP_GENERAL.md` §95)

* `ap3w_telescope`: `Λ(f,f,f) − Λ(g,g,g) = Λ(f−g,f,f) + Λ(g,f−g,f) + Λ(g,g,f−g)`. This splits
  the 3AP deficit into the smooth part `g = 1_A ∗ W_t` and three terms carrying the fine part.
* `ap3_le_sup_mul_sq`: for `0 ≤ g ≤ m`, `Σ_x Σ_t g(x)g(x+t)g(x+2t) ≤ m·(Σ g)²`. A 3AP surplus
  of the smoothed function forces `‖g‖_∞ ≥ (surplus)·α`: a dense translate of `W_t` (zoom).
* `drc_moment`: `|G|·Σ_x (g∘g)(x)^p = Σ_{s ∈ G^p} (Σ_y Π_i g(y + s_i))²`. Dependent random
  choice for a function `g`: the sifted functions `g_s = Π_i g(· + s_i)` appear symmetrically,
  so almost periodicity must handle `g_s ∘ g_s`, which is positive definite.
* `multiplier_le'`, `pd_error_le`: for nonnegative spectral weights `a_ξ`, Gaussian
  multipliers and `|c_ξ| ≤ C` (e.g. `c = 1̂_S`, `C = μ(S)`),
  `|Σ a_ξ e^{−2tq}(1 − e^{−bq}) c_ξ| ≤ C·(b/t)·Σ a_ξ e^{−tq}`. No positive-definite majorant
  of `1_S` is needed; the price is the energy `Σ a_ξ e^{−tq}` at scale `t/2`.
* `energy_le_sup`: `Σ u² ≤ m·Σ u` for `0 ≤ u ≤ m` (large energy forces a large value).
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Tele

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem ap3w_telescope (w f g : G → ℝ) :
    ap3w w f f f - ap3w w g g g =
      ap3w w (f - g) f f + ap3w w g (f - g) f + ap3w w g g (f - g) := by
  unfold ap3w
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem ap3_le_sup_mul_sq (g : G → ℝ) (m : ℝ) (hg : ∀ x, 0 ≤ g x) (hm : ∀ x, g x ≤ m) :
    ∑ x, ∑ t, g x * g (x + t) * g (x + t + t) ≤ m * (∑ x, g x) ^ 2 := by
  have hrow : ∀ x, ∑ t, g x * g (x + t) * g (x + t + t) ≤ m * (g x * ∑ y, g y) := by
    intro x
    have hs : ∑ t, g (x + t) = ∑ y, g y := Fintype.sum_equiv (Equiv.addLeft x) _ _ fun t => rfl
    calc ∑ t, g x * g (x + t) * g (x + t + t) ≤ ∑ t, g x * g (x + t) * m :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (hm _) (mul_nonneg (hg x) (hg _))
      _ = m * (g x * ∑ t, g (x + t)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ = m * (g x * ∑ y, g y) := by rw [hs]
  calc _ ≤ ∑ x, m * (g x * ∑ y, g y) := Finset.sum_le_sum fun x _ => hrow x
    _ = m * (∑ x, g x) ^ 2 := by rw [← Finset.mul_sum, ← Finset.sum_mul, sq]

theorem drc_moment (g : G → ℝ) (p : ℕ) :
    (Fintype.card G : ℝ) * ∑ x, (∑ y, g y * g (y + x)) ^ p =
      ∑ s : Fin p → G, (∑ y, ∏ i, g (y + s i)) ^ 2 := by
  have hL : ∀ x, (∑ y, g y * g (y + x)) ^ p =
      ∑ u : Fin p → G, (∏ i, g (u i)) * ∏ i, g (u i + x) := by
    intro x
    rw [← Fin.prod_const, Finset.prod_univ_sum]
    exact Finset.sum_congr (by simp) fun u _ => Finset.prod_mul_distrib
  have hR : ∑ s : Fin p → G, (∑ y, ∏ i, g (y + s i)) ^ 2 =
      ∑ _y : G, ∑ x : G, ∑ u : Fin p → G, (∏ i, g (u i)) * ∏ i, g (u i + x) := by
    calc ∑ s : Fin p → G, (∑ y, ∏ i, g (y + s i)) ^ 2
        = ∑ s : Fin p → G, ∑ y, ∑ z, (∏ i, g (y + s i)) * ∏ i, g (z + s i) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ y, ∑ s : Fin p → G, ∑ z, (∏ i, g (y + s i)) * ∏ i, g (z + s i) := Finset.sum_comm
      _ = ∑ y, ∑ z, ∑ s : Fin p → G, (∏ i, g (y + s i)) * ∏ i, g (z + s i) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ y, ∑ z, ∑ u : Fin p → G, (∏ i, g (u i)) * ∏ i, g (u i + (z - y)) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.addLeft y) _ _ fun s => ?_
          simp only [Equiv.piCongrRight_apply, Equiv.coe_addLeft, Pi.map_apply]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 1
          abel
      _ = ∑ _y : G, ∑ x : G, ∑ u : Fin p → G, (∏ i, g (u i)) * ∏ i, g (u i + x) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun z => rfl
  rw [hR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ => hL x

end Tele

theorem multiplier_le' (b t q : ℝ) (hb : 0 ≤ b) (ht : 0 < t) :
    (1 - Real.exp (-(b * q))) * Real.exp (-(2 * t * q)) ≤ b / t * Real.exp (-(t * q)) := by
  have h1 : 1 - Real.exp (-(b * q)) ≤ b * q := by
    linarith [Real.add_one_le_exp (-(b * q))]
  have h2 : t * q ≤ Real.exp (t * q) := by linarith [Real.add_one_le_exp (t * q)]
  have h0 : 0 ≤ Real.exp (-(2 * t * q)) := (Real.exp_pos _).le
  have hbt : 0 ≤ b / t := div_nonneg hb ht.le
  have he : Real.exp (t * q) * Real.exp (-(2 * t * q)) = Real.exp (-(t * q)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 - Real.exp (-(b * q))) * Real.exp (-(2 * t * q))
      ≤ b * q * Real.exp (-(2 * t * q)) := mul_le_mul_of_nonneg_right h1 h0
    _ = b / t * (t * q) * Real.exp (-(2 * t * q)) := by field_simp
    _ ≤ b / t * Real.exp (t * q) * Real.exp (-(2 * t * q)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hbt) h0
    _ = b / t * Real.exp (-(t * q)) := by rw [mul_assoc, he]

theorem pd_error_le {ι : Type*} (s : Finset ι) (a q c : ι → ℝ) (b t C : ℝ) (hb : 0 ≤ b)
    (ht : 0 < t) (ha : ∀ i, 0 ≤ a i) (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, |c i| ≤ C) :
    |∑ i ∈ s, a i * Real.exp (-(2 * t * q i)) * (1 - Real.exp (-(b * q i))) * c i| ≤
      C * (b / t) * ∑ i ∈ s, a i * Real.exp (-(t * q i)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm0 : 0 ≤ 1 - Real.exp (-(b * q i)) := by
    have : Real.exp (-(b * q i)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hq i])
    linarith
  have hw : 0 ≤ a i * Real.exp (-(2 * t * q i)) * (1 - Real.exp (-(b * q i))) :=
    mul_nonneg (mul_nonneg (ha i) (Real.exp_pos _).le) hm0
  rw [abs_mul, abs_of_nonneg hw]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hc i)
  calc a i * Real.exp (-(2 * t * q i)) * (1 - Real.exp (-(b * q i))) * |c i|
      ≤ a i * Real.exp (-(2 * t * q i)) * (1 - Real.exp (-(b * q i))) * C :=
        mul_le_mul_of_nonneg_left (hc i) hw
    _ = C * (a i * ((1 - Real.exp (-(b * q i))) * Real.exp (-(2 * t * q i)))) := by ring
    _ ≤ C * (a i * (b / t * Real.exp (-(t * q i)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (multiplier_le' b t (q i) hb ht)
          (ha i)) hC
    _ = C * (b / t) * (a i * Real.exp (-(t * q i))) := by ring

theorem energy_le_sup {ι : Type*} (s : Finset ι) (u : ι → ℝ) (m : ℝ) (hu : ∀ i, 0 ≤ u i)
    (hm : ∀ i, u i ≤ m) : ∑ i ∈ s, u i ^ 2 ≤ m * ∑ i ∈ s, u i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hm i) (hu i)

end Erdos142Lean.KelleyMeka
