/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.FineDeficit

/-!
# The sifting identity, flat functions have no deficit, and scale-mixture regularity
(`BIGJUMP_GENERAL.md` §96)

* `sift_pointwise`: `Σ_{s ∈ G^p} (g_s ∘ g_s)(x) = |G|·(g ∘ g)(x)^p` with `g_s = Π_i g(· + s_i)`.
* `sift_avg`: hence `Σ_s ⟨g_s ∘ g_s, h⟩ = |G|·⟨(g ∘ g)^p, h⟩` for every weight `h`. Averaged over
  the sifting measure, every linear statistic of the sifted correlations (energy at a scale,
  mass on `S`, value at `0`) is a `p`-th moment of `g ∘ g`.
* `pow_sub_pow_le'`: `x^p − y^p ≤ p·x^{p−1}·(x − y)` for `0 ≤ y ≤ x`.
* `l1_of_onesided`, `ap3_flat`: if `0 ≤ g ≤ (1+η)a` with mean `a`, then `Σ|g − a| ≤ 2η·a·|G|` and
  `|Σ_x Σ_t g(x)g(x+t)g(x+2t) − |G|²a³| ≤ 6η(1+η)²a³|G|²`. A 3AP deficit of a function forces
  `‖g‖_∞ ≥ (1 + c·ε)a`: a density increment, with no sifting.
* `mix_shift_ge`: for an antitone weight `π` and `α ≥ 0`,
  `Σ_{u<n} α(u+1)π(u) ≥ Σ_{u≤n} α(u)π(u) − α(0)π(0)`. This is the discrete form of one-sided
  regularity for scale mixtures of theta windows (`θ_s ∗ θ_b = θ_{s+b}`).
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Sift

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem sift_pointwise (g : G → ℝ) (p : ℕ) (x : G) :
    ∑ s : Fin p → G, ∑ y, (∏ i, g (y + s i)) * ∏ i, g (y + x + s i) =
      (Fintype.card G : ℝ) * (∑ y, g y * g (y + x)) ^ p := by
  rw [Finset.sum_comm]
  have hy : ∀ y : G, ∑ s : Fin p → G, (∏ i, g (y + s i)) * ∏ i, g (y + x + s i) =
      (∑ u, g u * g (u + x)) ^ p := by
    intro y
    have h1 : ∀ s : Fin p → G, (∏ i, g (y + s i)) * ∏ i, g (y + x + s i) =
        ∏ i, (g (y + s i) * g (y + s i + x)) := by
      intro s
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [add_right_comm y x]
    simp_rw [h1]
    have hs : ∑ v, g (y + v) * g (y + v + x) = ∑ u, g u * g (u + x) :=
      Fintype.sum_equiv (Equiv.addLeft y) _ _ fun v => rfl
    rw [← hs, ← Fin.prod_const, Finset.prod_univ_sum]
    exact Finset.sum_congr (by simp) fun _ _ => rfl
  simp_rw [hy]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sift_avg (g h : G → ℝ) (p : ℕ) :
    ∑ s : Fin p → G, ∑ x, h x * ∑ y, (∏ i, g (y + s i)) * ∏ i, g (y + x + s i) =
      (Fintype.card G : ℝ) * ∑ x, h x * (∑ y, g y * g (y + x)) ^ p := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, sift_pointwise]
  ring

omit [AddCommGroup G] in
theorem l1_of_onesided (g : G → ℝ) (a η : ℝ) (ha : 0 ≤ a) (hη : 0 ≤ η)
    (hm : ∀ x, g x ≤ (1 + η) * a) (hmean : ∑ x, g x = (Fintype.card G : ℝ) * a) :
    ∑ x, |g x - a| ≤ 2 * η * a * Fintype.card G := by
  have hpt : ∀ x, |g x - a| ≤ 2 * (η * a) - (g x - a) := by
    intro x
    have h1 : g x - a ≤ η * a := by linarith [hm x]
    have h2 : 0 ≤ η * a := mul_nonneg hη ha
    rcases le_or_gt 0 (g x - a) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_neg h]; linarith
  calc ∑ x, |g x - a| ≤ ∑ x, (2 * (η * a) - (g x - a)) := Finset.sum_le_sum fun x _ => hpt x
    _ = 2 * η * a * Fintype.card G := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hmean]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem ap3_flat (g : G → ℝ) (a η : ℝ) (ha : 0 ≤ a) (hη : 0 ≤ η) (hg : ∀ x, 0 ≤ g x)
    (hm : ∀ x, g x ≤ (1 + η) * a) (hmean : ∑ x, g x = (Fintype.card G : ℝ) * a) :
    |∑ x, ∑ t, g x * g (x + t) * g (x + t + t) - (Fintype.card G : ℝ) ^ 2 * a ^ 3| ≤
      6 * η * (1 + η) ^ 2 * a ^ 3 * (Fintype.card G : ℝ) ^ 2 := by
  set M := (1 + η) * a with hM
  set n := (Fintype.card G : ℝ) with hn
  have hM0 : 0 ≤ M := mul_nonneg (by linarith) ha
  have haM : a ≤ M := by rw [hM]; nlinarith
  have hgM : ∀ x, |g x| ≤ M := fun x => by rw [abs_of_nonneg (hg x)]; exact hm x
  have hL := l1_of_onesided g a η ha hη hm hmean
  set L := ∑ x, |g x - a| with hLdef
  have shift : ∀ c : G, ∑ x, |g (x + c) - a| = L :=
    fun c => Fintype.sum_equiv (Equiv.addRight c) _ _ fun x => rfl
  have hsplit : ∑ x, ∑ t, g x * g (x + t) * g (x + t + t) - n ^ 2 * a ^ 3 =
      ∑ x, ∑ t, (g x - a) * g (x + t) * g (x + t + t) +
      ∑ x, ∑ t, a * (g (x + t) - a) * g (x + t + t) +
      ∑ x, ∑ t, a * a * (g (x + t + t) - a) := by
    have hc : n ^ 2 * a ^ 3 = ∑ _x : G, ∑ _t : G, a * a * a := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]; ring
    rw [hc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  have b1 : |∑ x, ∑ t, (g x - a) * g (x + t) * g (x + t + t)| ≤ M ^ 2 * n * L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |∑ t, (g x - a) * g (x + t) * g (x + t + t)|
        ≤ ∑ x, ∑ _t : G, |g x - a| * M ^ 2 := by
          refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_mul, sq, ← mul_assoc]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hgM _) (abs_nonneg _)) (hgM _)
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) hM0)
      _ = M ^ 2 * n * L := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hLdef, Finset.mul_sum, hn]
          exact Finset.sum_congr rfl fun x _ => by ring
  have b2 : |∑ x, ∑ t, a * (g (x + t) - a) * g (x + t + t)| ≤ M ^ 2 * n * L := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |∑ t, a * (g (x + t) - a) * g (x + t + t)|
        ≤ ∑ x, ∑ t, M ^ 2 * |g (x + t) - a| := by
          refine Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha]
          calc a * |g (x + t) - a| * |g (x + t + t)| ≤ M * |g (x + t) - a| * M :=
                mul_le_mul (mul_le_mul_of_nonneg_right haM (abs_nonneg _)) (hgM _)
                  (abs_nonneg _) (mul_nonneg hM0 (abs_nonneg _))
            _ = M ^ 2 * |g (x + t) - a| := by ring
      _ = M ^ 2 * n * L := by
          simp_rw [← Finset.mul_sum]
          have : ∀ x : G, ∑ t, |g (x + t) - a| = L := fun x =>
            Fintype.sum_equiv (Equiv.addLeft x) (fun t => |g (x + t) - a|) _ fun t => rfl
          simp_rw [this]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
          ring
  have b3 : |∑ x, ∑ t, a * a * (g (x + t + t) - a)| ≤ M ^ 2 * n * L := by
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t, |∑ x, a * a * (g (x + t + t) - a)|
        ≤ ∑ t, ∑ x, M ^ 2 * |g (x + (t + t)) - a| := by
          refine Finset.sum_le_sum fun t _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg ha, add_assoc]
          have : a * a ≤ M ^ 2 := by rw [sq]; exact mul_le_mul haM haM ha hM0
          exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = M ^ 2 * n * L := by
          simp_rw [← Finset.mul_sum, shift]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
          ring
  rw [hsplit]
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  calc |∑ x, ∑ t, (g x - a) * g (x + t) * g (x + t + t) +
        ∑ x, ∑ t, a * (g (x + t) - a) * g (x + t + t) +
        ∑ x, ∑ t, a * a * (g (x + t + t) - a)|
      ≤ M ^ 2 * n * L + M ^ 2 * n * L + M ^ 2 * n * L :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)
    _ = 3 * M ^ 2 * n * L := by ring
    _ ≤ 3 * M ^ 2 * n * (2 * η * a * n) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = 6 * η * (1 + η) ^ 2 * a ^ 3 * n ^ 2 := by rw [hM]; ring

end Sift

theorem pow_sub_pow_le' (x y : ℝ) (p : ℕ) (hy : 0 ≤ y) (hxy : y ≤ x) :
    x ^ p - y ^ p ≤ p * x ^ (p - 1) * (x - y) := by
  have h := abs_pow_sub_pow_le x y p
  have hx : 0 ≤ x := hy.trans hxy
  rw [abs_of_nonneg hx, abs_of_nonneg hy, max_eq_left hxy,
    abs_of_nonneg (sub_nonneg.mpr hxy)] at h
  calc x ^ p - y ^ p ≤ |x ^ p - y ^ p| := le_abs_self _
    _ ≤ (x - y) * p * x ^ (p - 1) := h
    _ = p * x ^ (p - 1) * (x - y) := by ring

theorem mix_shift_ge (α π : ℕ → ℝ) (hα : ∀ u, 0 ≤ α u) (hπ : Antitone π) (n : ℕ) :
    ∑ u ∈ Finset.range (n + 1), α u * π u - α 0 * π 0 ≤
      ∑ u ∈ Finset.range n, α (u + 1) * π u := by
  rw [Finset.sum_range_succ', add_sub_cancel_right]
  exact Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (hπ (Nat.le_succ u)) (hα _)

end Erdos142Lean.KelleyMeka
