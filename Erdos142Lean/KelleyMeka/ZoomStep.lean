/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.Scheduler

/-!
# Zoom steps, the deficit identity, and the order-2m window moment
(`BIGJUMP_GENERAL.md` §92)

* `exists_point_increment`: for weights `u ≥ 0` with positive mass and any window `w`, some
  point `p` of the support of `u` has local mass `Σ_y w(y)u(p+y)` at least the `u`-average
  `Σ_x u(x) Σ_y w(y) u(x+y) / Σ u`. With `w` a narrow window this is the zoom step: the
  autocorrelation of `A` on a narrow window is realised as a density on a translate of that window.
* `deficit_in_trilinear`, `deficit_trilinear_nonpos`: if `Λ = α³ + P + T` and
  `Λ ≤ (1 - ε)α³`, then `T ≤ -εα³ - P`; with a nonnegative pair part `P`
  (`pd_quadratic_nonneg`), `T ≤ -εα³`. A 3AP deficit lives in the trilinear term.
* `char_pow_expand`: `(Σ_i c_i χ_i(x))^m = Σ_{f : Fin m → κ} (Π_r c_{f r}) · (Σ_r χ_{f r})(x)`.
* `window_moment_expand`: the `2m`-th moment of a character sum against a window
  `Σ_m a_m ψ_m` is `|G|` times the sum over `(m, f, g)` with `ψ_m + Σ_r χ_{f r} = Σ_r χ_{g r}`. This
  is the expansion behind a Rudin-type bound for sets dissociated relative to the window spectrum,
  i.e. the order-`2m` core of a local Chang lemma relative to theta windows.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Zoom

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem exists_point_increment (u w : G → ℝ) (hu : ∀ x, 0 ≤ u x) (hpos : 0 < ∑ x, u x) :
    ∃ p, 0 < u p ∧
      ∑ x, u x * ∑ y, w y * u (x + y) ≤ (∑ x, u x) * ∑ y, w y * u (p + y) := by
  classical
  set s := univ.filter (fun x => 0 < u x) with hs
  have hne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∀ x, u x = 0 := fun x => by
      by_contra hx
      have hx' : x ∈ s := by
        rw [hs, Finset.mem_filter]; exact ⟨Finset.mem_univ _, lt_of_le_of_ne (hu x) (Ne.symm hx)⟩
      rw [h] at hx'; exact absurd hx' (Finset.notMem_empty _)
    simp [this] at hpos
  obtain ⟨p, hp, hmax⟩ := s.exists_max_image (fun x => ∑ y, w y * u (x + y)) hne
  refine ⟨p, (Finset.mem_filter.1 hp).2, ?_⟩
  have hsupp : ∀ f : G → ℝ, ∑ x, u x * f x = ∑ x ∈ s, u x * f x := by
    intro f
    rw [hs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rfl
    · have : u x = 0 := le_antisymm (not_lt.1 h) (hu x)
      simp [this]
  rw [hsupp (fun x => ∑ y, w y * u (x + y))]
  have hsum : ∑ x, u x = ∑ x ∈ s, u x := by
    have := hsupp (fun _ => 1); simpa using this
  rw [hsum, Finset.sum_mul]
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hmax x hx) (hu x)

end Zoom

theorem deficit_in_trilinear (Λ α3 P T ε : ℝ) (hΛ : Λ = α3 + P + T)
    (hdef : Λ ≤ (1 - ε) * α3) : T ≤ -(ε * α3) - P := by
  linarith

theorem deficit_trilinear_nonpos (Λ α3 P T ε : ℝ) (hΛ : Λ = α3 + P + T) (hP : 0 ≤ P)
    (hdef : Λ ≤ (1 - ε) * α3) : T ≤ -(ε * α3) := by
  linarith [deficit_in_trilinear Λ α3 P T ε hΛ hdef]

section Moment

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype G] in
theorem char_pow_expand (c : κ → ℂ) (χ : κ → AddChar G ℂ) (m : ℕ) (x : G) :
    (∑ i, c i * χ i x) ^ m = ∑ f : Fin m → κ, (∏ r, c (f r)) * (∑ r, χ (f r)) x := by
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  refine Finset.sum_congr (by simp) fun f _ => ?_
  rw [Finset.prod_mul_distrib, AddChar.sum_apply]

theorem window_moment_expand (a : ι → ℂ) (ψ : ι → AddChar G ℂ) (c : κ → ℂ)
    (χ : κ → AddChar G ℂ) (m : ℕ) [DecidableEq (AddChar G ℂ)] :
    ∑ x, (∑ j, a j * ψ j x) * ((∑ i, c i * χ i x) ^ m * (starRingEnd ℂ) ((∑ i, c i * χ i x) ^ m)) =
      (Fintype.card G : ℂ) * ∑ j, ∑ f : Fin m → κ, ∑ g : Fin m → κ,
        if ψ j + (∑ r, χ (f r)) - (∑ r, χ (g r)) = 0 then
          a j * (∏ r, c (f r)) * (starRingEnd ℂ) (∏ r, c (g r)) else 0 := by
  have h := window_parseval_expand a ψ (fun f : Fin m → κ => ∏ r, c (f r))
    (fun f => ∑ r, χ (f r))
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [char_pow_expand]

end Moment

end Erdos142Lean.KelleyMeka
