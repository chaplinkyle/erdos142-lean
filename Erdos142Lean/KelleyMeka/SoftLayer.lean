/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.ZoomStep

/-!
# Soft layers: self-convolution zoom windows, the order-2m Rudin count, Mehler rate on He₂
(`BIGJUMP_GENERAL.md` §93)

* `autoc_selfconv_eq`, `autoc_selfconv_ge`: against a self-correlation window `w ∘ w`, the
  autocorrelation of `u` is a sum of squares, `Σ_e (Σ_s u(s) w(s+e))²`, hence at least
  `(Σu)²(Σw)²/|G|`. So a zoom onto a window of the form `w ∘ w` (theta windows are) never loses
  against any background: the background factor of the zoom gain is `≥ 1`.
* `perm_count_le`: `Σ_f Σ_g [g is a rearrangement of f] Π_r e(f r) ≤ m! · (Σ e)^m` for `e ≥ 0`.
* `window_moment_le`: if the only solutions of `ψ_j + Σ_r χ_{f r} = Σ_r χ_{g r}` are `j = j₀` with
  `g` a rearrangement of `f` (dissociativity relative to the window spectrum at order `m`), then
  `‖Σ_x W(x) |Σ_i c_i χ_i(x)|^{2m}‖ ≤ |G| · ‖a_{j₀}‖ · m! · (Σ_i ‖c_i‖²)^m`. This is the Rudin-type
  moment bound, the counting step of a local Chang lemma relative to theta windows.
* `he2_rate_le`: `1 - exp(-2kb) ≤ 2kb`, the Mehler rate of a degree-`k` He₂ footprint.
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Selfconv

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem autoc_selfconv_eq (u w : G → ℝ) :
    ∑ t, (∑ x, u x * u (x + t)) * (∑ y, w y * w (y + t)) =
      ∑ e, (∑ s, u s * w (s + e)) ^ 2 := by
  have hL : ∀ t, (∑ x, u x * u (x + t)) * (∑ y, w y * w (y + t)) =
      ∑ x, ∑ e, u x * u (x + t) * (w (x + e) * w (x + e + t)) := by
    intro t
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun e => rfl).symm
  have hR : ∀ e, (∑ s, u s * w (s + e)) ^ 2 =
      ∑ s, ∑ t, u s * u (s + t) * (w (s + e) * w (s + t + e)) := by
    intro e
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Fintype.sum_equiv (Equiv.addLeft s) _ _ fun t => rfl]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_addLeft]
    ring_nf
  simp_rw [hL, hR]
  calc ∑ t, ∑ x, ∑ e, u x * u (x + t) * (w (x + e) * w (x + e + t))
      = ∑ x, ∑ t, ∑ e, u x * u (x + t) * (w (x + e) * w (x + e + t)) := Finset.sum_comm
    _ = ∑ x, ∑ e, ∑ t, u x * u (x + t) * (w (x + e) * w (x + e + t)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ e, ∑ x, ∑ t, u x * u (x + t) * (w (x + e) * w (x + e + t)) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun t _ => ?_
        rw [add_right_comm x e t]

theorem autoc_selfconv_ge (u w : G → ℝ) :
    (∑ x, u x) ^ 2 * (∑ y, w y) ^ 2 ≤
      (Fintype.card G : ℝ) * ∑ t, (∑ x, u x * u (x + t)) * (∑ y, w y * w (y + t)) := by
  rw [autoc_selfconv_eq]
  have hsum : ∑ e, ∑ s, u s * w (s + e) = (∑ x, u x) * ∑ y, w y := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft s) (fun e => w (s + e)) w fun e => rfl
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset G))
    (f := fun e => ∑ s, u s * w (s + e))
  rw [hsum, Finset.card_univ] at this
  calc (∑ x, u x) ^ 2 * (∑ y, w y) ^ 2 = ((∑ x, u x) * ∑ y, w y) ^ 2 := by ring
    _ ≤ _ := this

end Selfconv

section Count

variable {κ : Type*} [Fintype κ]

theorem perm_count_le (m : ℕ) (e : κ → ℝ) (he : ∀ i, 0 ≤ e i) [DecidableEq κ] :
    ∑ f : Fin m → κ, ∑ g : Fin m → κ,
      (if ∃ σ : Equiv.Perm (Fin m), g = f ∘ σ then ∏ r, e (f r) else 0) ≤
        (m.factorial : ℝ) * (∑ i, e i) ^ m := by
  classical
  have hf : ∀ f : Fin m → κ, ∑ g : Fin m → κ,
      (if ∃ σ : Equiv.Perm (Fin m), g = f ∘ σ then ∏ r, e (f r) else 0) ≤
        (m.factorial : ℝ) * ∏ r, e (f r) := by
    intro f
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun r _ => he _)
    have hsub : univ.filter (fun g : Fin m → κ => ∃ σ : Equiv.Perm (Fin m), g = f ∘ σ) ⊆
        univ.image (fun σ : Equiv.Perm (Fin m) => f ∘ σ) := by
      intro g hg
      obtain ⟨σ, hσ⟩ := (Finset.mem_filter.1 hg).2
      exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, hσ.symm⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hc
    exact_mod_cast hc
  calc _ ≤ ∑ f : Fin m → κ, (m.factorial : ℝ) * ∏ r, e (f r) := Finset.sum_le_sum fun f _ => hf f
    _ = (m.factorial : ℝ) * (∑ i, e i) ^ m := by
      rw [← Finset.mul_sum, ← Fin.prod_const, Finset.prod_univ_sum]
      simp

end Count

section Moment

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem window_moment_le (a : ι → ℂ) (ψ : ι → AddChar G ℂ) (c : κ → ℂ)
    (χ : κ → AddChar G ℂ) (m : ℕ) (j₀ : ι)
    (hd : ∀ j (f g : Fin m → κ), ψ j + (∑ r, χ (f r)) - (∑ r, χ (g r)) = 0 →
      j = j₀ ∧ ∃ σ : Equiv.Perm (Fin m), g = f ∘ σ) :
    ‖∑ x, (∑ j, a j * ψ j x) * ((∑ i, c i * χ i x) ^ m *
        (starRingEnd ℂ) ((∑ i, c i * χ i x) ^ m))‖ ≤
      (Fintype.card G : ℝ) * ‖a j₀‖ * ((m.factorial : ℝ) * (∑ i, ‖c i‖ ^ 2) ^ m) := by
  classical
  rw [window_moment_expand, norm_mul, Complex.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hterm : ∀ j (f g : Fin m → κ),
      ‖(if ψ j + (∑ r, χ (f r)) - (∑ r, χ (g r)) = 0 then
          a j * (∏ r, c (f r)) * (starRingEnd ℂ) (∏ r, c (g r)) else 0)‖ ≤
        if j = j₀ then
          (if ∃ σ : Equiv.Perm (Fin m), g = f ∘ σ then ‖a j₀‖ * ∏ r, ‖c (f r)‖ ^ 2 else 0)
        else 0 := by
    intro j f g
    split_ifs with h1 h2 h3 h3 h2
    · obtain ⟨σ, hσ⟩ := h3
      subst h2
      rw [norm_mul, norm_mul, Complex.norm_conj, hσ, norm_prod, norm_prod]
      have : ∏ r, ‖c ((f ∘ σ) r)‖ = ∏ r, ‖c (f r)‖ :=
        Equiv.prod_comp σ (fun r => ‖c (f r)‖)
      rw [this, mul_assoc, ← Finset.prod_mul_distrib]
      simp [sq]
    all_goals first
      | exact absurd (hd j f g ‹_›).2 ‹_›
      | exact absurd (hd j f g ‹_›).1 ‹_›
      | (simp only [norm_zero]; positivity)
  calc ‖∑ j, ∑ f : Fin m → κ, ∑ g : Fin m → κ, _‖
      ≤ ∑ j, ∑ f : Fin m → κ, ∑ g : Fin m → κ,
          (if j = j₀ then
            (if ∃ σ : Equiv.Perm (Fin m), g = f ∘ σ then ‖a j₀‖ * ∏ r, ‖c (f r)‖ ^ 2 else 0)
          else 0) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => hterm j f g)
    _ = ‖a j₀‖ * ∑ f : Fin m → κ, ∑ g : Fin m → κ,
          (if ∃ σ : Equiv.Perm (Fin m), g = f ∘ σ then ∏ r, ‖c (f r)‖ ^ 2 else 0) := by
        rw [Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj]) (by simp)]
        simp only [if_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
        split_ifs <;> simp
    _ ≤ ‖a j₀‖ * ((m.factorial : ℝ) * (∑ i, ‖c i‖ ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_left (perm_count_le m (fun i => ‖c i‖ ^ 2) fun i => by positivity)
          (norm_nonneg _)

end Moment

theorem he2_rate_le (k : ℕ) (b : ℝ) : 1 - Real.exp (-(2 * k * b)) ≤ 2 * k * b := by
  linarith [Real.add_one_le_exp (-(2 * k * b))]

end Erdos142Lean.KelleyMeka
