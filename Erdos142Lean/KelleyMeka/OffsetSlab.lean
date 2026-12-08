/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.AlignTail

/-!
# Phase-offset boxes, and a sharper rotation bound

Round 57 (BJ §117). A *phase-offset box* is `offBox Γ c w = {x : ‖γ x - c γ‖ ≤ w γ for γ ∈ Γ}`,
with arbitrary centres `c γ ∈ ℂ`. A slab cut whose kept arc is not centred at the frame's phase
centre leaves such a box.

* `norm_offset_add_le`, `offBox_add_mem`: shifting by a point of `B_Γ(τ)` moves an offset box into
  the offset box with widths `w + τ` (the closure the Kelley–Meka step uses; no symmetry needed);
* `offBox_translate`: if the centres are realised by a point, `c γ = γ y`, the offset box is the
  translate `y + B_Γ(w)` (the offset form of `centred_box_eq`);
* `offBox_sandwich_inner`, `offBox_sandwich_outer`: a point `x⋆` of the box with widths `v ≤ w`
  gives `x⋆ + B_Γ(w - v) ⊆ offBox Γ c w ⊆ x⋆ + B_Γ(w + v)`;
* `shift_overlap_ge`: the regularity transfer `|S ∩ (K - x)| ≥ |S| - κ|K|` for any finite sets
  `S ⊆ K ⊆ K⁺` with `K + x ⊆ K⁺` and `|K⁺| ≤ (1 + κ)|K|` (the form used by `RelativeStep2`, with
  the frame replaced by any set, for example an offset box);
* `exists_large_of_rotation_re`: if `X ≤ ‖Σ v_t z_t‖` and every rotation has
  `Σ |Re(ω z_t)| ≤ S`, some `|v_t| ≥ X / S` (with `z_t = e(t/B)`, `S ≈ 2B/π`, this improves the
  round-55 bound `X/|T|` by the factor `π/2`);
* `offBox_sub_mem`: differences of offset-box points lie in the centred `B_Γ(2w)`;
* `kappa_accum`, `repairs_le_budget`: regularity defects accumulate additively when the
  boundary-layer factor is at most `1`, and the repairs then fit a hybrid budget;
* `exists_neg_of_antiperiodic`: an antiperiodic family (`v(σ t) = -v t`) with a large entry has an
  entry `≤ -c` (a half-circle arc and its complement carry opposite signed masses).
-/

namespace Erdos142Lean.KelleyMeka.OffsetSlab

open Finset Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The phase-offset box. -/
noncomputable def offBox (Γ : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ)
    (w : AddChar G ℂ → ℝ) : Finset G := by
  classical exact univ.filter fun x => ∀ γ ∈ Γ, ‖γ x - c γ‖ ≤ w γ

theorem mem_offBox {Γ : Finset (AddChar G ℂ)} {c : AddChar G ℂ → ℂ} {w : AddChar G ℂ → ℝ}
    {x : G} : x ∈ offBox Γ c w ↔ ∀ γ ∈ Γ, ‖γ x - c γ‖ ≤ w γ := by
  classical
  unfold offBox; simp

omit [Fintype G] in
theorem norm_offset_add_le [Finite G] (γ : AddChar G ℂ) (c : ℂ) (x e : G) :
    ‖γ (x + e) - c‖ ≤ ‖γ x - c‖ + ‖γ e - 1‖ := by
  rw [AddChar.map_add_eq_mul]
  calc ‖γ x * γ e - c‖ = ‖γ x * (γ e - 1) + (γ x - c)‖ := by ring_nf
    _ ≤ ‖γ x * (γ e - 1)‖ + ‖γ x - c‖ := norm_add_le _ _
    _ = ‖γ x - c‖ + ‖γ e - 1‖ := by rw [norm_mul, norm_char, one_mul, add_comm]

theorem offBox_add_mem {Γ : Finset (AddChar G ℂ)} {c : AddChar G ℂ → ℂ}
    {w τ : AddChar G ℂ → ℝ} {x e : G} (hx : x ∈ offBox Γ c w) (he : e ∈ bohrW Γ τ) :
    x + e ∈ offBox Γ c (w + τ) := by
  rw [mem_offBox] at hx ⊢; rw [mem_bohrW] at he
  intro γ hγ
  exact (norm_offset_add_le γ (c γ) x e).trans (by simpa using add_le_add (hx γ hγ) (he γ hγ))

theorem offBox_translate [DecidableEq G] (Γ : Finset (AddChar G ℂ)) (w : AddChar G ℂ → ℝ)
    (y : G) : offBox Γ (fun γ => γ y) w = (bohrW Γ w).image (y + ·) := by
  ext x
  simp only [mem_offBox, mem_image, mem_bohrW]
  constructor
  · intro h
    refine ⟨x - y, fun γ hγ => ?_, by abel⟩
    have := h γ hγ
    rwa [AddChar.map_sub_eq_div, div_sub_one (char_ne_zero γ y), norm_div, norm_char, div_one]
  · rintro ⟨z, hz, rfl⟩ γ hγ
    rw [AddChar.map_add_eq_mul,
      show γ y * γ z - γ y = γ y * (γ z - 1) by ring, norm_mul, norm_char, one_mul]
    exact hz γ hγ

theorem offBox_sandwich_inner [DecidableEq G] {Γ : Finset (AddChar G ℂ)}
    {c : AddChar G ℂ → ℂ} {v w : AddChar G ℂ → ℝ} {y : G} (hy : y ∈ offBox Γ c v) :
    (bohrW Γ (w - v)).image (y + ·) ⊆ offBox Γ c w := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
  have := offBox_add_mem hy hz
  rw [mem_offBox] at this ⊢
  intro γ hγ; simpa using this γ hγ

theorem offBox_sandwich_outer [DecidableEq G] {Γ : Finset (AddChar G ℂ)}
    {c : AddChar G ℂ → ℂ} {v w : AddChar G ℂ → ℝ} {y : G} (hy : y ∈ offBox Γ c v) :
    offBox Γ c w ⊆ (bohrW Γ (w + v)).image (y + ·) := by
  intro x hx
  rw [mem_offBox] at hx hy
  refine mem_image.mpr ⟨x - y, mem_bohrW.mpr fun γ hγ => ?_, by abel⟩
  have e : γ (x - y) - 1 = (γ x - γ y) / γ y := by
    rw [AddChar.map_sub_eq_div, div_sub_one (char_ne_zero γ y)]
  rw [e, norm_div, norm_char, div_one]
  calc ‖γ x - γ y‖ = ‖(γ x - c γ) - (γ y - c γ)‖ := by ring_nf
    _ ≤ ‖γ x - c γ‖ + ‖γ y - c γ‖ := norm_sub_le _ _
    _ ≤ (w + v) γ := by simpa using add_le_add (hx γ hγ) (hy γ hγ)

omit [Fintype G] in
theorem shift_overlap_ge [DecidableEq G] (S K Kp : Finset G) (x : G) (hS : S ⊆ K)
    (hK : K ⊆ Kp) (hx : ∀ y ∈ K, y + x ∈ Kp) {κ : ℝ}
    (hreg : (Kp.card : ℝ) ≤ (1 + κ) * K.card) :
    (S.card : ℝ) - κ * K.card ≤ ((S.filter fun y => y + x ∈ K).card : ℝ) := by
  set bad := S.filter fun y => y + x ∉ K
  have hbad : bad.card ≤ (Kp \ K).card := by
    refine card_le_card_of_injOn (· + x) (fun y hy => ?_) (fun a _ b _ h => by simpa using h)
    obtain ⟨hyS, hyK⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨hx y (hS hyS), hyK⟩
  have hsd : ((Kp \ K).card : ℝ) = Kp.card - K.card := by
    rw [card_sdiff_of_subset hK, Nat.cast_sub (card_le_card hK)]
  have hsplit := card_filter_add_card_filter_not (s := S) (fun y => y + x ∈ K)
  have hs : ((S.filter fun y => y + x ∈ K).card : ℝ) + bad.card = S.card := by
    exact_mod_cast hsplit
  have : (bad.card : ℝ) ≤ Kp.card - K.card := by rw [← hsd]; exact_mod_cast hbad
  nlinarith

theorem exists_large_of_rotation_re {ι : Type*} (T : Finset ι) (v : ι → ℝ) (z : ι → ℂ)
    {X S : ℝ} (hT : T.Nonempty) (hS0 : 0 < S)
    (hS : ∀ ω : ℂ, ‖ω‖ = 1 → ∑ t ∈ T, |(ω * z t).re| ≤ S)
    (h : X ≤ ‖∑ t ∈ T, (v t : ℂ) * z t‖) : ∃ t ∈ T, X / S ≤ |v t| := by
  obtain ⟨t₀, ht₀, hmax⟩ := exists_max_image T (fun t => |v t|) hT
  refine ⟨t₀, ht₀, ?_⟩
  rw [div_le_iff₀ hS0]
  set s := ∑ t ∈ T, (v t : ℂ) * z t
  by_cases hs : s = 0
  · rw [hs, norm_zero] at h
    exact h.trans (mul_nonneg (abs_nonneg _) hS0.le)
  set ω : ℂ := (starRingEnd ℂ s) / (‖s‖ : ℂ)
  have hn : (‖s‖ : ℝ) ≠ 0 := by simpa using hs
  have hω : ‖ω‖ = 1 := by
    simp only [ω, norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
    exact div_self hn
  have hre : (ω * s).re = ‖s‖ := by
    have hc : starRingEnd ℂ s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hn' : ((‖s‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    have : ω * s = ((‖s‖ : ℝ) : ℂ) := by
      simp only [ω]
      rw [div_mul_eq_mul_div, hc, div_eq_iff hn']
      push_cast; ring
    rw [this, Complex.ofReal_re]
  have hsum : (ω * s).re = ∑ t ∈ T, v t * (ω * z t).re := by
    simp only [s, mul_sum, Complex.re_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [show ω * ((v t : ℂ) * z t) = (v t : ℂ) * (ω * z t) by ring, Complex.re_ofReal_mul]
  have hle : ∑ t ∈ T, v t * (ω * z t).re ≤ ∑ t ∈ T, |v t₀| * |(ω * z t).re| := by
    refine sum_le_sum fun t ht => ?_
    calc v t * (ω * z t).re ≤ |v t * (ω * z t).re| := le_abs_self _
      _ = |v t| * |(ω * z t).re| := abs_mul _ _
      _ ≤ |v t₀| * |(ω * z t).re| :=
          mul_le_mul_of_nonneg_right (hmax t ht) (abs_nonneg _)
  rw [← mul_sum] at hle
  have := hS ω hω
  nlinarith [abs_nonneg (v t₀), mul_le_mul_of_nonneg_left this (abs_nonneg (v t₀))]

theorem exists_neg_of_antiperiodic {ι : Type*} (T : Finset ι) (v : ι → ℝ) (σ : ι → ι)
    (hσ : ∀ t ∈ T, σ t ∈ T) (hv : ∀ t ∈ T, v (σ t) = -v t) {c : ℝ} {t₀ : ι} (ht₀ : t₀ ∈ T)
    (h : c ≤ |v t₀|) : ∃ t ∈ T, v t ≤ -c := by
  rcases le_total 0 (v t₀) with h0 | h0
  · refine ⟨σ t₀, hσ t₀ ht₀, ?_⟩
    rw [hv t₀ ht₀]; rw [abs_of_nonneg h0] at h; linarith
  · refine ⟨t₀, ht₀, ?_⟩
    rw [abs_of_nonpos h0] at h; linarith

/-- Differences of two points of an offset box lie in the *centred* Bohr set of twice the width
(the form `A - A ⊆ B(2ρ)` used by the Kelley–Meka chain). -/
theorem offBox_sub_mem {Γ : Finset (AddChar G ℂ)} {c : AddChar G ℂ → ℂ} {w : AddChar G ℂ → ℝ}
    {x y : G} (hx : x ∈ offBox Γ c w) (hy : y ∈ offBox Γ c w) : x - y ∈ bohrW Γ (2 • w) := by
  rw [mem_offBox] at hx hy; rw [mem_bohrW]
  intro γ hγ
  have e : γ (x - y) - 1 = (γ x - γ y) / γ y := by
    rw [AddChar.map_sub_eq_div, div_sub_one (char_ne_zero γ y)]
  rw [e, norm_div, norm_char, div_one]
  calc ‖γ x - γ y‖ = ‖(γ x - c γ) - (γ y - c γ)‖ := by ring_nf
    _ ≤ ‖γ x - c γ‖ + ‖γ y - c γ‖ := norm_sub_le _ _
    _ ≤ (2 • w) γ := by
        have := add_le_add (hx γ hγ) (hy γ hγ); simp only [Pi.smul_apply, nsmul_eq_mul]
        push_cast; linarith

/-- **Regularity accumulation.** If each slab step multiplies the regularity defect by at most
`r ≤ 1` and adds an edge term `e j ≥ 0`, the defect after `n` steps is at most
`κ 0 + Σ_{j<n} e j`. -/
theorem kappa_accum (κ e : ℕ → ℝ) {r : ℝ} (hr1 : r ≤ 1) (hκ : ∀ n, 0 ≤ κ n)
    (h : ∀ n, κ (n + 1) ≤ r * κ n + e n) (n : ℕ) :
    κ n ≤ κ 0 + ∑ j ∈ range n, e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have : r * κ n ≤ κ n := by nlinarith [hκ n]
    linarith [h n]

/-- **Repairs fit the hybrid budget.** If the defect may grow by at most `e` per slab step and a
repair (a costly step) is needed only when it exceeds `κmax - κ₀`, then `n` slab steps need at most
`n e / (κmax - κ₀)` repairs; with repair cost `B` this is at most `κ n` when
`e B ≤ κ (κmax - κ₀)`. -/
theorem repairs_le_budget {n e B κ gap : ℝ} (hgap : 0 < gap) (hn : 0 ≤ n)
    (he : e * B ≤ κ * gap) : n * e / gap * B ≤ κ * n := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hgap]
  nlinarith [mul_le_mul_of_nonneg_left he hn]

end Erdos142Lean.KelleyMeka.OffsetSlab
