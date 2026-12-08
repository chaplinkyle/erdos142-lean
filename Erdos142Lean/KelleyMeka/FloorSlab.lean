/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.FloorSupply
import Erdos142Lean.KelleyMeka.Amortise

/-!
# From a frame-normalised coefficient to a paid slab (`docs/BIGJUMP_GENERAL.md` §122)

Wiring of `FloorSupply.floor_supply` into `Amortise.slab_keep_gain`. Let `p` be the set's
probability measure on the frame (`1_{A∩K}/|A∩K|`) and `q` the frame's (uniform on a Bohr set, or
any
weight), with `supp p ⊆ supp q`. The frame-normalised (relative) coefficient at a character `e` is
`‖∑ (p − q) e‖`, i.e. `‖a ξ − b ξ‖` with `a = p̂`, `b = q̂` in `FloorSupply`.

* `exists_level_sum_le` (discrete layer cake): if `0 ≤ w ≤ m` and every superlevel set
  `{w ≥ w v}` has `∑ f ≥ y` (`y ≤ 0`), then `∑ f w ≥ m y`.
* `exists_slab_of_coeff`: a relative coefficient `≥ κ` gives a phase region `D` (a sublevel set of
  `Re(ζ e)`: an arc in the new direction, i.e. a slab) with `p(D) ≤ q(D) − κ/2` and `q(D) < 1`.
* `slab_gain_of_coeff`: hence the complementary keep slab has relative density `≥ 1 + κ/2`.
* `floor_slab_gain`: chained with `floor_supply`: a positive cubic gap beating `κ₀ · W` gives a
  slab of gain `≥ 1 + κ₀/2`, which is the input of `slab_count_le_of_kappa`.
* `dry_density_lt`, `log_dry_density`: the floor read backwards. On a **dry** frame (every relative
  coefficient `< κ`) with `Δτ > 0`, `α < 3κ/(Δτ)`, i.e. `log(1/α) > log(1/κ) + log(Δτ) − log 3`.
  This is the sparring "density cost" with slope `c = 1`, but located (the density at a dry step),
  not a cost per dry spell, and with the loss `log(1/(Δτ_K))` (`τ_K ≥ 2^{−d}`, `MidParity`).

No improvement is claimed.
-/

namespace Erdos142Lean.KelleyMeka.FloorSlab

open Finset

variable {ι : Type*}

/-- **Discrete layer cake.** If `0 ≤ w ≤ m` on `s` and every superlevel set `{x ∈ s | w v ≤ w x}`
(`v ∈ s`) carries `∑ f ≥ y` with `y ≤ 0`, then `∑_s f w ≥ m y`. -/
theorem level_sum_ge (f : ι → ℝ) {y : ℝ} (hy : y ≤ 0) :
    ∀ (s : Finset ι) (w : ι → ℝ) (m : ℝ), 0 ≤ m → (∀ x ∈ s, 0 ≤ w x ∧ w x ≤ m) →
      (∀ v ∈ s, y ≤ ∑ x ∈ s.filter (fun x => w v ≤ w x), f x) →
      m * y ≤ ∑ x ∈ s, f x * w x := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro w m hm hw hlev
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      simp only [sum_empty]
      exact mul_nonpos_of_nonneg_of_nonpos hm hy
    obtain ⟨v₀, hv₀, hmin⟩ := s.exists_min_image w hs
    set a := w v₀ with ha
    set s' := s.filter (fun x => a < w x) with hs'
    have hss : s' ⊂ s := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      have := h hv₀
      simp only [s', mem_filter] at this
      exact lt_irrefl _ this.2
    have hall : s.filter (fun x => a ≤ w x) = s := filter_true_of_mem fun x hx => hmin x hx
    have hX : y ≤ ∑ x ∈ s, f x := by have := hlev v₀ hv₀; rwa [hall] at this
    have ha0 : 0 ≤ a := (hw v₀ hv₀).1
    have ham : a ≤ m := (hw v₀ hv₀).2
    have hsplit : ∑ x ∈ s, f x * w x = a * ∑ x ∈ s, f x + ∑ x ∈ s', f x * (w x - a) := by
      have h1 : ∑ x ∈ s, f x * (w x - a) = ∑ x ∈ s', f x * (w x - a) := by
        rw [hs', sum_filter]
        refine sum_congr rfl fun x hx => ?_
        split_ifs with h
        · rfl
        · have : w x = a := le_antisymm (not_lt.1 h) (hmin x hx)
          rw [this, sub_self, mul_zero]
      rw [← h1, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    have key : (m - a) * y ≤ ∑ x ∈ s', f x * (w x - a) := by
      refine ih s' hss (fun x => w x - a) (m - a) (by linarith) (fun x hx => ?_) (fun v hv => ?_)
      · have hx' := mem_filter.1 hx
        exact ⟨by linarith [hx'.2], by linarith [(hw x hx'.1).2]⟩
      · have hv' := mem_filter.1 hv
        have e : s'.filter (fun x => w v - a ≤ w x - a) = s.filter (fun x => w v ≤ w x) := by
          ext x
          simp only [hs', mem_filter]
          constructor
          · rintro ⟨⟨hx, _⟩, h⟩; exact ⟨hx, by linarith⟩
          · rintro ⟨hx, h⟩; exact ⟨⟨hx, by linarith [hv'.2]⟩, by linarith⟩
        change y ≤ ∑ x ∈ s'.filter (fun x => w v - a ≤ w x - a), f x
        rw [e]
        exact hlev v hv'.1
    have h2 : a * y ≤ a * ∑ x ∈ s, f x := mul_le_mul_of_nonneg_left hX ha0
    rw [hsplit]
    nlinarith

/-- **A relative coefficient gives a deficit slab.** `p`, `q` probability weights on `s` with
`supp p ⊆ supp q`; `e` unimodular. If `κ ≤ ‖∑ (p − q) e‖` with `κ > 0`, some sublevel region
`D = {x | Re(ζ e x) ≤ Re(ζ e v)}` (an arc of the phase of `e`) has `p(D) ≤ q(D) − κ/2` and
`q(D) < 1`. -/
theorem exists_slab_of_coeff (s : Finset ι) (p q : ι → ℝ) (e : ι → ℂ)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hp1 : ∑ x ∈ s, p x = 1)
    (hq1 : ∑ x ∈ s, q x = 1) (hsupp : ∀ x ∈ s, q x = 0 → p x = 0) (he : ∀ x ∈ s, ‖e x‖ = 1)
    {κ : ℝ} (hκ : 0 < κ) (hc : κ ≤ ‖∑ x ∈ s, ((p x - q x : ℝ) : ℂ) * e x‖) :
    ∃ ζ : ℂ, ∃ v ∈ s,
      let D := s.filter (fun x => (ζ * e x).re ≤ (ζ * e v).re)
      ∑ x ∈ D, p x ≤ ∑ x ∈ D, q x - κ / 2 ∧ ∑ x ∈ D, q x < 1 := by
  classical
  set c : ℂ := ∑ x ∈ s, ((p x - q x : ℝ) : ℂ) * e x with hcdef
  have hcpos : 0 < ‖c‖ := hκ.trans_le hc
  set ζ : ℂ := (starRingEnd ℂ) c / (‖c‖ : ℂ) with hζ
  have hζn : ‖ζ‖ = 1 := by
    rw [hζ, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hcpos, div_self hcpos.ne']
  -- `Re(ζ c) = ‖c‖`
  have hζc : (ζ * c).re = ‖c‖ := by
    rw [hζ, div_mul_eq_mul_div, mul_comm, Complex.mul_conj,
      ← Complex.ofReal_div, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    field_simp
  set g : ι → ℝ := fun x => (ζ * e x).re
  have hg : ∀ x ∈ s, -1 ≤ g x ∧ g x ≤ 1 := by
    intro x hx
    have h1 : ‖ζ * e x‖ = 1 := by rw [norm_mul, hζn, he x hx, one_mul]
    have := Complex.abs_re_le_norm (ζ * e x)
    rw [h1] at this
    exact abs_le.1 this
  have hsum : ∑ x ∈ s, (p x - q x) * g x = ‖c‖ := by
    rw [← hζc, hcdef, mul_sum, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [g]
    rw [show ζ * ((((p x - q x : ℝ)) : ℂ) * e x) = ((p x - q x : ℝ) : ℂ) * (ζ * e x) by ring,
      Complex.re_ofReal_mul]
  -- weights `w = (1 + g)/2 ∈ [0,1]`; superlevel sets of `w` ↔ ... we use `w' = (1 - g)/2`
  set f : ι → ℝ := fun x => p x - q x
  set w : ι → ℝ := fun x => (1 - g x) / 2
  have hf0 : ∑ x ∈ s, f x = 0 := by simp only [f]; rw [sum_sub_distrib, hp1, hq1, sub_self]
  have hfw : ∑ x ∈ s, f x * w x = -‖c‖ / 2 := by
    have : ∑ x ∈ s, f x * w x = (∑ x ∈ s, f x - ∑ x ∈ s, (p x - q x) * g x) / 2 := by
      rw [← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun x _ => by simp only [f, w]; ring
    rw [this, hf0, hsum]; ring
  by_contra hcon
  push Not at hcon
  -- every superlevel set of `w` (= sublevel set of `g`) has `∑ f > -κ/2`, or full frame mass
  have hlev : ∀ v ∈ s, -(κ / 2) < ∑ x ∈ s.filter (fun x => w v ≤ w x), f x := by
    intro v hv
    have e1 : s.filter (fun x => w v ≤ w x) = s.filter (fun x => g x ≤ g v) := by
      ext x; simp only [mem_filter, w]; constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩
    rw [e1]
    set D := s.filter (fun x => g x ≤ g v)
    have hsumf : ∑ x ∈ D, f x = ∑ x ∈ D, p x - ∑ x ∈ D, q x := by
      simp only [f]; rw [sum_sub_distrib]
    by_cases hlt : ∑ x ∈ D, q x < 1
    · by_contra hneg
      push Not at hneg
      rw [hsumf] at hneg
      exact hcon ζ v hv ⟨by linarith, hlt⟩
    · -- `q(D) = 1`: then `q = 0` off `D`, so `p = 0` off `D`, so `p(D) = 1`
      push Not at hlt
      have hqD : ∑ x ∈ D, q x ≤ 1 := by
        rw [← hq1]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => hq x hx
      have hcomp := sum_filter_add_sum_filter_not s (fun x => g x ≤ g v) q
      have hcomp' := sum_filter_add_sum_filter_not s (fun x => g x ≤ g v) p
      have hq0 : ∑ x ∈ s.filter (fun x => ¬ g x ≤ g v), q x = 0 := by
        have : ∑ x ∈ D, q x = 1 := le_antisymm hqD hlt
        linarith
      have hq0' := (sum_eq_zero_iff_of_nonneg fun x hx => hq x (mem_filter.1 hx).1).1 hq0
      have hp0 : ∑ x ∈ s.filter (fun x => ¬ g x ≤ g v), p x = 0 :=
        sum_eq_zero fun x hx => hsupp x (mem_filter.1 hx).1 (hq0' x hx)
      have hpD : ∑ x ∈ D, p x = 1 := by linarith
      rw [hsumf, hpD]
      linarith
  have hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x hx; have := hg x hx; simp only [w]; constructor <;> linarith
  have hs : s.Nonempty := by
    rcases s.eq_empty_or_nonempty with h | h
    · rw [h, sum_empty] at hp1; exact absurd hp1 zero_ne_one
    · exact h
  set L : ι → ℝ := fun v => ∑ x ∈ s.filter (fun x => w v ≤ w x), f x
  obtain ⟨v₁, hv₁, hmin1⟩ := s.exists_min_image L hs
  obtain ⟨v₀, hv₀, hmin0⟩ := s.exists_min_image w hs
  have hL0 : L v₀ = 0 := by
    simp only [L]; rw [filter_true_of_mem fun x hx => hmin0 x hx]; exact hf0
  have hy0 : L v₁ ≤ 0 := hL0 ▸ hmin1 v₀ hv₀
  have := level_sum_ge f (y := L v₁) hy0 s w 1 zero_le_one hw (fun v hv => hmin1 v hv)
  rw [hfw] at this
  have := hlev v₁ hv₁
  simp only [L] at *
  linarith

/-- **The keep slab gains `1 + κ/2`** (`slab_keep_gain`). -/
theorem slab_gain_of_coeff (s : Finset ι) (p q : ι → ℝ) (e : ι → ℂ)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hp1 : ∑ x ∈ s, p x = 1)
    (hq1 : ∑ x ∈ s, q x = 1) (hsupp : ∀ x ∈ s, q x = 0 → p x = 0) (he : ∀ x ∈ s, ‖e x‖ = 1)
    {κ : ℝ} (hκ : 0 < κ) (hc : κ ≤ ‖∑ x ∈ s, ((p x - q x : ℝ) : ℂ) * e x‖) :
    ∃ D ⊆ s, ∑ x ∈ D, q x < 1 ∧
      1 + κ / 2 ≤ (1 - ∑ x ∈ D, p x) / (1 - ∑ x ∈ D, q x) := by
  obtain ⟨ζ, v, _, hF, ht⟩ := exists_slab_of_coeff s p q e hq hp1 hq1 hsupp he hκ hc
  refine ⟨_, filter_subset _ _, ht, ?_⟩
  refine Amortise.slab_keep_gain (sum_nonneg fun x hx => hq x (mem_filter.1 hx).1) ht hκ.le hF

/-- **Floor ⟹ paid slab.** With `a ξ = ∑ p e_ξ`, `b ξ = ∑ q e_ξ` (unimodular characters `e_ξ`),
a positive cubic gap beating `κ₀ · (3/2)(∑‖a‖² + ∑‖b‖²)` gives a keep slab of gain `≥ 1 + κ₀/2`. -/
theorem floor_slab_gain {κι : Type*} (S : Finset κι) (s : Finset ι) (p q : ι → ℝ)
    (e : κι → ι → ℂ) (σ : κι → κι) (hσ : ∀ ξ ∈ S, σ ξ ∈ S) (hinj : Set.InjOn σ S)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hp1 : ∑ x ∈ s, p x = 1)
    (hq1 : ∑ x ∈ s, q x = 1) (hsupp : ∀ x ∈ s, q x = 0 → p x = 0)
    (he : ∀ ξ ∈ S, ∀ x ∈ s, ‖e ξ x‖ = 1) {κ₀ : ℝ} (hκ : 0 < κ₀)
    (hpos : 0 < ‖∑ ξ ∈ S, ((∑ x ∈ s, (p x : ℂ) * e ξ x) ^ 2 * (∑ x ∈ s, (p x : ℂ) * e (σ ξ) x) -
        (∑ x ∈ s, (q x : ℂ) * e ξ x) ^ 2 * (∑ x ∈ s, (q x : ℂ) * e (σ ξ) x))‖)
    (hgap : κ₀ * (3 / 2 * (∑ ξ ∈ S, ‖∑ x ∈ s, (p x : ℂ) * e ξ x‖ ^ 2 +
        ∑ ξ ∈ S, ‖∑ x ∈ s, (q x : ℂ) * e ξ x‖ ^ 2)) ≤
      ‖∑ ξ ∈ S, ((∑ x ∈ s, (p x : ℂ) * e ξ x) ^ 2 * (∑ x ∈ s, (p x : ℂ) * e (σ ξ) x) -
        (∑ x ∈ s, (q x : ℂ) * e ξ x) ^ 2 * (∑ x ∈ s, (q x : ℂ) * e (σ ξ) x))‖) :
    ∃ ξ ∈ S, ∃ D ⊆ s, ∑ x ∈ D, q x < 1 ∧
      1 + κ₀ / 2 ≤ (1 - ∑ x ∈ D, p x) / (1 - ∑ x ∈ D, q x) := by
  obtain ⟨ξ, hξ, hge⟩ := FloorSupply.floor_supply S (fun ξ => ∑ x ∈ s, (p x : ℂ) * e ξ x)
    (fun ξ => ∑ x ∈ s, (q x : ℂ) * e ξ x) σ hσ hinj hpos hgap
  refine ⟨ξ, hξ, slab_gain_of_coeff s p q (e ξ) hq hp1 hq1 hsupp (he ξ hξ) hκ ?_⟩
  have : ∑ x ∈ s, ((p x - q x : ℝ) : ℂ) * e ξ x =
      ∑ x ∈ s, (p x : ℂ) * e ξ x - ∑ x ∈ s, (q x : ℂ) * e ξ x := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by push_cast; ring
  rw [this]; exact hge

/-- **Dry frames are sparse** (the floor read backwards). -/
theorem dry_density_lt {Δ τ α κ κtop : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (htop : 0 ≤ κtop)
    (hκ : κtop < κ) (hfloor : 2 / 3 * (Δ * τ * α) / (1 + α) ≤ κtop) : Δ * τ * α < 3 * κ := by
  have h1 : 0 < 1 + α := by linarith
  rw [div_le_iff₀ h1] at hfloor
  nlinarith

/-- **Log form.** -/
theorem log_dry_density {Δ τ α κ κtop : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (htop : 0 ≤ κtop)
    (hκ : κtop < κ) (hΔτ : 0 < Δ * τ)
    (hfloor : 2 / 3 * (Δ * τ * α) / (1 + α) ≤ κtop) :
    Real.log (1 / κ) + Real.log (Δ * τ) - Real.log 3 < Real.log (1 / α) := by
  have hκ0 : 0 < κ := htop.trans_lt hκ
  have h := dry_density_lt hα0.le hα1 htop hκ hfloor
  have hα' : α < 3 * κ / (Δ * τ) := by rw [lt_div_iff₀ hΔτ]; linarith
  have hl := Real.log_lt_log hα0 hα'
  rw [Real.log_div (by positivity) hΔτ.ne', Real.log_mul (by norm_num) hκ0.ne'] at hl
  rw [one_div, Real.log_inv, one_div, Real.log_inv]
  linarith

end Erdos142Lean.KelleyMeka.FloorSlab
