/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Path 1: the superlevel-shape split (`docs/BIGJUMP_GENERAL.md` §51)

Finite-sum lemmas for the box case of the superlevel-shape dichotomy
(`docs/PATHS_FORWARD.md`, Path 1). `selfRep A t = #{a ∈ A : a + t ∈ A}` is the
unnormalised `1_A ∘ 1_A`. Nothing here formalises a Bohr set or a theta window: the
window is an arbitrary finite set `T` with arbitrary weights `ω`.

* `selfRep_le_card`: `selfRep A t ≤ |A|`, so `h = selfRep/(α|A|) ≤ 1/α`.
* `sum_weight_selfRep_eq`, `exists_translate_weighted_ge`,
  `exists_translate_density_ge_of_mean`: the averaging step. If the `ω`-mean of
  `selfRep` over `T` is at least `(1+ε)α|A|`, some translate `a + T` (`a ∈ A`) has
  `ω`-weighted density of `A` at least `(1+ε)α`.
* `mean_ge_of_inner`: inner box approximation. If `ω` puts mass at most `η` of `T`
  outside `E`, and `h ≥ τ` on `E`, then the `ω`-mean of `h` is at least `τ(1-η)`.
* `superlevel_moment_ge`, `superlevel_weight_ge`: the superlevel set
  `{h ≥ τ}` carries moment at least `M - τ^p`, hence weight at least
  `(M - τ^p)/H^p`.
* `window_log_cost_le`: a window holding a fraction `c` of a set of weight `≥ m`
  costs `log(1/ν(T)) ≤ log(1/m) + log(1/c)`.
* `box_case_increment`: inner approximation plus averaging, assembled.
* `highpass_moment_ge`: if `h ≥ τ` and `g ≤ σ ≤ τ` on `E`, then
  `∑_E w (h-g)^p ≥ w(E) (τ-σ)^p` (the dust-case high-pass input).
-/

open Finset Real

namespace Erdos142Lean.CapSet.BigJump

section Averaging

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `selfRep A t = #{a ∈ A : a + t ∈ A}`, the unnormalised `1_A ∘ 1_A (t)`. -/
def selfRep (A : Finset G) (t : G) : ℕ :=
  (A.filter (fun a => a + t ∈ A)).card

theorem selfRep_le_card (A : Finset G) (t : G) : selfRep A t ≤ A.card :=
  card_filter_le _ _

/-- Double counting: the `ω`-weighted representation count over `T` is the sum over
`a ∈ A` of the `ω`-weighted count of `A` in `a + T`. -/
theorem sum_weight_selfRep_eq (A T : Finset G) (ω : G → ℝ) :
    ∑ t ∈ T, ω t * (selfRep A t : ℝ) =
      ∑ a ∈ A, ∑ t ∈ T, ω t * (if a + t ∈ A then 1 else 0) := by
  have h : ∀ t, (selfRep A t : ℝ) = ∑ a ∈ A, (if a + t ∈ A then (1 : ℝ) else 0) := by
    intro t
    simp only [selfRep, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
  simp_rw [h, mul_sum]
  exact sum_comm

/-- **Averaging step.** Some `a ∈ A` sees at least the average. -/
theorem exists_translate_weighted_ge (A T : Finset G) (ω : G → ℝ) (hA : A.Nonempty) :
    ∃ a ∈ A, (∑ t ∈ T, ω t * (selfRep A t : ℝ)) / A.card ≤
      ∑ t ∈ T, ω t * (if a + t ∈ A then 1 else 0) := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hcard : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have hlt := Finset.sum_lt_sum_of_nonempty hA hcon
  rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne',
    ← sum_weight_selfRep_eq] at hlt
  exact lt_irrefl _ hlt

/-- **Box-case increment.** If the `ω`-mean of `selfRep` over `T` is at least
`(1+ε)α|A|`, some translate `a + T` with `a ∈ A` has `ω`-density of `A` at least
`(1+ε)α`. With `h = selfRep/(α|A|)` this reads: `⟨h, ω⟩ ≥ 1+ε` gives a density
increment on a translate of the window. No almost-periodicity is used. -/
theorem exists_translate_density_ge_of_mean (A T : Finset G) (ω : G → ℝ)
    (hA : A.Nonempty) {α ε : ℝ}
    (hmean : (1 + ε) * α * A.card ≤ ∑ t ∈ T, ω t * (selfRep A t : ℝ)) :
    ∃ a ∈ A, (1 + ε) * α ≤ ∑ t ∈ T, ω t * (if a + t ∈ A then 1 else 0) := by
  obtain ⟨a, ha, hle⟩ := exists_translate_weighted_ge A T ω hA
  refine ⟨a, ha, le_trans ?_ hle⟩
  have hcard : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  rw [le_div_iff₀ hcard]
  exact hmean

end Averaging

section Weights

variable {ι : Type*}

/-- **Inner box approximation.** If `ω ≥ 0` has total mass `1` on `T`, puts at most
`η` on `T \ E`, and `h ≥ 0` on `T` with `h ≥ τ ≥ 0` on `T ∩ E`, then
`τ(1-η) ≤ ∑_T ω h`. -/
theorem mean_ge_of_inner [DecidableEq ι] (T E : Finset ι) (ω h : ι → ℝ) {τ η : ℝ}
    (hω : ∀ x ∈ T, 0 ≤ ω x) (hsum : ∑ x ∈ T, ω x = 1)
    (hh0 : ∀ x ∈ T, 0 ≤ h x) (hτ : ∀ x ∈ T, x ∈ E → τ ≤ h x) (hτ0 : 0 ≤ τ)
    (hout : ∑ x ∈ T.filter (fun x => x ∉ E), ω x ≤ η) :
    τ * (1 - η) ≤ ∑ x ∈ T, ω x * h x := by
  have hsplit := sum_filter_add_sum_filter_not T (fun x => x ∈ E) ω
  have hsplit' := sum_filter_add_sum_filter_not T (fun x => x ∈ E) (fun x => ω x * h x)
  have hin : τ * ∑ x ∈ T.filter (fun x => x ∈ E), ω x ≤
      ∑ x ∈ T.filter (fun x => x ∈ E), ω x * h x := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mem_filter] at hx
    rw [mul_comm τ]
    exact mul_le_mul_of_nonneg_left (hτ x hx.1 hx.2) (hω x hx.1)
  have hrest : 0 ≤ ∑ x ∈ T.filter (fun x => x ∉ E), ω x * h x :=
    sum_nonneg fun x hx => by
      rw [mem_filter] at hx
      exact mul_nonneg (hω x hx.1) (hh0 x hx.1)
  have hinmass : 1 - η ≤ ∑ x ∈ T.filter (fun x => x ∈ E), ω x := by linarith
  have := mul_le_mul_of_nonneg_left hinmass hτ0
  linarith

/-- **Superlevel moment.** If `w ≥ 0` has total mass `1`, `h ≥ 0`, `τ ≥ 0`, and
`M ≤ ∑ w h^p`, then the superlevel set `{h ≥ τ}` carries `p`-th moment at least
`M - τ^p`. -/
theorem superlevel_moment_ge (s : Finset ι) (w h : ι → ℝ) {τ M : ℝ} (p : ℕ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hsum : ∑ x ∈ s, w x = 1) (h0 : ∀ x ∈ s, 0 ≤ h x)
    (hτ0 : 0 ≤ τ) (hM : M ≤ ∑ x ∈ s, w x * h x ^ p) :
    M - τ ^ p ≤ ∑ x ∈ s.filter (fun x => τ ≤ h x), w x * h x ^ p := by
  have hsplit := sum_filter_add_sum_filter_not s (fun x => τ ≤ h x)
    (fun x => w x * h x ^ p)
  have hlow : ∑ x ∈ s.filter (fun x => ¬ τ ≤ h x), w x * h x ^ p ≤ τ ^ p := by
    calc ∑ x ∈ s.filter (fun x => ¬ τ ≤ h x), w x * h x ^ p
        ≤ ∑ x ∈ s.filter (fun x => ¬ τ ≤ h x), w x * τ ^ p := by
          refine sum_le_sum fun x hx => ?_
          rw [mem_filter] at hx
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (h0 x hx.1) (le_of_lt (lt_of_not_ge hx.2)) p) (hw x hx.1)
      _ ≤ ∑ x ∈ s, w x * τ ^ p :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ =>
            mul_nonneg (hw x hx) (pow_nonneg hτ0 p)
      _ = τ ^ p := by rw [← sum_mul, hsum, one_mul]
  linarith

/-- **Superlevel weight.** Under the hypotheses of `superlevel_moment_ge` and
`h ≤ H` with `H > 0`, the superlevel set has weight at least `(M - τ^p)/H^p`. -/
theorem superlevel_weight_ge (s : Finset ι) (w h : ι → ℝ) {τ M H : ℝ} (p : ℕ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hsum : ∑ x ∈ s, w x = 1) (h0 : ∀ x ∈ s, 0 ≤ h x)
    (hτ0 : 0 ≤ τ) (hH0 : 0 < H) (hH : ∀ x ∈ s, h x ≤ H)
    (hM : M ≤ ∑ x ∈ s, w x * h x ^ p) :
    (M - τ ^ p) / H ^ p ≤ ∑ x ∈ s.filter (fun x => τ ≤ h x), w x := by
  have h1 := superlevel_moment_ge s w h p hw hsum h0 hτ0 hM
  have h2 : ∑ x ∈ s.filter (fun x => τ ≤ h x), w x * h x ^ p ≤
      (∑ x ∈ s.filter (fun x => τ ≤ h x), w x) * H ^ p := by
    rw [sum_mul]
    refine sum_le_sum fun x hx => ?_
    rw [mem_filter] at hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 x hx.1) (hH x hx.1) p)
      (hw x hx.1)
  rw [div_le_iff₀ (pow_pos hH0 p)]
  linarith

/-- **Window cost.** If `m ≤ ν(E)` and a window holds `ν(T) ≥ c ν(E)` with
`c, m > 0`, then `log(1/ν(T)) ≤ log(1/m) + log(1/c)`. -/
theorem window_log_cost_le {νT νE m c : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hE : m ≤ νE) (hT : c * νE ≤ νT) :
    log (1 / νT) ≤ log (1 / m) + log (1 / c) := by
  have hcm : c * m ≤ νT := le_trans (mul_le_mul_of_nonneg_left hE hc.le) hT
  have hpos : 0 < c * m := mul_pos hc hm
  have := log_le_log hpos hcm
  rw [log_mul hc.ne' hm.ne'] at this
  rw [one_div, one_div, one_div, log_inv, log_inv, log_inv]
  linarith

/-- **High-pass moment on the superlevel set.** If `h ≥ τ` and `g ≤ σ` on `E` with
`σ ≤ τ`, then `w(E)(τ-σ)^p ≤ ∑_E w (h - g)^p`. In the dust case `g` is the smoothing
of `h` by a cheap window, with `σ = 1 + ε/4` and `τ = 1 + ε/2`. -/
theorem highpass_moment_ge (E : Finset ι) (w h g : ι → ℝ) {τ σ : ℝ} (p : ℕ)
    (hw : ∀ x ∈ E, 0 ≤ w x) (hτ : ∀ x ∈ E, τ ≤ h x) (hσ : ∀ x ∈ E, g x ≤ σ)
    (hστ : σ ≤ τ) :
    (∑ x ∈ E, w x) * (τ - σ) ^ p ≤ ∑ x ∈ E, w x * (h x - g x) ^ p := by
  rw [sum_mul]
  refine sum_le_sum fun x hx => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hw x hx)
  exact pow_le_pow_left₀ (by linarith) (by linarith [hτ x hx, hσ x hx]) p

end Weights

section BoxCase

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Box case, assembled.** Let `ω ≥ 0` be a window of total mass `1` on `T` that puts
at most `η` outside `E`, and suppose `selfRep A t ≥ τ α |A|` on `T ∩ E` (i.e.
`h ≥ τ` there, `h = selfRep/(α|A|)`). Then some translate `a + T`, `a ∈ A`, has
`ω`-density of `A` at least `τ(1-η)α`. -/
theorem box_case_increment (A T E : Finset G) (ω : G → ℝ)
    (hA : A.Nonempty) {α τ η : ℝ} (hα : 0 ≤ α) (hτ0 : 0 ≤ τ)
    (hω : ∀ x ∈ T, 0 ≤ ω x) (hsum : ∑ x ∈ T, ω x = 1)
    (hout : ∑ x ∈ T.filter (fun x => x ∉ E), ω x ≤ η)
    (hE : ∀ t ∈ T, t ∈ E → τ * α * A.card ≤ (selfRep A t : ℝ)) :
    ∃ a ∈ A, τ * (1 - η) * α ≤ ∑ t ∈ T, ω t * (if a + t ∈ A then 1 else 0) := by
  have hmean := mean_ge_of_inner T E ω (fun t => (selfRep A t : ℝ))
    (τ := τ * α * A.card) (η := η) hω hsum (fun _ _ => Nat.cast_nonneg _) hE
    (by positivity) hout
  have hmean' : (1 + (τ * (1 - η) - 1)) * α * A.card ≤
      ∑ t ∈ T, ω t * (selfRep A t : ℝ) := by
    have : (1 + (τ * (1 - η) - 1)) * α * A.card = τ * α * A.card * (1 - η) := by ring
    rw [this]; exact hmean
  obtain ⟨a, ha, hle⟩ := exists_translate_density_ge_of_mean A T ω hA hmean'
  refine ⟨a, ha, ?_⟩
  have : (1 + (τ * (1 - η) - 1)) * α = τ * (1 - η) * α := by ring
  rw [this] at hle
  exact hle

end BoxCase

end Erdos142Lean.CapSet.BigJump
