/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.WeightedLedger

/-!
# Theta windows: splitting up to collisions, an error-tolerant ledger, a discrete Harnack bound
(`BIGJUMP_GENERAL.md` §89)

A *theta window* on a finite abelian group `G` is a character sum `w_a = Σ_{m ∈ S} a(m) ψ_m` with
`ψ : M → AddChar G ℂ` (e.g. `ψ_m = Π_γ γ^{m_γ}` for `m ∈ ℤ^Γ` truncated to `S`, and
`a(m) = exp(-2π² s² |m|²)`). Convolution multiplies coefficients on the diagonal, so Gaussian
coefficients (`a(m) b(m) = c(m)`) give `w_a ∗ w_b = |G|·w_c` exactly, up to *collisions*
`ψ_m = ψ_{m'}` with `m ≠ m'` (the wrap-around / aliasing term).

* `char_conv`: `Σ_y ψ(y) ψ'(x − y) = if ψ = ψ' then |G| ψ'(x) else 0`.
* `theta_conv`: `w_a ∗ w_b (x) = |G| Σ_{m,m'} [ψ_m = ψ_{m'}] a(m) b(m') ψ_{m'}(x)`.
* `theta_split_exact`: if `ψ` is injective on `S` and `a·b = c` on `S`, then `w_a ∗ w_b = |G| w_c`.
* `theta_split_err`: in general `‖w_a ∗ w_b (x) − |G| w_c(x)‖` is at most
  `|G| Σ_{m ≠ m', ψ_m = ψ_{m'}} ‖a m‖‖b m'‖`.
* `PosChar`, `posChar_mul`, `posChar_pow`, `posChar_moment_nonneg`, `thetaW_posChar`: spectral
  positivity relative to a theta window. If the window and `h` have nonnegative Fourier
  coefficients, then `Σ_x μ(x) h(x)^k ≥ 0` for every `k`. Theta windows are positive definite,
  so the Kelley–Meka positivity step needs no regularity there.
* `dens_sub_le_l1`: densities on two windows differ by at most the `L¹` distance.
* `ledger_iterate_err`: steps `d_{j+1} ≥ (1+g) d_j − e` with `e ≤ (g/2) d₀` still give
  `(1 + g/2)^J d₀ ≤ d_J`. So per-step wrap-around errors below `(g/2)·d₀` are harmless over any
  number of steps.
* `harnack_holder`: a discrete Wang-type Harnack inequality. For kernel rows `K₁ > 0`, `K₂ ≥ 0` and
  `0 ≤ u ≤ M`, `Σ K₂ u ≤ M^{1/p} (Σ K₁ u)^{1/q} (Σ K₁ (K₂/K₁)^p)^{1/p}` (`p, q` conjugate).
-/

open Finset

namespace Erdos142Lean.KelleyMeka

section Theta

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem char_conv (ψ ψ' : AddChar G ℂ) (x : G) :
    ∑ y, ψ y * ψ' (x - y) = if ψ = ψ' then (Fintype.card G : ℂ) * ψ' x else 0 := by
  classical
  have h : ∀ y, ψ y * ψ' (x - y) = ψ' x * (ψ - ψ') y := fun y => by
    rw [AddChar.sub_apply', AddChar.map_sub_eq_div]
    have : ψ' y ≠ 0 := by
      intro h0
      have := AddChar.map_add_eq_mul ψ' y (-y)
      simp [h0] at this
    field_simp
  simp_rw [h, ← Finset.mul_sum, AddChar.sum_eq_ite, sub_eq_zero]
  split_ifs <;> ring


/-- A theta window: a coefficient-weighted character sum over an index set `S`. -/
noncomputable def thetaW {M : Type*} (S : Finset M) (ψ : M → AddChar G ℂ) (a : M → ℂ) (x : G) : ℂ :=
  ∑ m ∈ S, a m * ψ m x

/-- Additive convolution on `G`. -/
noncomputable def cconv (u v : G → ℂ) (x : G) : ℂ := ∑ y, u y * v (x - y)

theorem theta_conv {M : Type*} [DecidableEq (AddChar G ℂ)] (S : Finset M) (ψ : M → AddChar G ℂ)
    (a b : M → ℂ) (x : G) :
    cconv (thetaW S ψ a) (thetaW S ψ b) x =
      (Fintype.card G : ℂ) * ∑ m ∈ S, ∑ m' ∈ S,
        if ψ m = ψ m' then a m * b m' * ψ m' x else 0 := by
  unfold cconv thetaW
  have : ∀ y, (∑ m ∈ S, a m * ψ m y) * (∑ m' ∈ S, b m' * ψ m' (x - y)) =
      ∑ m ∈ S, ∑ m' ∈ S, a m * b m' * (ψ m y * ψ m' (x - y)) := fun y => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
  simp_rw [this]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [← Finset.mul_sum, char_conv]
  split_ifs <;> ring

theorem theta_split_exact {M : Type*} (S : Finset M)
    (ψ : M → AddChar G ℂ) (hinj : Set.InjOn ψ S) (a b c : M → ℂ)
    (habc : ∀ m ∈ S, a m * b m = c m) (x : G) :
    cconv (thetaW S ψ a) (thetaW S ψ b) x = (Fintype.card G : ℂ) * thetaW S ψ c x := by
  classical
  rw [theta_conv]
  congr 1
  unfold thetaW
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_eq_single m]
  · rw [if_pos rfl, habc m hm]
  · intro m' hm' hne
    rw [if_neg]
    intro h
    exact hne (hinj hm' hm h.symm)
  · intro h; exact absurd hm h

theorem theta_split_err {M : Type*} [DecidableEq M] [DecidableEq (AddChar G ℂ)] (S : Finset M)
    (ψ : M → AddChar G ℂ) (a b c : M → ℂ) (habc : ∀ m ∈ S, a m * b m = c m) (x : G) :
    ‖cconv (thetaW S ψ a) (thetaW S ψ b) x - (Fintype.card G : ℂ) * thetaW S ψ c x‖ ≤
      (Fintype.card G : ℝ) * ∑ m ∈ S, ∑ m' ∈ S,
        if m ≠ m' ∧ ψ m = ψ m' then ‖a m‖ * ‖b m'‖ else 0 := by
  rw [theta_conv]
  have hdiag : thetaW S ψ c x = ∑ m ∈ S, ∑ m' ∈ S,
      if m = m' then a m * b m' * ψ m' x else 0 := by
    unfold thetaW
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.sum_ite_eq S m, if_pos hm, habc m hm]
  rw [hdiag, ← mul_sub, norm_mul, Complex.norm_natCast, ← Finset.sum_sub_distrib]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m' _ => ?_)
  by_cases hmm : m = m'
  · subst hmm; simp
  · by_cases hψ : ψ m = ψ m'
    · rw [if_pos hψ, if_neg hmm, if_pos ⟨hmm, hψ⟩, sub_zero, norm_mul, norm_mul,
        AddChar.norm_apply, mul_one]
    · rw [if_neg hψ, if_neg hmm, if_neg (fun h => hψ h.2)]; simp


/-- `h` is a nonnegative combination of characters (nonnegative Fourier coefficients). Theta windows
with nonnegative coefficients and autocorrelations `u ∘ u` are of this form. -/
def PosChar (h : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (χ : ι → AddChar G ℂ) (c : ι → ℝ), (∀ i, 0 ≤ c i) ∧
    ∀ x, h x = ∑ i, (c i : ℂ) * χ i x

omit [Fintype G] in
theorem posChar_mul {h h' : G → ℂ} (hh : PosChar h) (hh' : PosChar h') :
    PosChar fun x => h x * h' x := by
  obtain ⟨ι, _, χ, c, hc, he⟩ := hh
  obtain ⟨ι', _, χ', c', hc', he'⟩ := hh'
  refine ⟨ι × ι', inferInstance, fun p => χ p.1 * χ' p.2, fun p => c p.1 * c' p.2,
    fun p => mul_nonneg (hc _) (hc' _), fun x => ?_⟩
  dsimp only
  rw [he, he', Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [AddChar.mul_apply]; push_cast; ring

omit [Fintype G] in
theorem posChar_one : PosChar (fun _ : G => (1 : ℂ)) :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, fun _ => zero_le_one, fun x => by simp⟩

omit [Fintype G] in
theorem posChar_pow {h : G → ℂ} (hh : PosChar h) (k : ℕ) : PosChar fun x => h x ^ k := by
  induction k with
  | zero => simpa using posChar_one
  | succ k ih => simpa [pow_succ] using posChar_mul ih hh

theorem posChar_sum_nonneg {h : G → ℂ} (hh : PosChar h) :
    (∑ x, h x).im = 0 ∧ 0 ≤ (∑ x, h x).re := by
  classical
  obtain ⟨ι, _, χ, c, hc, he⟩ := hh
  have : ∑ x, h x = ∑ i, ((c i * if χ i = 0 then (Fintype.card G : ℝ) else 0 : ℝ) : ℂ) := by
    simp_rw [he]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, AddChar.sum_eq_ite]
    split_ifs <;> simp
  rw [this, ← Complex.ofReal_sum, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, Finset.sum_nonneg fun i _ => mul_nonneg (hc i) ?_⟩
  split_ifs <;> positivity

/-- **Spectral positivity relative to a positive-definite window.** If the window `μ` and the
function `h` both have nonnegative Fourier coefficients, every moment `Σ_x μ(x) h(x)^k` is a
nonnegative real. For theta windows this needs no regularity. -/
theorem posChar_moment_nonneg {μ h : G → ℂ} (hμ : PosChar μ) (hh : PosChar h) (k : ℕ) :
    (∑ x, μ x * h x ^ k).im = 0 ∧ 0 ≤ (∑ x, μ x * h x ^ k).re :=
  posChar_sum_nonneg (posChar_mul hμ (posChar_pow hh k))

omit [Fintype G] in
theorem thetaW_posChar {M : Type} (S : Finset M) (ψ : M → AddChar G ℂ) (a : M → ℝ)
    (ha : ∀ m, 0 ≤ a m) : PosChar (thetaW S ψ fun m => (a m : ℂ)) := by
  refine ⟨S, inferInstance, fun m => ψ m, fun m => a m, fun m => ha m, fun x => ?_⟩
  unfold thetaW
  exact (Finset.sum_coe_sort S fun m => (a m : ℂ) * ψ m x).symm

end Theta

section Ledger

variable {X : Type*} [Fintype X]

theorem dens_sub_le_l1 (W W' : X → ℝ) (A : Finset X) :
    |∑ a ∈ A, W a - ∑ a ∈ A, W' a| ≤ ∑ x, |W x - W' x| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

theorem ledger_iterate_err (d : ℕ → ℝ) (g e : ℝ) (hg : 0 ≤ g) (hd0 : 0 ≤ d 0)
    (he : e ≤ g / 2 * d 0) (J : ℕ) (hstep : ∀ j < J, (1 + g) * d j - e ≤ d (j + 1)) :
    (1 + g / 2) ^ J * d 0 ≤ d J := by
  induction J with
  | zero => simp
  | succ J ih =>
    have ih' := ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)
    have h1 : 1 ≤ (1 + g / 2) ^ J := one_le_pow₀ (by linarith)
    have hdJ : d 0 ≤ d J := le_trans (le_mul_of_one_le_left hd0 h1) ih'
    have := hstep J (Nat.lt_succ_self J)
    calc (1 + g / 2) ^ (J + 1) * d 0 = (1 + g / 2) * ((1 + g / 2) ^ J * d 0) := by ring
      _ ≤ (1 + g / 2) * d J := mul_le_mul_of_nonneg_left ih' (by linarith)
      _ ≤ (1 + g) * d J - g / 2 * d 0 := by nlinarith
      _ ≤ (1 + g) * d J - e := by linarith
      _ ≤ d (J + 1) := this

theorem harnack_holder (K₁ K₂ u : X → ℝ) (Mx p q : ℝ) (hpq : p.HolderConjugate q)
    (hK₁ : ∀ x, 0 < K₁ x) (hK₂ : ∀ x, 0 ≤ K₂ x) (hu : ∀ x, 0 ≤ u x) (huM : ∀ x, u x ≤ Mx)
    (hM : 0 ≤ Mx) :
    ∑ x, K₂ x * u x ≤
      Mx ^ (1 / p) * (∑ x, K₁ x * u x) ^ (1 / q) * (∑ x, K₁ x * (K₂ x / K₁ x) ^ p) ^ (1 / p) := by
  have hq1 : 1 ≤ q := hpq.symm.lt.le
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hinv : p⁻¹ + q⁻¹ = 1 := hpq.inv_add_inv_eq_one
  set f : X → ℝ := fun x => K₁ x ^ (1 / q) * u x
  set g : X → ℝ := fun x => K₁ x ^ (1 / p) * (K₂ x / K₁ x)
  have hf : ∀ x ∈ univ, 0 ≤ f x := fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hK₁ x).le _) (hu x)
  have hg : ∀ x ∈ univ, 0 ≤ g x := fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hK₁ x).le _) (div_nonneg (hK₂ x) (hK₁ x).le)
  have hfg : ∀ x, f x * g x = K₂ x * u x := fun x => by
    have h1 : K₁ x ^ (1 / q) * K₁ x ^ (1 / p) = K₁ x := by
      rw [← Real.rpow_add (hK₁ x), one_div, one_div, add_comm, hinv, Real.rpow_one]
    have hne := (hK₁ x).ne'
    calc f x * g x = (K₁ x ^ (1 / q) * K₁ x ^ (1 / p)) * (K₂ x / K₁ x) * u x := by
          simp only [f, g]; ring
      _ = K₂ x * u x := by rw [h1]; field_simp
  have hol := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq.symm hf hg
  simp only [hfg] at hol
  have hfq : ∀ x, f x ^ q ≤ Mx ^ (q - 1) * (K₁ x * u x) := fun x => by
    have e1 : f x ^ q = K₁ x * u x ^ q := by
      simp only [f]
      rw [Real.mul_rpow (Real.rpow_nonneg (hK₁ x).le _) (hu x), ← Real.rpow_mul (hK₁ x).le,
        one_div, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
    have e2 : u x ^ q = u x ^ (q - 1) * u x := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [Real.rpow_add' (hu x) (by linarith), Real.rpow_one]
    have e3 : u x ^ (q - 1) ≤ Mx ^ (q - 1) :=
      Real.rpow_le_rpow (hu x) (huM x) (by linarith)
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right e3 (hu x)
    have := mul_le_mul_of_nonneg_left this (hK₁ x).le
    nlinarith [this]
  have hsum : ∑ x, f x ^ q ≤ Mx ^ (q - 1) * ∑ x, K₁ x * u x := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hfq x
  have hS0 : 0 ≤ ∑ x, K₁ x * u x := Finset.sum_nonneg fun x _ => mul_nonneg (hK₁ x).le (hu x)
  have hgp : ∀ x, g x ^ p = K₁ x * (K₂ x / K₁ x) ^ p := fun x => by
    simp only [g]
    rw [Real.mul_rpow (Real.rpow_nonneg (hK₁ x).le _) (div_nonneg (hK₂ x) (hK₁ x).le),
      ← Real.rpow_mul (hK₁ x).le, one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
  simp only [hgp] at hol
  have hmono : (∑ x, f x ^ q) ^ (1 / q) ≤ Mx ^ (1 / p) * (∑ x, K₁ x * u x) ^ (1 / q) := by
    have hfq0 : 0 ≤ ∑ x, f x ^ q := Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hf x (by simp)) _
    calc (∑ x, f x ^ q) ^ (1 / q) ≤ (Mx ^ (q - 1) * ∑ x, K₁ x * u x) ^ (1 / q) :=
          Real.rpow_le_rpow hfq0 hsum (by positivity)
      _ = Mx ^ (1 / p) * (∑ x, K₁ x * u x) ^ (1 / q) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hM _) hS0, ← Real.rpow_mul hM]
          congr 2
          have : 1 / p = 1 - 1 / q := by rw [one_div, one_div]; linarith
          rw [this]; field_simp
  have hG0 : 0 ≤ (∑ x, K₁ x * (K₂ x / K₁ x) ^ p) ^ (1 / p) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hK₁ x).le
      (Real.rpow_nonneg (div_nonneg (hK₂ x) (hK₁ x).le) _)) _
  calc ∑ x, K₂ x * u x ≤ (∑ x, f x ^ q) ^ (1 / q) * (∑ x, K₁ x * (K₂ x / K₁ x) ^ p) ^ (1 / p) :=
        hol
    _ ≤ _ := mul_le_mul_of_nonneg_right hmono hG0

end Ledger

end Erdos142Lean.KelleyMeka
