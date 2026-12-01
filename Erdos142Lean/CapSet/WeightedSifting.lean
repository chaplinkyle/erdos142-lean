/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Function-weight sifting and sampling (`docs/BIGJUMP_GENERAL.md` §36)

Function-weight forms of `Erdos142Lean.KelleyMeka.RelativeSifting` (set weights `1_X`, `1_A`)
and of the second-moment core of Croot–Sisask sampling, for weights such as `w = ν` and
`f ≤ ν`. With `wAc g x = Σ_y g(y) g(y + x)` and the weighted sift
`wSift w f s x = w(x) ∏ᵢ f(x − sᵢ)`:

* `sum_wSift`: `Σ_s Σ_x wSift w f s x = (Σ w)(Σ f)^p`;
* `sum_pairs_wSift`: `Σ_s Σ_{a,b} wSift(a) wSift(b) k(b − a) = Σ_x wAc w x · k x · (wAc f x)^p`;
* `exists_wSift`: weighted dependent random choice: if `k ≥ 0` carries at most an `η` share of
  `Q = Σ_x wAc w x (wAc f x)^p`, some `s` has sift mass `m > Q/(4 (Σ f)^p Σ w)` and
  `k`-pair mass `< 4η m²`;
* `sum_pi_prod_mul_apply`, `sum_pi_prod_mul_mul_apply`: marginals of a product weight;
* `sum_pi_prod_sq_sum_eq`: for a probability weight `π` and `Σ π h = 0`,
  `Σ_{a : Fin n → G} (∏ⱼ π(aⱼ)) (Σⱼ h(aⱼ))² = n Σ π h²` (the `L²` sampling error of `n`
  samples from `π`, e.g. `π = f/Σf`);
* `sum_wAc_mul_pow_eq`, `sum_wAc_mul_pow_nonneg`: `Σ_x (w∘w)(x) ((g∘g)(x))^p` is the sum of
  squares `Σ_t (Σ_y w(y) ∏ᵢ g(y + tᵢ))²`, so `≥ 0` for every `p` (weight positivity, function
  weights, no Fourier analysis);
* `sum_mul_cos_ge`: the Bogolyubov positivity split
  `Σ c cos θ ≥ Σ_P c (1 − θ²/2) − Σ_{¬P} c` for `c ≥ 0`.
-/

namespace Erdos142Lean.CapSet.BigJump

open Finset

section Sift

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Real autocorrelation `Σ_y g(y) g(y + x)`. -/
def wAc (g : G → ℝ) (x : G) : ℝ := ∑ y, g y * g (y + x)

/-- The weighted sift `w(x) ∏ᵢ f(x − sᵢ)`. -/
def wSift (w f : G → ℝ) {p : ℕ} (s : Fin p → G) (x : G) : ℝ := w x * ∏ i, f (x - s i)

omit [AddCommGroup G] in
theorem sum_pi_prod_eq_pow (g : G → ℝ) (p : ℕ) :
    ∑ s : Fin p → G, ∏ i, g (s i) = (∑ t, g t) ^ p := by
  rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem sum_sub_eq (f : G → ℝ) (x : G) : ∑ t, f (x - t) = ∑ t, f t :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => rfl

theorem sum_wSift (w f : G → ℝ) (p : ℕ) :
    ∑ s : Fin p → G, ∑ x, wSift w f s x = (∑ x, w x) * (∑ x, f x) ^ p := by
  simp only [wSift]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, sum_pi_prod_eq_pow (fun t => f (x - t)), sum_sub_eq]

theorem sum_sub_mul_sub (f : G → ℝ) (a b : G) :
    ∑ t, f (a - t) * f (b - t) = wAc f (b - a) := by
  rw [wAc]
  exact Fintype.sum_equiv (Equiv.subLeft a) _ _ fun t => by
    simp only [Equiv.subLeft_apply]
    congr 2
    abel

theorem sum_pairs_wSift (w f k : G → ℝ) (p : ℕ) :
    ∑ s : Fin p → G, ∑ a, ∑ b, wSift w f s a * wSift w f s b * k (b - a) =
      ∑ x, wAc w x * k x * wAc f x ^ p := by
  have h1 : ∀ a b, ∑ s : Fin p → G, wSift w f s a * wSift w f s b * k (b - a) =
      w a * w b * k (b - a) * wAc f (b - a) ^ p := by
    intro a b
    have : ∀ s : Fin p → G, wSift w f s a * wSift w f s b * k (b - a) =
        w a * w b * k (b - a) * ∏ i, (f (a - s i) * f (b - s i)) := by
      intro s
      simp only [wSift, prod_mul_distrib]
      ring
    simp only [this]
    rw [← Finset.mul_sum, sum_pi_prod_eq_pow (fun t => f (a - t) * f (b - t)),
      sum_sub_mul_sub]
  have h2 : ∀ a, ∑ b, w a * w b * k (b - a) * wAc f (b - a) ^ p =
      ∑ x, w a * w (a + x) * (k x * wAc f x ^ p) := by
    intro a
    refine (Fintype.sum_equiv (Equiv.addLeft a) _ _ fun x => ?_).symm
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
    ring
  calc ∑ s : Fin p → G, ∑ a, ∑ b, wSift w f s a * wSift w f s b * k (b - a)
      = ∑ a, ∑ b, ∑ s : Fin p → G, wSift w f s a * wSift w f s b * k (b - a) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ x, w a * w (a + x) * (k x * wAc f x ^ p) := by simp only [h1, h2]
    _ = ∑ x, wAc w x * k x * wAc f x ^ p := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul]
        simp only [wAc]
        ring

omit [Fintype G] in
theorem wSift_nonneg {w f : G → ℝ} (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x) {p : ℕ}
    (s : Fin p → G) (x : G) : 0 ≤ wSift w f s x :=
  mul_nonneg (hw x) (prod_nonneg fun _i _ => hf _)

/-- **Weighted dependent random choice.** -/
theorem exists_wSift {w f k : G → ℝ} (hw : ∀ x, 0 ≤ w x) (hf : ∀ x, 0 ≤ f x)
    (hk : ∀ x, 0 ≤ k x) (p : ℕ) {η : ℝ} (hη : 0 < η) (hW : 0 < ∑ x, w x) (hF : 0 < ∑ x, f x)
    (hQ : 0 < ∑ x, wAc w x * wAc f x ^ p)
    (hT : ∑ x, wAc w x * k x * wAc f x ^ p ≤ η * ∑ x, wAc w x * wAc f x ^ p) :
    ∃ s : Fin p → G,
      (∑ x, wAc w x * wAc f x ^ p) / (4 * (∑ x, f x) ^ p * ∑ x, w x) < ∑ x, wSift w f s x ∧
      ∑ a, ∑ b, wSift w f s a * wSift w f s b * k (b - a) <
        4 * η * (∑ x, wSift w f s x) ^ 2 := by
  set Q := ∑ x, wAc w x * wAc f x ^ p with hQdef
  set L := (∑ x, f x) ^ p with hL
  set W := ∑ x, w x with hWdef
  set m : (Fin p → G) → ℝ := fun s => ∑ x, wSift w f s x with hm
  set P : (Fin p → G) → ℝ := fun s => ∑ a, ∑ b, wSift w f s a * wSift w f s b * k (b - a)
    with hP
  have hL0 : 0 < L := pow_pos hF p
  have hm0 : ∀ s, 0 ≤ m s := fun s => sum_nonneg fun x _ => wSift_nonneg hw hf s x
  have hP0 : ∀ s, 0 ≤ P s := fun s => sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (wSift_nonneg hw hf s a) (wSift_nonneg hw hf s b)) (hk _)
  have hsq : ∑ s : Fin p → G, m s ^ 2 = Q := by
    have h := sum_pairs_wSift w f (fun _ => (1 : ℝ)) p
    simp only [mul_one] at h
    rw [hQdef, ← h]
    refine sum_congr rfl fun s _ => ?_
    simp only [hm, sq, sum_mul_sum]
  have hlin : ∑ s : Fin p → G, m s = W * L := sum_wSift w f p
  have hbad : ∑ s : Fin p → G, P s = ∑ x, wAc w x * k x * wAc f x ^ p := sum_pairs_wSift w f k p
  have hsum : ∑ s : Fin p → G, (0 : ℝ) <
      ∑ s : Fin p → G, (m s ^ 2 - P s / (4 * η) - Q / (4 * L * W) * m s) := by
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, hsq, hbad, hlin,
      sum_const_zero]
    have h1 : (∑ x, wAc w x * k x * wAc f x ^ p) / (4 * η) ≤ Q / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h2 : Q / (4 * L * W) * (W * L) = Q / 4 := by field_simp
    rw [h2]
    linarith
  obtain ⟨s, -, hs⟩ := exists_lt_of_sum_lt hsum
  have hPs := hP0 s
  have hms := hm0 s
  have hc : 0 ≤ Q / (4 * L * W) := by positivity
  have hd : 0 ≤ P s / (4 * η) := by positivity
  refine ⟨s, ?_, ?_⟩
  · have h3 : Q / (4 * L * W) * m s < m s ^ 2 := by linarith
    have hpos : 0 < m s := by
      rcases hms.lt_or_eq with h | h
      · exact h
      · rw [← h] at h3
        simp at h3
    nlinarith
  · have h4 : P s / (4 * η) < m s ^ 2 := by nlinarith
    rw [div_lt_iff₀ (by positivity)] at h4
    linarith

theorem sum_add_eq (f : G → ℝ) (y : G) : ∑ t, f (y + t) = ∑ t, f t :=
  Fintype.sum_equiv (Equiv.addLeft y) _ _ fun _ => rfl

/-- **Weighted positivity, function weights.** `Σ_x (w∘w)(x) ((g∘g)(x))^p` is a sum of squares,
`Σ_{t : Fin p → G} (Σ_y w(y) ∏ᵢ g(y + tᵢ))²`, hence `≥ 0` for every `p`. -/
theorem sum_wAc_mul_pow_eq (w g : G → ℝ) (p : ℕ) :
    ∑ x, wAc w x * wAc g x ^ p =
      ∑ t : Fin p → G, (∑ y, w y * ∏ i, g (y + t i)) ^ 2 := by
  have hpow : ∀ x y, (∑ t : Fin p → G, ∏ i, (g (y + t i) * g (y + t i + x))) = wAc g x ^ p := by
    intro x y
    rw [sum_pi_prod_eq_pow (fun s => g (y + s) * g (y + s + x)), wAc]
    congr 1
    exact sum_add_eq (fun s => g s * g (s + x)) y
  have hR : ∀ t : Fin p → G, (∑ y, w y * ∏ i, g (y + t i)) ^ 2 =
      ∑ y, ∑ x, w y * w (y + x) * ∏ i, (g (y + t i) * g (y + x + t i)) := by
    intro t
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun y _ => ?_
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ fun x => ?_).symm
    simp only [Equiv.coe_addLeft, prod_mul_distrib]
    ring
  simp only [hR]
  rw [sum_comm]
  have hL : ∀ y, ∑ t : Fin p → G, ∑ x, w y * w (y + x) * ∏ i, (g (y + t i) * g (y + x + t i)) =
      ∑ x, w y * w (y + x) * wAc g x ^ p := by
    intro y
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← mul_sum, ← hpow x y]
    congr 1
    refine sum_congr rfl fun t _ => prod_congr rfl fun i _ => ?_
    congr 2
    abel
  simp only [hL]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul]
  rfl

theorem sum_wAc_mul_pow_nonneg (w g : G → ℝ) (p : ℕ) : 0 ≤ ∑ x, wAc w x * wAc g x ^ p := by
  rw [sum_wAc_mul_pow_eq]
  exact sum_nonneg fun t _ => sq_nonneg _

end Sift

section Sample

variable {X : Type*} [Fintype X]

theorem sum_pi_prod_mul_apply {n : ℕ} (π F : X → ℝ) (hπ : ∑ t, π t = 1) (i : Fin n) :
    ∑ a : Fin n → X, (∏ l, π (a l)) * F (a i) = ∑ t, π t * F t := by
  classical
  have h : ∀ a : Fin n → X, (∏ l, π (a l)) * F (a i) =
      ∏ l, (if l = i then π (a l) * F (a l) else π (a l)) := by
    intro a
    rw [Finset.prod_ite, Finset.prod_mul_distrib, Finset.filter_eq', if_pos (mem_univ _),
      prod_singleton, prod_singleton]
    have : (univ.filter fun l => ¬ l = i) = univ.erase i := by
      ext l; simp
    rw [this, ← mul_prod_erase univ (fun l => π (a l)) (mem_univ i)]
    ring
  simp only [h]
  have hps := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset X))
    (fun l t => if l = i then π t * F t else π t)
  rw [Fintype.piFinset_univ] at hps
  rw [← hps]
  have h2 : ∀ l : Fin n, (∑ t, if l = i then π t * F t else π t) =
      if l = i then ∑ t, π t * F t else 1 := by
    intro l
    split_ifs
    · rfl
    · exact hπ
  simp only [h2, prod_ite_eq', mem_univ, if_true]

theorem sum_pi_prod_mul_mul_apply {n : ℕ} (π F H : X → ℝ) (hπ : ∑ t, π t = 1) {j k : Fin n}
    (hjk : j ≠ k) :
    ∑ a : Fin n → X, (∏ l, π (a l)) * F (a j) * H (a k) =
      (∑ t, π t * F t) * ∑ t, π t * H t := by
  classical
  set g : Fin n → X → ℝ := fun l t =>
    if l = j then π t * F t else if l = k then π t * H t else π t with hg
  have h : ∀ a : Fin n → X, (∏ l, π (a l)) * F (a j) * H (a k) = ∏ l, g l (a l) := by
    intro a
    have e : ∀ l, g l (a l) = π (a l) * (if l = j then F (a l) else 1) *
        (if l = k then H (a l) else 1) := by
      intro l
      simp only [hg]
      by_cases h1 : l = j
      · subst h1; simp [hjk]
      · by_cases h2 : l = k
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp only [e, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  simp only [h]
  have hps := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset X)) g
  rw [Fintype.piFinset_univ] at hps
  rw [← hps]
  have h2 : ∀ l : Fin n, ∑ t, g l t = (if l = j then ∑ t, π t * F t else 1) *
      (if l = k then ∑ t, π t * H t else 1) := by
    intro l
    simp only [hg]
    by_cases h1 : l = j
    · subst h1; simp [hjk]
    · by_cases h3 : l = k
      · subst h3; simp [h1]
      · simp [h1, h3, hπ]
  simp only [h2, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]

/-- **`L²` sampling error under a probability weight.** -/
theorem sum_pi_prod_sq_sum_eq {n : ℕ} (π h : X → ℝ) (hπ : ∑ t, π t = 1)
    (h0 : ∑ t, π t * h t = 0) :
    ∑ a : Fin n → X, (∏ l, π (a l)) * (∑ j, h (a j)) ^ 2 = n * ∑ t, π t * h t ^ 2 := by
  have e : ∀ a : Fin n → X, (∏ l, π (a l)) * (∑ j, h (a j)) ^ 2 =
      ∑ j, ∑ k, (∏ l, π (a l)) * h (a j) * h (a k) := by
    intro a
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [e]
  rw [sum_comm]
  have e2 : ∀ j : Fin n, ∑ a : Fin n → X, ∑ k, (∏ l, π (a l)) * h (a j) * h (a k) =
      ∑ t, π t * h t ^ 2 := by
    intro j
    rw [sum_comm]
    rw [← add_sum_erase _ _ (mem_univ j)]
    have hd : ∑ a : Fin n → X, (∏ l, π (a l)) * h (a j) * h (a j) = ∑ t, π t * h t ^ 2 := by
      rw [← sum_pi_prod_mul_apply π (fun t => h t ^ 2) hπ j]
      exact sum_congr rfl fun a _ => by ring
    rw [hd]
    have ho : ∑ k ∈ univ.erase j, ∑ a : Fin n → X, (∏ l, π (a l)) * h (a j) * h (a k) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      rw [sum_pi_prod_mul_mul_apply π h h hπ (Ne.symm (ne_of_mem_erase hk)), h0, zero_mul]
    rw [ho, add_zero]
  simp only [e2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Bogolyubov positivity split.** For weights `c ≥ 0` (e.g. `‖μ̂‖⁴`) and phases `θ`, the
frequencies in `P` (ambient ball and new spectrum) contribute at least `c (1 − θ²/2)` and the rest
at least `−c`. -/
theorem sum_mul_cos_ge {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    {c θ : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∑ i ∈ s.filter P, c i * (1 - θ i ^ 2 / 2) - ∑ i ∈ s.filter (fun i => ¬ P i), c i ≤
      ∑ i ∈ s, c i * Real.cos (θ i) := by
  rw [← sum_filter_add_sum_filter_not s P, sub_eq_add_neg, ← sum_neg_distrib]
  refine add_le_add (sum_le_sum fun i _ => ?_) (sum_le_sum fun i _ => ?_)
  · exact mul_le_mul_of_nonneg_left Real.one_sub_sq_div_two_le_cos (hc i)
  · have := Real.neg_one_le_cos (θ i)
    nlinarith [hc i]

end Sample

end Erdos142Lean.CapSet.BigJump
