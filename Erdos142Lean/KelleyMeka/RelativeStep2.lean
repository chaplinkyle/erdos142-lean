/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.KelleyMeka.HalvedBohr
import Erdos142Lean.KelleyMeka.RelativeUnbalancing

/-!
# Kelley–Meka step 2 relative to a regular Bohr set

Converts the weighted moment of the balanced autocorrelation (step 1) into the level-set
statement used by relative sifting: unbalancing is applied to `f/2 ≥ -1`, and regularity of
`B` shows `f ≤ c(1_A ∘ 1_A) - 1 + 2κ/α` on the support of the weight.
-/

namespace Erdos142Lean.KelleyMeka
open Finset Erdos142Lean.Fourier Erdos142Lean.Bohr

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- `(a - αb) ∘ (a - αb) = a ∘ a - α(a ⋆ b) - α(b ⋆ a) + α²(b ∘ b)`. -/
lemma autocorrR_sub_smul (a b : G → ℝ) (α : ℝ) (x : G) :
    autocorrR (fun y => a y - α * b y) x = autocorrR a x - α * ∑ y, a y * b (y + x) -
      α * ∑ y, b y * a (y + x) + α ^ 2 * autocorrR b x := by
  simp only [autocorrR, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- Regularity: for `S ⊆ B(Γ, ρ)` and `x ∈ B(Γ, τ)`, `|S ∩ (B(Γ, ρ) - x)| ≥ |S| - κ|B(Γ, ρ)|`
when `|B(Γ, ρ + τ)| ≤ (1 + κ)|B(Γ, ρ)|`. -/
lemma sum_indR_mul_indR_add_ge (Γ : Finset (AddChar G ℂ)) {ρ τ κ : ℝ} (hτ : 0 ≤ τ)
    (S : Finset G) (hS : S ⊆ bohr Γ ρ)
    (hreg : ((bohr Γ (ρ + τ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    {x : G} (hx : x ∈ bohr Γ τ) :
    (S.card : ℝ) - κ * (bohr Γ ρ).card ≤ ∑ y, indR S y * indR (bohr Γ ρ) (y + x) := by
  rw [sum_indR_mul_indR]
  have h := card_filter_map_mem_ge S (bohr Γ ρ) (bohr Γ (ρ + τ)) (· + x) (add_left_injective x)
    hS (bohr_mono (by linarith)) fun y hy => add_mem_bohr hy hx
  linarith

/-- `0 ≤ ∑_y 1_S(y) 1_D(y + x) ≤ |S|`. -/
lemma sum_indR_mul_indR_add_mem (S D : Finset G) (x : G) :
    0 ≤ ∑ y, indR S y * indR D (y + x) ∧ ∑ y, indR S y * indR D (y + x) ≤ S.card := by
  rw [sum_indR_mul_indR]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast Finset.card_filter_le _ _⟩

/-- `∑_y 1_D(y) 1_S(y + x) = ∑_y 1_S(y) 1_D(y - x)`. -/
lemma sum_indR_swap (S D : Finset G) (x : G) :
    ∑ y, indR D y * indR S (y + x) = ∑ y, indR S y * indR D (y + -x) :=
  Fintype.sum_equiv (Equiv.addRight x) _ _ fun y => by
    simp only [Equiv.coe_addRight, add_neg_cancel_right]; ring

/-- The autocorrelation of `1_D` vanishes off `D - D`; for `D ⊆ B(Γ, s)` it lives in
`B(Γ, 2s)`. -/
lemma autocorrR_indR_ne_zero_mem (Γ : Finset (AddChar G ℂ)) {s : ℝ} (D : Finset G)
    (hD : D ⊆ bohr Γ s) {x : G} (hx : autocorrR (indR D) x ≠ 0) : x ∈ bohr Γ (s + s) := by
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hyD : y ∈ D := by by_contra h; simp [indR, h] at hy
  have hyxD : y + x ∈ D := by by_contra h; simp [indR, h] at hy
  have := sub_mem_bohr (hD hyxD) (hD hyD)
  rwa [add_sub_cancel_left] at this

omit [DecidableEq G] in
/-- A halved Bohr set lies in the original Bohr set of twice the radius. -/
lemma bohr_halve_subset (hinj : Function.Injective fun x : G => x + x)
    (Γ : Finset (AddChar G ℂ)) (r : ℝ) : bohr (halveChars hinj Γ) r ⊆ bohr Γ (r + r) := by
  intro x hx
  obtain ⟨z, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) x
  have h : ∀ γ ∈ Γ, ‖γ z - 1‖ ≤ r := (add_self_mem_bohr_halve hinj Γ r z).1 hx |> mem_bohr.1
  exact add_mem_bohr (mem_bohr.2 h) (mem_bohr.2 h)

/-- **Relative step 2 and level-set preparation.** Let `A ⊆ B = B(Γ, ρ)` with
`α = |A|/|B|`, `c = |B|/|A|²`, `F = 1_A - α1_B`, `B` regular to scale `τ` with `2κ/α ≤ ε/8`,
and `ν = l ∘ l` (`l ≥ 0`) supported in `B(Γ, τ)`. If `∑ν|c(F ∘ F)|^K ≥ (∑ν)ε^K` and the
unbalancing parameters hold, then with `Z = c(1_A ∘ 1_A)` and `T = {Z ≤ 1 + ε/8}`:
`∑νZ^p ≥ (∑ν)((1 + ε/4)^p - (1 + ε/8)^p)` and `∑ν 1_T (1_A ∘ 1_A)^p ≤ ηₛ∑ν(1_A ∘ 1_A)^p`,
which is the input of `exists_relSift`. -/
theorem relative_unbalance_sift (Γ : Finset (AddChar G ℂ)) {ρ τ κ ε α c : ℝ} (hτ : 0 ≤ τ)
    (hε : 0 < ε) (A : Finset G) (hA : A.Nonempty) (hAB : A ⊆ bohr Γ ρ)
    (hα : α = (A.card : ℝ) / (bohr Γ ρ).card) (hc : c = ((bohr Γ ρ).card : ℝ) / A.card ^ 2)
    (hreg : ((bohr Γ (ρ + τ)).card : ℝ) ≤ (1 + κ) * (bohr Γ ρ).card)
    (hη : 2 * κ * (bohr Γ ρ).card / A.card ≤ ε / 8)
    (l : G → ℝ) (hl : ∀ x, 0 ≤ l x) (hsupp : ∀ x, autocorrR l x ≠ 0 → x ∈ bohr Γ τ)
    {K k p : ℕ} (hK : 1 ≤ K) (hKk : K ≤ k) (hk : Odd k) (hk4 : (3 / 4 : ℝ) ^ k ≤ 1 / 4)
    (hW : 0 < ∑ x, autocorrR l x)
    (hmom : (∑ x, autocorrR l x) * ε ^ K ≤ ∑ x, autocorrR l x *
      |c * autocorrR (fun y => indR A y - α * indR (bohr Γ ρ) y) x| ^ K)
    (hp : 4 * (((bohr Γ ρ).card : ℝ) / A.card) ^ k * (1 + ε / 4) ^ p ≤
      (ε / 2) ^ k * (1 + 3 * ε / 8) ^ p)
    {ηs : ℝ} (hηs : 0 ≤ ηs) (hpar : (1 + ε / 8) ^ p ≤ ηs * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p)) :
    (∑ x, autocorrR l x) * ((1 + ε / 4) ^ p - (1 + ε / 8) ^ p) ≤
        ∑ x, autocorrR l x * (c * autocorrR (indR A) x) ^ p ∧
      ∑ x, autocorrR l x * ((if x ∈ univ.filter (fun x => c * autocorrR (indR A) x ≤ 1 + ε / 8)
          then (1 : ℝ) else 0) * autocorrR (indR A) x ^ p) ≤
        ηs * ∑ x, autocorrR l x * autocorrR (indR A) x ^ p := by
  classical
  have hB0 : (0 : ℝ) < (bohr Γ ρ).card := by
    obtain ⟨a, ha⟩ := hA; exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, hAB ha⟩)
  have hA0 : (0 : ℝ) < A.card := Nat.cast_pos.2 hA.card_pos
  have hAleB : (A.card : ℝ) ≤ (bohr Γ ρ).card := by exact_mod_cast Finset.card_le_card hAB
  have hreg2 : ∀ x, autocorrR l x ≠ 0 →
      (A.card : ℝ) - κ * (bohr Γ ρ).card ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + x) ∧
      (A.card : ℝ) - κ * (bohr Γ ρ).card ≤ ∑ y, indR A y * indR (bohr Γ ρ) (y + -x) :=
    fun x hx => ⟨sum_indR_mul_indR_add_ge Γ hτ A hAB hreg (hsupp x hx),
      sum_indR_mul_indR_add_ge Γ hτ A hAB hreg (neg_mem_bohr (hsupp x hx))⟩
  generalize hBdef : bohr Γ ρ = B at *
  have hc0 : 0 < c := by rw [hc]; positivity
  set ν : G → ℝ := autocorrR l with hν
  have hν0 : ∀ x, 0 ≤ ν x := fun x => Finset.sum_nonneg fun y _ => mul_nonneg (hl y) (hl _)
  set Z : G → ℝ := fun x => c * autocorrR (indR A) x with hZ
  set F : G → ℝ := fun y => indR A y - α * indR B y with hF
  have hid : ∀ x, c * autocorrR F x = Z x -
      (∑ y, indR A y * indR B (y + x) + ∑ y, indR A y * indR B (y + -x)) / A.card +
        autocorrR (indR B) x / B.card := by
    intro x
    rw [hF, autocorrR_sub_smul, sum_indR_swap A B x, hZ, hc, hα]
    field_simp
    ring
  have hAA := fun x => sum_indR_mul_indR_add_mem A A x
  have hBB := fun x => sum_indR_mul_indR_add_mem B B x
  have hAB1 := fun x => sum_indR_mul_indR_add_mem A B x
  have hZ0 : ∀ x, 0 ≤ Z x := fun x => mul_nonneg hc0.le (hAA x).1
  have hZle : ∀ x, Z x ≤ B.card / A.card := by
    intro x
    have := mul_le_mul_of_nonneg_left (hAA x).2 hc0.le
    calc Z x ≤ c * A.card := this
      _ = B.card / A.card := by rw [hc]; field_simp
  have hflow : ∀ x, -2 ≤ c * autocorrR F x := by
    intro x
    rw [hid]
    have h1 : (∑ y, indR A y * indR B (y + x) + ∑ y, indR A y * indR B (y + -x)) / A.card ≤ 2 :=
      by rw [div_le_iff₀ hA0]; linarith [(hAB1 x).2, (hAB1 (-x)).2]
    have h2 : 0 ≤ autocorrR (indR B) x / B.card := div_nonneg (hBB x).1 hB0.le
    linarith [hZ0 x]
  have hfup : ∀ x, c * autocorrR F x ≤ 2 * (B.card / A.card) := by
    intro x
    rw [hid]
    have h1 : 0 ≤ (∑ y, indR A y * indR B (y + x) + ∑ y, indR A y * indR B (y + -x)) / A.card :=
      div_nonneg (add_nonneg (hAB1 x).1 (hAB1 (-x)).1) hA0.le
    have h2 : autocorrR (indR B) x / B.card ≤ 1 := by
      rw [div_le_one hB0]; exact (hBB x).2
    have h3 : 1 ≤ (B.card : ℝ) / A.card := by rw [le_div_iff₀ hA0]; linarith
    linarith [hZle x]
  set η := 2 * κ * B.card / A.card with hηdef
  have hfsupp : ∀ x, ν x ≠ 0 → c * autocorrR F x ≤ Z x - 1 + η := by
    intro x hx
    obtain ⟨g1, g2⟩ := hreg2 x hx
    rw [hid]
    have h2 : autocorrR (indR B) x / B.card ≤ 1 := by
      rw [div_le_one hB0]; exact (hBB x).2
    have h1 : 2 - η ≤
        (∑ y, indR A y * indR B (y + x) + ∑ y, indR A y * indR B (y + -x)) / A.card := by
      rw [hηdef, le_div_iff₀ hA0]
      have : 2 * κ * B.card / A.card * A.card = 2 * κ * B.card := by field_simp
      nlinarith
    linarith
  set W := ∑ x, ν x with hWdef
  have hmom' : W * (ε / 2) ^ K ≤ ∑ x, ν x * |c / 2 * autocorrR F x| ^ K := by
    have e : ∀ x, ν x * |c / 2 * autocorrR F x| ^ K =
        ν x * |c * autocorrR F x| ^ K / 2 ^ K := fun x => by
      rw [show c / 2 * autocorrR F x = c * autocorrR F x / 2 by ring, abs_div, div_pow]
      simp
      ring
    simp_rw [e, ← Finset.sum_div, div_pow]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    exact hmom
  have hp' : 4 * (B.card / (A.card : ℝ)) ^ k * (1 + ε / 2 / 2) ^ p ≤
      (ε / 2) ^ k * (1 + 3 * (ε / 2) / 4) ^ p := by
    rw [show ε / 2 / 2 = ε / 4 by ring, show 3 * (ε / 2) / 4 = 3 * ε / 8 by ring]; exact hp
  have hunb := relative_unbalancing l F hl (c := c / 2) (L := B.card / A.card) (ε := ε / 2)
    (by positivity) (by positivity) hK hKk hk hk4 hW
    (fun x => by linarith [hflow x]) (fun x => by linarith [hfup x]) hmom' hp'
  rw [show ε / 2 / 2 = ε / 4 by ring] at hunb
  set θ := 1 + ε / 8 with hθ
  set T := univ.filter (fun x => c * autocorrR (indR A) x ≤ θ) with hT
  have hpt : ∀ x, ν x * (1 + c / 2 * autocorrR F x) ^ p ≤
      ν x * ((if x ∈ T then (1 : ℝ) else 0) * θ ^ p) +
        ν x * ((if x ∈ T then (0 : ℝ) else 1) * Z x ^ p) := by
    intro x
    by_cases hx : ν x = 0
    · simp [hx]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hν0 x)
    have hY0 : 0 ≤ 1 + c / 2 * autocorrR F x := by
      have := hflow x; linarith
    have hYle : 1 + c / 2 * autocorrR F x ≤ (Z x + 1 + η) / 2 := by
      have := hfsupp x hx; linarith
    by_cases hxT : x ∈ T
    · simp only [hxT, if_true, one_mul, zero_mul, add_zero]
      refine pow_le_pow_left₀ hY0 ?_ p
      have : Z x ≤ θ := (Finset.mem_filter.1 hxT).2
      linarith
    · simp only [hxT, if_false, zero_mul, one_mul, zero_add]
      refine pow_le_pow_left₀ hY0 ?_ p
      have : θ < Z x := by
        rw [hT, Finset.mem_filter] at hxT; push Not at hxT; exact hxT (Finset.mem_univ _)
      linarith
  have hsplit : W * (1 + ε / 4) ^ p ≤ W * θ ^ p +
      ∑ x, ν x * ((if x ∈ T then (0 : ℝ) else 1) * Z x ^ p) := by
    refine hunb.trans ((Finset.sum_le_sum fun x _ => hpt x).trans ?_)
    rw [Finset.sum_add_distrib]
    have h1 : ∑ x, ν x * ((if x ∈ T then (1 : ℝ) else 0) * θ ^ p) ≤ W * θ ^ p := by
      rw [hWdef, Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hν0 x)
      have : 0 ≤ θ ^ p := pow_nonneg (by positivity) _
      split_ifs <;> linarith
    linarith
  have hR : ∀ x, ν x * ((if x ∈ T then (0 : ℝ) else 1) * Z x ^ p) ≤ ν x * Z x ^ p := by
    intro x
    refine mul_le_mul_of_nonneg_left ?_ (hν0 x)
    have := pow_nonneg (hZ0 x) p
    split_ifs <;> linarith
  have hlowZ : W * ((1 + ε / 4) ^ p - θ ^ p) ≤ ∑ x, ν x * Z x ^ p := by
    have := Finset.sum_le_sum fun x (_ : x ∈ univ) => hR x
    linarith
  have hTZ : ∑ x, ν x * ((if x ∈ T then (1 : ℝ) else 0) * Z x ^ p) ≤ W * θ ^ p := by
    rw [hWdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hν0 x)
    by_cases hxT : x ∈ T
    · simp only [hxT, if_true, one_mul]
      exact pow_le_pow_left₀ (hZ0 x) (Finset.mem_filter.1 hxT).2 p
    · simp only [hxT, if_false, zero_mul]; exact pow_nonneg (by positivity) _
  have hZp : ∀ x, Z x ^ p = c ^ p * autocorrR (indR A) x ^ p := fun x => by rw [hZ, mul_pow]
  refine ⟨hlowZ, ?_⟩
  have hcp : 0 < c ^ p := pow_pos hc0 p
  refine le_of_mul_le_mul_left ?_ hcp
  have e1 : c ^ p * ∑ x, ν x * ((if x ∈ T then (1 : ℝ) else 0) * autocorrR (indR A) x ^ p) =
      ∑ x, ν x * ((if x ∈ T then (1 : ℝ) else 0) * Z x ^ p) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [hZp]; ring
  have e2 : c ^ p * (ηs * ∑ x, ν x * autocorrR (indR A) x ^ p) =
      ηs * ∑ x, ν x * Z x ^ p := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hZp]; ring
  rw [e1, e2]
  calc _ ≤ W * θ ^ p := hTZ
    _ ≤ ηs * (W * ((1 + ε / 4) ^ p - θ ^ p)) := by
        have := mul_le_mul_of_nonneg_left hpar hW.le; nlinarith
    _ ≤ ηs * ∑ x, ν x * Z x ^ p := mul_le_mul_of_nonneg_left hlowZ hηs

end Erdos142Lean.KelleyMeka
