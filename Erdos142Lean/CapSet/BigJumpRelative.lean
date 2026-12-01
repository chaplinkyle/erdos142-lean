/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.CapSet.BigJumpGeneral

/-!
# Relative energy steps: localisation, translates, heavy cosets, level sets

Round 13 of `docs/BIGJUMP_GENERAL.md`. Notation as in `BigJumpGeneral`: `count(V)` is
`selfOverlap V A`, `c_V(g) = |A ∩ (g + V)|`.

* `card_mul_selfOverlap_eq_sum` (**localisation**): for `V' ≤ V`,
  `|V| · count_{V'}(A) = ∑_g count_{V'}(A ∩ (g + V))`. An energy step from `V` to `V'` is a
  weighted average of *local* steps inside the `V`-cosets, with weights `∝ |A ∩ coset|²`.
* `card_mul_translateOverlap_eq` and `translateOverlap_le_selfOverlap`: for every `x`,
  `#{(a, b) ∈ A² | a - b - x ∈ V} ≤ count(V)`. A Kelley–Meka-type output
  "`μ_A ∘ μ_A` averages `≥ 1 + c` over some translate `x + V`" is already a *global energy*
  increment `E_V ≥ 1 + c`; no common translate is needed in a weighted average either
  (`sum_weight_translateOverlap_le`).
* `sum_cosetCount`, `sum_sq_cosetCount_light_le`: cosets with fewer than `θ` points carry
  at most `θ |V| |A|` of `∑ c_V²`; with `θ = |A||V| / (2|G|)` that is at most half.
* `relative_step_of_local_avg`, `relative_step_of_local`: if every heavy `V`-coset has local
  energy `≥ 1 + ε` at one common `V' ≤ V` (or their `|A ∩ coset|²`-weighted average), then
  `E_{V'} ≥ (1 + ε/2) E_V` (light cosets are covered by the local floor
  `card_mul_cosetCount_sq_le`).
* `card_levelSet_mul_add_ge` (**level sets**): `#{x ∈ V | |A ∩ (A + x)| ≥ t} · |A| + t|V| ≥
  count(V)`; a jump `E_V ≥ K` forces `{μ_A ∘ μ_A ≥ K/2}` to have measure `≥ αK / (2[G:V])`.
* `sum_sq_conv_le_l1`: Young's inequality `‖h * f‖₂ ≤ ‖h‖₁ ‖f‖₂` (squared), which prices an
  approximate factorisation `σ' ≈ σ * τ` of Bohr measures.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

variable {G : Type*} [AddCommGroup G] [Fintype G]
variable (V V' : AddSubgroup G) [DecidablePred (· ∈ V)] [DecidablePred (· ∈ V')] (A : Finset G)

/-- **Localisation.** For `V' ≤ V`, `|V| · count_{V'}(A) = ∑_g count_{V'}(A ∩ (g + V))`. -/
theorem card_mul_selfOverlap_eq_sum (h : V' ≤ V) :
    (carrierFinset V).card * selfOverlap V' A =
      ∑ g, selfOverlap V' (A.filter (fun a => a - g ∈ V)) := by
  have hloc : ∀ g, selfOverlap V' (A.filter (fun a => a - g ∈ V)) =
      ∑ x ∈ A, ∑ y ∈ A, if (x - g ∈ V ∧ y - g ∈ V) ∧ x - y ∈ V' then 1 else 0 := by
    intro g
    simp only [selfOverlap, card_filter, sum_product, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp_all
    · exact (sum_eq_zero fun y _ => by simp [hx]).symm
  simp_rw [hloc]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset G))]
  simp only [selfOverlap, card_filter, sum_product, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hxy : x - y ∈ V'
  · simp only [hxy, and_true, if_true, mul_one]
    rw [← card_filter, card_filter_sub_mem_and V x y, if_pos (h hxy)]
  · simp [hxy]

/-- `#{(a, b) ∈ A² | a - b - x ∈ V}`: the overlap of `A` with itself along the translate
`x + V`. -/
def translateOverlap (x : G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 - p.2 - x ∈ V)).card

omit [Fintype G] in
lemma card_filter_sub_mem_and' [Fintype G] (a b x : G) :
    (univ.filter (fun g => a - g ∈ V ∧ b - (g - x) ∈ V)).card =
      if a - b - x ∈ V then (carrierFinset V).card else 0 := by
  have e : univ.filter (fun g => a - g ∈ V ∧ b - (g - x) ∈ V) =
      univ.filter (fun g => a - g ∈ V ∧ (b + x) - g ∈ V) := by
    ext g
    simp only [mem_filter, mem_univ, true_and]
    rw [show b - (g - x) = b + x - g by abel]
  rw [e, card_filter_sub_mem_and V a (b + x)]
  simp only [show a - (b + x) = a - b - x by abel]

/-- `|V| · translateOverlap(x) = ∑_g c_V(g) c_V(g - x)`. -/
theorem card_mul_translateOverlap_eq (x : G) :
    (carrierFinset V).card * translateOverlap V A x =
      ∑ g, cosetCount V A g * cosetCount V A (g - x) := by
  have h1 : ∀ g, cosetCount V A g * cosetCount V A (g - x) =
      ∑ a ∈ A, ∑ b ∈ A, if a - g ∈ V ∧ b - (g - x) ∈ V then 1 else 0 := by
    intro g
    simp only [cosetCount, card_filter, sum_mul_sum, ite_and]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset G))]
  have h2 : ∀ a b : G, (∑ g, if a - g ∈ V ∧ b - (g - x) ∈ V then 1 else 0) =
      if a - b - x ∈ V then (carrierFinset V).card else 0 := by
    intro a b
    rw [← card_filter_sub_mem_and' V a b x, card_filter]
  simp_rw [h2]
  rw [translateOverlap, card_filter, sum_product, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

omit [Fintype G] in
/-- **Translates never beat the subgroup.** `#{a - b ∈ x + V} ≤ #{a - b ∈ V}`. -/
theorem translateOverlap_le_selfOverlap [Finite G] (x : G) :
    translateOverlap V A x ≤ selfOverlap V A := by
  have := Fintype.ofFinite G
  have hv := carrierFinset_card_pos V
  refine Nat.le_of_mul_le_mul_left ?_ hv
  rw [card_mul_translateOverlap_eq, ← sum_sq_cosetCount]
  have hs : ∑ g, cosetCount V A (g - x) ^ 2 = ∑ g, cosetCount V A g ^ 2 :=
    Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
  have key : 2 * ∑ g, cosetCount V A g * cosetCount V A (g - x) ≤
      2 * ∑ g, cosetCount V A g ^ 2 := by
    calc 2 * ∑ g, cosetCount V A g * cosetCount V A (g - x)
        = ∑ g, 2 * (cosetCount V A g * cosetCount V A (g - x)) := by rw [mul_sum]
      _ ≤ ∑ g, (cosetCount V A g ^ 2 + cosetCount V A (g - x) ^ 2) :=
          sum_le_sum fun g _ => by nlinarith [sq_nonneg ((cosetCount V A g : ℤ) -
            cosetCount V A (g - x))]
      _ = 2 * ∑ g, cosetCount V A g ^ 2 := by rw [sum_add_distrib, hs]; ring
  omega

/-- Weighted form: for weights `τ ≥ 0` with `∑ τ = 1`,
`∑_x τ(x) · translateOverlap(x) ≤ count(V)`. -/
theorem sum_weight_translateOverlap_le (τ : G → ℝ) (hτ : ∀ x, 0 ≤ τ x) (h1 : ∑ x, τ x = 1) :
    ∑ x, τ x * (translateOverlap V A x : ℝ) ≤ selfOverlap V A := by
  calc ∑ x, τ x * (translateOverlap V A x : ℝ) ≤ ∑ x, τ x * (selfOverlap V A : ℝ) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast translateOverlap_le_selfOverlap V A x) (hτ x)
    _ = selfOverlap V A := by rw [← sum_mul, h1, one_mul]

/-- `∑_g c_V(g) = |V| · |A|`. -/
theorem sum_cosetCount : ∑ g, cosetCount V A g = (carrierFinset V).card * A.card := by
  simp only [cosetCount, card_filter]
  rw [sum_comm]
  calc ∑ a ∈ A, ∑ g, (if a - g ∈ V then 1 else 0)
      = ∑ _a ∈ A, (carrierFinset V).card := by
        refine sum_congr rfl fun a _ => ?_
        rw [← card_filter, card_filter_sub_mem V a]
    _ = (carrierFinset V).card * A.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Light cosets carry little energy.** `∑_{c_V(g) < θ} c_V(g)² ≤ θ |V| |A|`. -/
theorem sum_sq_cosetCount_light_le (θ : ℕ) :
    ∑ g ∈ univ.filter (fun g => cosetCount V A g < θ), cosetCount V A g ^ 2 ≤
      θ * ((carrierFinset V).card * A.card) := by
  calc ∑ g ∈ univ.filter (fun g => cosetCount V A g < θ), cosetCount V A g ^ 2
      ≤ ∑ g ∈ univ.filter (fun g => cosetCount V A g < θ), θ * cosetCount V A g := by
        refine sum_le_sum fun g hg => ?_
        simp only [mem_filter] at hg
        rw [sq]
        exact Nat.mul_le_mul_right _ hg.2.le
    _ ≤ ∑ g, θ * cosetCount V A g :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ = θ * ((carrierFinset V).card * A.card) := by rw [← mul_sum, sum_cosetCount]

/-- With `2θ|G| ≤ |A||V|`, light cosets (`c_V < θ`) carry at most half of `∑ c_V²`. -/
theorem two_mul_sum_sq_light_le (θ : ℕ) (hθ : 2 * θ * Fintype.card G ≤ A.card *
    (carrierFinset V).card) :
    2 * ∑ g ∈ univ.filter (fun g => cosetCount V A g < θ), cosetCount V A g ^ 2 ≤
      ∑ g, cosetCount V A g ^ 2 := by
  have hl := sum_sq_cosetCount_light_le V A θ
  have hf := card_sq_mul_le_selfOverlap V A
  have hs := sum_sq_cosetCount V A
  set v := (carrierFinset V).card
  have hv : 0 < v := carrierFinset_card_pos V
  have hG : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨0⟩
  -- `2 · light · |G| ≤ 2θ|G| · v|A| ≤ |A|² v² ≤ |G| · v · count = |G| · ∑ c²`
  have : 2 * (∑ g ∈ univ.filter (fun g => cosetCount V A g < θ), cosetCount V A g ^ 2) *
      Fintype.card G ≤ (∑ g, cosetCount V A g ^ 2) * Fintype.card G := by
    calc 2 * (∑ g ∈ univ.filter (fun g => cosetCount V A g < θ), cosetCount V A g ^ 2) *
          Fintype.card G ≤ 2 * (θ * (v * A.card)) * Fintype.card G := by gcongr
      _ = (2 * θ * Fintype.card G) * (v * A.card) := by ring
      _ ≤ (A.card * v) * (v * A.card) := Nat.mul_le_mul_right _ hθ
      _ = v * (A.card ^ 2 * v) := by ring
      _ ≤ v * (Fintype.card G * selfOverlap V A) := Nat.mul_le_mul_left _ hf
      _ = (∑ g, cosetCount V A g ^ 2) * Fintype.card G := by rw [hs]; ring
  exact Nat.le_of_mul_le_mul_right this hG

omit [Fintype G] in
/-- Inside one `V`-coset every difference lies in `V`. -/
theorem selfOverlap_restrict_eq (g : G) :
    selfOverlap V (A.filter (fun a => a - g ∈ V)) = cosetCount V A g ^ 2 := by
  rw [selfOverlap, filter_true_of_mem, card_product, cosetCount, sq]
  rintro ⟨x, y⟩ hp
  simp only [mem_product, mem_filter] at hp
  have := V.sub_mem hp.1.2 hp.2.2
  convert this using 1
  abel

/-- **Local floor.** For `V' ≤ V`, `|V'| · c_V(g)² ≤ |V| · count_{V'}(A ∩ (g + V))`. -/
theorem card_mul_cosetCount_sq_le (h : V' ≤ V) (g : G) :
    (carrierFinset V').card * cosetCount V A g ^ 2 ≤
      (carrierFinset V).card * selfOverlap V' (A.filter (fun a => a - g ∈ V)) := by
  have := card_mul_selfOverlap_le V' V (A.filter (fun a => a - g ∈ V)) h
  rwa [selfOverlap_restrict_eq] at this

/-- **Relative step from an averaged local step.** Let `V' ≤ V` and `2θ|G| ≤ |A||V|`. If the
local energies at `V'` of the heavy `V`-cosets (`≥ θ` points of `A`), averaged with weights
`|A ∩ coset|²`, are `≥ 1 + ε`, then
`(1 + ε/2) · |V'| · count(V) ≤ |V| · count(V')`, i.e. `E_{V'} ≥ (1 + ε/2) E_V`. The subgroup
`V'` must be common to all heavy cosets; no common translate is needed. -/
theorem relative_step_of_local_avg (h : V' ≤ V) {ε : ℝ} (hε : 0 ≤ ε) (θ : ℕ)
    (hθ : 2 * θ * Fintype.card G ≤ A.card * (carrierFinset V).card)
    (hloc : (1 + ε) * ((carrierFinset V').card *
      ∑ g ∈ univ.filter (fun g => θ ≤ cosetCount V A g), (cosetCount V A g : ℝ) ^ 2) ≤
        (carrierFinset V).card * ∑ g ∈ univ.filter (fun g => θ ≤ cosetCount V A g),
          (selfOverlap V' (A.filter (fun a => a - g ∈ V)) : ℝ)) :
    (1 + ε / 2) * ((carrierFinset V').card * selfOverlap V A : ℝ) ≤
      (carrierFinset V).card * selfOverlap V' A := by
  set v := ((carrierFinset V).card : ℝ) with hvd
  set v' := ((carrierFinset V').card : ℝ) with hv'd
  have hv : 0 < v := by rw [hvd]; exact_mod_cast carrierFinset_card_pos V
  set c : G → ℝ := fun g => (cosetCount V A g : ℝ) with hcd
  set s : G → ℝ := fun g => (selfOverlap V' (A.filter (fun a => a - g ∈ V)) : ℝ) with hsd
  set P : G → Prop := fun g => θ ≤ cosetCount V A g
  -- light part at most half
  have hl := two_mul_sum_sq_light_le V A θ hθ
  have hl' : 2 * ∑ g ∈ univ.filter (fun g => ¬P g), c g ^ 2 ≤ ∑ g, c g ^ 2 := by
    have e : univ.filter (fun g => ¬P g) = univ.filter (fun g => cosetCount V A g < θ) := by
      ext g; simp [P]
    rw [e, hcd]
    beta_reduce
    exact_mod_cast hl
  have hsplit : ∑ g, c g ^ 2 = ∑ g ∈ univ.filter P, c g ^ 2 +
      ∑ g ∈ univ.filter (fun g => ¬P g), c g ^ 2 := (sum_filter_add_sum_filter_not _ _ _).symm
  have hsplit' : ∑ g, s g = ∑ g ∈ univ.filter P, s g +
      ∑ g ∈ univ.filter (fun g => ¬P g), s g := (sum_filter_add_sum_filter_not _ _ _).symm
  have hH : (1 + ε) * (v' * ∑ g ∈ univ.filter P, c g ^ 2) ≤ v * ∑ g ∈ univ.filter P, s g :=
    hloc
  have hL : v' * ∑ g ∈ univ.filter (fun g => ¬P g), c g ^ 2 ≤
      v * ∑ g ∈ univ.filter (fun g => ¬P g), s g := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun g _ => ?_
    have := card_mul_cosetCount_sq_le V V' A h g
    rw [hcd, hsd, hvd, hv'd]
    beta_reduce
    exact_mod_cast this
  have hcount : v * (selfOverlap V A : ℝ) = ∑ g, c g ^ 2 := by
    have := sum_sq_cosetCount V A
    rw [hcd, hvd]
    beta_reduce
    exact_mod_cast this.symm
  have hcount' : v * (selfOverlap V' A : ℝ) = ∑ g, s g := by
    have := card_mul_selfOverlap_eq_sum V V' A h
    rw [hsd, hvd]
    beta_reduce
    exact_mod_cast this
  have hv'0 : 0 ≤ v' := by positivity
  -- `(1 + ε/2) v' ∑ c² ≤ v ∑ s`
  have key : (1 + ε / 2) * (v' * ∑ g, c g ^ 2) ≤ v * ∑ g, s g := by
    rw [hsplit, hsplit']
    set H := ∑ g ∈ univ.filter P, c g ^ 2
    set Lt := ∑ g ∈ univ.filter (fun g => ¬P g), c g ^ 2
    have hLH : Lt ≤ H := by linarith
    have : 0 ≤ ε * v' * (H - Lt) := by
      apply mul_nonneg (mul_nonneg hε hv'0); linarith
    nlinarith
  have : v * ((1 + ε / 2) * (v' * selfOverlap V A)) ≤ v * (v * selfOverlap V' A) := by
    calc v * ((1 + ε / 2) * (v' * selfOverlap V A)) =
          (1 + ε / 2) * (v' * (v * selfOverlap V A)) := by ring
      _ = (1 + ε / 2) * (v' * ∑ g, c g ^ 2) := by rw [hcount]
      _ ≤ v * ∑ g, s g := key
      _ = v * (v * selfOverlap V' A) := by rw [hcount']
  exact le_of_mul_le_mul_left this hv

/-- **Relative step from local steps.** If inside *every* heavy `V`-coset the local energy at
one common `V' ≤ V` is `≥ 1 + ε`, then `E_{V'} ≥ (1 + ε/2) E_V`. -/
theorem relative_step_of_local (h : V' ≤ V) {ε : ℝ} (hε : 0 ≤ ε) (θ : ℕ)
    (hθ : 2 * θ * Fintype.card G ≤ A.card * (carrierFinset V).card)
    (hloc : ∀ g, θ ≤ cosetCount V A g → (1 + ε) * ((carrierFinset V').card *
      cosetCount V A g ^ 2 : ℝ) ≤ (carrierFinset V).card *
        selfOverlap V' (A.filter (fun a => a - g ∈ V))) :
    (1 + ε / 2) * ((carrierFinset V').card * selfOverlap V A : ℝ) ≤
      (carrierFinset V).card * selfOverlap V' A := by
  refine relative_step_of_local_avg V V' A h hε θ hθ ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun g hg => ?_
  have := hloc g (mem_filter.1 hg).2
  linarith

section Level

variable [DecidableEq G]

/-- `r(x) = #{(a, b) ∈ A² | a - b = x} = |A ∩ (A + x)|`. -/
def repCount (x : G) : ℕ := ((A ×ˢ A).filter (fun p => p.1 - p.2 = x)).card

omit [Fintype G] in
theorem repCount_le (x : G) : repCount A x ≤ A.card := by
  rw [repCount]
  calc ((A ×ˢ A).filter (fun p => p.1 - p.2 = x)).card
      ≤ (A.image (fun a => (a, a - x))).card := by
        refine card_le_card fun p hp => ?_
        simp only [mem_filter, mem_product] at hp
        simp only [mem_image]
        refine ⟨p.1, hp.1.1, ?_⟩
        ext
        · rfl
        · simp only
          rw [← hp.2]
          abel
    _ ≤ A.card := card_image_le

/-- `count(V) = ∑_{x ∈ V} r(x)`. -/
theorem selfOverlap_eq_sum_repCount :
    selfOverlap V A = ∑ x ∈ carrierFinset V, repCount A x := by
  rw [selfOverlap, card_eq_sum_card_fiberwise (f := fun p : G × G => p.1 - p.2)
    (t := carrierFinset V)]
  · refine sum_congr rfl fun x hx => ?_
    rw [repCount, filter_filter]
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, h2⟩
      rw [h2]
      simpa [carrierFinset] using hx
  · intro p hp
    simpa [carrierFinset] using (mem_filter.1 hp).2

/-- **Level sets.** `#{x ∈ V | r(x) ≥ t} · |A| + t · |V| ≥ count(V)`. So `E_V ≥ K` forces
`{μ_A ∘ μ_A ≥ K/2}` to have measure `≥ αK / (2[G:V])` (take `t = K|A|²|V|/(2|G||V|)`). -/
theorem card_levelSet_mul_add_ge (t : ℕ) :
    selfOverlap V A ≤ ((carrierFinset V).filter (fun x => t ≤ repCount A x)).card * A.card +
      t * (carrierFinset V).card := by
  rw [selfOverlap_eq_sum_repCount, ← sum_filter_add_sum_filter_not (carrierFinset V)
    (fun x => t ≤ repCount A x)]
  gcongr
  · calc ∑ x ∈ (carrierFinset V).filter (fun x => t ≤ repCount A x), repCount A x
        ≤ ∑ _x ∈ (carrierFinset V).filter (fun x => t ≤ repCount A x), A.card :=
          sum_le_sum fun x _ => repCount_le A x
      _ = _ := by rw [sum_const, smul_eq_mul]
  · calc ∑ x ∈ (carrierFinset V).filter (fun x => ¬t ≤ repCount A x), repCount A x
        ≤ ∑ _x ∈ (carrierFinset V).filter (fun x => ¬t ≤ repCount A x), t :=
          sum_le_sum fun x hx => by simp only [mem_filter] at hx; omega
      _ ≤ ∑ _x ∈ carrierFinset V, t :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
      _ = t * (carrierFinset V).card := by rw [sum_const, smul_eq_mul, mul_comm]

end Level

/-- **Young's inequality (`ℓ¹ × ℓ²`).** `∑_x (∑_y h(y) f(x - y))² ≤ (∑_y |h y|)² ∑_x f(x)²`.
If a Bohr measure only approximately factors, `σ' = σ * τ + e`, then
`‖1_A * σ'‖₂ ≤ ‖1_A * σ‖₂ + ‖e‖₁ ‖1_A‖₂`: the error is paid in `ℓ¹`. -/
theorem sum_sq_conv_le_l1 (f h : G → ℝ) :
    ∑ x, (∑ y, h y * f (x - y)) ^ 2 ≤ (∑ y, |h y|) ^ 2 * ∑ x, f x ^ 2 := by
  set S := ∑ y, |h y| with hSdef
  by_cases hS : S = 0
  · have h0 : ∀ y, h y = 0 := fun y => abs_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 hS y (mem_univ _))
    simp only [h0, zero_mul, sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    positivity
  have hSpos : 0 < S := lt_of_le_of_ne (sum_nonneg fun _ _ => abs_nonneg _) (Ne.symm hS)
  have hw : ∀ y, 0 ≤ |h y| / S := fun y => div_nonneg (abs_nonneg _) hSpos.le
  have hw1 : ∑ y, |h y| / S = 1 := by rw [← sum_div, div_self hS]
  have pt : ∀ x, (∑ y, h y * f (x - y)) ^ 2 ≤ S ^ 2 * ∑ y, |h y| / S * f (x - y) ^ 2 := by
    intro x
    have h1 : |∑ y, h y * f (x - y)| ≤ ∑ y, |h y| * |f (x - y)| :=
      (abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
    have h2 : ∑ y, |h y| * |f (x - y)| = S * ∑ y, |h y| / S * |f (x - y)| := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      field_simp
    have h3 := sq_wsum_le univ (fun y => |h y| / S) (fun y => |f (x - y)|)
      (fun y _ => hw y) hw1
    calc (∑ y, h y * f (x - y)) ^ 2 = |∑ y, h y * f (x - y)| ^ 2 := (sq_abs _).symm
      _ ≤ (∑ y, |h y| * |f (x - y)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = S ^ 2 * (∑ y, |h y| / S * |f (x - y)|) ^ 2 := by rw [h2]; ring
      _ ≤ S ^ 2 * ∑ y, |h y| / S * |f (x - y)| ^ 2 :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = S ^ 2 * ∑ y, |h y| / S * f (x - y) ^ 2 := by simp [sq_abs]
  calc ∑ x, (∑ y, h y * f (x - y)) ^ 2
      ≤ ∑ x, S ^ 2 * ∑ y, |h y| / S * f (x - y) ^ 2 := sum_le_sum fun x _ => pt x
    _ = S ^ 2 * ∑ y, |h y| / S * ∑ x, f (x - y) ^ 2 := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun y _ => by rw [mul_sum]
    _ = S ^ 2 * ∑ y, |h y| / S * ∑ x, f x ^ 2 := by
        congr 1
        refine sum_congr rfl fun y _ => ?_
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
    _ = S ^ 2 * ∑ x, f x ^ 2 := by rw [← sum_mul, hw1, one_mul]

end Erdos142Lean.CapSet.BigJump
