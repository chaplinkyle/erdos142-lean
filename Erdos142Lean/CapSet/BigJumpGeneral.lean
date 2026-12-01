/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib

/-!
# Self-overlap on subgroups: refinement, ceilings and chaining

Round 12 (general sets) of `docs/BIGJUMP_GENERAL.md`. For a finite abelian group `G`, a finset
`A` and a subgroup `V`, the *self-overlap count* is `#{(x, y) ∈ A × A | x - y ∈ V}`. Normalised
as `|G| · count / (|V| · |A|²)` it is the average of `μ_A ∘ μ_A` over `V`, i.e. the one-shot
gain of `exists_coset_card_mul_ge`.

* `sum_sq_cosetCount`: `∑_g |A ∩ (g + V)|² = |V| · count(V)` (coset-density form).
* `card_mul_cosetCount_eq_sum`: for `V ≤ W`, `|V| · |A ∩ (g + W)| = ∑_{w ∈ W} |A ∩ (g + w + V)|`.
* `card_mul_selfOverlap_le`: for `V ≤ W`, `|V| · count(W) ≤ |W| · count(V)`. The normalised
  average can only grow when the subgroup shrinks, so global energy increments chain.
* `selfOverlap_le_card_mul`: `count(V) ≤ |V| · |A|` (average `≤ 1/α`).
* `card_sq_mul_le_selfOverlap`: `|A|² · |V| ≤ |G| · count(V)` (average `≥ 1`).
* `sum_sq_sub_eq`: Pythagoras for refinement; the energy gained from `W` to `V` is the spread of
  the `V`-coset counts inside `W`-cosets.
* `energy` (real normalisation) with `energy_mono`, `energy_le_index_mul`, `one_le_energy`,
  `energy_le_card_div`, `energy_top`, `energy_le_index`, `exists_coset_density_ge_energy`.
* `exists_energy_ge_of_step`: an *energy*-increment step (`E → (1 + ε) E` at index `≤ M`)
  iterates to `E ≥ min K (1 + ε)^k` at index `≤ M^k`; this reduces the target to such a step.
* `sum_sq_smooth_le`: smoothing by any probability measure lowers `‖f‖₂²`; energy is monotone
  along any chain of measures in which the coarser one is the finer one convolved with `τ`.
* `chain_energy_jump`: `k` global energy increments by `1 + ε` give one coset with density
  `≥ (1 + ε)^k α`, and force `(1 + ε)^k ≤ 1/α`.
-/

open Finset

namespace Erdos142Lean.CapSet.BigJump

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `#{(x, y) ∈ A × A | x - y ∈ V}`. -/
def selfOverlap (V : AddSubgroup G) [DecidablePred (· ∈ V)] (A : Finset G) : ℕ :=
  ((A ×ˢ A).filter (fun p => p.1 - p.2 ∈ V)).card

/-- `|A ∩ (g + V)|`. -/
def cosetCount (V : AddSubgroup G) [DecidablePred (· ∈ V)] (A : Finset G) (g : G) : ℕ :=
  (A.filter (fun a => a - g ∈ V)).card

/-- The elements of `V` as a finset. -/
def carrierFinset (V : AddSubgroup G) [DecidablePred (· ∈ V)] : Finset G :=
  univ.filter (· ∈ V)

variable (V W : AddSubgroup G) [DecidablePred (· ∈ V)] [DecidablePred (· ∈ W)] (A : Finset G)

lemma card_filter_sub_mem (x : G) :
    (univ.filter (fun g => x - g ∈ V)).card = (carrierFinset V).card := by
  refine card_bij' (fun g _ => x - g) (fun v _ => x - v) ?_ ?_ ?_ ?_ <;>
    simp [carrierFinset]

lemma card_filter_sub_mem_and (x y : G) :
    (univ.filter (fun g => x - g ∈ V ∧ y - g ∈ V)).card =
      if x - y ∈ V then (carrierFinset V).card else 0 := by
  split_ifs with h
  · rw [← card_filter_sub_mem V x]
    congr 1
    ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h' => h'.1
    · intro hx
      refine ⟨hx, ?_⟩
      have := V.sub_mem hx h
      simpa using this
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro g - ⟨hx, hy⟩
    exact h (by simpa using V.sub_mem hx hy)

/-- **Coset-density form.** `∑_g |A ∩ (g + V)|² = |V| · #{(x, y) ∈ A² | x - y ∈ V}`. -/
theorem sum_sq_cosetCount :
    ∑ g, cosetCount V A g ^ 2 = (carrierFinset V).card * selfOverlap V A := by
  have h1 : ∀ g, cosetCount V A g ^ 2 =
      ∑ x ∈ A, ∑ y ∈ A, if x - g ∈ V ∧ y - g ∈ V then 1 else 0 := by
    intro g
    simp only [cosetCount, card_filter, sq, sum_mul_sum, ite_and]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset G))]
  have h2 : ∀ x y : G, (∑ g, if x - g ∈ V ∧ y - g ∈ V then 1 else 0) =
      if x - y ∈ V then (carrierFinset V).card else 0 := by
    intro x y
    rw [← card_filter_sub_mem_and V x y, card_filter]
  simp_rw [h2]
  rw [selfOverlap, card_filter, sum_product, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- For `V ≤ W`, a `W`-coset count is the average of the `V`-coset counts inside it. -/
theorem card_mul_cosetCount_eq_sum (hVW : V ≤ W) (g : G) :
    (carrierFinset V).card * cosetCount W A g =
      ∑ w ∈ carrierFinset W, cosetCount V A (g + w) := by
  simp only [cosetCount, card_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [mul_one, ← card_filter_sub_mem V (a - g), ← card_filter]
    congr 1
    ext w
    simp only [carrierFinset, mem_filter, mem_univ, true_and]
    rw [sub_sub]
    constructor
    · intro h
      refine ⟨?_, h⟩
      have := W.sub_mem ha (hVW h)
      convert this using 1
      abel
    · exact fun h => h.2
  · rw [mul_zero, eq_comm, sum_eq_zero]
    intro w hw
    rw [if_neg]
    intro h
    simp only [carrierFinset, mem_filter, mem_univ, true_and] at hw
    have := W.add_mem (hVW h) hw
    exact ha (by convert this using 1; abel)

/-- **Refinement inequality.** For `V ≤ W`, `|V| · count(W) ≤ |W| · count(V)`: the average of
`μ_A ∘ μ_A` over `V` is at least its average over `W`. -/
theorem card_mul_selfOverlap_le (hVW : V ≤ W) :
    (carrierFinset V).card * selfOverlap W A ≤ (carrierFinset W).card * selfOverlap V A := by
  set v := (carrierFinset V).card
  set w := (carrierFinset W).card
  have hv : 0 < v := card_pos.2 ⟨0, by simp [carrierFinset]⟩
  have hw : 0 < w := card_pos.2 ⟨0, by simp [carrierFinset]⟩
  -- `v² ∑ c_W² ≤ w ∑_{w} ∑_g c_V(g + w)² = w² ∑ c_V²`
  have key : v ^ 2 * ∑ g, cosetCount W A g ^ 2 ≤ w ^ 2 * ∑ g, cosetCount V A g ^ 2 := by
    calc v ^ 2 * ∑ g, cosetCount W A g ^ 2
        = ∑ g, (∑ x ∈ carrierFinset W, cosetCount V A (g + x)) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun g _ => ?_
          rw [← mul_pow, card_mul_cosetCount_eq_sum V W A hVW]
      _ ≤ ∑ g, w * ∑ x ∈ carrierFinset W, cosetCount V A (g + x) ^ 2 :=
          sum_le_sum fun g _ => sq_sum_le_card_mul_sum_sq
      _ = w * ∑ x ∈ carrierFinset W, ∑ g, cosetCount V A (g + x) ^ 2 := by
          rw [← mul_sum, sum_comm]
      _ = w * ∑ _x ∈ carrierFinset W, ∑ g, cosetCount V A g ^ 2 := by
          congr 1
          refine sum_congr rfl fun x _ => ?_
          exact Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)
      _ = w ^ 2 * ∑ g, cosetCount V A g ^ 2 := by
          rw [sum_const, smul_eq_mul, ← mul_assoc, sq]
  rw [sum_sq_cosetCount, sum_sq_cosetCount] at key
  have : v * w * (v * selfOverlap W A) ≤ v * w * (w * selfOverlap V A) := by
    calc v * w * (v * selfOverlap W A) = v ^ 2 * (w * selfOverlap W A) := by ring
      _ ≤ w ^ 2 * (v * selfOverlap V A) := key
      _ = v * w * (w * selfOverlap V A) := by ring
  exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos hv hw)

omit [Fintype G] in
/-- The count is monotone in the subgroup. -/
theorem selfOverlap_mono (hVW : V ≤ W) : selfOverlap V A ≤ selfOverlap W A :=
  card_le_card fun p hp => by
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1, hVW hp.2⟩

/-- **Ceiling `1/α`.** Each `x` has at most `|V|` partners. -/
theorem selfOverlap_le_card_mul : selfOverlap V A ≤ (carrierFinset V).card * A.card := by
  rw [selfOverlap, card_filter, sum_product, mul_comm]
  calc ∑ x ∈ A, ∑ y ∈ A, (if x - y ∈ V then 1 else 0)
      ≤ ∑ _x ∈ A, (carrierFinset V).card := by
        refine sum_le_sum fun x _ => ?_
        rw [← card_filter, ← card_filter_sub_mem V x]
        exact card_le_card fun y hy => by simp_all
    _ = A.card * (carrierFinset V).card := by rw [sum_const, smul_eq_mul]

/-- **Floor `1`.** `|A|² · |V| ≤ |G| · count(V)`: refinement against `W = ⊤`. -/
theorem card_sq_mul_le_selfOverlap :
    A.card ^ 2 * (carrierFinset V).card ≤ Fintype.card G * selfOverlap V A := by
  classical
  have h := card_mul_selfOverlap_le V ⊤ A le_top
  have e1 : (carrierFinset (⊤ : AddSubgroup G)).card = Fintype.card G := by
    simp [carrierFinset]
  have e2 : selfOverlap (⊤ : AddSubgroup G) A = A.card ^ 2 := by
    simp [selfOverlap, sq]
  rw [e1, e2] at h
  simpa [mul_comm] using h

omit [Fintype G] in
/-- `W`-coset counts are `W`-invariant. -/
theorem cosetCount_add_mem {w : G} (hw : w ∈ W) (g : G) :
    cosetCount W A (g + w) = cosetCount W A g := by
  simp only [cosetCount]
  congr 1
  ext a
  simp only [mem_filter]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have := W.add_mem h hw
    convert this using 1
    abel
  · have := W.sub_mem h hw
    convert this using 1
    abel

/-- Cross term: `|W| · ∑_g c_V(g) c_W(g) = |V| · ∑_g c_W(g)²` for `V ≤ W`. -/
theorem card_mul_sum_cosetCount_mul (hVW : V ≤ W) :
    (carrierFinset W).card * ∑ g, cosetCount V A g * cosetCount W A g =
      (carrierFinset V).card * ∑ g, cosetCount W A g ^ 2 := by
  calc (carrierFinset W).card * ∑ g, cosetCount V A g * cosetCount W A g
      = ∑ _x ∈ carrierFinset W, ∑ g, cosetCount V A g * cosetCount W A g := by
        rw [sum_const, smul_eq_mul]
    _ = ∑ x ∈ carrierFinset W, ∑ g, cosetCount V A (g + x) * cosetCount W A g := by
        refine sum_congr rfl fun x hx => ?_
        have hx' : x ∈ W := by simpa [carrierFinset] using hx
        refine Fintype.sum_equiv (Equiv.subRight x) _ _ (fun g => ?_)
        have : cosetCount W A (g - x) = cosetCount W A g := by
          rw [sub_eq_add_neg]
          exact cosetCount_add_mem W A (W.neg_mem hx') g
        simp [this]
    _ = ∑ g, cosetCount W A g * ∑ x ∈ carrierFinset W, cosetCount V A (g + x) := by
        rw [sum_comm]
        refine sum_congr rfl fun g _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x _ => mul_comm _ _
    _ = (carrierFinset V).card * ∑ g, cosetCount W A g ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun g _ => ?_
        rw [← card_mul_cosetCount_eq_sum V W A hVW]
        ring

/-- **Pythagoras for refinement.** For `V ≤ W`,
`∑_g (|W| c_V(g) - |V| c_W(g))² = |V| |W| (|W| count(V) - |V| count(W))`.
The energy gained by refining `W` to `V` is exactly the spread of the `V`-coset counts inside
each `W`-coset; an energy-increment step must make this spread large. -/
theorem sum_sq_sub_eq (hVW : V ≤ W) :
    ∑ g, (((carrierFinset W).card : ℤ) * cosetCount V A g -
        (carrierFinset V).card * cosetCount W A g) ^ 2 =
      ((carrierFinset V).card : ℤ) * (carrierFinset W).card *
        ((carrierFinset W).card * selfOverlap V A -
          (carrierFinset V).card * selfOverlap W A) := by
  have hV := sum_sq_cosetCount V A
  have hW := sum_sq_cosetCount W A
  have hX := card_mul_sum_cosetCount_mul V W A hVW
  have hV' : ∑ g, (cosetCount V A g : ℤ) ^ 2 = (carrierFinset V).card * selfOverlap V A := by
    exact_mod_cast hV
  have hW' : ∑ g, (cosetCount W A g : ℤ) ^ 2 = (carrierFinset W).card * selfOverlap W A := by
    exact_mod_cast hW
  have hX' : ((carrierFinset W).card : ℤ) * ∑ g, (cosetCount V A g : ℤ) * cosetCount W A g =
      (carrierFinset V).card * ∑ g, (cosetCount W A g : ℤ) ^ 2 := by
    exact_mod_cast hX
  have e : ∑ g, (((carrierFinset W).card : ℤ) * cosetCount V A g -
        (carrierFinset V).card * cosetCount W A g) ^ 2 =
      ((carrierFinset W).card : ℤ) ^ 2 * ∑ g, (cosetCount V A g : ℤ) ^ 2 -
        2 * (carrierFinset V).card * (((carrierFinset W).card : ℤ) *
          ∑ g, (cosetCount V A g : ℤ) * cosetCount W A g) +
        ((carrierFinset V).card : ℤ) ^ 2 * ∑ g, (cosetCount W A g : ℤ) ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    ring
  rw [e, hX', hV', hW']
  ring

/-! ### The normalised energy `E_V = avg_{x ∈ V} μ_A ∘ μ_A (x)` -/

/-- `E_V(A) = |G| · count(V) / (|V| · |A|²)`, the average of `μ_A ∘ μ_A` over `V`. -/
noncomputable def energy : ℝ :=
  (Fintype.card G * selfOverlap V A : ℝ) / ((carrierFinset V).card * A.card ^ 2)

lemma carrierFinset_card_pos : 0 < (carrierFinset V).card :=
  card_pos.2 ⟨0, by simp [carrierFinset]⟩

/-- Refining the subgroup never lowers the energy. -/
theorem energy_mono (hVW : V ≤ W) : energy W A ≤ energy V A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [energy]
  have hv : (0 : ℝ) < (carrierFinset V).card := by exact_mod_cast carrierFinset_card_pos V
  have hw : (0 : ℝ) < (carrierFinset W).card := by exact_mod_cast carrierFinset_card_pos W
  have ha : (0 : ℝ) < A.card ^ 2 := by have := hA.card_pos; positivity
  have h : ((carrierFinset V).card : ℝ) * selfOverlap W A ≤
      (carrierFinset W).card * selfOverlap V A := by
    exact_mod_cast card_mul_selfOverlap_le V W A hVW
  unfold energy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hG : (0 : ℝ) ≤ Fintype.card G := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hG (le_of_lt ha))]

/-- Refining costs at most the index: `E_V ≤ (|W| / |V|) E_W`. -/
theorem energy_le_index_mul (hVW : V ≤ W) :
    energy V A ≤ (carrierFinset W).card / (carrierFinset V).card * energy W A := by
  have hv : (0 : ℝ) < (carrierFinset V).card := by exact_mod_cast carrierFinset_card_pos V
  have hw : (0 : ℝ) < (carrierFinset W).card := by exact_mod_cast carrierFinset_card_pos W
  have h : (selfOverlap V A : ℝ) ≤ selfOverlap W A := by
    exact_mod_cast selfOverlap_mono V W A hVW
  unfold energy
  rw [div_mul_div_comm]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have ha : (0 : ℝ) < A.card ^ 2 := by have := hA.card_pos; positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hG : (0 : ℝ) ≤ Fintype.card G := by positivity
  have := mul_le_mul_of_nonneg_left h hG
  have k : (0 : ℝ) ≤ (carrierFinset V).card * (carrierFinset W).card * A.card ^ 2 := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_left this k]

/-- `E_V ≥ 1` for nonempty `A`. -/
theorem one_le_energy (hA : A.Nonempty) : 1 ≤ energy V A := by
  have hv : (0 : ℝ) < (carrierFinset V).card := by exact_mod_cast carrierFinset_card_pos V
  have ha : (0 : ℝ) < A.card ^ 2 := by have := hA.card_pos; positivity
  have h : (A.card ^ 2 * (carrierFinset V).card : ℝ) ≤ Fintype.card G * selfOverlap V A := by
    exact_mod_cast card_sq_mul_le_selfOverlap V A
  unfold energy
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- `E_V ≤ |G| / |A|`, i.e. `≤ 1/α`. -/
theorem energy_le_card_div (hA : A.Nonempty) :
    energy V A ≤ Fintype.card G / A.card := by
  have hv : (0 : ℝ) < (carrierFinset V).card := by exact_mod_cast carrierFinset_card_pos V
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h : (selfOverlap V A : ℝ) ≤ (carrierFinset V).card * A.card := by
    exact_mod_cast selfOverlap_le_card_mul V A
  unfold energy
  rw [div_le_div_iff₀ (by positivity) ha]
  have hG : (0 : ℝ) ≤ Fintype.card G := by positivity
  have := mul_le_mul_of_nonneg_left h hG
  nlinarith [mul_le_mul_of_nonneg_left this (le_of_lt ha)]

/-- **One-shot jump.** Some coset `a + V` with `a ∈ A` has relative density at least
`E_V · |A| / |G|`, i.e. the density is multiplied by at least `E_V`. -/
theorem exists_coset_density_ge_energy (hA : A.Nonempty) :
    ∃ a ∈ A, energy V A * A.card / Fintype.card G ≤
      (cosetCount V A a : ℝ) / (carrierFinset V).card := by
  obtain ⟨a, ha, hmax⟩ :=
    exists_max_image A (fun x => cosetCount V A x) hA
  refine ⟨a, ha, ?_⟩
  have hv : (0 : ℝ) < (carrierFinset V).card := by exact_mod_cast carrierFinset_card_pos V
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hG : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  -- `count(V) = ∑_{x ∈ A} c_V(x) ≤ |A| c_V(a)`
  have e : selfOverlap V A = ∑ x ∈ A, cosetCount V A x := by
    rw [selfOverlap, card_filter, sum_product, sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [cosetCount, card_filter]
  have h : (selfOverlap V A : ℝ) ≤ A.card * cosetCount V A a := by
    have : selfOverlap V A ≤ A.card * cosetCount V A a := by
      rw [e]
      calc ∑ x ∈ A, cosetCount V A x ≤ ∑ _x ∈ A, cosetCount V A a :=
            sum_le_sum fun x hx => hmax x hx
        _ = A.card * cosetCount V A a := by rw [sum_const, smul_eq_mul]
    exact_mod_cast this
  unfold energy
  rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) hv]
  have : (Fintype.card G * selfOverlap V A : ℝ) * A.card * (carrierFinset V).card =
      (Fintype.card G * (carrierFinset V).card * A.card) * selfOverlap V A := by ring
  rw [this]
  calc (Fintype.card G * (carrierFinset V).card * A.card : ℝ) * selfOverlap V A
      ≤ (Fintype.card G * (carrierFinset V).card * A.card) * (A.card * cosetCount V A a) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = cosetCount V A a * ((carrierFinset V).card * A.card ^ 2 * Fintype.card G) := by ring

/-- `E_⊤ = 1`. -/
theorem energy_top (hA : A.Nonempty) [DecidablePred (· ∈ (⊤ : AddSubgroup G))] :
    energy ⊤ A = 1 := by
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have e1 : (carrierFinset (⊤ : AddSubgroup G)).card = Fintype.card G := by
    simp [carrierFinset]
  have e2 : selfOverlap (⊤ : AddSubgroup G) A = A.card ^ 2 := by
    simp [selfOverlap, sq]
  have hG : (0 : ℝ) < Fintype.card G := by
    obtain ⟨a, -⟩ := hA
    exact_mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  unfold energy
  rw [e1, e2]
  push_cast
  field_simp

/-- **Codimension floor.** `E_V ≤ |G| / |V|`: a jump by `K` needs index `≥ K`, so in `𝔽_pⁿ`
codimension `≥ log K / log p`. -/
theorem energy_le_index (hA : A.Nonempty) :
    energy V A ≤ Fintype.card G / (carrierFinset V).card := by
  classical
  have h := energy_le_index_mul V ⊤ A le_top
  have e1 : (carrierFinset (⊤ : AddSubgroup G)).card = Fintype.card G := by
    simp [carrierFinset]
  rw [e1, energy_top A hA, mul_one] at h
  exact h

open Classical in
/-- **Global energy increments chain into one jump.** If a descending chain of subgroups
`V₀, V₁, …, V_k` (in practice `⊤ = V₀ ≥ V₁ ≥ ⋯`; only the energy ratios are used)
multiplies the energy by `≥ 1 + ε` at each step, then
`(1 + ε)^k ≤ E_{V_k} ≤ 1/α`, and one coset of `V_k` has density `≥ (1 + ε)^k α`.
Unlike density increments (which pass to a coset and change `A`), energy increments are global,
so `k` of them need only one final subgroup. -/
theorem chain_energy_jump (V : ℕ → AddSubgroup G) {ε : ℝ} (hε : 0 ≤ ε)
    (k : ℕ) (hinc : ∀ i < k, (1 + ε) * energy (V i) A ≤ energy (V (i + 1)) A)
    (hA : A.Nonempty) :
    (1 + ε) ^ k ≤ energy (V k) A ∧ (1 + ε) ^ k ≤ Fintype.card G / A.card ∧
      ∃ a ∈ A, (1 + ε) ^ k * A.card / Fintype.card G ≤
        (cosetCount (V k) A a : ℝ) / (carrierFinset (V k)).card := by
  have hk : ∀ j ≤ k, (1 + ε) ^ j ≤ energy (V j) A := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using one_le_energy (V 0) A hA
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hinc j (by omega)
      calc (1 + ε) ^ (j + 1) = (1 + ε) * (1 + ε) ^ j := by ring
        _ ≤ (1 + ε) * energy (V j) A := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ energy (V (j + 1)) A := h2
  have hK := hk k le_rfl
  refine ⟨hK, hK.trans (energy_le_card_div _ A hA), ?_⟩
  obtain ⟨a, ha, h⟩ := exists_coset_density_ge_energy (V k) A hA
  refine ⟨a, ha, le_trans ?_ h⟩
  have hG : (0 : ℝ) ≤ Fintype.card G := by positivity
  gcongr

open Classical in
/-- **An energy-increment step iterates into a big jump.** Suppose that whenever `E_V < K`
there is `V' ≤ V` of index `≤ M` in `V` with `E_{V'} ≥ (1 + ε) E_V`. Then for every `k` some
subgroup of index `≤ M^k` in `G` has `E ≥ min K (1 + ε)^k`. In `𝔽_pⁿ` with `M = p^r` this is
codimension `≤ k r`; taking `k ≈ δ log L / ε` and `K = L^δ` gives the target of
`docs/BIGJUMP_GENERAL.md` at codimension `O(r log L / ε)`. -/
theorem exists_energy_ge_of_step {K ε : ℝ} (hε : 0 ≤ ε) {M : ℕ} (hM : 0 < M) (hA : A.Nonempty)
    (hstep : ∀ V : AddSubgroup G, energy V A < K → ∃ V' : AddSubgroup G, V' ≤ V ∧
      (carrierFinset V).card ≤ M * (carrierFinset V').card ∧
      (1 + ε) * energy V A ≤ energy V' A) (k : ℕ) :
    ∃ V : AddSubgroup G, Fintype.card G ≤ M ^ k * (carrierFinset V).card ∧
      min K ((1 + ε) ^ k) ≤ energy V A := by
  induction k with
  | zero =>
    refine ⟨⊤, by simp [carrierFinset], ?_⟩
    rw [energy_top A hA, pow_zero]
    exact min_le_right _ _
  | succ k ih =>
    obtain ⟨V, hVc, hVe⟩ := ih
    by_cases hK : energy V A < K
    · obtain ⟨V', -, hc, he⟩ := hstep V hK
      refine ⟨V', ?_, ?_⟩
      · calc Fintype.card G ≤ M ^ k * (carrierFinset V).card := hVc
          _ ≤ M ^ k * (M * (carrierFinset V').card) := Nat.mul_le_mul_left _ hc
          _ = M ^ (k + 1) * (carrierFinset V').card := by ring
      · have h1 : min K ((1 + ε) ^ k) ≤ (1 + ε) ^ k := min_le_right _ _
        have h2 : min K ((1 + ε) ^ (k + 1)) ≤ (1 + ε) * min K ((1 + ε) ^ k) := by
          rcases le_total K ((1 + ε) ^ k) with h | h
          · rw [min_eq_left h]
            have : K ≤ (1 + ε) ^ (k + 1) := by
              rw [pow_succ]
              nlinarith [one_le_pow₀ (n := k) (by linarith : (1 : ℝ) ≤ 1 + ε)]
            rw [min_eq_left this]
            have hK0 : 0 ≤ K := le_trans (by
              have := one_le_energy V A hA
              linarith [min_le_left K ((1 + ε) ^ k), hVe]) (le_of_lt hK)
            nlinarith
          · rw [min_eq_right h, pow_succ, mul_comm]
            exact min_le_right _ _
        calc min K ((1 + ε) ^ (k + 1)) ≤ (1 + ε) * min K ((1 + ε) ^ k) := h2
          _ ≤ (1 + ε) * energy V A := mul_le_mul_of_nonneg_left hVe (by linarith)
          _ ≤ energy V' A := he
    · refine ⟨V, ?_, ?_⟩
      · calc Fintype.card G ≤ M ^ k * (carrierFinset V).card := hVc
          _ ≤ M ^ (k + 1) * (carrierFinset V).card := by
            exact Nat.mul_le_mul_right _ (by rw [pow_succ]; exact Nat.le_mul_of_pos_right _ hM)
      · exact (min_le_left _ _).trans (not_lt.1 hK)

/-! ### Smoothing never raises energy (measure version of the refinement inequality) -/

omit [Fintype G] in
/-- Weighted Jensen for the square. -/
lemma sq_wsum_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∑ i ∈ s, w i * a i) ^ 2 ≤ ∑ i ∈ s, w i * a i ^ 2 := by
  have := (Even.convexOn_pow (n := 2) even_two).map_sum_le hw h1 (p := a)
    (fun i _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this

/-- **Smoothing lowers energy.** For any `f : G → ℝ` and probability weights `τ`,
`∑_x (∑_y τ(y) f(x - y))² ≤ ∑_x f(x)²`. With `f = 1_A * σ` the energy relative to the measure
`σ * τ` is at most the energy relative to `σ`. This is the exact mechanism behind
`card_mul_selfOverlap_le` (`μ_V * μ_W = μ_W` for `V ≤ W`); for Bohr sets the factorisation
`μ_B = μ_{B'} * τ` holds only approximately, and the error is the regularity loss. -/
theorem sum_sq_smooth_le (f τ : G → ℝ) (hτ : ∀ y, 0 ≤ τ y) (h1 : ∑ y, τ y = 1) :
    ∑ x, (∑ y, τ y * f (x - y)) ^ 2 ≤ ∑ x, f x ^ 2 := by
  calc ∑ x, (∑ y, τ y * f (x - y)) ^ 2
      ≤ ∑ x, ∑ y, τ y * f (x - y) ^ 2 :=
        sum_le_sum fun x _ => sq_wsum_le _ _ _ (fun y _ => hτ y) h1
    _ = ∑ y, τ y * ∑ x, f (x - y) ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun y _ => by rw [mul_sum]
    _ = ∑ y, τ y * ∑ x, f x ^ 2 := by
        refine sum_congr rfl fun y _ => ?_
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
    _ = ∑ x, f x ^ 2 := by rw [← sum_mul, h1, one_mul]

end Erdos142Lean.CapSet.BigJump
