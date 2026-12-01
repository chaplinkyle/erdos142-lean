/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Almost periods relative to an ambient measure (`docs/BIGJUMP_GENERAL.md` §16, round 21)

* `overlap_le_of_shift`: **translate obstruction for every ambient.** If a weight `w` has
  variance `≤ σ²` along a real coordinate `φ` and `w'` is the same law moved by `D` along `φ`,
  then `∑ min(w, w') ≤ 4σ²/D²`. For an ambient with spread `ρ` per direction and an isotropic
  translate of relative width `x` in rank `d` (`D = xρ√d`), the overlap is `≤ 4/(x²d)`. So no
  choice of ambient measure makes translates of relative width `≫ d^(-1/2)` cheap; this is the
  measure-free form of the §14 counterexample.
* `exists_ratio_ge_of_le`, `exists_shift_posterior_ge`: **weighted Croot–Sisask pigeonhole.**
  Sample `k`-tuples from `ν^k` and shift them by a common `s ~ τ`. Some `y` has posterior weight
  (`s ↦ τ(s) ∏ ν(yᵢ - s)`) on good shifts at least the `ν^k`-mass of the good set. No
  `|A + S| ≤ K|A|` hypothesis is used; for Gaussians the posterior has relative width
  `(k + x⁻²)^(-1/2)`, free of the rank.
* `paid_iff`, `paid_posterior_iff`: **exact gain needed.** A shrink by `x` with gain `g` is paid
  (`λ (1/g)^C₀ ≤ x`) iff `λ/x ≤ g^C₀`; for the posterior shrink `x = (k+1)^(-1/2)` this is
  `λ √(k+1) ≤ g^C₀`.
* `prod_shrink_ge_of_paid`, `prod_shrink_ge_sparse`: **amortised forms.** Paid steps keep the
  total shrink `≥ λ^K Γ^(-C₀)`; and a run whose steps shrink by at least `λ` except at most `m`
  steps shrinking by `e^(-B)` keeps total shrink `≥ λ^K e^(-mB)`.
-/

open Finset Real

namespace Erdos142Lean.CapSet.BigJump

/-! ### Translate obstruction -/

/-- **Overlap of a law and its shift.** If `w` has variance `≤ σ²` about `m` along `φ` and `w'`
has variance `≤ σ²` about `m + D`, then `∑ min(w, w') ≤ 4σ²/D²`. -/
theorem overlap_le_of_shift {ι : Type*} (s : Finset ι) (w w' φ : ι → ℝ) {m D σ : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∀ i ∈ s, 0 ≤ w' i) (hD : 0 < D)
    (hv : ∑ i ∈ s, w i * (φ i - m) ^ 2 ≤ σ ^ 2)
    (hv' : ∑ i ∈ s, w' i * (φ i - (m + D)) ^ 2 ≤ σ ^ 2) :
    ∑ i ∈ s, min (w i) (w' i) ≤ 4 * σ ^ 2 / D ^ 2 := by
  have hpt : ∀ i ∈ s, min (w i) (w' i) * (D ^ 2 / 2) ≤
      w i * (φ i - m) ^ 2 + w' i * (φ i - (m + D)) ^ 2 := by
    intro i hi
    have h0 : 0 ≤ min (w i) (w' i) := le_min (hw i hi) (hw' i hi)
    have hsq : D ^ 2 / 2 ≤ (φ i - m) ^ 2 + (φ i - (m + D)) ^ 2 := by
      nlinarith [sq_nonneg (φ i - m - D / 2)]
    calc min (w i) (w' i) * (D ^ 2 / 2)
        ≤ min (w i) (w' i) * ((φ i - m) ^ 2 + (φ i - (m + D)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq h0
      _ = min (w i) (w' i) * (φ i - m) ^ 2 + min (w i) (w' i) * (φ i - (m + D)) ^ 2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at hsum
  have hD2 : 0 < D ^ 2 := by positivity
  rw [le_div_iff₀ hD2]
  nlinarith

/-! ### Weighted Croot–Sisask pigeonhole -/

/-- **Averaging.** If `0 ≤ P ≤ Q` and `∑ Q > 0`, some `a` has `Q a > 0` and
`(∑ P) Q a ≤ (∑ Q) P a`. -/
theorem exists_ratio_ge_of_le {α : Type*} [Fintype α] (P Q : α → ℝ) (hP : ∀ a, 0 ≤ P a)
    (hPQ : ∀ a, P a ≤ Q a) (hQ : 0 < ∑ a, Q a) :
    ∃ a, 0 < Q a ∧ (∑ b, P b) * Q a ≤ (∑ b, Q b) * P a := by
  by_contra hcon
  push Not at hcon
  have hle : ∀ a ∈ (univ : Finset α), (∑ b, Q b) * P a ≤ (∑ b, P b) * Q a := by
    intro a _
    by_cases hqa : 0 < Q a
    · exact (hcon a hqa).le
    · have hq0 : Q a = 0 := le_antisymm (not_lt.mp hqa) ((hP a).trans (hPQ a))
      have hp0 : P a = 0 := le_antisymm (hq0 ▸ hPQ a) (hP a)
      simp [hq0, hp0]
  obtain ⟨a₀, hqa₀⟩ : ∃ a, 0 < Q a := by
    by_contra h
    push Not at h
    exact absurd hQ (not_lt.mpr (Finset.sum_nonpos fun a _ => h a))
  have hlt : ∑ a, (∑ b, Q b) * P a < ∑ a, (∑ b, P b) * Q a :=
    Finset.sum_lt_sum hle ⟨a₀, mem_univ _, hcon a₀ hqa₀⟩
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hlt
  linarith [mul_comm (∑ b, Q b) (∑ b, P b)]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- Shifting a tuple by the constant `s` permutes `G^k`. -/
theorem sum_shift_eq {k : ℕ} (F : (Fin k → G) → ℝ) (s : G) :
    ∑ y : Fin k → G, F (y - fun _ => s) = ∑ b : Fin k → G, F b :=
  Fintype.sum_equiv (Equiv.subRight fun _ => s) _ _ (fun _ => rfl)

/-- **Weighted Croot–Sisask pigeonhole.** For weights `ν, τ ≥ 0` on `G` and a set `Gd` of
`k`-tuples, some `y` has posterior weight `Q(y) = ∑ₛ τ(s) ∏ ν(yᵢ - s) > 0` and
`ν^k(Gd) · Q(y) ≤ ν^k(G^k) · ∑_{s : y - s ∈ Gd} τ(s) ∏ ν(yᵢ - s)`. With `ν, τ` probabilities,
the posterior `s ↦ τ(s) ∏ ν(yᵢ - s) / Q(y)` gives the good shifts mass `≥ ν^k(Gd)`. -/
theorem exists_shift_posterior_ge {k : ℕ} (ν τ : G → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hτ : ∀ x, 0 ≤ τ x) (hpos : 0 < (∑ s, τ s) * ∑ b : Fin k → G, ∏ i, ν (b i))
    (Gd : Finset (Fin k → G)) :
    ∃ y : Fin k → G, 0 < ∑ s, τ s * ∏ i, ν (y i - s) ∧
      (∑ b ∈ Gd, ∏ i, ν (b i)) * (∑ s, τ s * ∏ i, ν (y i - s)) ≤
        (∑ b : Fin k → G, ∏ i, ν (b i)) *
          ∑ s ∈ univ.filter (fun s => (y - fun _ => s) ∈ Gd), τ s * ∏ i, ν (y i - s) := by
  set P : (Fin k → G) → ℝ := fun y =>
    ∑ s ∈ univ.filter (fun s => (y - fun _ => s) ∈ Gd), τ s * ∏ i, ν (y i - s) with hPdef
  set Q : (Fin k → G) → ℝ := fun y => ∑ s, τ s * ∏ i, ν (y i - s) with hQdef
  have hterm : ∀ (y : Fin k → G) (s : G), 0 ≤ τ s * ∏ i, ν (y i - s) := fun y s =>
    mul_nonneg (hτ s) (Finset.prod_nonneg fun i _ => hν _)
  have hP0 : ∀ y, 0 ≤ P y := fun y => Finset.sum_nonneg fun s _ => hterm y s
  have hPQ : ∀ y, P y ≤ Q y := fun y =>
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ => hterm y s
  have hQsum : ∑ y, Q y = (∑ s, τ s) * ∑ b : Fin k → G, ∏ i, ν (b i) := by
    simp only [hQdef]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact sum_shift_eq (fun b => ∏ i, ν (b i)) s
  have hPsum : ∑ y, P y = (∑ s, τ s) * ∑ b ∈ Gd, ∏ i, ν (b i) := by
    simp only [hPdef, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e : ∀ y : Fin k → G, (if (y - fun _ => s) ∈ Gd then τ s * ∏ i, ν (y i - s) else 0) =
        τ s * (fun b : Fin k → G => if b ∈ Gd then ∏ i, ν (b i) else 0) (y - fun _ => s) := by
      intro y
      simp only [Pi.sub_apply]
      split_ifs <;> simp
    simp_rw [e]
    rw [← Finset.mul_sum, sum_shift_eq (fun b => if b ∈ Gd then ∏ i, ν (b i) else 0) s,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  obtain ⟨y, hy, hineq⟩ := exists_ratio_ge_of_le P Q hP0 hPQ (by rw [hQsum]; exact hpos)
  refine ⟨y, hy, ?_⟩
  rw [hPsum, hQsum] at hineq
  have hτ0 : 0 < ∑ s, τ s := by
    rcases (Finset.sum_nonneg fun s _ => hτ s : (0 : ℝ) ≤ ∑ s, τ s).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
  have : (∑ s, τ s) * ((∑ b ∈ Gd, ∏ i, ν (b i)) * Q y) ≤
      (∑ s, τ s) * ((∑ b : Fin k → G, ∏ i, ν (b i)) * P y) := by linarith
  exact le_of_mul_le_mul_left this hτ0

/-! ### The gain a shrink must earn -/

/-- **Exact paid criterion.** A shrink by `x` with gain `g` satisfies `λ (1/g)^C₀ ≤ x` iff
`λ/x ≤ g^C₀`: the log-gain must be at least `(log(1/x) - log(1/λ))/C₀`. -/
theorem paid_iff {x g lam : ℝ} (C₀ : ℕ) (hx : 0 < x) (hg : 0 < g) :
    lam * (1 / g) ^ C₀ ≤ x ↔ lam / x ≤ g ^ C₀ := by
  have hgC : 0 < g ^ C₀ := pow_pos hg _
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hgC, div_le_iff₀ hx, mul_comm x]

/-- **The posterior shrink.** For `x = (k+1)^(-1/2)` the paid criterion reads
`λ √(k+1) ≤ g^C₀`: with `k ≍ log(1/α)` samples, a gain polynomial in `log(1/α)` is needed. -/
theorem paid_posterior_iff {g lam : ℝ} (C₀ k : ℕ) (hg : 0 < g) :
    lam * (1 / g) ^ C₀ ≤ (√((k : ℝ) + 1))⁻¹ ↔ lam * √((k : ℝ) + 1) ≤ g ^ C₀ := by
  have hs : 0 < √((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [paid_iff C₀ (inv_pos.mpr hs) hg, div_inv_eq_mul]

/-- **Paid steps, amortised.** If every step has `λ ≤ xⱼ gⱼ^C₀` and the gains multiply to at
most `Γ`, the shrinks multiply to at least `λ^K Γ^(-C₀)`. -/
theorem prod_shrink_ge_of_paid {K C₀ : ℕ} {lam Γ : ℝ} (x g : ℕ → ℝ) (hlam : 0 ≤ lam)
    (hx : ∀ j ∈ range K, 0 ≤ x j) (hg : ∀ j ∈ range K, 0 ≤ g j)
    (hpaid : ∀ j ∈ range K, lam ≤ x j * g j ^ C₀) (hΓ : ∏ j ∈ range K, g j ≤ Γ) :
    lam ^ K ≤ (∏ j ∈ range K, x j) * Γ ^ C₀ := by
  have h1 : lam ^ K ≤ ∏ j ∈ range K, (x j * g j ^ C₀) := by
    have e : ∏ _j ∈ range K, lam = lam ^ K := by simp
    rw [← e]
    exact Finset.prod_le_prod (fun _ _ => hlam) hpaid
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at h1
  have hx0 : 0 ≤ ∏ j ∈ range K, x j := Finset.prod_nonneg hx
  have hg0 : 0 ≤ ∏ j ∈ range K, g j := Finset.prod_nonneg hg
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg0 hΓ _) hx0)

/-- **Sparse expensive steps.** If step `j < K` shrinks by at least `λ ≤ 1` unless `j ∈ J`, and
steps in `J` shrink by at least `e^(-B)`, the total shrink is `≥ λ^K e^(-|J| B)`. So `O(u / B)`
expensive steps of cost `B` are affordable. -/
theorem prod_shrink_ge_sparse {K : ℕ} {lam B : ℝ} (x : ℕ → ℝ) (J : Finset ℕ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hB : 0 ≤ B) (hgood : ∀ j ∈ range K, j ∉ J → lam ≤ x j)
    (hbad : ∀ j ∈ J, exp (-B) ≤ x j) :
    lam ^ K * exp (-(J.card * B)) ≤ ∏ j ∈ range K, x j := by
  have hle : ∀ j ∈ range K, (if j ∈ J then exp (-B) else lam) ≤ x j := by
    intro j hj
    split_ifs with h
    · exact hbad j h
    · exact hgood j hj h
  have hlow := Finset.prod_le_prod (fun j _ => by split_ifs <;> positivity) hle
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const] at hlow
  refine le_trans ?_ hlow
  have he1 : exp (-B) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hcJ : ((range K).filter (· ∈ J)).card ≤ J.card := by
    refine Finset.card_le_card ?_
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hcK : ((range K).filter (· ∉ J)).card ≤ K :=
    (Finset.card_filter_le _ _).trans (Finset.card_range K).le
  have hE : exp (-(J.card * B)) ≤ exp (-B) ^ ((range K).filter (· ∈ J)).card := by
    rw [← Real.exp_nat_mul]
    calc exp (-(J.card * B)) = exp (-B) ^ J.card := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := pow_le_pow_of_le_one (exp_pos _).le he1 hcJ
      _ = _ := by rw [Real.exp_nat_mul]
  have hL : lam ^ K ≤ lam ^ ((range K).filter (· ∉ J)).card :=
    pow_le_pow_of_le_one hlam0 hlam1 hcK
  rw [mul_comm]
  exact mul_le_mul hE hL (pow_nonneg hlam0 _) (pow_nonneg (exp_pos _).le _)

end Erdos142Lean.CapSet.BigJump
