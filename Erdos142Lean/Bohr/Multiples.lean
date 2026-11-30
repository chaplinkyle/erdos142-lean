/-
Copyright (c) 2026 Kyle Chaplin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Chaplin
-/
import Erdos142Lean.Bohr.Weighted

/-!
# Multiples of characters and narrow Bohr sets

`‖z ^ m - 1‖ ≤ m ‖z - 1‖` on the unit circle. Hence a Bohr set narrowed by a factor `m` sits
inside the Bohr set of the `m`-th powers ("fine multiples") of its characters at the original
radius. This is the containment behind idea 10 in `docs/ROUTE_TO_1_5.md`.
-/

namespace Erdos142Lean.Bohr

open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
theorem norm_pow_sub_one_le {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖z ^ m - 1‖ ≤ m * ‖z - 1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : z ^ (m + 1) - 1 = z * (z ^ m - 1) + (z - 1) := by ring
    rw [h]
    calc ‖z * (z ^ m - 1) + (z - 1)‖ ≤ ‖z * (z ^ m - 1)‖ + ‖z - 1‖ := norm_add_le _ _
      _ = ‖z ^ m - 1‖ + ‖z - 1‖ := by rw [norm_mul, hz, one_mul]
      _ ≤ m * ‖z - 1‖ + ‖z - 1‖ := by linarith
      _ = ((m + 1 : ℕ) : ℝ) * ‖z - 1‖ := by push_cast; ring

omit [Fintype G] in
theorem norm_pow_char_sub_one_le [Finite G] (γ : AddChar G ℂ) (m : ℕ) (x : G) :
    ‖(γ ^ m) x - 1‖ ≤ m * ‖γ x - 1‖ := by
  rw [AddChar.pow_apply]
  exact norm_pow_sub_one_le (AddChar.norm_apply γ x) m

/-- A Bohr set narrowed by `m` lies in the Bohr set of the `m`-th powers at the full radius. -/
theorem bohr_div_subset_bohrW_pow (Γ : Finset (AddChar G ℂ)) {m : ℕ}
    (hm : 0 < m) (ρ : ℝ) :
    bohr Γ (ρ / m) ⊆ bohrW (Γ.image (· ^ m)) (fun _ => ρ) := by
  classical
  intro x hx
  rw [mem_bohr] at hx
  rw [mem_bohrW]
  intro χ hχ
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hχ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc ‖(γ ^ m) x - 1‖ ≤ m * ‖γ x - 1‖ := norm_pow_char_sub_one_le γ m x
    _ ≤ m * (ρ / m) := by gcongr; exact hx γ hγ
    _ = ρ := by field_simp

end Erdos142Lean.Bohr
