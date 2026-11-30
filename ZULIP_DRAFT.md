<!-- Archived draft (posted to Lean Zulip on 2026-11-29 in an earlier version). -->
> **Update (2026-11-29).** Answering question 1 below: yes, there is prior art. An earlier
> Lean 4 proof of the Kelley–Meka bound `r₃(N) ≤ N exp(-c (log N)^(1/12))` is in
> [plby/lean-proofs](https://github.com/plby/lean-proofs) (`src/latest/ErdosProblems/Erdos140`,
> since September 2026), and Left to Solve merged a port on 2026-11-27
> ([open-math-agents#3227](https://github.com/lefttosolve2/open-math-agents/pull/3227)).
> This repository is an independent formalization with explicit constants (now exponent `1/12`,
> `kelley_meka_explicit_12`), plus Bourgain's and Roth's bounds and the formal-conjectures
> `k = 3` case `erdos_142_lower_three`. It does not claim to be the first Lean proof of
> Kelley–Meka.

**Topic:** A sorry-free Kelley–Meka-type bound for `rothNumberNat` (plus Bourgain, Roth, Meshulam)

Hi all! I've formalized quantitative upper bounds for 3AP-free sets of integers in Lean 4 + Mathlib
(Lean v4.33.1, Mathlib `0df444a3`), and I'd appreciate review. The headline statements use only
Mathlib notions:

```lean
theorem kelley_meka_explicit (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 48 : ℝ) / 6000))

theorem rothNumberNat_isLittleO_div_log :
    (fun N ↦ (rothNumberNat N : ℝ)) =o[atTop] fun N : ℕ ↦ (N : ℝ) / Real.log N

theorem bourgain_explicit (N : ℕ) (hN : 1024 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 556092 * N * √(Real.log (Real.log N) / Real.log N)

theorem roth_explicit (N : ℕ) :
    (rothNumberNat N : ℝ) * Real.log (Real.log N) ≤ 1100 * N
```

* **Kelley–Meka-type bound.** The proof works in `ZMod (2N + 1)` with Bohr sets. It goes through
  Hölder and unbalancing, sifting (dependent random choice), Croot–Sisask almost periodicity in
  `L^p`, Rudin's inequality and Chang's lemma, and Chang–Bogolyubov. The density increment is run
  relative to regular Bohr sets for `O(log(1/α))` steps. The exponent is `1/48`, not the `1/12` of
  Kelley–Meka or the `1/9` of Bloom–Sisask, because I didn't optimize the parameters. It is enough
  for `r₃(N) = o(N / log N)`, and also `O(N / (log N)²)`.
* **Bourgain (1999)** and **Roth (1953)** come with explicit constants. There's also an
  elementary, character-free **Meshulam** cap-set bound,
  `|A| · (dim V + 1) ≤ 3 ^ (dim V + 1)`.
* **Erdős 142 link.** A separate `board/` package, pinned to formal-conjectures `7efc6d1`, proves
  `Erdos142Board.erdos_142_lower_three : (fun N => (Erdos142.r 3 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)`.
  That is the `k = 3` case of `Erdos142.erdos_142.variants.lower`. The cases `k ≥ 4` are not done.
* **Trust.** No `sorry` and no `native_decide`. A CI script runs `collectAxioms` on every
  declaration and checks it uses only `propext`, `Classical.choice` and `Quot.sound`.

Repo: https://github.com/chaplinkyle/erdos142-lean

Questions:
1. **Prior art.** As I understand it, LeanAPAP (Dillies–Mehta, the Bloom–Sisask exposition) has a
   sorry-free finite-field theorem `ff` at `b401f6e`, but its integer theorem `int` is still
   `sorry`. Mathlib has only `rothNumberNat = o(N)`. I couldn't find another complete quantitative
   integer bound in Lean. Did I miss one?
2. **Review.** I'd be grateful if someone could look over the statements in `Main.lean` and
   `board/Erdos142Board/KelleyMekaBound.lean` and check that they say what they should.
3. **Upstreaming.** Would any of the pieces be welcome in Mathlib or LeanAPAP? Candidates are Bohr
   sets with regularity, Chang's lemma and Rudin's inequality, Croot–Sisask in `L^p`, Hoeffding
   for uniform sampling, and `ThreeAPFree` under affine maps. I'm happy to refactor to Mathlib's
   conventions.

Thanks!
