# MathlibReady: general quadratic-form lemmas prepared for Mathlib

This folder holds the general (non-Erdős) facts about quadratic forms that the cap-set work in
`Erdos142Lean/CapSet/` needed, rewritten in Mathlib style so they could be proposed upstream as
small pull requests. Nothing here has been submitted. No PR, Zulip post or GitHub comment has been
made or drafted.

* Separate `lean_lib` (`MathlibReady`) that imports **only Mathlib** (CI checks this).
* Uses the Lean module system (`module`, `public import`, `@[expose] public section`) like current
  Mathlib.
* Built with `--wfail` under `weak.linter.mathlibStandardSet = true`.
* `#lint in MathlibReady` (`scripts/MathlibReadyLint.lean`, imports all of Mathlib): 0 errors in 25
  declarations with 14 linters.
* `lake exe lint-style MathlibReady`: clean.
* Covered by the axiom audit (`scripts/AxiomCheck.lean`): only `propext`, `Classical.choice`,
  `Quot.sound`. No `sorry`, `native_decide` or `decide`.
* Every file has a comment saying it was LLM-generated, as Mathlib's AI policy asks.

Pinned Mathlib: `0df444a` (Aug 21, 2026). Overlap checks were done on Nov 30, 2026 against the
pinned copy and against Mathlib `master` (directory listings of `Mathlib/LinearAlgebra/QuadraticForm`
and `Mathlib/FieldTheory/Finite`, plus GitHub code and PR search). GitHub search is not exhaustive,
so re-check right before opening anything.

To upstream a file: copy it to the matching `Mathlib/...` path, replace `MathlibReady.` with
`Mathlib.` in its imports, and add it to `Mathlib.lean`.

## What was generalized

The repo versions are all over `ZMod 3`. The versions here are:

| Repo (`Erdos142Lean/CapSet/`) | Here | Generality now |
| --- | --- | --- |
| `Isotropic.TotallySingular` (own def) | `QuadraticMap.IsTotallySingular` | any `QuadraticMap R M N`, `CommRing R` |
| `ChevalleyQuad.exists_common_zero` | `QuadraticMap.exists_ne_zero_forall_eq_zero` | any finite field, any characteristic, any finite index type |
| `ChevalleyQuad.coordPoly` (used `2·2 = 1` in `𝔽₃`) | `QuadraticMap.toMvPolynomial` (via Mathlib's `toBilin`) | any commutative ring |
| `Isotropic.ternary_zero` (`decide`) | `QuadraticMap.not_anisotropic_of_two_lt_finrank` | any finite field (`decide` removed) |
| `NormGraph.finrank_le_two_mul` (ad-hoc "quadratic map" hypothesis) | `QuadraticMap.Anisotropic.finrank_le_two_mul` | Mathlib's `QuadraticMap K V N` + `Anisotropic`, any finite field |
| `MultiForm.exists_common_extend`, `exists_common_totallySingular` | `exists_isTotallySingular_finrank_eq_add_one`, `exists_isTotallySingular_of_mul_add_le` | any finite field; hypothesis simplified to `(t+1)d + t ≤ dim V` |
| `Isotropic.exists_totallySingular` (`(m-1)/2`) | `QuadraticMap.exists_isTotallySingular_finrank_eq` | any finite field, including characteristic 2 (a corollary of the previous row with `t = 1`) |
| `JointBias.radical_totallySingular` | `QuadraticMap.isTotallySingular_radical` | trivial with Mathlib's `QuadraticMap.radical` |
| `JointBias.two_mul_finrank_le_radical` | `IsTotallySingular.two_mul_finrank_le` (+ `_finrank_radical` when `2` is invertible) | any field, any characteristic |
| `GaussCount.three_mul_sum_sq_levels`, `sum_sq_levels` | `card_mul_sum_card_filter_sq`, `sum_card_mul_card_filter_sub_sq` | any finite field: a general identity using `radical` and `ker (polar Q)`; the clean form `∑ (q z_t − |V|)² = q(q−1)|V||rad|` when `2 ≠ 0` |
| (new) | `LinearMap.card_mul_card_filter_eq_of_ne_zero`, `IsTotallySingular.card_sq_le` | small helpers |

Left out on purpose:

* the bias lemmas in `BiasIsotropic.lean` and `JointBias.lean` (explicit `𝔽₃` constants, tuned to
  the Erdős argument);
* the graph and density increments in `MultiForm.lean` and `ChevalleyQuad.lean`, which are
  Erdős-specific.

## Files, suggested order, and PR notes

Each file is under 150 lines, so each could be its own small PR. Suggested order: 1 and 2 can go
in parallel, then 3 (needs 1 and 2), then 4 (needs 1).

### 1. `LinearAlgebra/QuadraticForm/TotallySingular.lean`

* Target path: `Mathlib/LinearAlgebra/QuadraticForm/TotallySingular.lean`
* Suggested PR title: `feat(LinearAlgebra/QuadraticForm): totally singular submodules`
* Depends on: `Mathlib.LinearAlgebra.QuadraticForm.Radical`, `Mathlib.LinearAlgebra.Dual.Lemmas`
* Contents:
  * `QuadraticMap.IsTotallySingular` and basic API (`bot`, `mono`, `comp_subtype`, `polar_eq_zero`,
    `sup_span_singleton`, `isTotallySingular_radical`)
  * `IsTotallySingular.two_mul_finrank_le`: `2 dim U ≤ dim V + dim ker (polar Q)`
  * `IsTotallySingular.two_mul_finrank_le_finrank_radical`
* Overlaps:
  * Mathlib has `QuadraticMap.radical`, `radical_le_ker_polarBilin` and
    `radical_eq_ker_polarBilin` (`QuadraticForm/Radical.lean`). These are reused.
    `isTotallySingular_radical` is immediate from that definition and may be judged too trivial.
  * **Open PR #42719** (justinhalford, opened Aug 13, 2026, last updated Sep 16, 2026):
    `LinearMap.BilinForm.two_mul_finrank_le_of_le_orthogonal`, meaning that for a *nondegenerate
    bilinear* form a totally isotropic subspace has `2 dim W ≤ dim V`. That is the bilinear,
    nondegenerate special case of our bound. Our version is for quadratic forms, allows a radical,
    and works in characteristic 2. Check its status first. Reviewers may want our lemma stated via
    that PR's bilinear version, or the two merged.
  * Naming: Mathlib has no "totally isotropic" or "totally singular" API on master, so the name is
    a judgement call. "Totally singular" (`Q = 0` on `U`) is the standard term for quadratic forms
    in characteristic 2 (Elman–Karpenko–Merkurjev). Reviewers may prefer a different name.

### 2. `FieldTheory/Finite/QuadraticForm/Isotropic.lean`

* Target path: `Mathlib/FieldTheory/Finite/QuadraticForm/Isotropic.lean`. It could also be appended
  to `Mathlib/FieldTheory/ChevalleyWarning.lean`.
* Suggested PR title: `feat(FieldTheory/Finite): quadratic forms over finite fields are isotropic`
* Depends on: `Mathlib.FieldTheory.ChevalleyWarning`, `Mathlib.LinearAlgebra.QuadraticForm.Basis`
* Contents:
  * `QuadraticMap.toMvPolynomial`, `eval_toMvPolynomial`, `totalDegree_toMvPolynomial_le`
  * `exists_ne_zero_forall_eq_zero`: `t` forms with `2t < dim V` have a common nonzero zero
  * `not_anisotropic_of_two_lt_finrank`: dim ≥ 3 ⇒ isotropic
  * `Anisotropic.finrank_le_two_mul`: anisotropic `Q : V → N` ⇒ `dim V ≤ 2 dim N`
* Overlaps:
  * Reuses `char_dvd_card_solutions_of_fintype_sum_lt` (Chevalley–Warning),
    `QuadraticMap.toBilin` / `toQuadraticMap_toBilin`, `QuadraticMap.Anisotropic`,
    `not_anisotropic_iff_exists`, and `LinearMap.compQuadraticMap`.
  * No isotropy result for finite fields was found on master. Chevalley–Warning is only used in
    `Combinatorics/Additive/ErdosGinzburgZiv.lean`.
  * `toMvPolynomial` might be wanted elsewhere, e.g. in `QuadraticForm/Basis.lean`, and might
    need a different name.

### 3. `FieldTheory/Finite/QuadraticForm/TotallySingular.lean`

* Target path: `Mathlib/FieldTheory/Finite/QuadraticForm/TotallySingular.lean`
* Suggested PR title: `feat(FieldTheory/Finite): Witt index of quadratic forms over finite fields`
* Depends on: files 1 and 2
* Contents:
  * `exists_isTotallySingular_finrank_eq_add_one`: the greedy step
  * `exists_isTotallySingular_of_mul_add_le`: `t` forms vanish together on a `d`-dimensional
    subspace when `(t+1)d + t ≤ dim V`
  * `exists_isTotallySingular_finrank_eq`: one form vanishes on a subspace of dimension
    `(dim V − 1)/2`
* Overlaps: no Witt index in Mathlib (pinned or master). If Mathlib later defines a Witt index,
  the last result should be restated in terms of it.

### 4. `FieldTheory/Finite/QuadraticForm/LevelSets.lean`

* Target path: `Mathlib/FieldTheory/Finite/QuadraticForm/LevelSets.lean`. Reviewers may prefer a
  `NumberTheory` path near Gauss sums.
* Suggested PR title:
  `feat(FieldTheory/Finite): second moment of the level sets of a quadratic form`
* Depends on: file 1, `Mathlib.FieldTheory.Finiteness`, `Mathlib.GroupTheory.Index`
* Contents:
  * `LinearMap.card_mul_card_filter_eq_of_ne_zero`
  * `card_mul_card_filter_map_add_eq`
  * `card_mul_sum_card_filter_sq` (all characteristics)
  * `sum_card_mul_card_filter_sub_sq` (`2 ≠ 0`)
  * `IsTotallySingular.card_sq_le`
* Overlaps:
  * `AddMonoidHom.card_fiber_eq_of_mem_range` (`GroupTheory/Index.lean`) is reused.
    `card_mul_card_filter_eq_of_ne_zero` might be judged a thin wrapper around it.
  * **Open PR #46030** (opened Nov 14, 2026): `gaussSum_norm_eq_sqrt_card`, the modulus of the
    one-variable quadratic Gauss sum with characters. This file is the character-free,
    many-variable analogue, so they are related but do not overlap.
  * The Lidl–Niederreiter reference has no key in Mathlib's `docs/references.bib`. Add a bib
    entry or keep it as plain text.

## Checklist before any PR (Kyle must do these himself)

- [ ] Read and understand every line of the file. Mathlib's policy requires that you can explain
      and defend each step in review without AI help.
- [ ] Re-check Mathlib master and open PRs for overlaps, especially #42719, right before
      submitting.
- [ ] Decide whether to ask on Zulip first whether the API (names, paths, generality) is wanted.
      Write any Zulip message yourself.
- [ ] Disclose AI use in the PR description, as the policy requires. Keep or adapt the
      "LLM-generated" comment in the file.
- [ ] Write the PR description and every review reply yourself. No AI-written GitHub or Zulip
      text.
- [ ] Copy to the `Mathlib/...` path, fix imports, add to `Mathlib.lean`, and run `lake build`,
      `lake exe lint-style` and `#lint` inside a Mathlib checkout (the copyright year and the
      linter set may differ).
- [ ] One file per PR, in the order above, waiting for each dependency to merge.
