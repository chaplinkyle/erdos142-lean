# erdos142-lean

Lean 4 + Mathlib proofs, with no `sorry` and no custom axioms, of

* **Meshulam's theorem** for `𝔽₃`-vector spaces (cap sets have size `O(3ⁿ/n)`), by an elementary
  density-increment argument (LeanAPAP already has a much stronger finite-field bound; see
  *Prior art*), and
* **Roth's theorem** with Roth's original bound `r₃(N) = O(N / log log N)`, with explicit constants,

together with a bridge to the statement of
[Erdős problem 142](https://www.erdosproblems.com/142) in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

## Headline theorems

Both are stated in [`Main.lean`](Main.lean) using only standard Mathlib notions (`Finset`, `ZMod`,
`Module.finrank`, `ThreeAPFree`, `rothNumberNat`, `Real.log`). No project definition appears in
either statement.

```lean
/-- Meshulam's theorem. A 3AP-free set (cap set) in a finite `ZMod 3`-vector space `V`
satisfies `|A| · (dim V + 1) ≤ 3 ^ (dim V + 1)`. -/
theorem Erdos142Lean.meshulam_capset (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Finite V]
    (A : Finset V) (hA : ThreeAPFree (A : Set V)) :
    A.card * (finrank (ZMod 3) V + 1) ≤ 3 ^ (finrank (ZMod 3) V + 1)

/-- Roth's theorem with the classical bound. -/
theorem Erdos142Lean.roth_explicit (N : ℕ) :
    (rothNumberNat N : ℝ) * Real.log (Real.log N) ≤ 1100 * N
```

`Main.lean` also contains:

* `meshulam_capset_pi`: `(A.card : ℝ) ≤ 3 * 3 ^ n / (n + 1)` for `A ⊆ Fin n → ZMod 3`;
* `rothNumberNat_isBigO`: `rothNumberNat N = O(N / log log N)`;
* sanity checks. `ThreeAPFree` unfolds by `Iff.rfl` to the usual condition, `ZMod 3` is not
  3AP-free, `{0, 1}` is 3AP-free, and in dimension 8 the bound gives `|A| ≤ 2187`.

The board part (`board/`) adds `Erdos142Board.r_three_isBigO`, which states
`Erdos142.r 3 N = O(N / log log N)` for the board's own `Erdos142.r`, plus related facts about
`Erdos142.r k N` (monotonicity, Behrend-type lower bounds and window lemmas). These results do
**not** settle the open Erdős 142 problem. They are the `k = 3` case and structural lemmas.

## Layout

```
Main.lean                                       headline statements (Mathlib types only)
Erdos142Lean.lean                               root import
Erdos142Lean/
  ForMathlib/                                   general lemmas, candidates for Mathlib
    Combinatorics/ThreeAPFreeAffine.lean        ThreeAPFree under affine maps and casts to ZMod
    LinearAlgebra/DualZModThree.lean            dual of a ZMod 3-space: orthogonality, kernel dim
    Fourier/ThreeAP.lean                        3AP counting identity, Parseval, large coefficient,
                                                density increment on finite abelian groups
    Fourier/ThreeAPBalanced.lean                trilinear Cauchy–Schwarz bounds, telescoping,
                                                balanced-function large coefficient
  CapSet/Meshulam.lean                          Meshulam's theorem (character-free)
  Roth/Int.lean                                 transfer from [0, n) to ZMod M; Dirichlet
  Roth/Incr.lean                                density increment on progressions
  Roth/Iter.lean                                iteration: r₃(N) log log N ≤ 1100 N
scripts/AxiomCheck.lean                         axiom audit of every declaration
board/                                          bridge to formal-conjectures (separate package)
```

## Building

Pinned versions:

* Lean `leanprover/lean4:v4.33.1` (`lean-toolchain`)
* Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (tag `v4.33.1`, `lake-manifest.json`)
* formal-conjectures `7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc` (board part only)

Core library (Mathlib only):

```bash
lake exe cache get
lake build                              # builds Erdos142Lean and Main
lake env lean scripts/AxiomCheck.lean   # axiom audit
```

Board part (requires formal-conjectures, which uses the same Mathlib revision):

```bash
cd board
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

The core does not depend on formal-conjectures. The board package depends on the core through
`path = ".."`.

## Verification

* `scripts/AxiomCheck.lean` runs `collectAxioms` on **every** declaration defined in this
  package (122 declarations) and fails unless each one depends only on `propext`, `Classical.choice` and
  `Quot.sound`. The CI workflow (`.github/workflows/lean_action_ci.yml`) runs it on every push,
  after a `lake build --wfail`.
* `lake env leanchecker` replays the modules through the Lean kernel.
* The core sources contain no `sorry`, `admit`, `native_decide`, `decide`, `axiom`,
  `implemented_by` or `extern`, and set no options at all (in particular no `maxHeartbeats`).
  The board files use kernel `decide` (not `native_decide`) for a few small finite checks.
* `board/AxiomCheck.lean` runs the same audit on all 72 board declarations.
* The build is warning-free with Mathlib's standard linter set
  (`weak.linter.mathlibStandardSet = true`), and `#lint` (Batteries) passes on `Erdos142Lean`.

## Mathematics

**Meshulam (`CapSet/Meshulam.lean`).** This is a character-free version of Meshulam's
density-increment argument. Everything is an integer identity summed over the dual space
`Module.Dual (ZMod 3) V`. For a functional `f`, write `aⱼ = |A ∩ {f = j}|` and `s = |A|`.

1. Orthogonality: `3·#{f | f w = 0} = |V*| + 2|V*|·[w = 0]`.
2. `3·#{(x,y,z) ∈ A³ | f x + f y + f z = 0} = s³ + ∏ⱼ (3aⱼ − s)`.
3. `∑_f ∏ⱼ (3aⱼ − s) = 2|V|·#{x + y + z = 0}`, which equals `2|V|·s` for a cap set.
4. Parseval: `∑_f ∑ⱼ (3aⱼ − s)² = 6|V|·s`.
5. If `b₀ + b₁ + b₂ = 0` and `bᵢ ≤ t`, then `−3 b₀b₁b₂ ≤ t ∑ bᵢ²`. This gives a hyperplane with
   `s² − |V| ≤ (3aⱼ − s)|V|`.
6. Translate into `ker f` and induct on `finrank`.

**Roth (`ForMathlib/Fourier`, `Roth/`).** This follows Roth's 1953 argument. Fourier analysis on
`ZMod M` (`AddChar`) and a balanced-function Cauchy–Schwarz bound give a large Fourier
coefficient. Dirichlet approximation turns it into a density increment `δ ↦ δ + δ²/384` on a
long arithmetic progression. Iterating that increment gives
`rothNumberNat N · log log N ≤ 1100 N` for every `N`.

## Candidate Mathlib PRs

1. `Erdos142Lean/ForMathlib/Combinatorics/ThreeAPFreeAffine.lean`:
   `ThreeAPFree` is preserved by `x ↦ a + q x` (preimage and image), and by the cast
   `[0, n) → ZMod M` when `2n ≤ M`. Target: `Mathlib/Combinatorics/Additive/AP/Three/Defs.lean`.
2. `Erdos142Lean/ForMathlib/LinearAlgebra/DualZModThree.lean`:
   orthogonality `3·#{f : V* | f w = 0} = |V*| + 2|V*|[w = 0]`, fibre counts of a functional, and
   `finrank (ker f) = finrank V − 1` for `f ≠ 0`. Generalising from `ZMod 3` to any finite field
   `𝔽_q` would be the natural form for Mathlib.
3. `Erdos142Lean/ForMathlib/Fourier/ThreeAP.lean`: the 3AP counting identity, Parseval for
   unnormalised coefficients, and the large-coefficient lemma for 3AP-free sets in groups of odd
   order. Target: near `Mathlib/Analysis/Fourier/FiniteAbelian/`. This should be aligned with
   Mathlib's `dft` / `ZMod.dft` conventions first.
4. `Erdos142Lean/ForMathlib/Fourier/ThreeAPBalanced.lean`: the trilinear bound
   `‖T(f,g,h)‖ ≤ ‖f̂‖_∞ ‖g‖₂ ‖h‖₂` and telescoping for `threeAPSum`.
5. Meshulam's theorem itself (`CapSet/Meshulam.lean`), as a quantitative companion to Mathlib's
   `roth_3ap_theorem`. It would sit near `Mathlib/Combinatorics/Additive/AP/Three/`.

## Prior art (searched 2026-11-28; not exhaustive)

* **Mathlib** (pinned rev) has `ThreeAPFree`, `rothNumberNat`, Behrend's construction, and the
  qualitative Roth theorem `roth_3ap_theorem` / `roth_3ap_theorem_nat` via the corners theorem
  ([docs](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Additive/Corner/Roth.html)).
  It has no cap-set upper bound and no `N / log log N` bound.
* **Dahmen–Hölzl–Lewis**, *Formalizing the Solution to the Cap Set Problem* (ITP 2019,
  [arXiv:1907.01449](https://arxiv.org/abs/1907.01449),
  [code](https://github.com/lean-forward/cap_set_problem)), formalizes the much stronger
  Ellenberg–Gijswijt bound in **Lean 3**. We found no Lean 4 port.
* **LeanAPAP** ([YaelDillies/LeanAPAP](https://github.com/YaelDillies/LeanAPAP), audited at commit
  [`b401f6e`](https://github.com/YaelDillies/LeanAPAP/commit/b401f6e22417e6dbe6f87d6620571ea6c513aed3),
  2026-11-23; Lean `v4.37.0-rc1`, Mathlib `c47f9ad`). This is the Bloom–Sisask exposition of
  Kelley–Meka. Its finite-field theorem `ff` (`APAP/FiniteField.lean`) states that for prime
  `q ≥ 3` and a nonempty 3AP-free `A` in a `ZMod q`-vector space `G`,
  `finrank (ZMod q) G ≤ 2^148 · 𝓛(dens A)^9`. We built it and ran `#print axioms ff`, which gives
  `[propext, Classical.choice, Quot.sound]`. So `ff` is **sorry-free**, even though the repository
  contains unsound `sorry`-based `positivity` helpers (`APAP/Prereqs/DummyPositivity.lean`) in its
  import cone. The `sorry`s in `APAP/Prereqs/Bohr/` are outside `ff`'s import cone.
  **`ff` is a far stronger finite-field bound than Meshulam's** (density `exp(-c n^{1/9})` instead
  of `O(1/n)`), and in `𝔽₃ⁿ` it already implies a cap-set bound of Meshulam type.
  The integer theorem `int` (`APAP/Integer.lean`) is still `:= sorry`, and `#print axioms int`
  includes `sorryAx`.
* **atlas-lean** ([facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean))
  has exact cap-set sizes in dimensions 3 and 4.
* **LeanGenius** ([erdos-185](https://leangenius.org/proof/erdos-185),
  [roth-theorem-k3](https://leangenius.org/proof/roth-theorem-k3-oq-01)) takes Meshulam's bound
  and the quantitative Roth bounds as **axioms**.
* **leaps-in-bounds** ([daniel-munro/leaps-in-bounds](https://github.com/daniel-munro/leaps-in-bounds))
  and **formal-conjectures** contain statements only.
* We found no Isabelle or Coq formalization of Meshulam's bound or of Roth's `N / log log N`
  bound.

Positioning:

* **Cap sets.** LeanAPAP's sorry-free `ff` is a much stronger finite-field result. The
  contribution here is an *elementary, self-contained, Mathlib-only* formalization of Meshulam's
  density-increment argument with explicit constants (`|A|(n + 1) ≤ 3^(n+1)`). It uses no
  almost-periodicity, about 500 lines and no dependencies beyond Mathlib. It is not the first
  cap-set bound in Lean 4.
* **Integers.** We found no complete, sorry-free quantitative upper bound for `rothNumberNat` in
  Lean. Mathlib has only `o(N)`, LeanAPAP's `int` is `sorry`, and LeanGenius and others state the
  bounds as axioms. As far as we can tell, `roth_explicit`
  (`r₃(N) · log log N ≤ 1100 N`) is the first complete quantitative integer Roth bound in Lean.
  Corrections are welcome.

## Scope

Meshulam proves `|A| ≤ 2|G|/n` for every finite abelian group `G` of odd order with `n` cyclic
factors. Only the `𝔽₃ⁿ` case is formalized here, with constant `3` and denominator `n + 1`. The
Roth constant `1100` is not optimized.

## References

* K. F. Roth, *On certain sets of integers*, J. London Math. Soc. **28** (1953), 104–109.
  [doi:10.1112/jlms/s1-28.1.104](https://doi.org/10.1112/jlms/s1-28.1.104)
* R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  J. Combin. Theory Ser. A **71** (1995), no. 1, 168–172.
  [doi:10.1016/0097-3165(95)90024-1](https://doi.org/10.1016/0097-3165(95)90024-1), MR1335785.

```bibtex
@article{Roth1953,
  author  = {Roth, K. F.},
  title   = {On certain sets of integers},
  journal = {Journal of the London Mathematical Society},
  volume  = {s1-28},
  number  = {1},
  pages   = {104--109},
  year    = {1953},
  doi     = {10.1112/jlms/s1-28.1.104}
}
@article{Meshulam1995,
  author  = {Meshulam, Roy},
  title   = {On subsets of finite abelian groups with no 3-term arithmetic progressions},
  journal = {Journal of Combinatorial Theory, Series A},
  volume  = {71},
  number  = {1},
  pages   = {168--172},
  year    = {1995},
  doi     = {10.1016/0097-3165(95)90024-1}
}
```

## License

Apache-2.0. See `LICENSE`.
