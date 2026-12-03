# erdos142-lean

[![Lean Action CI](https://github.com/chaplinkyle/erdos142-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/chaplinkyle/erdos142-lean/actions/workflows/lean_action_ci.yml)

Machine-checked upper bounds, in Lean 4 + Mathlib, for the size of sets of integers with no
three-term arithmetic progression, connected to
[Erdős problem 142](https://www.erdosproblems.com/142).

## In plain English

Pick as many numbers as you can from `1, …, N` without ever picking three evenly spaced ones
(like 5, 9, 13). Call the largest possible count `r₃(N)`. Mathematicians have proved on paper
that `r₃(N)` is much smaller than `N`; the breakthrough is due to Kelley and Meka (2023), with
later refinements by Bloom and Sisask (exponent `1/9`) and Raghavan (2026, exponent `1/6` up to a
`log log` factor, [arXiv:2603.27045](https://arxiv.org/abs/2603.27045)).
This repository proves the Kelley–Meka bound in Lean, a proof checker that verifies every step,
with their exponent `1/12`, with Bloom and Sisask's exponent `1/9`, with exponent `1/7` (adding
Raghavan's iterated sifting) and with Raghavan's exponent `1/6` up to a `log log` factor (adding
his Bohr-radius control as well). It is an independent formalization with explicit constants;
an earlier Lean proof of the Kelley–Meka `1/12` bound exists (see [Prior art](#prior-art-searched-2026-11-28-updated-2026-11-29-not-exhaustive)). As a consequence it proves the `k = 3` case of the "lower" variant of Erdős problem
142, as stated in formal-conjectures. It does **not** solve Erdős problem 142: the asymptotic
formula for `r₃(N)` is open, and the cases `k ≥ 4` are not proved here.
For all `k`, see OpenAI's October 2026 release ([Prior art](#prior-art-searched-2026-11-28-updated-2026-11-29-not-exhaustive)):
its paper claims `r_k(N) ≤ C_k N exp(-c_k (log N)^{ε_k})` for every fixed `k ≥ 3` and states that
no improvement of the three-term exponent is claimed.

## Headline theorems

`r₃ = rothNumberNat` (Mathlib). Statements in [`Main.lean`](Main.lean) use only Mathlib notions.

```lean
/-- Kelley–Meka (2023) with Bloom–Sisask bootstrapping (2023) and Raghavan's iterated sifting
and Bohr-radius control (2026, arXiv:2603.27045); exponent 1/6 up to log log. -/
theorem Erdos142Lean.kelley_meka_explicit_6 (N : ℕ) (hN : 16 ≤ N) :
    (rothNumberNat N : ℝ) ≤
      12 * N * Real.exp (-((Real.log N / Real.log (Real.log N)) ^ (1 / 6 : ℝ) / 24000))

/-- Corollary: no `log log` at every exponent `θ < 1/6` (Raghavan's Theorem 1.4 states
`exp(-log(N)^(1/6 - o(1)))`); the exponent `1/6` itself without `log log` is open. -/
theorem Erdos142Lean.kelley_meka_explicit_lt_sixth {θ : ℝ} (hθ : θ < 1 / 6) (N : ℕ)
    (hN : 16 ≤ N) :
    (rothNumberNat N : ℝ) ≤
      12 * N * Real.exp (-((1 - 6 * θ) ^ (1 / 6 : ℝ) * Real.log N ^ θ / 24000))

/-- The same with iterated sifting but without radius control; exponent 1/7. -/
theorem Erdos142Lean.kelley_meka_explicit_7 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 7 : ℝ) / 12000))

/-- Kelley–Meka (2023) with the Bloom–Sisask improvement (2023); exponent 1/9
(Kelley–Meka's 1/12 is `kelley_meka_explicit_12`). -/
theorem Erdos142Lean.kelley_meka_explicit_9 (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 9 : ℝ) / 6000))

/-- Bourgain's bound (1999). -/
theorem Erdos142Lean.bourgain_explicit (N : ℕ) (hN : 1024 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 556092 * N * √(Real.log (Real.log N) / Real.log N)

/-- Roth's bound (1953). -/
theorem Erdos142Lean.roth_explicit (N : ℕ) :
    (rothNumberNat N : ℝ) * Real.log (Real.log N) ≤ 1100 * N

/-- Meshulam's theorem (1995) for cap sets in a finite `ZMod 3`-vector space. -/
theorem Erdos142Lean.meshulam_capset (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Finite V]
    (A : Finset V) (hA : ThreeAPFree (A : Set V)) :
    A.card * (finrank (ZMod 3) V + 1) ≤ 3 ^ (finrank (ZMod 3) V + 1)

/-- The Kelley–Meka iteration above, run in a `ZMod 3`-vector space, where Bohr sets contain
subgroups and there is no radius loss: exponent 1/5 (the 𝔽_qⁿ shape of Raghavan's argument,
arXiv:2603.27045, Thm 1.5; the polynomial method gives much stronger cap-set bounds). -/
theorem Erdos142Lean.kelley_meka_zmod3_5 (V : Type*) [AddCommGroup V] [Module (ZMod 3) V]
    [Fintype V] (ℓ : ℕ) (A : Finset V) (hA : ThreeAPFree (A : Set V))
    (hdens : (1 / 2 : ℝ) ^ ℓ * Fintype.card V ≤ A.card) :
    (Fintype.card V : ℝ) < Real.exp (5 * 10 ^ 19 * ((ℓ : ℝ) + 1) ^ 5)
```

The exponent `1/5` in `kelley_meka_zmod3_5` is for `ZMod 3`-vector spaces only. For the integers
the bound here is still `1/6` up to `log log`; the extra power comes from shrinking the Bohr
radius at every step, which has no analogue over `ZMod 3`.
The status of exponent `1/5` for the integers, the open step and a conditional reduction
(`KelleyMeka.km_card_lt_exp_5_of_supply`) are described in
[`docs/ROUTE_TO_1_5.md`](docs/ROUTE_TO_1_5.md).

Cap-set side results (`Erdos142Lean/CapSet/`): `Meshulam.exists_increment_of_count` is the
deficiency form of Meshulam's step for any set. `NormGraph.exists_flat_cap` formalizes Lev's
classical norm-graph cap sets (see Gowers's 2011 blog post "More on the cap-set problem"). These
have size `9ᵏ` in `𝔽₃^{3k}`, and no hyperplane carries relative bias above `√6·α`.
`NormGraph.no_hyperplane_step` derives from them that no "increment `≳ 1/log(1/α)` on a
hyperplane" step exists. This rules out the E″ route in
[`docs/ROUTE_TO_1_5.md`](docs/ROUTE_TO_1_5.md).

`Isotropic.exists_totallySingular` formalizes the classical Witt-index bound over `𝔽₃` (a
quadratic form on `𝔽₃^m` vanishes on a subspace of dimension `(m−1)/2`). With it,
`NormGraph.lev_increment` shows that Lev's sets, despite their flat spectrum, have 3× density on
a subspace of codimension `k + 2`. This is the multi-direction increment ("E‴") discussed in the
route document.

`NormGraph.quadGraph_increment` extends this to every graph of an anisotropic quadratic map
`N : 𝔽₃^m → 𝔽₃^k`, using Mathlib's Chevalley–Warning theorem (via `Isotropic.exists_common_zero`,
which gives `m ≤ 2k`). `NormGraph.quadGraph_increment_multi` is the several-forms version (density
`3^t·α`). `NormGraph.lev_coset_bound` proves the matching ceiling: on every coset of codimension
`r`, Lev's sets have density at most `α(1 + 3^r α)`. E‴ for general sets remains open. The integer
exponent bound proved here is unchanged.

`Isotropic.exists_totallySingular_of_bias` shows that a quadratic form over `𝔽₃` whose zero count
deviates from `|W|/3` by `ε` vanishes on a subspace of size `≥ ε/18`. The proof is elementary and
avoids Gauss sums. With it, `NormGraph.deficientGraph_increment` proves the 3× increment for every
3AP-deficient quadratic graph (not necessarily 3AP-free), at codimension
`≤ log₃(1/α) + log₃(1/D) + 3` whatever the ambient dimension. `Isotropic.levelSet_increment`
turns density on a quadric level set into density on an affine subspace, for arbitrary sets. The
missing step for general sets (deficiency ⇒ correlation with a biased quadric) is open.

`Isotropic.exists_common_totallySingular_of_bias` (joint version) gives one subspace totally
singular for `t` forms at once, of codimension `≤ Σ 2c_i`, and `NormGraph.jointBias_increment`
turns this into a `3^t` gain for quadratic graphs. `Isotropic.noisyGraph_increment` is the robust
version for any set (noisy or partial graphs). Numerical tests of the missing step
(`docs/experiments/e7_phase_quadric.py`) find no signal above random-set baselines for greedy caps,
and the search used is too weak to recover planted structure at `n ≥ 8`, so they neither support
nor refute it (details in the route document).

`Isotropic.sum_sq_levels` proves the exact identity `∑_t (3 #{Q = t} - |W|)² = 6 |W| |rad Q|`
(the character-free Gauss-sum modulus), so "biased levels" and "low rank" are the same condition;
`Isotropic.levelBias_increment` passes density on any level set of `Q + λ` to an affine subspace
of codimension `≤ rank Q + 1`, and `Isotropic.three_mul_card_level_poly` shows the level sets of
`Q + λ` are exactly equidistributed when `λ` is non-zero on the radical. A stronger search
(`docs/experiments/e8_quadric_search.py`: exact null space of the monomial matrix, RANSAC,
annealing) recovers planted quadric level sets exactly (Lev lifts, `n = 8..12`) and with up to
15% added points, but not at 20%; on greedy caps (`n = 10..13`) and 3AP-killed random sets it
finds nothing above random-set baselines.

`Captured.exists_coset_increment_of_captured` (round 7) proves, without Fourier analysis, that if
`|W| · #{(a,b,c) ∈ A³ : a+b+c ∈ K} < (1 − δ²)|A|³|K|` then some coset of `K` has density
`> (1+δ)α`; in Fourier terms, deficiency `D_K` seen by `K^⊥` gives a coset gain `√D_K`. A
detector seeded by the large Fourier coefficients (`docs/experiments/e9_slice_detector.py`)
recovers planted quadrics of rank `≤ 6` with 40% outliers, and finds nothing above random-set
baselines on greedy caps and 3AP-killed sets at `n = 14..16`. The integer exponent is unchanged.
Round 8 adds `Captured.exists_cosetTriple_deficient` (if `K` captures little deficiency, some
coset triple keeps relative deficiency `≥ (D − D_K)/(1 − D_K)`) and asymmetric versions of the
increment, giving a dichotomy closed under iteration on triples of sets. A derivative-based
detector (`docs/experiments/e11_derivative_detector.py`) recovers planted quadrics up to rank
`n − 1` with 40% outliers when `α²3ⁿ` is in the hundreds. Power tests show that neither detector
can see gains near `D/L` at cap density for `n ≤ 16`, so the null results on caps are uninformative
at that scale.
Round 9: a shift-averaged detector also fails at cap density (gains up to 0.5 invisible at
`n = 10, 12`), and the bottleneck is statistical, not compute. The deficiency captured by
low-codimension subspaces in greedy caps matches the random-subspace average. `CapSet/Bookkeeping.lean`
adds the averaging lemmas that keep densities in a band when the dichotomy is iterated.

The [`board/`](board) package restates these for `Erdos142.r` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(pinned at `7efc6d1`), in
[`board/Erdos142Board/KelleyMekaBound.lean`](board/Erdos142Board/KelleyMekaBound.lean):

```lean
theorem Erdos142Board.r_three_le_km_9 (N : ℕ) :
    (Erdos142.r 3 N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 9 : ℝ) / 6000))

/-- The `k = 3` case of `Erdos142.erdos_142.variants.lower`, in the board's exact form. -/
theorem Erdos142Board.erdos_142_lower_three :
    (fun N => (Erdos142.r 3 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log)
```

The board statement quantifies over all `k > 1`; only `k = 3` is proved here.

Also proved: `r₃(N) = O(N / log log N)`, `O(N √(log log N / log N))`, `O(N / (log N)²)` and
`o(N / log N)`; `r₃(N) ≤ 9754 N / (log N)^(1/3)` and `≤ 335 N / (log N)^(1/5)`; finite-group forms
of the Bourgain and Kelley–Meka bounds (`bourgain_group`, `kelley_meka_group_9`) for abelian
groups of odd order. The earlier exponents `1/10`, `1/12`, `1/13`, `1/19`, `1/22`, `1/32` and `1/48` are kept. Proof sketches and the source layout are in
[`docs/DETAILS.md`](docs/DETAILS.md).

## Mathlib-ready lemmas

`MathlibReady/` contains the general quadratic-form facts from the cap-set work (Chevalley–Warning for quadratic forms, totally singular subspaces over finite fields, level-set second moment), rewritten in Mathlib style over arbitrary finite fields. It is a separate library that imports only Mathlib and has not been submitted anywhere. See [MathlibReady/README.md](MathlibReady/README.md).

## Build and check

Pinned: Lean `v4.33.1`, Mathlib `0df444a3` (tag `v4.33.1`), formal-conjectures `7efc6d1` (board
only).

```bash
lake exe cache get
lake build                              # core library and Main
lake env lean scripts/AxiomCheck.lean   # axiom audit of every declaration

cd board
lake exe cache get
lake build                              # bridge to formal-conjectures
lake env lean AxiomCheck.lean           # axiom audit of every board declaration
```

## Trust

* Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. Both axiom
  scripts check this with `collectAxioms` and fail otherwise; CI runs them on every push after
  `lake build --wfail`.
* No `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern`. The board files
  use kernel `decide` for a few small finite checks.
* The build is warning-free under Mathlib's standard linter set.

## Prior art (searched 2026-11-28, updated 2026-11-29; not exhaustive)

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
* **plby/lean-proofs** ([plby/lean-proofs](https://github.com/plby/lean-proofs),
  `src/latest/ErdosProblems/Erdos140`, e.g. commit
  [`8822f7dd`](https://github.com/plby/lean-proofs/commit/8822f7ddef30fadbd92e1c6ab4ed897af356af5e),
  2026-09-15) contains a sorry-free-looking Lean 4 proof of the Kelley–Meka bound
  `r₃(N) ≤ N exp(-c (log N)^(1/12))`, written with AI assistance (Codex). It predates this
  repository. Left to Solve merged a port of it on 2026-11-27
  ([open-math-agents#3227](https://github.com/lefttosolve2/open-math-agents/pull/3227),
  [`Erdos3.erdos_3.variants.kelley_meka`](https://lefttosolve.com/p/Erdos3.erdos_3.variants.kelley_meka)).
  We have not audited its axioms ourselves.
* **OpenAI, `openai/math`, family 159** ([repo](https://github.com/openai/math); initial release
  6 Oct 2026 per erdosproblemaday.com, the repo's `history.md` starts at 7 Oct; family 159 is not
  mentioned in `history.md`; checked here at commit
  [`3344da5`](https://github.com/openai/math/commit/3344da59991ed94f9ba711217b29c1d760badfa6)).
  The preprint *Quasipolynomial Bounds for Arithmetic Progressions* (dated 23 Sep 2026, in
  `preprints/`) claims `r_k(N) ≤ C_k N exp(-c_k (log N)^{ε_k})` for every fixed `k ≥ 3`, and with it
  Erdős's reciprocal-sum conjecture. It **claims no improvement of the `k = 3` exponent**: it cites
  Kelley–Meka (`1/12`), Bloom–Sisask (`1/9`) and Raghavan (`1/6 - o(1)`) as the three-term state of
  the art ("no improvement of the three-term exponent is claimed", §1.2). Lean
  (`lean/docs/159.md`): the comparator-checked statement is the reciprocal-sum theorem only, and
  the doc says the paper's quantitative bound is outside that statement. The library also states
  and proves `OAI.Erdos3.QuantitativeDensityTheorem`, a weaker bound
  `r_k(N) ≤ C N exp(-c (log log N)^{1+η})` for all `k ≥ 3`, in its own definitions
  (`Model.lean`, `Results/Conclusions.lean`). That weaker bound already gives
  `r_k(N) = o(N / log N)` for every `k`, the shape of formal-conjectures' `variants.lower`. We have not
  connected it to the formal-conjectures statement and found no one who has (search not
  exhaustive). We read
  the statements and the top-level proof terms but did **not** finish building the library
  (Lean `v4.34.1`; we stopped after 376 modules of its import cone) and have not run
  `#print axioms` on it; the checking claims are OpenAI's.
  [erdosproblemaday.com](https://erdosproblemaday.com/day/142-white-whale) matched this release to
  #142 (its own reading; it notes the release is not on Bloom's 8 Oct list). For `k = 3` none of
  this changes anything here: the exponent formalized here stays Raghavan's `1/6` (up to `log log`),
  and the asymptotic formula for `r₃(N)` stays open.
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
* **Integers.** The Kelley–Meka bound for `rothNumberNat` was formalized in Lean before this
  repository, in plby/lean-proofs (see above). The formalization here is independent, with a
  different route (regular Bohr sets in `ZMod (2N + 1)`, a localised Croot–Sisask lemma and a
  polynomial-width local Chang lemma) and fully explicit constants:
  `kelley_meka_explicit_6` gives `12 N exp(-(log N / log log N)^(1/6)/24000)` for `N ≥ 16`
  (iterated sifting and Bohr-radius control after Raghavan, arXiv:2603.27045);
  `kelley_meka_explicit_7` gives `12 N exp(-(log N)^(1/7)/12000)` (no radius control);
  `kelley_meka_explicit_9` gives `12 N exp(-(log N)^(1/9)/6000)`
  (Bloom–Sisask's exponent `1/9`; `kelley_meka_explicit_12` has Kelley–Meka's `1/12`; constants
  not optimized). In our search of 2026-11-30 we found no Lean formalization of Raghavan's
  argument (plby/lean-proofs has `1/12`; LeanAPAP targets `1/9`); the search was not exhaustive.
  In our search of 2026-11-29 we found no other complete Lean formalization of the `1/9` bound
  for `rothNumberNat`; the search was not exhaustive. LeanAPAP's integer theorem `int` is still `sorry` at the audited commit, and
  LeanGenius states the bounds as axioms.
* **Bourgain and Roth.** The prior-art search found no other Lean formalization of Bourgain's
  bound (`bourgain_explicit`) or of Roth's `N / log log N` bound with explicit constants.
* **Erdős 142.** `erdos_142_lower_three` proves the `k = 3` case of
  `Erdos142.erdos_142.variants.lower` exactly as stated in formal-conjectures (pinned `7efc6d1`).
  For `k ≥ 4` the OpenAI library above contains, in its own definitions, a bound strong enough
  for that variant (not built or audited by us, and not bridged to formal-conjectures).
* Corrections are welcome.

## References

* Z. Kelley and R. Meka, *Strong bounds for 3-progressions*, FOCS 2023.
  [arXiv:2302.05537](https://arxiv.org/abs/2302.05537)
* T. F. Bloom and O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic
  progressions*, 2023.
  [arXiv:2302.07211](https://arxiv.org/abs/2302.07211)
* T. F. Bloom and O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic
  progressions*, 2023. [arXiv:2309.02353](https://arxiv.org/abs/2309.02353)
* K. F. Roth, *On certain sets of integers*, J. London Math. Soc. **28** (1953), 104–109.
  [doi:10.1112/jlms/s1-28.1.104](https://doi.org/10.1112/jlms/s1-28.1.104)
* J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. **9** (1999), no. 5,
  968–984. [doi:10.1007/s000390050105](https://doi.org/10.1007/s000390050105), MR1726234.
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
@article{Bourgain1999,
  author  = {Bourgain, J.},
  title   = {On triples in arithmetic progression},
  journal = {Geometric and Functional Analysis},
  volume  = {9},
  number  = {5},
  pages   = {968--984},
  year    = {1999},
  doi     = {10.1007/s000390050105}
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

Apache-2.0. See [`LICENSE`](LICENSE).
