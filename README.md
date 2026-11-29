# Meshulam's cap-set bound in Lean 4

A complete, `sorry`-free Lean 4 + Mathlib proof of Meshulam's bound for cap sets in `𝔽₃ⁿ`.

```lean
theorem Meshulam.meshulam (n : ℕ) (A : Finset (Fin n → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    #A * (n + 1) ≤ 3 ^ (n + 1)
```

So every 3AP-free subset (cap set) of `(ZMod 3)^n` has `|A| ≤ 3·3ⁿ/(n+1)`.
`ThreeAPFree` is Mathlib's own definition. The project does not redefine it.

Other forms of the result:

| Declaration | Statement |
|---|---|
| `Meshulam.meshulam_finrank d` | `#A * (d+1) ≤ 3^(d+1)` for any finite `ZMod 3`-vector space of `finrank = d` |
| `Meshulam.meshulam_nat_div` | `#A ≤ 3^(n+1) / (n+1)` (natural-number division) |
| `Meshulam.meshulam_real` | `(#A : ℝ) ≤ 3 * 3^n / n` for `n ≥ 1` |
| `Meshulam.Statement.cap_set_bound` | `(A.card : ℝ) ≤ 3 * 3^n / (n+1)` (plain statement, `Meshulam/Statement.lean`) |
| `Meshulam.exists_increment` | the density-increment step (see below) |

## Proof sketch

The proof is Meshulam's density-increment argument, with one change. The Fourier step is done
with **integer identities summed over the dual space** `Module.Dual (ZMod 3) V`, so no complex
characters are needed. For a linear functional `f`, write `a_j = |A ∩ {f = j}|` and `s = |A|`.

1. **Orthogonality** (`three_mul_card_ker`): `3·#{f : f w = 0} = |V*| + 2|V*|·[w = 0]`.
2. **Per-functional identity** (`triple_fiber`): `3·#{(x,y,z) ∈ A³ : f x + f y + f z = 0} = s³ + ∏_j (3a_j − s)`.
3. **Counting 3APs** (`sum_dual_triple`, `cap_triple`): `∑_f ∏_j (3a_j − s) = 2|V|·#{x+y+z = 0}`. For a
   cap set this count is `|A|`, because in characteristic 3, `x+y+z = 0` is the same as `x+z = 2y`.
4. **Parseval** (`sum_dual_pair`): `∑_f ∑_j (3a_j − s)² = 6|V|·s`.
5. **Elementary inequality** (`alg`): if `b₀+b₁+b₂ = 0` and every `b_i ≤ t`, then `−3·b₀b₁b₂ ≤ t·∑b_i²`.
6. **Density increment** (`exists_increment`): some `f ≠ 0` and `j` satisfy
   `|A|² − |V| ≤ (3a_j − |A|)·|V|`. In density terms, `α' ≥ α + α² − 1/|V|` on the affine hyperplane `{f = j}`.
7. **Restricting to a hyperplane** (`exists_cap_in_ker`, `finrank_ker`): translating `A ∩ {f = j}` gives a cap set
   in `ker f`, which has dimension one less.
8. **Induction on dimension** (`meshulam_finrank`, `iter_arith`): this proves `|A|(d+1) ≤ 3^(d+1)`. The cases
   `d ≤ 2` are trivial. For `d ≥ 3`, the increment contradicts the induction hypothesis, using `d(d+1) ≤ 3^d`.

## Build

```bash
lake exe cache get
lake build
./scripts_check.sh   # build + axiom check + leanchecker replay + cheat grep
```

Pinned versions:
- Lean: `leanprover/lean4:v4.33.1` (see `lean-toolchain`)
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474` (tag `v4.33.1`; see `lakefile.toml` and `lake-manifest.json`)

A clean build gives `Build completed successfully (8709 jobs)` with no warnings.

## Verification

- `#print axioms` was run on **every** declaration in `Meshulam/Basic.lean` (25 declarations) and on
  `Meshulam.Statement.cap_set_bound`. The script is `AxiomCheck.lean` and the output is in
  `axioms_output.txt`. Every theorem depends only on `[propext, Classical.choice, Quot.sound]`.
  The definition `cnt` depends only on `[propext, Quot.sound]`.
- `lake env leanchecker Meshulam.Basic Meshulam.Statement` replays these modules through the Lean kernel. Exit code 0.
- The sources contain none of `sorry`, `admit`, `axiom`, `native_decide`, `decide`, `implemented_by`, `extern`,
  `unsafe`, `opaque` or `debug.*` options. The only `set_option` is `linter.unusedSectionVars false`.
- `Meshulam/Statement.lean` has sanity checks:
  - `ThreeAPFree` unfolds by `Iff.rfl` to Mathlib's definition.
  - Bounds for n = 1, 2, 8.
  - `ZMod 3` itself is *not* 3AP-free.
  - `{0, 1}` is 3AP-free.

## Scope and relation to the original paper

R. Meshulam, *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
J. Combin. Theory Ser. A **71** (1995), no. 1, 168–172. doi:[10.1016/0097-3165(95)90024-1](https://doi.org/10.1016/0097-3165(95)90024-1). MR1335785.

Meshulam proves `D(G) ≤ 2|G|/n` for every finite abelian group `G = ℤ_{k₁} ⊕ ⋯ ⊕ ℤ_{kₙ}` of odd order.
This repository formalizes only the **`𝔽₃ⁿ` case** (any finite `ZMod 3`-vector space), with constant 3
and denominator `n+1` instead of 2 and `n`. The proof here is a character-free version of the same
density-increment method. It does not follow the paper line by line.

## Prior art (as of 2026-11-28; not exhaustive)

- **Mathlib** (at the pinned rev): has `ThreeAPFree`, `addRothNumber`, Behrend's construction and finite-abelian
  Fourier analysis. It has no cap-set upper bound.
- **Dahmen–Hölzl–Lewis**, *Formalizing the Solution to the Cap Set Problem* (ITP 2019),
  <https://github.com/lean-forward/cap_set_problem>, <https://lean-forward.github.io/e-g/>, arXiv:1907.01449.
  This formalizes the much stronger **Ellenberg–Gijswijt** bound `|A| ≤ 3·c^n` with `c ≈ 2.7551`, in **Lean 3.4.2**.
  We found no Lean 4 port.
- **APAP** (Dillies, Bloom, Mehta et al.), <https://github.com/YaelDillies/APAP>, Lean 4. This formalizes Kelley–Meka-type
  bounds (Bloom–Sisask exposition). Its finite-field theorem `ff` (`APAP/FiniteField.lean`) states
  `finrank (ZMod q) G ≤ 2^148 · 𝓛(dens A)^9` for 3AP-free `A`, `q ≥ 3` prime. That is asymptotically far stronger than
  Meshulam, but it is a different statement with huge constants. We have not audited whether its transitive
  dependencies are `sorry`-free at HEAD.
- **atlas-lean** (facebookresearch), <https://github.com/facebookresearch/atlas-lean>, Lean 4. Exact cap-set numbers in
  dimensions 3 and 4 (`MathlibExt/Combinatorics/Additive/CapSetDim{Three,Four}.lean`). Dimensions 5 and 6 are listed as
  `theorem_wanted`.
- **leaps-in-bounds**, <https://github.com/daniel-munro/leaps-in-bounds>. Cap-set bound *statements* (`IsCap`,
  `UpperBound`), no Meshulam proof.
- **LeanGenius** Erdős #185 page, <https://leangenius.org/proof/erdos-185>. Takes Meshulam's bound as an **axiom**
  (`meshulam_upper_bound`).
- **google-deepmind/formal-conjectures**. Green's open problem 26 (statements with `sorry`). No Meshulam proof.
- GitHub code search (`meshulam language:Lean`) and web searches of Isabelle AFP, Coq and Zulip found no other
  formal proof of Meshulam's bound.

As far as we can tell, this is the first Lean 4 proof of Meshulam's `O(3ⁿ/n)` bound without `sorry` or axioms.
We would welcome corrections.

## License

Apache-2.0 (same as Mathlib). See `LICENSE`.

## Citation

```bibtex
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
