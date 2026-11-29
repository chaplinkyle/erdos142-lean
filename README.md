# erdos142-lean

Lean 4 + Mathlib proofs, with no `sorry` and no custom axioms, of

* a **Kelley–Meka-type bound** `r₃(N) ≤ 12 N exp(-(log N)^(1/48)/6000)` for Roth numbers
  (hence `r₃(N) = o(N / log N)`), via a localised almost-periodicity density increment on Bohr
  sets,
* **Bourgain's bound** (1999) `r₃(N) = O(N √(log log N / log N))` for Roth numbers, with explicit
  constants, via a Bohr-set density increment,
* **Meshulam's theorem** for `𝔽₃`-vector spaces (cap sets have size `O(3ⁿ/n)`), by an elementary
  density-increment argument (LeanAPAP already has a much stronger finite-field bound; see
  *Prior art*), and
* **Roth's theorem** with Roth's original bound `r₃(N) = O(N / log log N)`, with explicit
  constants, by Roth's argument on progressions,

together with a bridge to the statement of
[Erdős problem 142](https://www.erdosproblems.com/142) in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

## Headline theorems

All are stated in [`Main.lean`](Main.lean) using only standard Mathlib notions (`Finset`, `ZMod`,
`Module.finrank`, `ThreeAPFree`, `rothNumberNat`, `Real.log`). No project definition appears in
any statement.

```lean
/-- Bourgain's bound. -/
theorem Erdos142Lean.bourgain_explicit (N : ℕ) (hN : 1024 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 556092 * N * √(Real.log (Real.log N) / Real.log N)

/-- Meshulam's theorem. A 3AP-free set (cap set) in a finite `ZMod 3`-vector space `V`
satisfies `|A| · (dim V + 1) ≤ 3 ^ (dim V + 1)`. -/
theorem Erdos142Lean.meshulam_capset (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Finite V]
    (A : Finset V) (hA : ThreeAPFree (A : Set V)) :
    A.card * (finrank (ZMod 3) V + 1) ≤ 3 ^ (finrank (ZMod 3) V + 1)

/-- Roth's theorem with the classical bound. -/
theorem Erdos142Lean.roth_explicit (N : ℕ) :
    (rothNumberNat N : ℝ) * Real.log (Real.log N) ≤ 1100 * N

/-- A Kelley–Meka-type bound (exponent 1/48, not optimised). -/
theorem Erdos142Lean.kelley_meka_explicit (N : ℕ) :
    (rothNumberNat N : ℝ) ≤ 12 * N * Real.exp (-(Real.log N ^ (1 / 48 : ℝ) / 6000))
```

`Main.lean` also contains:

* `meshulam_capset_pi`: `(A.card : ℝ) ≤ 3 * 3 ^ n / (n + 1)` for `A ⊆ Fin n → ZMod 3`;
* `rothNumberNat_isBigO`: `rothNumberNat N = O(N / log log N)`;
* `rothNumberNat_isBigO_bourgain`: `rothNumberNat N = O(N √(log log N / log N))`;
* `rothNumberNat_isLittleO_div_log`: `rothNumberNat N = o(N / log N)`;
* `kelley_meka_group`: in a finite abelian group `G` of odd order, a 3AP-free set of density
  `≥ 2^(-ℓ)` forces `|G| < exp((4096(ℓ + 1))^48)`;
* `bourgain_group`: in a finite abelian group `G` of odd order, a 3AP-free set of density `α`
  satisfies `α² log |G| < 2³⁵ (1 + log (1/α))`;
* sanity checks. `ThreeAPFree` unfolds by `Iff.rfl` to the usual condition, `ZMod 3` is not
  3AP-free, `{0, 1}` is 3AP-free, and in dimension 8 the bound gives `|A| ≤ 2187`.

**Kelley–Meka-type bound.** `Erdos142Lean.KelleyMeka.rothNumberNat_le_km` proves
`r₃(N) ≤ 12 N exp(-(log N)^(1/48)/6000)` for every `N` (exponent `1/48`, not optimised; Kelley–Meka
get `1/12`, Bloom–Sisask `1/9`), with `rothNumberNat_isLittleO_div_log`: `r₃(N) = o(N/log N)`.
See items 38–43 below.

The library also proves the intermediate bounds `Bourgain.rothNumberNat_le_div_cbrt`
(`r₃(N) ≤ 9754 N / (log N)^(1/3)`) and `Bourgain.rothNumberNat_le_div`
(`r₃(N) ≤ 335 N / (log N)^(1/5)`).

The board part (`board/`) restates these for the board's own `Erdos142.r 3`. Its headline is
`Erdos142Board.r_three_isBigO_sqrt`, `Erdos142.r 3 N = O(N √(log log N / log N))`. It also has
`r_three_isBigO_cbrt`, `r_three_isBigO_rpow`, the Roth form `r_three_isBigO`,
`r_three_le_km` (the Kelley–Meka-type bound) and `erdos_142_lower_three`, the `k = 3` case of
`Erdos142.erdos_142.variants.lower` in the board's exact form, `r 3 N = o(N / log N)`
(the board statement quantifies over all `k > 1`; `k ≥ 4` is not proved here), and facts about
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
    Fourier/SpectralPositivity.lean             moments of spectrally nonnegative functions,
                                                autocorrelation, odd-moment unbalancing
    Fourier/MomentComparison.lean               even moments: convolution ≤ autocorrelation;
                                                Hölder step
    Fourier/Chang.lean                          Rudin's inequality (dissociated sets), Chang
    Combinatorics/SamplingHoeffding.lean        Hoeffding's inequality for uniform sampling
  CapSet/Meshulam.lean                          Meshulam's theorem (character-free)
  Roth/Int.lean                                 transfer from [0, n) to ZMod M; Dirichlet
  Roth/Incr.lean                                density increment on progressions
  Roth/Iter.lean                                iteration: r₃(N) log log N ≤ 1100 N
  Bohr/Basic.lean                               Bohr sets: covering, size, doubling, regularity
  Bohr/Bogolyubov.lean                          Bogolyubov: B(Γ, 1/2) ⊆ 2T - 2T, |Γ| ≤ 4/τ²
  Bohr/ChangBogolyubov.lean                     Chang–Bogolyubov: rank ≤ 8 τ⁻¹ log(1/τ)
  Bohr/Invariance.lean                          (μ_T ∗)^k g is L²-invariant under a Chang Bohr set
  Bourgain/Incr.lean                            L²→L∞ increment on a translate of a Bohr set
  Bourgain/Step.lean                            one step of Bourgain's Bohr-set increment
  Bourgain/Iter.lean                            iteration with a fixed density floor
  Bourgain/Doubling.lean                        iteration with a moving floor (≍ 1/α steps)
  Bourgain/Bound.lean                           r₃(N) ≤ 335 N / (log N)^(1/5)
  Bourgain/Sharp.lean                           r₃(N) ≤ 556092 N √(log log N / log N)
  KelleyMeka/Holder.lean                        Kelley–Meka step 1 (large autocorrelation moment)
  KelleyMeka/Unbalancing.lean                   Kelley–Meka step 2 (‖μ_A ∘ μ_A‖_p ≥ 9/8)
  KelleyMeka/Sifting.lean                       Kelley–Meka step 3 (dependent random choice)
  KelleyMeka/Sampling.lean                      sampling a convolution (most samples are good)
  KelleyMeka/AlmostPeriodic.lean                Croot–Sisask almost periodicity, k-fold sums
  KelleyMeka/AlmostPeriodicLp.lean             Croot–Sisask in L^p, closed under k-fold sums
  KelleyMeka/Smoothing.lean                    almost periods ⇒ g ≈ (μ_T ∗)^k g in L^p
  KelleyMeka/BohrAlmostPeriods.lean            a low-rank Bohr set of L² almost periods
  KelleyMeka/BohrIncrement.lean                L² almost periods on B ⇒ A dense on a translate of B
  KelleyMeka/OneStep.lean                      one Kelley–Meka increment step for 3-AP-free sets
  KelleyMeka/OneStepParams.lean                the step with concrete parameters: factor 1 + 1/40
  KelleyMeka/BohrPeriods.lean                   a Bohr set of almost periods (CS + Bogolyubov)
  KelleyMeka/Increment.lean                     density increment on a translate from correlation
  KelleyMeka/LocalizedPeriods.lean              local L^p almost periods, error against |Y|
  KelleyMeka/LocalizedStep.lean                 one relative step in iteration form
  KelleyMeka/Recenter.lean                      recentring at two scales, or an increment
  KelleyMeka/Params.lean                        explicit polylog parameters for the step
  KelleyMeka/FullStep.lean                      the step with those parameters
  KelleyMeka/GroupBound.lean                    iterating it: the Kelley–Meka group bound
  KelleyMeka/Polylog.lean                       `|G| < exp((4096(ℓ+1))^48)`
  KelleyMeka/Roth.lean                          `r₃(N) ≤ 12 N exp(-(log N)^(1/48)/6000)`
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
  package (594 declarations) and fails unless each one depends only on `propext`, `Classical.choice` and
  `Quot.sound`. The CI workflow (`.github/workflows/lean_action_ci.yml`) runs it on every push,
  after a `lake build --wfail`.
* `lake env leanchecker` replays the modules through the Lean kernel.
* The core sources contain no `sorry`, `admit`, `native_decide`, `decide`, `axiom`,
  `implemented_by` or `extern`. The only options set are three scoped `maxHeartbeats` raises
  (`km_increment_step`, `localized_increment_step`, `km_after_recenter`), each with a comment.
  The board files use kernel `decide` (not `native_decide`) for a few small finite checks.
* `board/AxiomCheck.lean` runs the same audit on every board declaration.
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

**Bourgain (`Bohr/`, `Bourgain/`).** This works in `ZMod (2N + 1)` (odd order) with Bohr sets
`B(Γ, ρ) = {x | ∀ γ ∈ Γ, ‖γ x - 1‖ ≤ ρ}` of characters in place of progressions. A 3AP-free set
of relative density `α` in a regular Bohr set either gains density `≳ α²` on a translate of a
smaller Bohr set by halving, or the balanced function has a large Fourier coefficient. That
coefficient gives the same gain on a Bohr set of rank one more (`bourgain_step`). Resetting the
density floor at every step means `≍ 1/α` steps suffice. With the Bohr-set size bounds this gives
`α² log |G| < 2³⁵ (1 + log (1/α))`, hence `r₃(N) ≤ 556092 N √(log log N / log N)`.

**Kelley–Meka (in progress: `ForMathlib/Fourier/SpectralPositivity.lean`,
`ForMathlib/Fourier/MomentComparison.lean`, `KelleyMeka/`).** These are the first steps of the
Kelley–Meka route to `r₃(N) ≤ N exp(-c (log N)^(1/12))`, which would give the board's `k = 3`
target `Erdos142.r 3 N = o(N / log N)`. That bound is **not** proved here. What is proved:

1. spectral positivity: `∑_x (∑_ψ c_ψ ψ x)^k ≥ 0` when every `c_ψ ≥ 0`, so the balanced
   autocorrelation `f ∘ f - (∑ f)²/N` of a real `f` has nonnegative moments;
2. odd-moment unbalancing: `∑ g^k ≥ 0` with `k` odd gives `∑ |g|^k ≤ 2 ∑ max(g, 0)^k`;
3. even moments of the balanced convolution `f ∗ f` are at most those of the balanced
   autocorrelation (`sum_convR_sub_pow_le`);
4. Kelley–Meka step 1: a 3AP-free `A` with `α² N ≥ 2` in a group where doubling is injective has
   `𝔼_x |μ_A ∘ μ_A - 1|^(2m+2) ≥ α / 4^(m+1)` (`sum_balancedAutocorr_pow_ge_of_dense`). The
   integer and board forms are `rothNumberNat_balancedAutocorr` and
   `Erdos142Board.r_three_balancedAutocorr`.
5. Kelley–Meka step 2 (unbalancing), in a weaker form than theirs: the same `A` has
   `𝔼_x (μ_A ∘ μ_A)(x)^p ≥ (9/8)^p` for `p ≍ log²(1/α)` (`sum_normAutocorr_pow_ge`;
   Kelley–Meka get `p ≍ log(1/α)`). Integer and board forms: `rothNumberNat_normAutocorr`,
   `Erdos142Board.r_three_normAutocorr`.
6. Kelley–Meka step 3 (sifting / dependent random choice): with `A_s = ⋂ᵢ (A + sᵢ)`,
   `∑_s |A_s| = N|A|^p` and `∑_s #{(a,b) ∈ A_s² | b - a ∈ T} = N ∑_{x∈T} (1_A ∘ 1_A)(x)^p`
   (`sum_card_siftSet`, `sum_pairs_siftSet`). The averaging lemma `exists_sifted` then gives,
   for 3AP-free `A` (`exists_sifted_of_threeAPFree`), a set `A'` with `|A'| > N (9α/8)^p / 4`
   and at most a `4 (17/18)^p` share of its difference pairs in the non-popular set
   `{μ_A ∘ μ_A ≤ 17/16}`. Integer and board forms: `rothNumberNat_sifted`,
   `Erdos142Board.r_three_sifted`.
7. Croot–Sisask almost periodicity (`croot_sisask`), in the `L^∞`-off-a-small-set form. It uses
   a counting proof of Hoeffding's inequality for uniform sampling
   (`Sampling.card_abs_sum_ge_le`). For `0 ≤ f ≤ 1` there is `T` with
   `|T| ≥ |A|^(n+1) / (2 |A - A|^n)` such that every `t ∈ T` moves `μ_A ∗ f` by `< 2ε` off
   `2ηN` points, once `4 exp(-(n+1)ε²/2) ≤ η`. Almost periods add (`IsAlmostPeriod.add`), so
   all of `k • T` consists of almost periods (`croot_sisask_nsmul`).
8. Bogolyubov's lemma (`Bohr.bogolyubov`): `B(Γ, 1/2) ⊆ (T - T) - (T - T)` with
   `|Γ| |T|² ≤ 4N²`. Combined with 7, a whole Bohr set consists of `(8ε, 8ηN)`-almost periods of
   `μ_A ∗ f` (`exists_bohr_almostPeriods`). Its rank bound `4N²/|T|²` is much weaker than what
   Kelley–Meka need.
9. The increment step (`exists_dense_translate`): if the normalised autocorrelation
   `N/|A|² · (1_A ∘ 1_A)` has mean `≥ 1 + ε` on a set `B`, then some translate `y + B` with
   `y ∈ A` meets `A` with relative density `≥ (1 + ε) |A|/N`. Variant
   `exists_dense_translate_of_levelSet`: if a `(1 - δ)` fraction of `B` lies in the level set
   `{N/|A|² · (1_A ∘ 1_A) ≥ c}`, the relative density is `≥ c (1 - δ) |A|/N`.
10. Rudin's inequality and Chang's lemma (`ForMathlib/Fourier/Chang.lean`). For a dissociated
   set `Λ` of characters (no nontrivial `{0, ±1}`-combination is trivial), the Riesz product
   identity `∑ₓ ∏_{γ ∈ Λ} (a + u_γ γ(x) + v_γ γ(-x)) = N a^|Λ|` (`sum_prod_riesz`) gives
   Rudin's inequality `∑ₓ exp (t ∑_γ Re (c_γ γ(x))) ≤ N exp (t² |Λ| / 2)` for unit `c_γ`
   (`sum_exp_le_of_dissociated`). Chang's lemma (`Fourier.chang`): any set `Γ` of characters
   with `‖∑_{x ∈ A} γ(x)‖ ≥ δ |A|` is spanned by `{0, ±1}`-combinations of a dissociated
   `Λ ⊆ Γ` with `δ² |Λ| ≤ 2 log (N / |A|)`.
11. Chang–Bogolyubov (`Bohr.chang_bogolyubov`): `(T - T) - (T - T)` contains
   `B(Λ, 1/(2(|Λ|+1)))` with `|T| |Λ| ≤ 8 N log (N / |T|)`, i.e. rank `≤ 8 τ⁻¹ log (1/τ)`
   in place of Bogolyubov's `4 τ⁻²`. At a constant level, `Bohr.chang_bohr` gives
   `B(Λ, ρ/(|Λ|+1)) ⊆ B(Spec_δ(A), ρ)` with `|Λ| ≤ 2 δ⁻² log (N/|A|)`, and
   `Bohr.sum_norm_sub_translate_le` shows that `y ∈ B(Γ, ρ)` moves any `h` in `L²` by at most
   `ρ ‖h‖₂` plus the Fourier mass of `h` off `Γ`.
13. Bohr invariance (`Bohr.bohr_invariance`): for nonempty `T`, `ε > 0` and `k`, there is `Λ`
   with `ε² |Λ| ≤ 2 log (N/|T|)` such that every `y ∈ B(Λ, ρ/(|Λ|+1))` moves the `k`-fold
   average `h = (μ_T ∗)^k g` by `∑ₓ ‖h x - h(x - y)‖² ≤ (ρ² + 4 ε^(2k)) ∑ₓ ‖g x‖²`. This is
   the `L²` form of the Bloom–Sisask step from almost periods to a Bohr set: if `T` has density
   `exp(-polylog(1/α))`, the rank is polylogarithmic for constant `ε`.
14. Smoothing (`croot_sisask_smoothing`): under the hypotheses of item 12 there is `T` with
   `|A|^(n+1) ≤ 2 |A - A|^n |T|` and `‖μ_A ∗ f - (μ_T ∗)^k (μ_A ∗ f)‖_p ≤ k (3N)^(1/p) 2ε` for
   every `k` (Jensen: `sum_sub_avgTR_le`; averaging is an `L^p` contraction; Minkowski).
15. A low-rank Bohr set of `L²` almost periods (`bohr_almostPeriods_L2`), combining 13 and 14
   with `p = 2`: there are `T` with `|A|^(n+1) ≤ 2 |A - A|^n |T|` and `Λ` with
   `ε'² |Λ| ≤ 2 log (N/|T|)` such that every `y ∈ B(Λ, ρ/(|Λ|+1))` has
   `‖μ_A ∗ f - μ_A ∗ f(· - y)‖₂ ≤ 4kε√(3N) + √((ρ² + 4ε'^(2k)) N)`. The rank is
   `≤ 2 ε'⁻² (log(2/α) + n log K)` with `K = |A - A|/|A|`, in place of item 8's `4 τ⁻²`.
16. Dense translate (`exists_dense_bohr_translate`): if `g ≥ 0` and every `y ∈ B` has
   `∑ₓ (g x - g(x - y))² ≤ η²`, then some `z` has
   `∑_{x ∈ A} g x - η √|A| ≤ (∑ₓ g x) · |A ∩ (z + B)| / |B|`. With `B` the Bohr set of item 15
   this is the shape of the Kelley–Meka density increment on a Bohr translate; the combination
   is `exists_dense_lowRank_bohr_translate` (a translate of `B(Λ, ρ/(|Λ|+1))` with
   `ε'² |Λ| ≤ 2 log (N/|T|)` on which `C` is dense, provided `∑_C μ_A ∗ f` beats the error).
17. `L^p` versions for `p ≥ 2` (`bohr_almostPeriods_Lp`, `exists_dense_bohr_translate_Lp`,
   `exists_dense_lowRank_bohr_translate_Lp`): the Bohr set of item 15 consists of `L^p` almost
   periods, `‖μ_A ∗ f - μ_A ∗ f(· - y)‖_p ≤ 4kε(3N)^(1/p) + ((ρ² + 4ε'^(2k))N)^(1/p)` (the `L²`
   invariance is upgraded using `|h| ≤ 1`), and Hölder replaces Cauchy–Schwarz in item 16, with
   error `E |C|^(1 - 1/p)`.
18. **One Kelley–Meka increment step** (`km_increment_step`, `KelleyMeka/OneStep.lean`). For
   `G` with `x ↦ 2x` injective and `A ⊆ G` 3-AP-free of density `α`, under the parameter
   hypotheses of items 2–3 (`m`, `p`) and 15 (`n, ε, q, ε', ρ, k`): there are characters `Λ` with
   `ε'² |Λ| ≤ 2 (log 2 + (n+1) log (4 (8/(9α))^p))` and a translate `w - B` of
   `B = B(Λ, ρ/(|Λ|+1))` with
   `|A ∩ (w - B)| ≥ (17/16) (1 - 4(17/18)^p - Err) α |B|`, where
   `Err = (4kε 3^(1/q) + (ρ² + 4ε'^(2k))^(1/q)) (4 (8/(9α))^p)^(1/q)`.
   The chain is: sifting (item 3) gives `A_s` with `⟨μ_{A_s} ∗ 1_S, μ_{A_s}⟩ ≥ 1 - 4(17/18)^p`
   for the level set `S = {N/|A|² · 1_A ∘ 1_A > 17/16}` (`sum_avgConv_ge_of_pairs`); item 17
   gives a Bohr set of `L^q` almost periods of `μ_{A_s} ∗ 1_S`; Hölder with exponent `q`
   (`exists_levelSet_dense_translate`) makes `S` dense on a translate of `-B`, losing only
   `(N/|A_s|)^(1/q) ≤ (4 (8/(9α))^p)^(1/q)`, which is `O(1)` once `q ≳ p log(1/α)`; item 9's
   level-set variant then gives the increment. No weighted Croot–Sisask is needed.
19. **The parameters close** (`km_increment_step_clean`). With `ε = 1/(1600k)`, `ε' = 1/2`,
   `ρ = exp(-8q)`, and assuming `4(17/18)^p ≤ 1/100`, `q ≥ 2`, `k ≥ 8q + 1`,
   `R = 4(8/(9α))^p ≤ exp q` and the sample condition on `n`: `A` has density
   `≥ (1 + 1/40) α` on a translate of `B(Λ, exp(-8q)/(|Λ|+1))` with
   `|Λ| ≤ 8 (log 2 + (n+1) log R)` (`km_err_le` does the numerics). Taking `m ≍ log(2/α)`,
   `p ≍ log²(2/α)`, `q ≍ log³(2/α)`, `k ≍ q`, `n ≍ q³ log q` gives rank `polylog(1/α)` and radius
   `exp(-polylog(1/α))`. Integer and board forms: `rothNumberNat_increment` (an extremal
   3-AP-free set in `ZMod (2N+1)`) and `Erdos142Board.r_three_increment`, stated with
   `Erdos142.r 3 N`.
12. Croot–Sisask in `L^p` (`croot_sisask_Lp`, `croot_sisask_Lp_nsmul`): for real `p ≥ 1` and
   `4 exp(-(n+1)ε²/2) ≤ (2ε)^p` there is `T` with `|A|^(n+1) ≤ 2 |A - A|^n |T|` such that
   every `t ∈ k • T` has `‖μ_A ∗ f - μ_A ∗ f(· - t)‖_p ≤ k (3N)^(1/p) 2ε`. It follows from
   item 7 (bad points cost at most `1` each) and Minkowski (`IsLpAlmostPeriod.add`). The
   sample count `n ≈ 2ε⁻²(p log(1/(2ε)) + log 4)` has an extra `log(1/ε)` over the sharp form.

20. **Local Croot–Sisask** (`KelleyMeka/RelativeAlmostPeriodic.lean`), the first piece of the
   Bohr-relative iteration. For nonempty `A`, `S`, `Y`, `0 ≤ f ≤ 1` and
   `4 exp(-(n+1)ε²/2) ≤ (2ε)^p`, `p ≥ 1`, there is `X ⊆ S` with
   `|A|^(n+1) |S| ≤ 2 |A + S|^(n+1) |X|` such that every `t ∈ k • (X - X)` satisfies
   `(∑_{z ∈ Z} |μ_A ∗ f (z) - μ_A ∗ f (z - t)|^p)^(1/p) ≤ k (3|Y|)^(1/p) 2ε` on every region `Z`
   whose `j • (S - S)`-translates (`j ≤ k`) stay in `Y` (`croot_sisask_rel_Lp_nsmul`). The
   exceptional set is measured inside `Y` and the size of `X` depends only on the relative
   doubling `|A + S|/|A|`, not on `|G|`, so inside Bohr sets nothing depends on the rank.

21. **Local Rudin and local Chang** (`Bohr/LocalChang.lean`). Call `Λ` `(S, η)`-dissociated if
   every nontrivial `{0, ±1}`-combination `χ` of `Λ` has `‖∑_{x ∈ S} χ(x)‖ ≤ η|S|`. Then
   `∑_{x ∈ S} exp (t ∑_γ Re (c_γ γ(x))) ≤ |S| (exp (t²|Λ|/2) + η exp (t|Λ|))` for `t ≥ 0`
   (`sum_exp_le_of_locDissociated`), and for `X ⊆ S` the `δ`-large spectrum of `X` is spanned,
   up to characters with `S`-sum `> η|S|`, by an `(S, η)`-dissociated `Λ` with `|Λ| < M` as soon
   as `2 log (2|S|/|X|) < δ² M` and `η exp (δM) ≤ 1` (`local_chang`). With
   `S = B(Γ₀, ρ)` and `|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|` this gives
   `B(Γ₀ ∪ Λ, min s r) ⊆ B(Spec_δ(X), 2κ/η + |Λ| r)` (`local_chang_bohr_subset`): the rank grows
   by `O(δ⁻² log (|S|/|X|))`, independent of the rank of `S` and of `|G|`.

22. **Local Bohr invariance** (`Bohr.local_bohr_invariance`): for `X ⊆ S = B(Γ₀, ρ)` with
   `|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|`, a translate `T = X + u` and `h = (μ_T ∗)^k g`, every
   `y ∈ B(Γ₀ ∪ Λ, min s r)` has
   `∑ₓ ‖h x - h(x - y)‖² ≤ ((2κ/η + |Λ| r)² + 4 ε^(2k)) ∑ₓ ‖g x‖²`, with `|Λ| < M` under the
   hypotheses of item 21 (`δ = ε`). This is item 13 inside a Bohr set, with rank growth
   `O(ε⁻² log (|S|/|X|))`.

23. **Local smoothing** (`KelleyMeka/LocalSmoothing.lean`). `(μ_T ∗)^k g = ∑_τ w_k(τ) g(· - τ)`
   with `w_k` a probability weight on `k • T` (`avgTR_iterate_eq_sum`, `wIter_support`), so by
   Jensen `∑_{z ∈ Z} |g - (μ_T ∗)^k g|^p ≤ max_{τ ∈ k • T} ∑_{z ∈ Z} |g z - g(z - τ)|^p` on any
   region `Z` (`sum_region_sub_iterate_le`). With item 20 (`local_croot_sisask_smoothing`):
   `μ_A ∗ f` is within `k (3|Y|)^(1/p) 2ε` in `L^p(Z)` of its `k`-fold average over a translate
   of `X ⊆ S`, `|X| ≥ |S|/(2 (|A + S|/|A|)^(n+1))`.

24. **Local Bohr almost periods** (`KelleyMeka.local_bohr_almostPeriods_Lp`), items 22 + 23
   combined. For `S = B(Γ₀, ρ)` with `|B(Γ₀, ρ + s)| ≤ (1 + κ)|S|`, `0 ≤ f ≤ 1`,
   `K = |A + S|/|A|`, `2 log (4K^(n+1)) < ε'² M` and `η e^(ε' M) ≤ 1`, there is `Λ`, `|Λ| < M`,
   such that every `y ∈ B(Γ₀ ∪ Λ, min s r)` satisfies, on every region `Z` with
   `Z - y - j•(S - S), Z - j•(S - S) ⊆ Y` (`j ≤ k`),
   `‖μ_A ∗ f - μ_A ∗ f(· - y)‖_{L^p(Z)} ≤ 4kε(3|Y|)^(1/p) + (((2κ/η + |Λ|r)² + 4ε'^(2k))‖f‖₁)^(1/p)`.
   The rank grows by `< M ≈ 2ε'⁻²(n+1) log 4K`, independent of `|Γ₀|` and `|G|`.

25. **Local increment pieces** (`KelleyMeka/LocalStep.lean`). Hölder and the dense-translate
   step on a region `Z ⊇ A₂` (`sum_sub_avgTR_le_holder_local`,
   `exists_levelSet_dense_translate_local`); the level-set increment with any normaliser
   `D > 0` in place of `N` (`exists_dense_translate_of_levelSet_rel`, e.g. `D = |B|` for
   `A ⊆ B`); and the assembled almost-periodicity half of a relative step
   (`local_dense_translate_of_correlation`): if `∑_{x ∈ A₂} μ_{A₁} ∗ 1_S ≥ (1 - δ)|A₂|`, then
   some translate of `B* = B(Γ₀ ∪ Λ, min s r)`, `|Λ| < M`, has a `1 - δ - E|A₂|^(-1/q)`
   fraction in `S`, with `E = 4kε(3|Y|)^(1/q) + (((2κ/η + |Λ|r)² + 4ε'^(2k))|S|)^(1/q)`.

26. **Iteration skeleton** (`KelleyMeka/Iteration.lean`). An abstract multiplicative
   density iteration with an arbitrary invariant `Inv k x` (`density_iteration`): if every good
   state has a successor of density `≥ (1 + c)` times larger and densities are `≤ 1`, some state
   reached after `k` steps is not good and `(1 + c)^k α ≤ 1`, so `k ≤ log(1/α)/log(1 + c)`
   (`steps_le_of_pow_mul_le_one`); with the Kelley–Meka factor `1 + 1/40`, `k ≤ 41 log(1/α)`
   (`steps_le_41_log`). After `k` steps of rank growth `R` and radius loss `λ`, the Bohr set has
   size `≥ (ρ₀λ^k/11)^(2(d₀ + kR)) N` (`card_bohr_ge_of_budget`).

27. **Weighted positivity and unbalancing** (`KelleyMeka/WeightedUnbalancing.lean`). For all
   real `f, g` and every `k`, `∑ₓ (g ∘ g)(x)(f ∘ f)(x)^k = ∑_{d ∈ G^k} (∑_z g(z) ∏ᵢ f(z + dᵢ))² ≥ 0`
   (`sum_autocorrR_mul_pow_eq`, `sum_autocorrR_mul_pow_nonneg`), proved in physical space; and
   unbalancing against any nonnegative weight (`unbalance_weighted`). These are the relative
   (`μ_{B'} ∘ μ_{B'}`-weighted) forms of the spectral positivity and unbalancing steps.

28. **Hölder lifting against a positive-definite weight** (`KelleyMeka/HolderLifting.lean`).
   For all real `λ, F` and every `k`,
   `|∑_c (λ ∘ λ)(c)(F ∗ F)(c)^k| ≤ ∑_x (λ ∘ λ)(x)(F ∘ F)(x)^k`
   (`abs_sum_autocorrR_mul_convR_pow_le`): Cauchy–Schwarz on `G^k`, proved in physical space
   with no loss. This is the weighted form of the Fourier comparison `∑|f ∗ f|^(2m) ≤ ∑|f ∘ f|^(2m)`.
   With Hölder on a set `C` where `λ ∘ λ ≥ τ` (`relative_holder_lift`):
   `τ|∑_{c ∈ C}(F ∗ F)(c)|^(2m+2) ≤ |C|^(2m+1) ∑_x (λ ∘ λ)(x)(F ∘ F)(x)^(2m+2)`.

29. **Relative sifting** (`KelleyMeka/RelativeSifting.lean`). For `A_s^X = X ∩ ⋂ᵢ(A + sᵢ)`:
   `∑_s |A_s^X| = |X||A|^p` and
   `∑_s #{(a,b) ∈ (A_s^X)² : b - a ∈ T} = ∑_{x ∈ T}(1_X ∘ 1_X)(x)(1_A ∘ 1_A)(x)^p`, so relative
   sifting measures exactly the `1_X ∘ 1_X`-weighted moments of items 27–28. Dependent random
   choice inside `X` (`exists_relSift`): if `T` carries at most an `η` share of
   `Q = ∑ₓ(1_X ∘ 1_X)(x)(1_A ∘ 1_A)(x)^p`, some `A_s^X ⊆ X` has `|A_s^X| > Q/(4|A|^p|X|)` and
   fewer than `4η|A_s^X|²` pairs with difference in `T`.

30. **Kelley–Meka step 1 relative to a Bohr set** (`KelleyMeka/RelativeHolder.lean`). For a
   3-AP-free `A ⊆ B = B(Γ, ρ)`, `α = |A|/|B|`, `A' ⊆ A ∩ B(Γ, σ)`, `F = 1_A - α1_B`,
   `B' = B(Γ, σ')`, with `|B(Γ, ρ + 2σ)| ≤ (1 + κ)|B|` and `|B(Γ, σ' + 2σ)| ≤ (1 + κ')|B'|`:
   `(1 - κ')|B'|(|A'|(α|A| - 1 - 2ακ|B|))^(2m+2) ≤ |A'|^(2m+1) ∑ₓ(1_{B'} ∘ 1_{B'})(x)(F ∘ F)(x)^(2m+2)`
   (`relative_threeAP_holder`: trivial-3-AP count on `2·A'`, regularity estimates, item 28).
   Normalised (`relative_balancedAutocorr_pow_ge`): if `κ ≤ α/8`, `κ' ≤ 1/2`, `α|A| ≥ 4`, then
   `∑ₓ ν(x) f(x)^(2m+2) ≥ |B'||A'|/2^(2m+3)` for `ν = 1_{B'} ∘ 1_{B'}`, `f = (|B|/|A|²)(F ∘ F)`,
   i.e. `‖f‖_{L^(2m+2)(μ_{B'} ∘ μ_{B'})} ≥ 1/8` once `2m + 2 ≥ log₂(|B'|/|A'|)`.

31. **Kelley–Meka step 2 relative to a weight** (`KelleyMeka/RelativeUnbalancing.lean`).
   Weighted monotonicity of moments (`weighted_mean_pow_le`), and `relative_unbalancing`: for
   `ν = λ ∘ λ` and `f = c(F ∘ F)` with `-1 ≤ f ≤ L`, `∑ν|f|^K ≥ (∑ν)ε^K` gives
   `∑ν(1 + f)^p ≥ (∑ν)(1 + ε/2)^p` for odd `k ≥ K` with `(3/4)^k ≤ 1/4` and
   `4L^k(1 + ε/2)^p ≤ ε^k(1 + 3ε/4)^p`. This links item 30 (input) to item 29 (output).

32. **Two-scale Hölder lifting** (`KelleyMeka/TwoScaleLifting.lean`).
   `sq_sum_cross_mul_convR_pow_le`: `(∑_c (l₂ ⋆ l₁)(c)(F ∗ F)(c)^k)² ≤ W₁W₂`, where
   `W_i = ∑(l_i ∘ l_i)(F ∘ F)^k`. `relative_threeAP_holder₂`: if `D₂ + 2·A' ⊆ D₁`, the 3-AP
   deficit of `A` gives `(|D₂|(|A'|E)^K)² ≤ (|A'|^(K-1))²W₁W₂`. `relative_balancedAutocorr_pow_ge₂`:
   with `κ ≤ α/8` and `α|A| ≥ 4`, one of the normalised moments is `≥ |D₁||A'|/2^K` (for `D₁`)
   or `≥ |D₂|²|A'|/(|D₁|2^K)` (for `D₂`). The loss is `|A'|/|D₁|`, not exponential in the rank.

33. **Halved Bohr sets and relative step 1 at two scales** (`KelleyMeka/HalvedBohr.lean`).
   For odd order, `halveChars Γ = {γ ∘ (x ↦ x/2)}` satisfies `2·B(Γ, σ) = B(Γ^{1/2}, σ)`
   (`image_add_self_bohr`) and `|B(Γ^{1/2}, σ)| = |B(Γ, σ)|` (`card_bohr_halve`), with rank
   `≤ |Γ|`. `relative_step1_halved`: for a 3-AP-free `A ⊆ B(Γ, ρ)` (regularity, `κ ≤ α/8`,
   `α|A| ≥ 4`) and `B(Γ, ρ₂)` regular to scale `σ` with constant `κ₂`, some
   `D = B(Γ^{1/2}, ρ')` with `ρ' ∈ {ρ₂, ρ₂ + σ}` has `∑(1_D ∘ 1_D) f^K ≥ |D||A'|/((1 + κ₂)2^K)`.

34. **Kelley–Meka step 2 relative to a regular Bohr set** (`KelleyMeka/RelativeStep2.lean`).
   `relative_unbalance_sift`: for `A ⊆ B = B(Γ, ρ)`, `B` regular to scale `τ` with
   `2κ/α ≤ ε/8`, and a weight `ν = l ∘ l` supported in `B(Γ, τ)`, a moment bound
   `∑ν|c(F ∘ F)|^K ≥ (∑ν)ε^K` (from item 33) gives `∑ν Z^p ≥ (∑ν)((1 + ε/4)^p - (1 + ε/8)^p)`
   for `Z = c(1_A ∘ 1_A)`, and `∑ν 1_T(1_A ∘ 1_A)^p ≤ ηₛ∑ν(1_A ∘ 1_A)^p` for `T = {Z ≤ 1 + ε/8}`,
   which is the hypothesis of relative sifting (item 29). Also `bohr_halve_subset`
   (`B(Γ^{1/2}, r) ⊆ B(Γ, 2r)`) and `autocorrR_indR_ne_zero_mem` (support of `1_D ∘ 1_D`).

35. **Kelley–Meka steps 1–3 relative to a Bohr set** (`KelleyMeka/RelativeSiftStep.lean`).
   `relative_sift_step`: for a 3-AP-free `A ⊆ B(Γ, ρ)` with `B(Γ, ρ)` regular to scale
   `4(σ' + σ)` and `A' ⊆ A ∩ B(Γ, σ)`, if `ε^K ≤ (|A'|/|B(Γ, σ' + σ)|)/2^K` (plus the
   unbalancing and sifting parameter conditions), there are `D = B(Γ^{1/2}, ρ')` with
   `ρ' ∈ {σ', σ' + σ}` and `s` such that `A_s^D ⊆ D` has
   `|A_s^D| > |D| α^p((1 + ε/4)^p - (1 + ε/8)^p)/4` and fewer than `4ηₛ|A_s^D|²` pairs with
   difference in `{c(1_A ∘ 1_A) ≤ 1 + ε/8}`. This chains items 32–34 with item 29.

36. **Kelley–Meka step 4 relative to a Bohr set** (`KelleyMeka/RelativeStep4.lean`).
   `sum_avgConv_compl_ge`: fewer than `4η|A₁|²` pairs of `A₁` with difference in `T` give
   `∑_{A₁} μ_{A₁} ∗ 1_{Tᶜ} ≥ (1 - 4η)|A₁|`. `relative_dense_translate_of_sift`: for such an
   `A₁ ⊆ Z` with `T = {D₀/|A|²(1_A ∘ 1_A) ≤ θ}`, local almost periodicity (items 24–25) gives `Λ`,
   `|Λ| < M`, and `y ∈ A`, `w` with `|A ∩ (y + (w - B*))| ≥ θ(1 - 4η - E|A₁|^(-1/q))(|A|/D₀)|B*|`
   for `B* = B(Γ₀ ∪ Λ, min s r)`; the cost `E` sees only `|Tᶜ ∩ W|` for any `W ⊇ A₁ - A₁`
   (`sum_avgConv_compl_inter_ge`). Also `nsmul_sub_bohr_subset`:
   `j•(B(Γ, ρ) - B(Γ, ρ)) ⊆ B(Γ, 2jρ)`.

37. **One full Kelley–Meka step relative to a Bohr set** (`KelleyMeka/RelativeIncrement.lean`).
   `relative_increment_step` chains items 35 and 36: for a 3-AP-free `A ⊆ B(Γ, ρ)` of density
   `α`, `B(Γ, ρ)` regular to scale `4(σ' + σ)` and `A' ⊆ A ∩ B(Γ, σ)`, under explicit numeric
   parameter conditions, there are a sifted `A₁ ⊆ D = B(Γ^{1/2}, ρ')` (`ρ' ∈ {σ', σ' + σ}`)
   with `|A₁| > |D|α^p((1 + ε/4)^p - (1 + ε/8)^p)/4`, `Λ` with `|Λ| < M`, and `y ∈ A`, `w` with
   `|A ∩ (y + (w - B*))| ≥ (1 + ε/8)(1 - 4ηₛ - E)α|B*|` for `B* = B(Γ^{1/2} ∪ Λ, min t r)`. Every
   region in `E` and in the rank bound `M` is a Bohr set in `Γ^{1/2}`, not `G`. Choosing the
   parameters (so that `E ≤ ε/64` with `M = O_ε(log^{O(1)}(1/α))`) and running item 26 is
   not yet formalised.

38. **Localised error term** (`KelleyMeka/LocalizedPeriods.lean`, `KelleyMeka/LocalizedStep.lean`).
   In item 37 the invariance cost is `|Tᶜ ∩ W|` with `W ⊇ A₁ - A₁` of radius `2ρ'`, and
   `|W|/|A₁|` can be as large as `81^rank/α^p`; absorbing it would force rank-sized parameters
   and multiplicative rank growth. Since `(μ_T ∗)^k (μ_{A₁} ∗ f)` on a region `Z` only sees
   `μ_{A₁} ∗ f` on `Z - k•T`, the function can be cut off to a translate of the smoothing region
   `Y` first (`avgTR_iterate_congr`), giving the error with `|Y|` in place of `‖f‖₁`
   (`local_bohr_almostPeriods_Lp_loc`, `local_dense_translate_of_correlation_loc`,
   `relative_dense_translate_of_sift_loc`). `localized_increment_step` is the resulting step in
   iteration form: if both candidate scales satisfy `|B(Γ, ρ' + t + 2kρ₀)| ≤ 2|B(Γ, ρ')|`, then
   there are `Γ'` with `|Γ'| ≤ |Γ| + M` and a 3-AP-free `A₂ ⊆ B(Γ', min t r)` (a reflected
   translate of part of `A`) with density `≥ (1 + ε/8)(1 - 4ηₛ - E)α`, where, for
   `L = α^p((1 + ε/4)^p - (1 + ε/8)^p)`,
   `E = 4kε₁(24/L)^(1/q) + (((2κ₀/η + Mr)² + 4ε'^(2k)) 8/L)^(1/q)` and `2 log(4(8/L)^(n+1)) < ε'²M`.
   Neither `E` nor `M` depends on the rank, so with `q ≍ p log(1/α)` the rank grows additively by
   `polylog(1/α)` per step. The output is stated for every nonempty `B ⊆ B(Γ', min t r)`, so
   the next ambient Bohr set can be taken at a regular radius chosen after `Γ'` is known.

39. **Recentring** (`KelleyMeka/Recenter.lean`). The step needs a dense piece of `A` at a small
   *centred* scale. `recenter_or_increment`: for `A ⊆ B(Γ, ρ)` of density `α`,
   `|B(Γ, ρ + σ)| ≤ (1 + κ)|B(Γ, ρ)|`, `σ₂ ≤ σ` and `(c₀ + κ)/(c₀ + δ) + 2(c₀ + κ) < 1`, either a
   translate of `B(Γ, σ)` or `B(Γ, σ₂)` carries density `≥ (1 + c₀)α` (an increment), or one `x`
   has density `≥ (1 - δ)α` on `x + B(Γ, σ)` and `≥ α/2` on `x + B(Γ, σ₂)` (counting the
   translates where each fails, `card_low_cnt_le`). Shifting by `-x` centres both scales.

40. **Explicit parameters** (`KelleyMeka/Params.lean`). With `2^(-(ℓ+1)) ≤ α`, `ε = 1/4`,
   `ε' = 1/2`, `ηₛ = 1/400`: `m = ℓ`, `k = 2ℓ + 5`, `p = 25((ℓ + 4)k + 2)`, `Q = (ℓ + 1)p + 5`,
   `kk = 5Q + 2`, `ε₁ = 1/(1600kk)`, `n + 1 = 2(1600kk)²(2 + 800kkQ)`, `M = 8(3 + (n + 1)Q)`,
   `η = e^(-M/2)`, `κ₀ = η400^(-Q)/8`, `r = 400^(-Q)/(4M)`. Lemmas `km_hp`, `km_hpar'`,
   `km_hsmall`, `km_hM` check the step's hypotheses, and `km_E` shows the error of item 38 is
   `≤ 1/100`. All are polynomial in `ℓ` (`M = O(ℓ¹⁵)`), as Kelley–Meka needs.

41. **The step with explicit parameters** (`KelleyMeka/FullStep.lean`). `km_core_step`:
   with the parameters of item 40, for `A ⊆ B(Γ, ρ)` of density `α ≥ 2^(-(ℓ+1))`, the step of
   item 38 gives `Γ'` with `|Γ'| ≤ |Γ| + kmM ℓ` and, in every nonempty `B ⊆ B(Γ', min t r)`, a
   3-AP-free set of density `≥ (1 + 1/100)α`. `km_after_recenter` picks the regular radii
   `σ' ≈ σ₂/(8J)`, `ρ₀ ≈ σ'/(16 J kk)` (regular with `κ₀`), `t = ρ₀/(2J₀)` and the next radius
   `ρ' ∈ [min(t, r)/2, min(t, r))`, regular for `Γ'`. `km_full_step` combines this with item 39:
   for regular `B(Γ, ρ)` (constant `2^(-ℓ)/4000`) and 3-AP-free `A ⊆ B(Γ, ρ)` of density
   `α ≥ 2^(-ℓ)` with `|B(Γ, ρ/(4J))| ≥ 16·4^ℓ`, there is a regular `B(Γ', ρ')`,
   `|Γ'| ≤ |Γ| + kmM ℓ`, `λρ ≤ ρ' ≤ ρ`, holding a 3-AP-free set of density `≥ (1 + 1/2000)α`.

42. **The group bound** (`KelleyMeka/GroupBound.lean`). `km_group_bound` iterates
   `km_full_step` with `density_iteration` (item 26): starting from `B(∅, 1) = G`, at most
   `K = 2000(ℓ + 1)` steps are possible, so the rank stays below `D = (K + 1)·kmM ℓ`, and the
   iteration can only stop because the Bohr set got too small. Hence if `|G|` is odd and `G`
   holds a 3-AP-free set of density `≥ 2^(-ℓ)`, then
   `|G| < 16·4^ℓ / ((λ^K/(4J))/11)^(2D)`.

43. **Quasipolynomial form and transfer** (`KelleyMeka/Polylog.lean`, `KelleyMeka/Roth.lean`).
   Every parameter is a power of `T = 4096(ℓ + 1)` or `exp` of one (`kmM ≤ T²²`, `kmD ≤ T²⁴`,
   `λ ≥ e^(-5T²²)`), so `km_card_lt_exp`: `|G| < exp((4096(ℓ + 1))^48)`. On `ZMod (2N + 1)`
   this gives `rothNumberNat_le_km`: `r₃(N) ≤ 12 N exp(-(log N)^(1/48)/6000)` for every `N`,
   hence `r₃(N) = O(N/(log N)²)` and `r₃(N) = o(N/log N)`.

Items 18–19 close one Kelley–Meka step over the whole group: the quantitative gap of the
unnormalised `ℓ^q(G)` norms is absorbed by Hölder with `q ≳ log(N/|A_s|)`, so no relative
(`L^p(μ_{A_s})`) Croot–Sisask is needed for a single step.

Still missing for `o(N / log N)`: the iteration. After one step, `A` is denser on a translate
of a Bohr set `B`, not on a group, so the next step must run relative to `μ_B` with `B` regular
(sifting, Hölder, almost periodicity and Chang all relative to a Bohr set, as in Kelley–Meka and
Bloom–Sisask), and the whole step must be repeated `O(log(1/α))` times (each step multiplies
the density by `1 + 1/40`).
`Bohr/Basic.lean` provides regular radii and `card_bohr_ge`. Passing instead to a long
arithmetic progression inside `B` after each step is far too lossy with polylog rank: it gives
only `α ≳ (log N)^(-1/(C log log log N))`, weaker than what the board already has.

The board file `board/Erdos142Board/Reductions.lean` records what the target needs:
`O(N / (log N)^(1+c))` for any `c > 0` already gives `o(N / log N)`
(`isLittleO_div_log_of_isBigO_rpow`). `variants.lower` at `k` also implies it at every
`2 ≤ k' ≤ k` (`lower_of_le`).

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
5. `Erdos142Lean/Bohr/Basic.lean`: Bohr sets of characters of a finite abelian group, with
   covering, size, doubling and regular-radius lemmas. Mathlib has no Bohr sets yet.
6. `Erdos142Lean/ForMathlib/Fourier/SpectralPositivity.lean` and `MomentComparison.lean`:
   spectral positivity, the autocorrelation and convolution expansions, and the even-moment
   comparison.
7. `Erdos142Lean/ForMathlib/Combinatorics/SamplingHoeffding.lean` (Hoeffding's inequality for
   uniform sampling, by counting) and `Erdos142Lean/Bohr/Bogolyubov.lean` (Bogolyubov's lemma).
8. Meshulam's theorem itself (`CapSet/Meshulam.lean`), as a quantitative companion to Mathlib's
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
* **Integers.** Apart from this repository, we found no complete, sorry-free quantitative upper
  bound for `rothNumberNat` in Lean. Mathlib has only `o(N)`, LeanAPAP's `int` is `sorry`, and LeanGenius and others state the
  bounds as axioms. As far as we can tell, `roth_explicit`
  (`r₃(N) · log log N ≤ 1100 N`) and `bourgain_explicit` (`r₃(N) ≪ N √(log log N / log N)`) are
  the first complete quantitative integer Roth bounds in Lean. They are far weaker than the
  Kelley–Meka and Bloom–Sisask bounds that LeanAPAP targets.
  Corrections are welcome.

## Scope

Meshulam proves `|A| ≤ 2|G|/n` for every finite abelian group `G` of odd order with `n` cyclic
factors. Only the `𝔽₃ⁿ` case is formalized here, with constant `3` and denominator `n + 1`. The
Roth constant `1100` is not optimized.

## References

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

Apache-2.0. See `LICENSE`.
