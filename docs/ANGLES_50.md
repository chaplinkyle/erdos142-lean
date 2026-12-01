# 50 angles toward the next level for r₃(N) (Erdős 142, k = 3)

*Written 2026-11-30. Companion to `docs/ROUTE_TO_1_5.md`, which has the full record of rounds 1–9.*

**Where we stand.** For the integers, this repo proves exponent `1/6` up to `log log`, the shape of
Raghavan (arXiv:2603.27045). It also proves `1/5` in `ZMod 3`-vector spaces. E″ is refuted (Lev's
cap sets). E‴ is proved for anisotropic, deficient, joint and multi-form quadratic graphs. The
linear-form dichotomy is proved. Two pieces are still open: the open half (does deficiency force
density on a level set of a biased quadric?) and a bound on how often localization repeats.

**The "next levels", in order of distance:**
(L1) remove the `log log` factor;
(L2) move the 𝔽₃ⁿ exponent `1/5` to the integers;
(L3) beat `1/6`;
(L4) prove the open half of E‴, or bound localization repeats (either would feed L3);
(L5) lower-bound side (Behrend-type constructions);
(L6) Lean milestones that make the repo stronger and more reusable.

**How to read each entry.**
- **Layman:** a one-sentence plain-language version.
- **First step:** something testable in Python here, or provable in Lean here.
- **Score:** promise from 1 to 5, meaning how likely it is to move a level and how cheap it is to try.
- **Overlap:** *New* means no earlier round attempted it. *Revisit (…)* names the round that touched it.

Citations are to real papers only; a full list is at the bottom. Nothing here is claimed to be first or novel.

---

## A. Removing the `log log` (L1)

**1. Constant radius loss per step.**
- **Layman:** each zoom-in step currently shrinks our "window" by a factor that grows slowly with the problem size; if it shrank by a fixed factor instead, the extra slowly-growing term would vanish.
- **First step:** instantiate `km_card_lt_exp_pow_of_supply` with radius loss `λ` = an absolute constant. Record in Lean the exact bound this would give (`exp(c·log^{1/6} N)` with no `log log`). That turns L1 into a single precise hypothesis.
- **Score:** 4. **Overlap:** Revisit (named in "Concrete next steps" item 3, never attempted).

**2. Loss accounting audit.**
- **Layman:** find the one line of the proof where the extra factor is born.
- **First step:** add a Lean lemma `log_card_le_of_params (D K λ)` that exposes `log|G| ≲ D·K·log(1/λ)`. Then trace which lemma in `Erdos142Lean/KelleyMeka` forces `λ ≥ poly(u)⁻¹`, and write the chain into the doc.
- **Score:** 4. **Overlap:** Revisit (the power table exists; the Lean audit is new).

**3. Smoothed (Gaussian-weighted) Bohr measures.**
- **Layman:** replace hard-edged windows with soft-edged ones, which barely change when you nudge them, so less shrinking is needed.
- **First step:** in Lean, define a weighted Bohr measure `ν_ρ(x) ∝ ∏ exp(−‖θᵢx‖²/ρ²)`. Prove `‖ν_ρ * δ_y − ν_ρ‖₁ ≤ C·‖θy‖/ρ` with an explicit `C`. Then compare against the regular-Bohr-set lemma used now.
- **Score:** 3. **Overlap:** New.

**4. One Bohr set, many dilates.**
- **Layman:** reuse one window at several zoom levels instead of building a fresh, smaller window each step.
- **First step:** a bookkeeping script, `docs/experiments/radius_amortize.py`. It simulates `K ≈ 2000u` steps where step `i` uses dilate `ρ/2^{i/K'}` of a single rank-`D` Bohr set, and tests whether the total `∑ log(1/λᵢ)` can be `O(K)`.
- **Score:** 3. **Overlap:** New.

**5. Bigger jumps per step.**
- **Layman:** if each step multiplied the density by a power of it instead of by a fixed small amount, far fewer steps would be needed, and every per-step loss would matter less.
- **First step:** in 𝔽₃ⁿ, check experimentally whether 3AP-deficient threshold sets ever admit a coset with density `α^{1−ε}` at codimension `poly(L)`. A single example would show the idea is not hopeless.
- **Score:** 2. **Overlap:** New.

**6. Radius-light almost-periodicity (Sanders-style).**
- **Layman:** run the "approximate periodicity" step relative to a big window, so you only need to halve it, not shrink it a lot.
- **First step:** read how Sanders, *On Roth's theorem in progressions* (Annals 2011), runs Croot–Sisask inside Bohr sets. Write down the radius each call consumes, and plug it into idea 2's accounting.
- **Score:** 3. **Overlap:** New.

## B. Beating `1/6` by shrinking `Q` or `M` (L3)

**7. Raghavan's inequality (1) with constant `C`.**
- **Layman:** Raghavan's paper names one inequality that, if true in a strong form, would remove a whole layer of repetition.
- **Background:** Raghavan §1, citing Bloom–Sisask, highlights `⟨μ_A∘μ_A, μ_{A₁}∘μ_{A₁}⟩^{1/2}⟨μ_A∘μ_A, μ_{A₂}∘μ_{A₂}⟩^{1/2} ≤ C⟨μ_A∘μ_A, μ_{A₁}∘μ_{A₂}⟩`. He iterates when it fails, which costs `O(L)` rounds.
- **First step:** in 𝔽₃ⁿ, compute the best `C` for threshold sets and Lev caps with their sifted pairs. Our Route B obstruction kills the strongest form, so find the weakest form (`C = poly(u)`? `C = α^{-ε}`?) that survives the obstruction and still cuts `Q`.
- **Score:** 4. **Overlap:** Revisit (Route B is the strong form; the graded weaker forms are new).

**8. Bloom–Sisask's `5/41` remark, re-run on top of Raghavan.**
- **Layman:** the 2023 authors said a fussier version of their trick gives a better number. Check whether that fussiness stacks on top of the 2026 improvement.
- **First step:** extract the extra parameter from the remark after Lemma 6 in arXiv:2309.02353. Write a symbolic script that optimizes the exponent jointly with Raghavan's iterated sifting under our `KmStepSupply` interface.
- **Score:** 3. **Overlap:** New.

**9. Bateman–Katz spectral structure.**
- **Layman:** the big frequencies of a progression-free set are either "clumped" (then you zoom in cheaply) or "spread" (then you count better). Bateman and Katz used this to improve cap-set bounds.
- **First step:** in 𝔽₃ⁿ (n ≤ 14), compute the additive energy `E(Spec_ρ)` of the large spectrum of `μ_{A₁}∘μ_{A₂}` for threshold sets. Compare with the two Bateman–Katz regimes, and see whether either regime needs fewer than `u⁴` directions.
- **Score:** 4. **Overlap:** New.

**10. Entropic Chang lemma.**
- **Layman:** a cleaner proof of the "how many big frequencies" lemma, via information theory, sometimes loses less.
- **First step:** read Impagliazzo–Moore–Russell (entropic proof of Chang). Check whether its form, relative to a non-uniform measure (our sifted sets), gives the rank `M` with a smaller power of `u` than the `L^p` proof in `Erdos142Lean/Bohr`.
- **Score:** 3. **Overlap:** New.

**11. Croot–Sisask with relative doubling (Lead 1).**
- **Layman:** measure approximate periods relative to a structured reference set instead of the whole group.
- **First step:** the test from Lead 1 in `ROUTE_TO_1_5.md` §"two open leads".
- **Score:** 3. **Overlap:** Revisit (round "two open leads").

**12. Direct spectral/energy step (Lead 2).**
- **Layman:** skip almost-periodicity entirely and take the increment straight from Fourier energy.
- **First step:** the "no cheap spectral increment ⇒ non-Gaussian `g`" check in 𝔽₃ⁿ ("Concrete next steps" item 2).
- **Score:** 3. **Overlap:** Revisit.

**13. Higher-energy almost-periodicity (Croot–Łaba–Sisask).**
- **Layman:** use a stronger averaging norm so that fewer random samples are needed.
- **First step:** replace Hölder against `A₂` by the `L^p` almost-periodicity of Croot–Łaba–Sisask (2013). Recompute the cost `L(α₁)·L(α₂)` in `route_b_frontier.py`.
- **Score:** 2. **Overlap:** Revisit (the rank-growth section shows `u⁴` is capped on threshold sets in the current pipeline).

**14. Balanced two-sided sifting schedule.**
- **Layman:** spread the "thinning" evenly across both helper sets instead of front-loading one.
- **First step:** extend `route_b_frontier_lowtail.py` to schedules where both `A₁` and `A₂` lose density `α^{O(√u)}` per round. Look for a frontier point with `Q ≈ u^{3/2}`.
- **Score:** 2. **Overlap:** Revisit (Routes A and B).

**15. Global multi-scale energy argument.**
- **Layman:** instead of one zoom per step, track an energy across all zoom levels at once, which escapes the barrier for step-by-step methods.
- **First step:** state the sphere-state barrier (`sphere_barrier.py`) as a Lean theorem. That pins down exactly which hypothesis a global argument must break.
- **Score:** 2. **Overlap:** Revisit (barrier documented).

**16. Rényi-entropy sifting.**
- **Layman:** Kelley–Meka's "sifting" is secretly a comparison of distributions. Phrasing it with entropy may avoid paying for high moments.
- **First step:** rewrite Lemma 2.6-type sifting (Raghavan's numbering) with `D_p(μ_{A₁}∘μ_{A₂} ‖ μ_A∘μ_A)` (Rényi divergence of order `p`). Test numerically in 𝔽₃ⁿ whether moment `p ≈ √u` already gives the sifted pair.
- **Score:** 3. **Overlap:** New.

**17. Corners techniques (Jaber–Liu–Lovett–Ostuni–Sawhney).**
- **Layman:** a 2025 breakthrough on a sister problem (corners) built new density-increment tools; some may trade parameters better for progressions.
- **First step:** in arXiv:2504.07006, extract the (sifting cost, rank growth) of their 𝔽₂ⁿ step. Express it as a `KmStepSupply` instance and compute the exponent it would give for 3APs.
- **Score:** 3. **Overlap:** New.

**18. Dependent random choice / spread-set formulation.**
- **Layman:** the communication-complexity view of Kelley–Meka (Kelley–Lovett–Meka) phrases sifting as finding a "spread" piece, and those tools come with different losses.
- **First step:** restate sifting as a spread lemma. Check whether the spread parameter enters `Q` linearly instead of quadratically.
- **Score:** 2. **Overlap:** New.

**19. Large-sieve control of the spectrum (integers).**
- **Layman:** a classical number-theory inequality bounds many well-spaced frequencies at once and could substitute for Chang on the integers.
- **First step:** compare, for Behrend-type sets in `ℤ/Nℤ`, the rank given by Chang versus the large-sieve count of well-spaced `ρ`-large frequencies.
- **Score:** 2. **Overlap:** New.

## C. The open half of E‴ and localization repeats (L4)

**20. Polynomial inverse U³ via PFR.**
- **Layman:** the 2023 proof of the polynomial Freiman–Ruzsa conjecture gives quadratic structure with only polynomial losses, which is exactly the tool for finding the biased quadric.
- **Background:** Gowers–Green–Manners–Tao proved PFR (arXiv:2311.05762) and later the bounded-torsion version; PFR is formalized in Lean (teorth/pfr).
- **First step:** write down the chain "3AP deficiency ⇒ large U³-type statistic ⇒ (poly-PFR inverse) quadratic phase ⇒ biased quadric level set". Mark which arrow is missing. The middle arrow is the known one.
- **Score:** 4. **Overlap:** New.

**21. Green–Tao / Sanders inverse U³ (quasi-polynomial).**
- **Layman:** the same plan with older tools; their losses are larger, but they are fully worked out in odd characteristic.
- **First step:** compute the codimension the Green–Tao 2008 inverse theorem would give inside `deficientGraph_increment`-style bounds, and compare it with `L + log(1/D)`.
- **Score:** 3. **Overlap:** Revisit (the round 8–9 detectors are the computational side).

**22. Quadratic Goldreich–Levin as a detector.**
- **Layman:** there are algorithms that provably find a correlating quadratic phase. Use one instead of our ad-hoc detectors.
- **First step:** implement the Tulsiani–Wolf quadratic Goldreich–Levin algorithm at n ≤ 12 on planted quadrics, then on caps. Caveat: it is still a statistical method, so the round-9 limit applies at cap density.
- **Score:** 2. **Overlap:** Revisit (detectors).

**23. Slice rank as the localization potential.**
- **Layman:** a polynomial-method measure of "how progression-free" a triple of sets is might drop at every localization, which would cap how often localization can happen.
- **First step:** compute lower bounds on the slice rank of the 3AP tensor restricted to `A×B×C`, for coset triples produced by `exists_cosetTriple_deficient` at n ≤ 8. Check whether it decreases along localization chains.
- **Score:** 3. **Overlap:** New.

**24. Combined certificate `max(√D_K, energy gain)`.**
- **Layman:** use two kinds of evidence together, so Lev-type sets cannot hide from both.
- **First step:** angle 8 of round 9: prove in Lean that the max-certificate is monotone under both dichotomy branches.
- **Score:** 3. **Overlap:** Revisit (round 9).

**25. Relative Kelley–Meka inside quadric level sets.**
- **Layman:** since we have proved the increment for quadratic graphs, run the whole Kelley–Meka engine inside a quadric level set as the new "ambient world".
- **First step:** in Lean, prove a transfer lemma: 3AP counts inside a quadric level set match the ambient count up to an `O(q^{-r/2})` error. Build it on the Gauss-sum equidistribution already in `GaussCount.lean` (`sum_sq_levels`).
- **Score:** 3. **Overlap:** New.

**26. Structure-vs-randomness hybrid.**
- **Layman:** every set is either close to a quadratic graph (use our proved E‴) or quadratically random (then Kelley–Meka counts well).
- **First step:** formulate the dichotomy with explicit parameters. Test on hill-climbed deficient sets (`hillclimb_deficient.py`) to see which side each lands on.
- **Score:** 3. **Overlap:** Revisit (open half).

**27. Exhaustive small-n E‴ via ILP.**
- **Layman:** for small spaces, let a solver check every set and either confirm the linear E‴ rate or produce a counterexample.
- **First step:** ILP over subsets of 𝔽₃⁴ and 𝔽₃⁵, up to symmetry: maximize deficiency minus `c·`(best codim-r increment). The maximum cap in 𝔽₃⁶ is 112 (Potechin), so n ≤ 6 is a feasible ceiling.
- **Score:** 3. **Overlap:** Revisit (e3 codim search; exhaustive ILP is new).

**28. Evolutionary search for adversaries (FunSearch-style).**
- **Layman:** let a program-evolving search hunt for the sets that are hardest for E‴.
- **First step:** wrap `hillclimb_deficient.py` in an evolve-programs loop, as in Romera-Paredes et al. (Nature 2024), which found large caps. The score is the ratio of deficiency to best increment.
- **Score:** 2. **Overlap:** Revisit (hill climbing).

**29. Classify the E‴ extremizers.**
- **Layman:** find every set that meets the E‴ rate exactly; the proof often follows the extremizers.
- **First step:** Lean, as a stability statement: if a quadratic graph meets `quadGraph_increment` with equality up to `1+ε`, then the form is close to Lev's. Test numerically first.
- **Score:** 2. **Overlap:** Revisit (rounds 3–7).

**30. Entropic 3AP deficiency.**
- **Layman:** measure "missing progressions" with entropy instead of counts. Entropy versions behaved much better in the PFR proof.
- **First step:** define an entropy analogue of `D` for independent uniform copies `X₁, X₂, X₃` on `A`, for example by comparing `H(X₁ + X₃)` with `H(2X₂)` and the mutual information on the 3AP event. Compute it in small 𝔽₃ⁿ examples alongside `D`.
- **Score:** 2. **Overlap:** New.

**31. Arithmetic regularity restricted to deficient sets.**
- **Layman:** a regularity lemma chops space into pieces where the set looks random. For deficient sets the bounds might be polynomial.
- **First step:** read Green 2005 (regularity in abelian groups) and Terry–Wolf (stable regularity, polynomial bounds). Test whether Lev caps are "stable" in their sense.
- **Score:** 2. **Overlap:** New.

## D. Moving 1/5 from 𝔽₃ⁿ to the integers (L2)

**32. The Bohr-set E‴ (`E‴_ℤ`).**
- **Layman:** rewrite the quadratic-graph increment with soft windows in place of subspaces.
- **First step:** formalize the sketch in `ROUTE_TO_1_5.md` §"Sketch of the Bohr-set analogue", starting with the linear dichotomy over a regular Bohr set.
- **Score:** 3. **Overlap:** Revisit (sketch only).

**33. Intermediate models `ℤ/4ⁿ`, `(ℤ/m)ⁿ`.**
- **Layman:** practise the transfer on groups halfway between "vector space" and "integers", where some but not all of the window-shrinking appears.
- **First step:** redo the `kelley_meka_zmod3_5` accounting for `(ℤ/4)ⁿ`, following Sanders, *Roth's theorem in ℤ₄ⁿ*. Locate exactly which step needs Bohr technology.
- **Score:** 3. **Overlap:** New.

**34. All prime fields in Lean.**
- **Layman:** extend our `1/5` result from 3-element digits to any prime, matching Raghavan's Theorem 1.5. It is a stepping stone and also cleaner mathematics.
- **First step:** generalize `kelley_meka_zmod3_5` to `ZMod q`, `q ≥ 3` prime, reusing the `MathlibReady/` finite-field generalizations.
- **Score:** 4. **Overlap:** New.

**35. Bohr sets via convex coset progressions.**
- **Layman:** use boxes of arithmetic progressions, which have exact sizes, in place of Bohr sets, which only have approximate sizes.
- **First step:** compare the size-doubling losses of Bohr sets versus convex coset progressions (Green–Sanders style) in the accounting of idea 2.
- **Score:** 2. **Overlap:** New.

**36. Stress-test the steps on Behrend sets.**
- **Layman:** run each inequality of our proof on the best known integer examples to see which steps are tight and which have slack.
- **First step:** a script that builds Behrend/EHPS sets in `ℤ/Nℤ` (N ≈ 10⁶) and measures `Q`, `M`, and the Bohr radius actually needed at each step.
- **Score:** 3. **Overlap:** New.

## E. Lower-bound side (L5)

**37. EHPS construction in Lean.**
- **Layman:** formalize the 2024 construction that improved Behrend's 1946 constant for the first time.
- **First step:** Mathlib already has Behrend (`Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean`). Formalize the 𝔽ₚⁿ part of Elsholtz–Hunter–Proske–Sauermann (arXiv:2406.12290), `(cp)ⁿ` with `c > 1/2`.
- **Score:** 3. **Overlap:** New.

**38. Better building blocks by search.**
- **Layman:** the improved lower bounds glue together a small special set; a better small set means a better constant.
- **First step:** replicate the building-block search in EHPS and in Hunter (arXiv:2401.16106), then run ILP or local search for better blocks.
- **Score:** 3. **Overlap:** New.

**39. Exact small `r₃(N)` by SAT.**
- **Layman:** compute the true answer for small `N` to spot patterns.
- **First step:** verify the known values in OEIS A003002 with a SAT solver, extend by a few terms, and check certificates with an external verified checker. Kernel-trusted only; no `native_decide` in the repo.
- **Score:** 2. **Overlap:** New.

**40. Cap-set constructions as integer inspiration.**
- **Layman:** large progression-free sets in 𝔽₃ⁿ (Tyrrell; FunSearch) may suggest new integer shapes.
- **First step:** test whether a lifted product of the best caps beats Behrend at N ≈ 10⁹ under the Salem–Spencer digit lift.
- **Score:** 2. **Overlap:** New.

## F. Cross-pollination and alternative frameworks

**41. Four-variable equations as a sandbox.**
- **Layman:** equations like `x₁+x₂+x₃=3x₄` are easier cousins (Schoen–Sisask 2016). Our tools might reach better exponents there first and show the way.
- **First step:** run the `KmStepSupply` accounting for that equation.
- **Score:** 2. **Overlap:** New.

**42. Sum-of-squares certificates for Hölder lifting.**
- **Layman:** the key Kelley–Meka inequalities are positivity statements, and a computer can search for certificates with better constants.
- **First step:** an SDP over symmetry-reduced functions on 𝔽₃ⁿ, n ≤ 5, for `⟨(μ∘μ)^p, ·⟩` lifting with a free exponent. Look for certificates beating `p ≈ u`.
- **Score:** 2. **Overlap:** New.

**43. Polynomial method in Lean (cap set).**
- **Layman:** bring the strongest vector-space tool into the repo, so that slice-rank ideas (23) can be tested formally.
- **First step:** check whether Mathlib has a port of Dahmen–Hölzl–Lewis (Lean 3, ITP 2019). If not, port the Ellenberg–Gijswijt bound for `ZMod 3`.
- **Score:** 3. **Overlap:** New.

**44. Partition / analytic rank on Bohr sets.**
- **Layman:** an algebraic "rank" of the progression equation restricted to structured integer sets might act like slice rank does in vector spaces.
- **First step:** literature check of Lovett's analytic-rank results. Define the analytic rank of the 3AP form on `Bohr(Γ, ρ)` and compute it for small `ℤ/Nℤ`.
- **Score:** 1. **Overlap:** New.

**45. Ultraproduct / nonstandard reformulation.**
- **Layman:** reformulate in a limit world where the messy constants disappear, find the clean structural statement, then bring it back.
- **First step:** state E‴ for ultraproducts of 𝔽₃ⁿ with Loeb measure. Check that the open half becomes a statement about quadratic factors (Host–Kra/Kronecker-type), and look for a counterexample there.
- **Score:** 1. **Overlap:** New.

**46. Ergodic characteristic factors as a guide.**
- **Layman:** in ergodic theory the "Kronecker factor" controls 3APs exactly; ask which finite quantity mirrors its size.
- **First step:** a literature note only. Map the factor's dimension to `M` and see whether any ergodic bound suggests `M ≪ u³`.
- **Score:** 1. **Overlap:** New.

**47. Removal-lemma view.**
- **Layman:** 3APs are triangles in a special graph; the triangle removal lemma gives another route.
- **First step:** a note only. Known removal bounds (Fox) are far weaker, so look for the special structure (Cayley-type) that could give better removal for these graphs.
- **Score:** 1. **Overlap:** New.

## G. Lean milestones (L6)

**48. One theorem: "`E‴_ℤ` ⇒ exponent".**
- **Layman:** a single formal statement saying "if this one lemma is true, the integer bound jumps to about 1/3", so anyone can attack just that lemma.
- **First step:** package `km_card_lt_exp_pow_of_supply` with `a = 1`, with an explicit `Prop` for `E‴_ℤ`, as one exported theorem.
- **Score:** 3. **Overlap:** Revisit (supply interface exists).

**49. Van der Waerden corollary.**
- **Layman:** a direct consequence: how long a 2-colouring can avoid 3-term progressions in one colour.
- **First step:** derive `w(3,k) ≤ exp(O((log k)^6 (log log k)^6))` from `kelley_meka_explicit_6`, by the density argument quoted in arXiv:2609.31798.
- **Score:** 3. **Overlap:** New.

**50. Formal sphere-state barrier.**
- **Layman:** prove in Lean the precise limit of step-by-step methods, so future ideas can be checked against it in minutes.
- **First step:** formalize "local iterations are capped at exponent `1/(2 + log_u M)`" as a theorem about the `KmStepSupply` recursion.
- **Score:** 3. **Overlap:** Revisit (barrier documented, not formalized).

---

## Tally

**18 revisits, 32 new.** The revisits are angles 1, 2, 7, 11, 12, 13, 14, 15, 21, 22, 24, 26, 27, 28, 29, 32, 48 and 50. Several of them add a new twist to an earlier round: graded forms, exhaustive ILP, or a Lean statement.

## Top 5 and recommended next actions

1. **Remove the `log log` (angles 1 + 2).** Make the radius loss an explicit Lean parameter, find the lemma that forces `λ ≥ poly(u)⁻¹`, and attack that one lemma. This is the closest level.
2. **Graded forms of Raghavan's inequality (1) (angle 7).** Compute the best `C` on threshold and Lev sets in 𝔽₃ⁿ, and find the weakest form that survives our Route B obstruction but still shrinks `Q`. This is the most direct lever on `1/6`.
3. **Bateman–Katz structure of the spectrum (angle 9).** Measure the additive energy of the large spectrum on threshold sets. If it is always clumped or always spread, one regime needs fewer than `u⁴` directions.
4. **Polynomial inverse U³ via PFR for the open half (angle 20).** Write the arrow chain and isolate the single missing implication. PFR is already formalized in Lean, so a conditional Lean proof is realistic.
5. **`1/5` for every prime field in Lean (angle 34).** A concrete, finishable milestone that reuses `MathlibReady/` and prepares the ground for the `(ℤ/4)ⁿ` and Bohr transfer (angles 33, 32).

---

## References (all real; consult before citing further)

- Z. Kelley, R. Meka, *Strong bounds for 3-progressions*, arXiv:2302.05537.
- T. Bloom, O. Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic progressions*, arXiv:2309.02353 (remark on 5/41 after Lemma 6).
- T. Bloom, O. Sisask, *The Kelley–Meka bounds for sets free of three-term arithmetic progressions* (exposition), arXiv:2302.07211.
- T. Bloom, O. Sisask, *Breaking the logarithmic barrier in Roth's theorem on arithmetic progressions*, arXiv:2007.03528.
- R. Raghavan, *Improved bounds for 3-progressions*, arXiv:2603.27045 (inequality (1), §1).
- E. Croot, O. Sisask, *A probabilistic technique for finding almost-periods of convolutions*, GAFA 2010 (arXiv:1003.2978).
- E. Croot, I. Łaba, O. Sisask, *Arithmetic progressions in sumsets and Lᵖ-almost-periodicity*, CPC 2013.
- T. Sanders, *On Roth's theorem on progressions*, Annals of Math. 2011; *Roth's theorem in ℤ₄ⁿ*, Analysis & PDE 2009; *On the Bogolyubov–Ruzsa lemma*, Analysis & PDE 2012.
- M. Bateman, N. Katz, *New bounds on cap sets*, JAMS 2012.
- R. Impagliazzo, C. Moore, A. Russell, *An entropic proof of Chang's inequality*, SIAM J. Discrete Math. 2014.
- W. T. Gowers, B. Green, F. Manners, T. Tao, *On a conjecture of Marton*, arXiv:2311.05762; Lean formalization: github.com/teorth/pfr.
- B. Green, T. Tao, *An inverse theorem for the Gowers U³(G) norm*, Proc. Edinburgh Math. Soc. 2008.
- M. Tulsiani, J. Wolf, *Quadratic Goldreich–Levin theorems*, SIAM J. Comput. 2014.
- M. Jaber, Y. P. Liu, S. Lovett, A. Ostuni, M. Sawhney, *Quasipolynomial bounds for the corners theorem*, arXiv:2504.07006.
- Z. Kelley, S. Lovett, R. Meka, *Explicit separations between randomized and deterministic Number-on-Forehead communication*, STOC 2024.
- C. Elsholtz, Z. Hunter, L. Proske, L. Sauermann, *Improving Behrend's construction*, arXiv:2406.12290.
- Z. Hunter, *New lower bounds for r₃(N)*, arXiv:2401.16106.
- *Past and future of the cap set problem*, arXiv:2408.02328.
- *An improved lower bound for the van der Waerden number w(3,k)*, arXiv:2609.31798.
- T. Schoen, O. Sisask, *Roth's theorem for four variables and additive structures in sums of sparse sets*, Forum Math. Sigma 2016.
- J. Ellenberg, D. Gijswijt, *On large subsets of 𝔽_qⁿ with no three-term arithmetic progression*, Annals 2017.
- S. Dahmen, J. Hölzl, R. Lewis, *Formalizing the solution to the cap set problem*, ITP 2019.
- B. Romera-Paredes et al., *Mathematical discoveries from program search with large language models*, Nature 2024.
- B. Green, *A Szemerédi-type regularity lemma in abelian groups*, GAFA 2005; C. Terry, J. Wolf, *Stable arithmetic regularity in the finite field model*, Bull. LMS 2019.
- F. Tyrrell, *New lower bounds for cap sets*, Discrete Analysis 2023.
- A. Potechin, *Maximal caps in AG(6, 3)*, Des. Codes Cryptogr. 2008.
- J. Fox, *A new proof of the graph removal lemma*, Annals of Math. 2011.
- OEIS A003002.
