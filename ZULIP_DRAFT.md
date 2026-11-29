<!-- DRAFT ONLY. Not posted. Suggested stream: #mathlib4 (or #Is there code for X?) -->
**Topic:** Bourgain's and Roth's bounds on r₃(N) (and an elementary Meshulam), sorry-free in Lean 4

Hi all! I've formalized some classical quantitative results on 3AP-free sets in Lean 4 + Mathlib
(Lean v4.33.1, Mathlib `0df444a3`). All the statements use only Mathlib notions:

```lean
theorem bourgain_explicit (N : ℕ) (hN : 1024 ≤ N) :
    (rothNumberNat N : ℝ) ≤ 556092 * N * √(Real.log (Real.log N) / Real.log N)

theorem meshulam_capset (V : Type*) [AddCommGroup V] [Module (ZMod 3) V] [Finite V]
    (A : Finset V) (hA : ThreeAPFree (A : Set V)) :
    A.card * (finrank (ZMod 3) V + 1) ≤ 3 ^ (finrank (ZMod 3) V + 1)

theorem roth_explicit (N : ℕ) :
    (rothNumberNat N : ℝ) * Real.log (Real.log N) ≤ 1100 * N
```

* The Meshulam proof (about 500 lines) is character-free. The Fourier step consists of integer
  identities summed over `Module.Dual (ZMod 3) V`, followed by induction on `finrank`.
* The Bourgain proof (Bourgain 1999) works in `ZMod (2N + 1)` with Bohr sets of characters. It
  uses regular radii, a halving-or-large-coefficient step, and a moving density floor so that
  `≍ 1/α` steps suffice. That gives `α² log |G| < 2³⁵ (1 + log (1/α))` in any finite abelian
  group of odd order.
* The Roth proof follows Roth 1953: Fourier analysis on `ZMod M` with `AddChar`, a density
  increment on long progressions via Dirichlet approximation, and an explicit iteration.
* Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`, which is
  checked by a script in CI. `leanchecker` replays all modules.
* A separate `board/` package connects this to Erdős problem 142 in formal-conjectures
  (`Erdos142.r 3 N = O(N √(log log N / log N))`).

Repo: <LINK TBD>

Questions:
1. Prior art as I understand it: LeanAPAP's finite-field `ff` (Kelley–Meka via Bloom–Sisask) is
   sorry-free at `b401f6e` and much stronger than Meshulam. So the cap-set part here is only an
   elementary, Mathlib-only formalization of Meshulam's argument, not a new result. On the
   integer side, LeanAPAP's `int` is still `sorry` and Mathlib has only `o(N)`. I couldn't find
   another complete quantitative integer Roth bound in Lean. Does anyone know of one?
2. Are any of these upstreamable? The candidates are `ThreeAPFree` under affine maps, the
   dual-space orthogonality count over `ZMod 3` (or `𝔽_q`), the 3AP Fourier counting identity
   with Parseval, Bohr sets, and Meshulam's bound itself. I'm happy to refactor to fit Mathlib's `dft`
   conventions.

Feedback very welcome!
