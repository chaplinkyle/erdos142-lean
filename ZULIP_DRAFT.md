<!-- DRAFT ONLY. Not posted. Suggested stream: #mathlib4 (or #Is there code for X? / #new members) -->
**Topic:** Meshulam's cap set bound (𝔽₃ⁿ, |A| ≤ 3·3ⁿ/(n+1)), sorry-free in Lean 4

Hi all! I've formalized Meshulam's bound for cap sets in Lean 4 + Mathlib (Lean v4.33.1, Mathlib `0df444a3`):

```lean
theorem Meshulam.meshulam (n : ℕ) (A : Finset (Fin n → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    #A * (n + 1) ≤ 3 ^ (n + 1)
```

It uses Mathlib's `ThreeAPFree` and works for any finite `ZMod 3`-vector space (`meshulam_finrank`). The proof is about
500 lines. It runs the density-increment argument, but the Fourier step uses integer identities summed over
`Module.Dual (ZMod 3) V` instead of complex characters. Each step gives a hyperplane with
α' ≥ α + α² − 1/|V|, followed by induction on `finrank`. `#print axioms` shows only `propext`,
`Classical.choice` and `Quot.sound`, and `leanchecker` replays it cleanly.

Repo: <LINK TBD>

Questions:
1. Does anyone know of an existing Lean 4 proof of Meshulam? I know of Dahmen–Hölzl–Lewis (Ellenberg–Gijswijt,
   Lean 3) and APAP's finite-field Kelley–Meka-type result, but didn't find Meshulam itself.
2. Is any of this worth upstreaming? Possible pieces are the dual-space orthogonality count
   `3·#{f | f w = 0} = |V*| + 2|V*|·[w = 0]` or the 𝔽₃ⁿ bound itself (e.g. near
   `Mathlib/Combinatorics/Additive/AP/Three/`). Happy to refactor to Mathlib style.

Feedback very welcome!
