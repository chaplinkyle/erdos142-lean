# Exponent 1/5 over 𝔽_pⁿ for every odd prime p

Lean files: `Erdos142Lean/PrimeField/ExpP.lean`, `Erdos142Lean/PrimeField/FiniteField.lean`;
headline statements `kelley_meka_finiteField_5` and `kelley_meka_zmod_5` in `Main.lean`.

## What is proved

The `ZMod 3` result (`kelley_meka_zmod3_5`, via `KelleyMeka/Exp3.lean`) used exponent 3 in two
places only:

1. doubling `x ↦ 2x` is injective, and
2. every character takes values in the cube roots of unity, so a Bohr set of rank `d` (any radius)
   contains the subgroup `⋂ ker γ` of index `≤ 3^d`.

Both hold verbatim for any odd exponent `m` (`m • x = 0` for all `x`):

* `double_injective_of_odd_exponent` — `x = -(k • 2x)` when `m = 2k+1`.
* `card_le_pow_mul_card_bohr` — `|G| ≤ m^|Γ| · |Bohr(Γ, s)|` (characters land in `m`-th roots of
  unity).
* `km_group_bound_of_bohr_pow` — the Kelley–Meka iteration of `Exp3.lean`, with the Bohr-index
  property as an abstract hypothesis.
* `km_group_bound_oddExp` — `|G| < 16 · 4^ℓ · m^D`, `D = kmD7 ℓ`.
* `km_card_lt_pow_5_oddExp` — `|G| < m ^ (5·10¹⁹ (ℓ+1)⁵)` for odd `m ≥ 3`.
* `km_card_lt_exp_5_oddExp` — `|G| < exp(5·10¹⁹ (ℓ+1)⁵ · log m)`.
* `km_group_bound_exp3'` — the old exponent-3 group bound recovered as `m = 3`.

Vector-space corollaries (`FiniteField.lean`):

* `card_lt_pow_zmod` — any `ZMod p`-module, `p ≥ 3` odd (prime or not).
* `card_lt_pow_zmod3` — the `ZMod 3` case, `|V| < 3^(5·10¹⁹ (ℓ+1)⁵)`.
* `card_lt_pow_ringChar` — any finite field `K` with `ringChar K ≠ 2`.
* `finrank_lt_of_threeAPFree` — `dim_K V < 5·10¹⁹ (ℓ+1)⁵` when a 3AP-free set has density
  `≥ 2^(-ℓ)`.
* `card_lt_of_le_finrank` — density form: `dim_K V ≥ 5·10¹⁹ (ℓ+1)⁵ ⇒ |A| < 2^(-ℓ) |V|`.
* `dim_lt_of_threeAPFree_zmod` — the same for `Fin n → ZMod p`, `p` an odd prime.

In words: a 3AP-free set in `𝔽_qⁿ` (q odd) has density at most `exp(-c n^(1/5))`, with an
explicit absolute `c` (from `5·10¹⁹`), uniform in `q`.

All results use only `propext`, `Classical.choice`, `Quot.sound` (`scripts/AxiomCheck.lean`).

## Comparison with Raghavan, Theorem 1.5

arXiv:2603.27045, Theorem 1.5: *Let `q ≥ 3` be prime, `A ⊆ 𝔽_qⁿ` 3AP-free, `N = qⁿ`. Then
`|A| ≤ exp(-Ω(log(N)^(1/5))) N`.*

The Lean statement has `n = log N / log q` in place of `log N`:
`|A| ≤ exp(-c (log N / log q)^(1/5)) N`. For bounded `q` these agree. For `q` growing with `n`
the Lean bound is weaker by the factor `(log q)^(1/5)` in the exponent. The paper's proof of
Theorem 1.5 bounds `|V_J| ≥ exp(-O(L(α)⁵)) N` for a subspace of codimension `O(L(α)⁵)`; a
codimension-`d` subspace has size `q^(-d) N`, so that step also carries a `log q` factor, and the
Lean statement is what that argument gives. A version uniform in `q` with `log N` would need a
different final step (for example combining with radius-based Bohr bounds, which reintroduce the
`1/6`-type loss); this is not attempted here.

The Lean statements also cover any finite field of odd characteristic (`q = p^f`, not only prime
`q`); the bound depends only on `dim_K V`.

As in the paper, this is not a new bound for `𝔽_qⁿ`: the polynomial method (Ellenberg–Gijswijt)
gives `|A| ≤ (c_q q)ⁿ` with `c_q < 1`, far stronger. The point is the Kelley–Meka iteration
without radius loss, checked in Lean for every odd characteristic.

## What remains

* A `log N`-uniform-in-`q` statement (see above).
* The old `kelley_meka_zmod3_5` and `KelleyMeka/Exp3.lean` are unchanged; the generic file
  re-derives the exponent-3 group bound as a special case rather than replacing `Exp3.lean`.
