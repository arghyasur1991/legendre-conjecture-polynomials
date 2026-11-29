# Three factors in every block

> **Theorem.** For every finite field `F` with `q` elements, every `m ≥ 1` and every monic polynomial `A` of
> degree `2m` over `F`, there is a polynomial `r` of degree less than `m` such that `A + r` is a product of at
> most three irreducible polynomials, counted with multiplicity. At least `q^m/(7m)` of the `q^m` polynomials
> `r` of degree less than `m` are such.

Proved in Lean 4: `LegendrePoly.three_factors_in_every_block` and
`LegendrePoly.three_factors_count_in_every_block` (`../lean/LegendrePoly/ThreeFactors/Theorem.lean`; the two
statements alone, with Mathlib only: `Statement.lean`). `CLAIMS.md` has every claim of this topic with its
status.

It builds on `../common/`: the exact count of the multiples of `d` in a block, Selberg's sieve without a
remainder, Buchstab's identity, the weight lemma, and the inequality of the weighted sieve.

## How the proof is put together

`docs/proof.md` gives the argument in mathematical terms, with the name of the Lean declaration for every step.
In outline:

1. **The inequality** (`factors_count`, `three_factors_count`; in `Common`). For a sieving limit `z < m`, the
   number of members of a block with at most three factors is at least an explicit quantity built from
   Selberg's sums.
2. **The chain** (`chain_ge_g`). That quantity is at least `q^m` times an expression in `q`, `m`, `z` alone,
   using the number of irreducible polynomials of each degree, an analogue of Mertens' theorem, and two lower
   bounds for Selberg's sums.
3. **That expression is at least `1/(7m)`, in five cases** (`threeFactorsCountBound`):

   | `m` | Field | How |
   |---|---|---|
   | 1 | every | nothing to sieve |
   | 2 to 29 | 2, 3 or 4 elements | an exact form of the chain with the true numbers of irreducible polynomials; 84 rational numbers evaluated by Lean's kernel |
   | 2 to 29 | at least 5 elements | 28 rational certificates, evaluated by Lean's kernel |
   | 30 to 359 | every | 330 rational certificates, evaluated by Lean's kernel |
   | 360 and above | every | an estimate for a general sieving limit `z = ⌊m/9⌋` |

The certificates are produced by `tools/chain_certificates.py`. They carry no authority: Lean's kernel
evaluates each one itself (`decide +kernel`).

The constant 7 is what the certificates support for every `q` and `m` at once; the tightest case is `q ≥ 5`,
`m = 8`. For `m ≥ 360` the same proof gives `0.07·q^m/⌊m/9⌋`, about `0.63·q^m/m`.

## What is in this folder

| Path | What |
|---|---|
| `CLAIMS.md` | The claims of this topic: statement, status, where the proof is |
| `docs/proof.md` | The proof of the theorem as formalized |
| `tools/` | The programs that produce the certificates, and the design studies behind the parameters. `tools/README.md` describes each one |
| `../lean/LegendrePoly/ThreeFactors/` | The Lean modules of this topic (18 modules, 207 theorems) |

## Checking it

The Lean proof: `lake build` in `../lean/` (see the README at the root). The certificates, from this folder:

```bash
python3 tools/chain_certificates.py write     # rewrites ../lean/LegendrePoly/ThreeFactors/CertData.lean, Certs1..6.lean, Certs.lean
git status --short ../lean/                   # prints nothing: the generated files do not change
```
