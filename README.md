# Legendre's conjecture for polynomials over a finite field

Arghya Sur, with Claude (Anthropic).

## The problem

Over a finite field `F_q`, cut the monic polynomials of degree `2m` into *blocks*

    J(A) = { A + r : deg r < m },        A monic of degree 2m.

A block has `q^m` members and fixes the top `m` coefficients. For `q` odd every block holds exactly one square
`g²`, so the blocks are the sets `{ g² + r : deg r < m }`: the polynomials "between two consecutive squares".

**Legendre's conjecture for polynomials:** for `q` odd, every block holds an irreducible polynomial.

It is open for every fixed odd `q`, as far as our reading of the literature shows
(`common/docs/literature.md`). Weil's bound misses it by a factor of about `m − 1`, exactly as the Riemann
Hypothesis misses Legendre's conjecture for the integers by a logarithm.

For `q` even the statement is false as it stands. Every `t² + c` is then a square, so the block `{t² + c}` holds
no irreducible polynomial (`not_conjecture_of_char_two` in `lean/LegendrePoly/Common/Sanity.lean`), and a few
more such blocks of small degree are reported in the literature. The theorem below is not affected: it holds
for every `q`.

## What is proved

> **Theorem (three factors in every block).** For every finite field `F` with `q` elements, every `m ≥ 1` and
> every monic polynomial `A` of degree `2m` over `F`, there is a polynomial `r` of degree less than `m` such
> that `A + r` is a product of at most three irreducible polynomials, counted with multiplicity. At least
> `q^m/(7m)` of the `q^m` polynomials `r` of degree less than `m` are such.

- **Proved in Lean 4** with Mathlib: `LegendrePoly.three_factors_in_every_block` and
  `LegendrePoly.three_factors_count_in_every_block`, in `lean/LegendrePoly/ThreeFactors/Theorem.lean`. The two
  statements on their own, importing nothing but Mathlib: `lean/LegendrePoly/ThreeFactors/Statement.lean`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`, no `native_decide`, no hypothesis.
- It holds for every `q`, odd or even, and every degree. Weil's theorem is not used.
- The method is a weighted sieve. What makes it work for every field is one exact fact: a block has *exactly*
  `q^m/|d|` multiples of every monic `d` of degree at most `m`, so Selberg's sieve has no remainder term.

```lean
theorem three_factors_in_every_block (F : Type) [Field F] [Fintype F] (m : ℕ) (hm : 1 ≤ m) (A : F[X])
    (hA : A.Monic) (hAd : A.natDegree = 2 * m) :
    ∃ r : F[X], r.degree < (m : WithBot ℕ) ∧ (A + r).Monic ∧ (A + r).natDegree = 2 * m ∧
      (normalizedFactors (A + r)).card ≤ 3

theorem three_factors_count_in_every_block (F : Type) [Field F] [Fintype F] (m : ℕ) (hm : 1 ≤ m) (A : F[X])
    (hA : A.Monic) (hAd : A.natDegree = 2 * m) :
    Fintype.card F ^ m ≤
      7 * m * Set.ncard {r : F[X] | r.degree < (m : WithBot ℕ) ∧ (normalizedFactors (A + r)).card ≤ 3}
```

For `m = 1` the statements have no content (a polynomial of degree 2 has at most two factors); the first case
that says something is `m = 2`. The conjecture itself, an irreducible polynomial in every block for `q` odd,
is **not** proved here and remains open.

The proof, its five cases and how to check it: **`three_factors/README.md`**.

## How this was made, and what stands behind it

**Most of the work in this repository was done by an AI system:** Claude (Anthropic; the model Claude Fable 5.2,
run as the coding agent Claude Code). It worked out the approach, wrote the Lean proofs, the programs and the
documents, and searched and read the literature.

**Arghya Sur** chose the problem, set the rules (every claim proved in Lean, nothing stated beyond what is
checked, the literature read before anything is claimed), directed the work and decided what is kept. He has
not verified every step himself and does not claim to understand all of the mathematics.

So the theorem does not rest on the authority of either. It rests on Lean's kernel, which has checked every
step of the proof from the three standard axioms. What the kernel cannot check is whether the formal statement
says what the words above say: that is what `Statement.lean` is for, and it is one short file.

No mathematician has reviewed any of this. The search of the literature is the AI's and may have missed
something.

## Whether it is new

The literature and the public repositories on GitHub were searched (`common/docs/literature.md`) and the
statement was not found. That is not a claim of novelty. The sieve method is classical; a specialist may regard
the theorem as routine for large degree. What may be new is the statement for every `q` and every degree, and
the observation that no remainder terms occur. If it is known, a reference is welcome: please open an issue.

## How the repository is organised

One folder for each topic, all of the same shape, and one folder for what the topics share.

| Folder | What it holds |
|---|---|
| `common/` | The statement of the conjecture, the exact facts about a block, the sieve with exact counts (for an interval of any length and any number of factors), the literature |
| `three_factors/` | The theorem above: its proof in prose, its claims, the programs that produce the certificates |
| `lean/` | The Lean 4 library `LegendrePoly`: `Common/` and one folder for each topic. `lean/README.md` is the reading guide |

A topic folder has a README (what it is, how to check it), a claims file (every claim with its status), `docs/`
(the proof in prose) and `tools/` (the programs behind anything computed). A topic is in this repository once
its theorem is proved in Lean in full, with no hypothesis left. **Everything stated as a result in this
repository is a theorem of Lean.**

| Result | Status |
|---|---|
| Three factors in every block, every `q`, every degree (C-052) | **Lean** |
| At least `q^m/(7m)` such polynomials in every block (C-077) | **Lean** |
| The weighted-sieve inequality behind them, for intervals of any length and any number of factors (C-058) | **Lean** |
| The statement of the conjecture is false for `q` even, already for `m = 1` (C-078) | **Lean** |
| The conjecture for a fixed odd `q` in all degrees | **Open** |
| Two factors in every block, the analogue of Chen's theorem | **Open** |

## Checking it yourself

Requirements: [elan](https://github.com/leanprover/elan) (it installs the Lean version named in
`lean/lean-toolchain`) and about 8 GB of disk for Mathlib.

```bash
cd lean
lake exe cache get        # precompiled Mathlib; otherwise Mathlib is built from source (hours)
lake build                # every module; the certificates take six to twelve minutes on 12 cores
```

A successful build prints, for each main theorem, the axioms it depends on. To see them for the two statements:

```bash
cd lean
echo 'import LegendrePoly.ThreeFactors.Theorem
#print axioms LegendrePoly.three_factors_in_every_block_statement
#print axioms LegendrePoly.three_factors_count_statement' > /tmp/axioms.lean
lake env lean /tmp/axioms.lean
```

## Open

`NEXT_STEPS.md`.

## Licence

Apache License 2.0: see `LICENSE`. Copyright 2026 Arghya Sur.
