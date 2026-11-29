# The Lean library `LegendrePoly`: reading guide

Lean 4 (`lean-toolchain`: `leanprover/lean4:v4.36.0`) with Mathlib at the commit pinned in `lakefile.toml`.
`Common/` (15 modules, 133 theorems) and `ThreeFactors/` (18 modules, 207 theorems): about 7,200 lines.
No `sorry`, no `native_decide`, no `axiom`, and no theorem with a hypothesis left to prove.

```bash
lake exe cache get    # precompiled Mathlib (optional but saves hours)
lake build            # every module under LegendrePoly/; the certificates take six to twelve minutes on 12 cores
```

One folder for each topic of the repository, and `Common/` for what the topics share. The build file names no
module: every module that is present under `LegendrePoly/` is built. All declarations are in the namespace
`LegendrePoly`. In the comments of the Lean files, paths (`common/CLAIMS.md`, `three_factors/docs/…`) are from
the root of the repository.

The mathematics of the main theorem is written out in `../three_factors/docs/proof.md`; section numbers below
refer to it. Claim numbers (`C-052` and so on) refer to `../common/CLAIMS.md` and `../three_factors/CLAIMS.md`.

## Where to start

1. `ThreeFactors/Statement.lean`: the two statements of the theorem (that such a polynomial exists; how many
   there are), as propositions, in terms of Mathlib alone (the file imports nothing else).
2. `ThreeFactors/Theorem.lean`: the theorems `three_factors_in_every_block` and
   `three_factors_count_in_every_block`, and `three_factors_in_every_block_statement`,
   `three_factors_count_statement`, which prove the propositions of `Statement.lean`. Its header has the table
   of the five cases.
3. `Common/FactorsCount.lean`: the inequality (`factors_count`), from which everything else is evaluation.

## The statements, read closely

- `block A m : Set F[X]` is `{f | (f - A).degree < m}`. `blockF A m` is the same set as a `Finset`.
- The theorem is stated for `F : Type` with `[Field F] [Fintype F]`, so for every finite field.
- "At most three irreducible factors, counted with multiplicity" is `(normalizedFactors f).card ≤ 3`, where
  `normalizedFactors f` is Mathlib's multiset of the monic irreducible factors of `f`. For `f = 0` that multiset
  is empty, so the theorem also states that `A + r` is monic of degree `2m`.
- `r.degree < (m : WithBot ℕ)` allows `r = 0` (whose degree is `⊥`), as "`deg r < m`" does on paper.
- `ThreeFactorsTarget` (`ThreeFactors/Targets.lean`) is the same statement with `∃ f ∈ block A m, …`;
  `three_factors_in_every_block` writes `f = A + r`.
- The count is `q ^ m ≤ 7 * m * Set.ncard {r | r.degree < m ∧ (normalizedFactors (A + r)).card ≤ 3}`, in
  natural numbers: at least `q^m/(7m)` such `r`. `Set.ncard` of an infinite set is 0, so the inequality also
  says the set is finite; it is, because `F` is.

## `Common/`: shared by every topic

| Module | Section of the proof | Main declarations |
|---|---|---|
| `Basic` | §1 | `block`, `Conjecture`; `mem_block_and_dvd_iff`, `ncard_multiples_in_block` (the exact count), the involution `divByMonic_involution` |
| `Identity` | §1 | `blockF`, `card_filter_dvd_blockF` (the exact count for finite sets); the identity C-005 |
| `SelbergExact` | §2 | `G`, `card_sifted_mul_G_le`: Selberg's sieve for an abstract finite set whose counts are exact |
| `SelbergBlock` | §2 | `nm`, `selberg_block` |
| `Buchstab` | §3 | `buchSum`, `buchBound`, `card_sift_ge`, `rough_count_ge` |
| `WeightLemma` | §4 | `midPrimes`, `wgt`, `card_factors_lt`, `card_factors_le_three` |
| `FactorsCount` | §4 | `powBound`, **`factors_count`** (an interval of any length, any number of factors), `three_factors_count`, `exists_three_factors` |
| `PrimeCount` | §5 | `primeCount`, `irr`, `irrLE`, `sum_divisors_primeCount`, `mul_primeCount_le` |
| `SelbergTail` | §5 | `VV`, `one_sub_le_VV_mul_G` (Rankin) |
| `BuchstabBound` | §6 | `primeList`, `Vq`, `buchSum_block_le`, `buchSum_primeList_le` |
| `SmoothCount` | §5 | `Fs_le_G`, `gam1`, `gam1_le_G` |
| `Mertens` | §5 | `Hs`, `epsM`, `sum_primeCount_pow_div`, `exp_le_Vq` |
| `Sanity` | | Two checks on `Conjecture`: its smallest case over `ZMod 3`, proved outright (`conjecture_zmod3_degree_one`), so that it is seen not to be vacuous; and that it is false over a finite field of characteristic 2 (`not_conjecture_of_char_two`), which is why the conjecture is stated for `q` odd |
| `Moebius` | | `moebius`, `vonMangoldt`: functions with the two defining properties exist, so the identity C-005 (`Identity`) is not a statement about nothing |
| `TruncatedMoebius` | | C-047: the exact sum of truncated Möbius weights over a block |

The last three, and the identity in `Identity`, are not used by the theorem.

## `ThreeFactors/`: the theorem (C-052)

| Module | Section of the proof | Main declarations |
|---|---|---|
| `Statement` | | `ThreeFactorsInEveryBlock`, `ThreeFactorsCountInEveryBlock`: the statements, with Mathlib alone |
| `Targets` | §4 | `ThreeFactorsTarget`, `ThreeFactorsPositivity`, `ThreeFactorsCountBound`, `threeFactorsPositivity_of_countBound`, `ncard_setOf_add` |
| `Chain` | §6 | `K1`, `Nst`, `Dk`, `Rsum`, `mid_le`, `buchSum_le_Vq`, **`chain_ge_g`**, `chain_pos_g` |
| `ExactChain` | §7.2 | `addPrimes`, `GxQ`, `LxQ`, `K1Q`, `NstQ`, `exact_chain_ge` |
| `SmallFields` | §7.2 | `cert_two`, `cert_three`, `cert_four` (kernel), `smallField_ge` |
| `ChainEval` | §7.3 | `rUp`, `expUp`, `exp_le_expUp`, `gamLow`, `PhiLow`, `CertOK`, **`chain_cert_ge`** |
| `CertData` | §7.3 | `vTab`, `vOf`, `zOf`, `zFive`, `cert_five` (kernel). *Generated* |
| `Certs1` … `Certs6` | §7.3 | `cert_30_41` and so on (kernel), 330 values of `m`. *Generated* |
| `Certs` | §7.3 | `certs_all`. *Generated* |
| `LargeGam` | §7.4 | `gam1_ge_log`, `gam1_ge_of_ratio`, the numerical logarithms |
| `LargeR` | §7.4 | `V_ge`, `vRoot`, `rankin_root`, `nk`, `ThL`, `Rsum_le` |
| `LargeK` | §7.4 | `K1_le_Tsum`, `block_le`, `top_le`, `last_le`, `Tsum_le`, `Nst_le`, `large_expr_ge`, **`largeM_ge`** |
| `Theorem` | §7 | `threeFactorsCountBound`, `threeFactorsPositivity`, **`three_factors_in_every_block`**, **`three_factors_count_in_every_block`**, and the two `…_statement` theorems |

## The numerical parts

Three places use a computation, and in each the computation is done by Lean's kernel:

- `ThreeFactors/SmallFields.lean`: 84 rational numbers `c`, each with `1 ≤ 7mc` (`cert_two`, `cert_three`,
  `cert_four`).
- `ThreeFactors/CertData.lean`, `Certs1.lean` … `Certs6.lean`: 358 instances of `CertOK`, whose last condition
  is `1 ≤ 7m·PhiLow`.
- `ThreeFactors/LargeR.lean`: one bound for `exp(H_40)` (`expUp_Hs40`).

The tactic is `decide +kernel`: the proposition is decidable, and the kernel evaluates the decision procedure
by definitional reduction. The rational functions it evaluates (`addPrimes`, `GxQ`, `expUp`, `gamLow`, `PhiLow`
and the rest) are ordinary Lean definitions, proved correct against the real-valued quantities in
`ExactChain.lean` and `ChainEval.lean`.

The files `CertData.lean`, `Certs1.lean` … `Certs6.lean` and `Certs.lean` are written by
`../three_factors/tools/chain_certificates.py write`. The tables in `CertData.lean` (Rankin's parameters as
numerators over 1024) are data, not proof: any numbers for which the kernel accepts `CertOK` would do.

## Checking the axioms

Every module ends with `#print axioms` for its main results; `lake build` prints them. All 50 reports read
`[propext, Classical.choice, Quot.sound]`. To check one by hand:

```lean
import LegendrePoly.ThreeFactors.Theorem
#print axioms LegendrePoly.three_factors_in_every_block_statement
#print axioms LegendrePoly.three_factors_count_statement
```
