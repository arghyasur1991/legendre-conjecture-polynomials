# Claims: what every topic shares

The statement of the conjecture, the exact facts about a block, and the sieve with exact counts. Lean files are
in `../lean/LegendrePoly/Common/`. Each topic has its own `CLAIMS.md` for its results.

**Status words.**

| Word | Meaning |
|---|---|
| `LEAN` | Proved in Lean 4 in `lean/LegendrePoly/`, with no axiom beyond `propext`, `Classical.choice`, `Quot.sound`, and no hypothesis left to prove |
| `PROOF` | A written proof in the topic's `docs/`. Not formalized |
| `COMPUTED` | The output of a program in the topic's `tools/`, kept in its `data/`, for the range stated |
| `OPEN` | Not proved here; not found proved in the literature read |

Only `LEAN` has been checked by a machine in full. A `PROOF` that uses a computation says so.

**Notation.** `F_q` a finite field of characteristic `p`; polynomials are monic; `|d| = q^(deg d)`; a *prime* is
a monic irreducible polynomial; `π(k)` is the number of primes of degree `k`. A *block* is
`J(A) = {A + r : deg r < m}` for `A` of degree `2m`; an *interval* is `{A + r : deg r < h}` for `A` of degree
`n ≥ h`. `Ω(f)` is the number of irreducible factors of `f` with multiplicity.

The identifiers are stable labels across the repository. They are not consecutive: a label that is not in use is
not reused.

## The statement, and exact facts about a block

| Id | Statement | Status | Where |
|---|---|---|---|
| C-001 | The statement of the conjecture, for `q` odd: for every `m ≥ 1` and `g` of degree `m`, some `g² + r` with `deg r < m` is irreducible | `OPEN` for every fixed odd `q`. Lean statement: `Conjecture`; its smallest case: `conjecture_zmod3_degree_one` | `Basic.lean`, `Sanity.lean` |
| C-078 | For `q` even the statement of C-001 is false: every `t² + c` is a square, so for `m = 1` and `g = t` no `g² + r` is irreducible | `LEAN` | `X_sq_add_C_eq_sq_of_char_two`, `not_conjecture_of_char_two` (`Sanity.lean`) |
| C-002 | **The exact count.** For `a` of degree `i ≤ m`, exactly `q^(m−i)` members of a block are multiples of `a` | `LEAN` | `mem_block_and_dvd_iff`, `ncard_multiples_in_block` (`Basic.lean`); `card_filter_dvd_blockF` (`Identity.lean`) |
| C-004 | The members of a block of degree `2m` are monic of degree `2m`; a block has `q^m` members | `LEAN` | `monic_natDegree_of_mem_block`, `ncard_block` (`Basic.lean`) |
| C-003 | The involution of a block: for `b` of degree `m`, `A div b` has degree `m`, `A div (A div b) = b`, `b·(A div b) ∈ J(A)`, and `b·c ∈ J(A)` only for `c = A div b` | `LEAN` | `divByMonic_involution`, `mul_divByMonic_mem_block`, `eq_divByMonic_of_mul_mem_block` (`Basic.lean`) |
| C-005 | An identity for the sum of von Mangoldt's function over a block: `Ψ(J) = q^m + ∑_{j<m} j·M_j(A)` with `∑_{j<m} M_j(A) = 0`, where `M_j(A) = ∑ μ(a)` over the `a` of degree `2m − j` with `deg(A mod a) < m` | `LEAN` | `sum_vonMangoldt_block`, `sum_M_eq_zero` (`Identity.lean`); the functions exist: `Moebius.lean` |
| C-047 | Truncated Möbius weights have an exact sum over every block: for `w` vanishing above `m`, `∑_{f ∈ J} ∑_{c ∣ f} μ(c)·w(deg c) = (w(0) − w(1))·q^m` | `LEAN` | `sum_block_truncated`, `sum_block_linear_weight`, `sum_block_quadratic_weight` (`TruncatedMoebius.lean`) |

## The sieve with exact counts

Proved for an interval of any length and for any number of factors, so that every topic can use them.

| Id | Statement | Status | Where |
|---|---|---|---|
| C-054 | **Selberg's sieve when the counts are exact.** `𝒜` a finite set, `S` a finite set of "primes" with norms `> 1` and degrees. If for every `T ⊆ S` of total degree `≤ D` exactly `X/∏_{i ∈ T} norm(i)` elements of `𝒜` are hit by all of `T`, and `2ξ ≤ D`, then the number of elements hit by no prime of `S`, times `G(ξ; S) = ∑_{T ⊆ S, deg T ≤ ξ} ∏_{i ∈ T} 1/(norm(i) − 1)`, is at most `X`. No remainder term | `LEAN` | `SelbergExact.card_sifted_mul_G_le` (`SelbergExact.lean`) |
| C-055 | Selberg's sieve for a block: for `d₀` of degree `δ`, `S` a finite set of primes, `δ + 2ξ ≤ m`: the number of members `f` of the block with `d₀ ∣ f` and no `P ∈ S` dividing `f/d₀`, times `G(ξ; S)`, is at most `q^(m−δ)` | `LEAN` | `selberg_block` (`SelbergBlock.lean`) |
| C-056 | Buchstab's identity with Selberg's bound for every term: the number of members of a block that no prime of a list `l` divides is at least `q^m − ∑_{P ∈ l} q^(m − deg P)/G(⌊(m − deg P)/2⌋; the primes before P)` | `LEAN` | `rough_count_ge`, `card_sift_ge` (`Buchstab.lean`) |
| C-057 | The weight lemma: if every prime factor of `f` (of degree `n`) has degree above `z` and the sum of `1 − deg P/h` over the prime powers `P^i ∣ f` with `z < deg P < h` is below `b`, then `Ω(f) < b + n/h` | `LEAN` | `card_factors_lt`, `card_factors_le_three` (`WeightLemma.lean`) |
| C-058 | **The weighted-sieve inequality for an interval.** `A` of degree `n`, `h ≤ n`, `z ≤ h`, `y ≥ 1`, `b > 0`, `l` a list of the primes of degree `≤ z`. The number of `f = A + r`, `deg r < h`, with no prime factor of degree `≤ z` and `Ω(f) < b + n/y` is at least `q^h − ∑_{P ∈ l} q^(h − deg P)/G(⌊(h − deg P)/2⌋; the primes before P) − (1/b)·∑_{z < deg P < y} ∑_{i ≤ n} (1 − deg P/y)·B(P, i)`, where `B(P, i)` is Selberg's bound `q^(h − i·deg P)/G(⌊(h − i·deg P)/2⌋; l)` if `i·deg P ≤ h`, 1 if `h < i·deg P ≤ n`, and 0 beyond | `LEAN` | `factors_count` (`FactorsCount.lean`) |
| C-050 | The case of a block: `n = 2m`, `h = y = m`, `b = 2`, conclusion `Ω ≤ 3` | `LEAN` | `three_factors_count`, `exists_three_factors` (`FactorsCount.lean`) |
| C-062 | **The number of primes of each degree:** `∑_{d ∣ k} d·π(d) = q^k` for `k ≥ 1`; hence `d·π(d) ≤ q^d` | `LEAN` | `sum_divisors_primeCount`, `mul_primeCount_le` (`PrimeCount.lean`) |
| C-063 | Selberg's sum from below by Rankin's bound: with `V(S) = ∏_{i ∈ S}(1 − 1/norm(i))`, for every `v ≥ 1`: `V(S)·G(ξ; S) ≥ 1 − ∏_{i ∈ S}(1 + (v^(deg i) − 1)/norm(i))/v^(ξ+1)` | `LEAN` | `SelbergExact.one_sub_le_VV_mul_G` (`SelbergTail.lean`) |
| C-064 | Buchstab's sum against the product over the primes: if for each `k ≤ z` some `v ≥ 1` has `∏_{deg P ≤ k}(1 + (v^(deg P) − 1)/|P|)/v^(⌊(m−k)/2⌋+1) ≤ Θ_k < 1`, then Buchstab's sum over the primes of degree `≤ z` is at most `q^m·∑_{k ≤ z} (V(k−1) − V(k))/(1 − Θ_k)`, `V(k) = ∏_{deg P ≤ k}(1 − 1/|P|)` | `LEAN` | `buchSum_primeList_le` (`BuchstabBound.lean`) |
| C-065 | Selberg's sum from below by smooth polynomials: `G(ξ; S) ≥ ∑ 1/|n|` over the `n` of degree `≤ ξ` with all prime factors in `S`; and for `S` the primes of degree `≤ z`: `G(ξ; S) ≥ gam1(z, ξ) = ∑_{j ≤ ξ} max(0, 1 − ∑_{z < i ≤ j} 1/i)` | `LEAN` | `Fs_le_G`, `gam1_le_G` (`SmoothCount.lean`) |
| C-066 | **An analogue of Mertens' theorem for every `q` at once:** `V(z) ≥ exp(−(H_z + ε(q, z)))`, `H_z = 1 + 1/2 + … + 1/z`, `ε(q, z) = ∑_{d ≤ z} 2/(d·q^(d⌊z/d⌋))` | `LEAN` | `exp_le_Vq`, `sum_primeCount_pow_div` (`Mertens.lean`) |

## Open

| Statement | What is known |
|---|---|
| The conjecture (C-001) for one fixed odd `q` in all degrees | In the literature: for a fixed degree and `q ≥ q₀(degree)`, `q₀` not explicit (Bank, Bary-Soroker and Rosenzweig); for `q` above about `7101·p²` and large degree it follows from a theorem of Bagshaw. For small `q`, in particular every odd prime `q`, it appears to be open. `docs/literature.md` |
| Two factors in every block (`Ω ≤ 2`), the analogue of Chen's theorem | Over the integers, weighted sieves alone do not reach two prime factors at the length `√x`; Chen's theorem uses more |
