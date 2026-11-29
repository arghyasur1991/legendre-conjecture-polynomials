# Literature

What is known around the statements of this repository, which sources were used, and how closely each was
read. Searches were made on 28 and 29 November 2026; the public repositories on GitHub were searched on 29
November 2026.

**Read level.**

| Word | Meaning |
|---|---|
| `statement` | The statement was read in the paper itself |
| `summary` | Known through a summary of the text, with passages quoted in places. Not checked against the paper |
| `record` | Title, abstract or bibliographic record only |
| `not read` | Cited by others; the text was not available |

A source at `summary` or below is not used as a hypothesis of any proof here.

## Sources

| Source | What it gives | Regime | Read level | Bears on |
|---|---|---|---|---|
| A. Weil, 1948 | The Riemann Hypothesis for curves over finite fields | every `q` | `not read` | the conjecture: what Weil's bound gives and misses |
| D. Hayes, 1965 (as cited by Keating and Rudnick) | The characters of the group of intervals | every `q` | `not read` | the conjecture: the characters behind Weil's bound for intervals |
| J. Keating, Z. Rudnick, *The variance of the number of prime polynomials in short intervals and in residue classes*, IMRN 2014, arXiv 1204.0708 | §3.4–3.5: for a primitive even character `χ` modulo `Q`, `L(u, χ) = (1 − u)·L*(u, χ)` with `L*` of degree `deg Q − 2` and all inverse roots of modulus `√q` (Weil); (3.33): `|Ψ(n, χ)| ≤ (deg Q − 1)·q^(n/2)`. (4.12): the variance as a mean square over the classes. Thm 2.1: the variance tends to `q^(h+1)(n − h − 2)` | the bounds for every `q`; Thm 2.1 as `q → ∞`. No statement about empty intervals at fixed `q` | `summary` (first half quoted) | the conjecture: Weil's bound for intervals, which misses a block by the factor `m − 1` |
| E. Bank, L. Bary-Soroker, L. Rosenzweig, *Prime polynomials in short intervals and in arithmetic progressions*, Duke 2015, arXiv 1302.0625, Thm 2.3 | For fixed degree `k` there is `c(k)` with `|π_q(I; λ) − P(λ)·q^(m+1)| ≤ c(k)·q^(m+1/2)` for every interval `I = f + P_≤m`, `3 ≤ m < k` | `k` fixed, `q → ∞`; `c(k)` comes from the Lang–Weil estimates and is not explicit | `summary` (abstract, introduction, §2 and most of §3 quoted) | the conjecture: existence at the block length is known for `q ≥ q₀(degree)`, `q₀` unspecified |
| J. Keating, B. Rodgers, E. Roditty-Gershon, Z. Rudnick, *Sums of divisor functions in F_q[t] and matrix integrals*, arXiv 1504.07804, (1.21) | For `h > (1 − 1/k)·n − 1` the sum of `d_k` over every interval `I(A; h)` is exactly `q^(h+1)·C(n+k−1, k−1)` | every `q` | `summary` | C-002, C-003: exact counts of this kind are known next to the range used here |
| C. Bagshaw, *Bilinear Kloosterman sums in function fields and the distribution of irreducible polynomials*, Can. J. Math. 78 (2026), arXiv 2401.10399, Thm 2.5 | For coprime `a`, `F` (any modulus), `deg F = r ≤ ωn`: `∑_{deg x = n, x ≡ a (F)} Λ(x) = q^n/φ(F) + O(q^(n − r(1+δ)))` | `ω < 1/2 + 1/62`, `q > p²e²((16−ω)/(16−31ω))²` (about `7101·p²`) | `statement` | the conjecture: with the modulus `T^(m+1)` it gives it for such `q` and large degree. Not written out here |
| the same, Thms 2.2, 2.3 | `∑_{deg x < n, (x,F)=1} μ(x)·e_F(a·x̄) ≪ q^(n(1−δ))` for `n > r(1/2 + ε)`; and `≪ q^(15n/16 + εn) + q^(2n/3 + r/4 + εn)` | any modulus, every odd `q` | `statement` | two factors in every block: what a longer level of distribution would need |
| W. Sawin, M. Shusterman, *On the Chowla and twin primes conjectures over F_q[T]*, Annals 2022, arXiv 1808.04001 | Power savings for `μ` in progressions and short sums of characters, for `q` large against `p` | `p` odd, `q` fixed and large against `p` (in Thm 1.7: `q > p²e²(2/η − 1)²`) | `statement` (Thms 2.1, 4.5, Lemma 3.2); `summary` (the rest) | background to Bagshaw's theorem |
| Ruqing Chen, *The Geometry of Prime Vacuums* (v7) and a companion on exact verification, Zenodo 10.5281/zenodo.23185896, 10.5281/zenodo.23225896 (Oct 2026). Preprints, not peer reviewed | The intervals `{f² + s : deg s ≤ d}`, with `q^(d+1)` members (`q` blocks of this repository): an irreducible polynomial exists for `q ≥ d − 1` (Hayes characters and Weil); stated open for `q ≤ d − 2`; checked by computer for every `q` when `d ≤ 10`. The substitutions `t ↦ λt + b` are used to test one interval from each orbit, not as an argument for existence | every `q`; proved for `q ≥ d − 1` | `summary` (both texts) | the conjecture: the nearest work found on intervals between squares, one step longer than a block |
| Ruqing Chen, *Oppermann intervals in F_q[t]* (v2), Zenodo 10.5281/zenodo.24211741 (Nov 2026). Preprint, not peer reviewed | The sets `{f² + c·f + s : deg s < d}`, `c ∈ F_q`, each with `q^d` members: for `q` odd these are the blocks of this repository, for `q` even some of them. In characteristic 2 some hold no irreducible polynomial: for `d = 1` the one with `c = 0` (squares only); for `d = 2` exactly when `q = 2` or `q` is a power of 4; for `q = 2`, `d = 4`. The computations reported find no other for `q = 2`, `d ≤ 26`; `q = 4`, `d ≤ 13`; `q = 8`, `d ≤ 7`; `q = 16`, `d ≤ 5`, and none for `q = 3`, `d ≤ 16`; `q = 5`, `d ≤ 10`; `q = 7`, `d ≤ 9`; `q = 9`, `d ≤ 8`; `q = 11`, `d ≤ 7`; `q = 13`, `d ≤ 6` | every `q`; proofs in small degree, computation beyond | `record` (the summary in the author's repository `Ruqing1963/oppermann-function-fields` on GitHub) | the statement of the conjecture: it is false for `q` even (C-078 proves the case `d = 1`); for `q` odd the blocks of small degree are reported non-empty |
| Ruqing Chen, *Prime polynomials in Legendre intervals over F_{2^k}[t]*, parts II to IV, in the author's repositories on GitHub (`Ruqing1963/legendre-intervals-part2` to `-part4`, Oct and Nov 2026). Preprints, not peer reviewed | The variance of the number of irreducible polynomials across the intervals `{f² + s : deg s ≤ d}` in characteristic 2, and the Gauss sums behind it, for small `d` | `q` even | `record` (the summaries in the repositories) | the conjecture: statistics of the count, no statement that every interval is non-empty |
| Z. Gao, *Improved error bounds for the number of irreducible polynomials … with prescribed coefficients*, arXiv 2109.14154 (2021), Cor. 2 | With `ℓ` leading and `t` ending coefficients prescribed, `ℓ + t ≤ ⌈d/2⌉ − 1`: the count is at least `q^d/(|E|·d) − (ℓ+t+1)·q^(d/2)/d`. So existence for `ℓ < n/2 − log_q(ℓ+1)`: never exactly half | every `q`, explicit | `summary` (§1 to §3 quoted) | the conjecture: the explicit literature stops just short of half of the coefficients |
| S. Fan, W. Han, *p-adic formal series and primitive polynomials over finite fields*, Proc. AMS 132 (2004) | The first `⌊(n−1)/2⌋` coefficients of a primitive polynomial can be prescribed for `q > C(n)`, `C(n)` not explicit | `q > C(n)` | `record` | the conjecture: half of the coefficients for large `q` |
| A. Tuxanidy, Q. Wang, *Irreducible polynomials with prescribed sums of coefficients*, arXiv 1605.00351, introduction | Reports results of Ren and of Han: the first `⌊n/2⌋` coefficients can be prescribed "for sufficiently large `q` (depending on `n`)" | `q ≥ q₀(n)`, `q₀` not given | `summary` of the introduction. Ren's and Han's papers: `not read` | the conjecture: existence at the block length for large `q` is known; an explicit threshold was not found |
| J. Ha, *Irreducible polynomials with several prescribed coefficients*, FFA 40 (2016), arXiv 1601.06867 | Any `r` positions prescribed: `r ≤ n/4 − log_q n − 1` for `n ≥ 8`, `q ≥ 16`; smaller ranges for every `q` | explicit, fixed `q` | `summary` | far from half |
| Chen Jingrun, *On the distribution of almost primes in an interval*, Sci. Sinica 18 (1975) | For large `x` the interval `[x − x^(1/2), x]` holds an integer with at most two prime factors | integers | `record` | the model for two factors at Legendre's length |
| M. Car, *Le théorème de Chen pour F_q[X]*, Dissertationes Math. 223 (1984) | Main theorem: for `q ≠ 2`, every polynomial of large enough degree `m` is a sum `P + Q` with `P` irreducible of degree at most `m` and `Q` irreducible or a product of two irreducibles (for `q = 2`: the "even" polynomials). Chapter II: upper and lower bounds of Selberg's sieve for the sets `{M − P : P irreducible of degree k}`, whose counts of multiples carry a remainder of size about `q^(k/2)` (Weil); Chapter IV: Chen's weights for those sets. The proofs of the sieve bounds are not given: they are said to follow the classical ones | large degree | `statement` (the introduction, Theorem II.B.1 and Proposition IV.A.1 read in the monograph; the rest by its table of contents) | a weighted sieve over `F_q[X]` is in print, for sums, with remainder terms. Nothing on short intervals |
| W. A. Webb, *Sieve methods for polynomial rings over finite fields*, J. Number Theory 16 (1983) | Selberg's upper-bound sieve for a finite set of polynomials sifted by residue classes, with remainder terms `R_D` (Thm 1), and a lower-bound form called not effective for applications (Thm 2). Applications: an upper bound of Brun–Titchmarsh type for irreducibles in an arithmetic progression (Thm 3; there the remainders are at most 1), an analogue of Brun's theorem for pairs `P`, `P + K` (Thm 4). A large sieve (Thm 5) with applications (Thms 6, 7; primitive roots) | every `q` | `statement` (the whole paper, in a text layer that has lost most displayed formulas) | the sieve of C-054 is classical. No statement on short intervals or on polynomials with few factors |
| O. Gorodetsky, *Uniform estimates for smooth polynomials over finite fields*, arXiv 2203.04657, Prop. 1.5 | For `n ≥ m ≥ 1` and every `q`: the probability that a polynomial of degree `n` is `m`-smooth is at least the probability that a permutation of `n` points has no cycle longer than `m`, and exceeds it by at most `C/(m·q^⌈(m+1)/2⌉)` | every `q` | `summary` (introduction quoted) | a sharper form of the lower bound for Selberg's sums than the one used here (`gam1_le_G`) |
| B. Rodgers, *The covariance of almost-primes in F_q[T]*, arXiv 1311.4905 | The covariance of counts of almost-primes in short intervals | `q → ∞` | `summary` | no statement about every interval |

## What was looked for and not found

"Not found" means: not found in the searches and readings above. It does not mean new.

- **The conjecture for a fixed odd `q` in all degrees.** Not found proved for any `q`. For `q` above about
  `7101·p²` and large degree it follows from Bagshaw's Theorem 2.5; the paper does not state it. For small `q`,
  in particular for every odd prime `q`, it appears to be open. For `q` even the statement is false in small
  degrees (C-078, and Chen's preprint on Oppermann intervals).
- **Three factors in every block, or an almost-prime in every short interval over `F_q[t]` at any
  length.** Not found stated, in the literature or in a public repository on GitHub (the repositories found on
  the conjecture over `F_q[t]` are Chen's, above; none has a sieve or a statement on polynomials with few
  factors). The published work on almost-primes in short intervals over `F_q[t]` is
  statistical. The method is classical (Webb, Car, and the weighted sieve over the integers). Neither Webb's
  paper nor Car's monograph has a statement on short intervals: Webb sieves arithmetic progressions and pairs
  `P`, `P + K`; Car sieves the sets `{M − P}`, with remainder terms.
- **The exact counts C-002, C-003 and the identity C-005.** Next to a known fact (Keating, Rodgers,
  Roditty-Gershon and Rudnick, (1.21)). They are presumably known.
