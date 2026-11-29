# The proof of "three factors in every block", as formalized

This note gives the proof of the theorem in mathematical terms, step by step, with the name of the Lean
declaration that proves each step. Every statement here is in Lean (`../../lean/LegendrePoly/`, folders `Common` and `ThreeFactors`); the note adds
nothing to what Lean checks. For the guide to the files see `../../lean/README.md`.

> **Theorem.** Let `F` be a finite field with `q` elements, `m ≥ 1`, and `A ∈ F[t]` monic of degree `2m`. Some
> member of the block `J = {A + r : deg r < m}` is a product of at most three irreducible polynomials, counted
> with multiplicity. At least `q^m/(7m)` of the `q^m` members are such.
>
> Lean: `three_factors_in_every_block`, `three_factors_count_in_every_block` (`Theorem.lean`); the statements
> alone, with Mathlib only: `Statement.lean`.

**Notation.** Polynomials are monic. `|d| = q^(deg d)`. A *prime* is a monic irreducible polynomial; `π(k)` is
the number of primes of degree `k`. `X = q^m` is the size of a block. `Ω(f)` is the number of prime factors of
`f` with multiplicity. For a finite set `S` of primes and an integer `ξ ≥ 0`,

    G(ξ; S) = ∑ 1/φ(d)   over the squarefree d with all prime factors in S and deg d ≤ ξ,   φ(d) = ∏_{P ∣ d} (|P| − 1).

`H_z = 1 + 1/2 + … + 1/z`. `S_z` is the set of primes of degree at most `z`, and `V(z) = ∏_{P ∈ S_z} (1 − 1/|P|)`.

## 1. The exact count

**(E)** For every `d` of degree at most `m`, exactly `X/|d|` members of the block are multiples of `d`.

The members of the block divisible by `d` are the `d·(A div d + e)` with `deg e < m − deg d`.
Lean: `mem_block_and_dvd_iff`, `card_filter_dvd_blockF`.

Everything below rests on (E). It is the reason there are no remainder terms anywhere.

## 2. Selberg's sieve without a remainder

**Lemma 1.** Let `d₀` have degree `δ`, let `S` be a finite set of primes and `ξ ≥ 0` with `δ + 2ξ ≤ m`. Then

    #{ f ∈ J : d₀ ∣ f, and no prime of S divides f/d₀ } · G(ξ; S) ≤ X/|d₀|.

*Proof.* For real numbers `λ_d` (`d` squarefree with prime factors in `S`, `deg d ≤ ξ`, `λ_1 = 1`) the indicator
of "no prime of `S` divides `c`" is at most `(∑_{d ∣ c} λ_d)²`. Sum over `c = f/d₀`: by (E), which applies because
`deg(d₀·[d₁, d₂]) ≤ δ + 2ξ ≤ m`, the count is at most `(X/|d₀|)·∑ λ_{d₁}λ_{d₂}/|[d₁, d₂]|`, exactly. The minimum of
this quadratic form under `λ_1 = 1` is `1/G(ξ; S)`. ∎

Lean: `SelbergExact.card_sifted_mul_G_le` (for an abstract finite set with exact counts; the optimal weights
are written down and the sum of their squares is computed, `sum_Z_sq`), and `selberg_block` for a block.

## 3. The members of a block without small prime factors

**Lemma 2 (Buchstab's identity).** Let `P₁, P₂, …, P_N` be the primes of degree at most `z`, in any order. Then

    #{ f ∈ J : no P_i divides f }  ≥  X − ∑_i (X/|P_i|) / G(⌊(m − deg P_i)/2⌋; {P_1, …, P_{i−1}}).

*Proof.* Sort the members that some `P_i` divides by the first such `i`; Lemma 1 with `d₀ = P_i` bounds each
class. ∎

Lean: `card_sift_ge` (the identity for any finite set and any list), `rough_count_ge`. The sum on the right is
`buchSum (buchBound m) [] l` for the list `l`.

## 4. The weight, and the inequality

For an integer `0 ≤ z < m` and `f ∈ J` put

    W(f) = 1[f has no prime factor of degree ≤ z] · ( 1 − ½·∑ (1 − deg P/m) ),

the sum over the pairs `(P, i)` with `P` a prime, `z < deg P < m`, `i ≥ 1` and `P^i ∣ f`.

**Lemma 3.** If `W(f) > 0` then `Ω(f) ≤ 3`.

*Proof.* Over all pairs `(P, i)` with `P^i ∣ f`, the sum of `1 − deg P/m` is `Ω(f) − deg f/m = Ω(f) − 2`. Pairs
with `deg P ≥ m` contribute at most 0, and there are none with `deg P ≤ z`. So `Ω(f) − 2 < 2`. ∎

Lean: `card_factors_lt` (for any degree and level), `card_factors_le_three`.

**Theorem 4 (the inequality).** For every `0 ≤ z < m` and every list `l` of the primes of degree at most `z`:

    #{ f ∈ J : Ω(f) ≤ 3 }  ≥  X − ∑_i (X/|P_i|)/G(⌊(m − deg P_i)/2⌋; {P_1 … P_{i−1}})
                              − ½·∑_{z < deg P < m} ∑_{i=1}^{2m} (1 − deg P/m)·B(P, i),

where `B(P, i) = (X/|P|^i)/G(⌊(m − i·deg P)/2⌋; S_z)` if `i·deg P ≤ m`, `B(P, i) = 1` if `m < i·deg P ≤ 2m`, and
`B(P, i) = 0` otherwise.

*Proof.* The left side is at least `∑_J W` by Lemma 3 (and `W ≤ 1`). The first two terms bound the number of
members without prime factors of degree `≤ z` from below (Lemma 2). For the last: if `f` has no prime factor of
degree `≤ z`, neither has `f/P^i`; Lemma 1 with `d₀ = P^i` gives `B(P, i)` when `i·deg P ≤ m`, and a block holds
at most one multiple of a polynomial of degree above `m`. ∎

Lean: `factors_count` (for an interval `{A + r : deg r < h}` of any degree `n ≥ h`, any level `y` and any
`b > 0`, with the conclusion `Ω(f) < b + n/y`), and `three_factors_count`, its case `n = 2m`, `h = y = m`, `b = 2`.

So the number of members with `Ω ≤ 3` is at least the right side, for every `z < m`. The rest of the proof
shows that for one `z` the right side is at least `X/(7m)`. That statement is `ThreeFactorsCountBound`
(`Targets.lean`); it gives the count (`three_factors_count_in_every_block`) and, since `X/(7m) > 0`, the
existence (`ThreeFactorsPositivity`, `threeFactorsTarget_of_positivity`).

## 5. Three facts about the primes

**Lemma 5 (the number of primes).** `∑_{d ∣ k} d·π(d) = q^k` for `k ≥ 1`. Hence `d·π(d) ≤ q^d`.

*Proof.* Every `f` of degree `k` has `k = ∑ deg P` over the pairs `(P, i)` with `P^i ∣ f`. Sum over all `f` and
count the multiples of `P^i`. ∎ Lean: `sum_divisors_primeCount`, `mul_primeCount_le`.

**Lemma 6 (the product over the primes).** `V(z) ≥ exp(−(H_z + ε(q, z)))`, with
`ε(q, z) = ∑_{d ≤ z} 2/(d·q^(d⌊z/d⌋))`.

*Proof.* `−log V(z) = ∑_{d ≤ z} π(d)·(−log(1 − q^(−d)))`. Cut the logarithmic series after `⌊z/d⌋` terms. The
main part regroups by `N = d·i ≤ z` into `∑_{N ≤ z} (1/(N q^N))·∑_{d ∣ N} d·π(d) = H_z`, exactly, by Lemma 5;
the rest is at most `ε(q, z)`. ∎ Lean: `sum_primeCount_pow_div`, `neg_log_Vq_le`, `exp_le_Vq`.

**Lemma 7 (Selberg's sums from below).**

1. (Rankin.) For every `v ≥ 1`: `V(S)·G(ξ; S) ≥ 1 − ∏_{P ∈ S} (1 + (v^(deg P) − 1)/|P|) / v^(ξ+1)`.
   Lean: `SelbergExact.one_sub_le_VV_mul_G`.
2. (Smooth polynomials.) `G(ξ; S) ≥ ∑ 1/|n|` over the `n` of degree `≤ ξ` all of whose prime factors lie in `S`.
   For `S = S_z`, a polynomial of degree `j` that is not counted has a prime factor of some degree `i` with
   `z < i ≤ j`, so

       G(ξ; S_z) ≥ gam1(z, ξ) := ∑_{j=0}^{ξ} max(0, 1 − ∑_{i=z+1}^{j} 1/i).

   Lean: `Fs_le_G`, `gam1_le_G`.

## 6. The chain

**Theorem 8.** Let `2 ≤ Q ≤ q` and `z < m`. For each `k` with `1 ≤ k ≤ z` let `v_k ≥ 1` and `Θ_k < 1` satisfy

    exp(∑_{j=1}^{k} (v_k^j − 1)/j) / v_k^(⌊(m−k)/2⌋ + 1)  ≤  Θ_k,

and let `g` be a function with `0 < g(ξ) ≤ gam1(z, ξ)`. Put

    D_k = ∑_{d=k}^{z} (1/d)·(1 + 1/(Q^d − 1)),          R  = ∑_{k=1}^{z} (1/k)·exp(D_k)·Θ_k/(1 − Θ_k),
    K1  = ½·∑_{z<k<m} (1/k)(1 − k/m)·∑_{i ≥ 1, ik ≤ m} Q^(−(i−1)k) / g(⌊(m − ik)/2⌋),
    N   = ½·∑_{z<k<m} (1/k)(1 − k/m)·(⌊2m/k⌋ − ⌊m/k⌋) / Q^(m−k).

If `E = exp(−(H_z + ε(Q, z)))·(1 − R) − K1 − N` is positive, the right side of Theorem 4 is at least `X·E` (with
the primes of degree `≤ z` listed by increasing degree).

*Proof.* *The last term of Theorem 4.* Group the primes by degree `k`, use `π(k) ≤ q^k/k` (Lemma 5),
`G(·; S_z) ≥ g` (Lemma 7.2) and `Q ≤ q`: the term is at most `X·(K1 + N)`. Lean: `mid_le`.

*Buchstab's sum.* Let `P` have degree `k`, and let `S_P` be the set of primes before it. By Lemma 7.1, and
because Rankin's product over `S_P ⊆ S_k` is at most `exp(∑_{j ≤ k} π(j)(v^j − 1)/q^j) ≤ exp(∑_{j ≤ k} (v^j − 1)/j)`:
`V(S_P)·G ≥ 1 − Θ_k`, so the term of `P` is at most `(X/|P|)·V(S_P)/(1 − Θ_k)`. Inside one degree the numbers
`V(S_P)/|P|` are the successive drops of `V`, so the terms of degree `k` add up to at most
`X·(V(k−1) − V(k))/(1 − Θ_k)`. Lean: `buchSum_block_le`, `buchSum_primeList_le`, `rankin_prod_le`.

Now `∑_k (V(k−1) − V(k)) = 1 − V(z)`, and `1/(1 − Θ) = 1 + Θ/(1 − Θ)`, so

    X − (Buchstab's sum)  ≥  X·( V(z) − ∑_k (V(k−1) − V(k))·Θ_k/(1 − Θ_k) ).

By Bernoulli's inequality `V(k−1) − V(k) ≤ V(k−1)·π(k)/q^k ≤ V(k−1)/k`, and
`V(k−1) ≤ V(z)·exp(D_k)` because `(1 − x)·e^(x/(1−x)) ≥ 1`. Hence `X − (Buchstab's sum) ≥ X·V(z)·(1 − R)`.
Lean: `Vq_sub_le`, `Vq_le_mul_exp`, `buchSum_le_Vq`.

Finally `V(z) ≥ exp(−(H_z + ε(q, z))) ≥ exp(−(H_z + ε(Q, z)))` by Lemma 6. ∎

Lean: `chain_ge_g` (and `chain_pos_g` for the positivity alone); `chain_ge` is the case `g = gam1(z, ·)`.

## 7. The bound `X/(7m)`: five cases

Lean: `threeFactorsCountBound` (`Theorem.lean`). In each case the right side of Theorem 4 is shown to be at
least `X/(7m)` for one `z`.

### 7.1 `m = 1`

Take `z = 0`. There is nothing to sieve and no prime of degree strictly between 0 and 1: the right side of
Theorem 4 is `q = X`.

### 7.2 `q = 2, 3, 4` and `2 ≤ m ≤ 29`: the exact chain

For these fields the bounds of Theorem 8, which hold for every `q ≥ Q` at once, are too weak at small `m`. The
right side of Theorem 4 is bounded instead with the true numbers of primes of degree `≤ z`.

- For a prime `P ∉ S`: `G(ξ; S ∪ {P}) ≥ G(ξ; S) + G(ξ − deg P; S)/(|P| − 1)` (the second term absent if
  `deg P > ξ`). Applied one prime at a time, starting from `G(ξ; ∅) = 1`, this gives rational lower bounds for
  every Selberg sum that occurs: for the primes of degree `< k` together with `i` primes of degree `k`.
  Lean: `G_insert_ge`, `addPrimes_le_G`.
- So Buchstab's sum, prime by prime, and the last term of Theorem 4 (with `π(k) ≤ q^k/k` for `z < k < m`) are
  bounded by rational numbers that depend on `q`, `m`, `z` and `π(1), …, π(z)` only: the right side of
  Theorem 4 is at least `X·c` for an explicit rational `c`.
  Lean: `buchSum_block_exact`, `exact_G_and_buch`, `exact_chain_ge`.
- `π(1), …, π(4)` follow from Lemma 5: for `q = 2` they are `2, 1, 2, 3`; for `q = 3`: `3, 3, 8`; for `q = 4`:
  `4, 6`. Lean: `primeCount_eq_pcTwo`, `primeCount_eq_pcThree`, `primeCount_eq_pcFour`.
- With `z` between 0 and 4 (the function of `m` in `SmallFields.lean`) the number `c` satisfies `7m·c ≥ 1` in
  all `3 × 28` cases (the least value of `m·c` is `1/4`, at `q = 2`, `m = 3`). Lean's kernel evaluates the 84
  rational numbers: `cert_two`, `cert_three`, `cert_four`, `smallField_ge`.

### 7.3 Certificates: `q ≥ 5` for `2 ≤ m ≤ 29`, and every `q` for `30 ≤ m ≤ 359`

Theorem 8 is applied with `Q = 5` in the first range and `Q = 2` in the second, for one `z` and one family of
rational `v_k` for each `m`. Its hypothesis is an inequality between real numbers with exponentials. It is
reduced to rational arithmetic as follows.

- **The exponential.** From `1 + t ≤ e^t` alone: `e^(x/2^s) ≤ 1/(1 − x/2^s)` for `x < 2^s`, and squaring `s`
  times gives `e^x`. After each squaring the number is rounded *up* to a multiple of `1/D`. This defines a
  rational `expUp(x) ≥ e^x`. Here `s = 22`, `D = 10^15`. Lean: `exp_le_expUp`.
- **Every other quantity** is replaced by a rational bound on the safe side, rounded to multiples of `1/D`
  where sizes would grow: `gamLow ≤ gam1`, `DkUp ≥ D_k`, `SkUp ≥ ∑ (v^j − 1)/j`, `Θ_k := ThQ` (rational),
  `RUp ≥ R`, `K1Up ≥ K1`, `NUp ≥ N`.
- **`CertOK s D Q m z v`** is the conjunction of the side conditions (`z < m`, `v_k ≥ 1`, `Θ_k < 1`, the
  arguments of `expUp` below `2^s`) and `7m·PhiLow ≥ 1`, where
  `PhiLow = (1/expUp(H_z + ε(Q, z)))·(1 − RUp) − K1Up − NUp ≤ E`. It is a decidable statement about rational
  numbers. Lean: `chain_cert_ge` proves that `CertOK` implies the bound `X/(7m)`.
- **The parameters.** `z = ⌊(m + 2)/8⌋` for `m ≥ 30`, and `z = 0, 1, 2, 3, 4` on `m ≤ 8`, `≤ 11`, `≤ 20`, `≤ 27`,
  `≤ 29` for `Q = 5`. `v_k = n/1024` with the integers `n` in `CertData.lean`, one list for each `z`.
- **The check.** `cert_five` and `certs_all`: the kernel evaluates `CertOK` for each of the 358 values of `m`
  (`decide +kernel`). The smallest value of `m·PhiLow` is about `0.155`, at `m = 8` in the first range; in the
  second range it is about `0.246`, at `m = 37`. The constant 7 is the least integer above `1/0.155`.

The lists of `v_k` are found by `tools/chain_certificates.py` in floating point. Nothing depends on how they
were found: any `v_k ≥ 1` for which the kernel accepts `CertOK` would do.

### 7.4 Every `q`, `m ≥ 360`: a general sieving limit

Take `Q = 2` and `z = ⌊m/9⌋`, so `z ≥ 40` and `9z ≤ m ≤ 9z + 8`. Theorem 8 is applied with
`v_k = 4^(1/k)`. Four estimates, each for every `z ≥ 40`:

1. **The main term.** `exp(−(H_z + ε(2, z))) ≥ 0.5544/z`. The number `e^(−H_z)·z` does not decrease with `z`
   (because `e^(−1/(z+1)) ≥ 1 − 1/(z+1)`); at `z = 40` it is at least `0.5545` (by `expUp` and the kernel); and
   `ε(2, z) ≤ 10^(−4)`. Lean: `V_ge`.
2. **Rankin's quantity.** For `v ≥ 1` the numbers `(v^j − 1)/j` do not decrease with `j`, so
   `∑_{j ≤ k} (v^j − 1)/j ≤ v^k − 1 = 3`. With `n_k = ⌊(⌊9z/k⌋ − 1)/2⌋` one has `k·n_k ≤ ⌊(m − k)/2⌋ + 1`, hence
   the hypothesis of Theorem 8 with `Θ_k = e³/4^(n_k)`. Lean: `rankin_root`, `nk_mul_le`.
3. **The remainder.** `R ≤ 0.0524`. For `z/2 < k ≤ z`: `exp(D_k) ≤ 1.00001·z/(k − 1)`, and
   `∑ 1/(k(k−1))` telescopes; `n_k ≥ 4` there, and `n_k ≥ 5` for `k ≤ 9z/11`. For `k ≤ z/2`: `n_k ≥ 8` and
   `Θ_k·(z/k)² ≤ e³·361/(81·65536)`, because `(2n + 3)²·65536 ≤ 361·4^n` for `n ≥ 8`. Lean: `Rsum_le`.
4. **The penalty.** `K1 ≤ ½·(T + m²/2^z)`, where `T` is the sum of the terms with `i = 1`
   (`K1_le_Tsum`), and `T ≤ 0.9030/z` (`Tsum_le`). The sum over `z < k < m` is cut into eight ranges
   according to the size of `ξ = ⌊(m − k)/2⌋` against `z`:

   | Range of `ξ` | Lower bound used for `gam1(z, ξ)` | Bound for the range, times `z` |
   |---|---|---|
   | `ξ < z` | `gam1 = ξ + 1` (exactly) | `4/63` |
   | `z ≤ ξ < ⌈5z/4⌉` | `z` | `0.02350` |
   | `⌈5z/4⌉ ≤ ξ < ⌈3z/2⌉` | `1.2206·z` | `0.02493` |
   | `⌈3z/2⌉ ≤ ξ < ⌈7z/4⌉` | `1.3910·z` | `0.02781` |
   | `⌈7z/4⌉ ≤ ξ < 2z` | `1.5191·z` | `0.03199` |
   | `2z ≤ ξ < ⌈9z/4⌉` | `1.6136·z` | `0.03764` |
   | `⌈9z/4⌉ ≤ ξ < ⌈5z/2⌉` | `1.6730·z` | `0.04539` |
   | `ξ ≥ ⌈5z/2⌉` | `1.70825·z` | `0.6482` |

   The lower bounds are `gam1(z, ξ) ≥ (2ρ − 1 − ρ·log ρ)·z` for `ξ ≥ ρz`. They follow from
   `∑_{z < i ≤ j} 1/i ≤ log(j/z)`, the inequality `gam1(z, t) ≥ 2(t+1) − z − (t+1)·log((t+1)/z)` (induction on
   `t`), the monotonicity of `x ↦ 2x − x·log(x/z)` while `x ≤ ez`, and numerical bounds for `log(5/4)`,
   `log(3/2)`, `log(7/4)`, `log 2` from the exponential series. Lean: `gam1_ge_of_ratio` (`LargeGam.lean`).
   In the six middle ranges every term is bounded by the largest (`block_le`); in the last range the sum of
   `1/k` is bounded by a logarithm (`top_le`); in the first, `(1/k)(1 − k/m)/(ξ + 1) ≤ 2/(km)` (`last_le`).

   And `N ≤ 8/m² + m²/2^(z+2)`: for `k ≥ m/2` at most two powers `P^i` have degree between `m` and `2m`, and
   `∑ j/2^j ≤ 2`; for `k < m/2` the power of 2 is at least `2^(z+2)`. Lean: `Nst_le`.

Together, with `m²/2^z ≤ 0.001/z` and `8/m² ≤ (8/3240)/z`:

    E  =  exp(−(H_z + ε))·(1 − R) − K1 − N  ≥  ( 0.5544·(1 − 0.0524) − 0.4515 − 0.0025 − 0.00075 )/z  ≥  0.070/z,

and `0.070/z ≥ 1/(7m)` because `m ≥ 9z`. Lean: `large_expr_ge`, `largeM_ge`.

## 8. What is trusted

- Lean's kernel, and the three standard axioms `propext`, `Classical.choice`, `Quot.sound`.
- Not trusted: the programs in `tools/` of this topic. They choose parameters; the kernel checks the resulting statements.
- `decide +kernel` asks the kernel to evaluate a decidable proposition by reduction. No compiled code is
  involved (`native_decide` is not used).
