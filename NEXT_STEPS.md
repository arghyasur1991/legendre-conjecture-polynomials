# What is open

State after milestone 1 (29 November 2026): three factors in every block, with at least `q^m/(7m)` such
polynomials, is a theorem of Lean. Two problems are open.

## 1. Two factors in every block

Every block holds a polynomial with at most two irreducible factors: the analogue of Chen's theorem.

- The weights used for three factors do not give it, and the best known weighted sieves over the integers stop
  short of two prime factors at the length `√x` as well.
- A proof for large degree would need more than the exact counts: a level of distribution beyond `m`, through
  bilinear sums of Kloosterman type, together with a sieve at its limit.

## 2. The conjecture for a fixed odd `q`

- What is known is in the literature (`common/docs/literature.md`): the conjecture for a fixed degree when `q`
  is large enough, with a threshold that is not explicit in the sources read (Bank, Bary-Soroker and
  Rosenzweig); and, from a theorem of Bagshaw, for `q` above about `7101·p²` and large degree. For small `q`, in
  particular for every odd prime `q`, no proof was found.
- Sieves of the kind used for three factors cannot give primes (parity).
