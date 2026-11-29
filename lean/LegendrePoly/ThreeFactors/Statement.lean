import Mathlib

/-!
# Three factors in every block: the statement

The two statements of the theorem in terms of Mathlib alone: that such a polynomial exists, and how many there
are. Nothing of this library is imported, so that the statements can be read and checked on their own. They are
proved in `Theorem.lean` (`LegendrePoly.three_factors_in_every_block_statement`,
`LegendrePoly.three_factors_count_statement`).
-/

namespace LegendrePoly

open Polynomial UniqueFactorizationMonoid

open scoped Classical

/-- For every finite field `F`, every `m ≥ 1` and every monic polynomial `A` of degree `2m` over `F`, there is a
polynomial `r` of degree less than `m` such that `A + r` is monic of degree `2m` and has at most three
irreducible factors, counted with multiplicity. -/
def ThreeFactorsInEveryBlock : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m : ℕ), 1 ≤ m → ∀ A : F[X], A.Monic → A.natDegree = 2 * m →
    ∃ r : F[X], r.degree < (m : WithBot ℕ) ∧ (A + r).Monic ∧ (A + r).natDegree = 2 * m ∧
      (normalizedFactors (A + r)).card ≤ 3

/-- **How many.** For every finite field `F` with `q` elements, every `m ≥ 1` and every monic polynomial `A` of
degree `2m` over `F`: among the `q ^ m` polynomials `r` of degree less than `m`, at least `q ^ m / (7 m)` are
such that `A + r` has at most three irreducible factors, counted with multiplicity. (Written without division:
`q ^ m ≤ 7 * m * (their number)`.) -/
def ThreeFactorsCountInEveryBlock : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m : ℕ), 1 ≤ m → ∀ A : F[X], A.Monic → A.natDegree = 2 * m →
    Fintype.card F ^ m ≤
      7 * m * Set.ncard {r : F[X] | r.degree < (m : WithBot ℕ) ∧ (normalizedFactors (A + r)).card ≤ 3}

end LegendrePoly
