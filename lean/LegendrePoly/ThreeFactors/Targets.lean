import LegendrePoly.Common.FactorsCount

/-!
# The target, stated in Lean

The target statement as a Lean proposition, and the numerical statement that it reduces to.

* `ThreeFactorsTarget`: every block of every degree over every finite field holds a polynomial with at most three
  irreducible factors. Proved: `threeFactorsTarget` and, in plain terms, `three_factors_in_every_block`, both
  in `Theorem.lean`.
* `ThreeFactorsPositivity`: the statement the target reduces to: the bound of `three_factors_count` is positive
  for a suitable `z`, for every field and every `m`. Proved: `threeFactorsPositivity`.
* `threeFactorsTarget_of_positivity`: the target follows from it.
* `ThreeFactorsCountBound`: the same bound is at least `q ^ m / (7 m)`. Proved: `threeFactorsCountBound`. It
  gives the positivity (`threeFactorsPositivity_of_countBound`) and the count of the theorem.
-/

namespace LegendrePoly

open Polynomial Finset UniqueFactorizationMonoid

open scoped Classical

noncomputable section

/-- **Target.** For every finite field `F`, every `m ≥ 1` and every monic `A` of degree `2m`,
the block `{A + r : deg r < m}` holds a polynomial with at most three irreducible factors, counted with
multiplicity. -/
def ThreeFactorsTarget : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m : ℕ) (A : F[X]), 1 ≤ m → A.Monic → A.natDegree = 2 * m →
    ∃ f ∈ block A m, (normalizedFactors f).card ≤ 3

/-- **The positivity that the target reduces to:** for every field and every `m ≥ 1` there are a `z < m` and a list of
the monic irreducible polynomials of degree at most `z` for which the bound of `three_factors_count` is
positive. -/
def ThreeFactorsPositivity : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m : ℕ), 1 ≤ m →
    ∃ z, z < m ∧ ∃ l : List F[X], (∀ P, P ∈ l ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z) ∧
      0 < (Fintype.card F : ℝ) ^ m - buchSum (buchBound m) [] l -
        (1 / 2) * ∑ P ∈ midPrimes z m, ∑ i ∈ Finset.Icc 1 (2 * m),
          wgt m P.natDegree * powBound m (2 * m) l P i

/-- **The count that the bound gives:** for every field and every `m ≥ 1` there are a `z < m` and a list of the
monic irreducible polynomials of degree at most `z` for which the bound of `three_factors_count` is at least
`q ^ m / (7 m)`. -/
def ThreeFactorsCountBound : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (m : ℕ), 1 ≤ m →
    ∃ z, z < m ∧ ∃ l : List F[X], (∀ P, P ∈ l ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z) ∧
      (Fintype.card F : ℝ) ^ m ≤ 7 * (m : ℝ) *
        ((Fintype.card F : ℝ) ^ m - buchSum (buchBound m) [] l -
          (1 / 2) * ∑ P ∈ midPrimes z m, ∑ i ∈ Finset.Icc 1 (2 * m),
            wgt m P.natDegree * powBound m (2 * m) l P i)

/-- The positivity follows from the count. -/
theorem threeFactorsPositivity_of_countBound (h : ThreeFactorsCountBound) : ThreeFactorsPositivity := by
  intro F _ _ m hm
  obtain ⟨z, hz, l, hl, hge⟩ := h F m hm
  refine ⟨z, hz, l, hl, ?_⟩
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) ^ m := by
    have : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
    positivity
  have hm0 : (0 : ℝ) ≤ 7 * (m : ℝ) := by positivity
  by_contra hc
  have := mul_nonpos_of_nonneg_of_nonpos hm0 (not_lt.1 hc)
  linarith

/-- The polynomials `r` of degree below `m` with a property of `A + r`, counted: they correspond to the members
of the block around `A` with that property. -/
theorem ncard_setOf_add {F : Type} [Field F] [Fintype F] (A : F[X]) (m : ℕ) (p : F[X] → Prop)
    [DecidablePred p] :
    Set.ncard {r : F[X] | r.degree < (m : WithBot ℕ) ∧ p (A + r)} = ((blockF A m).filter p).card := by
  have hset : (fun r : F[X] => A + r) '' {r : F[X] | r.degree < (m : WithBot ℕ) ∧ p (A + r)} =
      (((blockF A m).filter p : Finset F[X]) : Set F[X]) := by
    ext f
    simp only [Set.mem_image, Set.mem_setOf_eq, Finset.coe_filter, mem_blockF, mem_block]
    constructor
    · rintro ⟨r, ⟨hr, hp⟩, rfl⟩
      exact ⟨by rwa [add_sub_cancel_left], hp⟩
    · rintro ⟨hf, hp⟩
      exact ⟨f - A, ⟨hf, by rwa [add_sub_cancel]⟩, add_sub_cancel _ _⟩
  rw [← Set.ncard_image_of_injective _ (add_right_injective A), hset, Set.ncard_coe_finset]

/-- The target follows from the positivity of the bound. -/
theorem threeFactorsTarget_of_positivity (h : ThreeFactorsPositivity) : ThreeFactorsTarget := by
  intro F _ _ m A hm hA hAd
  obtain ⟨z, hz, l, hl, hpos⟩ := h F m hm
  obtain ⟨f, hf, _, hcard⟩ := exists_three_factors A hm hA hAd hz l hl hpos
  exact ⟨f, hf, hcard⟩

end

/-! The axioms used: the standard three only. -/
#print axioms threeFactorsTarget_of_positivity
#print axioms ncard_setOf_add

end LegendrePoly
