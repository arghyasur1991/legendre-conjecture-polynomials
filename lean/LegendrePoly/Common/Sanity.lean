import LegendrePoly.Common.Basic

/-!
# Checks on the statement of the conjecture

Two facts about `Conjecture` of `Basic.lean`, both proved outright.

- **It is not vacuous** (`conjecture_zmod3_degree_one`). The smallest instance over `ZMod 3`: for every monic
  `g` of degree 1 the polynomial `g ^ 2 + 1` is irreducible. So the quantifiers are the intended ones.
- **It is false in characteristic 2** (`not_conjecture_of_char_two`, claim C-078 of `common/CLAIMS.md`). Over
  a finite field of characteristic 2 every polynomial `X ^ 2 + c` is a square, so the block around `X ^ 2` with
  `m = 1` holds no irreducible polynomial. The conjecture is therefore stated for fields with an odd number of
  elements.
-/

namespace LegendrePoly

open Polynomial

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- The case `m = 1` of the conjecture over the field with three elements. -/
theorem conjecture_zmod3_degree_one (g : (ZMod 3)[X]) (hg : g.Monic) (hg1 : g.natDegree = 1) :
    ∃ r : (ZMod 3)[X], r.degree < ((1 : ℕ) : WithBot ℕ) ∧ Irreducible (g ^ 2 + r) := by
  refine ⟨1, by simp, ?_⟩
  have hg2 : (g ^ 2).natDegree = 2 := by rw [natDegree_pow, hg1]
  have hlt : (1 : (ZMod 3)[X]).degree < (g ^ 2).degree := by
    rw [degree_one, degree_eq_natDegree (hg.pow 2).ne_zero, hg2]; exact_mod_cast (by norm_num : 0 < 2)
  have hmon : (g ^ 2 + 1).Monic := (hg.pow 2).add_of_left hlt
  have hdeg : (g ^ 2 + 1).natDegree = 2 := by rw [natDegree_add_eq_left_of_degree_lt hlt, hg2]
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hmon.ne_zero]
  intro x hx
  rw [hg.eq_X_add_C hg1] at hx
  have h : (x + g.coeff 0) ^ 2 + 1 = 0 := by simpa [IsRoot] using hx
  clear hx
  revert h
  generalize g.coeff 0 = a
  revert x a
  decide

/-- The block around `X ^ 2` over `ZMod 3` with `m = 1` has three members. -/
example : (block (X ^ 2 : (ZMod 3)[X]) 1).ncard = 3 := by
  simpa using ncard_block (X ^ 2 : (ZMod 3)[X]) 1

/-- Over a finite field of characteristic 2 every polynomial `X ^ 2 + c` is a square. -/
theorem X_sq_add_C_eq_sq_of_char_two {F : Type*} [Field F] [Finite F] [CharP F 2] (c : F) :
    ∃ b : F, (X ^ 2 + C c : F[X]) = (X + C b) ^ 2 := by
  obtain ⟨b, hb⟩ := FiniteField.isSquare_of_char_two (ringChar.eq F 2) c
  refine ⟨b, ?_⟩
  have h2 : (2 : F[X]) = 0 := CharTwo.two_eq_zero
  rw [hb, C_mul]
  linear_combination (-(X * C b)) * h2

/-- **C-078. The statement fails in characteristic 2.** Over a finite field of characteristic 2 the block
around `X ^ 2` with `m = 1` holds squares only, so `Conjecture` is false there. -/
theorem not_conjecture_of_char_two (F : Type*) [Field F] [Finite F] [CharP F 2] : ¬ Conjecture F := by
  intro h
  obtain ⟨r, hr, hirr⟩ := h 1 le_rfl X monic_X natDegree_X
  have hr0 : r.degree ≤ 0 := by
    have := hr
    rw [Nat.cast_one] at this
    exact Nat.WithBot.lt_one_iff_le_zero.1 this
  obtain ⟨b, hb⟩ := X_sq_add_C_eq_sq_of_char_two (r.coeff 0)
  rw [eq_C_of_degree_le_zero hr0, hb] at hirr
  exact not_irreducible_pow (by norm_num) hirr

end LegendrePoly

#print axioms LegendrePoly.divByMonic_involution
#print axioms LegendrePoly.eq_divByMonic_of_mul_mem_block
#print axioms LegendrePoly.mem_block_and_dvd_iff
#print axioms LegendrePoly.ncard_multiples_in_block
#print axioms LegendrePoly.conjecture_iff_block
#print axioms LegendrePoly.conjecture_zmod3_degree_one
#print axioms LegendrePoly.not_conjecture_of_char_two
