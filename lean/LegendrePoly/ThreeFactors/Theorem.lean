import LegendrePoly.ThreeFactors.Statement
import LegendrePoly.ThreeFactors.Targets
import LegendrePoly.ThreeFactors.SmallFields
import LegendrePoly.ThreeFactors.Certs
import LegendrePoly.ThreeFactors.LargeK

/-!
# Three factors in every block: the theorem

Claim C-052 (`three_factors/CLAIMS.md`).

**Statement** (`three_factors_in_every_block`). For every finite field `F`, every `m ≥ 1` and every monic
polynomial `A` of degree `2m` over `F`, there is a polynomial `r` of degree less than `m` such that `A + r` has
at most three irreducible factors, counted with multiplicity.

**How many** (`three_factors_count_in_every_block`). At least `q ^ m / (7 m)` of the `q ^ m` polynomials `r`
are such.

Both follow from one bound (`threeFactorsCountBound`), proved in five cases:

| `m` | field | by |
|---|---|---|
| 1 | every | nothing to sieve (`z = 0`) |
| 2 to 29 | 2, 3 or 4 elements | the exact chain, 84 values evaluated by the kernel (`SmallFields.lean`) |
| 2 to 29 | at least 5 elements | the chain with `Q = 5`, 28 certificates (`CertData.lean`) |
| 30 to 359 | every | the chain with `Q = 2`, 330 certificates (`Certs1.lean` to `Certs6.lean`) |
| 360 and above | every | the estimate for general `z` (`LargeGam.lean`, `LargeR.lean`, `LargeK.lean`) |

No `sorry`, no `native_decide`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace LegendrePoly

open Polynomial UniqueFactorizationMonoid

open scoped Classical

/-- **The count bound** (`ThreeFactorsCountBound` of `Targets.lean`): for every finite field and every `m ≥ 1`
the bound of `three_factors_count` is at least `q ^ m / (7 m)` for a suitable sieving limit `z < m`. -/
theorem threeFactorsCountBound : ThreeFactorsCountBound := by
  intro F _ _ m hm
  suffices h : ∃ z, z < m ∧
      (Fintype.card F : ℝ) ^ m ≤ 7 * (m : ℝ) *
        ((Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
          (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
            wgt m P.natDegree * powBound m (2 * m) (primeList z) P i) by
    obtain ⟨z, hz, hge⟩ := h
    exact ⟨z, hz, primeList z, fun P => mem_primeList, hge⟩
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card (α := F)
  rcases Nat.lt_or_ge m 2 with h1 | h2
  · -- `m = 1`: nothing to sieve
    have hm1 : m = 1 := by omega
    subst hm1
    refine ⟨0, by norm_num, ?_⟩
    have hmid : midPrimes (F := F) 0 1 = ∅ := by
      ext P
      simp only [mem_midPrimes, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, h3, h4⟩
      omega
    rw [hmid, Finset.sum_empty]
    simp only [primeList, buchSum, pow_one, sub_zero, mul_zero, Nat.cast_one, mul_one]
    have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) := by positivity
    linarith
  · rcases Nat.lt_or_ge m 30 with h30 | h30
    · -- `2 ≤ m ≤ 29`
      rcases Nat.lt_or_ge (Fintype.card F) 5 with hq | hq
      · exact smallField_ge (by omega) h2 (by omega)
      · have hc := cert_five m (Finset.mem_Icc.2 ⟨h2, by omega⟩)
        exact ⟨zFive m, hc.1, chain_cert_ge (by norm_num) (by norm_num) hq hc⟩
    · rcases Nat.lt_or_ge m 360 with h360 | h360
      · -- `30 ≤ m ≤ 359`
        have hc := certs_all m h30 (by omega)
        exact ⟨zOf m, hc.1, chain_cert_ge (by norm_num) le_rfl hq2 hc⟩
      · -- `m ≥ 360`
        exact largeM_ge h360

/-- **The positivity** (`ThreeFactorsPositivity` of `Targets.lean`): for every finite field and every `m ≥ 1`
the bound of `three_factors_count` is positive for a suitable sieving limit `z < m`. -/
theorem threeFactorsPositivity : ThreeFactorsPositivity :=
  threeFactorsPositivity_of_countBound threeFactorsCountBound

/-- **The target, as stated in `Targets.lean`.** -/
theorem threeFactorsTarget : ThreeFactorsTarget :=
  threeFactorsTarget_of_positivity threeFactorsPositivity

/-- **Three factors in every block.** For every finite field `F`, every `m ≥ 1` and every monic polynomial `A`
of degree `2m`, there is `r` of degree less than `m` such that `A + r` has at most three irreducible factors,
counted with multiplicity. (`A + r ≠ 0`, since it is monic of degree `2m`.) -/
theorem three_factors_in_every_block (F : Type) [Field F] [Fintype F] (m : ℕ) (hm : 1 ≤ m) (A : F[X])
    (hA : A.Monic) (hAd : A.natDegree = 2 * m) :
    ∃ r : F[X], r.degree < (m : WithBot ℕ) ∧ (A + r).Monic ∧ (A + r).natDegree = 2 * m ∧
      (normalizedFactors (A + r)).card ≤ 3 := by
  obtain ⟨f, hf, hcard⟩ := threeFactorsTarget F m A hm hA hAd
  have hmono := monic_natDegree_of_mem_block' (by omega : m ≤ 2 * m) hA hAd hf
  refine ⟨f - A, mem_block.1 hf, ?_, ?_, ?_⟩
  · rw [add_sub_cancel]
    exact hmono.1
  · rw [add_sub_cancel]
    exact hmono.2
  · rw [add_sub_cancel]
    exact hcard

/-- **The statement of `Statement.lean`, proved.** That file states the theorem with Mathlib alone. -/
theorem three_factors_in_every_block_statement : ThreeFactorsInEveryBlock :=
  fun F _ _ m hm A hA hAd => three_factors_in_every_block F m hm A hA hAd

/-- **How many.** For every finite field `F` with `q` elements, every `m ≥ 1` and every monic polynomial `A` of
degree `2m`: at least `q ^ m / (7 m)` of the `q ^ m` polynomials `r` of degree less than `m` are such that
`A + r` has at most three irreducible factors, counted with multiplicity. -/
theorem three_factors_count_in_every_block (F : Type) [Field F] [Fintype F] (m : ℕ) (hm : 1 ≤ m) (A : F[X])
    (hA : A.Monic) (hAd : A.natDegree = 2 * m) :
    Fintype.card F ^ m ≤
      7 * m * Set.ncard {r : F[X] | r.degree < (m : WithBot ℕ) ∧ (normalizedFactors (A + r)).card ≤ 3} := by
  obtain ⟨z, hz, l, hl, hge⟩ := threeFactorsCountBound F m hm
  have hcount := three_factors_count A hm hA hAd hz l hl
  have hsub : ((blockF A m).filter
        (fun f => (∀ P ∈ l, ¬P ∣ f) ∧ (normalizedFactors f).card ≤ 3)).card ≤
      ((blockF A m).filter (fun f => (normalizedFactors f).card ≤ 3)).card :=
    Finset.card_le_card (fun f hf => by
      rw [Finset.mem_filter] at hf ⊢
      exact ⟨hf.1, hf.2.2⟩)
  rw [ncard_setOf_add A m (fun f => (normalizedFactors f).card ≤ 3)]
  have hm0 : (0 : ℝ) ≤ 7 * (m : ℝ) := by positivity
  have hsubR : (((blockF A m).filter
        (fun f => (∀ P ∈ l, ¬P ∣ f) ∧ (normalizedFactors f).card ≤ 3)).card : ℝ) ≤
      (((blockF A m).filter (fun f => (normalizedFactors f).card ≤ 3)).card : ℝ) := by exact_mod_cast hsub
  have hR : (Fintype.card F : ℝ) ^ m ≤
      7 * (m : ℝ) * (((blockF A m).filter (fun f => (normalizedFactors f).card ≤ 3)).card : ℝ) :=
    hge.trans (mul_le_mul_of_nonneg_left (hcount.trans hsubR) hm0)
  exact_mod_cast hR

/-- **The count of `Statement.lean`, proved.** -/
theorem three_factors_count_statement : ThreeFactorsCountInEveryBlock :=
  fun F _ _ m hm A hA hAd => three_factors_count_in_every_block F m hm A hA hAd

/-! The axioms used: the standard three only. -/
#print axioms threeFactorsCountBound
#print axioms threeFactorsPositivity
#print axioms threeFactorsTarget
#print axioms three_factors_in_every_block
#print axioms three_factors_in_every_block_statement
#print axioms three_factors_count_in_every_block
#print axioms three_factors_count_statement

end LegendrePoly
