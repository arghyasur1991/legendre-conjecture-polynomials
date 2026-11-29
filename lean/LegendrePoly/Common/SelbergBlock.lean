import LegendrePoly.Common.Identity
import LegendrePoly.Common.SelbergExact

/-!
# Selberg's sieve for a block of polynomials, without a remainder term

Claim C-055 (`common/CLAIMS.md`): Lemma 1 of `three_factors/docs/proof.md`.

Let `d₀` be monic of degree `δ`, `S` a finite set of monic irreducible polynomials, and `δ + 2ξ ≤ m`. Among the
`f = A₀ + r`, `deg r < m`, the number of those that are divisible by `d₀` and such that no `P ∈ S` divides
`f / d₀` (written `¬ d₀ * P ∣ f`) is at most `q ^ (m - δ) / G`, with

    G = ∑_{T ⊆ S, ∑_{P ∈ T} deg P ≤ ξ} ∏_{P ∈ T} 1 / (q ^ deg P - 1).

It is `SelbergExact.card_sifted_mul_G_le` with the exact count of the multiples of `d₀ * ∏ T` in a block
(`card_filter_dvd_blockF`), and the fact that a product of distinct monic irreducible polynomials divides `c`
exactly when each of them does.
-/

namespace LegendrePoly

open Polynomial Finset

open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- Two different monic irreducible polynomials are coprime. -/
theorem isCoprime_of_monic_irreducible_ne {P Q : F[X]} (hP : P.Monic) (hPi : Irreducible P) (hQ : Q.Monic)
    (hQi : Irreducible Q) (h : P ≠ Q) : IsCoprime P Q :=
  hPi.coprime_iff_not_dvd.2 fun hd => h (eq_of_monic_of_associated hP hQ (hPi.associated_of_dvd hQi hd))

omit [Fintype F] in
/-- A product of distinct monic irreducible polynomials divides `c` exactly when each of them does. -/
theorem prod_dvd_iff_forall_dvd {T : Finset F[X]} (hT : ∀ P ∈ T, P.Monic ∧ Irreducible P) (c : F[X]) :
    (∏ P ∈ T, P) ∣ c ↔ ∀ P ∈ T, P ∣ c := by
  constructor
  · intro h P hP
    exact (Finset.dvd_prod_of_mem (fun P => P) hP).trans h
  · intro h
    refine Finset.prod_dvd_of_coprime ?_ h
    intro P hP Q hQ hne
    exact isCoprime_of_monic_irreducible_ne (hT P hP).1 (hT P hP).2 (hT Q hQ).1 (hT Q hQ).2 hne

/-- The norm `q ^ deg P`. -/
def nm (P : F[X]) : ℝ := (Fintype.card F : ℝ) ^ P.natDegree

/-- **Selberg's sieve for a block, with no remainder term** (`three_factors/docs/proof.md`, Lemma 1). -/
theorem selberg_block {A₀ d₀ : F[X]} {m δ : ℕ} (ξ : ℕ) (hd : d₀.Monic) (hδ : d₀.natDegree = δ)
    (S : Finset F[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (h : δ + 2 * ξ ≤ m) :
    (((blockF A₀ m).filter (fun f => d₀ ∣ f ∧ ∀ P ∈ S, ¬ d₀ * P ∣ f)).card : ℝ) *
        SelbergExact.G S nm (fun P => P.natDegree) ξ ≤ (Fintype.card F : ℝ) ^ (m - δ) := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hwt : ∀ P ∈ S, 1 < nm P := fun P hP => one_lt_pow₀ hq (hS P hP).2.natDegree_pos.ne'
  have hcount : ∀ T, T ⊆ S → ∑ P ∈ T, P.natDegree ≤ m - δ →
      ((((blockF A₀ m).filter (fun f => d₀ ∣ f)).filter
        (fun f => T ⊆ S.filter (fun P => d₀ * P ∣ f))).card : ℝ) =
        (Fintype.card F : ℝ) ^ (m - δ) / SelbergExact.nrm nm T := by
    intro T hT hdeg
    have hTm : ∀ P ∈ T, P.Monic ∧ Irreducible P := fun P hP => hS P (hT hP)
    have hprodm : (∏ P ∈ T, P).Monic := monic_prod_of_monic T (fun P => P) fun P hP => (hTm P hP).1
    have hprodd : (∏ P ∈ T, P).natDegree = ∑ P ∈ T, P.natDegree :=
      natDegree_prod_of_monic T (fun P => P) fun P hP => (hTm P hP).1
    have hset : ((blockF A₀ m).filter (fun f => d₀ ∣ f)).filter
        (fun f => T ⊆ S.filter (fun P => d₀ * P ∣ f)) =
        (blockF A₀ m).filter (fun f => d₀ * ∏ P ∈ T, P ∣ f) := by
      ext f
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hf, c, rfl⟩, hsub⟩
        refine ⟨hf, mul_dvd_mul_left d₀ ((prod_dvd_iff_forall_dvd hTm c).2 fun P hP => ?_)⟩
        exact (mul_dvd_mul_iff_left hd.ne_zero).1 (Finset.mem_filter.1 (hsub hP)).2
      · rintro ⟨hf, hdiv⟩
        refine ⟨⟨hf, (Dvd.intro _ rfl).trans hdiv⟩, fun P hP => Finset.mem_filter.2 ⟨hT hP, ?_⟩⟩
        exact (mul_dvd_mul_left d₀ (Finset.dvd_prod_of_mem (fun P => P) hP)).trans hdiv
    have hdeg2 : (d₀ * ∏ P ∈ T, P).natDegree = δ + ∑ P ∈ T, P.natDegree := by
      rw [hd.natDegree_mul hprodm, hδ, hprodd]
    rw [hset, card_filter_dvd_blockF (hd.mul hprodm) hdeg2 (by omega)]
    have hnrm : SelbergExact.nrm nm T = (Fintype.card F : ℝ) ^ (∑ P ∈ T, P.natDegree) := by
      unfold SelbergExact.nrm nm
      exact Finset.prod_pow_eq_pow_sum T (fun P => P.natDegree) (Fintype.card F : ℝ)
    have hne : (Fintype.card F : ℝ) ≠ 0 := by positivity
    rw [hnrm, show m - (δ + ∑ P ∈ T, P.natDegree) = (m - δ) - ∑ P ∈ T, P.natDegree by omega]
    push_cast
    rw [pow_sub₀ _ hne hdeg, div_eq_mul_inv]
  have key := SelbergExact.card_sifted_mul_G_le S nm (fun P => P.natDegree) ξ hwt
    ((blockF A₀ m).filter (fun f => d₀ ∣ f)) (fun f => S.filter (fun P => d₀ * P ∣ f))
    ((Fintype.card F : ℝ) ^ (m - δ)) (D := m - δ) (by omega) hcount
  have hset : ((blockF A₀ m).filter (fun f => d₀ ∣ f)).filter
      (fun f => ∀ P ∈ S, P ∉ S.filter (fun P => d₀ * P ∣ f)) =
      (blockF A₀ m).filter (fun f => d₀ ∣ f ∧ ∀ P ∈ S, ¬ d₀ * P ∣ f) := by
    ext f
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hf, hdf⟩, hP⟩
      exact ⟨hf, hdf, fun P hPS hdiv => hP P hPS ⟨hPS, hdiv⟩⟩
    · rintro ⟨hf, hdf, hP⟩
      exact ⟨⟨hf, hdf⟩, fun P hPS hmem => hP P hPS hmem.2⟩
  rw [hset] at key
  exact key

end

/-! The axioms used: the standard three only. -/
#print axioms selberg_block

end LegendrePoly
