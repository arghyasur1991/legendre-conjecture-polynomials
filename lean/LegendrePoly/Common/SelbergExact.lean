import Mathlib

/-!
# Selberg's sieve when the counts are exact

Claim C-054 (`common/CLAIMS.md`): Lemma 1 of `three_factors/docs/proof.md`, in an abstract form.

A finite set `A` is sifted by a finite set `S` of "primes". Each prime `i` has a norm `wt i > 1` and a degree
`dg i`, and each `a ∈ A` is hit by the primes of a set `H a`. Suppose that for every subset `T` of `S` of total
degree at most `D` the number of `a` hit by all of `T` is **exactly** `X / ∏_{i ∈ T} wt i`. Then for `2ξ ≤ D`

    #{a ∈ A : no prime of S hits a} * G ≤ X,      G = ∑_{T ⊆ S, deg T ≤ ξ} ∏_{i ∈ T} 1/(wt i - 1).

There is no remainder term. The proof is Selberg's: the square of
`Z a = ∑_{T ⊆ H a, deg T ≤ ξ} μ(T) · norm(T) · G_T`, summed over `A`, is exactly `X * G`, and `Z a = G` on the
sifted `a`.

For a block of polynomials: `S` a set of monic irreducible polynomials, `wt P = q ^ deg P`, `H f` the set of
those dividing `f`, `X = q ^ m`, `D = m`.

Sources: Selberg's `Λ²` sieve (classical); Mathlib's `Mathlib/NumberTheory/SelbergSieve.lean` treats the
integers with a level in size. This file is self-contained.
-/

set_option linter.unusedSectionVars false

namespace LegendrePoly.SelbergExact

open Finset

noncomputable section

theorem ite_pos' {β : Type*} {c : Prop} [Decidable c] (h : c) (a b : β) : (if c then a else b) = a := by
  simp [h]

theorem ite_neg' {β : Type*} {c : Prop} [Decidable c] (h : ¬c) (a b : β) : (if c then a else b) = b := by
  simp [h]

variable {ι : Type*} [DecidableEq ι]

/-- The subsets of `S` of total degree at most `ξ`. -/
def adm (S : Finset ι) (dg : ι → ℕ) (ξ : ℕ) : Finset (Finset ι) :=
  S.powerset.filter (fun T => ∑ i ∈ T, dg i ≤ ξ)

/-- The norm of a set of primes. -/
def nrm (wt : ι → ℝ) (T : Finset ι) : ℝ := ∏ i ∈ T, wt i

/-- Euler's function of a set of primes. -/
def phi (wt : ι → ℝ) (T : Finset ι) : ℝ := ∏ i ∈ T, (wt i - 1)

/-- Its inverse. -/
def gg (wt : ι → ℝ) (T : Finset ι) : ℝ := ∏ i ∈ T, (wt i - 1)⁻¹

/-- The Möbius function of a set of primes. -/
def mu (T : Finset ι) : ℝ := (-1) ^ T.card

/-- Selberg's sum `G`. -/
def G (S : Finset ι) (wt : ι → ℝ) (dg : ι → ℕ) (ξ : ℕ) : ℝ := ∑ C ∈ adm S dg ξ, gg wt C

/-- The part of `G` over the sets containing `T`. -/
def GT (S : Finset ι) (wt : ι → ℝ) (dg : ι → ℕ) (ξ : ℕ) (T : Finset ι) : ℝ :=
  ∑ C ∈ adm S dg ξ, if T ⊆ C then gg wt C else 0

theorem mem_adm {S : Finset ι} {dg : ι → ℕ} {ξ : ℕ} {T : Finset ι} :
    T ∈ adm S dg ξ ↔ T ⊆ S ∧ ∑ i ∈ T, dg i ≤ ξ := by
  simp [adm]

theorem empty_mem_adm (S : Finset ι) (dg : ι → ℕ) (ξ : ℕ) : (∅ : Finset ι) ∈ adm S dg ξ := by
  simp [mem_adm]

theorem mem_adm_of_subset {S : Finset ι} {dg : ι → ℕ} {ξ : ℕ} {T C : Finset ι} (hC : C ∈ adm S dg ξ)
    (hT : T ⊆ C) : T ∈ adm S dg ξ := by
  rw [mem_adm] at hC ⊢
  exact ⟨hT.trans hC.1, (Finset.sum_le_sum_of_subset hT).trans hC.2⟩

section weights

variable {S : Finset ι} {wt : ι → ℝ} (hwt : ∀ i ∈ S, 1 < wt i)

include hwt in
theorem gg_nonneg {C : Finset ι} (hC : C ⊆ S) : 0 ≤ gg wt C :=
  Finset.prod_nonneg fun i hi => inv_nonneg.2 (by linarith [hwt i (hC hi)])

include hwt in
theorem phi_mul_gg {C : Finset ι} (hC : C ⊆ S) : phi wt C * gg wt C = 1 := by
  unfold phi gg
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i hi => mul_inv_cancel₀ (by linarith [hwt i (hC hi)])

include hwt in
theorem nrm_pos {C : Finset ι} (hC : C ⊆ S) : 0 < nrm wt C :=
  Finset.prod_pos fun i hi => by linarith [hwt i (hC hi)]

include hwt in
theorem G_pos (dg : ι → ℕ) (ξ : ℕ) : 0 < G S wt dg ξ := by
  unfold G
  have h1 : gg wt (∅ : Finset ι) = 1 := by simp [gg]
  have h2 : gg wt (∅ : Finset ι) ≤ ∑ C ∈ adm S dg ξ, gg wt C :=
    Finset.single_le_sum (fun C hC => gg_nonneg hwt (mem_adm.1 hC).1) (empty_mem_adm S dg ξ)
  linarith

end weights

theorem mu_sq (T : Finset ι) : mu T * mu T = 1 := by
  unfold mu
  rw [← mul_pow]
  simp

/-- The norm of a set is the sum of Euler's function over its subsets. -/
theorem nrm_eq_sum_phi (wt : ι → ℝ) (U : Finset ι) : nrm wt U = ∑ C ∈ U.powerset, phi wt C := by
  unfold nrm phi
  rw [← Finset.prod_add_one]
  exact Finset.prod_congr rfl fun i _ => by ring

/-- The alternating sum over the sets between `C` and `C'`. -/
theorem sum_mu_between {C C' : Finset ι} (h : C ⊆ C') :
    ∑ T ∈ C'.powerset.filter (fun T => C ⊆ T), mu T = if C = C' then mu C else 0 := by
  have hbij : ∑ T ∈ C'.powerset.filter (fun T => C ⊆ T), mu T =
      ∑ U ∈ (C' \ C).powerset, mu C * mu U := by
    refine Finset.sum_bij' (fun T _ => T \ C) (fun U _ => C ∪ U) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl C)
    · intro U hU
      rw [Finset.mem_powerset] at hU
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset h (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    · intro T hT
      rw [Finset.mem_filter] at hT
      exact Finset.union_sdiff_of_subset hT.2
    · intro U hU
      rw [Finset.mem_powerset] at hU
      have hd : Disjoint U C := Finset.disjoint_of_subset_left hU Finset.sdiff_disjoint
      rw [Finset.union_sdiff_left]
      exact Finset.sdiff_eq_self_of_disjoint hd
    · intro T hT
      rw [Finset.mem_filter] at hT
      unfold mu
      rw [← pow_add, ← Finset.card_sdiff_add_card_eq_card hT.2, add_comm]
  rw [hbij, ← Finset.mul_sum]
  have hint : ∑ U ∈ (C' \ C).powerset, mu U = if C' \ C = ∅ then 1 else 0 := by
    have h0 := Finset.sum_powerset_neg_one_pow_card (x := C' \ C)
    have h1 : (∑ U ∈ (C' \ C).powerset, mu U) = ((∑ m ∈ (C' \ C).powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) := by
      unfold mu
      push_cast
      rfl
    rw [h1, h0]
    split_ifs <;> simp
  rw [hint]
  have hiff : C' \ C = ∅ ↔ C = C' := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h' => Finset.Subset.antisymm h h', fun h' => h' ▸ Finset.Subset.refl _⟩
  by_cases hc : C = C'
  · rw [ite_pos' (hiff.2 hc), ite_pos' hc, mul_one]
  · rw [ite_neg' (fun h' => hc (hiff.1 h')), ite_neg' hc, mul_zero]

section main

variable (S : Finset ι) (wt : ι → ℝ) (dg : ι → ℕ) (ξ : ℕ)

/-- Selberg's inversion: the sum of `μ(T) · G_T` over the admissible `T` containing `C` is `μ(C) · g(C)` for an
admissible `C`, and `0` for the other subsets of `S`. -/
theorem sum_mu_GT (C : Finset ι) :
    ∑ T ∈ adm S dg ξ, (if C ⊆ T then mu T * GT S wt dg ξ T else 0) =
      if C ∈ adm S dg ξ then mu C * gg wt C else 0 := by
  have h1 : ∀ T ∈ adm S dg ξ, (if C ⊆ T then mu T * GT S wt dg ξ T else 0) =
      ∑ C' ∈ adm S dg ξ, (if C ⊆ T ∧ T ⊆ C' then mu T * gg wt C' else 0) := by
    intro T _
    by_cases hCT : C ⊆ T
    · rw [ite_pos' hCT, GT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C' _ => ?_
      by_cases hTC : T ⊆ C'
      · rw [ite_pos' hTC, ite_pos' ⟨hCT, hTC⟩]
      · rw [ite_neg' hTC, ite_neg' (fun h => hTC h.2), mul_zero]
    · rw [ite_neg' hCT]
      exact (Finset.sum_eq_zero fun C' _ => ite_neg' (fun h : C ⊆ T ∧ T ⊆ C' => hCT h.1) _ _).symm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ C' ∈ adm S dg ξ,
      ∑ T ∈ adm S dg ξ, (if C ⊆ T ∧ T ⊆ C' then mu T * gg wt C' else 0) =
        if C = C' then mu C * gg wt C else 0 := by
    intro C' hC'
    have h3 : ∑ T ∈ adm S dg ξ, (if C ⊆ T ∧ T ⊆ C' then mu T * gg wt C' else 0) =
        (∑ T ∈ C'.powerset.filter (fun T => C ⊆ T), mu T) * gg wt C' := by
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨_, hCT, hTC⟩
        exact ⟨hTC, hCT⟩
      · rintro ⟨hTC, hCT⟩
        exact ⟨mem_adm_of_subset hC' hTC, hCT, hTC⟩
    rw [h3]
    by_cases hsub : C ⊆ C'
    · rw [sum_mu_between hsub]
      by_cases hc : C = C'
      · rw [ite_pos' hc, ite_pos' hc, hc]
      · rw [ite_neg' hc, ite_neg' hc, zero_mul]
    · have hne : C ≠ C' := fun h => hsub (h ▸ Finset.Subset.refl _)
      rw [ite_neg' hne]
      have : C'.powerset.filter (fun T => C ⊆ T) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T hT hCT
        exact hsub (hCT.trans (Finset.mem_powerset.1 hT))
      rw [this, Finset.sum_empty, zero_mul]
  rw [Finset.sum_congr rfl h2]
  by_cases hC : C ∈ adm S dg ξ
  · rw [ite_pos' hC, Finset.sum_ite_eq (adm S dg ξ) C, ite_pos' hC]
  · rw [ite_neg' hC, Finset.sum_ite_eq (adm S dg ξ) C, ite_neg' hC]

end main

section sieve

variable {α : Type*} (S : Finset ι) (wt : ι → ℝ) (dg : ι → ℕ) (ξ : ℕ)

/-- Selberg's coefficients `μ(T) · G_T · norm(T)`. -/
def cc (T : Finset ι) : ℝ := mu T * GT S wt dg ξ T * nrm wt T

/-- The sieve weight of `a`: the sum of the coefficients over the admissible sets of primes that all hit `a`. -/
def Z (H : α → Finset ι) (a : α) : ℝ := ∑ T ∈ adm S dg ξ, if T ⊆ H a then cc S wt dg ξ T else 0

theorem GT_empty : GT S wt dg ξ ∅ = G S wt dg ξ := by
  unfold GT G
  exact Finset.sum_congr rfl fun C _ => ite_pos' (Finset.empty_subset C) _ _

/-- On a sifted element the weight is `G`. -/
theorem Z_of_sifted (H : α → Finset ι) {a : α} (ha : ∀ i ∈ S, i ∉ H a) : Z S wt dg ξ H a = G S wt dg ξ := by
  unfold Z
  have h1 : ∀ T ∈ adm S dg ξ, (if T ⊆ H a then cc S wt dg ξ T else 0) =
      if T = ∅ then cc S wt dg ξ T else 0 := by
    intro T hT
    by_cases hT0 : T = ∅
    · rw [ite_pos' hT0, ite_pos' (hT0 ▸ Finset.empty_subset _)]
    · rw [ite_neg' hT0]
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hT0
      exact ite_neg' (fun h => ha i ((mem_adm.1 hT).1 hi) (h hi)) _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' (adm S dg ξ) ∅, ite_pos' (empty_mem_adm S dg ξ)]
  unfold cc
  rw [GT_empty]
  simp [mu, nrm]

/-- The quadratic form of Selberg's coefficients is `G`. -/
theorem sum_cc_cc (hwt : ∀ i ∈ S, 1 < wt i) :
    ∑ T₁ ∈ adm S dg ξ, ∑ T₂ ∈ adm S dg ξ, cc S wt dg ξ T₁ * cc S wt dg ξ T₂ / nrm wt (T₁ ∪ T₂) =
      G S wt dg ξ := by
  set u : Finset ι → ℝ := fun T => mu T * GT S wt dg ξ T with hu
  -- each term through the norm of the intersection, and that through Euler's function
  have h1 : ∀ T₁ ∈ adm S dg ξ, ∀ T₂ ∈ adm S dg ξ,
      cc S wt dg ξ T₁ * cc S wt dg ξ T₂ / nrm wt (T₁ ∪ T₂) =
        ∑ C ∈ S.powerset, u T₁ * u T₂ * (if C ⊆ T₁ ∧ C ⊆ T₂ then phi wt C else 0) := by
    intro T₁ hT₁ T₂ hT₂
    have hS₁ := (mem_adm.1 hT₁).1
    have hS₂ := (mem_adm.1 hT₂).1
    have hpos : 0 < nrm wt (T₁ ∪ T₂) := nrm_pos hwt (Finset.union_subset hS₁ hS₂)
    have hU : nrm wt (T₁ ∪ T₂) * nrm wt (T₁ ∩ T₂) = nrm wt T₁ * nrm wt T₂ := Finset.prod_union_inter
    have h2 : nrm wt (T₁ ∩ T₂) = ∑ C ∈ S.powerset, (if C ⊆ T₁ ∧ C ⊆ T₂ then phi wt C else 0) := by
      rw [nrm_eq_sum_phi, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext C
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
      exact ⟨fun h => ⟨h.1.trans hS₁, h⟩, fun h => h.2⟩
    rw [← Finset.mul_sum, ← h2, div_eq_iff (ne_of_gt hpos)]
    simp only [cc, hu]
    linear_combination (-(mu T₁ * GT S wt dg ξ T₁ * (mu T₂ * GT S wt dg ξ T₂))) * hU
  have h3 : ∑ T₁ ∈ adm S dg ξ, ∑ T₂ ∈ adm S dg ξ, cc S wt dg ξ T₁ * cc S wt dg ξ T₂ / nrm wt (T₁ ∪ T₂) =
      ∑ T₁ ∈ adm S dg ξ, ∑ T₂ ∈ adm S dg ξ, ∑ C ∈ S.powerset,
        u T₁ * u T₂ * (if C ⊆ T₁ ∧ C ⊆ T₂ then phi wt C else 0) :=
    Finset.sum_congr rfl fun T₁ hT₁ => Finset.sum_congr rfl fun T₂ hT₂ => h1 T₁ hT₁ T₂ hT₂
  rw [h3]
  -- the sum over C outside
  have h4 : ∑ T₁ ∈ adm S dg ξ, ∑ T₂ ∈ adm S dg ξ, ∑ C ∈ S.powerset,
        u T₁ * u T₂ * (if C ⊆ T₁ ∧ C ⊆ T₂ then phi wt C else 0) =
      ∑ C ∈ S.powerset, phi wt C * (∑ T ∈ adm S dg ξ, if C ⊆ T then u T else 0) ^ 2 := by
    have h5 : ∀ C ∈ S.powerset, phi wt C * (∑ T ∈ adm S dg ξ, if C ⊆ T then u T else 0) ^ 2 =
        ∑ T₁ ∈ adm S dg ξ, ∑ T₂ ∈ adm S dg ξ,
          u T₁ * u T₂ * (if C ⊆ T₁ ∧ C ⊆ T₂ then phi wt C else 0) := by
      intro C _
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ _ => ?_
      by_cases a1 : C ⊆ T₁ <;> by_cases a2 : C ⊆ T₂ <;> simp [a1, a2]
      ring
    rw [Finset.sum_congr rfl h5]
    rw [Finset.sum_comm (s := S.powerset)]
    refine Finset.sum_congr rfl fun T₁ _ => ?_
    rw [Finset.sum_comm]
  rw [h4]
  -- Selberg's inversion
  have h6 : ∀ C ∈ S.powerset, phi wt C * (∑ T ∈ adm S dg ξ, if C ⊆ T then u T else 0) ^ 2 =
      if C ∈ adm S dg ξ then gg wt C else 0 := by
    intro C hC
    have h7 := sum_mu_GT S wt dg ξ C
    simp only [hu]
    rw [h7]
    by_cases hCa : C ∈ adm S dg ξ
    · rw [ite_pos' hCa, ite_pos' hCa]
      have e1 := phi_mul_gg hwt (Finset.mem_powerset.1 hC)
      have e2 := mu_sq C
      linear_combination (gg wt C * mu C * mu C) * e1 + gg wt C * e2
    · rw [ite_neg' hCa, ite_neg' hCa]
      ring
  rw [Finset.sum_congr rfl h6, Finset.sum_ite_mem]
  unfold G
  refine Finset.sum_congr ?_ fun _ _ => rfl
  exact Finset.inter_eq_right.2 (Finset.filter_subset _ _)

/-- The sum of the squares of the weights over `A` is exactly `X * G`. -/
theorem sum_Z_sq (hwt : ∀ i ∈ S, 1 < wt i) (A : Finset α) (H : α → Finset ι) (X : ℝ) {D : ℕ}
    (hξ : 2 * ξ ≤ D)
    (hcount : ∀ T, T ⊆ S → ∑ i ∈ T, dg i ≤ D →
      ((A.filter (fun a => T ⊆ H a)).card : ℝ) = X / nrm wt T) :
    ∑ a ∈ A, Z S wt dg ξ H a ^ 2 = X * G S wt dg ξ := by
  have h1 : ∀ a ∈ A, Z S wt dg ξ H a ^ 2 = ∑ T₁ ∈ adm S dg ξ, ∑ T₂ ∈ adm S dg ξ,
      (if T₁ ∪ T₂ ⊆ H a then cc S wt dg ξ T₁ * cc S wt dg ξ T₂ else 0) := by
    intro a _
    unfold Z
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_congr rfl fun T₂ _ => ?_
    by_cases a1 : T₁ ⊆ H a <;> by_cases a2 : T₂ ⊆ H a <;> simp [a1, a2, Finset.union_subset_iff]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ T₁ ∈ adm S dg ξ, ∑ a ∈ A, ∑ T₂ ∈ adm S dg ξ,
      (if T₁ ∪ T₂ ⊆ H a then cc S wt dg ξ T₁ * cc S wt dg ξ T₂ else 0) =
        ∑ T₂ ∈ adm S dg ξ, X * (cc S wt dg ξ T₁ * cc S wt dg ξ T₂ / nrm wt (T₁ ∪ T₂)) := by
    intro T₁ hT₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T₂ hT₂ => ?_
    have hS₁ := mem_adm.1 hT₁
    have hS₂ := mem_adm.1 hT₂
    have hdeg : ∑ i ∈ T₁ ∪ T₂, dg i ≤ D := by
      have := Finset.sum_union_inter (s₁ := T₁) (s₂ := T₂) (f := dg)
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      hcount (T₁ ∪ T₂) (Finset.union_subset hS₁.1 hS₂.1) hdeg]
    ring
  rw [Finset.sum_congr rfl h2]
  simp only [← Finset.mul_sum]
  rw [sum_cc_cc S wt dg ξ hwt]

/-- **Selberg's sieve with exact counts** (`three_factors/docs/proof.md`, Lemma 1). If every set `T` of primes of `S` of total
degree at most `D` hits exactly `X / norm(T)` elements of `A`, and `2ξ ≤ D`, then the number of elements hit by
no prime of `S`, times `G`, is at most `X`. -/
theorem card_sifted_mul_G_le (hwt : ∀ i ∈ S, 1 < wt i) (A : Finset α) (H : α → Finset ι) (X : ℝ) {D : ℕ}
    (hξ : 2 * ξ ≤ D)
    (hcount : ∀ T, T ⊆ S → ∑ i ∈ T, dg i ≤ D →
      ((A.filter (fun a => T ⊆ H a)).card : ℝ) = X / nrm wt T) :
    ((A.filter (fun a => ∀ i ∈ S, i ∉ H a)).card : ℝ) * G S wt dg ξ ≤ X := by
  have hG := G_pos hwt dg ξ
  have h1 : ∑ a ∈ A.filter (fun a => ∀ i ∈ S, i ∉ H a), Z S wt dg ξ H a ^ 2 =
      ((A.filter (fun a => ∀ i ∈ S, i ∉ H a)).card : ℝ) * G S wt dg ξ ^ 2 := by
    rw [Finset.sum_congr rfl fun a ha => by rw [Z_of_sifted S wt dg ξ H (Finset.mem_filter.1 ha).2],
      Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ a ∈ A.filter (fun a => ∀ i ∈ S, i ∉ H a), Z S wt dg ξ H a ^ 2 ≤
      ∑ a ∈ A, Z S wt dg ξ H a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ => sq_nonneg _
  rw [h1, sum_Z_sq S wt dg ξ hwt A H X hξ hcount] at h2
  have h3 : ((A.filter (fun a => ∀ i ∈ S, i ∉ H a)).card : ℝ) * G S wt dg ξ * G S wt dg ξ ≤
      X * G S wt dg ξ := by
    calc ((A.filter (fun a => ∀ i ∈ S, i ∉ H a)).card : ℝ) * G S wt dg ξ * G S wt dg ξ
        = ((A.filter (fun a => ∀ i ∈ S, i ∉ H a)).card : ℝ) * G S wt dg ξ ^ 2 := by ring
      _ ≤ X * G S wt dg ξ := h2
  exact le_of_mul_le_mul_right h3 hG

end sieve

end

/-! The axioms used: the standard three only. -/
#print axioms card_sifted_mul_G_le

end LegendrePoly.SelbergExact

