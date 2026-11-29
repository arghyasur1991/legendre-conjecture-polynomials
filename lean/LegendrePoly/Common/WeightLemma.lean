import LegendrePoly.Common.Buchstab

/-!
# The weight lemma: a light polynomial has few irreducible factors

Claim C-057 (`common/CLAIMS.md`): Lemma 3 of `three_factors/docs/proof.md`, for any degree `n` and any
level `h`.

For `f` of degree `n`, put

    penalty z h n f = ∑ (1 - deg P / h)   over the pairs (P, i), P monic irreducible, z < deg P < h, i ≥ 1, P ^ i ∣ f.

If `f` is a product of monic irreducible polynomials, all of degree above `z`, and `penalty z h n f < b`, then
the number `Ω(f)` of factors, counted with multiplicity, is below `b + n / h`: over all prime powers dividing
`f` the sum of `1 - deg P / h` is `Ω(f) - n / h`, and the pairs with `deg P ≥ h` contribute at most `0`.
With `n = 2m`, `h = m`, `b = 2`: at most three factors.
-/

namespace LegendrePoly

open Polynomial Finset

open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The monic irreducible polynomials of degree strictly between `z` and `m`. -/
def midPrimes (z m : ℕ) : Finset F[X] :=
  (monicsLE m).filter (fun P => Irreducible P ∧ z < P.natDegree ∧ P.natDegree < m)

theorem mem_midPrimes {z m : ℕ} {P : F[X]} :
    P ∈ midPrimes z m ↔ P.Monic ∧ Irreducible P ∧ z < P.natDegree ∧ P.natDegree < m := by
  simp only [midPrimes, Finset.mem_filter, mem_monicsLE]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h4.le⟩, h2, h3, h4⟩

/-- The weight of one prime of degree `d`. -/
def wgt (m d : ℕ) : ℝ := 1 - (d : ℝ) / m

/-- The weighted number of prime powers `P ^ i` dividing `f`, `P` of degree strictly between `z` and `h`
(`n` is the degree of `f`: no higher power can divide it). -/
def penalty (z h n : ℕ) (f : F[X]) : ℝ :=
  ∑ P ∈ midPrimes z h, ∑ i ∈ Finset.Icc 1 n, if P ^ i ∣ f then wgt h P.natDegree else 0

omit [Fintype F] in
theorem wgt_pos {m d : ℕ} (hd : d < m) : 0 < wgt m d := by
  unfold wgt
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le d).trans_lt hd
  rw [sub_pos, div_lt_one hm]
  exact_mod_cast hd

omit [Fintype F] in
theorem wgt_nonpos {m d : ℕ} (hm : 1 ≤ m) (hd : m ≤ d) : wgt m d ≤ 0 := by
  unfold wgt
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [sub_nonpos, le_div_iff₀ hm', one_mul]
  exact_mod_cast hd

/-- **The weight lemma** (`three_factors/docs/proof.md`, Lemma 3), for any degree `n` and level `h`. -/
theorem card_factors_lt {f : F[X]} {h n z : ℕ} (hh : 1 ≤ h) (M : Multiset F[X])
    (hM : ∀ P ∈ M, P.Monic ∧ Irreducible P) (hprod : M.prod = f) (hdeg : f.natDegree = n)
    (hrough : ∀ P ∈ M, z < P.natDegree) {b : ℝ} (hpen : penalty z h n f < b) :
    (M.card : ℝ) < b + (n : ℝ) / h := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  -- the card and the degree as sums over the distinct factors
  have hc : (M.card : ℝ) = ∑ P ∈ M.toFinset, (M.count P : ℝ) := by
    exact_mod_cast (Multiset.toFinset_sum_count_eq M).symm
  have hd0 : n = ∑ P ∈ M.toFinset, M.count P * P.natDegree := by
    rw [← hdeg, ← hprod, natDegree_multiset_prod_of_monic M (fun P hP => (hM P hP).1),
      Finset.sum_multiset_map_count]
    simp only [smul_eq_mul]
  have hd : (n : ℝ) = ∑ P ∈ M.toFinset, (M.count P : ℝ) * (P.natDegree : ℝ) := by
    exact_mod_cast hd0
  have hsum : (M.card : ℝ) - (n : ℝ) / h = ∑ P ∈ M.toFinset, (M.count P : ℝ) * wgt h P.natDegree := by
    have h1 : ∀ P ∈ M.toFinset, (M.count P : ℝ) * wgt h P.natDegree =
        (M.count P : ℝ) - (M.count P : ℝ) * (P.natDegree : ℝ) / h := by
      intro P _
      unfold wgt
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_div, ← hc, ← hd]
  -- each distinct factor against its line of the penalty
  have hterm : ∀ P ∈ M.toFinset, (M.count P : ℝ) * wgt h P.natDegree ≤
      if P.natDegree < h then
        ∑ i ∈ Finset.Icc 1 n, (if P ^ i ∣ f then wgt h P.natDegree else 0) else 0 := by
    intro P hP
    have hPM : P ∈ M := Multiset.mem_toFinset.1 hP
    by_cases hlt : P.natDegree < h
    · rw [SelbergExact.ite_pos' hlt]
      have hw := wgt_pos hlt
      have hdegpos : 1 ≤ P.natDegree := (hM P hPM).2.natDegree_pos
      have hcount_le : M.count P ≤ n := by
        have h1 : M.count P * P.natDegree ≤ n := by
          rw [hd0]
          exact Finset.single_le_sum (f := fun P => M.count P * P.natDegree) (fun _ _ => Nat.zero_le _) hP
        calc M.count P = M.count P * 1 := (mul_one _).symm
          _ ≤ M.count P * P.natDegree := Nat.mul_le_mul_left _ hdegpos
          _ ≤ n := h1
      have hsub : Finset.Icc 1 (M.count P) ⊆ (Finset.Icc 1 n).filter (fun i => P ^ i ∣ f) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hi.1, hi.2.trans hcount_le⟩, ?_⟩
        have h1 : Multiset.replicate (M.count P) P ≤ M := Multiset.le_count_iff_replicate_le.1 le_rfl
        have h2 := Multiset.prod_dvd_prod_of_le h1
        rw [Multiset.prod_replicate, hprod] at h2
        exact (pow_dvd_pow P hi.2).trans h2
      have hcard : M.count P ≤ ((Finset.Icc 1 n).filter (fun i => P ^ i ∣ f)).card := by
        have := Finset.card_le_card hsub
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hw.le
    · rw [SelbergExact.ite_neg' hlt]
      have hw := wgt_nonpos hh (not_lt.1 hlt)
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hw
  -- the lines of the distinct factors of degree below h are among the lines of the penalty
  have hle : ∑ P ∈ M.toFinset, (if P.natDegree < h then
        ∑ i ∈ Finset.Icc 1 n, (if P ^ i ∣ f then wgt h P.natDegree else 0) else 0) ≤
      penalty z h n f := by
    rw [← Finset.sum_filter]
    unfold penalty
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro P hP
      rw [Finset.mem_filter, Multiset.mem_toFinset] at hP
      exact mem_midPrimes.2 ⟨(hM P hP.1).1, (hM P hP.1).2, hrough P hP.1, hP.2⟩
    · intro P hP _
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact (wgt_pos (mem_midPrimes.1 hP).2.2.2).le
      · exact le_rfl
  have hfin : (M.card : ℝ) - (n : ℝ) / h < b := by
    rw [hsum]
    exact ((Finset.sum_le_sum hterm).trans hle).trans_lt hpen
  linarith

/-- The case of a block of degree `2m`: at most three factors. -/
theorem card_factors_le_three {f : F[X]} {m z : ℕ} (hm : 1 ≤ m) (M : Multiset F[X])
    (hM : ∀ P ∈ M, P.Monic ∧ Irreducible P) (hprod : M.prod = f) (hdeg : f.natDegree = 2 * m)
    (hrough : ∀ P ∈ M, z < P.natDegree) (hpen : penalty z m (2 * m) f < 2) : M.card ≤ 3 := by
  have h := card_factors_lt hm M hM hprod hdeg hrough hpen
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : ((2 * m : ℕ) : ℝ) / m = 2 := by
    push_cast
    field_simp
  rw [h2] at h
  have h4 : (M.card : ℝ) < 4 := by linarith
  have h5 : M.card < 4 := by exact_mod_cast h4
  omega

end

/-! The axioms used: the standard three only. -/
#print axioms card_factors_lt
#print axioms card_factors_le_three

end LegendrePoly
