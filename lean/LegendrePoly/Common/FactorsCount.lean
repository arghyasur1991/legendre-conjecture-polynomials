import LegendrePoly.Common.WeightLemma

/-!
# Few factors in an interval: the inequality of the weighted sieve

Claims C-050 and C-058 (`common/CLAIMS.md`): Theorem 4 of `three_factors/docs/proof.md`, and the same for
an interval of any length.

Let `A₀` be monic of degree `n`, `h ≤ n`, `z ≤ h`, `1 ≤ y`, `b > 0`, and `l` a list of the monic irreducible
polynomials of degree at most `z`. Then the number of members `f` of the interval `{A₀ + r : deg r < h}` that
have no irreducible factor of degree at most `z` and fewer than `b + n / y` irreducible factors in all (counted
with multiplicity) is at least

    q ^ h - ∑_{P in l} q ^ (h - deg P) / G(⌊(h - deg P)/2⌋; the Q before P)                 (Buchstab, Selberg)
          - (1/b) ∑_{P irreducible, z < deg P < y} ∑_{i = 1}^{n} (1 - deg P / y) * B(P, i),

where `B(P, i) = q ^ (h - i deg P) / G(⌊(h - i deg P)/2⌋; l)` if `i deg P ≤ h`, `B(P, i) = 1` if
`h < i deg P ≤ n`, and `B(P, i) = 0` beyond (`factors_count`).

For a block (`n = 2m`, `h = y = m`, `b = 2`) "fewer than 4" is "at most three": `three_factors_count`, which is
Theorem 4 of that document. Everything is exact: there is no remainder term anywhere.
-/

namespace LegendrePoly

open Polynomial Finset UniqueFactorizationMonoid

open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- The normalized factors of a monic polynomial are monic and irreducible, and their product is the
polynomial. -/
theorem normalizedFactors_monic {f : F[X]} (hf : f.Monic) :
    (∀ P ∈ normalizedFactors f, P.Monic ∧ Irreducible P) ∧ (normalizedFactors f).prod = f := by
  have h1 : ∀ P ∈ normalizedFactors f, P.Monic ∧ Irreducible P := by
    intro P hP
    have hirr := irreducible_of_normalized_factor P hP
    have hnorm := normalize_normalized_factor P hP
    exact ⟨hnorm ▸ monic_normalize hirr.ne_zero, hirr⟩
  refine ⟨h1, ?_⟩
  have hassoc := prod_normalizedFactors hf.ne_zero
  have hmon : (normalizedFactors f).prod.Monic := by
    have := monic_multiset_prod_of_monic (normalizedFactors f) (fun P => P) (fun P hP => (h1 P hP).1)
    rwa [Multiset.map_id'] at this
  exact eq_of_monic_of_associated hmon hf hassoc

/-- The bound for the number of rough members of the interval divisible by `P ^ i`. -/
def powBound (h n : ℕ) (l : List F[X]) (P : F[X]) (i : ℕ) : ℝ :=
  if i * P.natDegree ≤ h then
    (Fintype.card F : ℝ) ^ (h - i * P.natDegree) /
      SelbergExact.G l.toFinset nm (fun Q => Q.natDegree) ((h - i * P.natDegree) / 2)
  else if i * P.natDegree ≤ n then 1 else 0

theorem penalty_nonneg (z h n : ℕ) (f : F[X]) : 0 ≤ penalty z h n f := by
  unfold penalty
  refine Finset.sum_nonneg fun P hP => Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact (wgt_pos (mem_midPrimes.1 hP).2.2.2).le
  · exact le_rfl

/-- The number of rough members of the interval divisible by `P ^ i` is at most `powBound`. -/
theorem card_rough_pow_le (A₀ : F[X]) {h n : ℕ} (hhn : h ≤ n) (hA : A₀.Monic) (hAd : A₀.natDegree = n)
    (l : List F[X]) (hl : ∀ Q ∈ l, Q.Monic ∧ Irreducible Q) {P : F[X]} (hP : P.Monic) (i : ℕ) :
    (((sift (blockF A₀ h) (fun f Q => Q ∣ f) l).filter (fun f => P ^ i ∣ f)).card : ℝ) ≤
      powBound h n l P i := by
  unfold powBound
  have hPi : (P ^ i).Monic := hP.pow i
  have hdeg : (P ^ i).natDegree = i * P.natDegree := hP.natDegree_pow i
  by_cases hle : i * P.natDegree ≤ h
  · rw [SelbergExact.ite_pos' hle]
    have hS : ∀ Q ∈ l.toFinset, Q.Monic ∧ Irreducible Q := fun Q hQ => hl Q (List.mem_toFinset.1 hQ)
    have hsel := selberg_block (A₀ := A₀) (m := h) ((h - i * P.natDegree) / 2) hPi hdeg l.toFinset hS
      (by omega)
    have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    have hG : 0 < SelbergExact.G l.toFinset nm (fun Q : F[X] => Q.natDegree) ((h - i * P.natDegree) / 2) :=
      SelbergExact.G_pos (fun Q hQ => one_lt_pow₀ hq (hS Q hQ).2.natDegree_pos.ne') _ _
    have hsub : (sift (blockF A₀ h) (fun f Q => Q ∣ f) l).filter (fun f => P ^ i ∣ f) ⊆
        (blockF A₀ h).filter (fun f => P ^ i ∣ f ∧ ∀ Q ∈ l.toFinset, ¬P ^ i * Q ∣ f) := by
      intro f hf
      simp only [sift, Finset.mem_filter] at hf ⊢
      refine ⟨hf.1.1, hf.2, fun Q hQ hdiv => hf.1.2 Q (List.mem_toFinset.1 hQ) ?_⟩
      exact (Dvd.intro_left (P ^ i) rfl).trans hdiv
    have hcard : (((sift (blockF A₀ h) (fun f Q => Q ∣ f) l).filter (fun f => P ^ i ∣ f)).card : ℝ) ≤
        (((blockF A₀ h).filter (fun f => P ^ i ∣ f ∧ ∀ Q ∈ l.toFinset, ¬P ^ i * Q ∣ f)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [le_div_iff₀ hG]
    exact (mul_le_mul_of_nonneg_right hcard hG.le).trans hsel
  · rw [SelbergExact.ite_neg' hle]
    by_cases hle2 : i * P.natDegree ≤ n
    · rw [SelbergExact.ite_pos' hle2]
      have hsub : (sift (blockF A₀ h) (fun f Q => Q ∣ f) l).filter (fun f => P ^ i ∣ f) ⊆
          (blockF A₀ h).filter (fun f => P ^ i ∣ f) := by
        intro f hf
        simp only [sift, Finset.mem_filter] at hf ⊢
        exact ⟨hf.1.1, hf.2⟩
      have h1 := card_filter_dvd_blockF_of_le (A := A₀) (m := h) hPi (by rw [hdeg]; omega)
      have h2 : ((blockF A₀ h).filter (fun f => P ^ i ∣ f)).card ≤ 1 := by
        rw [h1]
        split_ifs <;> simp
      exact_mod_cast (Finset.card_le_card hsub).trans h2
    · rw [SelbergExact.ite_neg' hle2]
      have hempty : (sift (blockF A₀ h) (fun f Q => Q ∣ f) l).filter (fun f => P ^ i ∣ f) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro f hf hdiv
        have hfb := monic_natDegree_of_mem_block' hhn hA hAd (mem_blockF.1 (Finset.mem_filter.1 hf).1)
        have := natDegree_le_of_dvd hdiv hfb.1.ne_zero
        rw [hdeg, hfb.2] at this
        exact hle2 this
      rw [hempty]
      simp

/-- **The inequality of the weighted sieve for an interval of any length** (`three_factors/docs/proof.md`, Theorem 4 in general
form): the members of `{A₀ + r : deg r < h}` without irreducible factors of degree at most `z` and with fewer
than `b + n / y` irreducible factors. The weights `(1 - deg P / y) / b` sit on the irreducible `P` with
`z < deg P < y`. -/
theorem factors_count (A₀ : F[X]) {h n z y : ℕ} (hy : 1 ≤ y) (hhn : h ≤ n) (hA : A₀.Monic)
    (hAd : A₀.natDegree = n) (hz : z ≤ h) (l : List F[X])
    (hl : ∀ P, P ∈ l ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z) {b : ℝ} (hb : 0 < b) :
    (Fintype.card F : ℝ) ^ h - buchSum (buchBound h) [] l -
        (1 / b) * ∑ P ∈ midPrimes z y, ∑ i ∈ Finset.Icc 1 n, wgt y P.natDegree * powBound h n l P i ≤
      (((blockF A₀ h).filter
        (fun f => (∀ P ∈ l, ¬P ∣ f) ∧ ((normalizedFactors f).card : ℝ) < b + (n : ℝ) / y)).card : ℝ) := by
  set R := sift (blockF A₀ h) (fun f P => P ∣ f) l with hR
  have hlm : ∀ P ∈ l, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ h := fun P hP =>
    ⟨((hl P).1 hP).1, ((hl P).1 hP).2.1, ((hl P).1 hP).2.2.trans hz⟩
  -- the rough members from below
  have hrough := rough_count_ge A₀ l hlm
  -- a light rough member has few factors
  have hpoint : ∀ f ∈ R, 1 - (1 / b) * penalty z y n f ≤
      if ((normalizedFactors f).card : ℝ) < b + (n : ℝ) / y then (1 : ℝ) else 0 := by
    intro f hf
    have hfR := Finset.mem_filter.1 hf
    have hfb := monic_natDegree_of_mem_block' hhn hA hAd (mem_blockF.1 hfR.1)
    have hpen := penalty_nonneg z y n f
    have hbinv : 0 < 1 / b := one_div_pos.2 hb
    by_cases hc : ((normalizedFactors f).card : ℝ) < b + (n : ℝ) / y
    · rw [SelbergExact.ite_pos' hc]
      nlinarith
    · rw [SelbergExact.ite_neg' hc]
      by_contra hneg
      have h1 : (1 / b) * penalty z y n f < 1 := by linarith [not_le.1 hneg]
      have hlt : penalty z y n f < b := by
        rw [one_div, inv_mul_lt_iff₀ hb, mul_one] at h1
        exact h1
      obtain ⟨hM, hprod⟩ := normalizedFactors_monic hfb.1
      refine hc (card_factors_lt hy (normalizedFactors f) hM hprod hfb.2 (fun P hP => ?_) hlt)
      by_contra hPz
      have hPl : P ∈ l := (hl P).2 ⟨(hM P hP).1, (hM P hP).2, not_lt.1 hPz⟩
      exact hfR.2 P hPl (dvd_of_mem_normalizedFactors hP)
  have h1 : ∑ f ∈ R, (1 - (1 / b) * penalty z y n f) ≤
      ((R.filter (fun f => ((normalizedFactors f).card : ℝ) < b + (n : ℝ) / y)).card : ℝ) := by
    refine (Finset.sum_le_sum hpoint).trans (le_of_eq ?_)
    rw [Finset.sum_boole]
  -- the sum of the penalties through the numbers of multiples of the prime powers
  have h2 : ∑ f ∈ R, penalty z y n f = ∑ P ∈ midPrimes z y, ∑ i ∈ Finset.Icc 1 n,
      wgt y P.natDegree * ((R.filter (fun f => P ^ i ∣ f)).card : ℝ) := by
    unfold penalty
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- each number of multiples against its bound
  have h3 : ∑ P ∈ midPrimes z y, ∑ i ∈ Finset.Icc 1 n,
        wgt y P.natDegree * ((R.filter (fun f => P ^ i ∣ f)).card : ℝ) ≤
      ∑ P ∈ midPrimes z y, ∑ i ∈ Finset.Icc 1 n, wgt y P.natDegree * powBound h n l P i := by
    refine Finset.sum_le_sum fun P hP => Finset.sum_le_sum fun i _ => ?_
    have hPm := mem_midPrimes.1 hP
    exact mul_le_mul_of_nonneg_left
      (card_rough_pow_le A₀ hhn hA hAd l (fun Q hQ => ⟨(hlm Q hQ).1, (hlm Q hQ).2.1⟩) hPm.1 i)
      (wgt_pos hPm.2.2.2).le
  have h4 : ∑ f ∈ R, (1 - (1 / b) * penalty z y n f) =
      (R.card : ℝ) - (1 / b) * ∑ f ∈ R, penalty z y n f := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
  have h5 : R.filter (fun f => ((normalizedFactors f).card : ℝ) < b + (n : ℝ) / y) =
      (blockF A₀ h).filter
        (fun f => (∀ P ∈ l, ¬P ∣ f) ∧ ((normalizedFactors f).card : ℝ) < b + (n : ℝ) / y) := by
    rw [hR]
    unfold sift
    rw [Finset.filter_filter]
  rw [h4, h2] at h1
  rw [h5] at h1
  have hbinv : 0 ≤ 1 / b := (one_div_pos.2 hb).le
  have h6 := mul_le_mul_of_nonneg_left h3 hbinv
  linarith

/-- **Theorem 4 of `three_factors/docs/proof.md`: the inequality of the weighted sieve for a block of degree `2m`.** -/
theorem three_factors_count (A₀ : F[X]) {m z : ℕ} (hm : 1 ≤ m) (hA : A₀.Monic) (hAd : A₀.natDegree = 2 * m)
    (hz : z < m) (l : List F[X]) (hl : ∀ P, P ∈ l ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z) :
    (Fintype.card F : ℝ) ^ m - buchSum (buchBound m) [] l -
        (1 / 2) * ∑ P ∈ midPrimes z m, ∑ i ∈ Finset.Icc 1 (2 * m),
          wgt m P.natDegree * powBound m (2 * m) l P i ≤
      (((blockF A₀ m).filter
        (fun f => (∀ P ∈ l, ¬P ∣ f) ∧ (normalizedFactors f).card ≤ 3)).card : ℝ) := by
  have h := factors_count A₀ (y := m) hm (by omega) hA hAd hz.le l hl (b := 2) (by norm_num)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : ((2 * m : ℕ) : ℝ) / m = 2 := by
    push_cast
    field_simp
  have hset : (blockF A₀ m).filter
      (fun f => (∀ P ∈ l, ¬P ∣ f) ∧ ((normalizedFactors f).card : ℝ) < 2 + ((2 * m : ℕ) : ℝ) / m) =
      (blockF A₀ m).filter (fun f => (∀ P ∈ l, ¬P ∣ f) ∧ (normalizedFactors f).card ≤ 3) := by
    refine Finset.filter_congr fun f _ => ?_
    rw [h2]
    constructor
    · rintro ⟨ha, hb⟩
      have h4 : ((normalizedFactors f).card : ℝ) < 4 := by linarith
      have h5 : (normalizedFactors f).card < 4 := by exact_mod_cast h4
      exact ⟨ha, by omega⟩
    · rintro ⟨ha, hb⟩
      have h5 : ((normalizedFactors f).card : ℝ) ≤ 3 := by exact_mod_cast hb
      exact ⟨ha, by linarith⟩
  rw [hset] at h
  exact h

/-- The list that the theorems ask for exists: the monic irreducible polynomials of degree at most `z`, without
repetition. -/
theorem exists_list_primes (z : ℕ) :
    ∃ l : List F[X], l.Nodup ∧ ∀ P, P ∈ l ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z := by
  refine ⟨((monicsLE z).filter (fun P => Irreducible P)).toList, Finset.nodup_toList _, fun P => ?_⟩
  rw [Finset.mem_toList, Finset.mem_filter, mem_monicsLE]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h3, h2⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-- If the bound of `three_factors_count` is positive, the block holds a polynomial with at most three
irreducible factors (and none of degree at most `z`). -/
theorem exists_three_factors (A₀ : F[X]) {m z : ℕ} (hm : 1 ≤ m) (hA : A₀.Monic) (hAd : A₀.natDegree = 2 * m)
    (hz : z < m) (l : List F[X]) (hl : ∀ P, P ∈ l ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z)
    (hpos : 0 < (Fintype.card F : ℝ) ^ m - buchSum (buchBound m) [] l -
      (1 / 2) * ∑ P ∈ midPrimes z m, ∑ i ∈ Finset.Icc 1 (2 * m),
        wgt m P.natDegree * powBound m (2 * m) l P i) :
    ∃ f ∈ block A₀ m, (∀ P : F[X], P.Monic → Irreducible P → P.natDegree ≤ z → ¬P ∣ f) ∧
      (normalizedFactors f).card ≤ 3 := by
  have h := three_factors_count A₀ hm hA hAd hz l hl
  have hcard : 0 < ((blockF A₀ m).filter
      (fun f => (∀ P ∈ l, ¬P ∣ f) ∧ (normalizedFactors f).card ≤ 3)).card := by
    have : (0 : ℝ) < (((blockF A₀ m).filter
        (fun f => (∀ P ∈ l, ¬P ∣ f) ∧ (normalizedFactors f).card ≤ 3)).card : ℝ) := lt_of_lt_of_le hpos h
    exact_mod_cast this
  obtain ⟨f, hf⟩ := Finset.card_pos.1 hcard
  rw [Finset.mem_filter] at hf
  exact ⟨f, mem_blockF.1 hf.1, fun P h1 h2 h3 => hf.2.1 P ((hl P).2 ⟨h1, h2, h3⟩), hf.2.2⟩

end

/-! The axioms used: the standard three only. -/
#print axioms factors_count
#print axioms three_factors_count
#print axioms exists_three_factors

end LegendrePoly
