import LegendrePoly.Common.FactorsCount

/-!
# The number of irreducible polynomials of each degree

Claim C-062 (`common/CLAIMS.md`). A step towards `ThreeFactorsPositivity`
(`Targets.lean`).

`primeCount F d` is the number of monic irreducible polynomials of degree `d` over `F`. Then

    ∑_{d ∣ k} d * primeCount F d = q ^ k        (k ≥ 1),

and so `d * primeCount F d ≤ q ^ d`.

Proof: every monic `f` of degree `k` has `k = ∑ deg P` over the pairs `(P, i)` with `P ^ i ∣ f`. Summing over
all `q ^ k` such `f`, and counting the multiples of `P ^ i` (`card_filter_dvd_monics`), gives
`k q ^ k = ∑_{i d ≤ k} d * primeCount d * q ^ (k - i d)`. The same for `k + 1`, minus `q` times this, leaves the
terms with `i d = k + 1`.
-/

namespace LegendrePoly

open Polynomial Finset UniqueFactorizationMonoid

open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- The monic irreducible polynomials of degree `d`. -/
def irr (d : ℕ) : Finset F[X] := (monics d).filter (fun P => Irreducible P)

/-- The monic irreducible polynomials of degree at most `n`. -/
def irrLE (n : ℕ) : Finset F[X] := (monicsLE n).filter (fun P => Irreducible P)

/-- The number of monic irreducible polynomials of degree `d` over `F`. -/
def primeCount (F : Type*) [Field F] [Fintype F] (d : ℕ) : ℕ := (irr (F := F) d).card

theorem mem_irr {d : ℕ} {P : F[X]} : P ∈ irr d ↔ P.Monic ∧ P.natDegree = d ∧ Irreducible P := by
  simp only [irr, Finset.mem_filter, mem_monics, and_assoc]

theorem mem_irrLE {n : ℕ} {P : F[X]} : P ∈ irrLE n ↔ P.Monic ∧ P.natDegree ≤ n ∧ Irreducible P := by
  simp only [irrLE, Finset.mem_filter, mem_monicsLE, and_assoc]

omit [Fintype F] in
/-- For a monic irreducible `P`: `P ^ i ∣ f` exactly when `i` is at most the multiplicity of `P` among the
normalized factors of `f`. -/
theorem pow_dvd_iff_le_count {P f : F[X]} (hP : P.Monic) (hPi : Irreducible P) (hf : f ≠ 0) (i : ℕ) :
    P ^ i ∣ f ↔ i ≤ (normalizedFactors f).count P := by
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero i hP.ne_zero) hf, normalizedFactors_pow,
    normalizedFactors_irreducible hPi, hP.normalize_eq_self, Multiset.nsmul_singleton,
    Multiset.le_count_iff_replicate_le]

omit [Fintype F] in
/-- The number of `i` in `1, …, n` with `P ^ i ∣ f` is the multiplicity of `P` in `f` (for `n ≥ deg f`). -/
theorem sum_pow_dvd_eq_count {P f : F[X]} {k n : ℕ} (hP : P.Monic) (hPi : Irreducible P) (hf : f.Monic)
    (hk : f.natDegree = k) (hkn : k ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, if P ^ i ∣ f then 1 else 0) = (normalizedFactors f).count P := by
  have hc : (normalizedFactors f).count P ≤ n := by
    have h1 : P ^ (normalizedFactors f).count P ∣ f := (pow_dvd_iff_le_count hP hPi hf.ne_zero _).2 le_rfl
    have h2 := natDegree_le_of_dvd h1 hf.ne_zero
    rw [hP.natDegree_pow, hk] at h2
    have h3 : 1 ≤ P.natDegree := hPi.natDegree_pos
    calc (normalizedFactors f).count P = (normalizedFactors f).count P * 1 := (mul_one _).symm
      _ ≤ (normalizedFactors f).count P * P.natDegree := Nat.mul_le_mul_left _ h3
      _ ≤ k := h2
      _ ≤ n := hkn
  rw [← Finset.card_filter]
  have hset : (Finset.Icc 1 n).filter (fun i => P ^ i ∣ f) = Finset.Icc 1 ((normalizedFactors f).count P) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, pow_dvd_iff_le_count hP hPi hf.ne_zero]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, h3.trans hc⟩, h3⟩
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]

omit [Fintype F] in
/-- The degree of a monic `f` is the sum of `deg P` over the pairs `(P, i)` with `P ^ i ∣ f`. -/
theorem natDegree_eq_sum_pow_dvd [Fintype F] {f : F[X]} {k n : ℕ} (hf : f.Monic) (hk : f.natDegree = k)
    (hkn : k ≤ n) :
    k = ∑ P ∈ irrLE (F := F) n, (∑ i ∈ Finset.Icc 1 n, if P ^ i ∣ f then 1 else 0) * P.natDegree := by
  obtain ⟨hM, hprod⟩ := normalizedFactors_monic hf
  have h1 : k = ∑ P ∈ (normalizedFactors f).toFinset, (normalizedFactors f).count P * P.natDegree := by
    rw [← hk]
    conv_lhs => rw [← hprod]
    rw [natDegree_multiset_prod_of_monic _ (fun P hP => (hM P hP).1), Finset.sum_multiset_map_count]
    simp only [smul_eq_mul]
  have hsub : (normalizedFactors f).toFinset ⊆ irrLE (F := F) n := by
    intro P hP
    have hPM := Multiset.mem_toFinset.1 hP
    refine mem_irrLE.2 ⟨(hM P hPM).1, ?_, (hM P hPM).2⟩
    have := natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hPM) hf.ne_zero
    omega
  have h2 : ∀ P ∈ irrLE (F := F) n, (∑ i ∈ Finset.Icc 1 n, if P ^ i ∣ f then 1 else 0) * P.natDegree =
      (normalizedFactors f).count P * P.natDegree := by
    intro P hP
    have hPm := mem_irrLE.1 hP
    rw [sum_pow_dvd_eq_count hPm.1 hPm.2.2 hf hk hkn]
  rw [Finset.sum_congr rfl h2, h1]
  exact Finset.sum_subset hsub (fun P _ hP => by
    rw [Multiset.count_eq_zero_of_notMem (fun h => hP (Multiset.mem_toFinset.2 h)), zero_mul])

/-- The number of monic polynomials of degree `k` divisible by `P ^ i`. -/
theorem card_monics_pow_dvd {P : F[X]} (hP : P.Monic) (i k : ℕ) :
    ((monics (F := F) k).filter (fun f => P ^ i ∣ f)).card =
      if i * P.natDegree ≤ k then Fintype.card F ^ (k - i * P.natDegree) else 0 := by
  have hdeg : (P ^ i).natDegree = i * P.natDegree := hP.natDegree_pow i
  by_cases h : i * P.natDegree ≤ k
  · rw [SelbergExact.ite_pos' h]
    exact card_filter_dvd_monics (hP.pow i) hdeg h
  · rw [SelbergExact.ite_neg' h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f hf hdiv
    have hfm := mem_monics.1 hf
    have := natDegree_le_of_dvd hdiv hfm.1.ne_zero
    rw [hdeg, hfm.2] at this
    exact h this

/-- **Counting the pairs `(f, P ^ i)` with `P ^ i ∣ f`, `f` monic of degree `k`, in two ways.** -/
theorem mul_pow_eq_sum_primeCount {k n : ℕ} (hkn : k ≤ n) :
    k * Fintype.card F ^ k = ∑ d ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
      if i * d ≤ k then d * primeCount F d * Fintype.card F ^ (k - i * d) else 0 := by
  -- sum the degree over all monic polynomials of degree k
  have h1 : k * Fintype.card F ^ k = ∑ f ∈ monics (F := F) k,
      ∑ P ∈ irrLE (F := F) n, (∑ i ∈ Finset.Icc 1 n, if P ^ i ∣ f then 1 else 0) * P.natDegree := by
    rw [← Finset.sum_congr rfl fun f hf =>
      natDegree_eq_sum_pow_dvd (mem_monics.1 hf).1 (mem_monics.1 hf).2 hkn]
    rw [Finset.sum_const, card_monics, smul_eq_mul, mul_comm]
  -- change the order of summation and count the multiples
  have h2 : ∑ f ∈ monics (F := F) k,
      ∑ P ∈ irrLE (F := F) n, (∑ i ∈ Finset.Icc 1 n, if P ^ i ∣ f then 1 else 0) * P.natDegree =
      ∑ P ∈ irrLE (F := F) n, ∑ i ∈ Finset.Icc 1 n,
        if i * P.natDegree ≤ k then P.natDegree * Fintype.card F ^ (k - i * P.natDegree) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P hP => ?_
    have hPm := (mem_irrLE.1 hP).1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc := card_monics_pow_dvd hPm i k
    have h3 : ∑ f ∈ monics (F := F) k, (if P ^ i ∣ f then 1 else 0) * P.natDegree =
        ((monics (F := F) k).filter (fun f => P ^ i ∣ f)).card * P.natDegree := by
      rw [Finset.card_filter, Finset.sum_mul]
    rw [h3, hc]
    split_ifs
    · ring
    · ring
  -- group the irreducible polynomials by their degree
  have h4 : ∑ P ∈ irrLE (F := F) n, ∑ i ∈ Finset.Icc 1 n,
        (if i * P.natDegree ≤ k then P.natDegree * Fintype.card F ^ (k - i * P.natDegree) else 0) =
      ∑ d ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 n,
        if i * d ≤ k then d * primeCount F d * Fintype.card F ^ (k - i * d) else 0 := by
    have hmaps : ∀ P ∈ irrLE (F := F) n, P.natDegree ∈ Finset.Icc 1 n := by
      intro P hP
      have := mem_irrLE.1 hP
      exact Finset.mem_Icc.2 ⟨this.2.2.natDegree_pos, this.2.1⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn := (Finset.mem_Icc.1 hd).2
    have hfib : (irrLE (F := F) n).filter (fun P => P.natDegree = d) = irr d := by
      ext P
      simp only [Finset.mem_filter, mem_irrLE, mem_irr]
      constructor
      · rintro ⟨⟨h1, _, h3⟩, h4⟩
        exact ⟨h1, h4, h3⟩
      · rintro ⟨h1, h4, h3⟩
        exact ⟨⟨h1, by omega, h3⟩, h4⟩
    rw [hfib]
    have h5 : ∀ P ∈ irr (F := F) d, (∑ i ∈ Finset.Icc 1 n,
        if i * P.natDegree ≤ k then P.natDegree * Fintype.card F ^ (k - i * P.natDegree) else 0) =
        ∑ i ∈ Finset.Icc 1 n, if i * d ≤ k then d * Fintype.card F ^ (k - i * d) else 0 := by
      intro P hP
      rw [(mem_irr.1 hP).2.1]
    rw [Finset.sum_congr rfl h5, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold primeCount
    split_ifs
    · ring
    · ring
  rw [h1, h2, h4]

/-- **The number of irreducible polynomials:** `∑_{d ∣ k} d * primeCount d = q ^ k`. -/
theorem sum_divisors_primeCount (k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, d * primeCount F d = Fintype.card F ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hA := mul_pow_eq_sum_primeCount (F := F) (k := j + 1) (n := j + 1) le_rfl
  have hB := mul_pow_eq_sum_primeCount (F := F) (k := j) (n := j + 1) (Nat.le_succ j)
  -- term by term
  have hterm : ∀ d ∈ Finset.Icc 1 (j + 1), ∀ i ∈ Finset.Icc 1 (j + 1),
      (if i * d ≤ j + 1 then d * primeCount F d * Fintype.card F ^ (j + 1 - i * d) else 0) =
        Fintype.card F * (if i * d ≤ j then d * primeCount F d * Fintype.card F ^ (j - i * d) else 0) +
          (if i * d = j + 1 then d * primeCount F d else 0) := by
    intro d _ i _
    by_cases h1 : i * d ≤ j
    · have h2 : i * d ≤ j + 1 := by omega
      have h3 : ¬i * d = j + 1 := by omega
      rw [SelbergExact.ite_pos' h1, SelbergExact.ite_pos' h2, SelbergExact.ite_neg' h3,
        show j + 1 - i * d = (j - i * d) + 1 by omega, pow_succ]
      ring
    · by_cases h3 : i * d = j + 1
      · have h2 : i * d ≤ j + 1 := by omega
        rw [SelbergExact.ite_neg' h1, SelbergExact.ite_pos' h2, SelbergExact.ite_pos' h3, h3]
        simp
      · have h2 : ¬i * d ≤ j + 1 := by omega
        rw [SelbergExact.ite_neg' h1, SelbergExact.ite_neg' h2, SelbergExact.ite_neg' h3]
        simp
  have hsplit : (j + 1) * Fintype.card F ^ (j + 1) = Fintype.card F * (j * Fintype.card F ^ j) +
      ∑ d ∈ Finset.Icc 1 (j + 1), ∑ i ∈ Finset.Icc 1 (j + 1),
        (if i * d = j + 1 then d * primeCount F d else 0) := by
    rw [hA, hB, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => hterm d hd i hi
  -- the pairs with i d = j + 1 are the divisors of j + 1
  have hdiv : ∑ d ∈ Finset.Icc 1 (j + 1), ∑ i ∈ Finset.Icc 1 (j + 1),
      (if i * d = j + 1 then d * primeCount F d else 0) = ∑ d ∈ (j + 1).divisors, d * primeCount F d := by
    have hinner : ∀ d ∈ Finset.Icc 1 (j + 1), (∑ i ∈ Finset.Icc 1 (j + 1),
        if i * d = j + 1 then d * primeCount F d else 0) = if d ∣ j + 1 then d * primeCount F d else 0 := by
      intro d hd
      have hd1 := (Finset.mem_Icc.1 hd).1
      by_cases hdv : d ∣ j + 1
      · rw [SelbergExact.ite_pos' hdv]
        obtain ⟨c, hc⟩ := hdv
        have hcpos : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · rw [h0, mul_zero] at hc; omega
          · exact h0
        have hcle : c ≤ j + 1 := by
          calc c = 1 * c := (one_mul c).symm
            _ ≤ d * c := Nat.mul_le_mul_right c hd1
            _ = j + 1 := hc.symm
        rw [Finset.sum_eq_single_of_mem c (Finset.mem_Icc.2 ⟨hcpos, hcle⟩)]
        · rw [SelbergExact.ite_pos' (by rw [mul_comm]; exact hc.symm)]
        · intro i _ hic
          refine SelbergExact.ite_neg' (fun h => hic ?_) _ _
          have : i * d = c * d := by rw [h, hc, mul_comm]
          exact Nat.eq_of_mul_eq_mul_right (by omega) this
      · rw [SelbergExact.ite_neg' hdv]
        exact Finset.sum_eq_zero fun i _ => SelbergExact.ite_neg' (fun h => hdv ⟨i, by rw [← h, mul_comm]⟩) _ _
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
  rw [hdiv] at hsplit
  have hq : (j + 1) * Fintype.card F ^ (j + 1) = Fintype.card F * (j * Fintype.card F ^ j) +
      Fintype.card F ^ (j + 1) := by
    rw [pow_succ]
    ring
  omega

/-- `d * primeCount d ≤ q ^ d`. -/
theorem mul_primeCount_le (d : ℕ) (hd : 1 ≤ d) : d * primeCount F d ≤ Fintype.card F ^ d := by
  rw [← sum_divisors_primeCount (F := F) d hd]
  exact Finset.single_le_sum (f := fun e => e * primeCount F e) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self d (by omega))

end

/-! The axioms used: the standard three only. -/
#print axioms sum_divisors_primeCount
#print axioms mul_primeCount_le

end LegendrePoly
