import LegendrePoly.Common.SmoothCount

/-!
# The product over the primes: `V(z) ≥ exp(-(H_z + ε))`

Claim C-066 (`common/CLAIMS.md`). A step of the proof of `ThreeFactorsPositivity`
(`Targets.lean`): the analogue of Mertens' theorem, for every `q` at once.

`Vq F z = ∏_{d ≤ z} (1 - q ^ (-d)) ^ π(d)`. Take `-log(1 - x) ≤ ∑_{i ≤ I} x ^ i / i + 2 x ^ (I + 1)` with
`x = q ^ (-d)` and `I = ⌊z/d⌋`. The main part, `∑_{d ≤ z} π(d) ∑_{i ≤ ⌊z/d⌋} q ^ (-d i) / i`, regroups by
`N = d i ≤ z` into `∑_{N ≤ z} (1/(N q ^ N)) ∑_{d ∣ N} d π(d) = ∑_{N ≤ z} 1/N` (`sum_divisors_primeCount`), and
the rest is at most `epsM q z = ∑_{d ≤ z} 2 / (d q ^ (d ⌊z/d⌋))`.
-/

namespace LegendrePoly

open Polynomial Finset

open scoped Classical

noncomputable section

/-- The harmonic number `1 + 1/2 + … + 1/n`, as a real number. -/
def Hs (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / i

/-- The error term of the product formula. -/
def epsM (q z : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 z, 2 / ((d : ℝ) * (q : ℝ) ^ (d * (z / d)))

theorem sum_range_succ_div_eq_sum_Icc (x : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ (i + 1) / ((i : ℝ) + 1) = ∑ i ∈ Finset.Icc 1 n, x ^ i / (i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    rfl

/-- The logarithm series, cut after `n` terms. -/
theorem neg_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    -Real.log (1 - x) ≤ ∑ i ∈ Finset.Icc 1 n, x ^ i / (i : ℝ) + 2 * x ^ (n + 1) := by
  have habs : |x| < 1 := by
    rw [abs_of_nonneg hx0]
    linarith
  have h := Real.abs_log_sub_add_sum_range_le habs n
  rw [abs_of_nonneg hx0, sum_range_succ_div_eq_sum_Icc] at h
  have h1 := (abs_le.1 h).1
  have hp : 0 ≤ x ^ (n + 1) := pow_nonneg hx0 _
  have h2 : x ^ (n + 1) / (1 - x) ≤ 2 * x ^ (n + 1) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

variable {F : Type*} [Field F] [Fintype F]

/-- The logarithm of the product, degree by degree. -/
theorem log_Vq (z : ℕ) :
    Real.log (Vq F z) =
      ∑ d ∈ Finset.Icc 1 z, (primeCount F d : ℝ) * Real.log (1 - ((Fintype.card F : ℝ) ^ d)⁻¹) := by
  unfold Vq SelbergExact.VV
  have hne : ∀ P ∈ irrLE (F := F) z, (1 - (nm P)⁻¹) ≠ 0 := by
    intro P hP
    have h1 := one_lt_nm (mem_irrLE.1 hP).2.2
    have h2 : (nm P)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  rw [Real.log_prod hne]
  have hmaps : ∀ P ∈ irrLE (F := F) z, P.natDegree ∈ Finset.Icc 1 z := by
    intro P hP
    have := mem_irrLE.1 hP
    exact Finset.mem_Icc.2 ⟨this.2.2.natDegree_pos, this.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdz := (Finset.mem_Icc.1 hd).2
  have hfib : (irrLE (F := F) z).filter (fun P => P.natDegree = d) = irr d := by
    ext P
    simp only [Finset.mem_filter, mem_irrLE, mem_irr]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩
      exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h4, h3⟩
      exact ⟨⟨h1, by omega, h3⟩, h4⟩
  rw [hfib]
  have hterm : ∀ P ∈ irr (F := F) d, Real.log (1 - (nm P)⁻¹) =
      Real.log (1 - ((Fintype.card F : ℝ) ^ d)⁻¹) := by
    intro P hP
    unfold nm
    rw [(mem_irr.1 hP).2.1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- **The main part regroups into the harmonic number.** -/
theorem sum_primeCount_pow_div (z : ℕ) :
    ∑ d ∈ Finset.Icc 1 z, (primeCount F d : ℝ) *
        ∑ i ∈ Finset.Icc 1 (z / d), (((Fintype.card F : ℝ) ^ d)⁻¹) ^ i / (i : ℝ) = Hs z := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  set r : ℝ := (Fintype.card F : ℝ)⁻¹ with hr
  -- as a triple sum with indicators
  have h1 : ∀ d ∈ Finset.Icc 1 z, (primeCount F d : ℝ) *
      ∑ i ∈ Finset.Icc 1 (z / d), (((Fintype.card F : ℝ) ^ d)⁻¹) ^ i / (i : ℝ) =
      ∑ i ∈ Finset.Icc 1 z, ∑ N ∈ Finset.Icc 1 z,
        if i * d = N then (primeCount F d : ℝ) * r ^ N / (i : ℝ) else 0 := by
    intro d hd
    have hd1 := (Finset.mem_Icc.1 hd).1
    have hset : Finset.Icc 1 (z / d) = (Finset.Icc 1 z).filter (fun i => i * d ≤ z) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_filter, Nat.le_div_iff_mul_le hd1]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, ?_⟩, h2⟩
        calc i = i * 1 := (mul_one i).symm
          _ ≤ i * d := Nat.mul_le_mul_left i hd1
          _ ≤ z := h2
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨h1, h2⟩
    rw [hset, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 := (Finset.mem_Icc.1 hi).1
    rw [Finset.sum_ite_eq (Finset.Icc 1 z) (i * d)]
    have hpos : 1 ≤ i * d := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hpow : (((Fintype.card F : ℝ) ^ d)⁻¹) ^ i = r ^ (i * d) := by
      rw [hr, ← inv_pow, ← pow_mul, mul_comm]
    by_cases hle : i * d ≤ z
    · rw [SelbergExact.ite_pos' hle, SelbergExact.ite_pos' (Finset.mem_Icc.2 ⟨hpos, hle⟩), hpow]
      ring
    · rw [SelbergExact.ite_neg' hle, SelbergExact.ite_neg' (fun h => hle (Finset.mem_Icc.1 h).2)]
  rw [Finset.sum_congr rfl h1]
  -- bring the sum over N outside, then evaluate the inner sums
  have h3 : ∑ d ∈ Finset.Icc 1 z, ∑ i ∈ Finset.Icc 1 z, ∑ N ∈ Finset.Icc 1 z,
        (if i * d = N then (primeCount F d : ℝ) * r ^ N / (i : ℝ) else 0) =
      ∑ N ∈ Finset.Icc 1 z, (1 : ℝ) / N := by
    have hswap : ∑ d ∈ Finset.Icc 1 z, ∑ i ∈ Finset.Icc 1 z, ∑ N ∈ Finset.Icc 1 z,
        (if i * d = N then (primeCount F d : ℝ) * r ^ N / (i : ℝ) else 0) =
        ∑ N ∈ Finset.Icc 1 z, ∑ d ∈ Finset.Icc 1 z, ∑ i ∈ Finset.Icc 1 z,
          (if i * d = N then (primeCount F d : ℝ) * r ^ N / (i : ℝ) else 0) := by
      have e1 : ∀ d ∈ Finset.Icc 1 z, ∑ i ∈ Finset.Icc 1 z, ∑ N ∈ Finset.Icc 1 z,
          (if i * d = N then (primeCount F d : ℝ) * r ^ N / (i : ℝ) else 0) =
          ∑ N ∈ Finset.Icc 1 z, ∑ i ∈ Finset.Icc 1 z,
            (if i * d = N then (primeCount F d : ℝ) * r ^ N / (i : ℝ) else 0) := fun d _ => Finset.sum_comm
      rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun N hN => ?_
    obtain ⟨hN1, hNz⟩ := Finset.mem_Icc.1 hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    -- the inner sum over i
    have hinner : ∀ d ∈ Finset.Icc 1 z, (∑ i ∈ Finset.Icc 1 z,
        if i * d = N then (primeCount F d : ℝ) * r ^ N / (i : ℝ) else 0) =
        if d ∣ N then (d : ℝ) * (primeCount F d : ℝ) * (r ^ N / N) else 0 := by
      intro d hd
      have hd1 := (Finset.mem_Icc.1 hd).1
      by_cases hdv : d ∣ N
      · rw [SelbergExact.ite_pos' hdv]
        obtain ⟨c, hc⟩ := hdv
        have hcpos : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with h0 | h0
          · rw [h0, mul_zero] at hc; omega
          · exact h0
        have hcle : c ≤ z := by
          calc c = 1 * c := (one_mul c).symm
            _ ≤ d * c := Nat.mul_le_mul_right c hd1
            _ = N := hc.symm
            _ ≤ z := hNz
        rw [Finset.sum_eq_single_of_mem c (Finset.mem_Icc.2 ⟨hcpos, hcle⟩)]
        · rw [SelbergExact.ite_pos' (by rw [mul_comm]; exact hc.symm)]
          have hc0 : (0 : ℝ) < c := by exact_mod_cast hcpos
          have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
          have hNr : (N : ℝ) = d * c := by exact_mod_cast hc
          rw [hNr]
          field_simp
        · intro i _ hic
          refine SelbergExact.ite_neg' (fun h => hic ?_) _ _
          have : i * d = c * d := by rw [h, hc, mul_comm]
          exact Nat.eq_of_mul_eq_mul_right (by omega) this
      · rw [SelbergExact.ite_neg' hdv]
        exact Finset.sum_eq_zero fun i _ => SelbergExact.ite_neg' (fun h => hdv ⟨i, by rw [← h, mul_comm]⟩) _ _
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hdivs : (Finset.Icc 1 z).filter (fun d => d ∣ N) = N.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        have hle := Nat.le_of_dvd (by omega) h
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), by omega⟩, h⟩
    rw [hdivs, ← Finset.sum_mul]
    have hneck : ∑ d ∈ N.divisors, (d : ℝ) * (primeCount F d : ℝ) = (Fintype.card F : ℝ) ^ N := by
      exact_mod_cast sum_divisors_primeCount (F := F) N hN1
    rw [hneck, hr, inv_pow]
    field_simp
  rw [h3]
  rfl

/-- **The product over the primes from below**: `-log V(z) ≤ H_z + epsM`. -/
theorem neg_log_Vq_le (z : ℕ) : -Real.log (Vq F z) ≤ Hs z + epsM (Fintype.card F) z := by
  have hq1 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq : (0 : ℝ) < Fintype.card F := by linarith
  rw [log_Vq, ← Finset.sum_neg_distrib, ← sum_primeCount_pow_div (F := F) z]
  unfold epsM
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  have hd1 := (Finset.mem_Icc.1 hd).1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hqd : (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ d := by
    calc (2 : ℝ) ≤ Fintype.card F := hq1
      _ = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Fintype.card F : ℝ) ^ d := pow_le_pow_right₀ (by linarith) hd1
  have hx0 : 0 ≤ ((Fintype.card F : ℝ) ^ d)⁻¹ := by positivity
  have hx : ((Fintype.card F : ℝ) ^ d)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using hqd
  have hlog := neg_log_one_sub_le hx0 hx (z / d)
  have hpc : (primeCount F d : ℝ) * ((Fintype.card F : ℝ) ^ d)⁻¹ ≤ 1 / d := by
    have hle : ((d * primeCount F d : ℕ) : ℝ) ≤ ((Fintype.card F ^ d : ℕ) : ℝ) := by
      exact_mod_cast mul_primeCount_le (F := F) d hd1
    push_cast at hle
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hd0]
    linarith
  have hpcn : (0 : ℝ) ≤ primeCount F d := Nat.cast_nonneg _
  have hrem : (primeCount F d : ℝ) * (2 * (((Fintype.card F : ℝ) ^ d)⁻¹) ^ (z / d + 1)) ≤
      2 / ((d : ℝ) * (Fintype.card F : ℝ) ^ (d * (z / d))) := by
    have e : (((Fintype.card F : ℝ) ^ d)⁻¹) ^ (z / d + 1) =
        ((Fintype.card F : ℝ) ^ d)⁻¹ * ((Fintype.card F : ℝ) ^ (d * (z / d)))⁻¹ := by
      rw [pow_succ, inv_pow, ← pow_mul]
      exact mul_comm _ _
    rw [e]
    have hpos : (0 : ℝ) ≤ ((Fintype.card F : ℝ) ^ (d * (z / d)))⁻¹ := by positivity
    calc (primeCount F d : ℝ) * (2 * (((Fintype.card F : ℝ) ^ d)⁻¹ * ((Fintype.card F : ℝ) ^ (d * (z / d)))⁻¹))
        = 2 * ((primeCount F d : ℝ) * ((Fintype.card F : ℝ) ^ d)⁻¹) *
            ((Fintype.card F : ℝ) ^ (d * (z / d)))⁻¹ := by ring
      _ ≤ 2 * (1 / d) * ((Fintype.card F : ℝ) ^ (d * (z / d)))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = 2 / ((d : ℝ) * (Fintype.card F : ℝ) ^ (d * (z / d))) := by
          field_simp
  calc -((primeCount F d : ℝ) * Real.log (1 - ((Fintype.card F : ℝ) ^ d)⁻¹))
      = (primeCount F d : ℝ) * (-Real.log (1 - ((Fintype.card F : ℝ) ^ d)⁻¹)) := by ring
    _ ≤ (primeCount F d : ℝ) * (∑ i ∈ Finset.Icc 1 (z / d), (((Fintype.card F : ℝ) ^ d)⁻¹) ^ i / (i : ℝ) +
          2 * (((Fintype.card F : ℝ) ^ d)⁻¹) ^ (z / d + 1)) := mul_le_mul_of_nonneg_left hlog hpcn
    _ = (primeCount F d : ℝ) * ∑ i ∈ Finset.Icc 1 (z / d), (((Fintype.card F : ℝ) ^ d)⁻¹) ^ i / (i : ℝ) +
          (primeCount F d : ℝ) * (2 * (((Fintype.card F : ℝ) ^ d)⁻¹) ^ (z / d + 1)) := by ring
    _ ≤ _ := by linarith

theorem Vq_pos (z : ℕ) : 0 < Vq F z :=
  SelbergExact.VV_pos fun _ hP => one_lt_nm (mem_irrLE.1 hP).2.2

/-- `V(z) ≥ exp(-(H_z + epsM))`. -/
theorem exp_le_Vq (z : ℕ) : Real.exp (-(Hs z + epsM (Fintype.card F) z)) ≤ Vq F z := by
  have h := neg_log_Vq_le (F := F) z
  have h2 : -(Hs z + epsM (Fintype.card F) z) ≤ Real.log (Vq F z) := by linarith
  calc Real.exp (-(Hs z + epsM (Fintype.card F) z)) ≤ Real.exp (Real.log (Vq F z)) := Real.exp_le_exp.2 h2
    _ = Vq F z := Real.exp_log (Vq_pos z)

end

/-! The axioms used: the standard three only. -/
#print axioms exp_le_Vq

end LegendrePoly
