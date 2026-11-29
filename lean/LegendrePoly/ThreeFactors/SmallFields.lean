import LegendrePoly.ThreeFactors.ExactChain

/-!
# The fields with 2, 3 and 4 elements, degrees `2 ≤ m ≤ 29`

Claim C-069 (`three_factors/CLAIMS.md`). For these fields the quantity of
`ThreeFactorsPositivity` is at least `q ^ m / (7 m)` at every `m` from 2 to 29, by the exact chain
(`exact_chain_ge`).

* The numbers of monic irreducible polynomials of degree `≤ 4` come from the identity
  `∑_{d ∣ k} d π(d) = q ^ k` (`sum_divisors_primeCount`).
* For each `m` the rational number `c = LxQ - K1Q - NstQ` is evaluated by Lean's kernel, which checks
  `1 ≤ 7 m c` (`decide +kernel`: no compiled code is trusted, the axioms stay the standard three). The choice of
  `z` for each `m` is the one found by `three_factors/tools/exact_chain_design.py`; any `z` that passes would do.
-/

namespace LegendrePoly

/-- The numbers of monic irreducible polynomials of degree 1 to 4 over the field with two elements. -/
def pcTwo (k : ℕ) : ℕ := if k = 1 then 2 else if k = 2 then 1 else if k = 3 then 2 else if k = 4 then 3 else 0

/-- Degrees 1 to 3 over the field with three elements. -/
def pcThree (k : ℕ) : ℕ := if k = 1 then 3 else if k = 2 then 3 else if k = 3 then 8 else 0

/-- Degrees 1 and 2 over the field with four elements. -/
def pcFour (k : ℕ) : ℕ := if k = 1 then 4 else if k = 2 then 6 else 0

/-- The sieving limit used at degree `m`, for two elements. -/
def zTwo (m : ℕ) : ℕ := if m ≤ 2 then 0 else if m ≤ 3 then 1 else if m ≤ 18 then 2 else if m ≤ 25 then 3 else 4

/-- For three elements. -/
def zThree (m : ℕ) : ℕ := if m ≤ 4 then 0 else if m ≤ 10 then 1 else if m ≤ 22 then 2 else 3

/-- For four elements. -/
def zFour (m : ℕ) : ℕ := if m ≤ 5 then 0 else if m ≤ 12 then 1 else 2

set_option maxRecDepth 1000000 in
/-- The 28 values for the field with two elements, evaluated by the kernel. -/
theorem cert_two : ∀ m ∈ Finset.Icc 2 29, zTwo m < m ∧ zTwo m ≤ 4 ∧
    1 ≤ 7 * (m : ℚ) *
      (LxQ 2 pcTwo m (zTwo m) - K1Q 2 m (zTwo m) (GxQ 2 pcTwo (zTwo m)) - NstQ 2 m (zTwo m)) := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- The 28 values for the field with three elements. -/
theorem cert_three : ∀ m ∈ Finset.Icc 2 29, zThree m < m ∧ zThree m ≤ 3 ∧
    1 ≤ 7 * (m : ℚ) *
      (LxQ 3 pcThree m (zThree m) - K1Q 3 m (zThree m) (GxQ 3 pcThree (zThree m)) - NstQ 3 m (zThree m)) := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- The 28 values for the field with four elements. -/
theorem cert_four : ∀ m ∈ Finset.Icc 2 29, zFour m < m ∧ zFour m ≤ 2 ∧
    1 ≤ 7 * (m : ℚ) *
      (LxQ 4 pcFour m (zFour m) - K1Q 4 m (zFour m) (GxQ 4 pcFour (zFour m)) - NstQ 4 m (zFour m)) := by
  decide +kernel

open Polynomial

variable {F : Type*} [Field F] [Fintype F]

theorem primeCount_one_eq : primeCount F 1 = Fintype.card F := by
  have h := sum_divisors_primeCount (F := F) 1 (by norm_num)
  simpa using h

theorem primeCount_two_eq : primeCount F 1 + 2 * primeCount F 2 = Fintype.card F ^ 2 := by
  have h := sum_divisors_primeCount (F := F) 2 (by norm_num)
  have d : Nat.divisors 2 = {1, 2} := by decide
  rw [d, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  omega

theorem primeCount_three_eq : primeCount F 1 + 3 * primeCount F 3 = Fintype.card F ^ 3 := by
  have h := sum_divisors_primeCount (F := F) 3 (by norm_num)
  have d : Nat.divisors 3 = {1, 3} := by decide
  rw [d, Finset.sum_insert (by decide), Finset.sum_singleton] at h
  omega

theorem primeCount_four_eq :
    primeCount F 1 + 2 * primeCount F 2 + 4 * primeCount F 4 = Fintype.card F ^ 4 := by
  have h := sum_divisors_primeCount (F := F) 4 (by norm_num)
  have d : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [d, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
  omega

theorem primeCount_eq_pcTwo (hq : Fintype.card F = 2) :
    ∀ k ∈ Finset.Icc 1 4, primeCount F k = pcTwo k := by
  have h1 := primeCount_one_eq (F := F)
  have h2 := primeCount_two_eq (F := F)
  have h3 := primeCount_three_eq (F := F)
  have h4 := primeCount_four_eq (F := F)
  rw [hq] at h1 h2 h3 h4
  intro k hk
  obtain ⟨hk1, hk4⟩ := Finset.mem_Icc.1 hk
  interval_cases k
  · show primeCount F 1 = 2
    omega
  · show primeCount F 2 = 1
    omega
  · show primeCount F 3 = 2
    omega
  · show primeCount F 4 = 3
    omega

theorem primeCount_eq_pcThree (hq : Fintype.card F = 3) :
    ∀ k ∈ Finset.Icc 1 3, primeCount F k = pcThree k := by
  have h1 := primeCount_one_eq (F := F)
  have h2 := primeCount_two_eq (F := F)
  have h3 := primeCount_three_eq (F := F)
  rw [hq] at h1 h2 h3
  intro k hk
  obtain ⟨hk1, hk4⟩ := Finset.mem_Icc.1 hk
  interval_cases k
  · show primeCount F 1 = 3
    omega
  · show primeCount F 2 = 3
    omega
  · show primeCount F 3 = 8
    omega

theorem primeCount_eq_pcFour (hq : Fintype.card F = 4) :
    ∀ k ∈ Finset.Icc 1 2, primeCount F k = pcFour k := by
  have h1 := primeCount_one_eq (F := F)
  have h2 := primeCount_two_eq (F := F)
  rw [hq] at h1 h2
  intro k hk
  obtain ⟨hk1, hk4⟩ := Finset.mem_Icc.1 hk
  interval_cases k
  · show primeCount F 1 = 4
    omega
  · show primeCount F 2 = 6
    omega

/-- From a value `c` of the exact chain with `1 ≤ 7 m c`: the count `q ^ m / (7 m)`. -/
theorem ge_of_exact {m z : ℕ} (hzm : z < m) (pc : ℕ → ℕ)
    (hpc : ∀ k ∈ Finset.Icc 1 z, primeCount F k = pc k)
    (h7 : 1 ≤ 7 * (m : ℚ) * (LxQ (Fintype.card F) pc m z -
      K1Q (Fintype.card F) m z (GxQ (Fintype.card F) pc z) - NstQ (Fintype.card F) m z)) :
    (Fintype.card F : ℝ) ^ m ≤ 7 * (m : ℝ) *
      ((Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
          (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
            wgt m P.natDegree * powBound m (2 * m) (primeList z) P i) := by
  have hge := exact_chain_ge (F := F) hzm pc hpc
  have hqm := card_pow_pos (F := F) m
  have hm0 : (0 : ℝ) ≤ 7 * (m : ℝ) := by positivity
  have h7R : (1 : ℝ) ≤ 7 * (m : ℝ) * ((LxQ (Fintype.card F) pc m z -
      K1Q (Fintype.card F) m z (GxQ (Fintype.card F) pc z) - NstQ (Fintype.card F) m z : ℚ) : ℝ) := by
    exact_mod_cast h7
  calc (Fintype.card F : ℝ) ^ m = (Fintype.card F : ℝ) ^ m * 1 := (mul_one _).symm
    _ ≤ (Fintype.card F : ℝ) ^ m * (7 * (m : ℝ) * ((LxQ (Fintype.card F) pc m z -
          K1Q (Fintype.card F) m z (GxQ (Fintype.card F) pc z) - NstQ (Fintype.card F) m z : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h7R hqm.le
    _ = 7 * (m : ℝ) * ((Fintype.card F : ℝ) ^ m * ((LxQ (Fintype.card F) pc m z -
          K1Q (Fintype.card F) m z (GxQ (Fintype.card F) pc z) - NstQ (Fintype.card F) m z : ℚ) : ℝ)) := by
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hge hm0

/-- **The three small fields, `2 ≤ m ≤ 29`, the count**: the quantity of `ThreeFactorsPositivity` is at least
`q ^ m / (7 m)` for a suitable `z`. -/
theorem smallField_ge (hq : Fintype.card F = 2 ∨ Fintype.card F = 3 ∨ Fintype.card F = 4) {m : ℕ}
    (hm2 : 2 ≤ m) (hm : m ≤ 29) :
    ∃ z, z < m ∧
      (Fintype.card F : ℝ) ^ m ≤ 7 * (m : ℝ) *
        ((Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
          (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
            wgt m P.natDegree * powBound m (2 * m) (primeList z) P i) := by
  have hmem : m ∈ Finset.Icc 2 29 := Finset.mem_Icc.2 ⟨hm2, hm⟩
  rcases hq with hq | hq | hq
  · obtain ⟨hz1, hz2, h7⟩ := cert_two m hmem
    refine ⟨zTwo m, hz1, ge_of_exact hz1 pcTwo (fun k hk => primeCount_eq_pcTwo hq k
      (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, by have := (Finset.mem_Icc.1 hk).2; omega⟩)) ?_⟩
    rw [hq]
    exact h7
  · obtain ⟨hz1, hz2, h7⟩ := cert_three m hmem
    refine ⟨zThree m, hz1, ge_of_exact hz1 pcThree (fun k hk => primeCount_eq_pcThree hq k
      (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, by have := (Finset.mem_Icc.1 hk).2; omega⟩)) ?_⟩
    rw [hq]
    exact h7
  · obtain ⟨hz1, hz2, h7⟩ := cert_four m hmem
    refine ⟨zFour m, hz1, ge_of_exact hz1 pcFour (fun k hk => primeCount_eq_pcFour hq k
      (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, by have := (Finset.mem_Icc.1 hk).2; omega⟩)) ?_⟩
    rw [hq]
    exact h7

/-! The axioms used: the standard three only. -/
#print axioms smallField_ge

end LegendrePoly
