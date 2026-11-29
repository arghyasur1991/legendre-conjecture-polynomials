import LegendrePoly.ThreeFactors.ChainEval

/-!
# A general sieving limit, second piece: the main term and Rankin's remainder

Claim C-073 (`three_factors/CLAIMS.md`). For `z ≥ 40`:

* `exp(-(H_z + ε(2, z))) ≥ 0.5544/z` (`V_ge`): `exp(-H_z) z` does not decrease in `z`; its value at `z = 40` is
  bounded with `expUp`, evaluated by the kernel; `ε(2, z) ≤ 1/10000`.
* Rankin's quantity with `v = 4^(1/k)`: `(v^j - 1)/j` does not decrease in `j`, so `∑_{j ≤ k} (v^j - 1)/j ≤ 3`,
  and `v^(ξ+1) ≥ 4^n` when `k n ≤ ξ + 1` (`rankin_root`).
* With `n_k = ⌊(⌊9z/k⌋ - 1)/2⌋` and `Θ_k = e³/4^(n_k)`: `Rsum 2 z Θ ≤ 0.0524` (`Rsum_le`), in three ranges of `k`.
-/

namespace LegendrePoly

open Finset

noncomputable section

/-! ### The main term -/

theorem Hs_succ (z : ℕ) : Hs (z + 1) = Hs z + 1 / ((z : ℝ) + 1) := by
  unfold Hs
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  rfl

/-- `exp(1/(x+1)) ≤ (x+1)/x` for `x > 0`. -/
theorem exp_inv_succ_le {x : ℝ} (hx : 0 < x) : Real.exp (1 / (x + 1)) ≤ (x + 1) / x := by
  have h := Real.add_one_le_exp (-(1 / (x + 1)))
  rw [Real.exp_neg] at h
  have he := Real.exp_pos (1 / (x + 1))
  have hx1 : 0 < x + 1 := by linarith
  have e : -(1 / (x + 1)) + 1 = x / (x + 1) := by
    field_simp
    ring
  rw [e] at h
  rw [le_div_iff₀ hx]
  have h2 : x / (x + 1) * Real.exp (1 / (x + 1)) ≤ 1 := by
    calc x / (x + 1) * Real.exp (1 / (x + 1)) ≤ (Real.exp (1 / (x + 1)))⁻¹ * Real.exp (1 / (x + 1)) :=
          mul_le_mul_of_nonneg_right h he.le
      _ = 1 := inv_mul_cancel₀ he.ne'
  have h3 : x / (x + 1) * Real.exp (1 / (x + 1)) * (x + 1) = Real.exp (1 / (x + 1)) * x := by
    field_simp
  nlinarith

/-- `exp(-H_z) z` does not decrease. -/
theorem exp_neg_Hs_mul_mono : ∀ z, 40 ≤ z → Real.exp (-Hs 40) * 40 ≤ Real.exp (-Hs z) * z := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Hs_succ n]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have h1 := Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)))
    have e : Real.exp (-(Hs n + 1 / ((n : ℝ) + 1))) =
        Real.exp (-Hs n) * Real.exp (-(1 / ((n : ℝ) + 1))) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    have hE := Real.exp_pos (-Hs n)
    have e2 : (-(1 / ((n : ℝ) + 1)) + 1) * ((n : ℝ) + 1) = n := by
      field_simp
      ring
    have h2 : (n : ℝ) ≤ Real.exp (-(1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) := by
      calc (n : ℝ) = (-(1 / ((n : ℝ) + 1)) + 1) * ((n : ℝ) + 1) := e2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hn1.le
    push_cast
    calc Real.exp (-Hs 40) * 40 ≤ Real.exp (-Hs n) * n := ih
      _ ≤ Real.exp (-Hs n) * (Real.exp (-(1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h2 hE.le
      _ = _ := by ring

set_option maxRecDepth 100000 in
theorem expUp_Hs40 : expUp 22 (10 ^ 15) (HsQ 40) ≤ 40 / (5545 / 10000) := by decide +kernel

set_option maxRecDepth 100000 in
theorem HsQ40_lt : HsQ 40 < 2 ^ 22 := by decide +kernel

theorem cV_le : (5545 / 10000 : ℝ) ≤ Real.exp (-Hs 40) * 40 := by
  have h := exp_le_expUp (s := 22) (D := 10 ^ 15) (by norm_num) HsQ40_lt
  rw [HsQ_cast] at h
  have h2 : ((expUp 22 (10 ^ 15) (HsQ 40) : ℚ) : ℝ) ≤ 40 / (5545 / 10000) := by
    have h0 := (Rat.cast_le (K := ℝ)).2 expUp_Hs40
    rw [Rat.cast_div, Rat.cast_div] at h0
    norm_num at h0 ⊢
    exact h0
  have h3 : Real.exp (Hs 40) ≤ 40 / (5545 / 10000) := h.trans h2
  have hpos := Real.exp_pos (Hs 40)
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ hpos]
  calc (5545 / 10000 : ℝ) * Real.exp (Hs 40) ≤ 5545 / 10000 * (40 / (5545 / 10000)) :=
        mul_le_mul_of_nonneg_left h3 (by norm_num)
    _ = 40 := by norm_num

theorem pow_two_ge (n : ℕ) (hn : 20 ≤ n) : 40000 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

theorem epsM_two_le {z : ℕ} (hz : 40 ≤ z) : epsM 2 z ≤ 1 / 10000 := by
  unfold epsM
  have hterm : ∀ d ∈ Finset.Icc 1 z,
      2 / ((d : ℝ) * ((2 : ℕ) : ℝ) ^ (d * (z / d))) ≤ 2 / (2 : ℝ) ^ ((z + 1) / 2) := by
    intro d hd
    obtain ⟨hd1, hdz⟩ := Finset.mem_Icc.1 hd
    have hexp : (z + 1) / 2 ≤ d * (z / d) := by
      have h1 : z < d * (z / d + 1) := Nat.lt_mul_div_succ z (by omega)
      have h2 : 1 ≤ z / d := (Nat.one_le_div_iff (by omega)).2 hdz
      have h3 : d ≤ d * (z / d) := Nat.le_mul_of_pos_right d h2
      have h4 : d * (z / d + 1) = d * (z / d) + d := by ring
      omega
    have hp : (2 : ℝ) ^ ((z + 1) / 2) ≤ (2 : ℝ) ^ (d * (z / d)) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((z + 1) / 2) := by positivity
    push_cast
    apply div_le_div_of_nonneg_left (by norm_num) hpos
    nlinarith
  have hn : 20 ≤ (z + 1) / 2 := by omega
  have h := pow_two_ge ((z + 1) / 2) hn
  have hz2 : z ≤ 2 * ((z + 1) / 2) := by omega
  have hR : (40000 : ℝ) * (((z + 1) / 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((z + 1) / 2) := by exact_mod_cast h
  have hzR : (z : ℝ) ≤ 2 * (((z + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hz2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((z + 1) / 2) := by positivity
  calc ∑ d ∈ Finset.Icc 1 z, 2 / ((d : ℝ) * ((2 : ℕ) : ℝ) ^ (d * (z / d)))
      ≤ ∑ d ∈ Finset.Icc 1 z, 2 / (2 : ℝ) ^ ((z + 1) / 2) := Finset.sum_le_sum hterm
    _ = (z : ℝ) * (2 / (2 : ℝ) ^ ((z + 1) / 2)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
    _ ≤ 1 / 10000 := by
        rw [← mul_div_assoc, div_le_div_iff₀ hpos (by norm_num)]
        nlinarith

/-- **The main term for general `z`.** -/
theorem V_ge {z : ℕ} (hz : 40 ≤ z) : (5544 / 10000 : ℝ) / z ≤ Real.exp (-(Hs z + epsM 2 z)) := by
  have h1 := exp_neg_Hs_mul_mono z hz
  have h2 := cV_le
  have h3 := epsM_two_le hz
  have h4 : 1 - epsM 2 z ≤ Real.exp (-epsM 2 z) := by linarith [Real.add_one_le_exp (-epsM 2 z)]
  have e : Real.exp (-(Hs z + epsM 2 z)) = Real.exp (-Hs z) * Real.exp (-epsM 2 z) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  rw [div_le_iff₀ hz0]
  have hEz : (5545 / 10000 : ℝ) ≤ Real.exp (-Hs z) * z := h2.trans h1
  have hX : (9999 / 10000 : ℝ) ≤ Real.exp (-epsM 2 z) := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hEz) (sub_nonneg.2 hX)]

/-! ### Rankin's quantity with `v = 4^(1/k)` -/

theorem pow_sub_one_le (v : ℝ) (hv : 1 ≤ v) : ∀ j : ℕ, v ^ j - 1 ≤ j * v ^ j * (v - 1)
  | 0 => by simp
  | j + 1 => by
    have ih := pow_sub_one_le v hv j
    have hvj : 0 ≤ v ^ j := by positivity
    have hw : 0 ≤ v - 1 := by linarith
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have h2 := mul_nonneg (mul_nonneg hj (mul_nonneg hvj hw)) hw
    rw [pow_succ]
    push_cast
    nlinarith

theorem pow_ratio_step (v : ℝ) (hv : 1 ≤ v) (j : ℕ) :
    ((j : ℝ) + 1) * (v ^ j - 1) ≤ j * (v ^ (j + 1) - 1) := by
  have h := pow_sub_one_le v hv j
  rw [pow_succ]
  nlinarith

/-- `(v^j - 1)/j` does not decrease in `j`. -/
theorem pow_ratio_mono (v : ℝ) (hv : 1 ≤ v) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    (v ^ j - 1) / j ≤ (v ^ k - 1) / k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine ih.trans ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h := pow_ratio_step v hv n
    rw [div_le_div_iff₀ hn0 (by positivity)]
    push_cast
    linarith

theorem sum_pow_ratio_le (v : ℝ) (hv : 1 ≤ v) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (v ^ j - 1) / j ≤ v ^ k - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    calc ∑ j ∈ Finset.Icc 1 k, (v ^ j - 1) / j
        ≤ ∑ _j ∈ Finset.Icc 1 k, (v ^ k - 1) / k :=
          Finset.sum_le_sum fun j hj =>
            pow_ratio_mono v hv (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
      _ = v ^ k - 1 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
          field_simp

/-- Rankin's parameter: the `k`-th root of 4. -/
def vRoot (k : ℕ) : ℝ := (4 : ℝ) ^ ((k : ℝ)⁻¹)

theorem one_le_vRoot (k : ℕ) : 1 ≤ vRoot k :=
  Real.one_le_rpow (by norm_num) (by positivity)

/-- **Rankin's quantity with the `k`-th root of 4.** -/
theorem rankin_root {k ξ n : ℕ} (hk : 1 ≤ k) (hn : k * n ≤ ξ + 1) :
    Real.exp (∑ j ∈ Finset.Icc 1 k, ((vRoot k) ^ j - 1) / j) / (vRoot k) ^ (ξ + 1) ≤
      Real.exp 3 / 4 ^ n := by
  have hv1 := one_le_vRoot k
  have hvk : (vRoot k) ^ k = 4 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hS := sum_pow_ratio_le (vRoot k) hv1 k
  rw [hvk] at hS
  have hexp : Real.exp (∑ j ∈ Finset.Icc 1 k, ((vRoot k) ^ j - 1) / j) ≤ Real.exp 3 :=
    Real.exp_le_exp.2 (by linarith)
  have hpow : (4 : ℝ) ^ n ≤ (vRoot k) ^ (ξ + 1) := by
    calc (4 : ℝ) ^ n = ((vRoot k) ^ k) ^ n := by rw [hvk]
      _ = (vRoot k) ^ (k * n) := (pow_mul _ k n).symm
      _ ≤ (vRoot k) ^ (ξ + 1) := pow_le_pow_right₀ hv1 hn
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hvp : (0 : ℝ) ≤ (vRoot k) ^ (ξ + 1) := pow_nonneg (by linarith) _
  calc Real.exp (∑ j ∈ Finset.Icc 1 k, ((vRoot k) ^ j - 1) / j) / (vRoot k) ^ (ξ + 1)
      ≤ Real.exp 3 / (vRoot k) ^ (ξ + 1) := div_le_div_of_nonneg_right hexp hvp
    _ ≤ Real.exp 3 / 4 ^ n := div_le_div_of_nonneg_left (Real.exp_pos 3).le h4 hpow

/-- The exponent available for the degree `k`. -/
def nk (z k : ℕ) : ℕ := (9 * z / k - 1) / 2

/-- The bound `Θ_k` for general `z`. -/
def ThL (z k : ℕ) : ℝ := Real.exp 3 / 4 ^ nk z k

theorem nine_le_div {z k : ℕ} (hk1 : 1 ≤ k) (hkz : k ≤ z) : 9 ≤ 9 * z / k := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  omega

theorem nk_mul_le {z m k : ℕ} (hk1 : 1 ≤ k) (hkz : k ≤ z) (hm : 9 * z ≤ m) :
    k * nk z k ≤ (m - k) / 2 + 1 := by
  unfold nk
  have hx := nine_le_div hk1 hkz
  have h1 : 9 * z / k * k ≤ 9 * z := Nat.div_mul_le_self _ _
  have h2 : 2 * ((9 * z / k - 1) / 2) + 1 ≤ 9 * z / k := by omega
  have h3 : (2 * ((9 * z / k - 1) / 2) + 1) * k ≤ 9 * z / k * k := Nat.mul_le_mul_right k h2
  have h4 : (2 * ((9 * z / k - 1) / 2) + 1) * k = 2 * (k * ((9 * z / k - 1) / 2)) + k := by ring
  have h5 : k * ((9 * z / k - 1) / 2) ≤ (m - k) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  omega

theorem four_le_nk {z k : ℕ} (hk1 : 1 ≤ k) (hkz : k ≤ z) : 4 ≤ nk z k := by
  unfold nk
  have hx := nine_le_div hk1 hkz
  omega

theorem five_le_nk {z k : ℕ} (hk1 : 1 ≤ k) (hk : 11 * k ≤ 9 * z) : 5 ≤ nk z k := by
  unfold nk
  have hx : 11 ≤ 9 * z / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  omega

theorem eight_le_nk {z k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ z) : 8 ≤ nk z k := by
  unfold nk
  have hx : 18 ≤ 9 * z / k := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  omega

theorem exp_three_lt : Real.exp 3 < 2009 / 100 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have e : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  have h1 : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := pow_lt_pow_left₀ h h0.le (by norm_num)
  have h2 : (2.7182818286 : ℝ) ^ 3 < 2009 / 100 := by norm_num
  linarith

theorem ThL_le {z k n : ℕ} (hn : n ≤ nk z k) : ThL z k ≤ Real.exp 3 / 4 ^ n := by
  unfold ThL
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  exact div_le_div_of_nonneg_left (Real.exp_pos 3).le h4 (pow_le_pow_right₀ (by norm_num) hn)

theorem ThL_pos (z k : ℕ) : 0 < ThL z k := by
  unfold ThL
  exact div_pos (Real.exp_pos 3) (by positivity)

theorem ThL_lt_one {z k : ℕ} (hk1 : 1 ≤ k) (hkz : k ≤ z) : ThL z k < 1 := by
  have h := ThL_le (four_le_nk hk1 hkz)
  have h3 := exp_three_lt
  have : Real.exp 3 / 4 ^ 4 < 1 := by
    rw [div_lt_one (by norm_num)]
    norm_num
    linarith
  linarith

/-! ### The remainder `Rsum` for general `z` -/

theorem geom_tail {k : ℕ} (hk : 1 ≤ k) : ∀ z, k - 1 ≤ z →
    ∑ d ∈ Finset.Icc k z, (2 : ℝ) / 2 ^ d ≤ 4 / 2 ^ k - 2 / 2 ^ z := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have e : (4 : ℝ) / (2 ^ j * 2) - 2 / 2 ^ j = 0 := by
      field_simp
      ring
    linarith
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), pow_succ]
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have e : (2 : ℝ) / 2 ^ n - 2 / (2 ^ n * 2) = 2 / (2 ^ n * 2) := by
      field_simp
      ring
    linarith

theorem Dk_two_le {k : ℕ} (hk : 1 ≤ k) (z : ℕ) :
    Dk 2 k z ≤ (∑ d ∈ Finset.Icc k z, (1 : ℝ) / d) + 4 / 2 ^ k := by
  unfold Dk
  have hterm : ∀ d ∈ Finset.Icc k z,
      (1 / (d : ℝ)) * (1 + 1 / (((2 : ℕ) : ℝ) ^ d - 1)) ≤ 1 / (d : ℝ) + 2 / 2 ^ d := by
    intro d hd
    have hd1 : 1 ≤ d := le_trans hk (Finset.mem_Icc.1 hd).1
    have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have h2 : (2 : ℝ) ≤ 2 ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd1
    push_cast
    have hinv : 1 / ((2 : ℝ) ^ d - 1) ≤ 2 / 2 ^ d := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    have hd' : 1 / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hd0
    have hpos : (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ d - 1) := div_nonneg zero_le_one (by linarith)
    have hmul := mul_le_mul hd' hinv hpos (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have hgeo : ∑ d ∈ Finset.Icc k z, (2 : ℝ) / 2 ^ d ≤ 4 / 2 ^ k := by
    by_cases hz : k - 1 ≤ z
    · have h := geom_tail hk z hz
      have hp : (0 : ℝ) ≤ 2 / 2 ^ z := by positivity
      linarith
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      positivity
  calc ∑ d ∈ Finset.Icc k z, (1 / (d : ℝ)) * (1 + 1 / (((2 : ℕ) : ℝ) ^ d - 1))
      ≤ ∑ d ∈ Finset.Icc k z, (1 / (d : ℝ) + 2 / 2 ^ d) := Finset.sum_le_sum hterm
    _ = (∑ d ∈ Finset.Icc k z, (1 : ℝ) / d) + ∑ d ∈ Finset.Icc k z, (2 : ℝ) / 2 ^ d :=
        Finset.sum_add_distrib
    _ ≤ _ := by linarith

theorem exp_sum_inv_le {k : ℕ} (hk : 2 ≤ k) : ∀ z, k - 1 ≤ z →
    Real.exp (∑ d ∈ Finset.Icc k z, (1 : ℝ) / d) ≤ z / ((k : ℝ) - 1) := by
  intro z hz
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  induction z, hz using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Real.exp_zero]
    have e : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [e, div_self hk1.ne']
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Real.exp_add]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 := exp_inv_succ_le hn0
    push_cast
    calc Real.exp (∑ d ∈ Finset.Icc k n, (1 : ℝ) / d) * Real.exp (1 / ((n : ℝ) + 1))
        ≤ (n / ((k : ℝ) - 1)) * (((n : ℝ) + 1) / n) :=
          mul_le_mul ih h1 (Real.exp_pos _).le (div_nonneg hn0.le hk1.le)
      _ = ((n : ℝ) + 1) / ((k : ℝ) - 1) := by field_simp

theorem exp_sum_inv_le' {k : ℕ} (hk : 1 ≤ k) : ∀ z, k ≤ z →
    Real.exp (∑ d ∈ Finset.Icc k z, (1 : ℝ) / d) ≤ Real.exp 1 * z / k := by
  intro z hz
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  induction z, hz using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have h1 : (1 : ℝ) / k ≤ 1 := by
      rw [div_le_one hk0]
      exact_mod_cast hk
    have e : Real.exp 1 * k / k = Real.exp 1 := by field_simp
    rw [e]
    exact Real.exp_le_exp.2 h1
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Real.exp_add]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 := exp_inv_succ_le hn0
    have he1 := Real.exp_pos 1
    push_cast
    calc Real.exp (∑ d ∈ Finset.Icc k n, (1 : ℝ) / d) * Real.exp (1 / ((n : ℝ) + 1))
        ≤ (Real.exp 1 * n / k) * (((n : ℝ) + 1) / n) :=
          mul_le_mul ih h1 (Real.exp_pos _).le (by positivity)
      _ = Real.exp 1 * ((n : ℝ) + 1) / k := by field_simp

theorem sum_inv_mul_pred {a : ℕ} (ha : 1 ≤ a) : ∀ b, a ≤ b →
    ∑ k ∈ Finset.Ioc a b, 1 / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / (a : ℝ) - 1 / b := by
  intro b hb
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn, ih]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    push_cast
    have e : ((n : ℝ) + 1 - 1) = n := by ring
    rw [e]
    field_simp
    ring

theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have he := Real.exp_pos x
  rw [le_div_iff₀ (by linarith)]
  calc Real.exp x * (1 - x) ≤ Real.exp x * (Real.exp x)⁻¹ :=
        mul_le_mul_of_nonneg_left (by linarith) he.le
    _ = 1 := mul_inv_cancel₀ he.ne'

/-- One range of `k` above 20 in `Rsum`, with a common bound `τ` for `Θ/(1 - Θ)`. -/
theorem Rsum_range_le {z lo hi : ℕ} (hlo : 20 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ z) {Θ : ℕ → ℝ} {τ : ℝ}
    (hτ : ∀ k ∈ Finset.Ioc lo hi, 0 ≤ Θ k / (1 - Θ k) ∧ Θ k / (1 - Θ k) ≤ τ) :
    ∑ k ∈ Finset.Ioc lo hi, (1 / (k : ℝ)) * Real.exp (Dk 2 k z) * (Θ k / (1 - Θ k)) ≤
      (100001 / 100000) * τ * (z * (1 / (lo : ℝ) - 1 / hi)) := by
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  rw [← sum_inv_mul_pred (by omega) hi hlohi, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk
  obtain ⟨hτ0, hτ1⟩ := hτ k hk
  have hkr : (21 : ℝ) ≤ k := by exact_mod_cast (by omega : 21 ≤ k)
  have hD := Dk_two_le (k := k) (by omega) z
  have hH := exp_sum_inv_le (k := k) (by omega) z (by omega)
  have hp : (2 : ℝ) ^ 21 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsmall : Real.exp (4 / 2 ^ k) ≤ 100001 / 100000 := by
    have h4 : (4 : ℝ) / 2 ^ k ≤ 4 / 2 ^ 21 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hp
    have h5 : Real.exp (4 / 2 ^ k) ≤ Real.exp (4 / 2 ^ 21) := Real.exp_le_exp.2 h4
    have h6 := exp_le_inv_one_sub (x := (4 : ℝ) / 2 ^ 21) (by norm_num)
    have h7 : (1 : ℝ) / (1 - 4 / 2 ^ 21) ≤ 100001 / 100000 := by norm_num
    linarith
  have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hE : Real.exp (Dk 2 k z) ≤ (z / ((k : ℝ) - 1)) * (100001 / 100000) := by
    calc Real.exp (Dk 2 k z)
        ≤ Real.exp ((∑ d ∈ Finset.Icc k z, (1 : ℝ) / d) + 4 / 2 ^ k) := Real.exp_le_exp.2 hD
      _ = Real.exp (∑ d ∈ Finset.Icc k z, (1 : ℝ) / d) * Real.exp (4 / 2 ^ k) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul hH hsmall (Real.exp_pos _).le (div_nonneg hz0 hkm1.le)
  have hk0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hk0' : (k : ℝ) ≠ 0 := by linarith
  calc (1 / (k : ℝ)) * Real.exp (Dk 2 k z) * (Θ k / (1 - Θ k))
      ≤ (1 / (k : ℝ)) * ((z / ((k : ℝ) - 1)) * (100001 / 100000)) * τ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE hk0) hτ1 hτ0
          (mul_nonneg hk0 (mul_nonneg (div_nonneg hz0 hkm1.le) (by norm_num)))
    _ = _ := by
        field_simp

theorem nat_pow_ineq : ∀ n : ℕ, 8 ≤ n → (2 * n + 3) ^ 2 * 65536 ≤ 361 * 4 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have e : (2 * (k + 1) + 3) ^ 2 + (12 * k ^ 2 + 28 * k + 11) = 4 * (2 * k + 3) ^ 2 := by ring
    have h : (2 * (k + 1) + 3) ^ 2 ≤ 4 * (2 * k + 3) ^ 2 := Nat.le.intro e
    calc (2 * (k + 1) + 3) ^ 2 * 65536 ≤ 4 * (2 * k + 3) ^ 2 * 65536 := Nat.mul_le_mul_right _ h
      _ = 4 * ((2 * k + 3) ^ 2 * 65536) := by ring
      _ ≤ 4 * (361 * 4 ^ k) := Nat.mul_le_mul_left _ ih
      _ = 361 * 4 ^ (k + 1) := by ring

theorem ThL_mul_sq_le {z k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ z) :
    ThL z k * ((z : ℝ) / k) ^ 2 ≤ Real.exp 3 * (361 / (81 * 65536)) := by
  have h8 := eight_le_nk hk1 hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hnat : 9 * z < k * (2 * nk z k + 3) := by
    have h1 : 9 * z < k * (9 * z / k + 1) := Nat.lt_mul_div_succ (9 * z) (by omega)
    have h2 : 9 * z / k + 1 ≤ 2 * nk z k + 3 := by
      unfold nk
      omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left k h2)
  have hR : (9 : ℝ) * z < k * (2 * (nk z k : ℝ) + 3) := by exact_mod_cast hnat
  have hzk : (z : ℝ) / k ≤ (2 * (nk z k : ℝ) + 3) / 9 := by
    rw [div_le_div_iff₀ hk0 (by norm_num)]
    linarith
  have hzk0 : (0 : ℝ) ≤ (z : ℝ) / k := by positivity
  have hsq : ((z : ℝ) / k) ^ 2 ≤ ((2 * (nk z k : ℝ) + 3) / 9) ^ 2 := pow_le_pow_left₀ hzk0 hzk 2
  have hpow := nat_pow_ineq (nk z k) h8
  have hpowR : ((2 * (nk z k : ℝ) + 3) ^ 2) * 65536 ≤ 361 * 4 ^ nk z k := by exact_mod_cast hpow
  have h4 : (0 : ℝ) < 4 ^ nk z k := by positivity
  have he := Real.exp_pos 3
  unfold ThL
  calc Real.exp 3 / 4 ^ nk z k * ((z : ℝ) / k) ^ 2
      ≤ Real.exp 3 / 4 ^ nk z k * ((2 * (nk z k : ℝ) + 3) / 9) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Real.exp 3 * (((2 * (nk z k : ℝ) + 3) ^ 2) / (81 * 4 ^ nk z k)) := by
        field_simp
        ring
    _ ≤ Real.exp 3 * (361 / (81 * 65536)) := by
        refine mul_le_mul_of_nonneg_left ?_ he.le
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

/-- The degrees `k ≤ z/2`. -/
theorem Rsum_low_le {z : ℕ} (hz : 40 ≤ z) :
    ∑ k ∈ Finset.Ioc 0 (z / 2), (1 / (k : ℝ)) * Real.exp (Dk 2 k z) * (ThL z k / (1 - ThL z k)) ≤
      138 / 10000 := by
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have he3 := exp_three_lt
  have he3p := Real.exp_pos 3
  have hterm : ∀ k ∈ Finset.Ioc 0 (z / 2),
      (1 / (k : ℝ)) * Real.exp (Dk 2 k z) * (ThL z k / (1 - ThL z k)) ≤ (276 / 10000) / z := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk
    have hk1' : 1 ≤ k := hk1
    have h2k : 2 * k ≤ z := by omega
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1'
    have hD := Dk_two_le (k := k) hk1' z
    have hH := exp_sum_inv_le' (k := k) hk1' z (by omega)
    have h4 : (4 : ℝ) / 2 ^ k ≤ 2 := by
      have h2 : (2 : ℝ) ≤ 2 ^ k := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one _).symm
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1'
      rw [div_le_iff₀ (by positivity)]
      linarith
    have he12 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by
      rw [← Real.exp_add]
      norm_num
    have hE : Real.exp (Dk 2 k z) ≤ Real.exp 3 * z / k := by
      calc Real.exp (Dk 2 k z)
          ≤ Real.exp ((∑ d ∈ Finset.Icc k z, (1 : ℝ) / d) + 4 / 2 ^ k) := Real.exp_le_exp.2 hD
        _ = Real.exp (∑ d ∈ Finset.Icc k z, (1 : ℝ) / d) * Real.exp (4 / 2 ^ k) := Real.exp_add _ _
        _ ≤ (Real.exp 1 * z / k) * Real.exp 2 :=
            mul_le_mul hH (Real.exp_le_exp.2 h4) (Real.exp_pos _).le (by positivity)
        _ = Real.exp 3 * z / k := by
            rw [he12]
            ring
    have hΘ8 := ThL_le (eight_le_nk hk1' h2k)
    have hΘpos := ThL_pos z k
    have hΘsmall : ThL z k ≤ 1 / 3000 := by
      have h : Real.exp 3 / 4 ^ 8 ≤ 1 / 3000 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        norm_num
        linarith
      linarith
    have hτ : ThL z k / (1 - ThL z k) ≤ ThL z k * (3000 / 2999) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hsq := ThL_mul_sq_le hk1' h2k
    have h1 : (1 / (k : ℝ)) * Real.exp (Dk 2 k z) * (ThL z k / (1 - ThL z k)) ≤
        (1 / (k : ℝ)) * (Real.exp 3 * z / k) * (ThL z k * (3000 / 2999)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) hτ
        (div_nonneg hΘpos.le (by linarith)) (by positivity)
    have e : (1 / (k : ℝ)) * (Real.exp 3 * z / k) * (ThL z k * (3000 / 2999)) =
        (Real.exp 3 * (3000 / 2999) / z) * (ThL z k * ((z : ℝ) / k) ^ 2) := by
      field_simp
    rw [e] at h1
    have h2 : (Real.exp 3 * (3000 / 2999) / z) * (ThL z k * ((z : ℝ) / k) ^ 2) ≤
        (Real.exp 3 * (3000 / 2999) / z) * (Real.exp 3 * (361 / (81 * 65536))) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hsq6 : Real.exp 3 * Real.exp 3 ≤ (2009 / 100) * (2009 / 100) :=
      mul_le_mul he3.le he3.le he3p.le (by norm_num)
    have h3 : (Real.exp 3 * (3000 / 2999) / z) * (Real.exp 3 * (361 / (81 * 65536))) ≤
        (276 / 10000) / z := by
      have e3 : (Real.exp 3 * (3000 / 2999) / z) * (Real.exp 3 * (361 / (81 * 65536))) =
          (Real.exp 3 * Real.exp 3 * ((3000 / 2999) * (361 / (81 * 65536)))) / z := by ring
      rw [e3]
      refine div_le_div_of_nonneg_right ?_ hz0.le
      nlinarith
    linarith
  have hh : (((z / 2 : ℕ) : ℝ)) ≤ (z : ℝ) / 2 := by
    have h : 2 * (z / 2) ≤ z := Nat.mul_div_le z 2
    have h' : (2 : ℝ) * ((z / 2 : ℕ) : ℝ) ≤ z := by exact_mod_cast h
    linarith
  calc ∑ k ∈ Finset.Ioc 0 (z / 2), (1 / (k : ℝ)) * Real.exp (Dk 2 k z) * (ThL z k / (1 - ThL z k))
      ≤ ∑ _k ∈ Finset.Ioc 0 (z / 2), (276 / 10000) / (z : ℝ) := Finset.sum_le_sum hterm
    _ = ((z / 2 : ℕ) : ℝ) * ((276 / 10000) / z) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        simp
    _ ≤ 138 / 10000 := by
        rw [← mul_div_assoc, div_le_iff₀ hz0]
        nlinarith

/-- `Θ/(1 - Θ) ≤ τ` when `Θ ≤ t ≤ τ/(1 + τ)`. -/
theorem tau_le {Θ t τ : ℝ} (h0 : 0 < Θ) (ht : Θ ≤ t) (ht1 : t < 1) (hτ : t * (1 + τ) ≤ τ) :
    0 ≤ Θ / (1 - Θ) ∧ Θ / (1 - Θ) ≤ τ := by
  have h1 : 0 < 1 - Θ := by linarith
  refine ⟨div_nonneg h0.le h1.le, ?_⟩
  rw [div_le_iff₀ h1]
  have hτ0 : 0 ≤ τ := by nlinarith
  nlinarith

/-- **Rankin's remainder for general `z`.** -/
theorem Rsum_le {z : ℕ} (hz : 40 ≤ z) : Rsum 2 z (ThL z) ≤ 524 / 10000 := by
  unfold Rsum
  have hI : Finset.Icc 1 z = Finset.Ioc 0 z := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hI]
  have h1 : z / 2 ≤ 9 * z / 11 := by omega
  have h2 : 9 * z / 11 ≤ z := by omega
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (z / 2)) (h1.trans h2),
    ← Finset.sum_Ioc_consecutive _ h1 h2]
  have he3 := exp_three_lt
  have hD := Rsum_low_le hz
  have hB := Rsum_range_le (z := z) (lo := z / 2) (hi := 9 * z / 11) (by omega) h1 h2 (Θ := ThL z)
    (τ := 2002 / 100000) (fun k hk => by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk
      have h5 := ThL_le (five_le_nk (z := z) (k := k) (by omega) (by omega))
      have ht : Real.exp 3 / 4 ^ 5 ≤ 2009 / 102400 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        norm_num
        linarith
      exact tau_le (ThL_pos z k) (h5.trans ht) (by norm_num) (by norm_num))
  have hA := Rsum_range_le (z := z) (lo := 9 * z / 11) (hi := z) (by omega) h2 le_rfl (Θ := ThL z)
    (τ := 852 / 10000) (fun k hk => by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk
      have h4 := ThL_le (four_le_nk (z := z) (k := k) (by omega) hk2)
      have ht : Real.exp 3 / 4 ^ 4 ≤ 2009 / 25600 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        norm_num
        linarith
      exact tau_le (ThL_pos z k) (h4.trans ht) (by norm_num) (by norm_num))
  -- the two ranges in terms of `z` alone
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hh0 : (0 : ℝ) < ((z / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z / 2)
  have ha0 : (0 : ℝ) < ((9 * z / 11 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 9 * z / 11)
  have n1 : (39 : ℝ) * z ≤ 80 * ((z / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 39 * z ≤ 80 * (z / 2))
  have n2 : (11 : ℝ) * ((9 * z / 11 : ℕ) : ℝ) ≤ 9 * z := by
    exact_mod_cast (by omega : 11 * (9 * z / 11) ≤ 9 * z)
  have n3 : (35 : ℝ) * z ≤ 44 * ((9 * z / 11 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 35 * z ≤ 44 * (9 * z / 11))
  have r1 : (z : ℝ) * (1 / ((z / 2 : ℕ) : ℝ) - 1 / ((9 * z / 11 : ℕ) : ℝ)) ≤ 80 / 39 - 11 / 9 := by
    have e1 : (z : ℝ) * (1 / ((z / 2 : ℕ) : ℝ) - 1 / ((9 * z / 11 : ℕ) : ℝ)) =
        (z : ℝ) / ((z / 2 : ℕ) : ℝ) - (z : ℝ) / ((9 * z / 11 : ℕ) : ℝ) := by ring
    have e2 : (z : ℝ) / ((z / 2 : ℕ) : ℝ) ≤ 80 / 39 := by
      rw [div_le_div_iff₀ hh0 (by norm_num)]
      linarith
    have e3 : (11 : ℝ) / 9 ≤ (z : ℝ) / ((9 * z / 11 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) ha0]
      linarith
    linarith
  have r2 : (z : ℝ) * (1 / ((9 * z / 11 : ℕ) : ℝ) - 1 / (z : ℝ)) ≤ 44 / 35 - 1 := by
    have e1 : (z : ℝ) * (1 / ((9 * z / 11 : ℕ) : ℝ) - 1 / (z : ℝ)) =
        (z : ℝ) / ((9 * z / 11 : ℕ) : ℝ) - 1 := by
      field_simp
    have e2 : (z : ℝ) / ((9 * z / 11 : ℕ) : ℝ) ≤ 44 / 35 := by
      rw [div_le_div_iff₀ ha0 (by norm_num)]
      linarith
    linarith
  have hB' := hB.trans (mul_le_mul_of_nonneg_left r1 (by norm_num))
  have hA' := hA.trans (mul_le_mul_of_nonneg_left r2 (by norm_num))
  have cB : (100001 / 100000 : ℝ) * (2002 / 100000) * (80 / 39 - 11 / 9) ≤ 166 / 10000 := by norm_num
  have cA : (100001 / 100000 : ℝ) * (852 / 10000) * (44 / 35 - 1) ≤ 2191 / 100000 := by norm_num
  linarith

end

/-! The axioms used: the standard three only. -/
#print axioms V_ge
#print axioms rankin_root
#print axioms Rsum_le

end LegendrePoly
