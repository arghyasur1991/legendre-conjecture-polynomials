import LegendrePoly.ThreeFactors.Chain

/-!
# A general sieving limit, first piece: `gam1 z ξ` from below for `ξ ≥ ρ z`

Claim C-072 (`three_factors/CLAIMS.md`).

`gam1 z ξ = ∑_{j ≤ ξ} max(0, 1 - ∑_{z < i ≤ j} 1/i)`.

* `gam1 z ξ = ξ + 1` for `ξ ≤ z`.
* `∑_{z < i ≤ j} 1/i ≤ log(j/z)`, from `1/(n+1) ≤ log((n+1)/n)`.
* `gam1 z t ≥ 2(t+1) - z - (t+1) log((t+1)/z)` for `t ≥ z`, by induction on `t`.
* `x ↦ 2x - x log(x/z)` does not decrease while `log(x/z) ≤ 1`; hence `gam1 z ξ ≥ (2ρ - 1 - ρ log ρ) z` for
  `ξ ≥ ρ z` (`gam1_ge_of_ratio`).
* The numbers: `log(5/4)`, `log(3/2)`, `log(7/4)` from the exponential series, `log 2` from Mathlib.
-/

namespace LegendrePoly

open Finset

noncomputable section

theorem gam1_of_le {z ξ : ℕ} (h : ξ ≤ z) : gam1 z ξ = (ξ : ℝ) + 1 := by
  unfold gam1
  have hterm : ∀ j ∈ Finset.range (ξ + 1),
      max (0 : ℝ) (1 - ∑ i ∈ Finset.Icc (z + 1) j, (1 : ℝ) / i) = 1 := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero]
    exact max_eq_right zero_le_one
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem gam1_succ (z ξ : ℕ) :
    gam1 z (ξ + 1) = gam1 z ξ + max 0 (1 - ∑ i ∈ Finset.Icc (z + 1) (ξ + 1), (1 : ℝ) / i) := by
  unfold gam1
  rw [Finset.sum_range_succ]

theorem gam1_mono (z : ℕ) {ξ ξ' : ℕ} (h : ξ ≤ ξ') : gam1 z ξ ≤ gam1 z ξ' := by
  induction ξ', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [gam1_succ]
    exact ih.trans (le_add_of_nonneg_right (le_max_left _ _))

/-- `1/(x+1) ≤ log((x+1)/x)` for `x > 0`. -/
theorem inv_succ_le_log {x : ℝ} (hx : 0 < x) : 1 / (x + 1) ≤ Real.log ((x + 1) / x) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := (x + 1) / x) (by positivity)
  have e : 1 - ((x + 1) / x)⁻¹ = 1 / (x + 1) := by
    field_simp
    ring
  rw [e] at h
  exact h

/-- `1 ≤ (x+1) log((x+1)/x)` for `x > 0`. -/
theorem one_le_succ_mul_log {x : ℝ} (hx : 0 < x) : 1 ≤ (x + 1) * Real.log ((x + 1) / x) := by
  have h1 := inv_succ_le_log hx
  have hp : 0 < x + 1 := by linarith
  calc (1 : ℝ) = (x + 1) * (1 / (x + 1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hp.le

/-- `log((x+1)/z) = log(x/z) + log((x+1)/x)`. -/
theorem log_succ_div {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    Real.log ((x + 1) / z) = Real.log (x / z) + Real.log ((x + 1) / x) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

/-- `∑_{z < i ≤ j} 1/i ≤ log(j/z)`. -/
theorem hd_le_log {z : ℕ} (hz : 1 ≤ z) :
    ∀ j, z ≤ j → ∑ i ∈ Finset.Icc (z + 1) j, (1 : ℝ) / i ≤ Real.log ((j : ℝ) / z) := by
  intro j hj
  have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
  induction j, hj using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, div_self hz0.ne', Real.log_one]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 := inv_succ_le_log hn0
    have e := log_succ_div hn0 hz0
    push_cast
    rw [e]
    linarith

/-- A lower bound of `gam1 z t` for `t ≥ z`. -/
theorem gam1_ge_log {z : ℕ} (hz : 1 ≤ z) : ∀ t, z ≤ t →
    2 * ((t : ℝ) + 1) - z - ((t : ℝ) + 1) * Real.log (((t : ℝ) + 1) / z) ≤ gam1 z t := by
  intro t ht
  have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
  induction t, ht using Nat.le_induction with
  | base =>
    rw [gam1_of_le le_rfl]
    have h2 := one_le_succ_mul_log hz0
    linarith
  | succ n hn ih =>
    rw [gam1_succ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hhd := hd_le_log hz (n + 1) (by omega)
    have hmax : 1 - Real.log (((n + 1 : ℕ) : ℝ) / z) ≤
        max 0 (1 - ∑ i ∈ Finset.Icc (z + 1) (n + 1), (1 : ℝ) / i) :=
      le_trans (by linarith) (le_max_right _ _)
    have e := log_succ_div (x := (n : ℝ) + 1) hn1 hz0
    have h2 := one_le_succ_mul_log hn1
    push_cast at hmax ⊢
    rw [e]
    nlinarith

/-- `x ↦ 2x - x log(x/z)` does not decrease while `log(x/z) ≤ 1`. -/
theorem F_mono {z x y : ℝ} (hz : 0 < z) (hy : 0 < y) (hyx : y ≤ x) (hx : Real.log (x / z) ≤ 1) :
    2 * y - y * Real.log (y / z) ≤ 2 * x - x * Real.log (x / z) := by
  have hx0 : 0 < x := lt_of_lt_of_le hy hyx
  have e : Real.log (y / z) = Real.log (x / z) + Real.log (y / x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have h1 := Real.one_sub_inv_le_log_of_pos (x := y / x) (by positivity)
  rw [inv_div] at h1
  have h2 : y - x ≤ y * Real.log (y / x) := by
    have h := mul_le_mul_of_nonneg_left h1 hy.le
    have e3 : y * (1 - x / y) = y - x := by field_simp
    linarith
  have h3 := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hyx)
  rw [e]
  nlinarith

/-- **`gam1 z ξ ≥ (2ρ - 1 - λ) z` for `ξ ≥ ρ z`**, when `ρ log ρ ≤ λ`. `t` is a whole number between `ρ z` and
`(27/10) z - 1`. -/
theorem gam1_ge_of_ratio {z : ℕ} (hz : 1 ≤ z) {ρ lam : ℝ} (hρ : 1 ≤ ρ) (hlam : ρ * Real.log ρ ≤ lam)
    {t : ℕ} (ht1 : ρ * z ≤ t) (ht2 : (t : ℝ) + 1 ≤ 27 / 10 * z) {ξ : ℕ} (hξ : t ≤ ξ) :
    (2 * ρ - 1 - lam) * z ≤ gam1 z ξ := by
  have hz0 : (0 : ℝ) < z := by exact_mod_cast hz
  have hzt : z ≤ t := by
    have h : (z : ℝ) ≤ t := le_trans (by nlinarith) ht1
    exact_mod_cast h
  have h1 := gam1_ge_log hz t hzt
  have hlog1 : Real.log (((t : ℝ) + 1) / z) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have h : ((t : ℝ) + 1) / z ≤ 27 / 10 := by
      rw [div_le_iff₀ hz0]
      linarith
    linarith [Real.exp_one_gt_d9]
  have h2 := F_mono (z := z) (x := (t : ℝ) + 1) (y := ρ * z) hz0 (by positivity) (by linarith) hlog1
  have e : Real.log (ρ * z / z) = Real.log ρ := by
    rw [mul_div_assoc, div_self hz0.ne', mul_one]
  rw [e] at h2
  have h3 := gam1_mono z hξ
  have h4 := mul_le_mul_of_nonneg_right hlam hz0.le
  nlinarith

/-! ### Numerical logarithms -/

theorem log_le_of_le_exp_sum {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (n : ℕ)
    (h : x ≤ ∑ i ∈ Finset.range n, y ^ i / (Nat.factorial i)) : Real.log x ≤ y :=
  (Real.log_le_iff_le_exp hx).2 (h.trans (Real.sum_le_exp_of_nonneg hy n))

theorem log_five_fourths_le : Real.log (5 / 4) ≤ 2235 / 10000 := by
  refine log_le_of_le_exp_sum (by norm_num) (by norm_num) 5 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_three_halves_le : Real.log (3 / 2) ≤ 406 / 1000 := by
  refine log_le_of_le_exp_sum (by norm_num) (by norm_num) 6 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_seven_fourths_le : Real.log (7 / 4) ≤ 5605 / 10000 := by
  refine log_le_of_le_exp_sum (by norm_num) (by norm_num) 7 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem log_two_le : Real.log 2 ≤ 6932 / 10000 := by
  have := Real.log_two_lt_d9
  norm_num at this ⊢
  linarith

theorem log_nine_fourths_le : Real.log (9 / 4) ≤ 812 / 1000 := by
  have e : (9 / 4 : ℝ) = 3 / 2 * (3 / 2) := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_three_halves_le]

theorem log_five_halves_le : Real.log (5 / 2) ≤ 9167 / 10000 := by
  have e : (5 / 2 : ℝ) = 5 / 4 * 2 := by norm_num
  rw [e, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_five_fourths_le, log_two_le]

end

/-! The axioms used: the standard three only. -/
#print axioms gam1_ge_of_ratio

end LegendrePoly
