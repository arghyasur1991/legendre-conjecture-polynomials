import LegendrePoly.ThreeFactors.ExactChain

/-!
# Certificates for the chain

Claim C-070 (`three_factors/CLAIMS.md`). The hypothesis of `chain_pos_g` is an inequality between
real numbers with exponentials. Here it is reduced to a statement about rational numbers that Lean's kernel can
evaluate (`CertOK`), and `chain_cert` proves that the statement implies the conclusion of the chain.

* `rUp D x`: `x` rounded up to a multiple of `1/D`. Used after every operation that would let the size of the
  numbers grow.
* `expUp s D x ≥ exp x` for `x < 2 ^ s`: from `1 + t ≤ exp t` alone. `exp (x / 2 ^ s) ≤ 1 / (1 - x / 2 ^ s)`,
  then `s` squarings, each rounded up.
* `gamLow D z ξ ≤ gam1 z ξ`, `DkUp ≥ Dk`, `SkUp ≥ ∑ (v ^ j - 1)/j`, `ThQ` the rational `Θ`, `RUp ≥ Rsum`,
  `K1Up ≥ K1`, `NUp ≥ Nst`, and `PhiLow` the resulting lower bound.
-/

namespace LegendrePoly

/-! ### The rational expressions (computable; evaluated by the kernel) -/

/-- `x` rounded up to a multiple of `1/D`. -/
def rUp (D : ℕ) (x : ℚ) : ℚ := (⌈x * D⌉ : ℚ) / D

/-- `x ↦ x ^ 2`, `s` times, rounded up each time. -/
def sqUp (D : ℕ) : ℕ → ℚ → ℚ
  | 0, x => x
  | s + 1, x => sqUp D s (rUp D (x * x))

/-- An upper bound of `exp x` for `x < 2 ^ s`. -/
def expUp (s D : ℕ) (x : ℚ) : ℚ := sqUp D s (1 / (1 - x / 2 ^ s))

/-- `Hs` with rational numbers. -/
def HsQ (z : ℕ) : ℚ := ∑ i ∈ Finset.Icc 1 z, (1 : ℚ) / i

/-- `epsM` with rational numbers. -/
def epsMQ (q z : ℕ) : ℚ := ∑ d ∈ Finset.Icc 1 z, 2 / ((d : ℚ) * (q : ℚ) ^ (d * (z / d)))

/-- An upper bound of `Dk Q k z`. -/
def DkUp (D Q k z : ℕ) : ℚ :=
  ∑ d ∈ Finset.Icc k z, rUp D ((1 / (d : ℚ)) * (1 + 1 / ((Q : ℚ) ^ d - 1)))

/-- An upper bound of `∑_{j ≤ k} (v ^ j - 1)/j`. -/
def SkUp (D : ℕ) (v : ℚ) (k : ℕ) : ℚ := ∑ j ∈ Finset.Icc 1 k, rUp D ((v ^ j - 1) / j)

/-- The rational `Θ_k`: an upper bound of Rankin's quantity for the parameter `v`. -/
def ThQ (s D m : ℕ) (v : ℚ) (k : ℕ) : ℚ := rUp D (expUp s D (SkUp D v k) / v ^ ((m - k) / 2 + 1))

/-- An upper bound of `∑_{z < i ≤ j} 1/i`. -/
def hdUp (D z : ℕ) : ℕ → ℚ
  | 0 => 0
  | j + 1 => hdUp D z j + if z < j + 1 then rUp D (1 / ((j : ℚ) + 1)) else 0

/-- A lower bound of `gam1 z ξ`. -/
def gamLow (D z : ℕ) : ℕ → ℚ
  | 0 => 1
  | ξ + 1 => gamLow D z ξ + max 0 (1 - hdUp D z (ξ + 1))

/-- An upper bound of `Rsum`. -/
def RUp (s D Q m z : ℕ) (v : ℕ → ℚ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 z, rUp D ((1 / (k : ℚ)) * expUp s D (DkUp D Q k z) *
    (ThQ s D m (v k) k / (1 - ThQ s D m (v k) k)))

/-- An upper bound of `K1Q`. -/
def K1Up (D Q m z : ℕ) (g : ℕ → ℚ) : ℚ :=
  (1 / 2) * ∑ k ∈ Finset.Ioo z m, ∑ i ∈ Finset.Icc 1 (m / k),
    rUp D ((1 / (k : ℚ)) * (1 - (k : ℚ) / m) * (((Q : ℚ) ^ ((i - 1) * k))⁻¹ / g ((m - i * k) / 2)))

/-- An upper bound of `NstQ`. -/
def NUp (D Q m z : ℕ) : ℚ :=
  (1 / 2) * ∑ k ∈ Finset.Ioo z m,
    rUp D ((1 / (k : ℚ)) * (1 - (k : ℚ) / m) * ((2 * m / k - m / k : ℕ) : ℚ) / (Q : ℚ) ^ (m - k))

/-- The lower bound of the chain's expression. -/
def PhiLow (s D Q m z : ℕ) (v : ℕ → ℚ) : ℚ :=
  (1 / expUp s D (HsQ z + epsMQ Q z)) * (1 - RUp s D Q m z v) - K1Up D Q m z (gamLow D z) - NUp D Q m z

/-- The conditions the kernel checks for one `m`: `z` is the sieving limit, `v k` Rankin's parameter for the
degree `k`. The last one says `PhiLow ≥ 1/(7m)`: it gives the positivity, and the count `q ^ m / (7 m)`. -/
def CertOK (s D Q m z : ℕ) (v : ℕ → ℚ) : Prop :=
  z < m ∧ HsQ z + epsMQ Q z < 2 ^ s ∧
    (∀ k ∈ Finset.Icc 1 z, 1 ≤ v k ∧ SkUp D (v k) k < 2 ^ s ∧ DkUp D Q k z < 2 ^ s ∧
      ThQ s D m (v k) k < 1) ∧
    1 ≤ 7 * (m : ℚ) * PhiLow s D Q m z v

instance (s D Q m z : ℕ) (v : ℕ → ℚ) : Decidable (CertOK s D Q m z v) := by
  unfold CertOK
  infer_instance

theorem le_rUp {D : ℕ} (hD : 0 < D) (x : ℚ) : x ≤ rUp D x := by
  unfold rUp
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  rw [le_div_iff₀ hD']
  exact Int.le_ceil _

theorem gamLow_pos (D z : ℕ) : ∀ ξ, 1 ≤ gamLow D z ξ
  | 0 => le_rfl
  | ξ + 1 => by
    show 1 ≤ gamLow D z ξ + max 0 (1 - hdUp D z (ξ + 1))
    have := gamLow_pos D z ξ
    have h2 : (0 : ℚ) ≤ max 0 (1 - hdUp D z (ξ + 1)) := le_max_left _ _
    linarith

theorem K1Q_le_K1Up {D : ℕ} (hD : 0 < D) (Q m z : ℕ) (g : ℕ → ℚ) : K1Q Q m z g ≤ K1Up D Q m z g := by
  unfold K1Q K1Up
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => le_rUp hD _

theorem NstQ_le_NUp {D : ℕ} (hD : 0 < D) (Q m z : ℕ) : NstQ Q m z ≤ NUp D Q m z := by
  unfold NstQ NUp
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => le_rUp hD _) (by norm_num)

open Polynomial Finset

open scoped Classical

noncomputable section

theorem le_rUp_real {D : ℕ} (hD : 0 < D) (x : ℚ) : (x : ℝ) ≤ ((rUp D x : ℚ) : ℝ) := by
  exact_mod_cast le_rUp hD x

theorem exp_le_sqUp {D : ℕ} (hD : 0 < D) :
    ∀ (s : ℕ) (a : ℚ) (t : ℝ), Real.exp t ≤ (a : ℝ) → Real.exp (2 ^ s * t) ≤ ((sqUp D s a : ℚ) : ℝ)
  | 0, a, t, h => by
    rw [pow_zero, one_mul]
    exact h
  | s + 1, a, t, h => by
    have h2 : Real.exp (2 * t) ≤ ((rUp D (a * a) : ℚ) : ℝ) := by
      have hsq : Real.exp (2 * t) = Real.exp t * Real.exp t := by
        rw [← Real.exp_add]
        ring_nf
      have h0 : 0 ≤ Real.exp t := (Real.exp_pos t).le
      have h1 : Real.exp t * Real.exp t ≤ (a : ℝ) * a := mul_le_mul h h h0 (h0.trans h)
      have h3 := le_rUp_real hD (a * a)
      rw [Rat.cast_mul] at h3
      rw [hsq]
      linarith
    have ih := exp_le_sqUp hD s (rUp D (a * a)) (2 * t) h2
    have e : (2 : ℝ) ^ (s + 1) * t = 2 ^ s * (2 * t) := by ring
    rw [e]
    exact ih

/-- **The rational upper bound of the exponential.** -/
theorem exp_le_expUp {s D : ℕ} (hD : 0 < D) {x : ℚ} (hx : x < 2 ^ s) :
    Real.exp (x : ℝ) ≤ ((expUp s D x : ℚ) : ℝ) := by
  unfold expUp
  have hpow : (0 : ℝ) < 2 ^ s := by positivity
  have hxr : (x : ℝ) < 2 ^ s := by exact_mod_cast hx
  have ht1 : (x : ℝ) / 2 ^ s < 1 := by
    rw [div_lt_one hpow]
    exact hxr
  have h1 : Real.exp ((x : ℝ) / 2 ^ s) ≤ ((1 / (1 - x / 2 ^ s) : ℚ) : ℝ) := by
    have h := Real.add_one_le_exp (-((x : ℝ) / 2 ^ s))
    rw [Real.exp_neg] at h
    have hpos : 0 < 1 - (x : ℝ) / 2 ^ s := by linarith
    have he := Real.exp_pos ((x : ℝ) / 2 ^ s)
    push_cast
    rw [le_div_iff₀ hpos]
    calc Real.exp ((x : ℝ) / 2 ^ s) * (1 - (x : ℝ) / 2 ^ s)
        ≤ Real.exp ((x : ℝ) / 2 ^ s) * (Real.exp ((x : ℝ) / 2 ^ s))⁻¹ :=
          mul_le_mul_of_nonneg_left (by linarith) he.le
      _ = 1 := mul_inv_cancel₀ he.ne'
  have h2 := exp_le_sqUp hD s _ ((x : ℝ) / 2 ^ s) h1
  have e : (2 : ℝ) ^ s * ((x : ℝ) / 2 ^ s) = x := by field_simp
  rwa [e] at h2

theorem HsQ_cast (z : ℕ) : ((HsQ z : ℚ) : ℝ) = Hs z := by
  unfold HsQ Hs
  push_cast
  rfl

theorem epsMQ_cast (q z : ℕ) : ((epsMQ q z : ℚ) : ℝ) = epsM q z := by
  unfold epsMQ epsM
  push_cast
  rfl

theorem Dk_le_DkUp {D : ℕ} (hD : 0 < D) (Q k z : ℕ) : Dk Q k z ≤ ((DkUp D Q k z : ℚ) : ℝ) := by
  unfold Dk DkUp
  rw [Rat.cast_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  have := le_rUp_real hD ((1 / (d : ℚ)) * (1 + 1 / ((Q : ℚ) ^ d - 1)))
  push_cast at this
  exact this

theorem sum_le_hdUp {D : ℕ} (hD : 0 < D) (z : ℕ) :
    ∀ j : ℕ, ∑ i ∈ Finset.Icc (z + 1) j, (1 : ℝ) / i ≤ ((hdUp D z j : ℚ) : ℝ)
  | 0 => by
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    simp [hdUp]
  | j + 1 => by
    have ih := sum_le_hdUp hD z j
    show _ ≤ ((hdUp D z j + (if z < j + 1 then rUp D (1 / ((j : ℚ) + 1)) else 0) : ℚ) : ℝ)
    by_cases h : z < j + 1
    · rw [SelbergExact.ite_pos' h, Finset.sum_Icc_succ_top (by omega), Rat.cast_add]
      have h1 := le_rUp_real hD (1 / ((j : ℚ) + 1))
      push_cast at h1 ⊢
      linarith
    · rw [SelbergExact.ite_neg' h, add_zero]
      have e1 : Finset.Icc (z + 1) (j + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      have e2 : Finset.Icc (z + 1) j = ∅ := Finset.Icc_eq_empty (by omega)
      rw [e1, Finset.sum_empty]
      rw [e2, Finset.sum_empty] at ih
      exact ih

theorem gamLow_le_gam1 {D : ℕ} (hD : 0 < D) (z : ℕ) : ∀ ξ, ((gamLow D z ξ : ℚ) : ℝ) ≤ gam1 z ξ
  | 0 => by
    have h := gam1_pos z 0
    have e : gam1 z 0 = max 0 (1 - ∑ i ∈ Finset.Icc (z + 1) 0, (1 : ℝ) / i) := by
      unfold gam1
      simp
    rw [e, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero, max_eq_right zero_le_one]
    simp [gamLow]
  | ξ + 1 => by
    have ih := gamLow_le_gam1 hD z ξ
    have hs := sum_le_hdUp hD z (ξ + 1)
    have e : gam1 z (ξ + 1) =
        gam1 z ξ + max 0 (1 - ∑ i ∈ Finset.Icc (z + 1) (ξ + 1), (1 : ℝ) / i) := by
      unfold gam1
      rw [Finset.sum_range_succ]
    rw [e]
    show ((gamLow D z ξ + max 0 (1 - hdUp D z (ξ + 1)) : ℚ) : ℝ) ≤ _
    rw [Rat.cast_add, Rat.cast_max, Rat.cast_sub, Rat.cast_zero, Rat.cast_one]
    have hmax : max (0 : ℝ) (1 - ((hdUp D z (ξ + 1) : ℚ) : ℝ)) ≤
        max 0 (1 - ∑ i ∈ Finset.Icc (z + 1) (ξ + 1), (1 : ℝ) / i) := max_le_max le_rfl (by linarith)
    linarith

variable {F : Type*} [Field F] [Fintype F]

/-- **A certificate gives the count**: the quantity of `ThreeFactorsPositivity` is at least `q ^ m / (7 m)`. -/
theorem chain_cert_ge {s D Q m z : ℕ} {v : ℕ → ℚ} (hD : 0 < D) (hQ2 : 2 ≤ Q) (hQ : Q ≤ Fintype.card F)
    (h : CertOK s D Q m z v) :
    (Fintype.card F : ℝ) ^ m ≤ 7 * (m : ℝ) *
      ((Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
        (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
          wgt m P.natDegree * powBound m (2 * m) (primeList z) P i) := by
  obtain ⟨hzm, has, hk, hpos7⟩ := h
  have hm0 : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hpos : 0 < PhiLow s D Q m z v := by
    by_contra hc
    have hc' := not_lt.1 hc
    have : 7 * (m : ℚ) * PhiLow s D Q m z v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc'
    linarith
  -- Rankin's parameters
  have hΘ : ∀ k ∈ Finset.Icc 1 z, (1 : ℝ) ≤ ((v k : ℚ) : ℝ) ∧ ((ThQ s D m (v k) k : ℚ) : ℝ) < 1 ∧
      Real.exp (∑ j ∈ Finset.Icc 1 k, (((v k : ℚ) : ℝ) ^ j - 1) / j) /
          ((v k : ℚ) : ℝ) ^ ((m - k) / 2 + 1) ≤ ((ThQ s D m (v k) k : ℚ) : ℝ) := by
    intro k hkm
    obtain ⟨h1, h3, h5, h6⟩ := hk k hkm
    have hv1 : (1 : ℝ) ≤ ((v k : ℚ) : ℝ) := by exact_mod_cast h1
    have hv0 : (0 : ℝ) < ((v k : ℚ) : ℝ) := by linarith
    refine ⟨hv1, by exact_mod_cast h6, ?_⟩
    have hsum : ∑ j ∈ Finset.Icc 1 k, (((v k : ℚ) : ℝ) ^ j - 1) / j ≤ ((SkUp D (v k) k : ℚ) : ℝ) := by
      unfold SkUp
      rw [Rat.cast_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := le_rUp_real hD (((v k) ^ j - 1) / j)
      push_cast at this
      exact this
    have hexp : Real.exp (∑ j ∈ Finset.Icc 1 k, (((v k : ℚ) : ℝ) ^ j - 1) / j) ≤
        ((expUp s D (SkUp D (v k) k) : ℚ) : ℝ) :=
      (Real.exp_le_exp.2 hsum).trans (exp_le_expUp hD h3)
    have hpw : (0 : ℝ) < ((v k : ℚ) : ℝ) ^ ((m - k) / 2 + 1) := pow_pos hv0 _
    have hr := le_rUp_real hD (expUp s D (SkUp D (v k) k) / (v k) ^ ((m - k) / 2 + 1))
    rw [Rat.cast_div, Rat.cast_pow] at hr
    exact (div_le_div_of_nonneg_right hexp hpw.le).trans hr
  have hg : ∀ ξ, 0 < ((gamLow D z ξ : ℚ) : ℝ) ∧ ((gamLow D z ξ : ℚ) : ℝ) ≤ gam1 z ξ := fun ξ =>
    ⟨by
      have := gamLow_pos D z ξ
      exact_mod_cast lt_of_lt_of_le zero_lt_one this, gamLow_le_gam1 hD z ξ⟩
  -- the numerical inequality
  have ha : Real.exp (((HsQ z + epsMQ Q z : ℚ) : ℝ)) ≤ ((expUp s D (HsQ z + epsMQ Q z) : ℚ) : ℝ) :=
    exp_le_expUp hD has
  have haR : ((HsQ z + epsMQ Q z : ℚ) : ℝ) = Hs z + epsM Q z := by
    rw [Rat.cast_add, HsQ_cast, epsMQ_cast]
  rw [haR] at ha
  have hEpos : 0 < Real.exp (Hs z + epsM Q z) := Real.exp_pos _
  have hUpos : (0 : ℝ) < ((expUp s D (HsQ z + epsMQ Q z) : ℚ) : ℝ) := lt_of_lt_of_le hEpos ha
  have hA : 1 / ((expUp s D (HsQ z + epsMQ Q z) : ℚ) : ℝ) ≤ Real.exp (-(Hs z + epsM Q z)) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hEpos ha
  have hR : Rsum Q z (fun k => ((ThQ s D m (v k) k : ℚ) : ℝ)) ≤ ((RUp s D Q m z v : ℚ) : ℝ) := by
    unfold Rsum RUp
    rw [Rat.cast_sum]
    refine Finset.sum_le_sum fun k hkm => ?_
    obtain ⟨h1, h3, h5, h6⟩ := hk k hkm
    obtain ⟨hv1, hθ1, hθ⟩ := hΘ k hkm
    have hv0 : (0 : ℝ) < ((v k : ℚ) : ℝ) := by linarith
    have hθ0 : (0 : ℝ) ≤ ((ThQ s D m (v k) k : ℚ) : ℝ) :=
      le_trans (div_nonneg (Real.exp_pos _).le (pow_pos hv0 _).le) hθ
    have hτ : 0 ≤ ((ThQ s D m (v k) k : ℚ) : ℝ) / (1 - ((ThQ s D m (v k) k : ℚ) : ℝ)) :=
      div_nonneg hθ0 (by linarith)
    have hDk : Real.exp (Dk Q k z) ≤ ((expUp s D (DkUp D Q k z) : ℚ) : ℝ) :=
      (Real.exp_le_exp.2 (Dk_le_DkUp hD Q k z)).trans (exp_le_expUp hD h5)
    have hr := le_rUp_real hD ((1 / (k : ℚ)) * expUp s D (DkUp D Q k z) *
      (ThQ s D m (v k) k / (1 - ThQ s D m (v k) k)))
    push_cast at hr
    refine le_trans ?_ hr
    have hk0 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDk hk0) hτ
  have hK : K1 Q m z (fun ξ => ((gamLow D z ξ : ℚ) : ℝ)) ≤ ((K1Up D Q m z (gamLow D z) : ℚ) : ℝ) := by
    rw [← K1Q_cast]
    exact_mod_cast K1Q_le_K1Up hD Q m z (gamLow D z)
  have hN : Nst Q m z ≤ ((NUp D Q m z : ℚ) : ℝ) := by
    rw [← NstQ_cast]
    exact_mod_cast NstQ_le_NUp hD Q m z
  have hK0 := K1_nonneg Q m z (g := fun ξ => ((gamLow D z ξ : ℚ) : ℝ)) (fun ξ => (hg ξ).1)
  have hN0 := Nst_nonneg Q m z
  have hP : ((PhiLow s D Q m z v : ℚ) : ℝ) =
      1 / ((expUp s D (HsQ z + epsMQ Q z) : ℚ) : ℝ) * (1 - ((RUp s D Q m z v : ℚ) : ℝ)) -
        ((K1Up D Q m z (gamLow D z) : ℚ) : ℝ) - ((NUp D Q m z : ℚ) : ℝ) := by
    unfold PhiLow
    rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one]
  have hposR : (0 : ℝ) < ((PhiLow s D Q m z v : ℚ) : ℝ) := by exact_mod_cast hpos
  rw [hP] at hposR
  have hA0 : (0 : ℝ) < 1 / ((expUp s D (HsQ z + epsMQ Q z) : ℚ) : ℝ) := one_div_pos.2 hUpos
  have hR1 : 0 < 1 - ((RUp s D Q m z v : ℚ) : ℝ) := by
    by_contra hc
    have hc' := not_lt.1 hc
    have : 1 / ((expUp s D (HsQ z + epsMQ Q z) : ℚ) : ℝ) * (1 - ((RUp s D Q m z v : ℚ) : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hA0.le hc'
    linarith
  have hmul : 1 / ((expUp s D (HsQ z + epsMQ Q z) : ℚ) : ℝ) * (1 - ((RUp s D Q m z v : ℚ) : ℝ)) ≤
      Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z (fun k => ((ThQ s D m (v k) k : ℚ) : ℝ))) :=
    mul_le_mul hA (by linarith) hR1.le (Real.exp_pos _).le
  have hexpr : ((PhiLow s D Q m z v : ℚ) : ℝ) ≤
      Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z (fun k => ((ThQ s D m (v k) k : ℚ) : ℝ))) -
        K1 Q m z (fun ξ => ((gamLow D z ξ : ℚ) : ℝ)) - Nst Q m z := by
    rw [hP]
    linarith
  have hge := chain_ge_g hQ2 hQ hzm (fun k => ((v k : ℚ) : ℝ)) (fun k => ((ThQ s D m (v k) k : ℚ) : ℝ)) hΘ
    (fun ξ => ((gamLow D z ξ : ℚ) : ℝ)) hg (by linarith)
  have hqm := card_pow_pos (F := F) m
  have h7 : (1 : ℝ) ≤ 7 * (m : ℝ) * ((PhiLow s D Q m z v : ℚ) : ℝ) := by exact_mod_cast hpos7
  have hmR : (0 : ℝ) ≤ 7 * (m : ℝ) := by positivity
  calc (Fintype.card F : ℝ) ^ m = (Fintype.card F : ℝ) ^ m * 1 := (mul_one _).symm
    _ ≤ (Fintype.card F : ℝ) ^ m * (7 * (m : ℝ) * ((PhiLow s D Q m z v : ℚ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h7 hqm.le
    _ = 7 * (m : ℝ) * ((Fintype.card F : ℝ) ^ m * ((PhiLow s D Q m z v : ℚ) : ℝ)) := by ring
    _ ≤ 7 * (m : ℝ) * ((Fintype.card F : ℝ) ^ m *
          (Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z (fun k => ((ThQ s D m (v k) k : ℚ) : ℝ))) -
            K1 Q m z (fun ξ => ((gamLow D z ξ : ℚ) : ℝ)) - Nst Q m z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpr hqm.le) hmR
    _ ≤ _ := mul_le_mul_of_nonneg_left hge hmR

/-- **A certificate implies the chain**: the quantity of `ThreeFactorsPositivity` is positive. -/
theorem chain_cert {s D Q m z : ℕ} {v : ℕ → ℚ} (hD : 0 < D) (hQ2 : 2 ≤ Q) (hQ : Q ≤ Fintype.card F)
    (h : CertOK s D Q m z v) :
    0 < (Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
      (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
        wgt m P.natDegree * powBound m (2 * m) (primeList z) P i := by
  have hge := chain_cert_ge (F := F) hD hQ2 hQ h
  have hqm := card_pow_pos (F := F) m
  have hm0 : (0 : ℝ) < 7 * (m : ℝ) := by
    have : 0 < m := by have := h.1; omega
    positivity
  by_contra hc
  have hc' := not_lt.1 hc
  have := mul_nonpos_of_nonneg_of_nonpos hm0.le hc'
  linarith

end

/-! The axioms used: the standard three only. -/
#print axioms chain_cert
#print axioms chain_cert_ge

end LegendrePoly
