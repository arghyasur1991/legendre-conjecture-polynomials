import LegendrePoly.ThreeFactors.LargeGam
import LegendrePoly.ThreeFactors.LargeR

/-!
# A general sieving limit, third piece: the penalty, and every `m ≥ 360`

Claim C-074 (`three_factors/CLAIMS.md`). For `z ≥ 40` and `9z ≤ m ≤ 9z + 8`:

* `K1 2 m z (gam1 z) ≤ (1/2)(Tsum + m²/2^z)`: the powers `P^i`, `i ≥ 2`, cost at most `m/2^z` each.
* `Tsum ≤ 0.9030/z` (`Tsum_le`): the degrees `k` between `z` and `m` in eight ranges, by the size of
  `ξ = ⌊(m-k)/2⌋` against `z`: `ξ < z` (where `gam1 = ξ + 1`), six ranges `ρ z ≤ ξ < (ρ + 1/4) z` for
  `ρ = 1, 5/4, …, 9/4` (each term at most the largest, `gam1 ≥ c(ρ) z`), and `ξ ≥ (5/2) z` (the sum of `1/k`
  against a logarithm).
* `Nst 2 m z ≤ 8/m² + m²/2^(z+2)` (`Nst_le`).
-/

namespace LegendrePoly

open Finset

noncomputable section

theorem one_le_gam1 (z ξ : ℕ) : 1 ≤ gam1 z ξ := by
  have h := gam1_mono z (Nat.zero_le ξ)
  rw [gam1_of_le (Nat.zero_le z)] at h
  norm_num at h
  exact h

theorem wgt_le_one (m k : ℕ) : wgt m k ≤ 1 := by
  unfold wgt
  have h : (0 : ℝ) ≤ (k : ℝ) / m := by positivity
  linarith

/-! ### The powers `P^i` with `i ≥ 2` -/

theorem inner_le {z m k : ℕ} (hzk : z < k) (hkm : k < m) :
    ∑ i ∈ Finset.Icc 1 (m / k), (((2 : ℕ) : ℝ) ^ ((i - 1) * k))⁻¹ / gam1 z ((m - i * k) / 2) ≤
      1 / gam1 z ((m - k) / 2) + (m : ℝ) / 2 ^ z := by
  have hn : 1 ≤ m / k := (Nat.one_le_div_iff (by omega)).2 hkm.le
  rw [← Finset.sum_Ioc_add_eq_sum_Icc hn]
  have h1 : (((2 : ℕ) : ℝ) ^ ((1 - 1) * k))⁻¹ / gam1 z ((m - 1 * k) / 2) =
      1 / gam1 z ((m - k) / 2) := by simp
  rw [h1]
  have hpz : (0 : ℝ) < 2 ^ z := by positivity
  have hterm : ∀ i ∈ Finset.Ioc 1 (m / k),
      (((2 : ℕ) : ℝ) ^ ((i - 1) * k))⁻¹ / gam1 z ((m - i * k) / 2) ≤ 1 / (2 : ℝ) ^ z := by
    intro i hi
    obtain ⟨hi1, _⟩ := Finset.mem_Ioc.1 hi
    have hg := one_le_gam1 z ((m - i * k) / 2)
    have hexp : z ≤ (i - 1) * k := by
      have h : k ≤ (i - 1) * k := Nat.le_mul_of_pos_left k (by omega)
      omega
    have hp : (2 : ℝ) ^ z ≤ (2 : ℝ) ^ ((i - 1) * k) := pow_le_pow_right₀ (by norm_num) hexp
    have hpe : (0 : ℝ) < (2 : ℝ) ^ ((i - 1) * k) := by positivity
    push_cast
    rw [div_le_div_iff₀ (by linarith) hpz]
    have hinv : ((2 : ℝ) ^ ((i - 1) * k))⁻¹ * 2 ^ z ≤ 1 := by
      rw [inv_mul_le_iff₀ hpe]
      linarith
    linarith
  have hrest : ∑ i ∈ Finset.Ioc 1 (m / k),
      (((2 : ℕ) : ℝ) ^ ((i - 1) * k))⁻¹ / gam1 z ((m - i * k) / 2) ≤ (m : ℝ) / 2 ^ z := by
    calc ∑ i ∈ Finset.Ioc 1 (m / k), (((2 : ℕ) : ℝ) ^ ((i - 1) * k))⁻¹ / gam1 z ((m - i * k) / 2)
        ≤ ∑ _i ∈ Finset.Ioc 1 (m / k), 1 / (2 : ℝ) ^ z := Finset.sum_le_sum hterm
      _ = ((m / k - 1 : ℕ) : ℝ) * (1 / 2 ^ z) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (m : ℝ) / 2 ^ z := by
          have h : ((m / k - 1 : ℕ) : ℝ) ≤ m := by
            exact_mod_cast (Nat.sub_le _ _).trans (Nat.div_le_self m k)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right h hpz.le
  linarith

/-- The sum over the first powers. -/
def Tsum (m z : ℕ) : ℝ := ∑ k ∈ Finset.Ioo z m, (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)

theorem K1_le_Tsum (z m : ℕ) : K1 2 m z (gam1 z) ≤ (1 / 2) * (Tsum m z + (m : ℝ) ^ 2 / 2 ^ z) := by
  unfold K1 Tsum
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ z := by positivity
  have hterm : ∀ k ∈ Finset.Ioo z m, (1 / (k : ℝ)) * wgt m k *
        ∑ i ∈ Finset.Icc 1 (m / k), (((2 : ℕ) : ℝ) ^ ((i - 1) * k))⁻¹ / gam1 z ((m - i * k) / 2) ≤
      (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) + (m : ℝ) / 2 ^ z := by
    intro k hk
    obtain ⟨hzk, hkm⟩ := Finset.mem_Ioo.1 hk
    have hin := inner_le hzk hkm
    have hw := wgt_pos hkm
    have hw1 := wgt_le_one m k
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hik : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    have hik1 : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hk1
    have hc0 : 0 ≤ (1 / (k : ℝ)) * wgt m k := mul_nonneg hik hw.le
    have hc1 : (1 / (k : ℝ)) * wgt m k ≤ 1 := by nlinarith
    calc (1 / (k : ℝ)) * wgt m k *
          ∑ i ∈ Finset.Icc 1 (m / k), (((2 : ℕ) : ℝ) ^ ((i - 1) * k))⁻¹ / gam1 z ((m - i * k) / 2)
        ≤ (1 / (k : ℝ)) * wgt m k * (1 / gam1 z ((m - k) / 2) + (m : ℝ) / 2 ^ z) :=
          mul_le_mul_of_nonneg_left hin hc0
      _ = (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) +
            (1 / (k : ℝ)) * wgt m k * ((m : ℝ) / 2 ^ z) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_right hc1 hm0
          linarith
  have hcard : ((m - z - 1 : ℕ) : ℝ) ≤ m := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  calc ∑ k ∈ Finset.Ioo z m, (1 / (k : ℝ)) * wgt m k *
        ∑ i ∈ Finset.Icc 1 (m / k), (((2 : ℕ) : ℝ) ^ ((i - 1) * k))⁻¹ / gam1 z ((m - i * k) / 2)
      ≤ ∑ k ∈ Finset.Ioo z m,
          ((1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) + (m : ℝ) / 2 ^ z) :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.Ioo z m, (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)) +
          ((m - z - 1 : ℕ) : ℝ) * ((m : ℝ) / 2 ^ z) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
    _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hcard hm0
        have e : (m : ℝ) * ((m : ℝ) / 2 ^ z) = (m : ℝ) ^ 2 / 2 ^ z := by ring
        linarith

/-! ### The ranges of `k` -/

/-- A range where `ξ = ⌊(m-k)/2⌋` lies between `t` and `t'`: every term against the largest. -/
theorem block_le {z m t t' : ℕ} {g : ℝ} (hg : 0 < g) (ht : 1 ≤ t) (htt : t ≤ t') (ht' : 2 * t' < m)
    (hgam : ∀ ξ, t ≤ ξ → g ≤ gam1 z ξ) :
    ∑ k ∈ Finset.Ioc (m - 2 * t') (m - 2 * t), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤
      (2 * ((t' : ℝ) - t)) * ((2 * (t' : ℝ)) / (((m : ℝ) - 2 * t') * m)) / g := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hA : (0 : ℝ) < (m : ℝ) - 2 * t' := by
    have h : ((2 * t' : ℕ) : ℝ) < m := by exact_mod_cast ht'
    push_cast at h
    linarith
  have ht0 : (0 : ℝ) ≤ 2 * (t' : ℝ) := by positivity
  have hterm : ∀ k ∈ Finset.Ioc (m - 2 * t') (m - 2 * t),
      (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤
        ((2 * (t' : ℝ)) / (((m : ℝ) - 2 * t') * m)) / g := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk
    have hkm : k < m := by omega
    have hgk := hgam ((m - k) / 2) (by omega)
    have hkR : (m : ℝ) - 2 * t' ≤ k := by
      have h : (m : ℝ) ≤ ((k + 2 * t' : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ k + 2 * t')
      push_cast at h
      linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have hmk : (m : ℝ) - k ≤ 2 * t' := by linarith
    have hnum0 : 0 ≤ (m : ℝ) - k := by
      have h : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
      linarith
    have e : (1 / (k : ℝ)) * wgt m k = ((m : ℝ) - k) / (k * m) := by
      unfold wgt
      field_simp
    rw [e]
    have h1 : ((m : ℝ) - k) / (k * m) ≤ (2 * (t' : ℝ)) / (((m : ℝ) - 2 * t') * m) := by
      rw [div_le_div_iff₀ (mul_pos hk0 hm0) (mul_pos hA hm0)]
      have h2 : ((m : ℝ) - k) * ((m : ℝ) - 2 * t') ≤ 2 * (t' : ℝ) * k :=
        mul_le_mul hmk hkR hA.le ht0
      nlinarith
    have hgpos : 0 < gam1 z ((m - k) / 2) := lt_of_lt_of_le hg hgk
    calc ((m : ℝ) - k) / (k * m) / gam1 z ((m - k) / 2)
        ≤ (2 * (t' : ℝ)) / (((m : ℝ) - 2 * t') * m) / gam1 z ((m - k) / 2) :=
          div_le_div_of_nonneg_right h1 hgpos.le
      _ ≤ _ := div_le_div_of_nonneg_left (div_nonneg ht0 (mul_pos hA hm0).le) hg hgk
  have hcard : ((m - 2 * t - (m - 2 * t') : ℕ) : ℝ) = 2 * ((t' : ℝ) - t) := by
    have h : m - 2 * t - (m - 2 * t') = 2 * (t' - t) := by omega
    rw [h]
    push_cast [Nat.cast_sub htt]
    ring
  calc ∑ k ∈ Finset.Ioc (m - 2 * t') (m - 2 * t), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)
      ≤ ∑ _k ∈ Finset.Ioc (m - 2 * t') (m - 2 * t), ((2 * (t' : ℝ)) / (((m : ℝ) - 2 * t') * m)) / g :=
        Finset.sum_le_sum hterm
    _ = _ := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, hcard]
        ring

/-- The numbers for one range. -/
theorem block_num {z m t t' ρ' c lam : ℝ} (hz : 40 ≤ z) (hρ : ρ' ≤ 5 / 2) (hc : 0 < c)
    (hlam : 0 ≤ lam) (ht0 : 0 ≤ t') (hta : t' - t ≤ z / 4 + 3 / 4)
    (ht' : t' ≤ ρ' * z + 3 / 4) (hm : 9 * z ≤ m) (hA : (9 - 2 * ρ') * z - 3 / 2 ≤ m - 2 * t')
    (hnum : (z + 3) * (ρ' * z + 3 / 4) ≤ lam * c * ((9 * z) * ((9 - 2 * ρ') * z - 3 / 2))) :
    (2 * (t' - t)) * ((2 * t') / ((m - 2 * t') * m)) / (c * z) ≤ lam / z := by
  have hz0 : 0 < z := by linarith
  have hA0 : 0 < (9 - 2 * ρ') * z - 3 / 2 := by nlinarith
  have hmA : 0 < m - 2 * t' := lt_of_lt_of_le hA0 hA
  have hm0 : 0 < m := by linarith
  have h1 : (t' - t) * t' ≤ (z / 4 + 3 / 4) * (ρ' * z + 3 / 4) :=
    mul_le_mul hta ht' ht0 (by linarith)
  have h2 : ((9 - 2 * ρ') * z - 3 / 2) * (9 * z) ≤ (m - 2 * t') * m :=
    mul_le_mul hA hm (by linarith) hmA.le
  have hlc : 0 ≤ lam * c := mul_nonneg hlam hc.le
  have key : 4 * ((t' - t) * t') ≤ lam * c * ((m - 2 * t') * m) := by
    have h3 := mul_le_mul_of_nonneg_left h2 hlc
    nlinarith
  have hden : 0 < (m - 2 * t') * m := mul_pos hmA hm0
  calc (2 * (t' - t)) * ((2 * t') / ((m - 2 * t') * m)) / (c * z)
      = (4 * ((t' - t) * t')) / ((m - 2 * t') * m) / (c * z) := by ring
    _ ≤ (lam * c * ((m - 2 * t') * m)) / ((m - 2 * t') * m) / (c * z) := by
        exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right key hden.le)
          (mul_pos hc hz0).le
    _ = lam / z := by
        field_simp

/-- The range `ξ ≥ t`, up to `k = B`: the sum of `1/k` against a logarithm. -/
theorem top_le {z m B : ℕ} {g : ℝ} (hg : 0 < g) (hz : 1 ≤ z) (hzB : z ≤ B) (hBm : B < m)
    (hgam : ∀ k ∈ Finset.Ioc z B, g ≤ gam1 z ((m - k) / 2)) :
    ∑ k ∈ Finset.Ioc z B, (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤
      (Real.log ((B : ℝ) / z) - ((B : ℝ) - z) / m) / g := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hterm : ∀ k ∈ Finset.Ioc z B,
      (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤ (1 / (k : ℝ) - 1 / m) / g := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.1 hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have e : (1 / (k : ℝ)) * wgt m k = 1 / (k : ℝ) - 1 / m := by
      unfold wgt
      field_simp
    rw [e]
    have hnn : 0 ≤ 1 / (k : ℝ) - 1 / m := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hk0 (by exact_mod_cast (by omega : k ≤ m))
    exact div_le_div_of_nonneg_left hnn hg (hgam k hk)
  have hI : Finset.Icc (z + 1) B = Finset.Ioc z B := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hlog := hd_le_log hz B hzB
  rw [hI] at hlog
  calc ∑ k ∈ Finset.Ioc z B, (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)
      ≤ ∑ k ∈ Finset.Ioc z B, (1 / (k : ℝ) - 1 / m) / g := Finset.sum_le_sum hterm
    _ = ((∑ k ∈ Finset.Ioc z B, 1 / (k : ℝ)) - ((B : ℝ) - z) / m) / g := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
          Nat.cast_sub hzB]
        ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hg.le

/-- The range `ξ < z`, where `gam1 z ξ = ξ + 1`. -/
theorem last_le {z m : ℕ} (hz : 1 ≤ z) (h2z : 2 * z < m) :
    ∑ k ∈ Finset.Ioo (m - 2 * z) m, (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤
      (2 * (z : ℝ)) * (2 / (((m : ℝ) - 2 * z) * m)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hA : (0 : ℝ) < (m : ℝ) - 2 * z := by
    have h : ((2 * z : ℕ) : ℝ) < m := by exact_mod_cast h2z
    push_cast at h
    linarith
  have hterm : ∀ k ∈ Finset.Ioo (m - 2 * z) m,
      (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤ 2 / (((m : ℝ) - 2 * z) * m) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioo.1 hk
    have hξ : (m - k) / 2 ≤ z := by omega
    rw [gam1_of_le hξ]
    have hkR : (m : ℝ) - 2 * z ≤ k := by
      have h : (m : ℝ) ≤ ((k + 2 * z : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ k + 2 * z)
      push_cast at h
      linarith
    have hk0 : (0 : ℝ) < k := by linarith
    have hnum0 : 0 ≤ (m : ℝ) - k := by
      have h : (k : ℝ) ≤ m := by exact_mod_cast hk2.le
      linarith
    have hξR : (m : ℝ) - k ≤ 2 * ((((m - k) / 2 : ℕ) : ℝ) + 1) := by
      have h : m ≤ k + (2 * ((m - k) / 2) + 2) := by omega
      have h' : (m : ℝ) ≤ ((k + (2 * ((m - k) / 2) + 2) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
    have hξ0 : (0 : ℝ) < (((m - k) / 2 : ℕ) : ℝ) + 1 := by positivity
    have e : (1 / (k : ℝ)) * wgt m k = ((m : ℝ) - k) / (k * m) := by
      unfold wgt
      field_simp
    rw [e, div_div, div_le_div_iff₀ (mul_pos (mul_pos hk0 hm0) hξ0) (mul_pos hA hm0)]
    have h3 : ((m : ℝ) - k) * ((m : ℝ) - 2 * z) ≤ 2 * ((((m - k) / 2 : ℕ) : ℝ) + 1) * k :=
      mul_le_mul hξR hkR hA.le (by positivity)
    nlinarith
  have hcard : ((m - (m - 2 * z) - 1 : ℕ) : ℝ) ≤ 2 * (z : ℝ) := by
    have h : m - (m - 2 * z) - 1 ≤ 2 * z := by omega
    exact_mod_cast h
  calc ∑ k ∈ Finset.Ioo (m - 2 * z) m, (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)
      ≤ ∑ _k ∈ Finset.Ioo (m - 2 * z) m, 2 / (((m : ℝ) - 2 * z) * m) := Finset.sum_le_sum hterm
    _ = ((m - (m - 2 * z) - 1 : ℕ) : ℝ) * (2 / (((m : ℝ) - 2 * z) * m)) := by
        rw [Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (div_nonneg (by norm_num) (mul_pos hA hm0).le)

/-! ### The sum over the first powers: the eight ranges -/

theorem Tblock0 {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) :
    ∑ k ∈ Finset.Ioc (m - 2 * ((5 * z + 3) / 4)) (m - 2 * z), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤
      (2350 / 100000) / z := by
  have hz1 : 1 ≤ z := by omega
  have hzR : (40 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hmR : (9 : ℝ) * z ≤ m := by exact_mod_cast hm1
  have r1a : (5 : ℝ) * z ≤ 4 * ((((5 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 5 * z ≤ 4 * ((5 * z + 3) / 4))
  have r1b : 4 * ((((5 * z + 3) / 4) : ℕ) : ℝ) ≤ 5 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((5 * z + 3) / 4) ≤ 5 * z + 3)
  have hg : ∀ ξ, z ≤ ξ → (1 : ℝ) * (z : ℝ) ≤ gam1 z ξ := by
    intro ξ hξ
    have h := gam1_mono z hξ
    rw [gam1_of_le le_rfl] at h
    linarith
  refine (block_le (z := z) (m := m) (t := z) (t' := ((5 * z + 3) / 4))
    (g := (1 : ℝ) * (z : ℝ)) (mul_pos (by norm_num) hz0) (by omega) (by omega) (by omega) hg).trans ?_
  refine block_num (ρ' := 5 / 4) hzR (by norm_num) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
    (by linarith) (by linarith) hmR (by linarith) ?_
  nlinarith [mul_nonneg hz0.le (sub_nonneg.2 hzR)]

theorem Tblock1 {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) :
    ∑ k ∈ Finset.Ioc (m - 2 * ((6 * z + 3) / 4)) (m - 2 * ((5 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤
      (2493 / 100000) / z := by
  have hz1 : 1 ≤ z := by omega
  have hzR : (40 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hmR : (9 : ℝ) * z ≤ m := by exact_mod_cast hm1
  have r1a : (5 : ℝ) * z ≤ 4 * ((((5 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 5 * z ≤ 4 * ((5 * z + 3) / 4))
  have r1b : 4 * ((((5 * z + 3) / 4) : ℕ) : ℝ) ≤ 5 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((5 * z + 3) / 4) ≤ 5 * z + 3)
  have r2a : (6 : ℝ) * z ≤ 4 * ((((6 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 6 * z ≤ 4 * ((6 * z + 3) / 4))
  have r2b : 4 * ((((6 * z + 3) / 4) : ℕ) : ℝ) ≤ 6 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((6 * z + 3) / 4) ≤ 6 * z + 3)
  have hg : ∀ ξ, ((5 * z + 3) / 4) ≤ ξ → (2 * (5 / 4) - 1 - 5 / 4 * (2235 / 10000) : ℝ) * (z : ℝ) ≤ gam1 z ξ := fun ξ hξ =>
    gam1_ge_of_ratio hz1 (ρ := 5 / 4) (by norm_num)
      (mul_le_mul_of_nonneg_left log_five_fourths_le (by norm_num)) (t := ((5 * z + 3) / 4))
      (by linarith) (by linarith) hξ
  refine (block_le (z := z) (m := m) (t := ((5 * z + 3) / 4)) (t' := ((6 * z + 3) / 4))
    (g := (2 * (5 / 4) - 1 - 5 / 4 * (2235 / 10000) : ℝ) * (z : ℝ)) (mul_pos (by norm_num) hz0) (by omega) (by omega) (by omega) hg).trans ?_
  refine block_num (ρ' := 3 / 2) hzR (by norm_num) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
    (by linarith) (by linarith) hmR (by linarith) ?_
  nlinarith [mul_nonneg hz0.le (sub_nonneg.2 hzR)]

theorem Tblock2 {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) :
    ∑ k ∈ Finset.Ioc (m - 2 * ((7 * z + 3) / 4)) (m - 2 * ((6 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤
      (2781 / 100000) / z := by
  have hz1 : 1 ≤ z := by omega
  have hzR : (40 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hmR : (9 : ℝ) * z ≤ m := by exact_mod_cast hm1
  have r2a : (6 : ℝ) * z ≤ 4 * ((((6 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 6 * z ≤ 4 * ((6 * z + 3) / 4))
  have r2b : 4 * ((((6 * z + 3) / 4) : ℕ) : ℝ) ≤ 6 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((6 * z + 3) / 4) ≤ 6 * z + 3)
  have r3a : (7 : ℝ) * z ≤ 4 * ((((7 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 7 * z ≤ 4 * ((7 * z + 3) / 4))
  have r3b : 4 * ((((7 * z + 3) / 4) : ℕ) : ℝ) ≤ 7 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((7 * z + 3) / 4) ≤ 7 * z + 3)
  have hg : ∀ ξ, ((6 * z + 3) / 4) ≤ ξ → (2 * (3 / 2) - 1 - 3 / 2 * (406 / 1000) : ℝ) * (z : ℝ) ≤ gam1 z ξ := fun ξ hξ =>
    gam1_ge_of_ratio hz1 (ρ := 3 / 2) (by norm_num)
      (mul_le_mul_of_nonneg_left log_three_halves_le (by norm_num)) (t := ((6 * z + 3) / 4))
      (by linarith) (by linarith) hξ
  refine (block_le (z := z) (m := m) (t := ((6 * z + 3) / 4)) (t' := ((7 * z + 3) / 4))
    (g := (2 * (3 / 2) - 1 - 3 / 2 * (406 / 1000) : ℝ) * (z : ℝ)) (mul_pos (by norm_num) hz0) (by omega) (by omega) (by omega) hg).trans ?_
  refine block_num (ρ' := 7 / 4) hzR (by norm_num) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
    (by linarith) (by linarith) hmR (by linarith) ?_
  nlinarith [mul_nonneg hz0.le (sub_nonneg.2 hzR)]

theorem Tblock3 {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) :
    ∑ k ∈ Finset.Ioc (m - 2 * ((8 * z + 3) / 4)) (m - 2 * ((7 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤
      (3199 / 100000) / z := by
  have hz1 : 1 ≤ z := by omega
  have hzR : (40 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hmR : (9 : ℝ) * z ≤ m := by exact_mod_cast hm1
  have r3a : (7 : ℝ) * z ≤ 4 * ((((7 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 7 * z ≤ 4 * ((7 * z + 3) / 4))
  have r3b : 4 * ((((7 * z + 3) / 4) : ℕ) : ℝ) ≤ 7 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((7 * z + 3) / 4) ≤ 7 * z + 3)
  have r4a : (8 : ℝ) * z ≤ 4 * ((((8 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 8 * z ≤ 4 * ((8 * z + 3) / 4))
  have r4b : 4 * ((((8 * z + 3) / 4) : ℕ) : ℝ) ≤ 8 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((8 * z + 3) / 4) ≤ 8 * z + 3)
  have hg : ∀ ξ, ((7 * z + 3) / 4) ≤ ξ → (2 * (7 / 4) - 1 - 7 / 4 * (5605 / 10000) : ℝ) * (z : ℝ) ≤ gam1 z ξ := fun ξ hξ =>
    gam1_ge_of_ratio hz1 (ρ := 7 / 4) (by norm_num)
      (mul_le_mul_of_nonneg_left log_seven_fourths_le (by norm_num)) (t := ((7 * z + 3) / 4))
      (by linarith) (by linarith) hξ
  refine (block_le (z := z) (m := m) (t := ((7 * z + 3) / 4)) (t' := ((8 * z + 3) / 4))
    (g := (2 * (7 / 4) - 1 - 7 / 4 * (5605 / 10000) : ℝ) * (z : ℝ)) (mul_pos (by norm_num) hz0) (by omega) (by omega) (by omega) hg).trans ?_
  refine block_num (ρ' := 2) hzR (by norm_num) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
    (by linarith) (by linarith) hmR (by linarith) ?_
  nlinarith [mul_nonneg hz0.le (sub_nonneg.2 hzR)]

theorem Tblock4 {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) :
    ∑ k ∈ Finset.Ioc (m - 2 * ((9 * z + 3) / 4)) (m - 2 * ((8 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤
      (3764 / 100000) / z := by
  have hz1 : 1 ≤ z := by omega
  have hzR : (40 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hmR : (9 : ℝ) * z ≤ m := by exact_mod_cast hm1
  have r4a : (8 : ℝ) * z ≤ 4 * ((((8 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 8 * z ≤ 4 * ((8 * z + 3) / 4))
  have r4b : 4 * ((((8 * z + 3) / 4) : ℕ) : ℝ) ≤ 8 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((8 * z + 3) / 4) ≤ 8 * z + 3)
  have r5a : (9 : ℝ) * z ≤ 4 * ((((9 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 9 * z ≤ 4 * ((9 * z + 3) / 4))
  have r5b : 4 * ((((9 * z + 3) / 4) : ℕ) : ℝ) ≤ 9 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((9 * z + 3) / 4) ≤ 9 * z + 3)
  have hg : ∀ ξ, ((8 * z + 3) / 4) ≤ ξ → (2 * (2) - 1 - 2 * (6932 / 10000) : ℝ) * (z : ℝ) ≤ gam1 z ξ := fun ξ hξ =>
    gam1_ge_of_ratio hz1 (ρ := 2) (by norm_num)
      (mul_le_mul_of_nonneg_left log_two_le (by norm_num)) (t := ((8 * z + 3) / 4))
      (by linarith) (by linarith) hξ
  refine (block_le (z := z) (m := m) (t := ((8 * z + 3) / 4)) (t' := ((9 * z + 3) / 4))
    (g := (2 * (2) - 1 - 2 * (6932 / 10000) : ℝ) * (z : ℝ)) (mul_pos (by norm_num) hz0) (by omega) (by omega) (by omega) hg).trans ?_
  refine block_num (ρ' := 9 / 4) hzR (by norm_num) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
    (by linarith) (by linarith) hmR (by linarith) ?_
  nlinarith [mul_nonneg hz0.le (sub_nonneg.2 hzR)]

theorem Tblock5 {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) :
    ∑ k ∈ Finset.Ioc (m - 2 * ((10 * z + 3) / 4)) (m - 2 * ((9 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤
      (4539 / 100000) / z := by
  have hz1 : 1 ≤ z := by omega
  have hzR : (40 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hmR : (9 : ℝ) * z ≤ m := by exact_mod_cast hm1
  have r5a : (9 : ℝ) * z ≤ 4 * ((((9 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 9 * z ≤ 4 * ((9 * z + 3) / 4))
  have r5b : 4 * ((((9 * z + 3) / 4) : ℕ) : ℝ) ≤ 9 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((9 * z + 3) / 4) ≤ 9 * z + 3)
  have r6a : (10 : ℝ) * z ≤ 4 * ((((10 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 10 * z ≤ 4 * ((10 * z + 3) / 4))
  have r6b : 4 * ((((10 * z + 3) / 4) : ℕ) : ℝ) ≤ 10 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((10 * z + 3) / 4) ≤ 10 * z + 3)
  have hg : ∀ ξ, ((9 * z + 3) / 4) ≤ ξ → (2 * (9 / 4) - 1 - 9 / 4 * (812 / 1000) : ℝ) * (z : ℝ) ≤ gam1 z ξ := fun ξ hξ =>
    gam1_ge_of_ratio hz1 (ρ := 9 / 4) (by norm_num)
      (mul_le_mul_of_nonneg_left log_nine_fourths_le (by norm_num)) (t := ((9 * z + 3) / 4))
      (by linarith) (by linarith) hξ
  refine (block_le (z := z) (m := m) (t := ((9 * z + 3) / 4)) (t' := ((10 * z + 3) / 4))
    (g := (2 * (9 / 4) - 1 - 9 / 4 * (812 / 1000) : ℝ) * (z : ℝ)) (mul_pos (by norm_num) hz0) (by omega) (by omega) (by omega) hg).trans ?_
  refine block_num (ρ' := 5 / 2) hzR (by norm_num) (by norm_num) (by norm_num) (Nat.cast_nonneg _)
    (by linarith) (by linarith) hmR (by linarith) ?_
  nlinarith [mul_nonneg hz0.le (sub_nonneg.2 hzR)]

theorem Ttop {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) (hm2 : m ≤ 9 * z + 8) :
    ∑ k ∈ Finset.Ioc z (m - 2 * ((10 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤ (6482 / 10000) / z := by
  have hz1 : 1 ≤ z := by omega
  have hzR : (40 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hmR : (9 : ℝ) * z ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  have r6a : (10 : ℝ) * z ≤ 4 * ((((10 * z + 3) / 4) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 10 * z ≤ 4 * ((10 * z + 3) / 4))
  have r6b : 4 * ((((10 * z + 3) / 4) : ℕ) : ℝ) ≤ 10 * z + 3 := by
    exact_mod_cast (by omega : 4 * ((10 * z + 3) / 4) ≤ 10 * z + 3)
  have hg : ∀ ξ, ((10 * z + 3) / 4) ≤ ξ → (2 * (5 / 2) - 1 - 5 / 2 * (9167 / 10000) : ℝ) * (z : ℝ) ≤ gam1 z ξ := fun ξ hξ =>
    gam1_ge_of_ratio hz1 (ρ := 5 / 2) (by norm_num)
      (mul_le_mul_of_nonneg_left log_five_halves_le (by norm_num)) (t := ((10 * z + 3) / 4))
      (by linarith) (by linarith) hξ
  have hB1 : ((5 : ℕ) : ℝ) * (((m - 2 * ((10 * z + 3) / 4)) : ℕ) : ℝ) ≤ ((21 : ℕ) : ℝ) * z := by
    exact_mod_cast (by omega : 5 * (m - 2 * ((10 * z + 3) / 4)) ≤ 21 * z)
  have hB2 : ((79 : ℕ) : ℝ) * m + ((240 : ℕ) : ℝ) * z ≤ ((240 : ℕ) : ℝ) * (((m - 2 * ((10 * z + 3) / 4)) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 79 * m + 240 * z ≤ 240 * (m - 2 * ((10 * z + 3) / 4)))
  have hB0 : (0 : ℝ) < (((m - 2 * ((10 * z + 3) / 4)) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (m - 2 * ((10 * z + 3) / 4)))
  push_cast at hB1 hB2
  have hc6 : (0 : ℝ) < (2 * (5 / 2) - 1 - 5 / 2 * (9167 / 10000) : ℝ) * (z : ℝ) := mul_pos (by norm_num) hz0
  have h := top_le (z := z) (m := m) (B := (m - 2 * ((10 * z + 3) / 4))) hc6 hz1 (by omega) (by omega)
    (fun k hk => hg ((m - k) / 2) (by have := (Finset.mem_Ioc.1 hk).2; omega))
  refine h.trans ?_
  have hratio : (((m - 2 * ((10 * z + 3) / 4)) : ℕ) : ℝ) / z ≤ 21 / 5 := by
    rw [div_le_div_iff₀ hz0 (by norm_num)]
    linarith
  have hlog : Real.log ((((m - 2 * ((10 * z + 3) / 4)) : ℕ) : ℝ) / z) ≤ 14364 / 10000 := by
    refine (Real.log_le_log (div_pos hB0 hz0) hratio).trans ?_
    have e : (21 / 5 : ℝ) = 2 * 2 * (21 / 20) := by norm_num
    rw [e, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    have h1 := log_two_le
    have h2 := Real.log_le_sub_one_of_pos (x := (21 / 20 : ℝ)) (by norm_num)
    linarith
  have hfrac : (79 / 240 : ℝ) ≤ ((((m - 2 * ((10 * z + 3) / 4)) : ℕ) : ℝ) - z) / m := by
    rw [div_le_div_iff₀ (by norm_num) hm0]
    linarith
  rw [div_le_div_iff₀ hc6 hz0]
  nlinarith

theorem Tlast {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) :
    ∑ k ∈ Finset.Ioo (m - 2 * z) m, (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) ≤ (4 / 63) / z := by
  have hz1 : 1 ≤ z := by omega
  have hzR : (40 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hmR : (9 : ℝ) * z ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) < m := by linarith
  refine (last_le hz1 (by omega)).trans ?_
  have hA : (7 : ℝ) * z ≤ (m : ℝ) - 2 * z := by linarith
  have hden : (63 : ℝ) * z * z ≤ ((m : ℝ) - 2 * z) * m := by nlinarith
  have hdpos : (0 : ℝ) < ((m : ℝ) - 2 * z) * m := by nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ hdpos hz0]
  nlinarith

/-- **`Tsum ≤ 0.9030/z`** for `z ≥ 40`, `9z ≤ m ≤ 9z + 8`. -/
theorem Tsum_le {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) (hm2 : m ≤ 9 * z + 8) :
    Tsum m z ≤ (9030 / 10000) / z := by
  unfold Tsum
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hI : Finset.Ioo z m = Finset.Ioc z (m - 1) := by
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_Ioc]
    omega
  have hL : Finset.Ioo (m - 2 * z) m = Finset.Ioc (m - 2 * z) (m - 1) := by
    ext k
    simp only [Finset.mem_Ioo, Finset.mem_Ioc]
    omega
  have htop := Ttop hz hm1 hm2
  have hlast := Tlast hz hm1
  rw [hL] at hlast
  rw [hI]
  have s6 : (∑ k ∈ Finset.Ioc z (m - 2 * ((10 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)) +
      ∑ k ∈ Finset.Ioc (m - 2 * ((10 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) =
      ∑ k ∈ Finset.Ioc z (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) :=
    Finset.sum_Ioc_consecutive _ (by omega) (by omega)
  have s5 : (∑ k ∈ Finset.Ioc (m - 2 * ((10 * z + 3) / 4)) (m - 2 * ((9 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)) +
      ∑ k ∈ Finset.Ioc (m - 2 * ((9 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) =
      ∑ k ∈ Finset.Ioc (m - 2 * ((10 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) :=
    Finset.sum_Ioc_consecutive _ (by omega) (by omega)
  have s4 : (∑ k ∈ Finset.Ioc (m - 2 * ((9 * z + 3) / 4)) (m - 2 * ((8 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)) +
      ∑ k ∈ Finset.Ioc (m - 2 * ((8 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) =
      ∑ k ∈ Finset.Ioc (m - 2 * ((9 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) :=
    Finset.sum_Ioc_consecutive _ (by omega) (by omega)
  have s3 : (∑ k ∈ Finset.Ioc (m - 2 * ((8 * z + 3) / 4)) (m - 2 * ((7 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)) +
      ∑ k ∈ Finset.Ioc (m - 2 * ((7 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) =
      ∑ k ∈ Finset.Ioc (m - 2 * ((8 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) :=
    Finset.sum_Ioc_consecutive _ (by omega) (by omega)
  have s2 : (∑ k ∈ Finset.Ioc (m - 2 * ((7 * z + 3) / 4)) (m - 2 * ((6 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)) +
      ∑ k ∈ Finset.Ioc (m - 2 * ((6 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) =
      ∑ k ∈ Finset.Ioc (m - 2 * ((7 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) :=
    Finset.sum_Ioc_consecutive _ (by omega) (by omega)
  have s1 : (∑ k ∈ Finset.Ioc (m - 2 * ((6 * z + 3) / 4)) (m - 2 * ((5 * z + 3) / 4)), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)) +
      ∑ k ∈ Finset.Ioc (m - 2 * ((5 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) =
      ∑ k ∈ Finset.Ioc (m - 2 * ((6 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) :=
    Finset.sum_Ioc_consecutive _ (by omega) (by omega)
  have s0 : (∑ k ∈ Finset.Ioc (m - 2 * ((5 * z + 3) / 4)) (m - 2 * z), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2)) +
      ∑ k ∈ Finset.Ioc (m - 2 * z) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) =
      ∑ k ∈ Finset.Ioc (m - 2 * ((5 * z + 3) / 4)) (m - 1), (1 / (k : ℝ)) * wgt m k / gam1 z ((m - k) / 2) :=
    Finset.sum_Ioc_consecutive _ (by omega) (by omega)
  have b0 := Tblock0 hz hm1
  have b1 := Tblock1 hz hm1
  have b2 := Tblock2 hz hm1
  have b3 := Tblock3 hz hm1
  have b4 := Tblock4 hz hm1
  have b5 := Tblock5 hz hm1
  have hsum : (6482 / 10000 : ℝ) / z + (2350 / 100000) / z + (2493 / 100000) / z + (2781 / 100000) / z +
      (3199 / 100000) / z + (3764 / 100000) / z + (4539 / 100000) / z + (4 / 63) / z ≤ (9030 / 10000) / z := by
    rw [← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hz0.le
  linarith

/-! ### The prime powers of degree above `m` -/

theorem sum_Ico_telescope (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    ring

theorem sum_ratio_pow_le (z m : ℕ) :
    ∑ k ∈ Finset.Ioo z m, ((m - k : ℕ) : ℝ) / 2 ^ (m - k) ≤ 2 := by
  by_cases h : z < m
  · have hI : Finset.Ioo z m = Finset.Ico (z + 1) m := by
      ext k
      simp only [Finset.mem_Ioo, Finset.mem_Ico]
      omega
    rw [hI]
    have hterm : ∀ k ∈ Finset.Ico (z + 1) m, ((m - k : ℕ) : ℝ) / 2 ^ (m - k) =
        (((m - (k + 1) : ℕ) : ℝ) + 2) / 2 ^ (m - (k + 1)) - (((m - k : ℕ) : ℝ) + 2) / 2 ^ (m - k) := by
      intro k hk
      obtain ⟨_, hkm⟩ := Finset.mem_Ico.1 hk
      obtain ⟨j, hj⟩ : ∃ j, m - k = j + 1 := ⟨m - k - 1, by omega⟩
      have hj' : m - (k + 1) = j := by omega
      simp only [hj, hj']
      rw [pow_succ]
      push_cast
      field_simp
      ring
    have htel := sum_Ico_telescope (fun k : ℕ => (((m - k : ℕ) : ℝ) + 2) / 2 ^ (m - k))
      (by omega : z + 1 ≤ m)
    simp only [Nat.sub_self, Nat.cast_zero, zero_add, pow_zero, div_one] at htel
    rw [Finset.sum_congr rfl hterm, htel]
    have hpos : (0 : ℝ) ≤ (((m - (z + 1) : ℕ) : ℝ) + 2) / 2 ^ (m - (z + 1)) := by positivity
    linarith
  · rw [Finset.Ioo_eq_empty (by omega), Finset.sum_empty]
    norm_num

theorem Nst_term_le {z m k : ℕ} (hz : 1 ≤ z) (hm : 9 * z ≤ m) (hzk : z < k) (hkm : k < m) :
    (1 / (k : ℝ)) * wgt m k * ((2 * m / k - m / k : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (m - k) ≤
      (8 / (m : ℝ) ^ 2) * (((m - k : ℕ) : ℝ) / 2 ^ (m - k)) + (m : ℝ) / 2 ^ (z + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hkR : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
  have hp : (0 : ℝ) < (2 : ℝ) ^ (m - k) := by positivity
  have hw := wgt_pos hkm
  have hw1 := wgt_le_one m k
  have hcast : ((m - k : ℕ) : ℝ) = (m : ℝ) - k := by rw [Nat.cast_sub hkm.le]
  have hA0 : (0 : ℝ) ≤ (8 / (m : ℝ) ^ 2) * (((m - k : ℕ) : ℝ) / 2 ^ (m - k)) := by positivity
  have hB0 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ (z + 1) := by positivity
  push_cast
  by_cases h2 : m ≤ 2 * k
  · -- near `m`: at most two powers, and `1/k ≤ 2/m`
    have hc : 2 * m / k - m / k ≤ 4 :=
      (Nat.sub_le _ _).trans (Nat.div_le_of_le_mul (by omega))
    have hcR : ((2 * m / k - m / k : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hc
    have hc0 : (0 : ℝ) ≤ ((2 * m / k - m / k : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2R : (m : ℝ) ≤ 2 * k := by exact_mod_cast h2
    have e : (1 / (k : ℝ)) * wgt m k = ((m : ℝ) - k) / (k * m) := by
      unfold wgt
      field_simp
    have h1 : ((m : ℝ) - k) / (k * m) ≤ 2 * ((m : ℝ) - k) / (m : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hk0 hm0) (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hkR) hm0.le]
    have h3 : (1 / (k : ℝ)) * wgt m k * ((2 * m / k - m / k : ℕ) : ℝ) ≤
        2 * ((m : ℝ) - k) / (m : ℝ) ^ 2 * 4 := by
      rw [e]
      exact mul_le_mul h1 hcR hc0 (by positivity)
    have h4 : (1 / (k : ℝ)) * wgt m k * ((2 * m / k - m / k : ℕ) : ℝ) / (2 : ℝ) ^ (m - k) ≤
        2 * ((m : ℝ) - k) / (m : ℝ) ^ 2 * 4 / (2 : ℝ) ^ (m - k) :=
      div_le_div_of_nonneg_right h3 hp.le
    have e2 : 2 * ((m : ℝ) - k) / (m : ℝ) ^ 2 * 4 / (2 : ℝ) ^ (m - k) =
        (8 / (m : ℝ) ^ 2) * (((m - k : ℕ) : ℝ) / 2 ^ (m - k)) := by
      rw [hcast]
      ring
    linarith
  · -- far from `m`: the power of two is large
    have hc : 2 * m / k - m / k ≤ 2 * m := (Nat.sub_le _ _).trans (Nat.div_le_self _ _)
    have hcR : ((2 * m / k - m / k : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast hc
    have hc0 : (0 : ℝ) ≤ ((2 * m / k - m / k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hik : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk0]
      exact_mod_cast (by omega : 1 ≤ k)
    have hc1 : (1 / (k : ℝ)) * wgt m k ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      nlinarith
    have hexp : z + 2 ≤ m - k := by omega
    have hpow : (2 : ℝ) ^ (z + 2) ≤ (2 : ℝ) ^ (m - k) := pow_le_pow_right₀ (by norm_num) hexp
    have hpz : (0 : ℝ) < (2 : ℝ) ^ (z + 2) := by positivity
    have h3 : (1 / (k : ℝ)) * wgt m k * ((2 * m / k - m / k : ℕ) : ℝ) ≤ 1 * (2 * m) :=
      mul_le_mul hc1 hcR hc0 (by norm_num)
    have h4 : (1 / (k : ℝ)) * wgt m k * ((2 * m / k - m / k : ℕ) : ℝ) / (2 : ℝ) ^ (m - k) ≤
        1 * (2 * m) / (2 : ℝ) ^ (z + 2) :=
      (div_le_div_of_nonneg_right h3 hp.le).trans
        (div_le_div_of_nonneg_left (by positivity) hpz hpow)
    have e2 : 1 * (2 * (m : ℝ)) / (2 : ℝ) ^ (z + 2) = (m : ℝ) / 2 ^ (z + 1) := by
      rw [pow_succ]
      field_simp
    linarith

/-- **The prime powers of degree above `m`.** -/
theorem Nst_le {z m : ℕ} (hz : 1 ≤ z) (hm : 9 * z ≤ m) :
    Nst 2 m z ≤ 8 / (m : ℝ) ^ 2 + (m : ℝ) ^ 2 / 2 ^ (z + 2) := by
  unfold Nst
  have hB0 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ (z + 1) := by positivity
  have hcard : ((m - z - 1 : ℕ) : ℝ) ≤ m := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
  have h1 : ∑ k ∈ Finset.Ioo z m,
      (1 / (k : ℝ)) * wgt m k * ((2 * m / k - m / k : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (m - k) ≤
        (8 / (m : ℝ) ^ 2) * 2 + (m : ℝ) * ((m : ℝ) / 2 ^ (z + 1)) := by
    calc ∑ k ∈ Finset.Ioo z m,
          (1 / (k : ℝ)) * wgt m k * ((2 * m / k - m / k : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (m - k)
        ≤ ∑ k ∈ Finset.Ioo z m,
            ((8 / (m : ℝ) ^ 2) * (((m - k : ℕ) : ℝ) / 2 ^ (m - k)) + (m : ℝ) / 2 ^ (z + 1)) :=
          Finset.sum_le_sum fun k hk =>
            Nst_term_le hz hm (Finset.mem_Ioo.1 hk).1 (Finset.mem_Ioo.1 hk).2
      _ = (8 / (m : ℝ) ^ 2) * (∑ k ∈ Finset.Ioo z m, ((m - k : ℕ) : ℝ) / 2 ^ (m - k)) +
            ((m - z - 1 : ℕ) : ℝ) * ((m : ℝ) / 2 ^ (z + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
      _ ≤ _ := by
          have ha := mul_le_mul_of_nonneg_left (sum_ratio_pow_le z m)
            (by positivity : (0 : ℝ) ≤ 8 / (m : ℝ) ^ 2)
          have hb := mul_le_mul_of_nonneg_right hcard hB0
          linarith
  have e : (1 / 2 : ℝ) * ((8 / (m : ℝ) ^ 2) * 2 + (m : ℝ) * ((m : ℝ) / 2 ^ (z + 1))) =
      8 / (m : ℝ) ^ 2 + (m : ℝ) ^ 2 / 2 ^ (z + 2) := by
    rw [pow_succ 2 (z + 1)]
    field_simp
  rw [← e]
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

/-! ### Together -/

theorem pow_two_ge_cube : ∀ z : ℕ, 40 ≤ z → 10 ^ 5 * z ^ 3 ≤ 2 ^ z := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have a : 40 * k ^ 2 ≤ k ^ 3 := by
      calc 40 * k ^ 2 ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk
        _ = k ^ 3 := by ring
    have b : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    have e : (k + 1) ^ 3 = k ^ 3 + 3 * k ^ 2 + 3 * k + 1 := by ring
    have h1 : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
      rw [e]
      linarith
    calc 10 ^ 5 * (k + 1) ^ 3 ≤ 10 ^ 5 * (2 * k ^ 3) := Nat.mul_le_mul_left _ h1
      _ = 2 * (10 ^ 5 * k ^ 3) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (k + 1) := by ring

/-- **The chain's expression is at least `0.07/z` for `z ≥ 40`, `9z ≤ m ≤ 9z + 8`.** -/
theorem large_expr_ge {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) (hm2 : m ≤ 9 * z + 8) :
    (7 / 100 : ℝ) / z ≤
      Real.exp (-(Hs z + epsM 2 z)) * (1 - Rsum 2 z (ThL z)) - K1 2 m z (gam1 z) - Nst 2 m z := by
  have hzR : (40 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hmR : (9 : ℝ) * z ≤ m := by exact_mod_cast hm1
  have hmR2 : (m : ℝ) ≤ 9 * z + 8 := by exact_mod_cast hm2
  have hm0 : (0 : ℝ) < m := by linarith
  have hV := V_ge hz
  have hR := Rsum_le hz
  have hK := K1_le_Tsum z m
  have hT := Tsum_le hz hm1 hm2
  have hN := Nst_le (z := z) (m := m) (by omega) hm1
  -- the small terms
  have hpow := pow_two_ge_cube z hz
  have hpowR : (10 : ℝ) ^ 5 * (z : ℝ) ^ 3 ≤ 2 ^ z := by exact_mod_cast hpow
  have hp : (0 : ℝ) < (2 : ℝ) ^ z := by positivity
  have htiny : (m : ℝ) ^ 2 / 2 ^ z ≤ (1 / 1000) / z := by
    rw [div_le_div_iff₀ hp hz0]
    have hm10 : (m : ℝ) ≤ 10 * z := by linarith
    have hsq : (m : ℝ) ^ 2 ≤ (10 * z) ^ 2 := pow_le_pow_left₀ hm0.le hm10 2
    nlinarith [mul_nonneg hz0.le (sq_nonneg (z : ℝ))]
  have hN2 : (m : ℝ) ^ 2 / 2 ^ (z + 2) = (1 / 4) * ((m : ℝ) ^ 2 / 2 ^ z) := by
    rw [pow_add]
    field_simp
    ring
  have hN1 : 8 / (m : ℝ) ^ 2 ≤ (8 / 3240) / z := by
    rw [div_le_div_iff₀ (by positivity) hz0]
    nlinarith [mul_nonneg hz0.le (sub_nonneg.2 hzR), mul_nonneg hm0.le (sub_nonneg.2 hmR),
      mul_nonneg hz0.le (sub_nonneg.2 hmR)]
  -- the main term
  have h1 : (5544 / 10000 : ℝ) / z * (1 - 524 / 10000) ≤
      Real.exp (-(Hs z + epsM 2 z)) * (1 - Rsum 2 z (ThL z)) :=
    mul_le_mul hV (by linarith) (by norm_num) (Real.exp_pos _).le
  have e1 : (5544 / 10000 : ℝ) / z * (1 - 524 / 10000) = (5544 / 10000 * (1 - 524 / 10000)) / z := by ring
  have hfin : (9030 / 10000 : ℝ) / z / 2 + (8 / 3240) / z + (3 / 4) * ((1 / 1000) / z) + (7 / 100) / z ≤
      (5544 / 10000 * (1 - 524 / 10000)) / z := by
    have e2 : (9030 / 10000 : ℝ) / z / 2 + (8 / 3240) / z + (3 / 4) * ((1 / 1000) / z) + (7 / 100) / z =
        (9030 / 10000 / 2 + 8 / 3240 + 3 / 4 * (1 / 1000) + 7 / 100) / z := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right (by norm_num) hz0.le
  rw [e1] at h1
  rw [hN2] at hN
  linarith

/-- **The chain's expression is positive for `z ≥ 40`, `9z ≤ m ≤ 9z + 8`.** -/
theorem large_expr_pos {z m : ℕ} (hz : 40 ≤ z) (hm1 : 9 * z ≤ m) (hm2 : m ≤ 9 * z + 8) :
    0 < Real.exp (-(Hs z + epsM 2 z)) * (1 - Rsum 2 z (ThL z)) - K1 2 m z (gam1 z) - Nst 2 m z := by
  have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  exact lt_of_lt_of_le (by positivity) (large_expr_ge hz hm1 hm2)

variable {F : Type*} [Field F] [Fintype F]

open Polynomial in
/-- **Every `m ≥ 360`, every field, the count**: with `z = ⌊m/9⌋` the quantity of `ThreeFactorsPositivity` is at
least `q ^ m / (7 m)` (it is at least `0.07 q ^ m / z`). -/
theorem largeM_ge {m : ℕ} (hm : 360 ≤ m) :
    ∃ z, z < m ∧
      (Fintype.card F : ℝ) ^ m ≤ 7 * (m : ℝ) *
        ((Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
          (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
            wgt m P.natDegree * powBound m (2 * m) (primeList z) P i) := by
  refine ⟨m / 9, by omega, ?_⟩
  have hz : 40 ≤ m / 9 := by omega
  have hm1 : 9 * (m / 9) ≤ m := Nat.mul_div_le m 9
  have hm2 : m ≤ 9 * (m / 9) + 8 := by omega
  have hexpr := large_expr_ge hz hm1 hm2
  have hz0 : (0 : ℝ) < ((m / 9 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m / 9)
  have hge := chain_ge (F := F) (Q := 2) le_rfl (Fintype.one_lt_card (α := F)) (by omega : m / 9 < m) vRoot
    (ThL (m / 9)) (fun k hk => by
      obtain ⟨hk1, hkz⟩ := Finset.mem_Icc.1 hk
      exact ⟨one_le_vRoot k, ThL_lt_one hk1 hkz, rankin_root hk1 (nk_mul_le hk1 hkz hm1)⟩)
    (lt_of_lt_of_le (by positivity) hexpr)
  have hqm := card_pow_pos (F := F) m
  have hmR : (9 : ℝ) * ((m / 9 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm1
  have hm0 : (0 : ℝ) ≤ 7 * (m : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ 7 * (m : ℝ) * ((7 / 100 : ℝ) / ((m / 9 : ℕ) : ℝ)) := by
    have e : 7 * (m : ℝ) * ((7 / 100 : ℝ) / ((m / 9 : ℕ) : ℝ)) = (49 / 100 * (m : ℝ)) / ((m / 9 : ℕ) : ℝ) := by
      ring
    rw [e, le_div_iff₀ hz0]
    linarith
  calc (Fintype.card F : ℝ) ^ m = (Fintype.card F : ℝ) ^ m * 1 := (mul_one _).symm
    _ ≤ (Fintype.card F : ℝ) ^ m * (7 * (m : ℝ) * ((7 / 100 : ℝ) / ((m / 9 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hqm.le
    _ = 7 * (m : ℝ) * ((Fintype.card F : ℝ) ^ m * ((7 / 100 : ℝ) / ((m / 9 : ℕ) : ℝ))) := by ring
    _ ≤ 7 * (m : ℝ) * ((Fintype.card F : ℝ) ^ m *
          (Real.exp (-(Hs (m / 9) + epsM 2 (m / 9))) * (1 - Rsum 2 (m / 9) (ThL (m / 9))) -
            K1 2 m (m / 9) (gam1 (m / 9)) - Nst 2 m (m / 9))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpr hqm.le) hm0
    _ ≤ _ := mul_le_mul_of_nonneg_left hge hm0

open Polynomial in
/-- **Every `m ≥ 360`, every field**: the quantity of `ThreeFactorsPositivity` is positive with
`z = ⌊m/9⌋`. -/
theorem largeM_pos {m : ℕ} (hm : 360 ≤ m) :
    ∃ z, z < m ∧
      0 < (Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
        (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
          wgt m P.natDegree * powBound m (2 * m) (primeList z) P i := by
  obtain ⟨z, hz, hge⟩ := largeM_ge (F := F) hm
  refine ⟨z, hz, ?_⟩
  have hqm := card_pow_pos (F := F) m
  have hm0 : (0 : ℝ) < 7 * (m : ℝ) := by
    have : 0 < m := by omega
    positivity
  by_contra hc
  have := mul_nonpos_of_nonneg_of_nonpos hm0.le (not_lt.1 hc)
  linarith

end

/-! The axioms used: the standard three only. -/
#print axioms largeM_pos
#print axioms largeM_ge

end LegendrePoly
