import LegendrePoly.Common.Mertens
import LegendrePoly.Common.FactorsCount

/-!
# The chain: the quantity of `ThreeFactorsPositivity` from below, in terms of `q`, `m`, `z` only

Claim C-067 (`three_factors/CLAIMS.md`). A step of the proof of `ThreeFactorsPositivity`
(`Targets.lean`).

The quantity is `q ^ m - buchSum - (1/2) ∑_P ∑_i wgt · powBound`.

* **The primes of degree between `z` and `m`** (`mid_le`): grouped by degree, with `k π(k) ≤ q ^ k`, and any lower
  bound `g` of Selberg's sum: at most `q ^ m (K1 Q m z g + Nst Q m z)` for every `Q ≤ q`.
* **Buchstab's sum** (`buchSum_le_Vq`): by `buchSum_primeList_le`, with Rankin's product bounded by an exponential, the
  differences `V(k-1) - V(k) ≤ V(k-1)/k` and `V(k-1) ≤ V(z) exp(Dk)`:
  `q ^ m - buchSum ≥ q ^ m V(z) (1 - ∑_{k ≤ z} (1/k) exp(Dk Q k z) Θ_k / (1 - Θ_k))`.
* **Together** (`chain_pos`), with `V(z) ≥ exp(-(H_z + epsM Q z))` (`exp_le_Vq`) and `g = gam1 z` (`gam1_le_G`).
-/

namespace LegendrePoly

open Polynomial Finset

open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ### The primes of degree between `z` and `m` -/

/-- A sum over the primes of degree strictly between `z` and `m` of a function of the degree. -/
theorem sum_midPrimes (z m : ℕ) (f : ℕ → ℝ) :
    ∑ P ∈ midPrimes (F := F) z m, f P.natDegree = ∑ k ∈ Finset.Ioo z m, (primeCount F k : ℝ) * f k := by
  have hmaps : ∀ P ∈ midPrimes (F := F) z m, P.natDegree ∈ Finset.Ioo z m := fun P hP => by
    have := mem_midPrimes.1 hP
    exact Finset.mem_Ioo.2 ⟨this.2.2.1, this.2.2.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ioo.1 hk
  have hfib : (midPrimes (F := F) z m).filter (fun P => P.natDegree = k) = irr k := by
    ext P
    simp only [Finset.mem_filter, mem_midPrimes, mem_irr]
    constructor
    · rintro ⟨⟨h1, h2, _, _⟩, h4⟩
      exact ⟨h1, h4, h2⟩
    · rintro ⟨h1, h4, h2⟩
      exact ⟨⟨h1, h2, by omega, by omega⟩, h4⟩
  have hterm : ∀ P ∈ irr (F := F) k, f P.natDegree = f k := fun P hP => by rw [(mem_irr.1 hP).2.1]
  rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rfl

/-- `powBound` for the list of all the primes of degree at most `z`, as a function of the degree of `P`. -/
def pbDeg (F : Type*) [Field F] [Fintype F] (m z k i : ℕ) : ℝ :=
  if i * k ≤ m then
    (Fintype.card F : ℝ) ^ (m - i * k) /
      SelbergExact.G (irrLE (F := F) z) nm (fun P => P.natDegree) ((m - i * k) / 2)
  else if i * k ≤ 2 * m then 1 else 0

theorem powBound_primeList (m z : ℕ) (P : F[X]) (i : ℕ) :
    powBound m (2 * m) (primeList z) P i = pbDeg F m z P.natDegree i := by
  unfold powBound pbDeg
  rw [toFinset_primeList]

/-- Selberg's part of the penalty, per unit of `q ^ m`: `g` is a lower bound of Selberg's sum. -/
def K1 (Q m z : ℕ) (g : ℕ → ℝ) : ℝ :=
  (1 / 2) * ∑ k ∈ Finset.Ioo z m, (1 / (k : ℝ)) * wgt m k *
    ∑ i ∈ Finset.Icc 1 (m / k), ((Q : ℝ) ^ ((i - 1) * k))⁻¹ / g ((m - i * k) / 2)

/-- The part of the penalty from the prime powers of degree above `m`, per unit of `q ^ m`. -/
def Nst (Q m z : ℕ) : ℝ :=
  (1 / 2) * ∑ k ∈ Finset.Ioo z m,
    (1 / (k : ℝ)) * wgt m k * ((2 * m / k - m / k : ℕ) : ℝ) / (Q : ℝ) ^ (m - k)

/-- **The penalty from above** (the second and third terms of the chain). -/
theorem mid_le {Q m z : ℕ} (hQ1 : 1 ≤ Q) (hQ : Q ≤ Fintype.card F) (g : ℕ → ℝ)
    (hg : ∀ ξ, 0 < g ξ ∧ g ξ ≤ SelbergExact.G (irrLE (F := F) z) nm (fun P => P.natDegree) ξ) :
    (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
        wgt m P.natDegree * powBound m (2 * m) (primeList z) P i ≤
      (Fintype.card F : ℝ) ^ m * (K1 Q m z g + Nst Q m z) := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hQq : (Q : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have h1 : ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
        wgt m P.natDegree * powBound m (2 * m) (primeList z) P i =
      ∑ k ∈ Finset.Ioo z m, (primeCount F k : ℝ) *
        ∑ i ∈ Finset.Icc 1 (2 * m), wgt m k * pbDeg F m z k i := by
    rw [← sum_midPrimes z m (fun k => ∑ i ∈ Finset.Icc 1 (2 * m), wgt m k * pbDeg F m z k i)]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun i _ => ?_
    rw [powBound_primeList]
  have key : ∀ k ∈ Finset.Ioo z m,
      (primeCount F k : ℝ) * ∑ i ∈ Finset.Icc 1 (2 * m), wgt m k * pbDeg F m z k i ≤
        (Fintype.card F : ℝ) ^ m *
          ((1 / (k : ℝ)) * wgt m k *
              ∑ i ∈ Finset.Icc 1 (m / k), ((Q : ℝ) ^ ((i - 1) * k))⁻¹ / g ((m - i * k) / 2) +
            (1 / (k : ℝ)) * wgt m k * ((2 * m / k - m / k : ℕ) : ℝ) / (Q : ℝ) ^ (m - k)) := by
    intro k hk
    obtain ⟨hzk, hkm⟩ := Finset.mem_Ioo.1 hk
    have hk1 : 1 ≤ k := by omega
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hw : 0 < wgt m k := wgt_pos hkm
    have hπ0 : (0 : ℝ) ≤ primeCount F k := Nat.cast_nonneg _
    have hπ : (primeCount F k : ℝ) * k ≤ (Fintype.card F : ℝ) ^ k := by
      have h2 : ((k * primeCount F k : ℕ) : ℝ) ≤ ((Fintype.card F ^ k : ℕ) : ℝ) := by
        exact_mod_cast mul_primeCount_le (F := F) k hk1
      push_cast at h2
      linarith
    have hπ' : (primeCount F k : ℝ) ≤ (Fintype.card F : ℝ) ^ k / k := by
      rw [le_div_iff₀ hk0]
      exact hπ
    -- the sum over the exponents
    have hsum : ∑ i ∈ Finset.Icc 1 (2 * m), pbDeg F m z k i ≤
        ∑ i ∈ Finset.Icc 1 (m / k), (Fintype.card F : ℝ) ^ (m - i * k) / g ((m - i * k) / 2) +
          ((2 * m / k - m / k : ℕ) : ℝ) := by
      have hpt : ∀ i ∈ Finset.Icc 1 (2 * m), pbDeg F m z k i ≤
          (if i * k ≤ m then (Fintype.card F : ℝ) ^ (m - i * k) / g ((m - i * k) / 2) else 0) +
            (if m < i * k ∧ i * k ≤ 2 * m then (1 : ℝ) else 0) := by
        intro i _
        unfold pbDeg
        by_cases h1 : i * k ≤ m
        · have hG := hg ((m - i * k) / 2)
          have hneg : ¬(m < i * k ∧ i * k ≤ 2 * m) := fun h => by omega
          rw [SelbergExact.ite_pos' h1, SelbergExact.ite_pos' h1, SelbergExact.ite_neg' hneg, add_zero]
          exact div_le_div_of_nonneg_left (by positivity) hG.1 hG.2
        · by_cases h2 : i * k ≤ 2 * m
          · have hpos : m < i * k ∧ i * k ≤ 2 * m := ⟨by omega, h2⟩
            rw [SelbergExact.ite_neg' h1, SelbergExact.ite_pos' h2, SelbergExact.ite_neg' h1,
              SelbergExact.ite_pos' hpos, zero_add]
          · have hneg : ¬(m < i * k ∧ i * k ≤ 2 * m) := fun h => h2 h.2
            rw [SelbergExact.ite_neg' h1, SelbergExact.ite_neg' h2, SelbergExact.ite_neg' h1,
              SelbergExact.ite_neg' hneg, add_zero]
      have hf1 : (Finset.Icc 1 (2 * m)).filter (fun i => i * k ≤ m) = Finset.Icc 1 (m / k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_div_iff_mul_le hk1]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          have : i ≤ i * k := Nat.le_mul_of_pos_right i hk1
          exact ⟨⟨h1, by omega⟩, h2⟩
      have hf2 : (Finset.Icc 1 (2 * m)).filter (fun i => m < i * k ∧ i * k ≤ 2 * m) =
          Finset.Ioc (m / k) (2 * m / k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.le_div_iff_mul_le hk1,
          Nat.div_lt_iff_lt_mul hk1]
        constructor
        · rintro ⟨_, h2, h3⟩
          exact ⟨h2, h3⟩
        · rintro ⟨h2, h3⟩
          have h4 : i ≤ i * k := Nat.le_mul_of_pos_right i hk1
          have h5 : 1 ≤ i := by
            rcases Nat.eq_zero_or_pos i with h0 | h0
            · rw [h0, zero_mul] at h2
              omega
            · exact h0
          exact ⟨⟨h5, by omega⟩, h2, h3⟩
      calc ∑ i ∈ Finset.Icc 1 (2 * m), pbDeg F m z k i
          ≤ ∑ i ∈ Finset.Icc 1 (2 * m),
              ((if i * k ≤ m then (Fintype.card F : ℝ) ^ (m - i * k) / g ((m - i * k) / 2) else 0) +
                (if m < i * k ∧ i * k ≤ 2 * m then (1 : ℝ) else 0)) := Finset.sum_le_sum hpt
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hf1, hf2,
              Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    -- one exponent
    have hterm : ∀ i ∈ Finset.Icc 1 (m / k),
        (primeCount F k : ℝ) * ((Fintype.card F : ℝ) ^ (m - i * k) / g ((m - i * k) / 2)) ≤
          (Fintype.card F : ℝ) ^ m * ((1 / (k : ℝ)) * (((Q : ℝ) ^ ((i - 1) * k))⁻¹ / g ((m - i * k) / 2))) := by
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
      have hik : i * k ≤ m := (Nat.le_div_iff_mul_le hk1).1 hi2
      have hg0 := (hg ((m - i * k) / 2)).1
      have hi' : (i - 1) * k + k = i * k := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hi1]
      have hexp : m = k + (m - i * k) + (i - 1) * k := by omega
      have hqm : (Fintype.card F : ℝ) ^ m =
          (Fintype.card F : ℝ) ^ k * (Fintype.card F : ℝ) ^ (m - i * k) *
            (Fintype.card F : ℝ) ^ ((i - 1) * k) := by
        rw [← pow_add, ← pow_add, ← hexp]
      have hQpow : (Q : ℝ) ^ ((i - 1) * k) ≤ (Fintype.card F : ℝ) ^ ((i - 1) * k) :=
        pow_le_pow_left₀ hQ0.le hQq _
      have hQpos : (0 : ℝ) < (Q : ℝ) ^ ((i - 1) * k) := by positivity
      have hinv : ((Fintype.card F : ℝ) ^ ((i - 1) * k))⁻¹ ≤ ((Q : ℝ) ^ ((i - 1) * k))⁻¹ :=
        inv_anti₀ hQpos hQpow
      have ha : (0 : ℝ) < (Fintype.card F : ℝ) ^ (m - i * k) := by positivity
      have hb : (0 : ℝ) < (Fintype.card F : ℝ) ^ ((i - 1) * k) := by positivity
      have hck : (0 : ℝ) < (Fintype.card F : ℝ) ^ k := by positivity
      calc (primeCount F k : ℝ) * ((Fintype.card F : ℝ) ^ (m - i * k) / g ((m - i * k) / 2))
          ≤ (Fintype.card F : ℝ) ^ k / k * ((Fintype.card F : ℝ) ^ (m - i * k) / g ((m - i * k) / 2)) :=
            mul_le_mul_of_nonneg_right hπ' (div_nonneg ha.le hg0.le)
        _ = (Fintype.card F : ℝ) ^ m *
              ((1 / (k : ℝ)) * (((Fintype.card F : ℝ) ^ ((i - 1) * k))⁻¹ / g ((m - i * k) / 2))) := by
            rw [hqm]
            field_simp
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right hinv hg0.le
    -- the prime powers above `m`
    have hN : (primeCount F k : ℝ) ≤ (Fintype.card F : ℝ) ^ m * ((1 / (k : ℝ)) / (Q : ℝ) ^ (m - k)) := by
      have hqm : (Fintype.card F : ℝ) ^ m = (Fintype.card F : ℝ) ^ k * (Fintype.card F : ℝ) ^ (m - k) := by
        rw [← pow_add]
        congr 1
        omega
      have hQpow : (Q : ℝ) ^ (m - k) ≤ (Fintype.card F : ℝ) ^ (m - k) := pow_le_pow_left₀ hQ0.le hQq _
      have hQpos : (0 : ℝ) < (Q : ℝ) ^ (m - k) := by positivity
      have hb : (0 : ℝ) < (Fintype.card F : ℝ) ^ (m - k) := by positivity
      calc (primeCount F k : ℝ) ≤ (Fintype.card F : ℝ) ^ k / k := hπ'
        _ = (Fintype.card F : ℝ) ^ m * ((1 / (k : ℝ)) / (Fintype.card F : ℝ) ^ (m - k)) := by
            rw [hqm]
            field_simp
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) hQpos hQpow
    have hc0 : (0 : ℝ) ≤ ((2 * m / k - m / k : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (primeCount F k : ℝ) * ∑ i ∈ Finset.Icc 1 (2 * m), wgt m k * pbDeg F m z k i
        = wgt m k * ((primeCount F k : ℝ) * ∑ i ∈ Finset.Icc 1 (2 * m), pbDeg F m z k i) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ wgt m k * ((primeCount F k : ℝ) *
            (∑ i ∈ Finset.Icc 1 (m / k), (Fintype.card F : ℝ) ^ (m - i * k) / g ((m - i * k) / 2) +
              ((2 * m / k - m / k : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hπ0) hw.le
      _ = wgt m k * (∑ i ∈ Finset.Icc 1 (m / k),
              (primeCount F k : ℝ) * ((Fintype.card F : ℝ) ^ (m - i * k) / g ((m - i * k) / 2)) +
            (primeCount F k : ℝ) * ((2 * m / k - m / k : ℕ) : ℝ)) := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ wgt m k * (∑ i ∈ Finset.Icc 1 (m / k),
              (Fintype.card F : ℝ) ^ m *
                ((1 / (k : ℝ)) * (((Q : ℝ) ^ ((i - 1) * k))⁻¹ / g ((m - i * k) / 2))) +
            (Fintype.card F : ℝ) ^ m * ((1 / (k : ℝ)) / (Q : ℝ) ^ (m - k)) *
              ((2 * m / k - m / k : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum hterm) ?_) hw.le
          exact mul_le_mul_of_nonneg_right hN hc0
      _ = _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          ring
  rw [h1]
  calc (1 / 2) * ∑ k ∈ Finset.Ioo z m, (primeCount F k : ℝ) *
        ∑ i ∈ Finset.Icc 1 (2 * m), wgt m k * pbDeg F m z k i
      ≤ (1 / 2) * ∑ k ∈ Finset.Ioo z m, (Fintype.card F : ℝ) ^ m *
          ((1 / (k : ℝ)) * wgt m k *
              ∑ i ∈ Finset.Icc 1 (m / k), ((Q : ℝ) ^ ((i - 1) * k))⁻¹ / g ((m - i * k) / 2) +
            (1 / (k : ℝ)) * wgt m k * ((2 * m / k - m / k : ℕ) : ℝ) / (Q : ℝ) ^ (m - k)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum key) (by norm_num)
    _ = _ := by
        unfold K1 Nst
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        ring

/-! ### Buchstab's sum -/

theorem primeCount_mul_le {j : ℕ} (hj : 1 ≤ j) :
    (primeCount F j : ℝ) * j ≤ (Fintype.card F : ℝ) ^ j := by
  have h2 : ((j * primeCount F j : ℕ) : ℝ) ≤ ((Fintype.card F ^ j : ℕ) : ℝ) := by
    exact_mod_cast mul_primeCount_le (F := F) j hj
  push_cast at h2
  linarith

theorem card_pow_pos (j : ℕ) : (0 : ℝ) < (Fintype.card F : ℝ) ^ j := by
  have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  positivity

/-- Rankin's product is at most the exponential of a sum over the degrees. -/
theorem rankin_prod_le (k : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    ∏ P ∈ irrLE (F := F) k, (1 + (v ^ P.natDegree - 1) / nm P) ≤
      Real.exp (∑ j ∈ Finset.Icc 1 k, (v ^ j - 1) / j) := by
  have h1 : ∏ P ∈ irrLE (F := F) k, (1 + (v ^ P.natDegree - 1) / nm P) ≤
      ∏ P ∈ irrLE (F := F) k, Real.exp ((v ^ P.natDegree - 1) / nm P) := by
    refine Finset.prod_le_prod₀ (fun P _ => ?_) (fun P _ => ?_)
    · have h0 : 0 ≤ (v ^ P.natDegree - 1) / nm P :=
        div_nonneg (by linarith [one_le_pow₀ hv (n := P.natDegree)]) (nm_pos P).le
      linarith
    · linarith [Real.add_one_le_exp ((v ^ P.natDegree - 1) / nm P)]
  refine h1.trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  have hmaps : ∀ P ∈ irrLE (F := F) k, P.natDegree ∈ Finset.Icc 1 k := fun P hP => by
    have := mem_irrLE.1 hP
    exact Finset.mem_Icc.2 ⟨this.2.2.natDegree_pos, this.2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.1 hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hfib : (irrLE (F := F) k).filter (fun P => P.natDegree = j) = irr j := by
    ext P
    simp only [Finset.mem_filter, mem_irrLE, mem_irr]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩
      exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h4, h3⟩
      exact ⟨⟨h1, by omega, h3⟩, h4⟩
  have hterm : ∀ P ∈ irr (F := F) j,
      (v ^ P.natDegree - 1) / nm P = (v ^ j - 1) / (Fintype.card F : ℝ) ^ j := by
    intro P hP
    unfold nm
    rw [(mem_irr.1 hP).2.1]
  rw [hfib, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hq0 := card_pow_pos (F := F) j
  have hπ := primeCount_mul_le (F := F) hj1
  have hvj : 0 ≤ v ^ j - 1 := by linarith [one_le_pow₀ hv (n := j)]
  have hfrac : (primeCount F j : ℝ) / (Fintype.card F : ℝ) ^ j ≤ 1 / j := by
    rw [div_le_div_iff₀ hq0 hj0]
    linarith
  calc ((irr (F := F) j).card : ℝ) * ((v ^ j - 1) / (Fintype.card F : ℝ) ^ j)
      = (v ^ j - 1) * ((primeCount F j : ℝ) / (Fintype.card F : ℝ) ^ j) := by
        unfold primeCount
        ring
    _ ≤ (v ^ j - 1) * (1 / j) := mul_le_mul_of_nonneg_left hfrac hvj
    _ = (v ^ j - 1) / j := by ring

theorem irrLE_succ (k : ℕ) : irrLE (F := F) (k + 1) = irrLE k ∪ irr (k + 1) := by
  ext P
  simp only [Finset.mem_union, mem_irrLE, mem_irr]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases Nat.lt_or_ge P.natDegree (k + 1) with h | h
    · exact Or.inl ⟨h1, by omega, h3⟩
    · exact Or.inr ⟨h1, by omega, h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨h1, by omega, h3⟩
    · exact ⟨h1, by omega, h3⟩

theorem disjoint_irrLE_irr (k : ℕ) : Disjoint (irrLE (F := F) k) (irr (k + 1)) := by
  rw [Finset.disjoint_left]
  intro P h1 h2
  have := (mem_irrLE.1 h1).2.1
  have := (mem_irr.1 h2).2.1
  omega

theorem Vq_zero : Vq F 0 = 1 := by
  unfold Vq SelbergExact.VV
  refine Finset.prod_eq_one fun P hP => ?_
  have h := mem_irrLE.1 hP
  have := h.2.2.natDegree_pos
  omega

theorem Vq_succ (k : ℕ) :
    Vq F (k + 1) = Vq F k * (1 - ((Fintype.card F : ℝ) ^ (k + 1))⁻¹) ^ primeCount F (k + 1) := by
  unfold Vq SelbergExact.VV
  rw [irrLE_succ, Finset.prod_union (disjoint_irrLE_irr k)]
  congr 1
  have hterm : ∀ P ∈ irr (F := F) (k + 1),
      (1 - (nm P)⁻¹) = 1 - ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ := by
    intro P hP
    unfold nm
    rw [(mem_irr.1 hP).2.1]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]
  rfl

theorem two_le_card_pow {j : ℕ} (hj : 1 ≤ j) : (2 : ℝ) ≤ (Fintype.card F : ℝ) ^ j := by
  have hq1 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  calc (2 : ℝ) ≤ Fintype.card F := hq1
    _ = (Fintype.card F : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ (Fintype.card F : ℝ) ^ j := pow_le_pow_right₀ (by linarith) hj

/-- The drop of the product at degree `k + 1` is at most `V(k)/(k + 1)`. -/
theorem Vq_sub_le (k : ℕ) : Vq F k - Vq F (k + 1) ≤ Vq F k / ((k + 1 : ℕ) : ℝ) := by
  have hV := Vq_pos (F := F) k
  rw [Vq_succ]
  have hq2 := two_le_card_pow (F := F) (j := k + 1) (by omega)
  have hq0 := card_pow_pos (F := F) (k + 1)
  have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hx0 : 0 ≤ ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ := (inv_pos.2 hq0).le
  have hx1 : ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hbern := one_add_mul_le_pow (a := -((Fintype.card F : ℝ) ^ (k + 1))⁻¹) (by linarith)
    (primeCount F (k + 1))
  have hπ := primeCount_mul_le (F := F) (j := k + 1) (by omega)
  have hπx : (primeCount F (k + 1) : ℝ) * ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hq0 hk0]
    linarith
  have e : (1 : ℝ) + -((Fintype.card F : ℝ) ^ (k + 1))⁻¹ = 1 - ((Fintype.card F : ℝ) ^ (k + 1))⁻¹ := by ring
  rw [e] at hbern
  have h1 : 1 - (1 - ((Fintype.card F : ℝ) ^ (k + 1))⁻¹) ^ primeCount F (k + 1) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
    linarith
  calc Vq F k - Vq F k * (1 - ((Fintype.card F : ℝ) ^ (k + 1))⁻¹) ^ primeCount F (k + 1)
      = Vq F k * (1 - (1 - ((Fintype.card F : ℝ) ^ (k + 1))⁻¹) ^ primeCount F (k + 1)) := by ring
    _ ≤ Vq F k * (1 / ((k + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1 hV.le
    _ = Vq F k / ((k + 1 : ℕ) : ℝ) := by ring

/-- The exponent in the bound of `V(k - 1)/V(z)`. -/
def Dk (Q k z : ℕ) : ℝ := ∑ d ∈ Finset.Icc k z, (1 / (d : ℝ)) * (1 + 1 / ((Q : ℝ) ^ d - 1))

theorem Vq_le_succ_mul_exp {Q : ℕ} (hQ2 : 2 ≤ Q) (hQ : Q ≤ Fintype.card F) (j : ℕ) :
    Vq F j ≤ Vq F (j + 1) *
      Real.exp ((1 / ((j + 1 : ℕ) : ℝ)) * (1 + 1 / ((Q : ℝ) ^ (j + 1) - 1))) := by
  rw [Vq_succ]
  have hV := Vq_pos (F := F) j
  have hq0 := card_pow_pos (F := F) (j + 1)
  have hk0 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hQr : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hQd : (2 : ℝ) ≤ (Q : ℝ) ^ (j + 1) := by
    calc (2 : ℝ) ≤ (Q : ℝ) := hQr
      _ = (Q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (Q : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hQq : (Q : ℝ) ^ (j + 1) ≤ (Fintype.card F : ℝ) ^ (j + 1) :=
    pow_le_pow_left₀ (by linarith) (by exact_mod_cast hQ) _
  obtain ⟨qd, hqd⟩ : ∃ qd : ℝ, qd = (Fintype.card F : ℝ) ^ (j + 1) := ⟨_, rfl⟩
  rw [← hqd] at hq0 hQq ⊢
  have hπ : (primeCount F (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ qd := by
    rw [hqd]
    exact primeCount_mul_le (F := F) (j := j + 1) (by omega)
  have hqd2 : (2 : ℝ) ≤ qd := by linarith
  -- one factor
  have h1 : 1 ≤ (1 - qd⁻¹) * Real.exp (1 / (qd - 1)) := by
    have hexp := Real.add_one_le_exp (1 / (qd - 1))
    have e : (1 - qd⁻¹) * (1 / (qd - 1) + 1) = 1 := by
      have : qd - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hpos : 0 ≤ 1 - qd⁻¹ := by
      have : qd⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    calc (1 : ℝ) = (1 - qd⁻¹) * (1 / (qd - 1) + 1) := e.symm
      _ ≤ (1 - qd⁻¹) * Real.exp (1 / (qd - 1)) := mul_le_mul_of_nonneg_left hexp hpos
  have h2 : 1 ≤ (1 - qd⁻¹) ^ primeCount F (j + 1) *
      Real.exp ((primeCount F (j + 1) : ℝ) * (1 / (qd - 1))) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact one_le_pow₀ h1
  -- the exponent
  have h3 : (primeCount F (j + 1) : ℝ) * (1 / (qd - 1)) ≤
      (1 / ((j + 1 : ℕ) : ℝ)) * (1 + 1 / ((Q : ℝ) ^ (j + 1) - 1)) := by
    have hπ' : (primeCount F (j + 1) : ℝ) ≤ qd / ((j + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hk0]
      exact hπ
    have hd1 : (0 : ℝ) < qd - 1 := by linarith
    have hd2 : (0 : ℝ) < (Q : ℝ) ^ (j + 1) - 1 := by linarith
    have hinv : 1 / (qd - 1) ≤ 1 / ((Q : ℝ) ^ (j + 1) - 1) :=
      div_le_div_of_nonneg_left (by norm_num) hd2 (by linarith)
    calc (primeCount F (j + 1) : ℝ) * (1 / (qd - 1))
        ≤ qd / ((j + 1 : ℕ) : ℝ) * (1 / (qd - 1)) :=
          mul_le_mul_of_nonneg_right hπ' (by positivity)
      _ = (1 / ((j + 1 : ℕ) : ℝ)) * (1 + 1 / (qd - 1)) := by
          field_simp
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
  have h4 := Real.exp_le_exp.2 h3
  have hpw : 0 ≤ (1 - qd⁻¹) ^ primeCount F (j + 1) := by
    have : qd⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    exact pow_nonneg (by linarith) _
  calc Vq F j = Vq F j * 1 := (mul_one _).symm
    _ ≤ Vq F j * ((1 - qd⁻¹) ^ primeCount F (j + 1) *
          Real.exp ((primeCount F (j + 1) : ℝ) * (1 / (qd - 1)))) := mul_le_mul_of_nonneg_left h2 hV.le
    _ ≤ Vq F j * ((1 - qd⁻¹) ^ primeCount F (j + 1) *
          Real.exp ((1 / ((j + 1 : ℕ) : ℝ)) * (1 + 1 / ((Q : ℝ) ^ (j + 1) - 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hpw) hV.le
    _ = _ := by ring

/-- `V(k - 1) ≤ V(z) exp(Dk Q k z)`. -/
theorem Vq_le_mul_exp {Q : ℕ} (hQ2 : 2 ≤ Q) (hQ : Q ≤ Fintype.card F) {k : ℕ} (hk : 1 ≤ k) :
    ∀ z, k - 1 ≤ z → Vq F (k - 1) ≤ Vq F z * Real.exp (Dk Q k z) := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base =>
    have : Finset.Icc k (k - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    unfold Dk
    rw [this, Finset.sum_empty, Real.exp_zero, mul_one]
  | succ z hz ih =>
    have hstep := Vq_le_succ_mul_exp (F := F) hQ2 hQ z
    have hD : Dk Q k (z + 1) =
        Dk Q k z + (1 / ((z + 1 : ℕ) : ℝ)) * (1 + 1 / ((Q : ℝ) ^ (z + 1) - 1)) := by
      unfold Dk
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hD, Real.exp_add]
    have he : 0 ≤ Real.exp (Dk Q k z) := (Real.exp_pos _).le
    calc Vq F (k - 1) ≤ Vq F z * Real.exp (Dk Q k z) := ih
      _ ≤ Vq F (z + 1) * Real.exp ((1 / ((z + 1 : ℕ) : ℝ)) * (1 + 1 / ((Q : ℝ) ^ (z + 1) - 1))) *
            Real.exp (Dk Q k z) := mul_le_mul_of_nonneg_right hstep he
      _ = _ := by ring

theorem sum_Vq_diff (z : ℕ) : ∑ k ∈ Finset.Icc 1 z, (Vq F (k - 1) - Vq F k) = 1 - Vq F z := by
  induction z with
  | zero => simp [Vq_zero]
  | succ z ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- The remainder of Buchstab's sum, per unit of `V(z)`. -/
def Rsum (Q z : ℕ) (Θ : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 z, (1 / (k : ℝ)) * Real.exp (Dk Q k z) * (Θ k / (1 - Θ k))

/-- **Buchstab's sum from above**: `q ^ m - buchSum ≥ q ^ m V(z) (1 - Rsum)`. -/
theorem buchSum_le_Vq {Q m z : ℕ} (hQ2 : 2 ≤ Q) (hQ : Q ≤ Fintype.card F) (hzm : z ≤ m) (v Θ : ℕ → ℝ)
    (hv : ∀ k ∈ Finset.Icc 1 z, 1 ≤ v k ∧ Θ k < 1 ∧
      Real.exp (∑ j ∈ Finset.Icc 1 k, ((v k) ^ j - 1) / j) / (v k) ^ ((m - k) / 2 + 1) ≤ Θ k) :
    (Fintype.card F : ℝ) ^ m * (Vq F z * (1 - Rsum Q z Θ)) ≤
      (Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) := by
  have hqm := card_pow_pos (F := F) m
  have hVz := Vq_pos (F := F) z
  have ha := buchSum_primeList_le (F := F) (m := m) Θ v z hzm (fun k hk => by
    obtain ⟨h1, h2, h3⟩ := hv k hk
    have hv0 : 0 < v k := by linarith
    have hvpos : 0 < (v k) ^ ((m - k) / 2 + 1) := by positivity
    exact ⟨h2, h1, (div_le_div_of_nonneg_right (rankin_prod_le k h1) hvpos.le).trans h3⟩)
  have hterm : ∀ k ∈ Finset.Icc 1 z, (Vq F (k - 1) - Vq F k) / (1 - Θ k) ≤
      (Vq F (k - 1) - Vq F k) +
        Vq F z * ((1 / (k : ℝ)) * Real.exp (Dk Q k z) * (Θ k / (1 - Θ k))) := by
    intro k hk
    obtain ⟨hk1, hkz⟩ := Finset.mem_Icc.1 hk
    obtain ⟨h1, h2, h3⟩ := hv k hk
    have hΘ0 : 0 ≤ Θ k := by
      have hv0 : 0 < v k := by linarith
      exact le_trans (by positivity) h3
    have h1Θ : 0 < 1 - Θ k := by linarith
    have hτ : 0 ≤ Θ k / (1 - Θ k) := div_nonneg hΘ0 h1Θ.le
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hd := Vq_sub_le (F := F) j
    have hup := Vq_le_mul_exp (F := F) hQ2 hQ (k := j + 1) (by omega) z (by omega)
    simp only [Nat.add_sub_cancel] at hup ⊢
    have hne : 1 - Θ (j + 1) ≠ 0 := h1Θ.ne'
    calc (Vq F j - Vq F (j + 1)) / (1 - Θ (j + 1))
        = (Vq F j - Vq F (j + 1)) + (Vq F j - Vq F (j + 1)) * (Θ (j + 1) / (1 - Θ (j + 1))) := by
          field_simp
          ring
      _ ≤ (Vq F j - Vq F (j + 1)) +
            Vq F j / ((j + 1 : ℕ) : ℝ) * (Θ (j + 1) / (1 - Θ (j + 1))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hd hτ)
      _ ≤ (Vq F j - Vq F (j + 1)) +
            Vq F z * Real.exp (Dk Q (j + 1) z) / ((j + 1 : ℕ) : ℝ) * (Θ (j + 1) / (1 - Θ (j + 1))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hup (Nat.cast_nonneg _)) hτ)
      _ = _ := by ring
  have hsum : ∑ k ∈ Finset.Icc 1 z, (Vq F (k - 1) - Vq F k) / (1 - Θ k) ≤
      (1 - Vq F z) + Vq F z * Rsum Q z Θ := by
    calc ∑ k ∈ Finset.Icc 1 z, (Vq F (k - 1) - Vq F k) / (1 - Θ k)
        ≤ ∑ k ∈ Finset.Icc 1 z, ((Vq F (k - 1) - Vq F k) +
            Vq F z * ((1 / (k : ℝ)) * Real.exp (Dk Q k z) * (Θ k / (1 - Θ k)))) :=
          Finset.sum_le_sum hterm
      _ = _ := by
          rw [Finset.sum_add_distrib, sum_Vq_diff, ← Finset.mul_sum]
          rfl
  have hfin : buchSum (buchBound (F := F) m) [] (primeList z) ≤
      (Fintype.card F : ℝ) ^ m * ((1 - Vq F z) + Vq F z * Rsum Q z Θ) :=
    ha.trans (mul_le_mul_of_nonneg_left hsum hqm.le)
  have e : (Fintype.card F : ℝ) ^ m * (Vq F z * (1 - Rsum Q z Θ)) =
      (Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ m * ((1 - Vq F z) + Vq F z * Rsum Q z Θ) := by
    ring
  rw [e]
  linarith

/-! ### Together -/

theorem epsM_anti {Q q : ℕ} (hQ1 : 1 ≤ Q) (hQ : Q ≤ q) (z : ℕ) : epsM q z ≤ epsM Q z := by
  unfold epsM
  refine Finset.sum_le_sum fun d hd => ?_
  have hd1 := (Finset.mem_Icc.1 hd).1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hQq : (Q : ℝ) ≤ q := by exact_mod_cast hQ
  have hp : (Q : ℝ) ^ (d * (z / d)) ≤ (q : ℝ) ^ (d * (z / d)) := pow_le_pow_left₀ hQ0.le hQq _
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hp hd0.le)

theorem gam1_pos (z ξ : ℕ) : 0 < gam1 z ξ := by
  unfold gam1
  have h0 : (0 : ℕ) ∈ Finset.range (ξ + 1) := Finset.mem_range.2 (by omega)
  have hterm : max (0 : ℝ) (1 - ∑ i ∈ Finset.Icc (z + 1) 0, (1 : ℝ) / i) = 1 := by
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero]
    exact max_eq_right zero_le_one
  calc (0 : ℝ) < 1 := one_pos
    _ = max (0 : ℝ) (1 - ∑ i ∈ Finset.Icc (z + 1) 0, (1 : ℝ) / i) := hterm.symm
    _ ≤ _ := Finset.single_le_sum
        (f := fun j => max (0 : ℝ) (1 - ∑ i ∈ Finset.Icc (z + 1) j, (1 : ℝ) / i))
        (fun j _ => le_max_left _ _) h0

theorem K1_nonneg (Q m z : ℕ) {g : ℕ → ℝ} (hg : ∀ ξ, 0 < g ξ) : 0 ≤ K1 Q m z g := by
  unfold K1
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk => ?_)
  obtain ⟨_, hkm⟩ := Finset.mem_Ioo.1 hk
  refine mul_nonneg (mul_nonneg (by positivity) (wgt_pos hkm).le) (Finset.sum_nonneg fun i _ => ?_)
  exact div_nonneg (by positivity) (hg _).le

theorem Nst_nonneg (Q m z : ℕ) : 0 ≤ Nst Q m z := by
  unfold Nst
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk => ?_)
  obtain ⟨_, hkm⟩ := Finset.mem_Ioo.1 hk
  refine div_nonneg (mul_nonneg (mul_nonneg (by positivity) (wgt_pos hkm).le) (Nat.cast_nonneg _))
    (by positivity)

/-- **The chain, as a lower bound**, with any positive lower bound `g` of `gam1 z` in the penalty: the quantity
of `ThreeFactorsPositivity` is at least `q ^ m` times an expression in `Q`, `m`, `z` and the parameters `v`,
`Θ`, `g`, when that expression is positive. `Q` is any number with `2 ≤ Q ≤ q`. -/
theorem chain_ge_g {Q m z : ℕ} (hQ2 : 2 ≤ Q) (hQ : Q ≤ Fintype.card F) (hzm : z < m) (v Θ : ℕ → ℝ)
    (hv : ∀ k ∈ Finset.Icc 1 z, 1 ≤ v k ∧ Θ k < 1 ∧
      Real.exp (∑ j ∈ Finset.Icc 1 k, ((v k) ^ j - 1) / j) / (v k) ^ ((m - k) / 2 + 1) ≤ Θ k)
    (g : ℕ → ℝ) (hg : ∀ ξ, 0 < g ξ ∧ g ξ ≤ gam1 z ξ)
    (hpos : 0 < Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z Θ) - K1 Q m z g - Nst Q m z) :
    (Fintype.card F : ℝ) ^ m *
        (Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z Θ) - K1 Q m z g - Nst Q m z) ≤
      (Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
        (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
          wgt m P.natDegree * powBound m (2 * m) (primeList z) P i := by
  have hqm := card_pow_pos (F := F) m
  have hK := K1_nonneg Q m z (g := g) (fun ξ => (hg ξ).1)
  have hN := Nst_nonneg Q m z
  have hE : 0 < Real.exp (-(Hs z + epsM Q z)) := Real.exp_pos _
  have hR : 0 < 1 - Rsum Q z Θ := by
    by_contra h
    have h' := not_lt.1 h
    have : Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z Θ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hE.le h'
    linarith
  have hV : Real.exp (-(Hs z + epsM Q z)) ≤ Vq F z := by
    refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_Vq (F := F) z)
    have := epsM_anti (by omega : 1 ≤ Q) hQ z
    linarith
  have hB := buchSum_le_Vq (F := F) hQ2 hQ hzm.le v Θ hv
  have hM := mid_le (F := F) (m := m) (z := z) (by omega : 1 ≤ Q) hQ g
    (fun ξ => ⟨(hg ξ).1, (hg ξ).2.trans (gam1_le_G z ξ)⟩)
  have h1 : Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z Θ) ≤ Vq F z * (1 - Rsum Q z Θ) :=
    mul_le_mul_of_nonneg_right hV hR.le
  have h2 : (Fintype.card F : ℝ) ^ m *
        (Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z Θ) - K1 Q m z g - Nst Q m z) ≤
      (Fintype.card F : ℝ) ^ m * (Vq F z * (1 - Rsum Q z Θ) - K1 Q m z g - Nst Q m z) :=
    mul_le_mul_of_nonneg_left (by linarith) hqm.le
  have h3 : (Fintype.card F : ℝ) ^ m * (Vq F z * (1 - Rsum Q z Θ) - K1 Q m z g - Nst Q m z) =
      (Fintype.card F : ℝ) ^ m * (Vq F z * (1 - Rsum Q z Θ)) -
        (Fintype.card F : ℝ) ^ m * (K1 Q m z g + Nst Q m z) := by ring
  rw [h3] at h2
  linarith

/-- **The chain**, with any positive lower bound `g` of `gam1 z` in the penalty: the quantity of
`ThreeFactorsPositivity` is positive as soon as an expression in `Q`, `m`, `z` and the parameters `v`, `Θ`, `g`
is. `Q` is any number with `2 ≤ Q ≤ q`. -/
theorem chain_pos_g {Q m z : ℕ} (hQ2 : 2 ≤ Q) (hQ : Q ≤ Fintype.card F) (hzm : z < m) (v Θ : ℕ → ℝ)
    (hv : ∀ k ∈ Finset.Icc 1 z, 1 ≤ v k ∧ Θ k < 1 ∧
      Real.exp (∑ j ∈ Finset.Icc 1 k, ((v k) ^ j - 1) / j) / (v k) ^ ((m - k) / 2 + 1) ≤ Θ k)
    (g : ℕ → ℝ) (hg : ∀ ξ, 0 < g ξ ∧ g ξ ≤ gam1 z ξ)
    (hpos : 0 < Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z Θ) - K1 Q m z g - Nst Q m z) :
    0 < (Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
      (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
        wgt m P.natDegree * powBound m (2 * m) (primeList z) P i :=
  lt_of_lt_of_le (mul_pos (card_pow_pos (F := F) m) hpos) (chain_ge_g hQ2 hQ hzm v Θ hv g hg hpos)

/-- **The chain, as a lower bound**: `chain_ge_g` with `g = gam1 z`. -/
theorem chain_ge {Q m z : ℕ} (hQ2 : 2 ≤ Q) (hQ : Q ≤ Fintype.card F) (hzm : z < m) (v Θ : ℕ → ℝ)
    (hv : ∀ k ∈ Finset.Icc 1 z, 1 ≤ v k ∧ Θ k < 1 ∧
      Real.exp (∑ j ∈ Finset.Icc 1 k, ((v k) ^ j - 1) / j) / (v k) ^ ((m - k) / 2 + 1) ≤ Θ k)
    (hpos : 0 < Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z Θ) - K1 Q m z (gam1 z) - Nst Q m z) :
    (Fintype.card F : ℝ) ^ m *
        (Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z Θ) - K1 Q m z (gam1 z) - Nst Q m z) ≤
      (Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
        (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
          wgt m P.natDegree * powBound m (2 * m) (primeList z) P i :=
  chain_ge_g hQ2 hQ hzm v Θ hv (gam1 z) (fun ξ => ⟨gam1_pos z ξ, le_rfl⟩) hpos

/-- **The chain**: `chain_pos_g` with `g = gam1 z`. -/
theorem chain_pos {Q m z : ℕ} (hQ2 : 2 ≤ Q) (hQ : Q ≤ Fintype.card F) (hzm : z < m) (v Θ : ℕ → ℝ)
    (hv : ∀ k ∈ Finset.Icc 1 z, 1 ≤ v k ∧ Θ k < 1 ∧
      Real.exp (∑ j ∈ Finset.Icc 1 k, ((v k) ^ j - 1) / j) / (v k) ^ ((m - k) / 2 + 1) ≤ Θ k)
    (hpos : 0 < Real.exp (-(Hs z + epsM Q z)) * (1 - Rsum Q z Θ) - K1 Q m z (gam1 z) - Nst Q m z) :
    0 < (Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
      (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
        wgt m P.natDegree * powBound m (2 * m) (primeList z) P i :=
  chain_pos_g hQ2 hQ hzm v Θ hv (gam1 z) (fun ξ => ⟨gam1_pos z ξ, le_rfl⟩) hpos

end

/-! The axioms used: the standard three only. -/
#print axioms chain_pos
#print axioms chain_ge

end LegendrePoly
