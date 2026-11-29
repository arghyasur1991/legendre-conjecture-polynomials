import LegendrePoly.Common.Moebius

/-!
# Truncated Möbius weights have an exact sum over every block

Claim C-047 (`common/CLAIMS.md`).

For a weight `w : ℕ → ℤ` that vanishes above `m`, put `U_w(f) = ∑ μ(a) * w(deg a)` over the monic divisors `a` of
`f`. Only divisors of degree at most `m` count, and a block of degree `2m` holds exactly `q ^ (m - deg a)`
multiples of each of them. So the sum of `U_w` over **every** block is the same number:

    ∑_{f ∈ J} U_w(f) = (w 0 - w 1) * q ^ m.

With `w i = m - i`: `q ^ m`. With `w i = (m - i) ^ 2`: `(2m - 1) * q ^ m`.

These are the weights of Selberg's sieve. Of what they are worth on each `f`, only the first fact is here: on an
irreducible `f` of degree above `m`, `U_w(f) = w 0`.

Sources: none (elementary, from C-002, and presumably known).
-/

namespace LegendrePoly

open Polynomial Finset

open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-- **C-047.** A weight on the degrees of divisors that vanishes above `m` has the same sum over every block of
degree `2m`: `(w 0 - w 1) * q ^ m`. -/
theorem sum_block_truncated {μ : F[X] → ℤ} (hμ : IsMoebius μ) (w : ℕ → ℤ) {A : F[X]} {m : ℕ} (hm : 1 ≤ m)
    (hw : ∀ i, m < i → w i = 0) (hA : A.Monic) (hAd : A.natDegree = 2 * m) :
    ∑ f ∈ blockF A m, ∑ a ∈ monicDivisors f, μ a * w a.natDegree =
      (w 0 - w 1) * (Fintype.card F : ℤ) ^ m := by
  rw [sum_blockF_monicDivisors μ w hm hA hAd]
  have h2 : ∑ j ∈ Finset.range m, w (2 * m - j) * M μ A m j = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj' : j < m := Finset.mem_range.1 hj
    rw [hw (2 * m - j) (by omega), zero_mul]
  rw [h2, add_zero]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h3 : ∑ i ∈ Finset.range k,
      w (i + 1 + 1) * (Fintype.card F : ℤ) ^ (k + 1 - (i + 1 + 1)) * S μ (i + 1 + 1) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [show i + 1 + 1 = i + 2 by ring, S_add_two hμ, mul_zero]
  rw [h3, zero_add, S_one hμ, S_zero hμ]
  simp only [zero_add, Nat.sub_zero, Nat.add_sub_cancel]
  ring

/-- The linear weight `m - deg a` (the truncated von Mangoldt sum): the sum over every block is `q ^ m`. -/
theorem sum_block_linear_weight {μ : F[X] → ℤ} (hμ : IsMoebius μ) {A : F[X]} {m : ℕ} (hm : 1 ≤ m)
    (hA : A.Monic) (hAd : A.natDegree = 2 * m) :
    ∑ f ∈ blockF A m, ∑ a ∈ monicDivisors f,
        μ a * (if a.natDegree ≤ m then (m : ℤ) - (a.natDegree : ℤ) else 0) =
      (Fintype.card F : ℤ) ^ m := by
  have h := sum_block_truncated hμ (fun i => if i ≤ m then (m : ℤ) - (i : ℤ) else 0) hm
    (fun i hi => by simp only [not_le.2 hi, ↓reduceIte]) hA hAd
  rw [h]
  simp only [Nat.zero_le, ↓reduceIte, hm, Nat.cast_zero, sub_zero, Nat.cast_one]
  ring

/-- The quadratic weight `(m - deg a) ^ 2`: the sum over every block is `(2m - 1) * q ^ m`. -/
theorem sum_block_quadratic_weight {μ : F[X] → ℤ} (hμ : IsMoebius μ) {A : F[X]} {m : ℕ} (hm : 1 ≤ m)
    (hA : A.Monic) (hAd : A.natDegree = 2 * m) :
    ∑ f ∈ blockF A m, ∑ a ∈ monicDivisors f,
        μ a * (if a.natDegree ≤ m then ((m : ℤ) - (a.natDegree : ℤ)) ^ 2 else 0) =
      (2 * (m : ℤ) - 1) * (Fintype.card F : ℤ) ^ m := by
  have h := sum_block_truncated hμ (fun i => if i ≤ m then ((m : ℤ) - (i : ℤ)) ^ 2 else 0) hm
    (fun i hi => by simp only [not_le.2 hi, ↓reduceIte]) hA hAd
  rw [h]
  simp only [Nat.zero_le, ↓reduceIte, hm, Nat.cast_zero, sub_zero, Nat.cast_one]
  ring

/-- On a monic irreducible `f` of degree above `m`, the weighted sum over its divisors is `w 0`: the only
divisors are `1` and `f`, and `w` vanishes at `deg f`. -/
theorem truncated_sum_irreducible {μ : F[X] → ℤ} (hμ : IsMoebius μ) (w : ℕ → ℤ) {f : F[X]} {m : ℕ}
    (hw : ∀ i, m < i → w i = 0) (hf : f.Monic) (hirr : Irreducible f) (hdeg : m < f.natDegree) :
    ∑ a ∈ monicDivisors f, μ a * w a.natDegree = w 0 := by
  have h : monicDivisors f = {1, f} := by
    ext a
    rw [mem_monicDivisors hf.ne_zero, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, b, hb⟩
      have hbm : b.Monic := ha.of_mul_monic_left (hb ▸ hf)
      rcases hirr.isUnit_or_isUnit hb with hu | hu
      · exact Or.inl (ha.eq_one_of_isUnit hu)
      · right
        rw [hb, hbm.eq_one_of_isUnit hu, mul_one]
    · rintro (rfl | rfl)
      · exact ⟨monic_one, one_dvd _⟩
      · exact ⟨hf, dvd_rfl⟩
  have hμ1 : μ (1 : F[X]) = 1 := by
    have h0 := S_zero hμ
    rwa [S, monics_zero, Finset.sum_singleton] at h0
  rw [h, Finset.sum_pair hirr.ne_one.symm, hμ1, natDegree_one, hw _ hdeg, mul_zero, add_zero, one_mul]

end

/-! The axioms used: the standard three only. -/
#print axioms sum_block_truncated
#print axioms truncated_sum_irreducible

end LegendrePoly
