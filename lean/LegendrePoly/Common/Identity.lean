import LegendrePoly.Common.Basic

/-!
# The identity: primes in a block through sums of the Möbius function

Claim C-005 (`common/CLAIMS.md`): for a monic `A` of degree `2m`, `m ≥ 1`,

    ∑_{f ∈ J} Λ f = q ^ m + ∑_{j < m} j * M_j(A),        ∑_{j < m} M_j(A) = 0,

where `J` is the block around `A` and `M_j(A)` is the sum of `μ a` over the monic `a` of degree `2m - j` with
`deg (A mod a) < m`.

`μ` and `Λ` are any functions with the two defining properties of the Möbius and von Mangoldt functions on monic
polynomials (`IsMoebius`, `IsVonMangoldt`). Such functions exist: `LegendrePoly.Moebius` constructs them.

Sources: none. Elementary (the hyperbola method with the exact counts C-002 and C-003), and presumably known.
-/

namespace LegendrePoly

open Polynomial Finset

open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ## Finite sets of polynomials -/

theorem finite_degree_lt (k : ℕ) : {d : F[X] | d.degree < (k : WithBot ℕ)}.Finite := by
  have h : {d : F[X] | d.degree < (k : WithBot ℕ)} = (degreeLT F k : Set F[X]) := by
    ext d; simp [mem_degreeLT]
  rw [h]
  have : Finite (degreeLT F k) := Finite.of_equiv (Fin k → F) (degreeLTEquiv F k).symm.toEquiv
  exact Set.toFinite _

/-- The polynomials of degree below `k`. -/
def degLT (k : ℕ) : Finset F[X] := (finite_degree_lt (F := F) k).toFinset

theorem mem_degLT {k : ℕ} {d : F[X]} : d ∈ degLT k ↔ d.degree < (k : WithBot ℕ) := by
  simp [degLT]

theorem card_degLT (k : ℕ) : (degLT (F := F) k).card = Fintype.card F ^ k := by
  rw [← ncard_degree_lt (F := F) k, Set.ncard_eq_toFinset_card _ (finite_degree_lt k)]
  rfl

/-- The monic polynomials of degree `d`. -/
def monics (d : ℕ) : Finset F[X] := (degLT d).image (fun r => X ^ d + r)

theorem mem_monics {d : ℕ} {f : F[X]} : f ∈ monics d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · intro hf
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hf
    have hlt : r.degree < (X ^ d : F[X]).degree := by rw [degree_X_pow]; exact mem_degLT.1 hr
    exact ⟨(monic_X_pow d).add_of_left hlt,
      by rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]⟩
  · rintro ⟨hm, hd⟩
    refine Finset.mem_image.2 ⟨f - X ^ d, mem_degLT.2 ?_, by ring⟩
    have h1 : (f - X ^ d).degree < f.degree :=
      degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hm.ne_zero, hd]) hm.ne_zero
        (by rw [hm.leadingCoeff, (monic_X_pow d).leadingCoeff])
    rwa [degree_eq_natDegree hm.ne_zero, hd] at h1

theorem card_monics (d : ℕ) : (monics (F := F) d).card = Fintype.card F ^ d := by
  rw [monics, Finset.card_image_of_injective _ (add_right_injective (X ^ d)), card_degLT]

/-- The monic polynomials of degree at most `n`. -/
def monicsLE (n : ℕ) : Finset F[X] := (Finset.range (n + 1)).biUnion monics

theorem mem_monicsLE {n : ℕ} {f : F[X]} : f ∈ monicsLE n ↔ f.Monic ∧ f.natDegree ≤ n := by
  simp only [monicsLE, Finset.mem_biUnion, Finset.mem_range, mem_monics]
  constructor
  · rintro ⟨i, hi, hm, hd⟩; exact ⟨hm, by omega⟩
  · rintro ⟨hm, hd⟩; exact ⟨f.natDegree, by omega, hm, rfl⟩

theorem filter_natDegree_monicsLE {n i : ℕ} (hi : i ≤ n) :
    (monicsLE (F := F) n).filter (fun a => a.natDegree = i) = monics i := by
  ext a
  simp only [Finset.mem_filter, mem_monicsLE, mem_monics]
  constructor
  · rintro ⟨⟨hm, -⟩, hd⟩; exact ⟨hm, hd⟩
  · rintro ⟨hm, hd⟩; exact ⟨⟨hm, by omega⟩, hd⟩

/-- The block as a finite set. -/
def blockF (A : F[X]) (m : ℕ) : Finset F[X] := (degLT m).image (fun r => A + r)

theorem mem_blockF {A f : F[X]} {m : ℕ} : f ∈ blockF A m ↔ f ∈ block A m := by
  rw [mem_block]
  constructor
  · intro hf
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hf
    simpa using mem_degLT.1 hr
  · intro hf
    exact Finset.mem_image.2 ⟨f - A, mem_degLT.2 hf, by ring⟩

/-- The monic divisors of `f`. -/
def monicDivisors (f : F[X]) : Finset F[X] := (monicsLE f.natDegree).filter (fun a => a ∣ f)

/-! ## The two defining properties -/

/-- `μ` is a Möbius function on monic polynomials: summed over the monic divisors of a monic `f` it gives 1 if
`f = 1` and 0 otherwise. -/
def IsMoebius (μ : F[X] → ℤ) : Prop :=
  ∀ f : F[X], f.Monic → ∑ a ∈ monicDivisors f, μ a = if f = 1 then 1 else 0

/-- `Λ` is the von Mangoldt function belonging to `μ`: `Λ f = ∑ μ a * deg (f / a)` over the monic divisors `a`. -/
def IsVonMangoldt (μ Λ : F[X] → ℤ) : Prop :=
  ∀ f : F[X], f.Monic → Λ f = ∑ a ∈ monicDivisors f, μ a * ((f.natDegree : ℤ) - (a.natDegree : ℤ))

/-- The sum of `μ` over the monic polynomials of degree `i`. -/
def S (μ : F[X] → ℤ) (i : ℕ) : ℤ := ∑ a ∈ monics i, μ a

/-- `M_j(A)`: the sum of `μ a` over the monic `a` of degree `2m - j` with `deg (A mod a) < m`. -/
def M (μ : F[X] → ℤ) (A : F[X]) (m j : ℕ) : ℤ :=
  ∑ a ∈ (monics (2 * m - j)).filter (fun a => (A %ₘ a).degree < (m : WithBot ℕ)), μ a

/-! ## Counting multiples -/

/-- Among the monic polynomials of degree `d`, exactly `q ^ (d - i)` are multiples of a monic `a` of degree
`i ≤ d`. -/
theorem card_filter_dvd_monics {a : F[X]} {i d : ℕ} (ha : a.Monic) (hai : a.natDegree = i) (hid : i ≤ d) :
    ((monics d).filter (fun f => a ∣ f)).card = Fintype.card F ^ (d - i) := by
  have himg : (monics d).filter (fun f => a ∣ f) = (monics (d - i)).image (fun b => a * b) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_image, mem_monics]
    constructor
    · rintro ⟨⟨hf, hfd⟩, b, rfl⟩
      have hb : b.Monic := ha.of_mul_monic_left hf
      refine ⟨b, ⟨hb, ?_⟩, rfl⟩
      rw [ha.natDegree_mul hb, hai] at hfd
      omega
    · rintro ⟨b, ⟨hb, hbd⟩, rfl⟩
      exact ⟨⟨ha.mul hb, by rw [ha.natDegree_mul hb, hai, hbd]; omega⟩, dvd_mul_right _ _⟩
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ ha.ne_zero), card_monics]

/-- **C-002 for finite sets.** In the block, exactly `q ^ (m - i)` members are multiples of a monic `a` of
degree `i ≤ m`. -/
theorem card_filter_dvd_blockF {A a : F[X]} {m i : ℕ} (ha : a.Monic) (hai : a.natDegree = i) (him : i ≤ m) :
    ((blockF A m).filter (fun f => a ∣ f)).card = Fintype.card F ^ (m - i) := by
  have himg : (blockF A m).filter (fun f => a ∣ f) =
      (degLT (m - i)).image (fun d => a * (A /ₘ a + d)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_image, mem_blockF, mem_degLT]
    constructor
    · intro hf
      obtain ⟨d, hd, rfl⟩ := (mem_block_and_dvd_iff ha hai him).1 hf
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact (mem_block_and_dvd_iff ha hai him).2 ⟨d, hd, rfl⟩
  have hinj : Function.Injective (fun d : F[X] => a * (A /ₘ a + d)) := by
    intro d e h
    exact add_left_cancel (mul_left_cancel₀ ha.ne_zero h)
  rw [himg, Finset.card_image_of_injective _ hinj, card_degLT]

omit [Fintype F] in
/-- If `a` is monic of degree at least `m` and `a * c` lies in the block, then `c` is the quotient of `A` by `a`
and the remainder has degree below `m`. -/
theorem eq_divByMonic_of_mul_mem_block' {A a c : F[X]} {m : ℕ} (ha : a.Monic) (ham : m ≤ a.natDegree)
    (h : a * c ∈ block A m) : c = A /ₘ a ∧ (A %ₘ a).degree < (m : WithBot ℕ) := by
  have hr : (A - a * c).degree < (m : WithBot ℕ) := by rw [← degree_neg, neg_sub]; exact h
  have hr' : (A - a * c).degree < a.degree :=
    lt_of_lt_of_le hr (by rw [degree_eq_natDegree ha.ne_zero]; exact_mod_cast ham)
  obtain ⟨h1, h2⟩ := div_modByMonic_unique c (A - a * c) ha ⟨by ring, hr'⟩
  exact ⟨h1.symm, by rw [h2]; exact hr⟩

/-- For a monic `a` of degree at least `m`, the block holds one multiple of `a` if `deg (A mod a) < m`, and none
otherwise. -/
theorem card_filter_dvd_blockF_of_le {A a : F[X]} {m : ℕ} (ha : a.Monic) (ham : m ≤ a.natDegree) :
    ((blockF A m).filter (fun f => a ∣ f)).card = if (A %ₘ a).degree < (m : WithBot ℕ) then 1 else 0 := by
  split_ifs with hc
  · have : (blockF A m).filter (fun f => a ∣ f) = {a * (A /ₘ a)} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton, mem_blockF]
      constructor
      · rintro ⟨hf, c, rfl⟩
        rw [(eq_divByMonic_of_mul_mem_block' ha ham hf).1]
      · rintro rfl
        refine ⟨?_, dvd_mul_right _ _⟩
        have h : a * (A /ₘ a) - A = -(A %ₘ a) := by
          have := modByMonic_add_div A a
          linear_combination this
        rw [mem_block, h, degree_neg]; exact hc
    rw [this, Finset.card_singleton]
  · rw [Finset.card_eq_zero]
    ext f
    simp only [Finset.mem_filter, mem_blockF, Finset.notMem_empty, iff_false, not_and]
    rintro hf ⟨c, rfl⟩
    exact hc (eq_divByMonic_of_mul_mem_block' ha ham hf).2

/-! ## Exchanging the order of summation -/

/-- A sum over a set `s` of monic polynomials of degree `n` of sums over monic divisors, turned into a sum over
the divisors by degree. -/
theorem sum_sum_monicDivisors (μ : F[X] → ℤ) (w : ℕ → ℤ) {s : Finset F[X]} {n : ℕ}
    (hs : ∀ f ∈ s, f.natDegree = n) :
    ∑ f ∈ s, ∑ a ∈ monicDivisors f, μ a * w a.natDegree =
      ∑ i ∈ Finset.range (n + 1), ∑ a ∈ monics i,
        ((s.filter (fun f => a ∣ f)).card : ℤ) * (μ a * w i) := by
  have h1 : ∑ f ∈ s, ∑ a ∈ monicDivisors f, μ a * w a.natDegree =
      ∑ f ∈ s, ∑ a ∈ (monicsLE n).filter (fun a => a ∣ f), μ a * w a.natDegree :=
    Finset.sum_congr rfl (fun f hf => by rw [monicDivisors, hs f hf])
  have h2 : ∑ f ∈ s, ∑ a ∈ (monicsLE n).filter (fun a => a ∣ f), μ a * w a.natDegree =
      ∑ a ∈ monicsLE n, ∑ f ∈ s.filter (fun f => a ∣ f), μ a * w a.natDegree :=
    Finset.sum_comm' (fun f a => by simp only [Finset.mem_filter]; tauto)
  have h3 : ∑ a ∈ monicsLE (F := F) n, ∑ f ∈ s.filter (fun f => a ∣ f), μ a * w a.natDegree =
      ∑ a ∈ monicsLE n, ((s.filter (fun f => a ∣ f)).card : ℤ) * (μ a * w a.natDegree) :=
    Finset.sum_congr rfl (fun a _ => by rw [Finset.sum_const, nsmul_eq_mul])
  have h4 := (Finset.sum_fiberwise_of_maps_to (s := monicsLE (F := F) n) (t := Finset.range (n + 1))
    (g := fun a => a.natDegree)
    (fun a ha => Finset.mem_range.2 (by have := (mem_monicsLE.1 ha).2; omega))
    (fun a => ((s.filter (fun f => a ∣ f)).card : ℤ) * (μ a * w a.natDegree))).symm
  rw [h1, h2, h3, h4]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [filter_natDegree_monicsLE (by have := Finset.mem_range.1 hi; omega)]
  exact Finset.sum_congr rfl (fun a ha => by rw [(mem_monics.1 ha).2])

/-! ## The sums of `μ` by degree -/

theorem monics_zero : monics (F := F) 0 = {1} := by
  ext f
  rw [mem_monics, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    exact hm.natDegree_eq_zero.1 hd
  · rintro rfl
    exact ⟨monic_one, natDegree_one⟩

/-- `∑_{i ≤ d} q ^ (d - i) * S i` is 1 for `d = 0` and 0 otherwise. -/
theorem sum_pow_mul_S {μ : F[X] → ℤ} (hμ : IsMoebius μ) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (Fintype.card F : ℤ) ^ (d - i) * S μ i = if d = 0 then 1 else 0 := by
  have hs : ∀ f ∈ monics (F := F) d, f.natDegree = d := fun f hf => (mem_monics.1 hf).2
  have h1 := sum_sum_monicDivisors μ (fun _ => 1) hs
  simp only [mul_one] at h1
  have h2 : ∑ f ∈ monics (F := F) d, ∑ a ∈ monicDivisors f, μ a = if d = 0 then 1 else 0 := by
    rw [Finset.sum_congr rfl (fun f hf => hμ f (mem_monics.1 hf).1)]
    by_cases hd : d = 0
    · subst hd; simp [monics_zero]
    · have hne : ∀ f ∈ monics (F := F) d, f ≠ 1 := by
        rintro f hf rfl
        exact hd (by simpa using (mem_monics.1 hf).2.symm)
      rw [Finset.sum_eq_zero (fun f hf => by simp [hne f hf])]
      simp [hd]
  rw [← h2, h1]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [S, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [card_filter_dvd_monics (mem_monics.1 ha).1 (mem_monics.1 ha).2
    (by have := Finset.mem_range.1 hi; omega)]
  push_cast
  ring

theorem S_zero {μ : F[X] → ℤ} (hμ : IsMoebius μ) : S μ 0 = 1 := by
  simpa using sum_pow_mul_S hμ 0

/-- `S (d + 1) = T (d + 1) - q * T d`, with `T` the sum of `sum_pow_mul_S`. -/
theorem S_succ {μ : F[X] → ℤ} (hμ : IsMoebius μ) (d : ℕ) :
    S μ (d + 1) = -(Fintype.card F : ℤ) * (if d = 0 then 1 else 0) := by
  have h1 := sum_pow_mul_S hμ (d + 1)
  have h0 := sum_pow_mul_S hμ d
  rw [Finset.sum_range_succ] at h1
  have h2 : ∑ i ∈ Finset.range (d + 1), (Fintype.card F : ℤ) ^ (d + 1 - i) * S μ i =
      (Fintype.card F : ℤ) * ∑ i ∈ Finset.range (d + 1), (Fintype.card F : ℤ) ^ (d - i) * S μ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have : d + 1 - i = (d - i) + 1 := by have := Finset.mem_range.1 hi; omega
    rw [this, pow_succ]; ring
  rw [h2, h0] at h1
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.succ_ne_zero, ite_false] at h1
  linarith

theorem S_one {μ : F[X] → ℤ} (hμ : IsMoebius μ) : S μ 1 = -(Fintype.card F : ℤ) := by
  simpa using S_succ hμ 0

theorem S_add_two {μ : F[X] → ℤ} (hμ : IsMoebius μ) (i : ℕ) : S μ (i + 2) = 0 := by
  simpa using S_succ hμ (i + 1)

/-! ## The weighted sum over a block -/

/-- The sum over a block of a weighted sum of `μ` over divisors: the divisors of degree at most `m` contribute
exactly, the others through the `M_j`. -/
theorem sum_blockF_monicDivisors (μ : F[X] → ℤ) (w : ℕ → ℤ) {A : F[X]} {m : ℕ} (hm : 1 ≤ m) (hA : A.Monic)
    (hAd : A.natDegree = 2 * m) :
    ∑ f ∈ blockF A m, ∑ a ∈ monicDivisors f, μ a * w a.natDegree =
      ∑ i ∈ Finset.range (m + 1), w i * (Fintype.card F : ℤ) ^ (m - i) * S μ i +
        ∑ j ∈ Finset.range m, w (2 * m - j) * M μ A m j := by
  have hs : ∀ f ∈ blockF A m, f.natDegree = 2 * m :=
    fun f hf => (monic_natDegree_of_mem_block hm hA hAd (mem_blockF.1 hf)).2
  rw [sum_sum_monicDivisors μ w hs, show 2 * m + 1 = (m + 1) + m by omega, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have him : i ≤ m := by have := Finset.mem_range.1 hi; omega
    rw [S, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [card_filter_dvd_blockF (mem_monics.1 ha).1 (mem_monics.1 ha).2 him]
    push_cast
    ring
  · rw [← Finset.sum_range_reflect (fun j => w (2 * m - j) * M μ A m j) m]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk' : k < m := Finset.mem_range.1 hk
    have hidx : 2 * m - (m - 1 - k) = m + 1 + k := by omega
    rw [M, hidx, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [card_filter_dvd_blockF_of_le (mem_monics.1 ha).1 (by rw [(mem_monics.1 ha).2]; omega)]
    split_ifs with hc
    · simp [mul_comm]
    · simp

/-! ## The identity -/

/-- **C-005, second part.** The `M_j(A)` add up to 0. -/
theorem sum_M_eq_zero {μ : F[X] → ℤ} (hμ : IsMoebius μ) {A : F[X]} {m : ℕ} (hm : 1 ≤ m) (hA : A.Monic)
    (hAd : A.natDegree = 2 * m) : ∑ j ∈ Finset.range m, M μ A m j = 0 := by
  have h := sum_blockF_monicDivisors μ (fun _ => 1) hm hA hAd
  simp only [mul_one, one_mul] at h
  have h0 : ∑ f ∈ blockF A m, ∑ a ∈ monicDivisors f, μ a = 0 := by
    refine Finset.sum_eq_zero (fun f hf => ?_)
    obtain ⟨hf1, hf2⟩ := monic_natDegree_of_mem_block hm hA hAd (mem_blockF.1 hf)
    have hne : f ≠ 1 := by
      rintro rfl
      rw [natDegree_one] at hf2
      omega
    rw [hμ f hf1]
    simp [hne]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [h0, Finset.sum_range_succ', Finset.sum_range_succ'] at h
  simp only [S_add_two hμ, mul_zero, Finset.sum_const_zero, zero_add, S_one hμ, S_zero hμ] at h
  have e : (Fintype.card F : ℤ) ^ (k + 1 - (0 + 1)) * -(Fintype.card F : ℤ) +
      (Fintype.card F : ℤ) ^ (k + 1 - 0) * 1 = 0 := by
    have : k + 1 - (0 + 1) = k := by omega
    rw [this, Nat.sub_zero, pow_succ]; ring
  linarith

/-- **C-005, first part.** The sum of `Λ` over the block around `A` is `q ^ m + ∑_{j < m} j * M_j(A)`. -/
theorem sum_vonMangoldt_block {μ Λ : F[X] → ℤ} (hμ : IsMoebius μ) (hΛ : IsVonMangoldt μ Λ) {A : F[X]}
    {m : ℕ} (hm : 1 ≤ m) (hA : A.Monic) (hAd : A.natDegree = 2 * m) :
    ∑ f ∈ blockF A m, Λ f = (Fintype.card F : ℤ) ^ m + ∑ j ∈ Finset.range m, (j : ℤ) * M μ A m j := by
  have h := sum_blockF_monicDivisors μ (fun i => ((2 * m : ℕ) : ℤ) - (i : ℤ)) hm hA hAd
  have h1 : ∑ f ∈ blockF A m, Λ f =
      ∑ f ∈ blockF A m, ∑ a ∈ monicDivisors f, μ a * (((2 * m : ℕ) : ℤ) - (a.natDegree : ℤ)) := by
    refine Finset.sum_congr rfl (fun f hf => ?_)
    obtain ⟨hf1, hf2⟩ := monic_natDegree_of_mem_block hm hA hAd (mem_blockF.1 hf)
    rw [hΛ f hf1, hf2]
  have h2 : ∑ j ∈ Finset.range m, (((2 * m : ℕ) : ℤ) - ((2 * m - j : ℕ) : ℤ)) * M μ A m j =
      ∑ j ∈ Finset.range m, (j : ℤ) * M μ A m j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have : j ≤ 2 * m := by have := Finset.mem_range.1 hj; omega
    rw [Nat.cast_sub this]; ring
  rw [h1, h, h2]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [S_add_two hμ, mul_zero, Finset.sum_const_zero, zero_add, S_one hμ, S_zero hμ]
  have : k + 1 - (0 + 1) = k := by omega
  rw [this, Nat.sub_zero, pow_succ]
  push_cast
  ring

end

end LegendrePoly
