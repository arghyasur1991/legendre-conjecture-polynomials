import Mathlib

/-!
# Legendre's conjecture for polynomials: the statement, and the exact facts about a block

Claims C-001 (the statement), C-002 (multiples in a block), C-003 (the involution), C-004 (members of a block)
of `common/CLAIMS.md`.
Sources: none. Everything here is elementary, and presumably known.

`F` is a field. The block of Legendre's length around `A` is `{f | deg (f - A) < m}`. For `A` monic of degree
`2m` over a field with `q` elements it has `q ^ m` members, all monic of degree `2m`.
-/

namespace LegendrePoly

open Polynomial

variable {F : Type*} [Field F]

/-- The block of Legendre's length around `A`: the polynomials `f` with `deg (f - A) < m`. -/
def block (A : F[X]) (m : ℕ) : Set F[X] := {f | (f - A).degree < (m : WithBot ℕ)}

theorem mem_block {A f : F[X]} {m : ℕ} : f ∈ block A m ↔ (f - A).degree < (m : WithBot ℕ) := Iff.rfl

/-- **C-001. The statement of Legendre's conjecture, over the field `F`.** For every monic `g` of degree `m ≥ 1`
there is `r` of degree below `m` with `g ^ 2 + r` irreducible. It is conjectured for a finite field with an odd
number of elements. Over a finite field of characteristic 2 it is false (`not_conjecture_of_char_two` in
`Sanity.lean`). -/
def Conjecture (F : Type*) [Field F] : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ g : F[X], g.Monic → g.natDegree = m →
    ∃ r : F[X], r.degree < (m : WithBot ℕ) ∧ Irreducible (g ^ 2 + r)

/-- The conjecture says: every block around a square holds an irreducible polynomial. -/
theorem conjecture_iff_block :
    Conjecture F ↔ ∀ m : ℕ, 1 ≤ m → ∀ g : F[X], g.Monic → g.natDegree = m →
      ∃ f ∈ block (g ^ 2) m, Irreducible f := by
  constructor
  · intro h m hm g hg hgm
    obtain ⟨r, hr, hirr⟩ := h m hm g hg hgm
    exact ⟨g ^ 2 + r, by simpa [mem_block] using hr, hirr⟩
  · intro h m hm g hg hgm
    obtain ⟨f, hf, hirr⟩ := h m hm g hg hgm
    exact ⟨f - g ^ 2, hf, by simpa using hirr⟩

/-- **C-004.** A member of the block around a monic `A` of degree `2m`, `m ≥ 1`, is monic of degree `2m`. -/
theorem monic_natDegree_of_mem_block {A f : F[X]} {m : ℕ} (hm : 1 ≤ m) (hA : A.Monic)
    (hAd : A.natDegree = 2 * m) (hf : f ∈ block A m) : f.Monic ∧ f.natDegree = 2 * m := by
  have hlt : (f - A).degree < A.degree := by
    rw [degree_eq_natDegree hA.ne_zero, hAd]
    exact lt_of_lt_of_le hf (by exact_mod_cast (by omega : m ≤ 2 * m))
  have hfA : f = A + (f - A) := by ring
  constructor
  · rw [hfA]; exact hA.add_of_left hlt
  · rw [hfA, natDegree_add_eq_left_of_degree_lt hlt, hAd]

/-- A member of the interval around a monic `A` of degree `n ≥ m` is monic of degree `n`. -/
theorem monic_natDegree_of_mem_block' {A f : F[X]} {m n : ℕ} (hmn : m ≤ n) (hA : A.Monic)
    (hAd : A.natDegree = n) (hf : f ∈ block A m) : f.Monic ∧ f.natDegree = n := by
  have hlt : (f - A).degree < A.degree := by
    rw [degree_eq_natDegree hA.ne_zero, hAd]
    exact lt_of_lt_of_le hf (by exact_mod_cast hmn)
  have hfA : f = A + (f - A) := by ring
  constructor
  · rw [hfA]; exact hA.add_of_left hlt
  · rw [hfA, natDegree_add_eq_left_of_degree_lt hlt, hAd]

/-- **C-003, first half.** For monic `A` of degree `2m` and monic `b` of degree `m`, the quotient `A /ₘ b` is
monic of degree `m`, and dividing `A` by it gives `b` back. -/
theorem divByMonic_involution {A b : F[X]} {m : ℕ} (hA : A.Monic) (hAd : A.natDegree = 2 * m)
    (hb : b.Monic) (hbd : b.natDegree = m) :
    (A /ₘ b).Monic ∧ (A /ₘ b).natDegree = m ∧ A /ₘ (A /ₘ b) = b := by
  have hdeg : b.degree ≤ A.degree := by
    rw [degree_eq_natDegree hb.ne_zero, degree_eq_natDegree hA.ne_zero, hbd, hAd]
    exact_mod_cast (by omega : m ≤ 2 * m)
  have hmonic : (A /ₘ b).Monic := by
    rw [Monic, leadingCoeff_divByMonic_of_monic hb hdeg]; exact hA
  have hnat : (A /ₘ b).natDegree = m := by
    rw [natDegree_divByMonic A hb, hAd, hbd]; omega
  refine ⟨hmonic, hnat, ?_⟩
  refine (div_modByMonic_unique b (A %ₘ b) hmonic ⟨?_, ?_⟩).1
  · rw [mul_comm]; exact modByMonic_add_div A b
  · calc (A %ₘ b).degree < b.degree := degree_modByMonic_lt A hb
      _ = (A /ₘ b).degree := by
        rw [degree_eq_natDegree hb.ne_zero, degree_eq_natDegree hmonic.ne_zero, hbd, hnat]

/-- **C-003, second half.** `b * (A /ₘ b)` lies in the block around `A`. -/
theorem mul_divByMonic_mem_block {A b : F[X]} {m : ℕ} (hb : b.Monic) (hbd : b.natDegree = m) :
    b * (A /ₘ b) ∈ block A m := by
  have h : b * (A /ₘ b) - A = -(A %ₘ b) := by
    have := modByMonic_add_div A b
    linear_combination this
  rw [mem_block, h, degree_neg]
  calc (A %ₘ b).degree < b.degree := degree_modByMonic_lt A hb
    _ = m := by rw [degree_eq_natDegree hb.ne_zero, hbd]

/-- **C-003, third half.** If `b` is monic of degree `m` and `b * c` lies in the block around `A`, then
`c = A /ₘ b`. So every factorization of a member of the block with a monic factor of degree `m` comes from the
involution. -/
theorem eq_divByMonic_of_mul_mem_block {A b c : F[X]} {m : ℕ} (hb : b.Monic) (hbd : b.natDegree = m)
    (h : b * c ∈ block A m) : c = A /ₘ b := by
  have hr : (A - b * c).degree < b.degree := by
    rw [degree_eq_natDegree hb.ne_zero, hbd, ← degree_neg, neg_sub]; exact h
  exact ((div_modByMonic_unique c (A - b * c) hb ⟨by ring, hr⟩).1).symm

/-- **C-002.** For a monic `a` of degree `i ≤ m`: the members of the block around `A` that `a` divides are
exactly the `a * (A /ₘ a + d)` with `deg d < m - i`. No error term. -/
theorem mem_block_and_dvd_iff {A a f : F[X]} {m i : ℕ} (ha : a.Monic) (hai : a.natDegree = i)
    (him : i ≤ m) :
    (f ∈ block A m ∧ a ∣ f) ↔
      ∃ d : F[X], d.degree < ((m - i : ℕ) : WithBot ℕ) ∧ f = a * (A /ₘ a + d) := by
  have hadeg : a.degree = (i : WithBot ℕ) := by rw [degree_eq_natDegree ha.ne_zero, hai]
  have hmod : (A %ₘ a).degree < (m : WithBot ℕ) :=
    lt_of_lt_of_le (degree_modByMonic_lt A ha) (by rw [hadeg]; exact_mod_cast him)
  have hdiv := modByMonic_add_div A a
  constructor
  · rintro ⟨hf, c, rfl⟩
    refine ⟨c - A /ₘ a, ?_, by ring⟩
    have h1 : (a * (c - A /ₘ a)).degree < (m : WithBot ℕ) := by
      have h2 : a * (c - A /ₘ a) = (a * c - A) + A %ₘ a := by linear_combination (-1 : F[X]) * hdiv
      rw [h2]
      exact lt_of_le_of_lt (degree_add_le _ _) (max_lt hf hmod)
    rw [degree_mul, hadeg] at h1
    by_cases he : c - A /ₘ a = 0
    · rw [he, degree_zero]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree he] at h1 ⊢
      have h3 : i + (c - A /ₘ a).natDegree < m := by exact_mod_cast h1
      exact_mod_cast (by omega : (c - A /ₘ a).natDegree < m - i)
  · rintro ⟨d, hd, rfl⟩
    refine ⟨?_, dvd_mul_right _ _⟩
    have key : a * (A /ₘ a + d) - A = a * d - A %ₘ a := by linear_combination hdiv
    rw [mem_block, key]
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ hmod)
    rw [degree_mul, hadeg]
    by_cases hd0 : d = 0
    · rw [hd0, degree_zero]; simp
    · rw [degree_eq_natDegree hd0] at hd ⊢
      have h3 : d.natDegree < m - i := by exact_mod_cast hd
      exact_mod_cast (by omega : i + d.natDegree < m)

/-- The polynomials of degree below `k` over a field with `q` elements: there are `q ^ k`. -/
theorem ncard_degree_lt [Fintype F] (k : ℕ) :
    {d : F[X] | d.degree < (k : WithBot ℕ)}.ncard = Fintype.card F ^ k := by
  have h : {d : F[X] | d.degree < (k : WithBot ℕ)} = (degreeLT F k : Set F[X]) := by
    ext d; simp [mem_degreeLT]
  rw [h, ← Nat.card_coe_set_eq]
  change Nat.card (degreeLT F k) = _
  rw [Nat.card_congr (degreeLTEquiv F k).toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

/-- **C-002, counted.** Over a field with `q` elements, exactly `q ^ (m - i)` members of the block around `A`
are divisible by a monic `a` of degree `i ≤ m`. -/
theorem ncard_multiples_in_block [Fintype F] {A a : F[X]} {m i : ℕ} (ha : a.Monic)
    (hai : a.natDegree = i) (him : i ≤ m) :
    {f | f ∈ block A m ∧ a ∣ f}.ncard = Fintype.card F ^ (m - i) := by
  have himg : {f | f ∈ block A m ∧ a ∣ f} =
      (fun d => a * (A /ₘ a + d)) '' {d : F[X] | d.degree < ((m - i : ℕ) : WithBot ℕ)} := by
    ext f
    constructor
    · intro hf
      obtain ⟨d, hd, rfl⟩ := (mem_block_and_dvd_iff ha hai him).1 hf
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact (mem_block_and_dvd_iff ha hai him).2 ⟨d, hd, rfl⟩
  have hinj : Function.Injective (fun d : F[X] => a * (A /ₘ a + d)) := by
    intro d e h
    exact add_left_cancel (mul_left_cancel₀ ha.ne_zero h)
  rw [himg, Set.ncard_image_of_injective _ hinj, ncard_degree_lt]

/-- The block around `A` has `q ^ m` members (the case `a = 1` of the count). -/
theorem ncard_block [Fintype F] (A : F[X]) (m : ℕ) : (block A m).ncard = Fintype.card F ^ m := by
  have h := ncard_multiples_in_block (A := A) (a := 1) (m := m) (i := 0) monic_one natDegree_one
    (Nat.zero_le m)
  simpa using h

end LegendrePoly
