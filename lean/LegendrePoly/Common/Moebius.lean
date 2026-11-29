import LegendrePoly.Common.Identity

/-!
# The Möbius and von Mangoldt functions of monic polynomials exist

`LegendrePoly.Identity` proves claim C-005 for any `μ`, `Λ` with the two defining properties. This file constructs
such functions, so that the identity is not a statement about nothing:

* `moebius`: by recursion on the degree, `μ 1 = 1` and `μ f = -∑ μ a` over the proper monic divisors `a` of `f`;
* `vonMangoldt`: `Λ f = ∑ μ a * deg (f / a)` over the monic divisors.

Checks: `moebius 1 = 1`, and `vonMangoldt p = deg p` for a monic irreducible `p`.

Not here (classical, not formalized): that `vonMangoldt f` is `deg p` when `f` is a power of the
irreducible `p` and 0 otherwise.
-/

namespace LegendrePoly

open Polynomial Finset

open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

theorem mem_monicDivisors {f a : F[X]} (hf : f ≠ 0) : a ∈ monicDivisors f ↔ a.Monic ∧ a ∣ f := by
  simp only [monicDivisors, Finset.mem_filter, mem_monicsLE]
  constructor
  · rintro ⟨⟨ha, -⟩, hd⟩; exact ⟨ha, hd⟩
  · rintro ⟨ha, hd⟩; exact ⟨⟨ha, natDegree_le_of_dvd hd hf⟩, hd⟩

omit [Fintype F] in
/-- A proper monic divisor of a monic polynomial has smaller degree. -/
theorem natDegree_lt_of_proper {f a : F[X]} (hf : f.Monic) (ha : a.Monic) (hdvd : a ∣ f) (hne : a ≠ f) :
    a.natDegree < f.natDegree := by
  obtain ⟨b, rfl⟩ := hdvd
  have hb : b.Monic := ha.of_mul_monic_left hf
  rw [ha.natDegree_mul hb]
  have : b.natDegree ≠ 0 := by
    intro h0
    apply hne
    rw [hb.natDegree_eq_zero.1 h0, mul_one]
  omega

set_option linter.unusedVariables false in
/-- The Möbius function of monic polynomials (0 on polynomials that are not monic). -/
def moebius (f : F[X]) : ℤ :=
  if hf : f.Monic then
    if f = 1 then 1
    else -∑ a ∈ ((monicDivisors f).filter (fun a => a ≠ f)).attach, moebius a.1
  else 0
termination_by f.natDegree
decreasing_by
  have ha := a.2
  simp only [Finset.mem_filter] at ha
  exact natDegree_lt_of_proper hf ((mem_monicDivisors hf.ne_zero).1 ha.1).1
    ((mem_monicDivisors hf.ne_zero).1 ha.1).2 ha.2

theorem moebius_one : moebius (1 : F[X]) = 1 := by
  rw [moebius]; simp

theorem moebius_of_ne_one {f : F[X]} (hf : f.Monic) (h1 : f ≠ 1) :
    moebius f = -∑ a ∈ (monicDivisors f).filter (fun a => a ≠ f), moebius a := by
  rw [moebius]
  simp only [hf, h1, dite_true, ite_false]
  rw [Finset.sum_attach ((monicDivisors f).filter (fun a => a ≠ f)) (fun a => moebius a)]

/-- The constructed `moebius` has the defining property. -/
theorem isMoebius_moebius : IsMoebius (moebius (F := F)) := by
  intro f hf
  by_cases h1 : f = 1
  · subst h1
    have h : monicDivisors (1 : F[X]) = {1} := by
      ext a
      rw [mem_monicDivisors one_ne_zero, Finset.mem_singleton]
      constructor
      · rintro ⟨ha, hd⟩; exact ha.eq_one_of_isUnit (isUnit_of_dvd_one hd)
      · rintro rfl; exact ⟨monic_one, dvd_rfl⟩
    rw [h, Finset.sum_singleton, moebius_one]; simp
  · have hmem : f ∈ monicDivisors f := (mem_monicDivisors hf.ne_zero).2 ⟨hf, dvd_rfl⟩
    have h2 : (monicDivisors f).filter (fun a => ¬ a ≠ f) = {f} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton, not_not]
      constructor
      · rintro ⟨-, rfl⟩; rfl
      · rintro rfl; exact ⟨hmem, rfl⟩
    rw [← Finset.sum_filter_add_sum_filter_not (monicDivisors f) (fun a => a ≠ f), h2,
      Finset.sum_singleton, moebius_of_ne_one hf h1]
    simp [h1]

/-- The von Mangoldt function of monic polynomials. -/
def vonMangoldt (f : F[X]) : ℤ :=
  ∑ a ∈ monicDivisors f, moebius a * ((f.natDegree : ℤ) - (a.natDegree : ℤ))

theorem isVonMangoldt_vonMangoldt : IsVonMangoldt (moebius (F := F)) vonMangoldt := fun _ _ => rfl

/-- **C-005 for the constructed functions.** -/
theorem sum_vonMangoldt_blockF {A : F[X]} {m : ℕ} (hm : 1 ≤ m) (hA : A.Monic) (hAd : A.natDegree = 2 * m) :
    ∑ f ∈ blockF A m, vonMangoldt f =
      (Fintype.card F : ℤ) ^ m + ∑ j ∈ Finset.range m, (j : ℤ) * M moebius A m j :=
  sum_vonMangoldt_block isMoebius_moebius isVonMangoldt_vonMangoldt hm hA hAd

theorem sum_M_moebius_eq_zero {A : F[X]} {m : ℕ} (hm : 1 ≤ m) (hA : A.Monic) (hAd : A.natDegree = 2 * m) :
    ∑ j ∈ Finset.range m, M moebius A m j = 0 :=
  sum_M_eq_zero isMoebius_moebius hm hA hAd

/-- Check: the von Mangoldt function of a monic irreducible polynomial is its degree. -/
theorem vonMangoldt_irreducible {p : F[X]} (hp : p.Monic) (hirr : Irreducible p) :
    vonMangoldt p = p.natDegree := by
  have h : monicDivisors p = {1, p} := by
    ext a
    rw [mem_monicDivisors hp.ne_zero, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, b, hb⟩
      have hbm : b.Monic := ha.of_mul_monic_left (hb ▸ hp)
      rcases hirr.isUnit_or_isUnit hb with hu | hu
      · exact Or.inl (ha.eq_one_of_isUnit hu)
      · right
        rw [hb, hbm.eq_one_of_isUnit hu, mul_one]
    · rintro (rfl | rfl)
      · exact ⟨monic_one, one_dvd _⟩
      · exact ⟨hp, dvd_rfl⟩
  rw [vonMangoldt, h, Finset.sum_pair hirr.ne_one.symm, moebius_one]
  simp

end

end LegendrePoly

#print axioms LegendrePoly.sum_vonMangoldt_block
#print axioms LegendrePoly.sum_M_eq_zero
#print axioms LegendrePoly.isMoebius_moebius
#print axioms LegendrePoly.sum_vonMangoldt_blockF
#print axioms LegendrePoly.vonMangoldt_irreducible
