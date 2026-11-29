import LegendrePoly.Common.BuchstabBound

/-!
# Selberg's full sums from below: smooth polynomials

Claim C-065 (`common/CLAIMS.md`). A step of the proof of `ThreeFactorsPositivity`
(`Targets.lean`); Lemma 7.2 of `three_factors/docs/proof.md`.

For a finite set `S` of monic irreducible polynomials, `Fs S ξ` is the sum of `1/|n|` over the monic `n` of
degree at most `ξ` all of whose irreducible factors lie in `S`. Then

    Fs S ξ ≤ G(ξ; S)                                           (`Fs_le_G`),

by induction on `S`, one prime at a time: with `n = P * n₁` for the `n` divisible by `P`,
`Fs (S ∪ {P}) ξ = Fs S ξ + Fs (S ∪ {P}) (ξ - deg P) / |P|`, hence
`Fs (S ∪ {P}) ξ ≤ Fs S ξ + Fs S (ξ - deg P) / (|P| - 1)`, and `G` satisfies the same with `≥`.

For `S` the irreducible polynomials of degree at most `z`: a monic polynomial of degree `j` that is not counted
has an irreducible factor of some degree `i` with `z < i ≤ j`, so at least
`q ^ j - ∑_{z < i ≤ j} π(i) q ^ (j - i)` are counted (`G_irrLE_ge`).
-/

namespace LegendrePoly

open Polynomial Finset UniqueFactorizationMonoid

open scoped Classical

noncomputable section

section abstract

variable {ι : Type*} [DecidableEq ι]

/-- Adding a prime `p` to `S` adds to `G` at least `g(p)` times the sum for the remaining degree. -/
theorem G_insert_ge {S : Finset ι} {wt : ι → ℝ} {p : ι} (hp : p ∉ S) (hwt : ∀ i ∈ insert p S, 1 < wt i)
    (dg : ι → ℕ) (ξ : ℕ) :
    SelbergExact.G S wt dg ξ +
        (if dg p ≤ ξ then (wt p - 1)⁻¹ * SelbergExact.G S wt dg (ξ - dg p) else 0) ≤
      SelbergExact.G (insert p S) wt dg ξ := by
  have hnonneg : ∀ T ∈ SelbergExact.adm (insert p S) dg ξ, 0 ≤ SelbergExact.gg wt T := fun T hT =>
    SelbergExact.gg_nonneg hwt (SelbergExact.mem_adm.1 hT).1
  have hA : SelbergExact.adm S dg ξ ⊆ SelbergExact.adm (insert p S) dg ξ := by
    intro T hT
    rw [SelbergExact.mem_adm] at hT ⊢
    exact ⟨hT.1.trans (Finset.subset_insert p S), hT.2⟩
  by_cases h : dg p ≤ ξ
  · rw [SelbergExact.ite_pos' h]
    have hB : (SelbergExact.adm S dg (ξ - dg p)).image (insert p) ⊆ SelbergExact.adm (insert p S) dg ξ := by
      intro T hT
      obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hT
      rw [SelbergExact.mem_adm] at hT' ⊢
      refine ⟨Finset.insert_subset_insert p hT'.1, ?_⟩
      rw [Finset.sum_insert (fun hpT => hp (hT'.1 hpT))]
      omega
    have hdisj : Disjoint (SelbergExact.adm S dg ξ) ((SelbergExact.adm S dg (ξ - dg p)).image (insert p)) := by
      rw [Finset.disjoint_left]
      intro T hT hT2
      obtain ⟨T', _, rfl⟩ := Finset.mem_image.1 hT2
      exact hp ((SelbergExact.mem_adm.1 hT).1 (Finset.mem_insert_self p T'))
    have hinj : ∀ x ∈ SelbergExact.adm S dg (ξ - dg p), ∀ y ∈ SelbergExact.adm S dg (ξ - dg p),
        insert p x = insert p y → x = y := by
      intro x hx y hy hxy
      have hpx : p ∉ x := fun h' => hp ((SelbergExact.mem_adm.1 hx).1 h')
      have hpy : p ∉ y := fun h' => hp ((SelbergExact.mem_adm.1 hy).1 h')
      rw [← Finset.erase_insert hpx, ← Finset.erase_insert hpy, hxy]
    have hsumB : ∑ T ∈ (SelbergExact.adm S dg (ξ - dg p)).image (insert p), SelbergExact.gg wt T =
        (wt p - 1)⁻¹ * SelbergExact.G S wt dg (ξ - dg p) := by
      rw [Finset.sum_image hinj]
      unfold SelbergExact.G
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hpT : p ∉ T := fun h' => hp ((SelbergExact.mem_adm.1 hT).1 h')
      unfold SelbergExact.gg
      rw [Finset.prod_insert hpT]
    have hunion := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hA hB)
      (fun T hT _ => hnonneg T hT)
    rw [Finset.sum_union hdisj, hsumB] at hunion
    exact hunion
  · rw [SelbergExact.ite_neg' h, add_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg hA (fun T hT _ => hnonneg T hT)

end abstract

variable {F : Type*} [Field F] [Fintype F]

/-- The monic polynomials of degree at most `ξ` all of whose normalized factors lie in `S`. -/
def smoothSet (S : Finset F[X]) (ξ : ℕ) : Finset F[X] :=
  (monicsLE ξ).filter (fun n => ∀ P ∈ normalizedFactors n, P ∈ S)

/-- The sum of `1/|n|` over them. -/
def Fs (S : Finset F[X]) (ξ : ℕ) : ℝ := ∑ n ∈ smoothSet S ξ, (nm n)⁻¹

theorem mem_smoothSet {S : Finset F[X]} {ξ : ℕ} {n : F[X]} :
    n ∈ smoothSet S ξ ↔ n.Monic ∧ n.natDegree ≤ ξ ∧ ∀ P ∈ normalizedFactors n, P ∈ S := by
  simp only [smoothSet, Finset.mem_filter, mem_monicsLE, and_assoc]

theorem nm_pos (n : F[X]) : 0 < nm n := by
  unfold nm
  have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  positivity

theorem Fs_nonneg (S : Finset F[X]) (ξ : ℕ) : 0 ≤ Fs S ξ :=
  Finset.sum_nonneg fun n _ => (inv_pos.2 (nm_pos n)).le

theorem Fs_mono (S : Finset F[X]) {ξ ξ' : ℕ} (h : ξ ≤ ξ') : Fs S ξ ≤ Fs S ξ' := by
  unfold Fs
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => (inv_pos.2 (nm_pos n)).le)
  intro n hn
  rw [mem_smoothSet] at hn ⊢
  exact ⟨hn.1, hn.2.1.trans h, hn.2.2⟩

omit [Fintype F] in
/-- A monic irreducible `P` is a normalized factor of a monic `n` exactly when it divides it. -/
theorem mem_normalizedFactors_monic {P n : F[X]} (hP : P.Monic) (hPi : Irreducible P) (hn : n ≠ 0) :
    P ∈ normalizedFactors n ↔ P ∣ n := by
  rw [mem_normalizedFactors_iff' hn]
  exact ⟨fun h => h.2.2, fun h => ⟨hPi, hP.normalize_eq_self, h⟩⟩

/-- The members of the new set are the old ones and `P` times the new ones of lower degree. -/
theorem smoothSet_insert {S : Finset F[X]} {P : F[X]} (hP : P.Monic) (hPi : Irreducible P) (hPS : P ∉ S)
    {ξ : ℕ} (hd : P.natDegree ≤ ξ) :
    smoothSet (insert P S) ξ =
      smoothSet S ξ ∪ (smoothSet (insert P S) (ξ - P.natDegree)).image (fun n₁ => P * n₁) := by
  ext n
  rw [Finset.mem_union, Finset.mem_image, mem_smoothSet, mem_smoothSet]
  constructor
  · rintro ⟨hn, hdeg, hfac⟩
    by_cases hdiv : P ∣ n
    · right
      obtain ⟨n₁, rfl⟩ := hdiv
      have hn₁ : n₁.Monic := hP.of_mul_monic_left hn
      have hdeg' : (P * n₁).natDegree = P.natDegree + n₁.natDegree := hP.natDegree_mul hn₁
      refine ⟨n₁, mem_smoothSet.2 ⟨hn₁, by omega, fun Q hQ => hfac Q ?_⟩, rfl⟩
      rw [normalizedFactors_mul hP.ne_zero hn₁.ne_zero]
      exact Multiset.mem_add.2 (Or.inr hQ)
    · left
      refine ⟨hn, hdeg, fun Q hQ => ?_⟩
      rcases Finset.mem_insert.1 (hfac Q hQ) with rfl | h
      · exact absurd (dvd_of_mem_normalizedFactors hQ) hdiv
      · exact h
  · rintro (⟨hn, hdeg, hfac⟩ | ⟨n₁, hn₁, rfl⟩)
    · exact ⟨hn, hdeg, fun Q hQ => Finset.mem_insert_of_mem (hfac Q hQ)⟩
    · rw [mem_smoothSet] at hn₁
      have hdeg' : (P * n₁).natDegree = P.natDegree + n₁.natDegree := hP.natDegree_mul hn₁.1
      refine ⟨hP.mul hn₁.1, by omega, fun Q hQ => ?_⟩
      rw [normalizedFactors_mul hP.ne_zero hn₁.1.ne_zero, normalizedFactors_irreducible hPi,
        hP.normalize_eq_self, Multiset.mem_add, Multiset.mem_singleton] at hQ
      rcases hQ with rfl | hQ
      · exact Finset.mem_insert_self _ _
      · exact hn₁.2.2 Q hQ

/-- The recurrence for the sum when a prime is added. -/
theorem Fs_insert {S : Finset F[X]} {P : F[X]} (hP : P.Monic) (hPi : Irreducible P) (hPS : P ∉ S) (ξ : ℕ) :
    Fs (insert P S) ξ =
      Fs S ξ + (if P.natDegree ≤ ξ then (nm P)⁻¹ * Fs (insert P S) (ξ - P.natDegree) else 0) := by
  by_cases hd : P.natDegree ≤ ξ
  · rw [SelbergExact.ite_pos' hd]
    unfold Fs
    rw [smoothSet_insert hP hPi hPS hd]
    have hdisj : Disjoint (smoothSet S ξ)
        ((smoothSet (insert P S) (ξ - P.natDegree)).image (fun n₁ => P * n₁)) := by
      rw [Finset.disjoint_left]
      intro n hn hn2
      obtain ⟨n₁, _, rfl⟩ := Finset.mem_image.1 hn2
      rw [mem_smoothSet] at hn
      exact hPS (hn.2.2 P ((mem_normalizedFactors_monic hP hPi hn.1.ne_zero).2 (Dvd.intro _ rfl)))
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ hP.ne_zero h),
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
    have hn₁m := (mem_smoothSet.1 hn₁).1
    unfold nm
    rw [hP.natDegree_mul hn₁m, pow_add, mul_inv]
  · rw [SelbergExact.ite_neg' hd, add_zero]
    unfold Fs
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    rw [mem_smoothSet, mem_smoothSet]
    constructor
    · rintro ⟨hn, hdeg, hfac⟩
      refine ⟨hn, hdeg, fun Q hQ => ?_⟩
      rcases Finset.mem_insert.1 (hfac Q hQ) with rfl | h
      · have := natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hQ) hn.ne_zero
        omega
      · exact h
    · rintro ⟨hn, hdeg, hfac⟩
      exact ⟨hn, hdeg, fun Q hQ => Finset.mem_insert_of_mem (hfac Q hQ)⟩

/-- The recurrence as an inequality in terms of the old sum only. -/
theorem Fs_insert_le {S : Finset F[X]} {P : F[X]} (hP : P.Monic) (hPi : Irreducible P) (hPS : P ∉ S) :
    ∀ ξ : ℕ, Fs (insert P S) ξ ≤
      Fs S ξ + (if P.natDegree ≤ ξ then (nm P - 1)⁻¹ * Fs S (ξ - P.natDegree) else 0) := by
  have h1 : 1 < nm P := one_lt_nm hPi
  have hdpos : 1 ≤ P.natDegree := hPi.natDegree_pos
  intro ξ
  induction ξ using Nat.strong_induction_on with
  | _ ξ ih =>
    rw [Fs_insert hP hPi hPS ξ]
    by_cases hd : P.natDegree ≤ ξ
    · rw [SelbergExact.ite_pos' hd, SelbergExact.ite_pos' hd]
      have hlt : ξ - P.natDegree < ξ := by omega
      have h2 := ih (ξ - P.natDegree) hlt
      have h3 : (if P.natDegree ≤ ξ - P.natDegree then
          (nm P - 1)⁻¹ * Fs S (ξ - P.natDegree - P.natDegree) else 0) ≤
          (nm P - 1)⁻¹ * Fs S (ξ - P.natDegree) := by
        have hinv : 0 ≤ (nm P - 1)⁻¹ := inv_nonneg.2 (by linarith)
        split_ifs
        · exact mul_le_mul_of_nonneg_left (Fs_mono S (Nat.sub_le _ _)) hinv
        · exact mul_nonneg hinv (Fs_nonneg S _)
      have h4 : Fs (insert P S) (ξ - P.natDegree) ≤
          Fs S (ξ - P.natDegree) + (nm P - 1)⁻¹ * Fs S (ξ - P.natDegree) := by linarith
      have hnm0 : (0 : ℝ) < nm P := by linarith
      have h5 : (nm P)⁻¹ * (Fs S (ξ - P.natDegree) + (nm P - 1)⁻¹ * Fs S (ξ - P.natDegree)) =
          (nm P - 1)⁻¹ * Fs S (ξ - P.natDegree) := by
        have hne : nm P - 1 ≠ 0 := by linarith
        field_simp
        ring
      have h6 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hnm0.le)
      rw [h5] at h6
      linarith
    · rw [SelbergExact.ite_neg' hd, SelbergExact.ite_neg' hd]

/-- **Selberg's sum is at least the sum of `1/|n|` over the smooth polynomials** (`three_factors/docs/proof.md`, Lemma 7.2). -/
theorem Fs_le_G (S : Finset F[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    ∀ ξ : ℕ, Fs S ξ ≤ SelbergExact.G S nm (fun P => P.natDegree) ξ := by
  induction S using Finset.induction_on with
  | empty =>
    intro ξ
    have hset : smoothSet (∅ : Finset F[X]) ξ = {1} := by
      ext n
      rw [mem_smoothSet, Finset.mem_singleton]
      constructor
      · rintro ⟨hn, _, hfac⟩
        have hempty : normalizedFactors n = 0 := Multiset.eq_zero_of_forall_notMem fun P hP => by
          simpa using hfac P hP
        have := (normalizedFactors_monic hn).2
        rw [hempty, Multiset.prod_zero] at this
        exact this.symm
      · rintro rfl
        exact ⟨monic_one, by simp, by simp⟩
    have hadm : SelbergExact.adm (∅ : Finset F[X]) (fun P => P.natDegree) ξ = {∅} := by
      ext T
      rw [SelbergExact.mem_adm, Finset.mem_singleton, Finset.subset_empty]
      constructor
      · exact fun h => h.1
      · rintro rfl
        exact ⟨rfl, by simp⟩
    have hG : SelbergExact.G (∅ : Finset F[X]) nm (fun P => P.natDegree) ξ = 1 := by
      unfold SelbergExact.G
      rw [hadm, Finset.sum_singleton]
      simp [SelbergExact.gg]
    unfold Fs
    rw [hset, hG]
    simp [nm]
  | insert P S hPS ih =>
    intro ξ
    have hP := hS P (Finset.mem_insert_self P S)
    have hS' : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q := fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    have hwt : ∀ Q ∈ insert P S, 1 < nm Q := fun Q hQ => one_lt_nm (hS Q hQ).2
    have h1 := Fs_insert_le hP.1 hP.2 hPS ξ
    have h2 := G_insert_ge hPS hwt (fun P : F[X] => P.natDegree) ξ
    have h3 := ih hS' ξ
    have hinv : 0 ≤ (nm P - 1)⁻¹ := inv_nonneg.2 (by linarith [one_lt_nm hP.2])
    have h4 : (if P.natDegree ≤ ξ then (nm P - 1)⁻¹ * Fs S (ξ - P.natDegree) else 0) ≤
        (if P.natDegree ≤ ξ then
          (nm P - 1)⁻¹ * SelbergExact.G S nm (fun P => P.natDegree) (ξ - P.natDegree) else 0) := by
      split_ifs
      · exact mul_le_mul_of_nonneg_left (ih hS' _) hinv
      · exact le_rfl
    linarith

/-- The monic polynomials of degree exactly `j` all of whose normalized factors have degree at most `z`. -/
def smoothDeg (z j : ℕ) : Finset F[X] :=
  (monics j).filter (fun n => ∀ P ∈ normalizedFactors n, P ∈ irrLE (F := F) z)

theorem mem_smoothDeg {z j : ℕ} {n : F[X]} :
    n ∈ smoothDeg z j ↔ n.Monic ∧ n.natDegree = j ∧ ∀ P ∈ normalizedFactors n, P ∈ irrLE (F := F) z := by
  simp only [smoothDeg, Finset.mem_filter, mem_monics, and_assoc]

/-- The monic polynomials of degree `j` with an irreducible factor of degree above `z` are at most
`∑_{z < i ≤ j} π(i) q ^ (j - i)`; so at least `q ^ j` minus that many have none. -/
theorem card_smooth_ge (z j : ℕ) :
    (Fintype.card F : ℝ) ^ j -
        ∑ i ∈ Finset.Icc (z + 1) j, (primeCount F i : ℝ) * (Fintype.card F : ℝ) ^ (j - i) ≤
      ((smoothDeg (F := F) z j).card : ℝ) := by
  set N := smoothDeg (F := F) z j with hN
  set B := monics (F := F) j \ smoothDeg (F := F) z j with hB
  have hNsub : N ⊆ monics (F := F) j := fun n hn => mem_monics.2 ⟨(mem_smoothDeg.1 hn).1, (mem_smoothDeg.1 hn).2.1⟩
  have hsplit : N.card + B.card = Fintype.card F ^ j := by
    rw [hB, ← card_monics (F := F) j, add_comm]
    exact Finset.card_sdiff_add_card_eq_card hNsub
  have hsub : B ⊆ (Finset.Icc (z + 1) j).biUnion (fun i =>
      (irr (F := F) i).biUnion (fun P => (monics (F := F) j).filter (fun n => P ∣ n))) := by
    intro n hn
    rw [hB, Finset.mem_sdiff] at hn
    obtain ⟨hnm, hnotN⟩ := hn
    have hnmon := mem_monics.1 hnm
    have hnot : ¬∀ P ∈ normalizedFactors n, P ∈ irrLE (F := F) z := fun hall =>
      hnotN (mem_smoothDeg.2 ⟨hnmon.1, hnmon.2, hall⟩)
    push Not at hnot
    obtain ⟨P, hPfac, hPnot⟩ := hnot
    obtain ⟨hPm, hPi⟩ := (normalizedFactors_monic hnmon.1).1 P hPfac
    have hdiv := dvd_of_mem_normalizedFactors hPfac
    have hle := natDegree_le_of_dvd hdiv hnmon.1.ne_zero
    have hgt : z < P.natDegree := by
      by_contra hcon
      exact hPnot (mem_irrLE.2 ⟨hPm, not_lt.1 hcon, hPi⟩)
    rw [Finset.mem_biUnion]
    refine ⟨P.natDegree, Finset.mem_Icc.2 ⟨hgt, by omega⟩, ?_⟩
    rw [Finset.mem_biUnion]
    exact ⟨P, mem_irr.2 ⟨hPm, rfl, hPi⟩, Finset.mem_filter.2 ⟨hnm, hdiv⟩⟩
  have hcardB : B.card ≤ ∑ i ∈ Finset.Icc (z + 1) j, primeCount F i * Fintype.card F ^ (j - i) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun i hi => ?_
    have hij := (Finset.mem_Icc.1 hi).2
    refine Finset.card_biUnion_le.trans ?_
    have hc : ∀ P ∈ irr (F := F) i, ((monics (F := F) j).filter (fun n => P ∣ n)).card =
        Fintype.card F ^ (j - i) := fun P hP =>
      card_filter_dvd_monics (mem_irr.1 hP).1 (mem_irr.1 hP).2.1 hij
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
    rfl
  have h1 : (N.card : ℝ) + (B.card : ℝ) = (Fintype.card F : ℝ) ^ j := by exact_mod_cast hsplit
  have h2 : (B.card : ℝ) ≤ ∑ i ∈ Finset.Icc (z + 1) j, (primeCount F i : ℝ) * (Fintype.card F : ℝ) ^ (j - i) := by
    exact_mod_cast hcardB
  linarith

/-- The sum over the smooth polynomials, degree by degree. -/
theorem Fs_irrLE_ge (z ξ : ℕ) :
    ∑ j ∈ Finset.range (ξ + 1),
        max 0 (1 - ∑ i ∈ Finset.Icc (z + 1) j, (primeCount F i : ℝ) / (Fintype.card F : ℝ) ^ i) ≤
      Fs (irrLE (F := F) z) ξ := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  unfold Fs
  have hmaps : ∀ n ∈ smoothSet (irrLE (F := F) z) ξ, n.natDegree ∈ Finset.range (ξ + 1) := by
    intro n hn
    rw [Finset.mem_range]
    have := (mem_smoothSet.1 hn).2.1
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjξ : j ≤ ξ := by
    have := Finset.mem_range.1 hj
    omega
  have hfib : (smoothSet (irrLE (F := F) z) ξ).filter (fun n => n.natDegree = j) = smoothDeg (F := F) z j := by
    ext n
    simp only [Finset.mem_filter, mem_smoothSet, mem_smoothDeg]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, h4⟩
      exact ⟨h1, h4, h3⟩
    · rintro ⟨h1, h4, h3⟩
      exact ⟨⟨h1, by omega, h3⟩, h4⟩
  rw [hfib]
  have hterm : ∀ n ∈ smoothDeg (F := F) z j, (nm n)⁻¹ = ((Fintype.card F : ℝ) ^ j)⁻¹ := by
    intro n hn
    unfold nm
    rw [(mem_smoothDeg.1 hn).2.1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcount := card_smooth_ge (F := F) z j
  have hqj : (0 : ℝ) < (Fintype.card F : ℝ) ^ j := by positivity
  have hrew : (1 - ∑ i ∈ Finset.Icc (z + 1) j, (primeCount F i : ℝ) / (Fintype.card F : ℝ) ^ i) =
      ((Fintype.card F : ℝ) ^ j -
        ∑ i ∈ Finset.Icc (z + 1) j, (primeCount F i : ℝ) * (Fintype.card F : ℝ) ^ (j - i)) *
          ((Fintype.card F : ℝ) ^ j)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hqj.ne', Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij := (Finset.mem_Icc.1 hi).2
    rw [pow_sub₀ _ hq.ne' hij]
    field_simp
  rw [max_le_iff]
  constructor
  · positivity
  · rw [hrew]
    exact mul_le_mul_of_nonneg_right hcount (inv_nonneg.2 hqj.le)

/-- The lower bound for Selberg's sum that depends on `z` and `ξ` only (`three_factors/docs/proof.md`, Lemma 7.2):
`∑_{j ≤ ξ} max(0, 1 - ∑_{z < i ≤ j} 1/i)`. -/
def gam1 (z ξ : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (ξ + 1), max 0 (1 - ∑ i ∈ Finset.Icc (z + 1) j, (1 : ℝ) / i)

/-- **Selberg's sum over the irreducible polynomials of degree at most `z`, from below.** -/
theorem gam1_le_G (z ξ : ℕ) :
    gam1 z ξ ≤ SelbergExact.G (irrLE (F := F) z) nm (fun P => P.natDegree) ξ := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  refine le_trans ?_ ((Fs_irrLE_ge (F := F) z ξ).trans
    (Fs_le_G _ (fun P hP => ⟨(mem_irrLE.1 hP).1, (mem_irrLE.1 hP).2.2⟩) ξ))
  unfold gam1
  refine Finset.sum_le_sum fun j _ => max_le_max le_rfl ?_
  have hsum : ∑ i ∈ Finset.Icc (z + 1) j, (primeCount F i : ℝ) / (Fintype.card F : ℝ) ^ i ≤
      ∑ i ∈ Finset.Icc (z + 1) j, (1 : ℝ) / i := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 : 1 ≤ i := by
      have := (Finset.mem_Icc.1 hi).1
      omega
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
    have hle : ((i * primeCount F i : ℕ) : ℝ) ≤ ((Fintype.card F ^ i : ℕ) : ℝ) := by
      exact_mod_cast mul_primeCount_le (F := F) i hi1
    push_cast at hle
    rw [div_le_div_iff₀ (by positivity) hi0]
    linarith
  linarith

end

/-! The axioms used: the standard three only. -/
#print axioms Fs_le_G
#print axioms gam1_le_G

end LegendrePoly
