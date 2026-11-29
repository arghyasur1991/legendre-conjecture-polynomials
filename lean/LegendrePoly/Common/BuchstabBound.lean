import LegendrePoly.Common.PrimeCount
import LegendrePoly.Common.SelbergTail

/-!
# Buchstab's sum against the product over the primes

Claim C-064 (`common/CLAIMS.md`). A step of the proof of `ThreeFactorsPositivity`
(`Targets.lean`).

`primeList z` lists the monic irreducible polynomials of degree at most `z`, by increasing degree, and
`Vq F z = ∏ (1 - 1/|P|)` over them. If, for each degree `k ≤ z`, the number `Θ k < 1` is at least
`∏_{deg P ≤ k} (1 + (v ^ deg P - 1) / |P|) / v ^ (⌊(m - k)/2⌋ + 1)` for some `v ≥ 1`, then

    buchSum (buchBound m) [] (primeList z) ≤ q ^ m * ∑_{k = 1}^{z} (Vq (k - 1) - Vq k) / (1 - Θ k).

Each term of Buchstab's sum is `q ^ (m - k) / G`; by `SelbergExact.one_sub_le_VV_mul_G` it is at most
`q ^ m * (V before P - V after P) / (1 - Θ k)`, and the differences of `V` telescope inside each degree.
-/

namespace LegendrePoly

open Polynomial Finset

open scoped Classical

noncomputable section

section abstract

variable {ι : Type*}

theorem buchSum_append (g : ι → List ι → ℝ) :
    ∀ (l₁ l₂ e : List ι), buchSum g e (l₁ ++ l₂) = buchSum g e l₁ + buchSum g (e ++ l₁) l₂
  | [], l₂, e => by simp [buchSum]
  | p :: l₁, l₂, e => by
    have h := buchSum_append g l₁ l₂ (e ++ [p])
    have h2 : e ++ [p] ++ l₁ = e ++ p :: l₁ := by simp
    simp only [List.cons_append, buchSum]
    rw [h, h2]
    ring

/-- If every term of one sum is at most the corresponding term of another, so are the sums. -/
theorem buchSum_le_buchSum (g g' : ι → List ι → ℝ) :
    ∀ (l e : List ι),
      (∀ (l₁ l₂ : List ι) (p : ι), l = l₁ ++ p :: l₂ → g p (e ++ l₁) ≤ g' p (e ++ l₁)) →
      buchSum g e l ≤ buchSum g' e l := by
  intro l
  induction l with
  | nil =>
    intro e _
    simp [buchSum]
  | cons p l ih =>
    intro e H
    have h1 := H [] l p rfl
    rw [List.append_nil] at h1
    have h2 := ih (e ++ [p]) (fun l₁ l₂ p' hl => by
      have := H (p :: l₁) l₂ p' (by rw [hl]; rfl)
      rwa [List.append_cons] at this)
    simp only [buchSum]
    linarith

theorem buchSum_const_mul (c : ℝ) (g : ι → List ι → ℝ) :
    ∀ (l e : List ι), buchSum (fun p e' => c * g p e') e l = c * buchSum g e l := by
  intro l
  induction l with
  | nil =>
    intro e
    simp [buchSum]
  | cons p l ih =>
    intro e
    simp only [buchSum]
    rw [ih (e ++ [p])]
    ring

/-- A sum of differences along the list telescopes. -/
theorem buchSum_telescope (φ : List ι → ℝ) :
    ∀ (l e : List ι), buchSum (fun p e' => φ e' - φ (e' ++ [p])) e l = φ e - φ (e ++ l) := by
  intro l
  induction l with
  | nil =>
    intro e
    simp [buchSum]
  | cons p l ih =>
    intro e
    simp only [buchSum]
    rw [ih (e ++ [p]), List.append_cons e p l]
    ring

theorem one_le_prod_of_one_le {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction f (fun x => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl h

theorem prod_le_prod_of_subset_of_one_le_real [DecidableEq ι] {s t : Finset ι} {f : ι → ℝ} (hst : s ⊆ t)
    (h : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := one_le_prod_of_one_le fun i hi => h i (Finset.mem_sdiff.1 hi).1
  have h2 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => by linarith [h i (hst hi)]
  nlinarith

variable [DecidableEq ι]

/-- **One block of Buchstab's sum.** `e` is the part of the list already used, `b` the block. If every term of
the block is at most `(X / wt p) / G(ξ; the elements before p)`, and Rankin's quantity for the whole of
`e ++ b` is at most `Θ < 1`, then the block is at most `X / (1 - Θ)` times the drop of `VV` across it. -/
theorem buchSum_block_le (wt : ι → ℝ) (dg : ι → ℕ) (ξ : ℕ) {X Θ v : ℝ} (hX : 0 ≤ X) (hΘ1 : Θ < 1)
    (hv : 1 ≤ v) (g : ι → List ι → ℝ) (e b : List ι) (hnd : (e ++ b).Nodup)
    (hwt : ∀ i ∈ e ++ b, 1 < wt i)
    (hΘ : (∏ i ∈ (e ++ b).toFinset, (1 + (v ^ dg i - 1) / wt i)) / v ^ (ξ + 1) ≤ Θ)
    (hg : ∀ (l₁ l₂ : List ι) (p : ι), b = l₁ ++ p :: l₂ →
      g p (e ++ l₁) ≤ X / wt p / SelbergExact.G (e ++ l₁).toFinset wt dg ξ) :
    buchSum g e b ≤
      X / (1 - Θ) * (SelbergExact.VV e.toFinset wt - SelbergExact.VV (e ++ b).toFinset wt) := by
  have hv0 : 0 < v := by linarith
  have h1Θ : 0 < 1 - Θ := by linarith
  have hterm : ∀ (l₁ l₂ : List ι) (p : ι), b = l₁ ++ p :: l₂ →
      g p (e ++ l₁) ≤ X / (1 - Θ) *
        (SelbergExact.VV (e ++ l₁).toFinset wt - SelbergExact.VV (e ++ l₁ ++ [p]).toFinset wt) := by
    intro l₁ l₂ p hsplit
    refine (hg l₁ l₂ p hsplit).trans ?_
    have hmemE : ∀ i ∈ (e ++ l₁).toFinset, i ∈ e ++ b := by
      intro i hi
      rw [List.mem_toFinset, List.mem_append] at hi
      rw [hsplit, List.mem_append, List.mem_append]
      rcases hi with hi | hi
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
    have hpmem : p ∈ e ++ b := by
      rw [hsplit]; simp
    have hwtE : ∀ i ∈ (e ++ l₁).toFinset, 1 < wt i := fun i hi => hwt i (hmemE i hi)
    have hpnot : p ∉ (e ++ l₁).toFinset := by
      rw [List.mem_toFinset]
      have hnd2 : (e ++ l₁ ++ p :: l₂).Nodup := by
        rw [List.append_assoc]
        rw [hsplit] at hnd
        exact hnd
      have hdisj := List.disjoint_of_nodup_append hnd2
      intro hp
      exact hdisj hp (by simp)
    have hsub : (e ++ l₁).toFinset ⊆ (e ++ b).toFinset := fun i hi => List.mem_toFinset.2 (hmemE i hi)
    have hone : ∀ i ∈ (e ++ b).toFinset, 1 ≤ 1 + (v ^ dg i - 1) / wt i := by
      intro i hi
      have hw := hwt i (List.mem_toFinset.1 hi)
      have hp1 : 1 ≤ v ^ dg i := one_le_pow₀ hv
      have : 0 ≤ (v ^ dg i - 1) / wt i := div_nonneg (by linarith) (by linarith)
      linarith
    have hprod := prod_le_prod_of_subset_of_one_le_real hsub hone
    have hpow : 0 < v ^ (ξ + 1) := by positivity
    have hθE : (∏ i ∈ (e ++ l₁).toFinset, (1 + (v ^ dg i - 1) / wt i)) / v ^ (ξ + 1) ≤ Θ :=
      (div_le_div_of_nonneg_right hprod hpow.le).trans hΘ
    have hsel := SelbergExact.one_sub_le_VV_mul_G hwtE dg ξ hv
    have hVG : 1 - Θ ≤ SelbergExact.VV (e ++ l₁).toFinset wt *
        SelbergExact.G (e ++ l₁).toFinset wt dg ξ := by linarith
    have hV := SelbergExact.VV_pos hwtE
    have hG := SelbergExact.G_pos hwtE dg ξ
    have hwp : 0 < wt p := by linarith [hwt p hpmem]
    have hVins : SelbergExact.VV (e ++ l₁ ++ [p]).toFinset wt =
        SelbergExact.VV (e ++ l₁).toFinset wt * (1 - (wt p)⁻¹) := by
      unfold SelbergExact.VV
      rw [List.toFinset_append, show ([p] : List ι).toFinset = {p} by simp,
        Finset.union_comm, ← Finset.insert_eq, Finset.prod_insert hpnot, mul_comm]
    have hdiff : SelbergExact.VV (e ++ l₁).toFinset wt -
        SelbergExact.VV (e ++ l₁).toFinset wt * (1 - (wt p)⁻¹) =
        SelbergExact.VV (e ++ l₁).toFinset wt / wt p := by
      field_simp
      ring
    rw [hVins, hdiff]
    have h1 : 1 / SelbergExact.G (e ++ l₁).toFinset wt dg ξ ≤
        SelbergExact.VV (e ++ l₁).toFinset wt / (1 - Θ) := by
      rw [div_le_div_iff₀ hG h1Θ]
      linarith
    calc X / wt p / SelbergExact.G (e ++ l₁).toFinset wt dg ξ
        = X / wt p * (1 / SelbergExact.G (e ++ l₁).toFinset wt dg ξ) := by ring
      _ ≤ X / wt p * (SelbergExact.VV (e ++ l₁).toFinset wt / (1 - Θ)) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hX hwp.le)
      _ = X / (1 - Θ) * (SelbergExact.VV (e ++ l₁).toFinset wt / wt p) := by ring
  have hle := buchSum_le_buchSum g
    (fun p e' => X / (1 - Θ) *
      (SelbergExact.VV e'.toFinset wt - SelbergExact.VV (e' ++ [p]).toFinset wt)) b e hterm
  rw [buchSum_const_mul, buchSum_telescope (fun e' => SelbergExact.VV e'.toFinset wt)] at hle
  exact hle

end abstract

variable {F : Type*} [Field F] [Fintype F]

/-- The monic irreducible polynomials of degree at most `z`, listed by increasing degree. -/
def primeList : ℕ → List F[X]
  | 0 => []
  | k + 1 => primeList k ++ (irr (F := F) (k + 1)).toList

theorem mem_primeList {P : F[X]} : ∀ {z : ℕ}, P ∈ primeList z ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ z
  | 0 => by
    simp only [primeList, List.not_mem_nil, false_iff]
    rintro ⟨_, hirr, hdeg⟩
    have := hirr.natDegree_pos
    omega
  | z + 1 => by
    simp only [primeList, List.mem_append, Finset.mem_toList, mem_irr]
    rw [mem_primeList (z := z)]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, by omega⟩
      · exact ⟨h1, h3, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases h : P.natDegree ≤ z
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, by omega, h2⟩

theorem nodup_primeList : ∀ z : ℕ, (primeList (F := F) z).Nodup
  | 0 => by simp [primeList]
  | z + 1 => by
    simp only [primeList]
    refine List.Nodup.append (nodup_primeList z) (Finset.nodup_toList _) ?_
    intro P hP hP'
    have h1 := (mem_primeList.1 hP).2.2
    have h2 := (mem_irr.1 (Finset.mem_toList.1 hP')).2.1
    omega

theorem toFinset_primeList (z : ℕ) : (primeList (F := F) z).toFinset = irrLE z := by
  ext P
  rw [List.mem_toFinset, mem_primeList, mem_irrLE]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h3, h2⟩
  · rintro ⟨h1, h3, h2⟩
    exact ⟨h1, h2, h3⟩

/-- `V(z)`: the product of `1 - 1/|P|` over the monic irreducible `P` of degree at most `z`. -/
def Vq (F : Type*) [Field F] [Fintype F] (z : ℕ) : ℝ := SelbergExact.VV (irrLE (F := F) z) nm

theorem one_lt_nm {P : F[X]} (hirr : Irreducible P) : 1 < nm P := by
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  exact one_lt_pow₀ hq hirr.natDegree_pos.ne'

/-- **Buchstab's sum for the primes of degree at most `z`.** -/
theorem buchSum_primeList_le {m : ℕ} (Θ v : ℕ → ℝ) :
    ∀ z : ℕ, z ≤ m →
      (∀ k ∈ Finset.Icc 1 z, Θ k < 1 ∧ 1 ≤ v k ∧
        (∏ P ∈ irrLE (F := F) k, (1 + ((v k) ^ P.natDegree - 1) / nm P)) / (v k) ^ ((m - k) / 2 + 1) ≤ Θ k) →
      buchSum (buchBound (F := F) m) [] (primeList z) ≤
        (Fintype.card F : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 z, (Vq F (k - 1) - Vq F k) / (1 - Θ k) := by
  intro z
  induction z with
  | zero =>
    intro _ _
    simp [primeList, buchSum]
  | succ z ih =>
    intro hzm H
    have hq : (0 : ℝ) < Fintype.card F := by
      have : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
      linarith
    have ih' := ih (by omega) (fun k hk => H k (by
      rw [Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, by omega⟩))
    obtain ⟨hΘ1, hv, hΘ⟩ := H (z + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    have hsplit : primeList (F := F) (z + 1) = primeList z ++ (irr (F := F) (z + 1)).toList := rfl
    rw [hsplit, buchSum_append, List.nil_append]
    have hblock := buchSum_block_le (ι := F[X]) nm (fun P => P.natDegree) ((m - (z + 1)) / 2)
      (X := (Fintype.card F : ℝ) ^ m) (Θ := Θ (z + 1)) (v := v (z + 1)) (by positivity) hΘ1 hv
      (buchBound (F := F) m) (primeList z) (irr (F := F) (z + 1)).toList
      (by rw [← hsplit]; exact nodup_primeList (z + 1))
      (fun P hP => by
        rw [← hsplit] at hP
        exact one_lt_nm (mem_primeList.1 hP).2.1)
      (by rw [← hsplit, toFinset_primeList]; exact hΘ)
      (fun l₁ l₂ P hl => by
        have hPb : P ∈ (irr (F := F) (z + 1)).toList := by rw [hl]; simp
        have hPd := (mem_irr.1 (Finset.mem_toList.1 hPb)).2.1
        unfold buchBound
        rw [hPd]
        have hnm : nm P = (Fintype.card F : ℝ) ^ (z + 1) := by unfold nm; rw [hPd]
        rw [hnm, pow_sub₀ _ hq.ne' hzm]
        exact le_of_eq (by ring))
    rw [← hsplit, toFinset_primeList, toFinset_primeList] at hblock
    rw [Finset.sum_Icc_succ_top (by omega), mul_add]
    have hV : Vq F (z + 1 - 1) = Vq F z := by rw [Nat.add_sub_cancel]
    rw [hV]
    have hrw : (Fintype.card F : ℝ) ^ m * ((Vq F z - Vq F (z + 1)) / (1 - Θ (z + 1))) =
        (Fintype.card F : ℝ) ^ m / (1 - Θ (z + 1)) * (Vq F z - Vq F (z + 1)) := by ring
    rw [hrw]
    have e1 : SelbergExact.VV (irrLE (F := F) z) nm = Vq F z := rfl
    have e2 : SelbergExact.VV (irrLE (F := F) (z + 1)) nm = Vq F (z + 1) := rfl
    rw [e1, e2] at hblock
    linarith

end

/-! The axioms used: the standard three only. -/
#print axioms buchSum_primeList_le

end LegendrePoly
