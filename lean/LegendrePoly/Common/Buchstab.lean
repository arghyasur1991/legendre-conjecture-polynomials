import LegendrePoly.Common.SelbergBlock

/-!
# Buchstab's identity with Selberg's bound for every term: the rough members of a block from below

Claim C-056 (`common/CLAIMS.md`): Lemma 2 of `three_factors/docs/proof.md`.

Let `l` be a list of distinct monic irreducible polynomials of degree at most `m`. The members of a block that
no polynomial of `l` divides are counted from below: sort the others by the first polynomial of `l` that
divides them; the `f` whose first divisor is `P` are among the `f` with `P ∣ f` such that none of the earlier
`Q` divides `f / P`, and Selberg's sieve (`selberg_block`) bounds their number by `q ^ (m - deg P) / G`.

    #{f in the block : no P ∈ l divides f} ≥ q ^ m - ∑_P q ^ (m - deg P) / G(⌊(m - deg P)/2⌋; the Q before P).
-/

namespace LegendrePoly

open Polynomial Finset

open scoped Classical

noncomputable section

section abstract

variable {α ι : Type*}

/-- The elements of `A` hit by no member of the list. -/
def sift (A : Finset α) (hit : α → ι → Prop) (l : List ι) : Finset α :=
  A.filter (fun a => ∀ i ∈ l, ¬hit a i)

/-- The sum of the bounds `g p e`, `p` running through the list and `e` being the part of the list before `p`
(after an initial part `e₀`). -/
def buchSum (g : ι → List ι → ℝ) : List ι → List ι → ℝ
  | _, [] => 0
  | e, p :: l => g p e + buchSum g (e ++ [p]) l

theorem sift_append_singleton (A : Finset α) (hit : α → ι → Prop) (e : List ι) (p : ι) :
    sift A hit (e ++ [p]) = (sift A hit e).filter (fun a => ¬hit a p) := by
  ext a
  simp only [sift, Finset.mem_filter, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨⟨ha, fun i hi => h i (Or.inl hi)⟩, h p (Or.inr rfl)⟩
  · rintro ⟨⟨ha, h⟩, hp⟩
    refine ⟨ha, fun i hi => ?_⟩
    rcases hi with hi | rfl
    · exact h i hi
    · exact hp

/-- **Buchstab's identity as an inequality.** If, for every splitting `l = l₁ ++ p :: l₂`, the number of
elements hit by `p` and by nothing of `e ++ l₁` is at most `g p (e ++ l₁)`, then the number of elements hit by
nothing of `e ++ l` is at least the number hit by nothing of `e`, minus the sum of the bounds. -/
theorem card_sift_ge (A : Finset α) (hit : α → ι → Prop) (g : ι → List ι → ℝ) :
    ∀ (l e : List ι),
      (∀ (l₁ l₂ : List ι) (p : ι), l = l₁ ++ p :: l₂ →
        (((sift A hit (e ++ l₁)).filter (fun a => hit a p)).card : ℝ) ≤ g p (e ++ l₁)) →
      ((sift A hit e).card : ℝ) - buchSum g e l ≤ ((sift A hit (e ++ l)).card : ℝ) := by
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
    have h3 : ((sift A hit (e ++ [p])).card : ℝ) =
        ((sift A hit e).card : ℝ) - (((sift A hit e).filter (fun a => hit a p)).card : ℝ) := by
      rw [sift_append_singleton]
      have := Finset.card_filter_add_card_filter_not (s := sift A hit e) (fun a => hit a p)
      have hc : (((sift A hit e).filter (fun a => hit a p)).card : ℝ) +
          (((sift A hit e).filter (fun a => ¬hit a p)).card : ℝ) = ((sift A hit e).card : ℝ) := by
        exact_mod_cast this
      linarith
    rw [List.append_cons e p l]
    simp only [buchSum]
    linarith

end abstract

variable {F : Type*} [Field F] [Fintype F]

/-- The number of members of a block is `q ^ m`. -/
theorem card_blockF (A₀ : F[X]) (m : ℕ) : (blockF A₀ m).card = Fintype.card F ^ m := by
  have h := card_filter_dvd_blockF (A := A₀) (m := m) (a := 1) (i := 0) monic_one natDegree_one (Nat.zero_le m)
  have hf : (blockF A₀ m).filter (fun f => (1 : F[X]) ∣ f) = blockF A₀ m :=
    Finset.filter_true_of_mem fun f _ => one_dvd f
  rwa [hf, Nat.sub_zero] at h

/-- Selberg's bound for the term of `P` in Buchstab's identity, `e` the polynomials before `P`. -/
def buchBound (m : ℕ) (P : F[X]) (e : List F[X]) : ℝ :=
  (Fintype.card F : ℝ) ^ (m - P.natDegree) /
    SelbergExact.G e.toFinset nm (fun Q => Q.natDegree) ((m - P.natDegree) / 2)

/-- **The members of a block that no polynomial of the list divides, from below** (`three_factors/docs/proof.md`, Lemma 2). -/
theorem rough_count_ge (A₀ : F[X]) {m : ℕ} (l : List F[X])
    (hl : ∀ P ∈ l, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ m) :
    (Fintype.card F : ℝ) ^ m - buchSum (buchBound m) [] l ≤
      ((sift (blockF A₀ m) (fun f P => P ∣ f) l).card : ℝ) := by
  have key := card_sift_ge (blockF A₀ m) (fun f P => P ∣ f) (buchBound (F := F) m) l [] ?_
  · have h0 : sift (blockF A₀ m) (fun f P => P ∣ f) ([] : List F[X]) = blockF A₀ m := by
      simp [sift]
    rw [h0, card_blockF, List.nil_append] at key
    exact_mod_cast key
  · intro l₁ l₂ P hsplit
    rw [List.nil_append]
    have hPl : P ∈ l := by rw [hsplit]; simp
    obtain ⟨hPm, hPi, hPd⟩ := hl P hPl
    have hS : ∀ Q ∈ l₁.toFinset, Q.Monic ∧ Irreducible Q := by
      intro Q hQ
      have hQl : Q ∈ l := by rw [hsplit]; exact List.mem_append_left _ (List.mem_toFinset.1 hQ)
      exact ⟨(hl Q hQl).1, (hl Q hQl).2.1⟩
    have hsel := selberg_block (A₀ := A₀) (m := m) ((m - P.natDegree) / 2) hPm rfl l₁.toFinset hS
      (by omega)
    have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
    have hG : 0 < SelbergExact.G l₁.toFinset nm (fun Q : F[X] => Q.natDegree) ((m - P.natDegree) / 2) :=
      SelbergExact.G_pos (fun Q hQ => one_lt_pow₀ hq (hS Q hQ).2.natDegree_pos.ne') _ _
    have hsub : (sift (blockF A₀ m) (fun f P => P ∣ f) l₁).filter (fun f => P ∣ f) ⊆
        (blockF A₀ m).filter (fun f => P ∣ f ∧ ∀ Q ∈ l₁.toFinset, ¬P * Q ∣ f) := by
      intro f hf
      simp only [sift, Finset.mem_filter] at hf ⊢
      refine ⟨hf.1.1, hf.2, fun Q hQ hdiv => hf.1.2 Q (List.mem_toFinset.1 hQ) ?_⟩
      exact (Dvd.intro_left P rfl).trans hdiv
    have hcard : (((sift (blockF A₀ m) (fun f P => P ∣ f) l₁).filter (fun f => P ∣ f)).card : ℝ) ≤
        (((blockF A₀ m).filter (fun f => P ∣ f ∧ ∀ Q ∈ l₁.toFinset, ¬P * Q ∣ f)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    unfold buchBound
    rw [le_div_iff₀ hG]
    exact (mul_le_mul_of_nonneg_right hcard hG.le).trans hsel

end

/-! The axioms used: the standard three only. -/
#print axioms rough_count_ge

end LegendrePoly
