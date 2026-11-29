import LegendrePoly.ThreeFactors.Chain

/-!
# The exact chain for one field

Claim C-068 (`three_factors/CLAIMS.md`). For the small fields the chain of `Chain.lean` is not
positive at small degrees; here the same quantity is bounded with the exact numbers of primes of degree `≤ z`.

* `addPrimes c d g i ξ`: from a lower bound `g` of Selberg's sum over a set `S`, a lower bound of the sum over
  `S` and `i` more primes of degree `d` (`c = 1/(q ^ d - 1)`): one prime at a time, by `G_insert_ge`.
* `GxQ q pc k ξ`: the resulting lower bound of Selberg's sum over all the primes of degree `≤ k`, when there are
  `pc d` primes of degree `d`. A rational number.
* Buchstab's sum, prime by prime (`buchSum` is defined that way): the `i`-th prime of degree `k` is bounded with
  Selberg's sum over the primes of degree `< k` and the `i` earlier primes of degree `k`.
* `exact_chain_pos`: the quantity of `ThreeFactorsPositivity` is positive as soon as the rational number
  `LxQ - K1Q - NstQ` is. That number is evaluated by Lean's kernel in `SmallFields.lean`.
-/

namespace LegendrePoly

/-! ### The rational expressions (computable; evaluated by the kernel) -/

/-- Adding `i` primes of degree `d`, each with the factor `c`, to a lower bound `g` of Selberg's sum. -/
def addPrimes (c : ℚ) (d : ℕ) (g : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, ξ => g ξ
  | i + 1, ξ => addPrimes c d g i ξ + if d ≤ ξ then c * addPrimes c d g i (ξ - d) else 0

/-- Selberg's sum over all the primes of degree at most `k`, when there are `pc d` primes of degree `d`. -/
def GxQ (q : ℕ) (pc : ℕ → ℕ) : ℕ → ℕ → ℚ
  | 0 => fun _ => 1
  | k + 1 => addPrimes (1 / ((q : ℚ) ^ (k + 1) - 1)) (k + 1) (GxQ q pc k) (pc (k + 1))

/-- Buchstab's part of the exact chain, per unit of `q ^ m`. -/
def LxQ (q : ℕ) (pc : ℕ → ℕ) (m z : ℕ) : ℚ :=
  1 - ∑ k ∈ Finset.Icc 1 z, ∑ i ∈ Finset.range (pc k),
    ((q : ℚ) ^ k)⁻¹ / addPrimes (1 / ((q : ℚ) ^ k - 1)) k (GxQ q pc (k - 1)) i ((m - k) / 2)

/-- `K1` of `Chain.lean`, with rational numbers. -/
def K1Q (Q m z : ℕ) (g : ℕ → ℚ) : ℚ :=
  (1 / 2) * ∑ k ∈ Finset.Ioo z m, (1 / (k : ℚ)) * (1 - (k : ℚ) / m) *
    ∑ i ∈ Finset.Icc 1 (m / k), ((Q : ℚ) ^ ((i - 1) * k))⁻¹ / g ((m - i * k) / 2)

/-- `Nst` of `Chain.lean`, with rational numbers. -/
def NstQ (Q m z : ℕ) : ℚ :=
  (1 / 2) * ∑ k ∈ Finset.Ioo z m,
    (1 / (k : ℚ)) * (1 - (k : ℚ) / m) * ((2 * m / k - m / k : ℕ) : ℚ) / (Q : ℚ) ^ (m - k)

theorem addPrimes_shift (c : ℚ) (d : ℕ) (g : ℕ → ℚ) :
    ∀ (i ξ : ℕ), addPrimes c d (addPrimes c d g 1) i ξ = addPrimes c d g (i + 1) ξ
  | 0, _ => rfl
  | i + 1, ξ => by
    show addPrimes c d (addPrimes c d g 1) i ξ +
        (if d ≤ ξ then c * addPrimes c d (addPrimes c d g 1) i (ξ - d) else 0) =
      addPrimes c d g (i + 1) ξ + (if d ≤ ξ then c * addPrimes c d g (i + 1) (ξ - d) else 0)
    rw [addPrimes_shift c d g i ξ, addPrimes_shift c d g i (ξ - d)]

theorem addPrimes_pos {c : ℚ} (hc : 0 ≤ c) (d : ℕ) {g : ℕ → ℚ} (hg : ∀ ξ, 0 < g ξ) :
    ∀ (i ξ : ℕ), 0 < addPrimes c d g i ξ
  | 0, ξ => hg ξ
  | i + 1, ξ => by
    show 0 < addPrimes c d g i ξ + (if d ≤ ξ then c * addPrimes c d g i (ξ - d) else 0)
    have h1 := addPrimes_pos hc d hg i ξ
    have h2 := addPrimes_pos hc d hg i (ξ - d)
    split_ifs
    · have := mul_nonneg hc h2.le
      linarith
    · linarith

open Polynomial Finset

open scoped Classical

noncomputable section

theorem K1Q_cast (Q m z : ℕ) (g : ℕ → ℚ) : ((K1Q Q m z g : ℚ) : ℝ) = K1 Q m z (fun ξ => (g ξ : ℝ)) := by
  unfold K1Q K1 wgt
  push_cast
  rfl

theorem NstQ_cast (Q m z : ℕ) : ((NstQ Q m z : ℚ) : ℝ) = Nst Q m z := by
  unfold NstQ Nst wgt
  push_cast
  rfl

variable {F : Type*} [Field F] [Fintype F]

theorem cfac_nonneg (k : ℕ) : (0 : ℚ) ≤ 1 / ((Fintype.card F : ℚ) ^ k - 1) := by
  have h1 : (1 : ℚ) ≤ (Fintype.card F : ℚ) := by exact_mod_cast Fintype.card_pos (α := F)
  have h2 : (1 : ℚ) ≤ (Fintype.card F : ℚ) ^ k := one_le_pow₀ h1
  exact div_nonneg zero_le_one (by linarith)

/-- One more prime. -/
theorem addPrimes_one_le_G {S : Finset F[X]} {p : F[X]} {k : ℕ} {h : ℕ → ℚ}
    (hS : ∀ P ∈ insert p S, P.Monic ∧ Irreducible P) (hp : p ∉ S) (hpk : p.natDegree = k)
    (hh : ∀ ξ, (h ξ : ℝ) ≤ SelbergExact.G S nm (fun P => P.natDegree) ξ) (ξ : ℕ) :
    ((addPrimes (1 / ((Fintype.card F : ℚ) ^ k - 1)) k h 1 ξ : ℚ) : ℝ) ≤
      SelbergExact.G (insert p S) nm (fun P => P.natDegree) ξ := by
  have hwt : ∀ i ∈ insert p S, 1 < nm i := fun i hi => one_lt_nm (hS i hi).2
  have hins := G_insert_ge (S := S) (wt := nm) (p := p) hp hwt (fun P => P.natDegree) ξ
  simp only [hpk] at hins
  have hc : ((1 / ((Fintype.card F : ℚ) ^ k - 1) : ℚ) : ℝ) = (nm p - 1)⁻¹ := by
    unfold nm
    rw [hpk]
    push_cast
    rw [one_div]
  have hc0 : 0 ≤ (nm p - 1)⁻¹ := inv_nonneg.2 (by linarith [hwt p (Finset.mem_insert_self _ _)])
  refine le_trans ?_ hins
  show ((h ξ + (if k ≤ ξ then (1 / ((Fintype.card F : ℚ) ^ k - 1)) * h (ξ - k) else 0) : ℚ) : ℝ) ≤ _
  by_cases hk : k ≤ ξ
  · rw [SelbergExact.ite_pos' hk, SelbergExact.ite_pos' hk, Rat.cast_add, Rat.cast_mul, hc]
    have h1 := hh ξ
    have h2 := mul_le_mul_of_nonneg_left (hh (ξ - k)) hc0
    linarith
  · rw [SelbergExact.ite_neg' hk, SelbergExact.ite_neg' hk, add_zero, add_zero]
    exact hh ξ

/-- A list of primes of degree `k` added to a set. -/
theorem addPrimes_le_G {k : ℕ} :
    ∀ (b e : List F[X]) (h : ℕ → ℚ), (e ++ b).Nodup → (∀ P ∈ e ++ b, P.Monic ∧ Irreducible P) →
      (∀ P ∈ b, P.natDegree = k) →
      (∀ ξ, (h ξ : ℝ) ≤ SelbergExact.G e.toFinset nm (fun P => P.natDegree) ξ) →
      ∀ ξ, ((addPrimes (1 / ((Fintype.card F : ℚ) ^ k - 1)) k h b.length ξ : ℚ) : ℝ) ≤
        SelbergExact.G (e ++ b).toFinset nm (fun P => P.natDegree) ξ
  | [], e, h, _, _, _, hh, ξ => by
    rw [List.append_nil]
    exact hh ξ
  | p :: l, e, h, hnd, hirr, hdeg, hh, ξ => by
    have e2 : e ++ [p] ++ l = e ++ p :: l := by simp
    have hnd' : (e ++ [p] ++ l).Nodup := by rw [e2]; exact hnd
    have hirr' : ∀ P ∈ e ++ [p] ++ l, P.Monic ∧ Irreducible P := by rw [e2]; exact hirr
    have hdeg' : ∀ P ∈ l, P.natDegree = k := fun P hP => hdeg P (List.mem_cons_of_mem _ hP)
    have hpe : p ∉ e.toFinset := by
      rw [List.mem_toFinset]
      intro hp
      exact (List.disjoint_of_nodup_append hnd) hp (List.mem_cons_self)
    have e1 : (e ++ [p]).toFinset = insert p e.toFinset := by
      ext x
      simp
    have hS : ∀ P ∈ insert p e.toFinset, P.Monic ∧ Irreducible P := by
      intro P hP
      rw [← e1, List.mem_toFinset] at hP
      exact hirr' P (List.mem_append_left _ hP)
    have hstep : ∀ ξ', ((addPrimes (1 / ((Fintype.card F : ℚ) ^ k - 1)) k h 1 ξ' : ℚ) : ℝ) ≤
        SelbergExact.G (e ++ [p]).toFinset nm (fun P => P.natDegree) ξ' := by
      intro ξ'
      rw [e1]
      exact addPrimes_one_le_G hS hpe (hdeg p List.mem_cons_self) hh ξ'
    have ih := addPrimes_le_G l (e ++ [p]) (addPrimes (1 / ((Fintype.card F : ℚ) ^ k - 1)) k h 1)
      hnd' hirr' hdeg' hstep ξ
    rw [addPrimes_shift, e2] at ih
    exact ih

/-- **One degree of Buchstab's sum, prime by prime.** -/
theorem buchSum_block_exact {m k : ℕ} :
    ∀ (b e : List F[X]) (h : ℕ → ℚ), (e ++ b).Nodup → (∀ P ∈ e ++ b, P.Monic ∧ Irreducible P) →
      (∀ P ∈ b, P.natDegree = k) →
      (∀ ξ, 0 < h ξ ∧ (h ξ : ℝ) ≤ SelbergExact.G e.toFinset nm (fun P => P.natDegree) ξ) →
      buchSum (buchBound (F := F) m) e b ≤
        ∑ i ∈ Finset.range b.length, (Fintype.card F : ℝ) ^ (m - k) /
          ((addPrimes (1 / ((Fintype.card F : ℚ) ^ k - 1)) k h i ((m - k) / 2) : ℚ) : ℝ)
  | [], e, h, _, _, _, _ => by simp [buchSum]
  | p :: l, e, h, hnd, hirr, hdeg, hh => by
    have e2 : e ++ [p] ++ l = e ++ p :: l := by simp
    have hnd' : (e ++ [p] ++ l).Nodup := by rw [e2]; exact hnd
    have hirr' : ∀ P ∈ e ++ [p] ++ l, P.Monic ∧ Irreducible P := by rw [e2]; exact hirr
    have hdeg' : ∀ P ∈ l, P.natDegree = k := fun P hP => hdeg P (List.mem_cons_of_mem _ hP)
    have hpk : p.natDegree = k := hdeg p List.mem_cons_self
    have hpe : p ∉ e.toFinset := by
      rw [List.mem_toFinset]
      intro hp
      exact (List.disjoint_of_nodup_append hnd) hp (List.mem_cons_self)
    have e1 : (e ++ [p]).toFinset = insert p e.toFinset := by
      ext x
      simp
    have hS : ∀ P ∈ insert p e.toFinset, P.Monic ∧ Irreducible P := by
      intro P hP
      rw [← e1, List.mem_toFinset] at hP
      exact hirr' P (List.mem_append_left _ hP)
    have hstep : ∀ ξ', 0 < addPrimes (1 / ((Fintype.card F : ℚ) ^ k - 1)) k h 1 ξ' ∧
        ((addPrimes (1 / ((Fintype.card F : ℚ) ^ k - 1)) k h 1 ξ' : ℚ) : ℝ) ≤
          SelbergExact.G (e ++ [p]).toFinset nm (fun P => P.natDegree) ξ' := by
      intro ξ'
      refine ⟨addPrimes_pos (cfac_nonneg (F := F) k) k (fun x => (hh x).1) 1 ξ', ?_⟩
      rw [e1]
      exact addPrimes_one_le_G hS hpe hpk (fun x => (hh x).2) ξ'
    have ih := buchSum_block_exact (m := m) l (e ++ [p])
      (addPrimes (1 / ((Fintype.card F : ℚ) ^ k - 1)) k h 1) hnd' hirr' hdeg' hstep
    simp only [addPrimes_shift] at ih
    have hq0 : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (m - k) := (card_pow_pos (F := F) _).le
    have hh0 : (0 : ℝ) < ((h ((m - k) / 2) : ℚ) : ℝ) := by exact_mod_cast (hh ((m - k) / 2)).1
    have h0 : buchBound (F := F) m p e ≤ (Fintype.card F : ℝ) ^ (m - k) /
        ((addPrimes (1 / ((Fintype.card F : ℚ) ^ k - 1)) k h 0 ((m - k) / 2) : ℚ) : ℝ) := by
      unfold buchBound
      rw [hpk]
      exact div_le_div_of_nonneg_left hq0 hh0 (hh ((m - k) / 2)).2
    simp only [buchSum, List.length_cons]
    rw [Finset.sum_range_succ']
    linarith

theorem irrLE_zero : irrLE (F := F) 0 = ∅ := by
  ext P
  simp only [mem_irrLE, Finset.notMem_empty, iff_false]
  rintro ⟨_, h2, h3⟩
  have := h3.natDegree_pos
  omega

theorem one_le_G_empty (ξ : ℕ) :
    (1 : ℝ) ≤ SelbergExact.G (∅ : Finset F[X]) nm (fun P => P.natDegree) ξ := by
  unfold SelbergExact.G
  have h1 : SelbergExact.gg nm (∅ : Finset F[X]) = 1 := by simp [SelbergExact.gg]
  have hwt : ∀ i ∈ (∅ : Finset F[X]), 1 < nm i := fun i hi => absurd hi (Finset.notMem_empty i)
  have h2 : SelbergExact.gg nm (∅ : Finset F[X]) ≤
      ∑ C ∈ SelbergExact.adm (∅ : Finset F[X]) (fun P => P.natDegree) ξ, SelbergExact.gg nm C :=
    Finset.single_le_sum (fun C hC => SelbergExact.gg_nonneg hwt (SelbergExact.mem_adm.1 hC).1)
      (SelbergExact.empty_mem_adm _ _ ξ)
  linarith

/-- **Selberg's sums and Buchstab's sum with the exact numbers of primes.** -/
theorem exact_G_and_buch {m : ℕ} (pc : ℕ → ℕ) :
    ∀ z : ℕ, (∀ k ∈ Finset.Icc 1 z, primeCount F k = pc k) →
      (∀ ξ, 0 < GxQ (Fintype.card F) pc z ξ ∧
        ((GxQ (Fintype.card F) pc z ξ : ℚ) : ℝ) ≤
          SelbergExact.G (irrLE (F := F) z) nm (fun P => P.natDegree) ξ) ∧
      buchSum (buchBound (F := F) m) [] (primeList z) ≤
        ∑ k ∈ Finset.Icc 1 z, ∑ i ∈ Finset.range (pc k), (Fintype.card F : ℝ) ^ (m - k) /
          ((addPrimes (1 / ((Fintype.card F : ℚ) ^ k - 1)) k (GxQ (Fintype.card F) pc (k - 1)) i
            ((m - k) / 2) : ℚ) : ℝ)
  | 0, _ => by
    refine ⟨fun ξ => ⟨by simp [GxQ], ?_⟩, by simp [primeList, buchSum]⟩
    rw [irrLE_zero]
    simpa [GxQ] using one_le_G_empty (F := F) ξ
  | z + 1, hpc => by
    obtain ⟨hG, hB⟩ := exact_G_and_buch (m := m) pc z (fun k hk =>
      hpc k (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, by have := (Finset.mem_Icc.1 hk).2; omega⟩))
    have hlen : (irr (F := F) (z + 1)).toList.length = pc (z + 1) := by
      rw [Finset.length_toList]
      exact hpc (z + 1) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
    have hnd : (primeList z ++ (irr (F := F) (z + 1)).toList).Nodup := nodup_primeList (z + 1)
    have hirr : ∀ P ∈ primeList z ++ (irr (F := F) (z + 1)).toList, P.Monic ∧ Irreducible P := by
      intro P hP
      have := (mem_primeList (z := z + 1)).1 hP
      exact ⟨this.1, this.2.1⟩
    have hdeg : ∀ P ∈ (irr (F := F) (z + 1)).toList, P.natDegree = z + 1 := fun P hP =>
      (mem_irr.1 (Finset.mem_toList.1 hP)).2.1
    have hh : ∀ ξ, 0 < GxQ (Fintype.card F) pc z ξ ∧ ((GxQ (Fintype.card F) pc z ξ : ℚ) : ℝ) ≤
        SelbergExact.G (primeList (F := F) z).toFinset nm (fun P => P.natDegree) ξ := by
      intro ξ
      rw [toFinset_primeList]
      exact hG ξ
    have etf : (primeList z ++ (irr (F := F) (z + 1)).toList).toFinset = irrLE (z + 1) :=
      toFinset_primeList (z + 1)
    refine ⟨fun ξ => ⟨?_, ?_⟩, ?_⟩
    · exact addPrimes_pos (cfac_nonneg (F := F) (z + 1)) (z + 1) (fun ξ' => (hG ξ').1) (pc (z + 1)) ξ
    · have hA := addPrimes_le_G (k := z + 1) (irr (F := F) (z + 1)).toList (primeList z)
        (GxQ (Fintype.card F) pc z) hnd hirr hdeg (fun ξ' => (hh ξ').2) ξ
      rw [hlen, etf] at hA
      exact hA
    · have hBl := buchSum_block_exact (m := m) (k := z + 1) (irr (F := F) (z + 1)).toList (primeList z)
        (GxQ (Fintype.card F) pc z) hnd hirr hdeg hh
      rw [hlen] at hBl
      show buchSum (buchBound (F := F) m) [] (primeList z ++ (irr (F := F) (z + 1)).toList) ≤ _
      rw [buchSum_append, List.nil_append, Finset.sum_Icc_succ_top (by omega)]
      simp only [Nat.add_sub_cancel]
      linarith

/-- **The exact chain, as a lower bound.** With `pc k` the number of primes of degree `k` for `k ≤ z`, the
quantity of `ThreeFactorsPositivity` is at least `q ^ m` times the rational number `LxQ - K1Q - NstQ`. -/
theorem exact_chain_ge {m z : ℕ} (hzm : z < m) (pc : ℕ → ℕ)
    (hpc : ∀ k ∈ Finset.Icc 1 z, primeCount F k = pc k) :
    (Fintype.card F : ℝ) ^ m * ((LxQ (Fintype.card F) pc m z -
        K1Q (Fintype.card F) m z (GxQ (Fintype.card F) pc z) - NstQ (Fintype.card F) m z : ℚ) : ℝ) ≤
      (Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
        (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
          wgt m P.natDegree * powBound m (2 * m) (primeList z) P i := by
  obtain ⟨hG, hB⟩ := exact_G_and_buch (F := F) (m := m) pc z hpc
  have hqm := card_pow_pos (F := F) m
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos (α := F)
  have hM := mid_le (F := F) (m := m) (z := z) hq1 le_rfl
    (fun ξ => ((GxQ (Fintype.card F) pc z ξ : ℚ) : ℝ))
    (fun ξ => ⟨by exact_mod_cast (hG ξ).1, (hG ξ).2⟩)
  rw [← K1Q_cast, ← NstQ_cast] at hM
  -- Buchstab's sum as `q ^ m (1 - LxQ)`
  have hL : buchSum (buchBound (F := F) m) [] (primeList z) ≤
      (Fintype.card F : ℝ) ^ m * (1 - ((LxQ (Fintype.card F) pc m z : ℚ) : ℝ)) := by
    refine hB.trans (le_of_eq ?_)
    unfold LxQ
    push_cast
    rw [sub_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hkm : k ≤ m := by
      have := (Finset.mem_Icc.1 hk).2
      omega
    have hsplit : (Fintype.card F : ℝ) ^ m = (Fintype.card F : ℝ) ^ (m - k) * (Fintype.card F : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkm]
    have hk0 := card_pow_pos (F := F) k
    rw [hsplit]
    field_simp
  rw [Rat.cast_sub, Rat.cast_sub]
  have h3 : (Fintype.card F : ℝ) ^ m * (((LxQ (Fintype.card F) pc m z : ℚ) : ℝ) -
        ((K1Q (Fintype.card F) m z (GxQ (Fintype.card F) pc z) : ℚ) : ℝ) -
        ((NstQ (Fintype.card F) m z : ℚ) : ℝ)) =
      (Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ m * (1 - ((LxQ (Fintype.card F) pc m z : ℚ) : ℝ)) -
        (Fintype.card F : ℝ) ^ m * (((K1Q (Fintype.card F) m z (GxQ (Fintype.card F) pc z) : ℚ) : ℝ) +
          ((NstQ (Fintype.card F) m z : ℚ) : ℝ)) := by ring
  rw [h3]
  linarith

/-- **The exact chain.** With `pc k` the number of primes of degree `k` for `k ≤ z`, the quantity of
`ThreeFactorsPositivity` is positive as soon as the rational number `LxQ - K1Q - NstQ` is. -/
theorem exact_chain_pos {m z : ℕ} (hzm : z < m) (pc : ℕ → ℕ)
    (hpc : ∀ k ∈ Finset.Icc 1 z, primeCount F k = pc k)
    (hpos : 0 < LxQ (Fintype.card F) pc m z -
      K1Q (Fintype.card F) m z (GxQ (Fintype.card F) pc z) - NstQ (Fintype.card F) m z) :
    0 < (Fintype.card F : ℝ) ^ m - buchSum (buchBound (F := F) m) [] (primeList z) -
      (1 / 2) * ∑ P ∈ midPrimes (F := F) z m, ∑ i ∈ Finset.Icc 1 (2 * m),
        wgt m P.natDegree * powBound m (2 * m) (primeList z) P i :=
  lt_of_lt_of_le (mul_pos (card_pow_pos (F := F) m) (by exact_mod_cast hpos)) (exact_chain_ge hzm pc hpc)

end

/-! The axioms used: the standard three only. -/
#print axioms exact_chain_pos
#print axioms exact_chain_ge

end LegendrePoly
