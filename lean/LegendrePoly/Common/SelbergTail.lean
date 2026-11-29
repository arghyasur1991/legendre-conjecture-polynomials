import LegendrePoly.Common.SelbergExact

/-!
# Selberg's sum from below: the product over the primes and Rankin's bound for the tail

Claim C-063 (`common/CLAIMS.md`). A step towards `ThreeFactorsPositivity`
(`Targets.lean`); Lemma 7.1 (Rankin) of `three_factors/docs/proof.md`.

With `VV S = ∏_{i ∈ S} (1 - 1/wt i)`:

* `VV S * ∑_{T ⊆ S} g(T) = 1` (the sum over **all** subsets is the Euler product);
* for `v ≥ 1`, the sets of total degree above `ξ` weigh at most `∏_{i ∈ S} (1 + v ^ dg i * g(i)) / v ^ (ξ + 1)`;
* hence `VV S * G(ξ; S) ≥ 1 - ∏_{i ∈ S} (1 + (v ^ dg i - 1) / wt i) / v ^ (ξ + 1)`.

So Selberg's bound `X / G` is at most `X * VV S / (1 - θ)`, with `θ` small when `ξ` is large against the degrees.
-/

set_option linter.unusedSectionVars false

namespace LegendrePoly.SelbergExact

open Finset

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- The product over `S` of `1 - 1/wt i`. -/
def VV (S : Finset ι) (wt : ι → ℝ) : ℝ := ∏ i ∈ S, (1 - (wt i)⁻¹)

theorem sum_gg_powerset (S : Finset ι) (wt : ι → ℝ) :
    ∑ T ∈ S.powerset, gg wt T = ∏ i ∈ S, (1 + (wt i - 1)⁻¹) := by
  unfold gg
  rw [Finset.prod_one_add]

section weights

variable {S : Finset ι} {wt : ι → ℝ} (hwt : ∀ i ∈ S, 1 < wt i)

include hwt in
theorem VV_pos : 0 < VV S wt := by
  unfold VV
  refine Finset.prod_pos fun i hi => ?_
  have h := hwt i hi
  have h2 : (wt i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  linarith

include hwt in
/-- The sum of `g` over all subsets is the inverse of the product. -/
theorem VV_mul_sum_gg : VV S wt * ∑ T ∈ S.powerset, gg wt T = 1 := by
  rw [sum_gg_powerset, VV, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i hi => ?_
  have h := hwt i hi
  have h1 : wt i ≠ 0 := by linarith
  have h2 : wt i - 1 ≠ 0 := by linarith
  field_simp
  ring

include hwt in
/-- **Rankin's bound** for the sets of total degree above `ξ`. -/
theorem sum_gg_tail_le (dg : ι → ℕ) (ξ : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    ∑ T ∈ S.powerset.filter (fun T => ξ < ∑ i ∈ T, dg i), gg wt T ≤
      (∏ i ∈ S, (1 + v ^ dg i * (wt i - 1)⁻¹)) / v ^ (ξ + 1) := by
  have hv0 : 0 < v := by linarith
  have hprod : ∏ i ∈ S, (1 + v ^ dg i * (wt i - 1)⁻¹) =
      ∑ T ∈ S.powerset, gg wt T * v ^ (∑ i ∈ T, dg i) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold gg
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_comm]
  rw [hprod, Finset.sum_div]
  have hnonneg : ∀ T ∈ S.powerset, 0 ≤ gg wt T * v ^ (∑ i ∈ T, dg i) / v ^ (ξ + 1) := by
    intro T hT
    have := gg_nonneg hwt (Finset.mem_powerset.1 hT)
    positivity
  refine (Finset.sum_le_sum fun T hT => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hT _ => hnonneg T hT)
  have hT' := Finset.mem_filter.1 hT
  have hg := gg_nonneg hwt (Finset.mem_powerset.1 hT'.1)
  have hpow : v ^ (ξ + 1) ≤ v ^ (∑ i ∈ T, dg i) := pow_le_pow_right₀ hv hT'.2
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left hpow hg

include hwt in
/-- **Selberg's sum from below:** `VV S * G(ξ; S) ≥ 1 - ∏ (1 + (v ^ dg i - 1) / wt i) / v ^ (ξ + 1)`. -/
theorem one_sub_le_VV_mul_G (dg : ι → ℕ) (ξ : ℕ) {v : ℝ} (hv : 1 ≤ v) :
    1 - (∏ i ∈ S, (1 + (v ^ dg i - 1) / wt i)) / v ^ (ξ + 1) ≤ VV S wt * G S wt dg ξ := by
  have hsplit : ∑ T ∈ S.powerset, gg wt T =
      G S wt dg ξ + ∑ T ∈ S.powerset.filter (fun T => ξ < ∑ i ∈ T, dg i), gg wt T := by
    unfold G adm
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun T => ∑ i ∈ T, dg i ≤ ξ)]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [Finset.mem_filter, not_le]
  have h1 := VV_mul_sum_gg hwt
  have htail := sum_gg_tail_le hwt dg ξ hv
  have hV := VV_pos hwt
  have hfac : VV S wt * ∏ i ∈ S, (1 + v ^ dg i * (wt i - 1)⁻¹) = ∏ i ∈ S, (1 + (v ^ dg i - 1) / wt i) := by
    unfold VV
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h := hwt i hi
    have h1 : wt i ≠ 0 := by linarith
    have h2 : wt i - 1 ≠ 0 := by linarith
    field_simp
    ring
  have h2 : VV S wt * ∑ T ∈ S.powerset.filter (fun T => ξ < ∑ i ∈ T, dg i), gg wt T ≤
      (∏ i ∈ S, (1 + (v ^ dg i - 1) / wt i)) / v ^ (ξ + 1) := by
    rw [← hfac, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left htail hV.le
  have h3 : VV S wt * G S wt dg ξ =
      1 - VV S wt * ∑ T ∈ S.powerset.filter (fun T => ξ < ∑ i ∈ T, dg i), gg wt T := by
    rw [← h1, hsplit]
    ring
  rw [h3]
  linarith

end weights

end

/-! The axioms used: the standard three only. -/
#print axioms one_sub_le_VV_mul_G

end LegendrePoly.SelbergExact
