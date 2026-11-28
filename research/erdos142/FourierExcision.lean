import Mathlib

/-! Finite inequalities for deleting major arcs from a Fourier spectrum. -/

namespace Erdos142Fourier

open Finset

theorem sum_biUnion_bound {ι κ : Type*} [DecidableEq κ]
    (I : Finset ι) (A : ι → Finset κ) (w : κ → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ I.biUnion A, w x ≤ ∑ i ∈ I, ∑ x ∈ A i, w x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have hu : ∑ x ∈ A i ∪ I.biUnion A, w x ≤
        (∑ x ∈ A i, w x) + ∑ x ∈ I.biUnion A, w x := by
      have h := sum_union_inter (s₁ := A i) (s₂ := I.biUnion A) (f := w)
      have hp : 0 ≤ ∑ x ∈ A i ∩ I.biUnion A, w x := sum_nonneg fun x _ => hw x
      linarith
    exact hu.trans (add_le_add_right ih _)

/-- A cubic mass certificate survives deleting any union of arcs of sufficiently
small total cost. The arcs may overlap. -/
theorem frequency_outside_arcs {ι κ : Type*} [DecidableEq κ]
    (S : Finset κ) (I : Finset ι) (A : ι → Finset κ) (a : κ → ℝ)
    (cost : ι → ℝ) (α : ℝ) (hα : 0 < α) (ha : ∀ x, 0 ≤ a x)
    (hs : ∑ x ∈ S, (a x)^2 ≤ α)
    (hc : α^3 / 8000000 ≤ ∑ x ∈ S, (a x)^3)
    (harc : ∀ i ∈ I, ∑ x ∈ A i, (a x)^3 ≤ cost i)
    (hcost : ∑ i ∈ I, cost i ≤ α^3 / 16000000) :
    ∃ x ∈ S, x ∉ I.biUnion A ∧ α^2 / 16000000 ≤ a x := by
  classical
  let U := I.biUnion A
  let T := S \ U
  have hUc : ∑ x ∈ U, (a x)^3 ≤ α^3 / 16000000 :=
    (sum_biUnion_bound I A (fun x => (a x)^3) (fun x => pow_nonneg (ha x) 3)).trans
      ((sum_le_sum harc).trans hcost)
  have hSc : ∑ x ∈ S, (a x)^3 ≤ (∑ x ∈ T, (a x)^3) + ∑ x ∈ U, (a x)^3 := by
    have hsU : S ⊆ T ∪ U := by
      intro x hx
      by_cases hxu : x ∈ U
      · exact mem_union_right _ hxu
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hxu⟩)
    have hd : Disjoint T U := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 hy
    exact (sum_le_sum_of_subset_of_nonneg hsU
      (fun x _ _ => pow_nonneg (ha x) 3)).trans_eq (sum_union hd)
  have hTc : α^3 / 16000000 ≤ ∑ x ∈ T, (a x)^3 := by
    linarith only [hc, hUc, hSc]
  have hTs : ∑ x ∈ T, (a x)^2 ≤ α :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun x _ _ => sq_nonneg (a x))).trans hs
  have hne : T.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    rw [he, sum_empty] at hTc
    exact (not_le_of_gt (by positivity : 0 < α^3 / 16000000)) hTc
  obtain ⟨x, hx, hmax⟩ := exists_max_image T a hne
  have hfactor : ∑ y ∈ T, (a y)^3 ≤ a x * α := by
    calc
      ∑ y ∈ T, (a y)^3 ≤ ∑ y ∈ T, a x * (a y)^2 := by
        apply sum_le_sum
        intro y hy
        rw [pow_succ, mul_comm ((a y)^2)]
        exact mul_le_mul_of_nonneg_right (hmax y hy) (sq_nonneg _)
      _ = a x * ∑ y ∈ T, (a y)^2 := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hTs (ha x)
  refine ⟨x, (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2, ?_⟩
  apply le_of_mul_le_mul_right _ hα
  nlinarith only [hTc.trans hfactor]

/-- Convert a lower bound on the smoothing multiplier and bounds on the
smoothed amplitudes into the cubic cost of one arc. -/
theorem cubic_arc_bound {κ : Type*} (S A : Finset κ) (hAS : A ⊆ S)
    (a b : κ → ℝ) (B L K : ℝ) (hK : 0 < K) (hL : 0 ≤ L)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ x ∈ A, b x ≤ L)
    (hmul : ∀ x ∈ A, a x ≤ K * b x)
    (henergy : ∑ x ∈ S, (b x)^2 ≤ B * L) :
    ∑ x ∈ A, (a x)^3 ≤ K^3 * B * L^2 := by
  have hsum : ∑ x ∈ A, (b x)^2 ≤ B * L :=
    (sum_le_sum_of_subset_of_nonneg hAS (fun x _ _ => sq_nonneg (b x))).trans henergy
  calc
    ∑ x ∈ A, (a x)^3 ≤ ∑ x ∈ A, K^3 * (L * (b x)^2) := by
      apply sum_le_sum
      intro x hx
      calc
        (a x)^3 ≤ (K * b x)^3 := by gcongr <;> first | exact ha x | exact hmul x hx
        _ = K^3 * ((b x)^2 * b x) := by ring
        _ ≤ K^3 * (L * (b x)^2) := by
          have h := mul_le_mul_of_nonneg_right (hb x hx) (sq_nonneg (b x))
          rw [mul_comm ((b x)^2)]
          exact mul_le_mul_of_nonneg_left h (pow_nonneg hK.le _)
    _ = (K^3 * L) * ∑ x ∈ A, (b x)^2 := by simp only [mul_sum, mul_assoc]
    _ ≤ (K^3 * L) * (B * L) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end Erdos142Fourier
