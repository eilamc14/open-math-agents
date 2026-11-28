import Mathlib

/-! A box-constrained linear programming certificate and the common-shift
averaging step for outer bounds on measurable width profiles. -/

namespace Erdos142WidthAveraging

open Finset MeasureTheory
open scoped Interval

/-- Nonnegative weights on linear constraints give a rigorous upper bound,
even when their weighted coefficients only approximately match the objective.
The absolute residual accounts for the coordinate bounds. -/
theorem weighted_dual_bound {ι κ : Type*} (rows : Finset ι) (cols : Finset κ)
    (matrix : ι → κ → ℝ) (point objective : κ → ℝ) (rhs weight : ι → ℝ)
    (hcap : ∀ j ∈ cols, |point j| ≤ 1)
    (hrow : ∀ i ∈ rows, ∑ j ∈ cols, matrix i j * point j ≤ rhs i)
    (hweight : ∀ i ∈ rows, 0 ≤ weight i) :
    ∑ j ∈ cols, objective j * point j ≤
      (∑ i ∈ rows, weight i * rhs i) +
        ∑ j ∈ cols, |objective j - ∑ i ∈ rows, weight i * matrix i j| := by
  let residual j := objective j - ∑ i ∈ rows, weight i * matrix i j
  have hflip : (∑ j ∈ cols, (∑ i ∈ rows, weight i*matrix i j)*point j) =
      ∑ i ∈ rows, weight i*(∑ j ∈ cols, matrix i j*point j) := by
    simp_rw [sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  have hweighted := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hrow i hi) (hweight i hi))
  have hres : ∑ j ∈ cols, residual j * point j ≤ ∑ j ∈ cols, |residual j| := by
    apply sum_le_sum
    intro j hj
    calc
      residual j * point j ≤ |residual j * point j| := le_abs_self _
      _ = |residual j| * |point j| := abs_mul _ _
      _ ≤ |residual j| := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hcap j hj) (abs_nonneg _)
  have hexpand : (∑ j ∈ cols, objective j * point j) =
      (∑ j ∈ cols, (∑ i ∈ rows, weight i * matrix i j)*point j) +
        ∑ j ∈ cols, residual j * point j := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    dsimp [residual]
    ring
  rw [hexpand,hflip]
  exact add_le_add hweighted hres

/-- The integral of a common-shift sum over one mesh cell equals the integral
of the original function over the union of the translated cells. -/
theorem common_shift_identity (f : ℝ → ℝ) (δ : ℝ) (n : ℕ)
    (hf : ∀ i < n, IntervalIntegrable f volume ((i:ℝ)*δ) (((i+1:ℕ):ℝ)*δ)) :
    (∫ t in (0:ℝ)..δ, ∑ i ∈ range n, f (t+(i:ℝ)*δ)) = ∫ s in (0:ℝ)..(n:ℝ)*δ, f s := by
  have hshift (i : ℕ) (hi : i < n) :
      IntervalIntegrable (fun t => f (t+(i:ℝ)*δ)) volume 0 δ := by
    apply (IntervalIntegrable.comp_add_right_iff (c := (i:ℝ)*δ)).mpr
    rw [zero_add, show δ+(i:ℝ)*δ = (((i+1:ℕ):ℝ)*δ) by push_cast; ring]
    exact hf i hi
  rw [intervalIntegral.integral_finsetSum (fun i hi => hshift i (mem_range.mp hi))]
  simp_rw [intervalIntegral.integral_comp_add_right, zero_add,
    show ∀ i : ℕ, δ+(i:ℝ)*δ = (((i+1:ℕ):ℝ)*δ) from fun i => by push_cast; ring]
  simpa using intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (i:ℝ)*δ) hf

/-- A uniform bound on the common-shift sum bounds the integral, including
when the upper profile has been padded by zero past its support. -/
theorem common_shift_integral_bound (f : ℝ → ℝ) (δ C : ℝ) (n : ℕ) (hδ : 0 ≤ δ)
    (hf : ∀ i < n, IntervalIntegrable f volume ((i:ℝ)*δ) (((i+1:ℕ):ℝ)*δ))
    (hbound : ∀ t ∈ Set.Ioo (0:ℝ) δ, ∑ i ∈ range n, f (t+(i:ℝ)*δ) ≤ C) :
    (∫ s in (0:ℝ)..(n:ℝ)*δ, f s) ≤ δ*C := by
  have hshift (i : ℕ) (hi : i ∈ range n) :
      IntervalIntegrable (fun t => f (t+(i:ℝ)*δ)) volume 0 δ := by
    apply (IntervalIntegrable.comp_add_right_iff (c := (i:ℝ)*δ)).mpr
    rw [zero_add, show δ+(i:ℝ)*δ = (((i+1:ℕ):ℝ)*δ) by push_cast; ring]
    exact hf i (mem_range.mp hi)
  have hsum : IntervalIntegrable (fun t => ∑ i ∈ range n, f (t+(i:ℝ)*δ)) volume 0 δ := by
    have heq : (∑ i ∈ range n, fun t => f (t+(i:ℝ)*δ)) =
        (fun t => ∑ i ∈ range n, f (t+(i:ℝ)*δ)) := by
      funext t
      rw [Finset.sum_apply]
    rw [← heq]
    exact IntervalIntegrable.sum (range n) hshift
  rw [← common_shift_identity f δ n hf]
  have hint := intervalIntegral.integral_mono_on_of_le_Ioo hδ hsum
    (intervalIntegrable_const (c := C)) hbound
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hint

/-- A common-shift bound on the (n) equal slots of the unit interval. -/
theorem unit_interval_slot_bound (f : ℝ → ℝ) (C : ℝ) {n : ℕ} (hn : 0 < n)
    (hf : IntervalIntegrable f volume 0 1)
    (hbound : ∀ t ∈ Set.Ioo (0:ℝ) (1/(n:ℝ)),
      ∑ i ∈ range n, f (t+(i:ℝ)*(1/(n:ℝ))) ≤ C) :
    (∫ s in (0:ℝ)..1, f s) ≤ C/(n:ℝ) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 ≤ 1/(n:ℝ) := by positivity
  have hend : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
  have hsub (i : ℕ) (hi : i < n) :
      IntervalIntegrable f volume ((i:ℝ)*(1/(n:ℝ))) (((i+1:ℕ):ℝ)*(1/(n:ℝ))) := by
    apply hf.mono_set
    have hleft : 0 ≤ (i:ℝ)*(1/(n:ℝ)) := by positivity
    have hle : (i:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ i
    have hright : ((i+1:ℕ):ℝ)*(1/(n:ℝ)) ≤ 1 := by
      have hiR : ((i+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
      exact (mul_le_mul_of_nonneg_right hiR hd).trans_eq hend
    rw [Set.uIcc_of_le (mul_le_mul_of_nonneg_right hle hd), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc hleft hright
  have h := common_shift_integral_bound f (1/(n:ℝ)) C n hd hsub hbound
  rw [hend] at h
  calc
    (∫ s in (0:ℝ)..1, f s) ≤ 1/(n:ℝ)*C := h
    _ = C/(n:ℝ) := by ring

/-- If the widths in the three shifted slots sum to at most one, the total
area is at most one third. The geometric fibre bound supplies the premise. -/
theorem thirds_integral_bound (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 1)
    (hbound : ∀ t ∈ Set.Ioo (0:ℝ) (1/3),
      f t + f (t+1/3) + f (t+2/3) ≤ 1) :
    (∫ s in (0:ℝ)..1, f s) ≤ 1/3 := by
  have h := unit_interval_slot_bound f 1 (n := 3) (by decide) hf (by
    intro t ht
    norm_num [Finset.sum_range_succ] at ht ⊢
    simpa only [show (2:ℝ)*3⁻¹ = 2/3 by norm_num, one_div] using hbound t ht)
  norm_num at h
  exact h

/-- The two configurations of pointwise quarter-width constraints used
to obtain a total width of at most five quarters. -/
theorem quarter_width_bound {a b c d : ℝ}
    (h : (2*a+c+d ≤ 1 ∧ 2*b+d ≤ 1 ∧ c ≤ 1/2) ∨
      (a+c ≤ 1/2 ∧ 2*b+d ≤ 1 ∧ d ≤ 1/2)) :
    a+b+c+d ≤ 5/4 := by
  rcases h with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;> linarith

/-- The quarter-slot analogue of `thirds_integral_bound`. -/
theorem quarters_integral_bound (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 1)
    (hbound : ∀ t ∈ Set.Ioo (0:ℝ) (1/4),
      f t + f (t+1/4) + f (t+2/4) + f (t+3/4) ≤ 5/4) :
    (∫ s in (0:ℝ)..1, f s) ≤ 5/16 := by
  have h := unit_interval_slot_bound f (5/4) (n := 4) (by decide) hf (by
    intro t ht
    norm_num [Finset.sum_range_succ] at ht ⊢
    simpa only [show (2:ℝ)/4 = 2⁻¹ by norm_num,
      show (3:ℝ)*4⁻¹ = 3/4 by norm_num, one_div] using hbound t ht)
  norm_num at h
  exact h

end Erdos142WidthAveraging
