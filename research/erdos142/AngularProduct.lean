import Mathlib

/-! A product bound for the widths of three angular fibres. -/

namespace Erdos142AngularProduct

open scoped BigOperators

/-- One column with total width at most one bounds the sum of the three
product volumes. -/
theorem sum_prod_le_of_column {m : ℕ} (u : Fin 3 → Fin m → ℝ)
    (h0 : ∀ i j, 0 ≤ u i j) (hhalf : ∀ i j, u i j ≤ 1 / 2)
    (j : Fin m) (hcolumn : ∑ i, u i j ≤ 1) :
    (∑ i, ∏ l, u i l) ≤ (1 / 2 : ℝ) ^ (m - 1) := by
  have hj : j ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hrow (i : Fin 3) : (∏ l, u i l) ≤ u i j * (1 / 2 : ℝ) ^ (m - 1) := by
    calc
      (∏ l, u i l) = u i j * ∏ l ∈ (Finset.univ.erase j), u i l := by
        rw [Finset.mul_prod_erase _ _ hj]
      _ ≤ u i j * ∏ _l ∈ (Finset.univ.erase j), (1 / 2 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun l _ => h0 i l) (fun l _ => hhalf i l)) (h0 i j)
      _ = u i j * (1 / 2 : ℝ) ^ (m - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem hj, Finset.card_univ, Fintype.card_fin]
  calc
    (∑ i, ∏ l, u i l) ≤ ∑ i, u i j * (1 / 2 : ℝ) ^ (m - 1) :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = (∑ i, u i j) * (1 / 2 : ℝ) ^ (m - 1) := by rw [Finset.sum_mul]
    _ ≤ (1 / 2 : ℝ) ^ (m - 1) := by
      simpa using mul_le_mul_of_nonneg_right hcolumn (by positivity :
        0 ≤ (1 / 2 : ℝ) ^ (m - 1))

/-- An empty row has the same consequence. -/
theorem sum_prod_le_of_empty_row {m : ℕ} (u : Fin 3 → Fin m → ℝ)
    (h0 : ∀ i j, 0 ≤ u i j) (hhalf : ∀ i j, u i j ≤ 1 / 2)
    (i : Fin 3) (j : Fin m) (hz : u i j = 0) :
    (∑ i, ∏ l, u i l) ≤ (1 / 2 : ℝ) ^ (m - 1) := by
  apply sum_prod_le_of_column u h0 hhalf j
  have hi : i ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hi, hz, zero_add]
  calc
    (∑ a ∈ Finset.univ.erase i, u a j) ≤ ∑ _a ∈ Finset.univ.erase i, (1 / 2 : ℝ) :=
      Finset.sum_le_sum fun a _ => hhalf a j
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin]
      norm_num

/-- Normalizing the three equally spaced primary heights divides the volume
bound by three. -/
theorem mean_prod_le_of_column {m : ℕ} (u : Fin 3 → Fin m → ℝ)
    (h0 : ∀ i j, 0 ≤ u i j) (hhalf : ∀ i j, u i j ≤ 1 / 2)
    (j : Fin m) (hcolumn : ∑ i, u i j ≤ 1) :
    (∑ i, ∏ l, u i l) / 3 ≤ (1 / 2 : ℝ) ^ (m - 1) / 3 :=
  div_le_div_of_nonneg_right (sum_prod_le_of_column u h0 hhalf j hcolumn) (by norm_num)

/-- The normalized bound also holds when one primary fibre is empty. -/
theorem mean_prod_le_of_empty_row {m : ℕ} (u : Fin 3 → Fin m → ℝ)
    (h0 : ∀ i j, 0 ≤ u i j) (hhalf : ∀ i j, u i j ≤ 1 / 2)
    (i : Fin 3) (j : Fin m) (hz : u i j = 0) :
    (∑ i, ∏ l, u i l) / 3 ≤ (1 / 2 : ℝ) ^ (m - 1) / 3 :=
  div_le_div_of_nonneg_right (sum_prod_le_of_empty_row u h0 hhalf i j hz) (by norm_num)

/-- The three-dimensional product bound is below the signed planar benchmark
when converted to a per-coordinate density. -/
theorem signed_area_comparison :
    1 < 36 * (((17 - 6 * Real.sqrt 2) / 28 : ℝ) ^ 3) := by
  have hs : Real.sqrt 2 < (99 / 70 : ℝ) := by
    have hsq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.sqrt 2)
    nlinarith [mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 99 / 70)]
  have ha : (149 / 490 : ℝ) ≤ (17 - 6 * Real.sqrt 2) / 28 := by linarith
  calc
    (1 : ℝ) < 36 * (149 / 490 : ℝ) ^ 3 := by norm_num
    _ ≤ 36 * ((17 - 6 * Real.sqrt 2) / 28) ^ 3 := by gcongr

end Erdos142AngularProduct
