import Mathlib

/-! Algebra for the perspective height used in the anisotropic torus estimate. -/

namespace Erdos142TorusPerspective

/-- The midpoint gap of the quadratic perspective is a weighted squared
difference of the two ratios. -/
theorem perspective_gap (gx gz tx tz : ℝ) (htx : 0 < tx) (htz : 0 < tz) :
    gx^2/tx + gz^2/tz - (gx+gz)^2/(tx+tz) =
      tx*tz/(tx+tz) * (gx/tx-gz/tz)^2 := by
  field_simp
  ring

/-- Lowering the numerator and raising the denominator at the midpoint only
increases the perspective gap. -/
theorem perspective_midpoint {gx gy gz tx ty tz : ℝ}
    (hgy : 0 ≤ gy) (htx : 0 < tx) (htz : 0 < tz)
    (hg : gy ≤ (gx+gz)/2) (ht : (tx+tz)/2 ≤ ty) :
    tx*tz/(tx+tz) * (gx/tx-gz/tz)^2 ≤ gx^2/tx + gz^2/tz - 2*(gy^2/ty) := by
  have hhalf : 0 < (tx+tz)/2 := by positivity
  have hty := hhalf.trans_le ht
  have hgs : gy^2 ≤ ((gx+gz)/2)^2 := by nlinarith [sq_nonneg (gy-(gx+gz)/2)]
  have hquot : 2*(gy^2/ty) ≤ (gx+gz)^2/(tx+tz) := by
    calc
      2*(gy^2/ty) ≤ 2*(((gx+gz)/2)^2/ty) := by
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hgs hty.le) (by norm_num)
      _ ≤ 2*(((gx+gz)/2)^2/((tx+tz)/2)) := by
        gcongr
      _ = _ := by
        field_simp
  rw [← perspective_gap gx gz tx tz htx htz]
  linarith

/-- When the two denominators are in ([1,2]), controlling both the numerator
difference and the ratio difference controls the denominator difference
with a factor equal to the first numerator. -/
theorem weighted_denominator_difference {gx gz tx tz : ℝ} (hgx : 0 ≤ gx)
    (htx₀ : 1 ≤ tx) (htx₁ : tx ≤ 2) (htz₀ : 1 ≤ tz) (htz₁ : tz ≤ 2) :
    gx*|tx-tz| ≤ 2*|gx-gz| + 4*|gx/tx-gz/tz| := by
  have htx : 0 < tx := by linarith
  have htz : 0 < tz := by linarith
  have hidentity : gx*(tx-tz) = tx*(gx-gz) - tx*tz*(gx/tx-gz/tz) := by
    field_simp
    ring
  calc
    gx*|tx-tz| = |gx*(tx-tz)| := by rw [abs_mul, abs_of_nonneg hgx]
    _ ≤ |tx*(gx-gz)| + |tx*tz*(gx/tx-gz/tz)| := by rw [hidentity]; exact abs_sub _ _
    _ = tx*|gx-gz| + (tx*tz)*|gx/tx-gz/tz| := by
      rw [abs_mul, abs_of_pos htx, abs_mul, abs_of_pos (mul_pos htx htz)]
    _ ≤ 2*|gx-gz| + 4*|gx/tx-gz/tz| := by
      apply add_le_add
      · gcongr
      · gcongr
        calc
          tx*tz ≤ 2*2 := mul_le_mul htx₁ htz₁ htz.le (by norm_num)
          _ = 4 := by norm_num

/-- Squared form of the denominator estimate for a positive activity level
`ρ` and a bound `A` on the numerator difference. -/
theorem active_squared_difference {gx gz tx tz ρ A : ℝ}
    (hρ : 0 ≤ ρ) (hactive : ρ ≤ gx) (hA : |gx-gz| ≤ A)
    (htx₀ : 1 ≤ tx) (htx₁ : tx ≤ 2) (htz₀ : 1 ≤ tz) (htz₁ : tz ≤ 2) :
    (ρ*(tx-tz))^2 ≤ 20*(A^2 + (gx/tx-gz/tz)^2) := by
  have hx : 0 ≤ gx := hρ.trans hactive
  have hraw := weighted_denominator_difference (gz := gz) hx htx₀ htx₁ htz₀ htz₁
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans hA
  have hbound : ρ*|tx-tz| ≤ 2*A+4*|gx/tx-gz/tz| := by
    have hl := mul_le_mul_of_nonneg_right hactive (abs_nonneg (tx-tz))
    linarith
  have hsq : (ρ*|tx-tz|)^2 ≤ (2*A+4*|gx/tx-gz/tz|)^2 := by
    gcongr
  have hcs : (2*A+4*|gx/tx-gz/tz|)^2 ≤ 20*(A^2+|gx/tx-gz/tz|^2) := by
    nlinarith only [sq_nonneg (4*A-2*|gx/tx-gz/tz|)]
  simpa only [mul_pow, sq_abs] using hsq.trans hcs

/-- The determinant for the block map to a weighted diagonal sum and a
weighted first-coordinate difference is independent of adding a multiple
of the diagonal sum to the second row. -/
theorem block_det (a b c : ℝ) :
    (!![a, a; b+c, c] : Matrix (Fin 2) (Fin 2) ℝ).det = -(a*b) := by
  simp [Matrix.det_fin_two]
  ring

end Erdos142TorusPerspective
