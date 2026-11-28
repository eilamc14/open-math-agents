import Mathlib

/-! The algebraic balance between the linear gain, quadratic kernel cost,
and constant error in the minor-arc inequality. -/

namespace Erdos142MinorArc

/-- The two bounds on the scale `H` make the quadratic term at most one
quarter of the linear gain and the linear gain at least four times the
claimed lower bound. -/
theorem minorArcBalance {c C a M p H S : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hM : 0 < M) (hp : 0 < p)
    (hc : 0 < c) (hH : 0 ≤ H)
    (hlow : c * a * M^2 / (8 * C * p) ≤ H)
    (hhigh : H ≤ c * a * M^2 / (4 * C * p))
    (hthreshold : 32 * C * p ≤ c^2 * a^3 * M^2)
    (hkernel : c * a^3 * H / p ≤ a / p + C * a^2 * (H / M)^2 + 2 * a * S) :
    c^2 * a^3 * (M / p)^2 / (32 * C) ≤ S := by
  let gain := c * a^2 * H / p
  let target := c^2 * a^3 * (M / p)^2 / (32 * C)
  have htarget : 1 / p ≤ target := by
    dsimp [target]
    apply (le_div_iff₀ (show 0 < 32 * C by positivity)).2
    field_simp [hp.ne']
    nlinarith only [hthreshold]
  have hgain : 4 * target ≤ gain := by
    have hscaled := mul_le_mul_of_nonneg_left hlow
      (show 0 ≤ c * a^2 / p by positivity)
    calc
      4 * target = (c * a^2 / p) * (c * a * M^2 / (8 * C * p)) := by
        dsimp [target]
        field_simp [hp.ne', hC.ne']
        ring
      _ ≤ (c * a^2 / p) * H := hscaled
      _ = gain := by dsimp [gain]; ring
  have hquad : C * a * (H / M)^2 ≤ gain / 4 := by
    have hscaled := mul_le_mul_of_nonneg_left hhigh
      (show 0 ≤ C * a * H / M^2 by positivity)
    calc
      C * a * (H / M)^2 = (C * a * H / M^2) * H := by ring
      _ ≤ (C * a * H / M^2) * (c * a * M^2 / (4 * C * p)) := hscaled
      _ = gain / 4 := by
        dsimp [gain]
        field_simp [hp.ne', hC.ne', hM.ne']
  have hnormalized : gain ≤ 1 / p + C * a * (H / M)^2 + 2 * S := by
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      a * gain = c * a^3 * H / p := by dsimp [gain]; ring
      _ ≤ _ := hkernel
      _ = a * (1 / p + C * a * (H / M)^2 + 2 * S) := by ring
  change target ≤ S
  linarith only [htarget, hgain, hquad, hnormalized]

end Erdos142MinorArc

#print axioms Erdos142MinorArc.minorArcBalance
