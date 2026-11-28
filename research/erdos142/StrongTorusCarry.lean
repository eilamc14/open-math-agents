import Mathlib

/-! Localization of a positive angular carry in Deldor's oriented block. -/

namespace Erdos142StrongTorusCarry

def rightWidth (b R u : ℝ) : ℝ := b*(1-R)*u

noncomputable def leftWidth (b R u : ℝ) : ℝ := 1/2-b*R+b*R*u

noncomputable def negativeShift (b G u : ℝ) : ℝ := b*max (G-u) 0

/-- Both folded upper lobes use the same upper endpoint. The angular
trim in the underlying profile is `(b/2) * max (V-u) 0` before folding. -/
noncomputable def upperEnd (b R V u : ℝ) : ℝ :=
  1/2-2*leftWidth b R u-b*max (V-u) 0

/-- The common upper folded endpoint, minus twice the affine right width. -/
theorem aligned_slack {h b R G V u : ℝ}
    (hgeom : 2*R-V-G = h) (hb : b*h = 1/2) :
    upperEnd b R V u - 2*rightWidth b R u =
      b*(G-u)-b*max (u-V) 0 := by
  have hscaled := congrArg (fun s : ℝ => b*s) hgeom
  unfold upperEnd leftWidth rightWidth
  by_cases hu : u ≤ V
  · rw [max_eq_left (sub_nonneg.mpr hu), max_eq_right (sub_nonpos.mpr hu)]
    nlinarith
  · have hVu : V ≤ u := le_of_not_ge hu
    rw [max_eq_right (sub_nonpos.mpr hVu), max_eq_left (sub_nonneg.mpr hVu)]
    nlinarith

/-- At equal primary offsets, the obstruction to positive carry has a
deficit of at least `b * max (u-V) 0`. It can vanish for all `u ≤ V`. -/
theorem equal_offset_deficit {h b R G V u : ℝ}
    (hbpos : 0 ≤ b) (hgeom : 2*R-V-G = h) (hb : b*h = 1/2) :
    b*max (u-V) 0 ≤ negativeShift b G u -
      (upperEnd b R V u-2*rightWidth b R u) := by
  rw [aligned_slack hgeom hb]
  have hshift : b*(G-u) ≤ negativeShift b G u :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) hbpos
  linarith

private theorem negativeShift_difference_le {b G y z : ℝ} (hbpos : 0 ≤ b) :
    negativeShift b G y-negativeShift b G z ≤ b*|z-y| := by
  unfold negativeShift
  have habs0 : 0 ≤ |z-y| := abs_nonneg _
  have habs : z-y ≤ |z-y| := le_abs_self _
  have hmax : max (G-y) 0 ≤ max (G-z) 0+|z-y| := by
    apply max_le
    · linarith [le_max_left (G-z) (0 : ℝ)]
    · linarith [le_max_right (G-z) (0 : ℝ)]
  linarith [mul_le_mul_of_nonneg_left hmax hbpos]

/-- A positive folded carry at an ordinary primary midpoint can only occur
near or below the upper breakpoint. Here `z` is the primary offset of the
negative-lobe endpoint. The stronger inequality includes the trim slack. -/
theorem positive_carry_localizes {h b R G V ε x y z ex ey ez : ℝ}
    (hbpos : 0 < b) (hgeom : 2*R-V-G = h) (hb : b*h = 1/2)
    (hε : 0 ≤ ε) (hmid : x+z = 2*y)
    (hx : 2*rightWidth b R x-1/2+2*ε ≤ ex)
    (hz : 2*rightWidth b R z+2*negativeShift b G z-1/2+2*ε ≤ ez)
    (hy : ey ≤ upperEnd b R V y-2*ε)
    (hcarry : 2*ey = ex+ez+1) :
    4*ε+b*max (y-V) 0 ≤ b*|z-y| ∧
      max (y-V) 0 ≤ |z-y| := by
  have hwidth : rightWidth b R x+rightWidth b R z = 2*rightWidth b R y := by
    unfold rightWidth
    linear_combination (b*(1-R))*hmid
  have hslack : 4*ε ≤ upperEnd b R V y-2*rightWidth b R y-negativeShift b G z := by
    linarith
  have hdef := equal_offset_deficit (u := y) hbpos.le hgeom hb
  have hdiff := negativeShift_difference_le (G := G) (y := y) (z := z) hbpos.le
  have hsharp : 4*ε+b*max (y-V) 0 ≤ b*|z-y| := by
    linarith
  exact ⟨hsharp, le_of_mul_le_mul_left (by linarith) hbpos⟩

/-- Folding the positive and negative angular lobes into one unit interval. -/
noncomputable def signedFold (a : ℝ) : ℝ :=
  if 0 < a then 2*a-1/2 else 2*a+1/2

private theorem integer_bounds {j : ℤ} {a b : ℤ}
    (ha : (a : ℝ) < j) (hb : (j : ℝ) < b) : a < j ∧ j < b :=
  ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- Same-lobe endpoints have an ordinary midpoint after folding, regardless
of the center's lobe. -/
theorem same_lobe_carry_zero {x y z : ℝ}
    (hx : -(1/2 : ℝ) < x ∧ x < 1/2)
    (hy : -(1/2 : ℝ) < y ∧ y < 1/2)
    (hz : -(1/2 : ℝ) < z ∧ z < 1/2)
    (hylobe : y ≠ 0)
    (hsame : (0 < x ∧ 0 < z) ∨ (x < 0 ∧ z < 0))
    (hmid : ∃ j : ℤ, x+z = 2*y+j) :
    signedFold x+signedFold z = 2*signedFold y := by
  obtain ⟨j, hj⟩ := hmid
  rcases hsame with ⟨hxpos, hzpos⟩ | ⟨hxneg, hzneg⟩ <;>
    by_cases hypos : 0 < y
  · have h := integer_bounds (a := -1) (b := 1) (j := j) (by push_cast; linarith)
        (by push_cast; linarith)
    have hj0 : j = 0 := by omega
    simp [signedFold, hxpos, hzpos, hypos]
    simp [hj0] at hj
    linarith
  · have hyneg : y < 0 := lt_of_le_of_ne (le_of_not_gt hypos) hylobe
    have h := integer_bounds (a := 0) (b := 2) (j := j) (by push_cast; linarith)
        (by push_cast; linarith)
    have hj1 : j = 1 := by omega
    simp [signedFold, hxpos, hzpos, hypos]
    simp [hj1] at hj
    linarith
  · have h := integer_bounds (a := -2) (b := 0) (j := j) (by push_cast; linarith)
        (by push_cast; linarith)
    have hjm : j = -1 := by omega
    simp [signedFold, not_lt.mpr hxneg.le, not_lt.mpr hzneg.le, hypos]
    simp [hjm] at hj
    linarith
  · have h := integer_bounds (a := -1) (b := 1) (j := j) (by push_cast; linarith)
        (by push_cast; linarith)
    have hj0 : j = 0 := by omega
    simp [signedFold, not_lt.mpr hxneg.le, not_lt.mpr hzneg.le, hypos]
    simp [hj0] at hj
    linarith

/-- Opposite-lobe endpoints have one of the two unit carries after folding. -/
theorem mixed_lobe_carry {x y z : ℝ}
    (hx : 0 < x) (hx' : x < 1/2)
    (hy : -(1/2 : ℝ) < y ∧ y < 1/2)
    (hz : -(1/2 : ℝ) < z) (hz' : z < 0)
    (hmid : ∃ j : ℤ, x+z = 2*y+j) :
    2*signedFold y = signedFold x+signedFold z-1 ∨
    2*signedFold y = signedFold x+signedFold z+1 := by
  obtain ⟨j, hj⟩ := hmid
  by_cases hypos : 0 < y
  · have h := integer_bounds (a := -2) (b := 1) (j := j) (by push_cast; linarith)
        (by push_cast; linarith)
    have hjcases : j = -1 ∨ j = 0 := by omega
    rcases hjcases with hjm | hj0
    · right
      simp [signedFold, hx, not_lt.mpr hz'.le, hypos]
      simp [hjm] at hj
      linarith
    · left
      simp [signedFold, hx, not_lt.mpr hz'.le, hypos]
      simp [hj0] at hj
      linarith
  · have h := integer_bounds (a := -1) (b := 2) (j := j) (by push_cast; linarith)
        (by push_cast; linarith)
    have hjcases : j = 0 ∨ j = 1 := by omega
    rcases hjcases with hj0 | hj1
    · right
      simp [signedFold, hx, not_lt.mpr hz'.le, hypos]
      simp [hj0] at hj
      linarith
    · left
      simp [signedFold, hx, not_lt.mpr hz'.le, hypos]
      simp [hj1] at hj
      linarith

/-- In a lower slice, the ordinary midpoint already lies in the center's
interval if the lower width is concave and the upper width affine. A
second modular representative would not fit in an interval of width half. -/
theorem lower_midpoint_ordinary {Lx Ly Lz Rx Ry Rz x y z : ℝ}
    (hL : Lx+Lz ≤ 2*Ly) (hR : Rx+Rz = 2*Ry) (hw : Ly+Ry ≤ 1/2)
    (hx : -Lx < x ∧ x < Rx) (hy : -Ly < y ∧ y < Ry)
    (hz : -Lz < z ∧ z < Rz)
    (hmid : ∃ j : ℤ, x+z = 2*y+j) : x+z = 2*y := by
  obtain ⟨j, hj⟩ := hmid
  have h := integer_bounds (a := -1) (b := 1) (j := j) (by push_cast; linarith)
    (by push_cast; linarith)
  have hj0 : j = 0 := by omega
  simpa [hj0] using hj

end Erdos142StrongTorusCarry
