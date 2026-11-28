import Mathlib

/-! Optimizing a two-parameter deformation of the planar building block in
Elsholtz, Hunter, Proske and Sauermann, arXiv:2406.12290, §4.
The three terms in area are the polygon areas obtained by slicing at s=a+b.
Parameters are d=t-1/2 and h=v-(t+1/2); the upper cutoff is 5/4+d+h/2. -/

namespace Erdos142TorusArea

/-- Integral of 3/2-s between two points at or below 3/2. -/
private noncomputable def decreasingSlice (a b : ℝ) : ℝ :=
  ((3/2-a)^2 - (3/2-b)^2)/2

/-- Integral of s-1 between two points at or above 1. -/
private noncomputable def increasingSlice (a b : ℝ) : ℝ :=
  ((b-1)^2 - (a-1)^2)/2

/-- The area with zero-width separation gaps. Positive gaps remove points. -/
noncomputable def area (d h : ℝ) : ℝ :=
  let v := 1+d+h
  let upper := min (5/4+d+h/2) (3/2)
  let low := 1/8 + d/2 - d^2/2
  let right := decreasingSlice (1+d) upper
  let left := if v ≤ 5/4 then
    increasingSlice v (5/4) + decreasingSlice (5/4) upper
    else decreasingSlice v upper
  low + right + left

private theorem early {d h : ℝ} (hsmall : h ≤ 1/4 - d)
    (hd : d ≤ 1/4) : area d h =
      7/24 - 3/2*(d-1/6)^2 + (1/4-2*d)*h - 3/4*h^2 := by
  unfold area
  dsimp only
  rw [if_pos (by linarith : 1+d+h ≤ 5/4),
    min_eq_left (by linarith : 5/4+d+h/2 ≤ 3/2)]
  unfold increasingSlice decreasingSlice
  ring

/-- Every member of the family has area at most 7/24. -/
theorem area_le {d h : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/4)
    (hh : 0 ≤ h) (hh' : h ≤ 1/2-d) : area d h ≤ 7/24 := by
  have early_bound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1/4-d) : area d x ≤ 7/24 := by
    rw [early hx' hd']
    by_cases half : 1/8 ≤ d
    · nlinarith [sq_nonneg (d-1/6), sq_nonneg x,
        mul_nonneg (show 0 ≤ 2*d-1/4 by linarith) hx]
    · have gap : 0 ≤ (1/8-d)*(1/6-(d+1/8)/6) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (x-(1/6-4/3*d)), gap]
  by_cases small : h ≤ 1/4-d
  · exact early_bound h hh small
  have base := early_bound (1/4-d) (by linarith) le_rfl
  apply le_trans _ base
  rw [early (by rfl : 1/4-d ≤ 1/4-d) hd']
  unfold area
  dsimp only
  rw [if_neg (by linarith : ¬ 1+d+h ≤ 5/4)]
  unfold decreasingSlice
  let e := h-(1/4-d)
  have he : 0 ≤ e := by dsimp [e]; linarith
  have he' : e ≤ 1/4 := by dsimp [e]; linarith
  have hb : 0 ≤ e*(1/4-e) := mul_nonneg he (by linarith)
  have hde := mul_nonneg hd he
  dsimp [e] at hb hde
  by_cases clip : 5/4+d+h/2 ≤ 3/2
  · rw [min_eq_left clip]
    nlinarith [sq_nonneg (h-(1/4-d))]
  · rw [min_eq_right (le_of_not_ge clip)]
    have extra : 0 ≤ (5/4+d+h/2-3/2)*(1/4-d) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (1/4-d)]

theorem attained : area (1/6) 0 = 7/24 := by
  rw [early (by norm_num) (by norm_num)]
  norm_num

end Erdos142TorusArea
