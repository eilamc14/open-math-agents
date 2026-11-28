import Mathlib

/-! The coordinate calculation for lifting modular digit relations to the torus. -/

namespace Erdos142DigitCarry

/-- A digit congruence absorbs the integer carry from two chosen offsets. -/
theorem midpoint_mod_one (i j k : ZMod 11) (s t : ℝ) (c : ℤ)
    (hoffset : 2 * (t - s) = (c : ℝ))
    (hdigits : i + k = j + j + (c : ZMod 11)) :
    ∃ z : ℤ, ((i.val : ℝ) + s) / 11 + ((k.val : ℝ) + s) / 11 -
      2 * (((j.val : ℝ) + t) / 11) = (z : ℝ) := by
  let a : ℤ := (i.val : ℤ) + k.val - (j.val + j.val + c)
  have ha : (a : ZMod 11) = 0 := by
    simp only [a, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hdigits, sub_self]
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a 11).mp ha
  change (i.val : ℤ) + k.val - (j.val + j.val + c) = 11 * z at hz
  have hreal : (i.val : ℝ) + k.val - (j.val + j.val + c) = 11 * (z : ℝ) := by
    exact_mod_cast hz
  refine ⟨z, ?_⟩
  linarith

/-- Within one fixed offset, the lifted real representative determines the digit. -/
theorem injective_at_offset (s : ℝ) :
    Function.Injective (fun i : ZMod 11 => ((i.val : ℝ) + s) / 11) := by
  intro i j h
  have hvals : (i.val : ℝ) = j.val := by linarith
  apply ZMod.val_injective 11
  exact_mod_cast hvals

end Erdos142DigitCarry
