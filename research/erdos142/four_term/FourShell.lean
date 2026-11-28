import Mathlib

/-! Finite summation and integer height scaling for four-term torus shells. -/

namespace Erdos142FourShell

open scoped BigOperators

/-- A four-term progression in a common shell has small total squared step
when the coordinate energies dominate four times the squared steps. -/
theorem sum_sq_le_half_width {ι : Type*} (I : Finset ι)
    (H₀ H₁ H₂ H₃ t : ι → ℝ) (lower width : ℝ)
    (energy : ∀ i ∈ I, 4*(t i)^2 ≤ H₀ i+H₃ i-H₁ i-H₂ i)
    (h₀ : ∑ i ∈ I, H₀ i ≤ lower+width)
    (h₃ : ∑ i ∈ I, H₃ i ≤ lower+width)
    (h₁ : lower ≤ ∑ i ∈ I, H₁ i)
    (h₂ : lower ≤ ∑ i ∈ I, H₂ i) :
    ∑ i ∈ I, (t i)^2 ≤ width/2 := by
  have h := Finset.sum_le_sum energy
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  linarith

/-- Scaling the lower-arc quadratic by four times the squared denominator
gives a divisible integer polynomial. -/
theorem lower_height_scale (x q : ℤ) (hq : q ≠ 0) :
    4*(q : ℝ)^2*((x : ℝ)/(q : ℝ))^2 = ((4*x^2 : ℤ) : ℝ) := by
  push_cast
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp

/-- The translated quadratic and constant offset on the upper arc also
have integer height after the same scaling. -/
theorem upper_height_scale (x q : ℤ) (hq : q ≠ 0) :
    4*(q : ℝ)^2*(((x : ℝ)/(q : ℝ)-1/2)^2-2) =
      (((2*x-q)^2-8*q^2 : ℤ) : ℝ) := by
  push_cast
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp
  ring

end Erdos142FourShell

#print axioms Erdos142FourShell.sum_sq_le_half_width
#print axioms Erdos142FourShell.lower_height_scale
#print axioms Erdos142FourShell.upper_height_scale
