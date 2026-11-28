import Mathlib

/-! A two-arc torus block for the symmetric four-term progression energy. -/

namespace Erdos142FourArc

/-- Open representatives of the arc of length 2/9 and the arc of length 1/3. -/
def InArcs (x : ℝ) : Prop :=
  (0 < x ∧ x < 2/9) ∨ (4/9 < x ∧ x < 7/9)

/-- Use the same quadratic on the two translated charts, with a lower
constant on the longer arc. -/
noncomputable def height (x : ℝ) : ℝ :=
  if x < 1/3 then x^2 else (x-1/2)^2-2

private theorem quadratic_energy {x₀ x₁ x₂ x₃ t : ℝ}
    (s₀ : x₁ = x₀+t) (s₁ : x₂ = x₁+t) (s₂ : x₃ = x₂+t) :
    x₀^2+x₃^2-x₁^2-x₂^2 = 4*t^2 := by
  rw [s₂,s₁,s₀]
  ring

set_option maxHeartbeats 4000000 in
/-- For every positively oriented representative step d≤1/2, the
four-term symmetric defect dominates the squared doubled angular step.
The input b may be any nonnegative lower bound on min(2d,1-2d). -/
theorem energy {x₀ x₁ x₂ x₃ d b : ℝ}
    (dpos : 0 < d) (dhalf : d ≤ 1/2)
    (bpos : 0 ≤ b) (bd : b ≤ 2*d) (bhalf : b ≤ 1-2*d)
    (h₀ : InArcs x₀) (h₁ : InArcs x₁) (h₂ : InArcs x₂) (h₃ : InArcs x₃)
    (s₀ : x₁=x₀+d ∨ x₁=x₀+d-1)
    (s₁ : x₂=x₁+d ∨ x₂=x₁+d-1)
    (s₂ : x₃=x₂+d ∨ x₃=x₂+d-1) :
    b^2 ≤ height x₀+height x₃-height x₁-height x₂ := by
  have ordinary : b^2 ≤ 4*d^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr bd) (show 0 ≤ 2*d+b by linarith)]
  have alternating : b^2 ≤ 4*(d-1/2)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr bhalf) (show 0 ≤ 1-2*d+b by linarith)]
  have small : b^2 ≤ 1 := by
    have hb : b ≤ 1 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1+b by linarith)]
  rcases h₀ with ⟨a₀,z₀⟩ | ⟨a₀,z₀⟩ <;>
    rcases h₁ with ⟨a₁,z₁⟩ | ⟨a₁,z₁⟩ <;>
    rcases h₂ with ⟨a₂,z₂⟩ | ⟨a₂,z₂⟩ <;>
    rcases h₃ with ⟨a₃,z₃⟩ | ⟨a₃,z₃⟩ <;>
    rcases s₀ with s₀ | s₀ <;> rcases s₁ with s₁ | s₁ <;>
    rcases s₂ with s₂ | s₂ <;>
    try (exfalso; linarith only [a₀,z₀,a₁,z₁,a₂,z₂,a₃,z₃,s₀,s₁,s₂,dpos,dhalf])
  · simp only [height, if_pos (show x₀ < 1/3 by linarith),
      if_pos (show x₁ < 1/3 by linarith), if_pos (show x₂ < 1/3 by linarith),
      if_pos (show x₃ < 1/3 by linarith)]
    rwa [quadratic_energy s₀ s₁ s₂]
  · simp only [height, if_pos (show x₀ < 1/3 by linarith),
      if_neg (show ¬ x₁ < 1/3 by linarith), if_pos (show x₂ < 1/3 by linarith),
      if_neg (show ¬ x₃ < 1/3 by linarith)]
    have h := quadratic_energy
      (show x₁-1/2=x₀+(d-1/2) by linarith)
      (show x₂=x₁-1/2+(d-1/2) by linarith)
      (show x₃-1/2=x₂+(d-1/2) by linarith)
    linarith
  · simp only [height, if_pos (show x₀ < 1/3 by linarith),
      if_neg (show ¬ x₁ < 1/3 by linarith), if_neg (show ¬ x₂ < 1/3 by linarith),
      if_pos (show x₃ < 1/3 by linarith)]
    have e₁ : (x₁-1/2)^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-(x₁-1/2) by linarith)
        (show 0 ≤ 1+(x₁-1/2) by linarith)]
    have e₂ : (x₂-1/2)^2 ≤ 1 := by
      nlinarith [mul_nonneg (show 0 ≤ 1-(x₂-1/2) by linarith)
        (show 0 ≤ 1+(x₂-1/2) by linarith)]
    linarith [sq_nonneg x₀,sq_nonneg x₃]
  · simp only [height, if_neg (show ¬ x₀ < 1/3 by linarith),
      if_pos (show x₁ < 1/3 by linarith), if_neg (show ¬ x₂ < 1/3 by linarith),
      if_pos (show x₃ < 1/3 by linarith)]
    have h := quadratic_energy
      (show x₁=x₀-1/2+(d-1/2) by linarith)
      (show x₂-1/2=x₁+(d-1/2) by linarith)
      (show x₃=x₂-1/2+(d-1/2) by linarith)
    linarith
  · simp only [height, if_neg (show ¬ x₀ < 1/3 by linarith),
      if_neg (show ¬ x₁ < 1/3 by linarith), if_neg (show ¬ x₂ < 1/3 by linarith),
      if_neg (show ¬ x₃ < 1/3 by linarith)]
    have h := quadratic_energy
      (show x₁-1/2=x₀-1/2+d by linarith)
      (show x₂-1/2=x₁-1/2+d by linarith)
      (show x₃-1/2=x₂-1/2+d by linarith)
    linarith

end Erdos142FourArc

#print axioms Erdos142FourArc.energy
