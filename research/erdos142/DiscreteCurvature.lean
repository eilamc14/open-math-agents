import Mathlib

/-! A lower bound on discrete curvature accumulates quadratically across a grid. -/

namespace Erdos142ShellRigidity

/-- Nonnegative consecutive second differences imply the midpoint inequality
between the two endpoints of an even grid. -/
theorem convex_grid_midpoint (F : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ i, i+2 ≤ 2*n → 0 ≤ F i+F (i+2)-2*F (i+1)) :
    2 * F n ≤ F 0 + F (2*n) := by
  let diff (i : ℕ) := F (i+1)-F i
  have adj (i : ℕ) (hi : i+2 ≤ 2*n) : diff i ≤ diff (i+1) := by
    dsimp [diff]
    linarith [hstep i hi]
  have compare (i t : ℕ) (ht : i+t+1 ≤ 2*n) : diff i ≤ diff (i+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      exact (ih (by omega)).trans (adj (i+t) (by omega))
  have prefixBound (j : ℕ) (hj : j ≤ n) : F j-F 0 ≤ F (n+j)-F n := by
    induction j with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have increment := compare j n (by omega)
      dsimp [diff] at increment
      rw [Nat.add_comm j n, Nat.add_assoc] at increment
      linarith
  have last := prefixBound n le_rfl
  rw [← two_mul] at last
  linarith

/-- Curvature at least c at every interior point forces midpoint deficit at
least c*n². This holds for any real c and also when n=0. -/
theorem discrete_curvature_midpoint (M : ℕ → ℝ) (n : ℕ) (c : ℝ)
    (hstep : ∀ i < 2*n-1, c ≤ M i+M (i+2)-2*M (i+1)) :
    c*(n : ℝ)^2 ≤ M 0+M (2*n)-2*M n := by
  let F (i : ℕ) := M i - c/2*(i : ℝ)^2
  have convex (i : ℕ) (hi : i+2 ≤ 2*n) : 0 ≤ F i+F (i+2)-2*F (i+1) := by
    have lower := hstep i (by omega)
    simp only [F, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    nlinarith
  have mid := convex_grid_midpoint F n convex
  simp only [F, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat] at mid
  nlinarith

/-- A potential of range at most H cannot sustain more than 2H/n²
curvature across every interior grid point. -/
theorem curvature_range_barrier (M : ℕ → ℝ) (n : ℕ) (c H : ℝ)
    (hlo : 0 ≤ M n) (hleft : M 0 ≤ H) (hright : M (2*n) ≤ H)
    (hstep : ∀ i < 2*n-1, c ≤ M i+M (i+2)-2*M (i+1)) :
    c*(n : ℝ)^2 ≤ 2*H := by
  linarith [discrete_curvature_midpoint M n c hstep]

end Erdos142ShellRigidity

#print axioms Erdos142ShellRigidity.discrete_curvature_midpoint

#print axioms Erdos142ShellRigidity.curvature_range_barrier
