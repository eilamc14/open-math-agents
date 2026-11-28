import Mathlib

/-! Algebra for the parallel-edge redistribution in the three-term shell. -/

namespace Erdos142ParallelFibres

/-- Interpolating the lower endpoints at different heights leaves their
sum unchanged when the two affine edges have the same slope. -/
theorem mixed_fold_bound {x y z slope pc nc top px nz cy : ℝ}
    (hmid : x + z = 2 * y)
    (hwidth : 2 * top - (slope * y + pc) - (slope * y + nc) ≤ 1/2)
    (hp : slope * x + pc < px) (hn : slope * z + nc < nz)
    (hc : cy ≤ top) :
    2 * cy - px - nz < 1/2 := by
  have h := congrArg (fun t : ℝ => slope * t) hmid
  nlinarith only [h, hwidth, hp, hn, hc]

/-- The two right edges move by the same distance; the left edges
move by twice that distance in total. -/
theorem width_preserved {lp hp ln hn shift dp dn : ℝ}
    (h : dp + dn = 2 * shift) :
    (hp + shift - (lp + dp)) + (hn + shift - (ln + dn)) =
      (hp - lp) + (hn - ln) := by linarith

/-- Converting a newly ordered strip of half-width into a logarithmic exponent. -/
theorem exponent_gain {A B J V : ℝ} (hA : 0 < A) :
    (1/4 - (B - (V-J)/2)/(2*A)) - (1/4 - B/(2*A)) = (V-J)/(4*A) := by
  field_simp
  ring

end Erdos142ParallelFibres

#print axioms Erdos142ParallelFibres.mixed_fold_bound
#print axioms Erdos142ParallelFibres.width_preserved
#print axioms Erdos142ParallelFibres.exponent_gain
