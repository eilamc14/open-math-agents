import Mathlib

/-! Angular obstructions for the low upper fibres of the signed polygon. -/

namespace Erdos142UpperAxis

/-- A finite set in which every point is the midpoint of two distinct points
of the same set cannot support a real-valued strict midpoint-convex height. -/
theorem no_strict_height {q : ℕ} (S : Finset (ZMod q)) (hne : S.Nonempty)
    (hcovered : ∀ y ∈ S, ∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ x+z=y+y)
    (H : ZMod q → ℝ) :
    ¬ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ z → x+z=y+y → 2*H y < H x+H z) := by
  intro h
  obtain ⟨y, hy, hmax⟩ := S.exists_max_image H hne
  obtain ⟨x, hx, z, hz, hne', hmid⟩ := hcovered y hy
  linarith [h x hx y hy z hz hne' hmid, hmax x hx, hmax z hz]

theorem five_covered :
    let S : Finset (ZMod 5) := {0,1,3,4}
    ∀ y ∈ S, ∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ x+z=y+y := by decide

theorem seven_covered :
    let S : Finset (ZMod 7) := {0,1,2,5,6}
    ∀ y ∈ S, ∃ x ∈ S, ∃ z ∈ S, x ≠ z ∧ x+z=y+y := by decide

/-- Missing mass outside the overlap is paid for entirely by the capacity
deficit, since at least half of every reflected overlap is already missing. -/
theorem unpaired_loss_le_deficit {missing unpaired overlap best deficit : ℝ}
    (hcost : unpaired + overlap/2 ≤ missing) (hbest : best ≤ overlap)
    (hdef : missing ≤ best/2 + deficit) :
    unpaired ≤ deficit ∧ unpaired + (overlap - best)/2 ≤ deficit := by
  constructor <;> linarith

end Erdos142UpperAxis

#print axioms Erdos142UpperAxis.no_strict_height
#print axioms Erdos142UpperAxis.five_covered
#print axioms Erdos142UpperAxis.seven_covered
#print axioms Erdos142UpperAxis.unpaired_loss_le_deficit
