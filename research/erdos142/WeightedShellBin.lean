import Mathlib

namespace Erdos142WeightedShellBin

/-- A common bin of quantized sums bounds the true summed midpoint defect.
Only the two endpoint roundoff errors enter the upper bound. -/
theorem defect_of_rounded_bin {ι : Type*} (I : Finset ι)
    (hx hy hz qx qy qz cost : ι → ℝ) {err lo width : ℝ}
    (xround : ∀ i ∈ I, hx i ≤ qx i + err)
    (zround : ∀ i ∈ I, hz i ≤ qz i + err)
    (yround : ∀ i ∈ I, qy i ≤ hy i)
    (energy : ∀ i ∈ I, cost i ≤ hx i + hz i - 2 * hy i)
    (xbin : ∑ i ∈ I, qx i ≤ lo + width)
    (zbin : ∑ i ∈ I, qz i ≤ lo + width)
    (ybin : lo ≤ ∑ i ∈ I, qy i) :
    ∑ i ∈ I, cost i ≤ 2 * (width + I.card * err) := by
  have he := Finset.sum_le_sum energy
  have hx' := Finset.sum_le_sum xround
  have hz' := Finset.sum_le_sum zround
  have hy' := Finset.sum_le_sum yround
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at he hx' hz'
  linarith

end Erdos142WeightedShellBin

#print axioms Erdos142WeightedShellBin.defect_of_rounded_bin
