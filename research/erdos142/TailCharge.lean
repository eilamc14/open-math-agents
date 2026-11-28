import Mathlib

namespace Erdos142TailCharge

/-- Two losses capped by the lower fibre width still cover any affordable gain. -/
theorem capped_charge {p n width gain : ℝ} (hp : 0 ≤ p) (hn : 0 ≤ n)
    (hw : 0 ≤ width) (hsum : gain ≤ p+n) (hcap : gain ≤ width) :
    gain ≤ min p width + min n width := by
  rcases le_total p width with h | h
  · rw [min_eq_left h]
    rcases le_total n width with h' | h'
    · rwa [min_eq_left h']
    · rw [min_eq_right h']; linarith
  · rw [min_eq_right h]
    linarith [le_min hn hw]

/-- At each tail end the two angular branches supply one full capped length. -/
theorem endpoint_length (e width : ℝ) :
    2 * (e/2 - max 0 ((e-width)/2)) = min e width := by
  rcases le_total e width with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; ring
  · rw [min_eq_right h, max_eq_right (by linarith)]; ring

/-- Opposite end strips fit in the same tail interval without overlap. -/
theorem no_double_charge {p n k : ℝ} (h : p+n ≤ 2*k) :
    p/2 ≤ k-n/2 := by linarith

end Erdos142TailCharge

#print axioms Erdos142TailCharge.capped_charge
#print axioms Erdos142TailCharge.endpoint_length
#print axioms Erdos142TailCharge.no_double_charge
