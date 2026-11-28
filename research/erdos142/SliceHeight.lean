import Mathlib

/-! Real-variable inequalities used to exclude the remaining triangle from a local
extension of the EHPS torus polygon. -/

namespace Erdos142SliceHeight

/-- A convex height cannot rise at an intermediate point and then satisfy the
indicated upper bound at the right endpoint. -/
theorem convex_height_contradiction {s : Set ℝ} {g : ℝ → ℝ} {a b c v : ℝ}
    (hconvex : ConvexOn ℝ s g) (hb : b ∈ s) (hv : v ∈ s)
    (hba : b < a) (hav : a < v) (hbc : b < c) (hcv : c < v)
    (hrise : g b < g c) (hupper : 2 * g v ≤ g a + g b) : False := by
  have hc := hconvex.le_max_of_mem_Icc hb hv ⟨hbc.le, hcv.le⟩
  have hgv : g b < g v := by
    by_contra! hle
    rw [max_eq_left hle] at hc
    linarith
  have ha := hconvex.le_max_of_mem_Icc hb hv ⟨hba.le, hav.le⟩
  rw [max_eq_right hgv.le] at ha
  linarith

/-- The real parameters (b,c,v) used in the slice proof exist whenever the
point lies between (p) and (1/2-p) and the gap leaves (p+1/4) in the old
left slice. -/
theorem exists_slice_parameters {p a ε : ℝ} (hp : 0 ≤ p)
    (hpa : p < a) (haq : a < 1 / 2 - p)
    (hgap : 1 / 2 - p + ε < p + 1 / 4) :
    ∃ b c v : ℝ,
      p < b ∧ b < a ∧ b < 1 / 2 - a ∧
      c = b + 1 / 4 ∧ 1 / 2 - p + ε < c ∧
      v = (a + b) / 2 + 1 / 4 ∧ a < v ∧ c < v ∧ v < 1 / 2 := by
  have hbound : p < min a (1 / 2 - a) := lt_min hpa (by linarith)
  obtain ⟨b, hpb, hsmall⟩ := exists_between hbound
  have hba := hsmall.trans_le (min_le_left _ _)
  have hbc := hsmall.trans_le (min_le_right _ _)
  refine ⟨b, b + 1 / 4, (a + b) / 2 + 1 / 4,
    hpb, hba, hbc, rfl, ?_, rfl, ?_, ?_, ?_⟩ <;> linarith

end Erdos142SliceHeight
