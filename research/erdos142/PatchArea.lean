import Mathlib

/-! A measure bound for a set containing at most one point in each fiber of
coordinatewise reduction modulo one half inside the unit square. -/

namespace Erdos142PatchArea

open Set MeasureTheory
open scoped Function

private def square (a : ℝ) : Set (ℝ × ℝ) :=
  Ico 0 a ×ˢ Ico 0 a

private noncomputable def shift (i : Bool) : ℝ := if i then 1 / 2 else 0

/-- The four shifts from the half-square to the quadrants of the unit square. -/
noncomputable def offset (i : Bool × Bool) : ℝ × ℝ :=
  (shift i.1, shift i.2)

private lemma square_half_volume : volume (square (1 / 2)) = 1 / 4 := by
  have h : (0 : ℝ) ≤ 1 / 2 := by norm_num
  change (volume.prod volume) (square (1 / 2)) = _
  rw [square, Measure.prod_prod, Real.volume_Ico, sub_zero,
    ← ENNReal.ofReal_mul h]
  rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  norm_num

private lemma cover_half (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
    ∃ i : Bool, x - shift i ∈ Ico (0 : ℝ) (1 / 2) := by
  rcases hx with ⟨hx₀, hx₁⟩
  by_cases hi : x < 1 / 2
  · exact ⟨false, by simpa [shift] using And.intro hx₀ hi⟩
  · refine ⟨true, ?_⟩
    change 0 ≤ x - 1 / 2 ∧ x - 1 / 2 < 1 / 2
    constructor <;> linarith

/-- One representative per half-translation fiber allows at most a quarter of
the area of the unit square. The Boolean pairs index the four translations. -/
theorem volume_le_quarter {B : Set (ℝ × ℝ)} (hB : MeasurableSet B)
    (hunit : B ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)
    (hunique : ∀ t ∈ Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2),
      ∀ i j : Bool × Bool, t + offset i ∈ B → t + offset j ∈ B → i = j) :
    volume B ≤ 1 / 4 := by
  let slice (i : Bool × Bool) :=
    square (1 / 2) ∩ ((· + offset i) ⁻¹' B)
  have hm (i) : MeasurableSet (slice i) :=
    (measurableSet_Ico.prod measurableSet_Ico).inter (hB.preimage (measurable_id.add_const _))
  have hd : Pairwise (Disjoint on slice) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun t hti htj =>
      hij (hunique t hti.1 i j hti.2 htj.2)
  have hcover : B ⊆ ⋃ i, (· + -offset i) ⁻¹' slice i := by
    intro x hx
    obtain ⟨i, hi⟩ := cover_half x.1 (hunit hx).1
    obtain ⟨j, hj⟩ := cover_half x.2 (hunit hx).2
    refine mem_iUnion.mpr ⟨(i, j), ?_⟩
    change x - offset (i, j) ∈ slice (i, j)
    exact ⟨⟨hi, hj⟩, by simpa using hx⟩
  calc
    volume B ≤ volume (⋃ i, (· + -offset i) ⁻¹' slice i) := measure_mono hcover
    _ ≤ ∑' i, volume ((· + -offset i) ⁻¹' slice i) := measure_iUnion_le _
    _ = ∑' i, volume (slice i) := by simp only [measure_preimage_add_right]
    _ = volume (⋃ i, slice i) := (measure_iUnion hd hm).symm
    _ ≤ volume (square (1 / 2)) := measure_mono (iUnion_subset fun _ => inter_subset_left)
    _ = 1 / 4 := square_half_volume

/-- The base half-square attains the area bound. -/
theorem exists_volume_quarter :
    ∃ B : Set (ℝ × ℝ), MeasurableSet B ∧ B ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧
      (∀ t ∈ Ico (0 : ℝ) (1 / 2) ×ˢ Ico (0 : ℝ) (1 / 2),
        ∀ i j : Bool × Bool, t + offset i ∈ B → t + offset j ∈ B → i = j) ∧
      volume B = 1 / 4 := by
  refine ⟨square (1 / 2), measurableSet_Ico.prod measurableSet_Ico, ?_, ?_,
    square_half_volume⟩
  · exact Set.prod_mono (Ico_subset_Ico_right (by norm_num))
      (Ico_subset_Ico_right (by norm_num))
  · intro t ht i j hi hj
    have zero_shift (index : Bool × Bool) (hm : t + offset index ∈ square (1 / 2)) :
        index = (false, false) := by
      obtain ⟨a, b⟩ := index
      have ha₀ := ht.1.1
      have hb₀ := ht.2.1
      have ha : t.1 + shift a < 1 / 2 := hm.1.2
      have hb : t.2 + shift b < 1 / 2 := hm.2.2
      cases a <;> cases b <;> simp_all [shift] <;> linarith
    exact (zero_shift i hi).trans (zero_shift j hj).symm

end Erdos142PatchArea
