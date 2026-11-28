import Mathlib

/-! A divisibility obstruction for propagation of a column in interval
progression transversals. The product bound also allows repeated distances
when the distances are given by an indexed family. -/

namespace Erdos142ColumnExtension

open Finset

/-- If each step from `1` to `L` divides one of the distances, their LCM
divides the product of all distances. -/
theorem initial_lcm_dvd_prod {ι : Type*} (holes : Finset ι) (distance : ι → ℕ)
    (L : ℕ)
    (cover : ∀ d ∈ Icc 1 L, ∃ i ∈ holes, d ∣ distance i) :
    (Icc 1 L).lcm id ∣ ∏ i ∈ holes, distance i := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨i, hi, hdi⟩ := cover d hd
  exact hdi.trans (dvd_prod_of_mem distance hi)

/-- At most `t` positive distances of size at most `p*L` can cover every
step up to `L` only if the displayed LCM bound holds. -/
theorem initial_lcm_le_pow {ι : Type*} (holes : Finset ι) (distance : ι → ℕ)
    {p L t : ℕ} (hp : 0 < p) (hL : 0 < L)
    (hcard : holes.card ≤ t)
    (hpos : ∀ i ∈ holes, 0 < distance i)
    (hupper : ∀ i ∈ holes, distance i ≤ p*L)
    (cover : ∀ d ∈ Icc 1 L, ∃ i ∈ holes, d ∣ distance i) :
    (Icc 1 L).lcm id ≤ (p*L)^t := by
  have hprod : 0 < ∏ i ∈ holes, distance i := by
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi => (hpos i hi).ne')
  calc
    _ ≤ ∏ i ∈ holes, distance i := Nat.le_of_dvd hprod (initial_lcm_dvd_prod holes distance L cover)
    _ ≤ (p*L)^holes.card := prod_le_pow_card holes distance (p*L) hupper
    _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos hp hL) hcard

/-- A large initial LCM supplies a step that divides none of the distances. -/
theorem exists_step_dvd_no_hole {ι : Type*} (holes : Finset ι) (distance : ι → ℕ)
    {p L t : ℕ} (hp : 0 < p) (hL : 0 < L)
    (hcard : holes.card ≤ t)
    (hpos : ∀ i ∈ holes, 0 < distance i)
    (hupper : ∀ i ∈ holes, distance i ≤ p*L)
    (hlcm : (p*L)^t < (Icc 1 L).lcm id) :
    ∃ d ∈ Icc 1 L, ∀ i ∈ holes, ¬ d ∣ distance i := by
  by_contra! h
  exact hlcm.not_ge (initial_lcm_le_pow holes distance hp hL hcard hpos hupper h)

end Erdos142ColumnExtension

#print axioms Erdos142ColumnExtension.initial_lcm_dvd_prod
#print axioms Erdos142ColumnExtension.initial_lcm_le_pow
#print axioms Erdos142ColumnExtension.exists_step_dvd_no_hole
