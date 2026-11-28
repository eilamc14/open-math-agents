import Mathlib

/-! Weighted double counting for a collection of strides and their witnesses. -/

namespace Erdos142StrideCover

open Finset ArithmeticFunction

/-- If each stride has at least `E` active witnesses while each witness
has at most `L` total active weight, then the total stride weight times
`E` is at most `L` times the number of witnesses. -/
theorem weighted_incidence_bound {ι κ : Type*} (strides : Finset ι) (witnesses : Finset κ)
    (active : ι → κ → Prop) [DecidableRel active] (weight : ι → ℝ) (E L : ℝ)
    (hweight : ∀ d ∈ strides, 0 ≤ weight d)
    (hlower : ∀ d ∈ strides, E ≤ ((witnesses.filter (active d)).card : ℝ))
    (hupper : ∀ w ∈ witnesses, ∑ d ∈ strides.filter (fun d => active d w), weight d ≤ L) :
    E * (∑ d ∈ strides, weight d) ≤ L * (witnesses.card : ℝ) := by
  calc
    E * (∑ d ∈ strides, weight d) = ∑ d ∈ strides, E * weight d := mul_sum _ _ _
    _ ≤ ∑ d ∈ strides, ((witnesses.filter (active d)).card : ℝ) * weight d := by
      exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hlower d hd) (hweight d hd)
    _ = ∑ d ∈ strides, ∑ _w ∈ witnesses.filter (active d), weight d := by
      simp only [sum_const, nsmul_eq_mul]
    _ = ∑ w ∈ witnesses, ∑ d ∈ strides.filter (fun d => active d w), weight d := by
      simp only [sum_filter]
      exact sum_comm
    _ ≤ ∑ _w ∈ witnesses, L := sum_le_sum hupper
    _ = L * (witnesses.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- If active strides divide a witness's positive difference, the sum of
their von Mangoldt weights is at most the log of that difference. -/
theorem active_weight_le_log {κ : Type*} (strides : Finset ℕ) (active : ℕ → κ → Prop)
    [DecidableRel active] (difference : κ → ℕ) {w : κ} (hpos : 0 < difference w)
    (hdiv : ∀ d ∈ strides, active d w → d ∣ difference w) :
    ∑ d ∈ strides.filter (fun d => active d w), vonMangoldt d ≤
      Real.log (difference w : ℝ) := by
  rw [← vonMangoldt_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hstride, ha⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨hdiv d hstride ha, hpos.ne'⟩
  · intro d _ _
    exact vonMangoldt_nonneg

/-- The double count with von Mangoldt weights and a common bound on all
positive witness differences. -/
theorem divisor_stride_bound {κ : Type*} (strides : Finset ℕ) (witnesses : Finset κ)
    (active : ℕ → κ → Prop) [DecidableRel active] (difference : κ → ℕ) (E : ℝ) (n : ℕ)
    (hpos : ∀ w ∈ witnesses, 0 < difference w)
    (hsize : ∀ w ∈ witnesses, difference w ≤ n)
    (hdiv : ∀ d ∈ strides, ∀ w ∈ witnesses, active d w → d ∣ difference w)
    (hlower : ∀ d ∈ strides, E ≤ ((witnesses.filter (active d)).card : ℝ)) :
    E * (∑ d ∈ strides, vonMangoldt d) ≤ Real.log (n : ℝ) * (witnesses.card : ℝ) := by
  apply weighted_incidence_bound strides witnesses active (fun d => vonMangoldt d)
    E (Real.log (n : ℝ)) (fun _ _ => vonMangoldt_nonneg) hlower
  intro w hw
  apply (active_weight_le_log strides active difference (hpos w hw) (fun d hd => hdiv d hd w hw)).trans
  exact Real.log_le_log (by exact_mod_cast hpos w hw) (by exact_mod_cast hsize w hw)

end Erdos142StrideCover
