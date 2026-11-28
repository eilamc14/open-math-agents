import GeometricScales
import BlockProduct

/-! Relative density losses over geometric scales with arbitrary starting length. -/

namespace Erdos142UniformScales
open Erdos142 Finset Real Erdos142GeometricScales
open OMA.R_Erdos142_erdos_142_variants_lower_R3

noncomputable def relativeLoss (k q h j : ℕ) : ℝ :=
  (j : ℝ)*log q + log (r k h) - log (r k (q^j*h))

private theorem r_pos {k n : ℕ} (hk : 3 ≤ k) (hn : 0 < n) : 0 < (r k n : ℝ) :=
  lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hn) (exp_pos _)) (behrend_le hk n)

private theorem relativeLoss_mono {k q h : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) (hh : 0 < h) :
    Monotone (relativeLoss k q h) := by
  apply monotone_nat_of_le_succ
  intro j
  have hq' : 0 < q := by omega
  have posj := r_pos hk (Nat.mul_pos (pow_pos hq' j) hh)
  have posj' := r_pos hk (Nat.mul_pos (pow_pos hq' (j+1)) hh)
  have u := r_mul_le (k := k) (by omega) (q^j*h) q
  rw [show q * (q^j*h) = q^(j+1)*h by ring] at u
  have hu : (r k (q^(j+1)*h) : ℝ) ≤ (q : ℝ)*r k (q^j*h) := by exact_mod_cast u
  have v := log_le_log posj' hu
  rw [log_mul (Nat.cast_pos.mpr hq').ne' posj.ne'] at v
  unfold relativeLoss
  push_cast
  linarith

/-- The loss bound depends only on the dilation, even for an arbitrarily large base. -/
theorem relativeLoss_bound {k q h : ℕ} (hk : 3 ≤ k)
    (hq : 2 ≤ q) (hh : 0 < h) (j : ℕ) :
    relativeLoss k q h j ≤ log 2 + 4*√((j : ℝ)*log q) := by
  have hq' : 0 < q := by omega
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq'
  have powpos := pow_pos hq' j
  have probound : (r k (q^j) : ℝ)*r k h ≤ 2*r k (q^j*h) := by
    exact_mod_cast Erdos142BlockProduct.two_mul_product k (q^j) h hk
  have v := log_le_log (mul_pos (r_pos hk powpos) (r_pos hk hh)) probound
  rw [log_mul (r_pos hk powpos).ne' (r_pos hk hh).ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) (r_pos hk (Nat.mul_pos powpos hh)).ne'] at v
  have b := behrend_le hk (q^j)
  push_cast at b
  have be := log_le_log (mul_pos (pow_pos hqr j) (exp_pos _)) b
  rw [log_mul (pow_pos hqr j).ne' (exp_pos _).ne', log_exp, log_pow] at be
  unfold relativeLoss
  linarith

/-- The exceptional count is uniform over every starting interval length h. -/
theorem uniform_exceptional_windows {k q h : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (hh : 0 < h) (J w : ℕ) (δ : ℝ) :
    δ * ((range J).filter (fun j =>
      δ ≤ relativeLoss k q h (j+w) - relativeLoss k q h j)).card ≤
      (w : ℝ)*(log 2 + 4*√(((J+w : ℕ) : ℝ)*log q)) := by
  have start : 0 ≤ relativeLoss k q h 0 := by simp [relativeLoss]
  exact (sliding_windows _ (relativeLoss_mono hk hq hh) start J w δ).trans
    (mul_le_mul_of_nonneg_left (relativeLoss_bound hk hq hh (J+w))
      (Nat.cast_nonneg w))

/-- Split an interval into the powers of two in its binary expansion. The
sum charges each scale at most once and allows any comparison density. -/
theorem binary_upper (F : ℕ → ℝ) (zero : F 0 = 0)
    (split : ∀ a b, F (a+b) ≤ F a + F b) (density : ℝ) (j : ℕ) :
    ∀ v < 2^j, F v ≤ (v : ℝ)*density +
      ∑ i ∈ range j, max 0 (F (2^i) - (2:ℝ)^i*density) := by
  induction j with
  | zero =>
    intro v hv
    have : v = 0 := by simpa using hv
    simp [this, zero]
  | succ j ih =>
    intro v hv
    rw [sum_range_succ]
    let cost := max 0 (F (2^j) - (2:ℝ)^j*density)
    have cost_pos : 0 ≤ cost := le_max_left _ _
    by_cases small : v < 2^j
    · linarith [ih v small]
    · have remainder : v - 2^j < 2^j := by
        rw [pow_succ] at hv
        omega
      have decomp : 2^j + (v - 2^j) = v := by omega
      have num : ((v - 2^j : ℕ) : ℝ) = (v : ℝ) - (2:ℝ)^j := by
        rw [Nat.cast_sub (by omega : 2^j ≤ v), Nat.cast_pow, Nat.cast_ofNat]
      have ub := ih _ remainder
      rw [num, sub_mul] at ub
      have ub' := split (2^j) (v-2^j)
      rw [decomp] at ub'
      linarith [le_max_right 0 (F (2^j) - (2:ℝ)^j*density)]

end Erdos142UniformScales

#print axioms Erdos142UniformScales.relativeLoss_bound
#print axioms Erdos142UniformScales.uniform_exceptional_windows
#print axioms Erdos142UniformScales.binary_upper
