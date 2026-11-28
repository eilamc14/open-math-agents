import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! Relative stability of the progression-free extremal function under
sublinear changes in the interval length. The imported accepted LeftToSolve
reduction supplies subadditivity, monotonicity and the extremizer criterion. -/

namespace Erdos142Stability
open Finset Filter Asymptotics Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped Topology

/-- Two translated extremizers separated by N empty integers fit in [1,3N]. -/
theorem double_le_triple {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    2 * r k N ≤ r k (3*N) := by
  classical
  obtain ⟨S,hS,hfree,hcard⟩ := exists_maximizer (k := k) (by omega) N
  let T := S.image (fun x => 2*N+x)
  let U := S ∪ T
  have bounds {x : ℕ} (hx : x ∈ S) : 1 ≤ x ∧ x ≤ N := mem_Icc.mp (hS hx)
  have shifted {x : ℕ} (hx : x ∈ T) : 2*N < x ∧ x ≤ 3*N := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have := bounds hu
    omega
  have band {x : ℕ} (hx : x ∈ U) : (1 ≤ x ∧ x ≤ N) ∨ (2*N < x ∧ x ≤ 3*N) :=
    (mem_union.mp hx).elim (fun h => Or.inl (bounds h)) (fun h => Or.inr (shifted h))
  have inside : U ⊆ Icc 1 (3*N) := by
    intro x hx
    have := band hx
    exact mem_Icc.mpr (by omega)
  have disj : Disjoint S T := disjoint_left.mpr fun x hs ht => by
    have := bounds hs
    have := shifted ht
    omega
  have size : U.card = 2*S.card := by
    rw [show U = S ∪ T from rfl, card_union_of_disjoint disj]
    have : T.card = S.card := card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)
    omega
  have noAP := (apFree_iff (by omega : 1 < k)).mp hfree
  have freeU : (U : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨a,d,hd,h⟩
    have first : a ∈ U := by simpa using h 0 (by omega)
    have second : a + d ∈ U := by simpa using h 1 (by omega)
    have third : a + 2*d ∈ U := h 2 (by omega)
    have small : d ≤ N := by
      have := band first
      have := band second
      have := band third
      omega
    by_cases start : a ≤ N
    · have low (i : ℕ) (hi : i < k) : a+i*d ≤ N := by
        induction i with
        | zero => simpa using start
        | succ j ih =>
          have prev := ih (by omega)
          have cur := band (h (j+1) hi)
          rw [Nat.succ_mul] at cur ⊢
          omega
      apply noAP ⟨a,d,hd,?_⟩
      intro i hi
      rcases mem_union.mp (h i hi) with hs | ht
      · exact hs
      · have := shifted ht
        have := low i hi
        omega
    · have ha := band first
      apply noAP ⟨a-2*N,d,hd,?_⟩
      intro i hi
      rcases mem_union.mp (h i hi) with hs | ht
      · have := bounds hs
        omega
      · obtain ⟨x,hx,he⟩ := mem_image.mp ht
        have : a-2*N+i*d = x := by omega
        exact this ▸ hx
  rw [hcard, ← size]
  exact card_le_r inside freeU

/-- An integral, uniform bound on the relative change over a short interval. -/
theorem relative_increment {k : ℕ} (hk : 3 ≤ k) {h N : ℕ} (j : ℕ)
    (fit : 3^j*h ≤ N) :
    2^j * (r k (N+h) - r k N) ≤ r k N := by
  have grow (i : ℕ) : 2^i * r k h ≤ r k (3^i*h) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        2^(i+1)*r k h = 2*(2^i*r k h) := by ring
        _ ≤ 2*r k (3^i*h) := Nat.mul_le_mul_left 2 ih
        _ ≤ r k (3*(3^i*h)) := double_le_triple hk _
        _ = _ := by congr 1; ring
  have add := r_add_le (k := k) (by omega) N h
  exact (Nat.mul_le_mul_left (2^j) (show r k (N+h) - r k N ≤ r k h by omega)).trans
    ((grow j).trans (r_mono (by omega) fit))

/-- Sublinear perturbations preserve the asymptotic equivalence class. -/
theorem sublinear_perturbation {k : ℕ} (hk : 3 ≤ k) {h : ℕ → ℕ}
    (small : (fun N => (h N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ))) :
    (fun N => (r k (N+h N) : ℝ)) ~[atTop] (fun N => (r k N : ℝ)) := by
  change (fun N => (r k (N+h N) : ℝ) - r k N) =o[atTop] _
  rw [isLittleO_iff] at small ⊢
  intro ε hε
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/ε) (by norm_num : (1 : ℝ) < 2)
  have hthree : (0 : ℝ) < 3^j := by positivity
  filter_upwards [small (show 0 < (3^j : ℝ)⁻¹ by positivity)] with N hN
  simp only [Real.norm_eq_abs, Nat.abs_cast] at hN
  have hfit : 3^j*h N ≤ N := by
    exact_mod_cast (show (3:ℝ)^j*(h N : ℝ) ≤ N by
      calc
        _ ≤ 3^j*((3^j : ℝ)⁻¹*(N:ℝ)) := mul_le_mul_of_nonneg_left hN hthree.le
        _ = _ := by field_simp)
  have mono := r_mono (k := k) (by omega) (show N ≤ N+h N by omega)
  have inc := relative_increment hk j hfit
  have bound : (2:ℝ)^j*((r k (N+h N):ℝ)-r k N) ≤ r k N := by
    exact_mod_cast (show 2^j*(r k (N+h N)-r k N) ≤ r k N from inc)
  have hmono : (r k N : ℝ) ≤ r k (N+h N) := by exact_mod_cast mono
  simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmono), Nat.abs_cast]
  have he : 1 ≤ ε*(2:ℝ)^j := by
    have := (div_lt_iff₀ hε).mp hj
    linarith
  calc
    _ ≤ ε * 2^j * ((r k (N+h N):ℝ) - r k N) := by
      simpa using mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hmono)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left bound hε.le

end Erdos142Stability
