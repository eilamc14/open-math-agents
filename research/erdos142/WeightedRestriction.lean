import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! A weighted lower bound from translated interval extremizers. -/

namespace Erdos142Equidistribution

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped BigOperators

/-- An interval extremizer of length L, averaged over all offsets meeting [1,N],
captures at least its cardinality divided by the number of offsets of the weight. -/
theorem weighted_restriction {k N L : ℕ} (hk : 1 < k)
    (hN : 0 < N) (hL : 0 < L) (w : ℕ → ℝ) :
    ∃ B ⊆ Icc 1 N, (B : Set ℕ).IsAPOfLengthFree k ∧
      ((r k L : ℝ) / (N+L-1 : ℕ)) * (∑ i ∈ Icc 1 N, w i) ≤ ∑ i ∈ B, w i := by
  classical
  obtain ⟨A,hA,hfree,hcard⟩ := exists_maximizer (k := k) hk L
  let T := Icc 1 (N+L-1)
  let hit (t i : ℕ) := i+L-t ∈ A
  let B (t : ℕ) := (Icc 1 N).filter (hit t)
  have free (t : ℕ) : (B t : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,h⟩
    have hzero : a ∈ B t := by simpa using h 0 (by omega)
    have hfirst : a+L-t ∈ A := (mem_filter.mp hzero).2
    have hlo : 1 ≤ a+L-t := (mem_Icc.mp (hA hfirst)).1
    apply (apFree_iff hk).mp hfree
    refine ⟨a+L-t,d,hd,fun i hi => ?_⟩
    have hm : (a+i*d)+L-t ∈ A := (mem_filter.mp (h i hi)).2
    have e : a+L-t+i*d = (a+i*d)+L-t := by omega
    exact e ▸ hm
  have count {i : ℕ} (hi : i ∈ Icc 1 N) : (T.filter (fun t => hit t i)).card = A.card := by
    have hi' := mem_Icc.mp hi
    let f (a : ℕ) := i+L-a
    have inject : Set.InjOn f A := by
      intro a ha b hb he
      have aL := (mem_Icc.mp (hA ha)).2
      have bL := (mem_Icc.mp (hA hb)).2
      dsimp [f] at he
      omega
    have image : A.image f = T.filter (fun t => hit t i) := by
      ext t
      constructor
      · intro ht
        obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
        have ha' := mem_Icc.mp (hA ha)
        apply mem_filter.mpr
        constructor
        · apply mem_Icc.mpr
          dsimp [f]
          omega
        · change i+L-(i+L-a) ∈ A
          have e : i+L-(i+L-a) = a := by omega
          rwa [e]
      · intro ht
        obtain ⟨ht,ha⟩ := mem_filter.mp ht
        change i+L-t ∈ A at ha
        have ha' := (mem_Icc.mp (hA ha)).1
        refine mem_image.mpr ⟨i+L-t,ha,?_⟩
        dsimp [f]
        omega
    rw [← image, card_image_of_injOn inject]
  have average : (∑ t ∈ T, ∑ i ∈ B t, w i) =
      (A.card : ℝ) * (∑ i ∈ Icc 1 N, w i) := by
    calc
      _ = ∑ t ∈ T, ∑ i ∈ Icc 1 N, if hit t i then w i else 0 := by
        apply sum_congr rfl
        intro t _
        exact sum_filter (hit t) w
      _ = ∑ i ∈ Icc 1 N, ∑ t ∈ T, if hit t i then w i else 0 := sum_comm
      _ = ∑ i ∈ Icc 1 N, (A.card : ℝ)*w i := by
        apply sum_congr rfl
        intro i hi
        rw [← sum_filter, sum_const, count hi, nsmul_eq_mul]
      _ = _ := by rw [mul_sum]
  have Tcard : T.card = N+L-1 := by simp [T]
  have nonempty : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨t,ht,hmax⟩ := exists_max_image T (fun t => ∑ i ∈ B t, w i) nonempty
  have hsum : (∑ t ∈ T, ∑ i ∈ B t, w i) ≤
      (T.card : ℝ) * (∑ i ∈ B t, w i) := by
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (fun u hu => hmax u hu)
  refine ⟨B t,filter_subset _ _,free t,?_⟩
  rw [average,Tcard,← hcard] at hsum
  have positive : (0 : ℝ) < (N+L-1 : ℕ) := by exact_mod_cast (show 0 < N+L-1 by omega)
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀' positive).mpr hsum

end Erdos142Equidistribution

#print axioms Erdos142Equidistribution.weighted_restriction
