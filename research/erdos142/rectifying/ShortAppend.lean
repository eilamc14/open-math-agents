import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! A uniform growth bound for interval progression-free extremizers of length at least five. -/

namespace Erdos142Growth

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- A short appended interval cannot contain two terms of a crossing AP.
The four terms forced into the longer left interval cannot fit at that step. -/
theorem append_gain {k U V G : ℕ} (hk : 5 ≤ k)
    (short : V ≤ G+1) (gap : U ≤ 3*(G+1)) :
    r k U + r k V ≤ r k (U+G+V) := by
  classical
  obtain ⟨A,hA,afree,acard⟩ := exists_maximizer (k := k) (by omega) U
  obtain ⟨B,hB,bfree,bcard⟩ := exists_maximizer (k := k) (by omega) V
  let R := B.image (fun x => U+G+x)
  let S := A ∪ R
  have left {x : ℕ} (hx : x ∈ A) : 1 ≤ x ∧ x ≤ U := mem_Icc.mp (hA hx)
  have right {x : ℕ} (hx : x ∈ R) : U+G < x ∧ x ≤ U+G+V := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    have := mem_Icc.mp (hB hb)
    omega
  have band {x : ℕ} (hx : x ∈ S) : (1 ≤ x ∧ x ≤ U) ∨
      (U+G < x ∧ x ≤ U+G+V) := (mem_union.mp hx).elim (Or.inl ∘ left) (Or.inr ∘ right)
  have disjoint : Disjoint A R := disjoint_left.mpr fun x ha hr => by
    have := left ha
    have := right hr
    omega
  have card : S.card = A.card + B.card := by
    rw [show S = A ∪ R from rfl, card_union_of_disjoint disjoint]
    congr 1
    exact card_image_of_injective _ (fun x y he => Nat.add_left_cancel he)
  have fit : S ⊆ Icc 1 (U+G+V) := by
    intro x hx
    have := band hx
    exact mem_Icc.mpr (by omega)
  have free : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨a,d,hd,h⟩
    have first : a ∈ S := by simpa using h 0 (by omega)
    have last : a+(k-1)*d ∈ S := h _ (by omega)
    have first_pos : 1 ≤ a := by have := band first; omega
    by_cases ha : a ≤ U
    · by_cases hl : a+(k-1)*d ≤ U
      · apply (apFree_iff (by omega)).mp afree
        refine ⟨a,d,hd,fun i hi => ?_⟩
        have le : i*d ≤ (k-1)*d := Nat.mul_le_mul_right d (by omega)
        rcases mem_union.mp (h i hi) with hm | hm
        · exact hm
        · have := right hm
          omega
      · have big : G+1 ≤ d := by
          by_contra! hsmall
          have all (i : ℕ) (hi : i < k) : a+i*d ≤ U := by
            induction i with
            | zero => simpa using ha
            | succ i ih =>
              have prev := ih (by omega)
              have curr := band (h (i+1) hi)
              rw [Nat.succ_mul] at curr ⊢
              omega
          exact hl (all (k-1) (by omega))
        have prev : a+(k-2)*d ≤ U := by
          have hb₁ := band (h (k-2) (by omega))
          have hb₂ := band last
          have eq : (k-1)*d = (k-2)*d+d := by
            rw [show k-1 = k-2+1 by omega, Nat.add_mul, one_mul]
          omega
        have le : 3*d ≤ (k-2)*d := Nat.mul_le_mul_right d (by omega)
        omega
    · apply (apFree_iff (by omega)).mp bfree
      refine ⟨a-(U+G),d,hd,fun i hi => ?_⟩
      have pos : U+G < a := by have := band first; omega
      rcases mem_union.mp (h i hi) with hm | hm
      · have := left hm
        omega
      · obtain ⟨v,hv,he⟩ := mem_image.mp hm
        have eq : a-(U+G)+i*d = v := by omega
        exact eq ▸ hv
  rw [acard,bcard,← card]
  exact card_le_r fit free

/-- At every n≥2, a dilation by 3/2 increases r_k by at least a factor 8/7
for k≥5. Integer rounding is included. -/
theorem growth_three_halves {k n : ℕ} (hk : 5 ≤ k) (hn : 2 ≤ n) :
    8 * r k n ≤ 7 * r k (3*n/2) := by
  let G := (n-1)/3
  let V := n/2-G
  have short : V ≤ G+1 := by dsimp [V,G]; omega
  have gap : n ≤ 3*(G+1) := by dsimp [G]; omega
  have size : n ≤ 7*V := by dsimp [V,G]; omega
  have target : n+G+V = 3*n/2 := by dsimp [V,G]; omega
  have ha := append_gain (V := V) hk short gap
  rw [target] at ha
  have hb := (r_mono (k := k) (by omega) size).trans (r_mul_le (by omega) V 7)
  omega

/-- The sharper multiplicative growth estimate with a single-unit rounding loss. -/
theorem growth_three_halves_sharp {k n : ℕ} (hk : 5 ≤ k) (hn : 2 ≤ n) :
    7 * r k n ≤ 6 * r k (3*n/2) + 1 := by
  let G := (n-1)/3
  let V := n/2-G
  have short : V ≤ G+1 := by dsimp [V,G]; omega
  have gap : n ≤ 3*(G+1) := by dsimp [G]; omega
  have size : n ≤ 6*V+1 := by dsimp [V,G]; omega
  have target : n+G+V = 3*n/2 := by dsimp [V,G]; omega
  have ha := append_gain (V := V) hk short gap
  rw [target] at ha
  have hmono := r_mono (k := k) (by omega) size
  have hsplit := r_add_le (k := k) (by omega) (6*V) 1
  have hmul := r_mul_le (k := k) (by omega) V 6
  have hone : r k 1 ≤ 1 := by
    obtain ⟨A,hA,_,eq⟩ := exists_maximizer (k := k) (by omega) 1
    rw [eq]
    simpa using card_le_card hA
  omega

/-- Combining interval growth and the two reflected masked bounds. -/
theorem masked_comparison {R m C Q : ℕ} (growth : 7*Q ≤ 6*C+1)
    (split : R ≤ 2*Q+m) (reflected : 2*R+m ≤ 4*C) :
    21*R ≤ 40*C+2 := by omega

/-- Specialize the arithmetic comparison to q=floor(p/3) and the half-interval
lower bound on the cyclic maximum. -/
theorem masked_comparison_of_thirds {k p m C : ℕ} (hk : 5 ≤ k) (hp : 6 ≤ p)
    (half : r k ((p+1)/2) ≤ C)
    (split : r k p ≤ 2*r k (p/3)+m) (reflected : 2*r k p+m ≤ 4*C) :
    21*r k p ≤ 40*C+2 := by
  have grow := growth_three_halves_sharp (n := p/3) hk (by omega)
  have mono := r_mono (k := k) (by omega : 1 < k)
    (show 3*(p/3)/2 ≤ (p+1)/2 by omega)
  exact masked_comparison (Q := r k (p/3)) (by omega) split reflected

end Erdos142Growth

#print axioms Erdos142Growth.growth_three_halves

#print axioms Erdos142Growth.growth_three_halves_sharp
#print axioms Erdos142Growth.masked_comparison_of_thirds
