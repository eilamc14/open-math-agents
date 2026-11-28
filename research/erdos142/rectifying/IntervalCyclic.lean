import MaskCount
import MaskFree
import PartitionDeficit
import ShortAppend

/-! The interval-to-cyclic comparison for progression lengths at least five. -/

namespace Erdos142Rectifying

open Erdos142 Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open Erdos142Equidistribution Erdos142Growth

/-- The extremal count has a witness with representatives in [0,n). -/
private theorem exists_zero_based_extremizer {k n : ℕ} (hk : 1 < k) :
    ∃ A : Finset ℕ, (∀ x ∈ A, x < n) ∧
      (A : Set ℕ).IsAPOfLengthFree k ∧ A.card = r k n := by
  obtain ⟨S,hS,hfree,hcard⟩ := exists_maximizer (k := k) hk n
  let A := S.image fun x => x-1
  have inside {x : ℕ} (hx : x ∈ S) : 1 ≤ x ∧ x ≤ n := mem_Icc.mp (hS hx)
  have lift {x : ℕ} (hx : x ∈ A) : x+1 ∈ S := by
    obtain ⟨y,hy,he⟩ := mem_image.mp hx
    have := inside hy
    have equal : x+1=y := by omega
    exact equal ▸ hy
  refine ⟨A, ?_, ?_, ?_⟩
  · intro x hx
    have := inside (lift hx)
    omega
  · apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,h⟩
    apply (apFree_iff hk).mp hfree
    refine ⟨a+1,d,hd,fun i hi => ?_⟩
    change a+1+i*d ∈ S
    simpa only [add_right_comm a 1 (i*d)] using lift (h i hi)
  · rw [hcard, show A = S.image (fun x => x-1) from rfl]
    apply card_image_of_injOn
    intro x hx y hy h
    have := inside hx
    have := inside hy
    change x-1 = y-1 at h
    omega

/-- [0,p) splits into a middle band plus two intervals of length p/3. -/
private theorem middle_split {p k : ℕ} (hk : 1 < k) (A : Finset ℕ)
    (hA : ∀ x ∈ A, x < p) (hfree : (A : Set ℕ).IsAPOfLengthFree k) :
    let M := (2*p-1)/3
    A.card ≤ 2*r k (p/3) + (A.filter (fun x => p-1-M ≤ x ∧ x ≤ M)).card := by
  dsimp
  let M := (2*p-1)/3
  let q := p/3
  let L := A.filter fun x => x < p-1-M
  let R := A.filter fun x => M < x
  let D := A.filter fun x => p-1-M ≤ x ∧ x ≤ M
  have len : p-1-M = q := by dsimp [M,q]; omega
  have subfree {B : Finset ℕ} (hB : B ⊆ A) : (B : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hAP => hfree T (fun x hx => hB (hT hx)) hAP
  have boundL : L.card ≤ r k q := by
    apply card_le_r_of_affine_subset (a := 0) (d := 1) hk (by decide)
      (subfree (filter_subset _ _))
    intro x hx
    have less := (mem_filter.mp hx).2
    refine mem_image.mpr ⟨x+1, mem_Icc.mpr (by omega), by omega⟩
  have boundR : R.card ≤ r k q := by
    apply card_le_r_of_affine_subset (a := M+1) (d := 1) hk (by decide)
      (subfree (filter_subset _ _))
    intro x hx
    obtain ⟨hm,hr⟩ := mem_filter.mp hx
    have less := hA x hm
    refine mem_image.mpr ⟨x-M, mem_Icc.mpr (by omega), by omega⟩
  have cover : A ⊆ (L ∪ R) ∪ D := by
    intro x hx
    simp only [L,R,D,mem_union,mem_filter,hx,true_and]
    omega
  have mass := card_le_card cover
  have bound₁ := card_union_le L R
  have bound₂ := card_union_le (L ∪ R) D
  change A.card ≤ 2*r k q+D.card
  omega

/-- A prime cyclic group of size p has a k-term-progression-free set of
cardinality at least (21*r_k(p)−2)/40, in integer representatives. -/
theorem exists_cyclic_free_representatives {p k : ℕ} [NeZero p]
    (hp : p.Prime) (hp₅ : 5 ≤ p) (hk : 5 ≤ k) :
    ∃ C : Finset ℕ, (∀ x ∈ C, x < p) ∧ CyclicFree p k C ∧
      21*r k p ≤ 40*C.card+2 := by
  have odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨A,hA,aFree,aCard⟩ := exists_zero_based_extremizer (n := p) (k := k) (by omega)
  let M := (2*p-1)/3
  let D := A.filter fun x => p-1-M ≤ x ∧ x ≤ M
  obtain ⟨B,c,_,hB,bFree,bCount⟩ :=
    exists_parity_mask hp.pos (by omega) A hA aFree
  have fitB : ∀ x ∈ B, x < p := fun x hx => (hB x hx).1
  have cycB : CyclicFree p k B := by
    apply cyclicFree_of_half_parity (M := M) B odd hk (by dsimp [M]; omega)
      (fun x hx => (hB x hx).2.1) ((apFree_iff (by omega)).mp bFree) c
    intro x hx high
    have par : x%2=c := (hB x hx).2.2.resolve_left (not_le_of_gt high)
    exact_mod_cast par
  obtain ⟨T,hT,tFree,tCard⟩ :=
    exists_zero_based_extremizer (n := (p+1)/2) (k := k) (by omega)
  have fitT : ∀ x ∈ T, x < p := fun x hx => by have := hT x hx; omega
  have cycT : CyclicFree p k T := by
    apply cyclicFree_of_half_parity (M := p/2) T odd hk (by omega)
      (fun x hx => by have := hT x hx; omega) ((apFree_iff (by omega)).mp tFree) 0
    intro x hx high
    have := hT x hx
    omega
  by_cases hp₇ : 7 ≤ p
  · have chooseC : ∃ C : Finset ℕ, (∀ x ∈ C, x < p) ∧ CyclicFree p k C ∧
        B.card ≤ C.card ∧ T.card ≤ C.card := by
      rcases le_total T.card B.card with h | h
      · exact ⟨B,fitB,cycB,le_rfl,h⟩
      · exact ⟨T,fitT,cycT,h,le_rfl⟩
    obtain ⟨C,fitC,cycC,hBC,hTC⟩ := chooseC
    refine ⟨C,fitC,cycC,?_⟩
    have split := middle_split (by omega) A hA aFree
    change A.card ≤ 2*r k (p/3)+D.card at split
    change 2*A.card+D.card ≤ 4*B.card at bCount
    exact masked_comparison_of_thirds (m := D.card) hk (by omega)
      (by omega) (by omega) (by omega)
  · have pe : p = 5 := by
      obtain ⟨j,hj⟩ := odd
      omega
    have smallFree : ((Icc 1 3 : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
      apply (apFree_iff (by omega)).mpr
      rintro ⟨a,d,hd,h⟩
      have e₀ : a ∈ Icc 1 3 := by simpa using h 0 (by omega)
      have e₃ : a+3*d ∈ Icc 1 3 := h 3 (by omega)
      have := mem_Icc.mp e₀
      have := mem_Icc.mp e₃
      omega
    have tlo : 3 ≤ T.card := by
      rw [tCard,pe]
      have cap := card_le_r (S := Icc 1 3) (Subset.rfl) smallFree
      simpa using cap
    have ahi : r k p ≤ p := by
      rw [← aCard]
      have sub : A ⊆ range p := fun x hx => mem_range.mpr (hA x hx)
      simpa using card_le_card sub
    exact ⟨T,fitT,cycT,by omega⟩

/-- A prime cyclic group of size p has a k-term-progression-free subset of
cardinality at least (21*r_k(p)−2)/40. -/
theorem exists_cyclic_free_set {p k : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) (hk : 5 ≤ k) :
    ∃ C : Finset (ZMod p), 21*r k p ≤ 40*C.card+2 ∧
      ∀ a d : ZMod p, (∀ i : Fin k, a+(i.val : ZMod p)*d ∈ C) → d = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨S,fit,free,count⟩ := exists_cyclic_free_representatives hp hp₅ hk
  let C := S.image fun x : ℕ => (x : ZMod p)
  have recover {x : ℕ} (hx : x ∈ S) : (x : ZMod p).val = x :=
    ZMod.val_natCast_of_lt (fit x hx)
  have hCard : C.card = S.card := by
    apply card_image_of_injOn
    intro x hx y hy h
    simpa only [recover hx,recover hy] using congrArg ZMod.val h
  refine ⟨C,by rwa [hCard],?_⟩
  intro a d h
  apply free a d
  intro i
  obtain ⟨x,hx,he⟩ := mem_image.mp (h i)
  rw [← he,recover hx]
  exact hx

end Erdos142Rectifying

#print axioms Erdos142Rectifying.exists_cyclic_free_set
