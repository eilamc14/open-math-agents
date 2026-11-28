import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! Finite capacity and distribution bounds for affine partitions of AP-free sets. -/

namespace Erdos142Equidistribution

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3
open scoped BigOperators

/-- Pull a progression-free set in a positive-step affine interval back to [1,M]. -/
theorem card_le_r_of_affine_subset {k M a d : ℕ} (hk : 1 < k) (hd : 0 < d)
    {B : Finset ℕ} (hfree : (B : Set ℕ).IsAPOfLengthFree k)
    (hB : B ⊆ (Icc 1 M).image (fun j => a + d*(j-1))) : B.card ≤ r k M := by
  let S := (Icc 1 M).filter (fun j => a+d*(j-1) ∈ B)
  have start {j : ℕ} (hj : j ∈ S) : 1 ≤ j :=
    (mem_Icc.mp (mem_filter.mp hj).1).1
  have inj : Set.InjOn (fun j : ℕ => a+d*(j-1)) S := by
    intro i hi j hj he
    have eq := Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
    have := start hi
    have := start hj
    omega
  have image : S.image (fun j => a+d*(j-1)) = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    · intro hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (hB hx)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,hx⟩)
  have free : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨b,e,he,h⟩
    apply (apFree_iff hk).mp hfree
    have hb : 1 ≤ b := start (by simpa using h 0 (by omega))
    refine ⟨a+d*(b-1),d*e,Nat.mul_pos hd he,fun i hi => ?_⟩
    have hx : b+i*e-1 = b-1+i*e := by omega
    have hm : a+d*(b+i*e-1) ∈ B := (mem_filter.mp (h i hi)).2
    rw [hx] at hm
    change a+d*(b-1)+i*(d*e) ∈ B
    convert hm using 1; ring
  rw [← image, card_image_of_injOn inj]
  exact card_le_r (filter_subset _ _) free

variable {ι : Type*}

/-- The deficit of any collection of cells is at most the deficit of the entire partition. -/
theorem subset_deficit_le {I J : Finset ι} (hJI : J ⊆ I) (cap cnt : ι → ℕ)
    (hc : ∀ i ∈ I, cnt i ≤ cap i) :
    (∑ i ∈ J, cap i) - (∑ i ∈ J, cnt i) ≤
      (∑ i ∈ I, cap i) - (∑ i ∈ I, cnt i) := by
  rw [← Finset.sum_tsub_distrib J (fun i hi => hc i (hJI hi)), ← Finset.sum_tsub_distrib I hc]
  exact sum_le_sum_of_subset hJI

/-- In a uniform-capacity partition, the L¹ distance from the uniform mass profile
is at most twice the total capacity deficit. -/
theorem sum_abs_sub_mean_le {I : Finset ι} (hI : I.Nonempty) (cnt : ι → ℕ) (cap : ℕ)
    (hc : ∀ i ∈ I, cnt i ≤ cap) :
    (∑ i ∈ I, |(cnt i : ℚ) - (∑ j ∈ I, (cnt j : ℚ))/(I.card : ℚ)|) ≤
      2 * ((I.card : ℚ) * cap - ∑ i ∈ I, (cnt i : ℚ)) := by
  let total := ∑ i ∈ I, (cnt i : ℚ)
  let mean := total/(I.card : ℚ)
  have cardpos : (0 : ℚ) < I.card := by exact_mod_cast card_pos.mpr hI
  have total_le : total ≤ (I.card : ℚ)*cap := by
    simpa [total, mul_comm] using
      (sum_le_sum (fun i hi => (Nat.cast_le.mpr (hc i hi) : (cnt i : ℚ) ≤ cap)) :
        (∑ i ∈ I, (cnt i : ℚ)) ≤ ∑ _i ∈ I, (cap : ℚ))
  have hm : mean ≤ cap := (div_le_iff₀ cardpos).mpr (by simpa [mul_comm] using total_le)
  have balance : (I.card : ℚ) * mean = total := by
    dsimp [mean]
    field_simp
  change (∑ i ∈ I, |(cnt i : ℚ) - mean|) ≤ 2*((I.card : ℚ)*cap-total)
  calc
    _ ≤ ∑ i ∈ I, ((cap : ℚ) - cnt i + ((cap : ℚ) - mean)) := by
      apply sum_le_sum
      intro i hi
      rw [abs_le]
      constructor <;> linarith [show (cnt i : ℚ) ≤ cap by exact_mod_cast hc i hi]
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      change (I.card : ℚ) * cap - total + (I.card : ℚ) * (cap - mean) = _
      linarith [balance]

variable [DecidableEq ι]

/-- A cell of a labelled partition covered by an affine interval of length at
most M contributes at most r_k(M), even when the covering intervals overlap. -/
theorem cell_cap {A : Finset ℕ} {k M : ℕ} (hk : 1 < k)
    (hA : (A : Set ℕ).IsAPOfLengthFree k) (label : ℕ → ι)
    (i : ι) {a d : ℕ} (hd : 0 < d)
    (hfit : A.filter (fun x => label x = i) ⊆ (Icc 1 M).image (fun j => a+d*(j-1))) :
    (A.filter (fun x => label x = i)).card ≤ r k M := by
  apply card_le_r_of_affine_subset hk hd _ hfit
  exact fun T hT hAP => hA T (fun x hx => (mem_filter.mp (hT hx)).1) hAP

/-- The unnormalized total variation from equally splitting the mass of A
is bounded by the total capacity deficit for a partition into affine cells. -/
theorem affine_partition_tv {A : Finset ℕ} {I : Finset ι} {k M : ℕ}
    (hk : 1 < k) (hI : I.Nonempty) (hA : (A : Set ℕ).IsAPOfLengthFree k)
    (label : ℕ → ι) (cover : ∀ x ∈ A, label x ∈ I)
    (place step : ι → ℕ) (positive : ∀ i ∈ I, 0 < step i)
    (fit : ∀ i ∈ I, A.filter (fun x => label x = i) ⊆
      (Icc 1 M).image (fun j => place i + step i*(j-1))) :
    (∑ i ∈ I, |((A.filter fun x => label x = i).card : ℚ) - (A.card : ℚ)/I.card|) ≤
      2 * ((I.card : ℚ) * r k M - A.card) := by
  let cnt (i : ι) := (A.filter fun x => label x = i).card
  have mass : A.card = ∑ i ∈ I, cnt i :=
    Finset.card_eq_sum_card_fiberwise cover
  have massQ : (A.card : ℚ) = ∑ i ∈ I, (cnt i : ℚ) := by exact_mod_cast mass
  have cap : ∀ i ∈ I, cnt i ≤ r k M := fun i hi =>
    cell_cap hk hA label i (positive i hi) (fit i hi)
  change (∑ i ∈ I, |(cnt i : ℚ) - (A.card : ℚ)/I.card|) ≤
      2 * ((I.card : ℚ) * r k M - A.card)
  rw [massQ]
  exact sum_abs_sub_mean_le hI cnt (r k M) cap

/-- Index by an interval of length d*M and by the residue modulo d. -/
def blockResidue (d M x : ℕ) : ℕ × ℕ := (x / (d*M), x % d)

/-- Explicit interval-by-residue specialization for L consecutive intervals
of length d*M, starting at zero. -/
theorem block_residue_tv {A : Finset ℕ} {k L d M : ℕ} (hk : 1 < k)
    (hL : 0 < L) (hd : 0 < d) (hM : 0 < M)
    (hA : (A : Set ℕ).IsAPOfLengthFree k) (hfit : ∀ x ∈ A, x < L*(d*M)) :
    (∑ i ∈ (range L ×ˢ range d),
      |((A.filter fun x => blockResidue d M x = i).card : ℚ) -
        (A.card : ℚ)/(L*d : ℕ)|) ≤ 2 * (((L*d : ℕ) : ℚ)*r k M - A.card) := by
  have hI : (range L ×ˢ range d).Nonempty := by
    refine ⟨(0,0),mem_product.mpr ?_⟩
    exact ⟨mem_range.mpr hL,mem_range.mpr hd⟩
  have cover (x : ℕ) (hx : x ∈ A) : blockResidue d M x ∈ range L ×ˢ range d :=
    mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hd hM)).mpr
      (by simpa [Nat.mul_comm] using hfit x hx)), mem_range.mpr (Nat.mod_lt _ hd)⟩
  have cell (i : ℕ × ℕ) (_hi : i ∈ range L ×ˢ range d) :
      A.filter (fun x => blockResidue d M x = i) ⊆
        (Icc 1 M).image (fun j => i.1*(d*M)+i.2+d*(j-1)) := by
    intro x hx
    have e := (mem_filter.mp hx).2
    have e1 : x / (d*M) = i.1 := congrArg Prod.fst e
    have e2 : x % d = i.2 := congrArg Prod.snd e
    let t := x/d%M
    have ht : t < M := Nat.mod_lt _ hM
    refine mem_image.mpr ⟨t+1,mem_Icc.mpr (by omega),?_⟩
    have q : t + M*(x/(d*M)) = x/d := by
      simpa [t, Nat.div_div_eq_div_mul] using Nat.mod_add_div (x/d) M
    have qx : x % d + d*(x/d) = x := Nat.mod_add_div x d
    rw [Nat.add_sub_cancel, ← e1, ← e2]
    calc
      x/(d*M)*(d*M)+x%d+d*t = x%d+d*(t+M*(x/(d*M))) := by ring
      _ = x := by rw [q, qx]
  simpa only [Finset.card_product, Finset.card_range] using
    affine_partition_tv hk hI hA (blockResidue d M) cover
      (fun i => i.1*(d*M)+i.2) (fun _ => d) (fun _ _ => hd) cell

end Erdos142Equidistribution

#print axioms Erdos142Equidistribution.affine_partition_tv

#print axioms Erdos142Equidistribution.block_residue_tv
