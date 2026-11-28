import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-! Finite shell certificates for the pinned four-term extremal function. -/

namespace Erdos142FourCertificate

open Finset
open scoped BigOperators

/-- The indices of the interval [1,N] whose digits are in every block and
whose total height is contained in the certificate shell. -/
noncomputable def windowSet {ι : Type*} (I : Finset ι) (N : ℕ)
    (allowed : ι → ℕ → Prop) (height : ι → ℕ → ℝ)
    (lower width : ℝ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun a =>
    (∀ i ∈ I, allowed i a) ∧ lower ≤ ∑ i ∈ I, height i a ∧
      ∑ i ∈ I, height i a ≤ lower+width

/-- The integer short-vector exclusion implies the real separation required
by the shell, provided all moduli are at most Q. -/
theorem short_real_of_integer {ι : Type*} (I : Finset ι)
    (q residue : ι → ℕ) (Q m : ℕ) (width : ℝ)
    (hq : ∀ i ∈ I, 0 < q i ∧ q i ≤ Q)
    (hwidth : 2*width*(Q : ℝ)^2 ≤ (m : ℝ))
    (hexclude : m < ∑ i ∈ I, (residue i)^2) :
    2*width < ∑ i ∈ I, ((residue i : ℝ)/(q i : ℝ))^2 := by
  have h := Finset.sum_le_sum (s := I) (fun i hi => show (residue i : ℝ)^2 ≤
      (Q : ℝ)^2*((residue i : ℝ)/(q i : ℝ))^2 from by
    have hqp : 0 < (q i : ℝ) := by exact_mod_cast (hq i hi).1
    have hqQ : (q i : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (hq i hi).2
    have hr : 0 ≤ (residue i : ℝ)/(q i : ℝ) := by positivity
    have hstep : (residue i : ℝ) ≤ (Q : ℝ)*((residue i : ℝ)/(q i : ℝ)) := by
      calc
        (residue i : ℝ) = (q i : ℝ)*((residue i : ℝ)/(q i : ℝ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hqQ hr
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hstep _)
  rw [← Finset.mul_sum] at h
  have he : (m : ℝ) < ∑ i ∈ I, (residue i : ℝ)^2 := by
    exact_mod_cast hexclude
  have hprod := hwidth.trans_lt (he.trans_le h)
  rw [mul_comm (2*width) ((Q : ℝ)^2)] at hprod
  exact lt_of_mul_lt_mul_left hprod (sq_nonneg (Q : ℝ))

/-- Digit energy and separation certify progression-freeness in exactly the
finite-set predicate used by the pinned definition of r. -/
theorem windowSet_free {ι : Type*} (I : Finset ι) (N : ℕ)
    (allowed : ι → ℕ → Prop) (height stepSq : ι → ℕ → ℝ) (lower width : ℝ)
    (energy : ∀ i ∈ I, ∀ a d : ℕ, (∀ j : Fin 4, allowed i (a+j.val*d)) →
      stepSq i d ≤ height i a + height i (a+3*d) -
        height i (a+d) - height i (a+2*d))
    (separated : ∀ d : ℕ, 0 < d → d < N → 2*width < ∑ i ∈ I, stepSq i d) :
    ((windowSet I N allowed height lower width : Finset ℕ) : Set ℕ).IsAPOfLengthFree 4 := by
  classical
  intro T hsub hAP
  obtain ⟨a,d,hcard,hterms⟩ := hAP
  have member (i : ℕ) (hi : i < 4) : a+i*d ∈ T := by
    rw [hterms]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hdp : 0 < d := by
    by_contra! hn
    have hd0 : d=0 := by omega
    have hT : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms,hd0]
        rintro _ ⟨i,_,rfl⟩
        simp
      · apply Set.singleton_subset_iff.mpr
        simpa using member 0 (by decide)
    rw [hT] at hcard
    norm_num at hcard
  have hmem (i : ℕ) (hi : i < 4) :
      a+i*d ∈ windowSet I N allowed height lower width := hsub (member i hi)
  have hextract (i : ℕ) (hi : i < 4) :
      a+i*d ∈ Icc 1 N ∧ (∀ t ∈ I, allowed t (a+i*d)) ∧
        lower ≤ ∑ t ∈ I, height t (a+i*d) ∧
        ∑ t ∈ I, height t (a+i*d) ≤ lower+width :=
    mem_filter.mp (hmem i hi)
  have hN := (mem_Icc.mp (hextract 3 (by decide)).1).2
  have hdN : d < N := by omega
  have hsum := Finset.sum_le_sum (s := I) (fun i hi => energy i hi a d
    (fun j => (hextract j.val j.isLt).2.1 i hi))
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib] at hsum
  have ha := (hextract 0 (by decide)).2.2.2
  have hb := (hextract 1 (by decide)).2.2.1
  have hc := (hextract 2 (by decide)).2.2.1
  have he := (hextract 3 (by decide)).2.2.2
  simp only [zero_mul, add_zero] at ha
  simp only [one_mul] at hb
  linarith only [hsum, ha, hb, hc, he, separated d hdp hdN]

/-- The certified window cardinality is a lower bound for the pinned r₄(N). -/
theorem windowSet_card_le_r {ι : Type*} (I : Finset ι) (N : ℕ)
    (allowed : ι → ℕ → Prop) (height stepSq : ι → ℕ → ℝ) (lower width : ℝ)
    (energy : ∀ i ∈ I, ∀ a d : ℕ, (∀ j : Fin 4, allowed i (a+j.val*d)) →
      stepSq i d ≤ height i a + height i (a+3*d) -
        height i (a+d) - height i (a+2*d))
    (separated : ∀ d : ℕ, 0 < d → d < N → 2*width < ∑ i ∈ I, stepSq i d) :
    (windowSet I N allowed height lower width).card ≤ Erdos142.r 4 N := by
  classical
  change _ ≤ Set.IsAPOfLengthFree.maxCard 4 N
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hS
  · exact ⟨_, filter_subset _ _, windowSet_free I N allowed height stepSq lower width energy separated, rfl⟩

/-- A computable integer candidate can certify its cardinality by proving
membership in the real-valued reference window. -/
theorem candidate_card_le_r {ι : Type*} (I : Finset ι) (N : ℕ)
    (allowed : ι → ℕ → Prop) (height stepSq : ι → ℕ → ℝ) (lower width : ℝ)
    (energy : ∀ i ∈ I, ∀ a d : ℕ, (∀ j : Fin 4, allowed i (a+j.val*d)) →
      stepSq i d ≤ height i a + height i (a+3*d) -
        height i (a+d) - height i (a+2*d))
    (separated : ∀ d : ℕ, 0 < d → d < N → 2*width < ∑ i ∈ I, stepSq i d)
    (candidate : Finset ℕ) (hsub : candidate ⊆ windowSet I N allowed height lower width) :
    candidate.card ≤ Erdos142.r 4 N :=
  (card_le_card hsub).trans (windowSet_card_le_r I N allowed height stepSq lower width energy separated)

end Erdos142FourCertificate

#print axioms Erdos142FourCertificate.short_real_of_integer
#print axioms Erdos142FourCertificate.windowSet_free
#print axioms Erdos142FourCertificate.windowSet_card_le_r
#print axioms Erdos142FourCertificate.candidate_card_le_r
