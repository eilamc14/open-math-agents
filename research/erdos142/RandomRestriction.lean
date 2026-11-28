import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! Deterministic extremal bounds for restrictions of progression-free sets. -/

namespace Erdos142RandomRestriction

open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- The largest size of a `k`-progression-free subset of the sample. -/
noncomputable def inducedExtremal (k : ℕ) (sample : Finset ℕ) : ℕ := by
  classical
  exact (sample.powerset.filter (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)).sup card

/-- A progression-free witness in the sample gives a lower bound. -/
theorem card_le_inducedExtremal {k : ℕ} {S sample : Finset ℕ} (hsub : S ⊆ sample)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ inducedExtremal k sample := by
  classical
  unfold inducedExtremal
  exact le_sup (mem_filter.mpr ⟨mem_powerset.mpr hsub, hfree⟩)

/-- A uniform bound for all progression-free witnesses also bounds the maximum. -/
theorem inducedExtremal_le {k b : ℕ} {sample : Finset ℕ}
    (hcap : ∀ S ⊆ sample, (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ b) :
    inducedExtremal k sample ≤ b := by
  classical
  unfold inducedExtremal
  apply Finset.sup_le
  intro S hs
  obtain ⟨hsub, hfree⟩ := mem_filter.mp hs
  exact hcap S (mem_powerset.mp hsub) hfree

/-- Adding sampled sites can only increase the restricted extremal size. -/
theorem inducedExtremal_mono (k : ℕ) : Monotone (inducedExtremal k) := by
  intro S T hST
  have hsub : S ⊆ T := hST
  exact inducedExtremal_le (fun A hAS hfree => card_le_inducedExtremal (hAS.trans hsub) hfree)

/-- Sampling all of the interval returns the ordinary extremal size. -/
theorem inducedExtremal_eq_r {k : ℕ} (hk : 1 < k) (n : ℕ) :
    inducedExtremal k (Icc 1 n) = r k n := by
  apply le_antisymm
  · exact inducedExtremal_le (fun _ hsub hfree => card_le_r hsub hfree)
  · obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer hk n
    rw [hcard]
    exact card_le_inducedExtremal hA hfree

/-- The maximum is bounded below by the restriction of one free set and
above by any uniform bound on the restrictions of all covering containers. -/
theorem container_sandwich {k lo hi : ℕ} {A sample ambient : Finset ℕ}
    {containers : Finset (Finset ℕ)}
    (hambient : sample ⊆ ambient) (hfree : (A : Set ℕ).IsAPOfLengthFree k)
    (hcover : ∀ T ⊆ ambient, (T : Set ℕ).IsAPOfLengthFree k →
      ∃ C ∈ containers, T ⊆ C)
    (hlower : lo ≤ (A ∩ sample).card)
    (hupper : ∀ C ∈ containers, (C ∩ sample).card ≤ hi) :
    lo ≤ inducedExtremal k sample ∧ inducedExtremal k sample ≤ hi := by
  constructor
  · have hinter : ((A ∩ sample : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
      intro T hT hAP
      apply hfree T _ hAP
      intro i hi
      exact (mem_inter.mp (hT hi)).1
    exact hlower.trans (card_le_inducedExtremal inter_subset_right hinter)
  · apply inducedExtremal_le
    intro T hT hTfree
    obtain ⟨C, hC, hTC⟩ := hcover T (hT.trans hambient) hTfree
    exact (card_le_card (subset_inter hTC hT)).trans (hupper C hC)

end Erdos142RandomRestriction
