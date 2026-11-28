import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib

namespace IntervalRecord
open Finset
open Set.IsAPOfLengthFree (maxCard)

/-- Checking progressions from their first two entries suffices. -/
private theorem free_of_checked {k : ℕ} (hk : 1 < k) (S : Finset ℕ)
    (check : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ i : Fin k, a + i.val * (b - a) ∉ S) :
    (S : Set ℕ).IsAPOfLengthFree k := by
  rintro t ht ⟨a, d, hcard, heq⟩
  exfalso
  have entry (i : ℕ) (hi : i < k) : a + i * d ∈ S := by
    apply ht
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, rfl⟩
  have ha : a ∈ S := by simpa using entry 0 (by omega)
  have hb : a + d ∈ S := by simpa using entry 1 hk
  by_cases hd : d = 0
  · subst d
    have eq_single : t = {a} := by
      ext x
      rw [heq]
      constructor
      · rintro ⟨i, _, rfl⟩
        simp
      · intro hx
        rcases Set.mem_singleton_iff.mp hx with rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
    change t.encard = (k : ℕ∞) at hcard
    rw [eq_single, Set.encard_singleton] at hcard
    have : (1 : ℕ) = k := by exact_mod_cast hcard
    omega
  · obtain ⟨i, hi⟩ := check a ha (a+d) hb (by omega)
    exact hi (by simpa using entry i i.isLt)

/-- Any admissible set certifies a lower bound for the pinned extremal function. -/
private theorem lower_of_set {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ maxCard k N := by
  unfold maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    simpa [Nat.card_Icc] using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

/-- Deleting the last integer costs at most one element. -/
theorem succ_upper (k N : ℕ) : maxCard k (N+1) ≤ maxCard k N + 1 := by
  unfold maxCard at ⊢
  apply csSup_le'
  rintro _ ⟨S, hs, hf, rfl⟩
  change S.card ≤ maxCard k N + 1
  have hsub : S.erase (N+1) ⊆ Icc 1 N := by
    intro x hx
    obtain ⟨hne, hx⟩ := mem_erase.mp hx
    have h := mem_Icc.mp (hs hx)
    exact mem_Icc.mpr ⟨h.1, by omega⟩
  have hfree : (↑(S.erase (N+1)) : Set ℕ).IsAPOfLengthFree k := by
    intro t ht
    apply hf
    exact ht.trans (fun _ hx => mem_of_mem_erase hx)
  have h := lower_of_set hsub hfree
  by_cases last : N+1 ∈ S
  · have e := card_erase_add_one last
    omega
  · rw [erase_eq_of_notMem last] at h
    exact Nat.le_succ_of_le h

/-- A witness with 68 elements and no nonconstant 5-term progression. -/
def witness : Finset ℕ :=
  {1, 2, 3, 6, 7, 10, 11, 12, 13, 15, 18, 20,
   21, 22, 23, 25, 26, 27, 28, 31, 32, 35, 36, 37,
   38, 40, 43, 45, 46, 47, 48, 50, 51, 52, 56, 57,
   60, 61, 62, 63, 68, 70, 71, 72, 73, 75, 77, 78,
   81, 82, 87, 90, 95, 96, 97, 98, 100, 101, 103, 104,
   108, 109, 110, 111, 113, 114, 115, 116}

theorem lower : 68 ≤ maxCard 5 116 := by
  have size : witness.card = 68 := by decide +kernel
  rw [← size]
  apply lower_of_set (S := witness) (by decide +kernel)
  apply free_of_checked (by decide)
  decide +kernel

/-- The input is the last published entry of the OEIS A003004 b-file. -/
theorem exact_of_published (h115 : maxCard 5 115 = 67) : maxCard 5 116 = 68 := by
  have upper : maxCard 5 116 ≤ maxCard 5 115 + 1 := succ_upper 5 115
  have lo := lower
  omega

end IntervalRecord
