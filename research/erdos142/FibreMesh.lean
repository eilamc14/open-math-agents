import Mathlib

namespace Erdos142FibreMesh

/-- Once a strictly convex mesh has returned to its initial height, every
later value is larger, and each intermediate value is at most the return height. -/
theorem mesh_return (F : ℕ → ℝ) {b c : ℕ}
    (hb : 0 < b) (hc : b < c) (hab : F 0 ≤ F b)
    (hstep : ∀ i, i + 2 ≤ c → F (i+1) - F i < F (i+2) - F (i+1)) :
    (∀ i ≤ b, F i ≤ F b) ∧ F b < F c := by
  let d (i : ℕ) := F (i+1) - F i
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j < c) : d i ≤ d j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (ih (by omega)).trans (le_of_lt (hstep j (by omega)))
  have nonpos (i : ℕ) (hi : i ≤ b) (hdi : d i ≤ 0) : F i ≤ F 0 := by
    have step (k : ℕ) (hk : k < i) : F (k+1) ≤ F k := by
      have h := (mono k i (by omega) (by omega)).trans hdi
      dsimp [d] at h
      linarith
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      exact (step i (by omega)).trans
        (ih (by omega) ((mono i (i+1) (by omega) (by omega)).trans hdi)
          (fun k hk => step k (by omega)))
  have increasing (i j : ℕ) (hij : i ≤ j) (hj : j ≤ c) (hdi : 0 < d i) :
      F i ≤ F j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have h := hdi.trans_le (mono i j (by omega) (by omega))
      dsimp [d] at h
      linarith [ih (by omega)]
  constructor
  · intro i hi
    by_cases h : d i ≤ 0
    · exact (nonpos i hi h).trans hab
    · exact increasing i b hi (by omega) (lt_of_not_ge h)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    have hsign : 0 ≤ d k := by
      by_contra! h
      have prev := nonpos k (by omega) (le_of_lt h)
      dsimp [d] at h
      linarith
    have pos : 0 < d (k+1) := hsign.trans_lt (hstep k (by omega))
    by_cases last : k+2 = c
    · dsimp [d] at pos
      subst c
      linarith
    · have rest := increasing (k+2) c (by omega) le_rfl
          (pos.trans_le (mono (k+1) (k+2) (by omega) (by omega)))
      dsimp [d] at pos
      linarith

end Erdos142FibreMesh

#print axioms Erdos142FibreMesh.mesh_return
