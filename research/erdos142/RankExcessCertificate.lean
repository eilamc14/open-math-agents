import RankExcess

/-! A finite prefix search for the universal excess at seventeen sampled gaps. -/

namespace Erdos142RankExcess

private def Good (y : ℕ → ℕ) (t : ℕ) : Prop :=
  y 0 = 0 ∧ MonotoneOn y (Set.Iic t) ∧
    ∀ j d : ℕ, 0 < d → j + 2*d ≤ t → y j + y (j+2*d) ≠ 2*y (j+d)

private def search (B : ℕ) (lower : ℕ → ℕ) (j : ℕ) (f : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => (List.range (B+1)).any fun u =>
      decide (f j ≤ u ∧ u + lower r ≤ B) &&
      ((List.range ((j+1)/2)).all fun v =>
        decide (f (j+1-2*(v+1)) + u ≠ 2*f (j+1-(v+1)))) &&
      search B lower (j+1) (Function.update f (j+1) u) r

private theorem tail_good {y : ℕ → ℕ} {t j r : ℕ} (hg : Good y t) (hjr : j+r ≤ t) :
    Good (fun i => y (j+i) - y j) r := by
  rcases hg with ⟨hzero, hm, hmid⟩
  have low (i : ℕ) (hi : i ≤ r) : y j ≤ y (j+i) :=
    hm (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
  refine ⟨by simp, ?_, ?_⟩
  · intro i hi k hk hik
    exact Nat.sub_le_sub_right (hm (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hi; omega))
      (Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hk; omega)) (by omega)) _
  · intro i d hd hid he
    have h₀ := low i (by omega)
    have h₁ := low (i+d) (by omega)
    have h₂ := low (i+2*d) hid
    apply hmid (j+i) d hd (by omega)
    simp only [Nat.add_assoc] at h₁ h₂ he ⊢
    omega

/-- Completeness suffices for rejecting a proposed bound. Any actual
sequence with the stated suffix bounds occurs in the enumerated branches. -/
private theorem search_complete {B : ℕ} {lower : ℕ → ℕ} {y : ℕ → ℕ} {t : ℕ}
    (hg : Good y t) (hB : y t ≤ B)
    (hsuffix : ∀ r < t, ∀ f : ℕ → ℕ, Good f r → lower r ≤ f r) :
    ∀ q j f, j + q = t → (∀ i ≤ j, f i = y i) → search B lower j f q = true := by
  intro q
  induction q with
  | zero => intro j f _ _; rfl
  | succ q ih =>
    intro j f hj hf
    have he : j+1+q=t := by omega
    have hu : y (j+1) ≤ B :=
      (hg.2.1 (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr le_rfl) (by omega)).trans hB
    have htail := hsuffix q (by omega) _ (tail_good hg (show (j+1)+q ≤ t by omega))
    rw [he] at htail
    rw [search, List.any_eq_true]
    refine ⟨y (j+1), List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨?_, by omega⟩, ?_⟩, ?_⟩
    · rw [hf j le_rfl]
      exact hg.2.1 (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
    · rw [List.all_eq_true]
      intro v hv
      have hv' := List.mem_range.mp hv
      have hv₂ : 2*(v+1) ≤ j+1 := by omega
      rw [decide_eq_true_eq, hf _ (by omega), hf _ (by omega)]
      have hm := hg.2.2 (j+1-2*(v+1)) (v+1) (by omega) (by omega)
      rwa [show j+1-2*(v+1)+2*(v+1) = j+1 by omega,
        show j+1-2*(v+1)+(v+1) = j+1-(v+1) by omega] at hm
    · apply ih (j+1) _ he
      intro i hi
      by_cases h : i = j+1
      · subst i
        simp
      · rw [Function.update_of_ne h]
        exact hf i (by omega)

private def checkedLower (t : ℕ) : ℕ :=
  [0, 0, 1, 1, 3, 3, 4, 4, 7, 8, 8, 9, 10, 11, 11, 12, 15, 17].getD t 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem rejection (t : Fin 18) :
    checkedLower t = 0 ∨ search (checkedLower t - 1) checkedLower 0 (fun _ => 0) t = false := by
  have h : ∀ t : Fin 18,
      checkedLower t = 0 ∨ search (checkedLower t - 1) checkedLower 0 (fun _ => 0) t = false := by
    decide +kernel
  exact h t

private theorem checked_lower_valid (t : ℕ) (ht : t < 18) (y : ℕ → ℕ) (hy : Good y t) :
    checkedLower t ≤ y t := by
  induction t using Nat.strong_induction_on generalizing y with
  | h t ih =>
    rcases rejection ⟨t, ht⟩ with hz | he
    · rw [hz]
      exact Nat.zero_le _
    · by_contra! hsmall
      have hsmall' : y t ≤ checkedLower t - 1 := by omega
      have hsearch := search_complete hy hsmall'
        (fun r hr f hf => ih r hr (by omega) f hf)
        t 0 (fun _ => 0) (by simp) (fun i hi => by
          have hi0 : i = 0 := by omega
          simpa [hi0] using hy.1.symm)
      rw [he] at hsearch
      contradiction

/-- The seventeen-step finite certificate transfers to the interval Roth number. -/
theorem r_three_seventeen_mul_add_seventeen_le (m : ℕ) (hm : 1 ≤ m) :
    Erdos142.r 3 (17*m+17) ≤ 17 * Erdos142.r 3 m := by
  apply r_three_le_of_prefix_excess hm (by decide : 1 ≤ 17)
  intro y hzero hmono hmid
  let z (i : ℕ) := (y i).toNat
  have hcast (i : ℕ) (hi : i ≤ 17) : (z i : ℤ) = y i := by
    have hm' := hmono (Set.mem_Iic.mpr (by decide)) (Set.mem_Iic.mpr hi) (Nat.zero_le i)
    rw [hzero] at hm'
    exact Int.toNat_of_nonneg hm'
  have hz : Good z 17 := by
    refine ⟨by simp [z, hzero], ?_, ?_⟩
    · intro i hi j hj hij
      have h := hmono hi hj hij
      exact Int.toNat_le_toNat h
    · intro j d hd hj he
      have hi := hmid j d hd hj
      apply hi
      have he' : (z j : ℤ) + (z (j+2*d) : ℤ) = 2*(z (j+d) : ℤ) := by exact_mod_cast he
      simpa only [hcast j (by omega), hcast (j+2*d) hj, hcast (j+d) (by omega)] using he'
  have he : 17 ≤ z 17 := checked_lower_valid 17 (by decide) z hz
  rw [← hcast 17 le_rfl]
  exact_mod_cast he

end Erdos142RankExcess

#print axioms Erdos142RankExcess.r_three_seventeen_mul_add_seventeen_le
