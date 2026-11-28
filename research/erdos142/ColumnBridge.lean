import Mathlib

/-! A residue omitted by both periodic sides of a strip of full rows. -/

namespace Erdos142ColumnBridge

/-- With a patch of `ℓ` rows between two periodic sides, choose `a` rows on
the left and `d - ℓ - a` rows on the right. Any residue below both `d` and
`ℓ + β` can be omitted from the two sides by such a choice. -/
theorem exists_window_missing {ℓ d β x : ℤ}
    (hℓ : 0 ≤ ℓ) (hℓd : ℓ ≤ d) (hβ : 0 ≤ β) (hβd : β < d)
    (hx : 0 ≤ x) (hxd : x < d) (hxp : x < ℓ + β) :
    ∃ a : ℤ, 0 ≤ a ∧ a ≤ d - ℓ ∧
      (∀ y : ℤ, d - a ≤ y → y < d → y % d ≠ x) ∧
      (∀ y : ℤ, β + ℓ ≤ y → y < β + d - a → y % d ≠ x) := by
  by_cases hsmall : x < ℓ
  · refine ⟨d - ℓ, by omega, le_rfl, ?_, ?_⟩
    · intro y hy hyd
      rw [Int.emod_eq_of_lt (by omega) hyd]
      omega
    · intro y hy hyd
      omega
  · refine ⟨d - x - 1, by omega, by omega, ?_, ?_⟩
    · intro y hy hyd
      rw [Int.emod_eq_of_lt (by omega) hyd]
      omega
    · intro y hy hyr
      by_cases hyd : y < d
      · rw [Int.emod_eq_of_lt (by omega) hyd]
        omega
      · have hmod : y % d = y - d := by
          calc
            y % d = ((y - d) + d) % d := by rw [Int.sub_add_cancel]
            _ = (y - d) % d := Int.add_emod_right (y - d) d
            _ = y - d := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]
        omega

end Erdos142ColumnBridge
