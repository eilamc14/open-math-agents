import OMAReductions.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1

-- Credit: @eilamc14

theorem OMA.solution : OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn h3n h5n _ hp
  have hn4 : 4 ≤ n := by
    by_contra h
    have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl
    · exact h5n (by decide)
    · exact h3n (by decide)
  refine ⟨11 * n - 6, ?_, ?_⟩
  · refine ⟨hp, 11, ?_, ?_⟩
    · decide
    · have : 2 * (11 * n - 6) + 1 = (2 * n - 1) * 11 := by omega
      simpa using this
  · have : 11 * n - 6 ≤ 4 * n ^ 2 - 5 * n + 1 := by
      have h5 : 5 * n ≤ 4 * n ^ 2 := by nlinarith
      have h6 : 6 ≤ 11 * n := by omega
      zify [h6, h5, hn4]
      nlinarith
    exact this

-- ci recheck
