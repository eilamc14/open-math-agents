import OMAReductions.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1

-- Credit: @eilamc14

theorem OMA.solution : OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro n hn h3n h5n _ _ hp
  have hn4 : 4 ≤ n := by
    by_contra h
    have : n = 2 ∨ n = 3 := by omega
    rcases this with rfl | rfl
    · exact h5n (by decide)
    · exact h3n (by decide)
  refine ⟨13 * n - 7, ?_, ?_⟩
  · refine ⟨hp, 13, ?_, ?_⟩
    · decide
    · have : 2 * (13 * n - 7) + 1 = (2 * n - 1) * 13 := by omega
      simpa using this
  · have : 13 * n - 7 ≤ 4 * n ^ 2 - 5 * n + 1 := by
      have h5 : 5 * n ≤ 4 * n ^ 2 := by nlinarith
      have h7 : 7 ≤ 13 * n := by omega
      zify [h7, h5, hn4]
      nlinarith
    exact this

-- ci recheck
