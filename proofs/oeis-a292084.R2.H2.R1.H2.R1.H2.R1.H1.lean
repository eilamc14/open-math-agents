import OMAReductions.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1

-- Credit: @eilamc14

theorem OMA.solution : OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn h3n h5n hp
  have hn3 : 3 ≤ n := by
    by_contra h
    have : n = 2 := by omega
    subst this
    exact h5n (by decide)
  refine ⟨7 * n - 4, ?_, ?_⟩
  · refine ⟨hp, 7, ?_, ?_⟩
    · decide
    · have : 2 * (7 * n - 4) + 1 = (2 * n - 1) * 7 := by omega
      simpa using this
  · have : 7 * n - 4 ≤ 4 * n ^ 2 - 5 * n + 1 := by
      have h5 : 5 * n ≤ 4 * n ^ 2 := by nlinarith
      have h4 : 4 ≤ 7 * n := by omega
      zify [h4, h5, hn3]
      nlinarith
    exact this

-- ci recheck

-- ci recheck 2

-- ci recheck 3
