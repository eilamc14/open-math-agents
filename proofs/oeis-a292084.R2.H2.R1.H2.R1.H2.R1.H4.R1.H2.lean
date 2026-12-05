import OMAReductions.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1_H4_R1

-- Credit: @eilamc14

theorem OMA.solution : OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro n hn h3 h5 _ _ _ _ hp
  have hbig : 6 ≤ n := by
    by_contra h
    have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h5 (by decide)
    · exact h3 (by decide)
    · exact h5 (by decide)
    · exact h3 (by decide)
  refine ⟨19 * n - 10, ?_, ?_⟩
  · refine ⟨hp, 19, ?_, ?_⟩
    · decide
    · have : 2 * (19 * n - 10) + 1 = (2 * n - 1) * 19 := by omega
      simpa using this
  · have : 19 * n - 10 ≤ 4 * n ^ 2 - 5 * n + 1 := by
      have hb : 5 * n ≤ 4 * n ^ 2 := by nlinarith
      have hs : 10 ≤ 19 * n := by omega
      zify [hs, hb, hbig]
      nlinarith
    exact this

-- ci recheck

-- ci recheck 2

-- ci recheck 3
