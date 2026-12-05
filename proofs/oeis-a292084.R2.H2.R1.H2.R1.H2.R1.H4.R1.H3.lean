import OMAReductions.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1_H4_R1

-- Credit: @eilamc14

theorem OMA.solution : OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro n hn h3 h5 _ _ h13 _ _ hp
  have hbig : 7 ≤ n := by
    by_contra h
    have : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact h5 (by decide)
    · exact h3 (by decide)
    · exact h5 (by decide)
    · exact h3 (by decide)
    · exact h13 (by decide)
  refine ⟨23 * n - 12, ?_, ?_⟩
  · refine ⟨hp, 23, ?_, ?_⟩
    · decide
    · have : 2 * (23 * n - 12) + 1 = (2 * n - 1) * 23 := by omega
      simpa using this
  · have : 23 * n - 12 ≤ 4 * n ^ 2 - 5 * n + 1 := by
      have hb : 5 * n ≤ 4 * n ^ 2 := by nlinarith
      have hs : 12 ≤ 23 * n := by omega
      zify [hs, hb, hbig]
      nlinarith
    exact this

-- ci recheck

-- ci recheck 2
