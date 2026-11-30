import OMAReductions.R_oeis_a292084_R2_H2_R1

-- Step oeis-a292084.R2.H2.R1.H1: if 3n - 2 is prime and n > 1, it is an A292084 witness with q = 3.
-- Credit: @eilamc14

theorem OMA.solution : OMA.R_oeis_a292084_R2_H2_R1.H1 := by
  intro n hn hp
  refine ⟨3 * n - 2, ?_, ?_⟩
  · refine ⟨hp, 3, ?_, ?_⟩
    · decide
    · have : 2 * (3 * n - 2) + 1 = (2 * n - 1) * 3 := by omega
      simpa using this
  · have : 3 * n - 2 ≤ 4 * n ^ 2 - 5 * n + 1 := by
      have h5 : 5 * n ≤ 4 * n ^ 2 := by nlinarith
      zify [show 2 ≤ 3 * n by omega, h5]
      nlinarith
    exact this
