import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R2.H2.R2.H3.R2
-- Credit: @eilamc14
-- H1 := ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R2_H2_R2_H3_R2.H1 := by
  intro p e
  rw [Nat.coprime_iff_gcd_eq_one]
  have h : 1 + p ^ e = 1 + (p ^ e) * 1 := by simp
  rw [h, Nat.gcd_add_mul_left_left, Nat.gcd_one_left]

