import OMAReductions.R_oeis_a292084_R2

-- Step oeis-a292084.R2.H1: every prime p with 2p + 1 = (2n - 1) q, q prime, n > 1, is at least 7.
-- Credit: @eilamc14

theorem OMA.solution : OMA.R_oeis_a292084_R2.H1 := by
  intro n hn p hg
  obtain ⟨hp, q, hq, heq⟩ := hg
  by_contra hlt
  have hk : 3 ≤ 2 * n - 1 := by omega
  have hq2 : 2 ≤ q := hq.two_le
  have hmul : 6 ≤ (2 * n - 1) * q := Nat.mul_le_mul hk hq2
  interval_cases p
  · exact absurd hp Nat.not_prime_zero
  · exact absurd hp Nat.not_prime_one
  · have : (2 * n - 1) * q = 5 := heq.symm
    omega
  · have heq' : (2 * n - 1) * q = 7 := heq.symm
    have hdvd : 2 * n - 1 ∣ 7 := ⟨q, heq'.symm⟩
    have h7 : Nat.Prime 7 := by decide
    rcases (Nat.dvd_prime h7).mp hdvd with h1 | h1
    · omega
    · rw [h1] at heq'
      simp at heq'
      exact hq.ne_one heq'
  · exact absurd hp (by decide : ¬ Nat.Prime 4)
  · have heq' : (2 * n - 1) * q = 11 := heq.symm
    have hdvd : 2 * n - 1 ∣ 11 := ⟨q, heq'.symm⟩
    have h11 : Nat.Prime 11 := by decide
    rcases (Nat.dvd_prime h11).mp hdvd with h1 | h1
    · omega
    · rw [h1] at heq'
      simp at heq'
      exact hq.ne_one heq'
  · exact absurd hp (by decide : ¬ Nat.Prime 6)

-- ci recheck
