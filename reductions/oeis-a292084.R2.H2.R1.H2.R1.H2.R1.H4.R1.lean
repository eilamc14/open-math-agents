import OMAReductions.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a292084.R2.H2.R1.H2.R1.H2.R1.H4.R1.
-- Credit: @eilamc14
-- After q = 3, 5, 7, 11, 13 miss, the next explicit witnesses are q = 17, 19, 23.

namespace OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1_H4_R1

open OMA.S_oeis_a292084

def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime → ¬ (5 * n - 3).Prime →
  ¬ (7 * n - 4).Prime → ¬ (11 * n - 6).Prime → ¬ (13 * n - 7).Prime →
  (17 * n - 9).Prime → ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime → ¬ (5 * n - 3).Prime →
  ¬ (7 * n - 4).Prime → ¬ (11 * n - 6).Prime → ¬ (13 * n - 7).Prime →
  ¬ (17 * n - 9).Prime → (19 * n - 10).Prime →
  ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

def H3 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime → ¬ (5 * n - 3).Prime →
  ¬ (7 * n - 4).Prime → ¬ (11 * n - 6).Prime → ¬ (13 * n - 7).Prime →
  ¬ (17 * n - 9).Prime → ¬ (19 * n - 10).Prime → (23 * n - 12).Prime →
  ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

def H4 : Prop := ∀ n : ℕ, 1 < n → ¬ (3 * n - 2).Prime → ¬ (5 * n - 3).Prime →
  ¬ (7 * n - 4).Prime → ¬ (11 * n - 6).Prime → ¬ (13 * n - 7).Prime →
  ¬ (17 * n - 9).Prime → ¬ (19 * n - 10).Prime → ¬ (23 * n - 12).Prime →
  ∃ p : ℕ, Good n p ∧ p ≤ 4 * n ^ 2 - 5 * n + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n hn a b c d e
  by_cases h17 : (17 * n - 9).Prime
  · exact h1 n hn a b c d e h17
  · by_cases h19 : (19 * n - 10).Prime
    · exact h2 n hn a b c d e h17 h19
    · by_cases h23 : (23 * n - 12).Prime
      · exact h3 n hn a b c d e h17 h19 h23
      · exact h4 n hn a b c d e h17 h19 h23

end OMA.R_oeis_a292084_R2_H2_R1_H2_R1_H2_R1_H4_R1

-- ci recheck

-- ci recheck 2

-- ci recheck 3
