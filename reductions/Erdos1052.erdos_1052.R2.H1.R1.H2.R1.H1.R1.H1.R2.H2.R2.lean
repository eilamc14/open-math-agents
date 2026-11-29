import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2

/-!
Multi-prime pure sink shifts split by the size of odd support in `ordCompl[2] (p + 1)`.
Exactly two odd primes force a single pair bound; three or more odd primes force a separate bound.
When support has only one odd prime that case is parent H1 and needs no bound here.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

/-- Uniform cutoff when the odd part of `p + 1` has exactly two prime factors. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, (ordCompl[2] (p + 1)).primeFactors.card = 2 →
      ∀ q ∈ (ordCompl[2] (p + 1)).primeFactors, q ∈ R → q < p → q ≤ Q

/-- Uniform cutoff when the odd part of `p + 1` has at least three prime factors. -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, 3 ≤ (ordCompl[2] (p + 1)).primeFactors.card →
      ∀ q ∈ (ordCompl[2] (p + 1)).primeFactors, q ∈ R → q < p → q ≤ Q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨Q₁, h₁⟩ ⟨Q₂, h₂⟩
  refine ⟨max Q₁ Q₂, fun n hn => ?_⟩
  intro S R c T hS hR ha p hp hcard q hq hqR hqp
  by_cases hc₂ : (ordCompl[2] (p + 1)).primeFactors.card = 2
  · exact (h₁ n hn hS hR ha p hp hc₂ q hq hqR hqp).trans (le_max_left _ _)
  · have hc₃ : 3 ≤ (ordCompl[2] (p + 1)).primeFactors.card := by omega
    exact (h₂ n hn hS hR ha p hp hc₃ q hq hqR hqp).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R2