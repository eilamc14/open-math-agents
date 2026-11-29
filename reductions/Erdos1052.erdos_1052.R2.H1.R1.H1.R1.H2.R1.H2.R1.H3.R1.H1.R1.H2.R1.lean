import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

namespace FermatModThree

lemma fermat_two_mod_three {k : ℕ} (hk : 0 < k) : Nat.fermatNumber k % 3 = 2 := by
  rcases k with - | i
  · exact absurd hk (Nat.lt_irrefl 0)
  have h : (2 : ℕ) ^ (2 ^ (i + 1)) % 3 = 1 := by
    rw [pow_succ', pow_mul, Nat.pow_mod]
    norm_num
  unfold Nat.fermatNumber
  omega

lemma fermat_prime_ne_three {k p : ℕ} (hk : 0 < k) (pp : p.Prime)
    (hd : p ∣ Nat.fermatNumber k) : p ≠ 3 := by
  rintro rfl
  have hz : Nat.fermatNumber k % 3 = 0 := Nat.mod_eq_zero_of_dvd hd
  have h2 := fermat_two_mod_three hk
  omega

end FermatModThree

/-- Branch where `3` divides `n`: the third prime is present in the unitary balance. -/
def H1 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    3 ∣ n →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i))) →
    p ^ j ≤ B

/-- Branch with `3 ∤ n` and a Fermat seed prime not congruent to `2` mod `3`. -/
def H2 : Prop := ∃ B : ℕ, ∀ n k u : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
  6 ≤ n.factorization 2 → 0 < k → Odd u → n.factorization 2 = 2 ^ k * u →
  ∀ p j : ℕ, p.Prime → p ∣ Nat.fermatNumber k → p ^ j ∣ u → p ^ (j+1) ∣ n → 0 < j →
    ¬ 3 ∣ n → p % 3 ≠ 2 →
    (∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ i,
      f i ∈ (2^(n.factorization 2)+1).primeFactors ∧ f i ∈ n.primeFactors ∧ f i ≠ 2 ∧ f i ≠ p ∧
      orderOf (-((2 : ZMod (f i))^(2^k))) = p^(i.val+1) ∧
      2^(k+1)*p^(i.val+1) ∣ f i-1 ∧ (p % 3 = 2 → f i % 3 = 2)∧
      (p % 3 = 2 → ¬ 3 ∣ n → 2 ≤ n.factorization (f i))) →
    p ^ j ≤ B

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨B₁,h₁⟩ ⟨B₂,h₂⟩
  refine ⟨max B₁ B₂, ?_⟩
  intro n k u hn simple six hk hu a p j prime fermat div lift pos branch ranks
  by_cases h3 : 3 ∣ n
  · exact (h₁ n k u hn simple six hk hu a p j prime fermat div lift pos h3 ranks).trans
      (le_max_left _ _)
  · have np2 : p % 3 ≠ 2 := by
      rcases branch with hp | hn3
      · exact hp
      · exact absurd hn3 h3
    by_cases p0 : p % 3 = 0
    · exfalso
      have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero p0
      rcases (Nat.dvd_prime prime).mp hd3 with hp1 | hp3
      · omega
      · exact absurd hp3.symm (FermatModThree.fermat_prime_ne_three hk prime (hp3.symm ▸ fermat))
    · exact (h₂ n k u hn simple six hk hu a p j prime fermat div lift pos h3 np2 ranks).trans
        (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1