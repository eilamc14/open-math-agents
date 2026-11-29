import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-!
# Splitting the 7933 supplier route

Parent step `H3` assumes `7933 ∣ n` and that either a prime above one million
supplies `7933` directly, or `63463` divides `n` and is supplied above one million.
The two child goals are these disjoint supply mechanisms.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-- A prime above one million supplies 7933 on the unitary-perfect number. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
    3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
    155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  7933 ∣ n → (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 7933∣r+1) → padicValNat 2 n ≤ A

/-- The intermediate prime 63463 is supplied above one million. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
    3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
    155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  7933 ∣ n → 63463 ∣ n →
  (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 63463∣r+1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu he hf hm hl h5 h19 h7 h31 h223 h607 h3967 h4111 tab roots wit small h7933 hSupply
  rcases hSupply with hDirect | ⟨h63463,hLarge⟩
  · exact (hA n hn hu he hf hm hl h5 h19 h7 h31 h223 h607 h3967 h4111 tab roots wit small h7933 hDirect).trans
      (le_max_left _ _)
  · exact (hB n hn hu he hf hm hl h5 h19 h7 h31 h223 h607 h3967 h4111 tab roots wit small h7933 h63463 hLarge).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1