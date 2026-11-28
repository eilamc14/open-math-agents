import Mathlib

/-! Counting and carry feasibility for ternary digit-permutation families. -/

namespace Erdos142TernaryCounts

/-- Starting and ending at carry zero makes the digit defects telescope. -/
theorem carry_sum (base : ℤ) (d q : ℕ → ℤ) (m : ℕ)
    (step : ∀ i < m, d i + q i = base*q (i+1)) :
    (∑ i ∈ Finset.range m, base^i*d i) + q 0 = base^m*q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun i hi => step i (by omega))
    have last := step m (by omega)
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination h + base^m * last

/-- For the mixed progression choose P,N positive and negative excursions.
The next two counts are negative and positive loops, the last two are their
independent labels. -/
theorem mixed_counts {m j l h : ℤ}
    (hj : m+6 ≤ 3*j ∧ 3*j ≤ 2*m-6)
    (hl : m+6 ≤ 3*l ∧ 3*l ≤ 2*m-6)
    (hh : m+6 ≤ 3*h ∧ 3*h ≤ 2*m-6)
    (parity : Even (j+l-m)) :
    ∃ P N neg pos t c : ℤ, 1 ≤ P ∧ 1 ≤ N ∧
      0 ≤ neg ∧ 0 ≤ pos ∧ 0 ≤ t ∧ 0 ≤ c ∧
      t+c = neg+pos ∧ 2*(P+N)+neg+pos = m ∧
      2*P+t = j ∧ 2*P+c = l ∧ P+N+neg = h := by
  obtain ⟨u,hu⟩ := parity
  let P := 1 + max u 0
  let N := 1 + max (-u) 0
  refine ⟨P,N,h-(P+N),m-h-(P+N),j-2*P,l-2*P,?_⟩
  dsimp only [P,N]
  by_cases hu' : 0 ≤ u
  · rw [max_eq_left hu', max_eq_right (by omega : -u ≤ 0)]
    omega
  · rw [max_eq_right (by omega : u ≤ 0), max_eq_left (by omega : 0 ≤ -u)]
    omega

/-- Equal-size conflicting types on the central interval charge at most
one copy of each binomial layer, using the indicated index permutation. -/
theorem central_weight {ι : Type*} [Fintype ι] (mirror : ι ≃ ι)
    (T B C w : ι → ℕ) (tb : ∀ j, T j + B j ≤ w j)
    (cb : ∀ j, C j + B j ≤ w j) (tc : ∀ j, T j + C (mirror j) ≤ w j)
    (absent : (∀ j, B j = 0) ∨ (∀ j, T j = 0) ∨ (∀ j, C j = 0)) :
    (∑ j : ι, (T j + B j + C j)) ≤ ∑ j : ι, w j := by
  rcases absent with hb | ht | hc
  · have bound := Finset.sum_le_sum (s := Finset.univ) (fun j _ => tc j)
    simpa only [hb, Nat.add_zero, Finset.sum_add_distrib, Equiv.sum_comp] using bound
  · exact Finset.sum_le_sum (fun j _ => by simpa [ht, Nat.add_comm] using cb j)
  · exact Finset.sum_le_sum (fun j _ => by simpa [hc] using tb j)

end Erdos142TernaryCounts

#print axioms Erdos142TernaryCounts.carry_sum
#print axioms Erdos142TernaryCounts.mixed_counts
#print axioms Erdos142TernaryCounts.central_weight
