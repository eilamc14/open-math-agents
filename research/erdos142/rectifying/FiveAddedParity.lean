import WrappedProgression

/-! A common parity in the added high band obstructs all wrapped five-term progressions. -/

namespace Erdos142Rectifying

/-- A wrapped five-term progression has two representatives above p/2
with odd difference, regardless of the starting band. -/
theorem five_added_opposite_parity {p M d x₀ x₁ x₂ x₃ x₄ : ℤ}
    (odd : Odd p) (hM : 6*M < 4*p) (hd : 0 < d ∧ 2*d < p)
    (fit₀ : 0 ≤ x₀ ∧ x₀ ≤ M) (fit₁ : 0 ≤ x₁ ∧ x₁ ≤ M)
    (fit₂ : 0 ≤ x₂ ∧ x₂ ≤ M) (fit₃ : 0 ≤ x₃ ∧ x₃ ≤ M)
    (fit₄ : 0 ≤ x₄ ∧ x₄ ≤ M)
    (s₀ : x₁=x₀+d ∨ x₁=x₀+d-p) (s₁ : x₂=x₁+d ∨ x₂=x₁+d-p)
    (s₂ : x₃=x₂+d ∨ x₃=x₂+d-p) (s₃ : x₄=x₃+d ∨ x₄=x₃+d-p)
    (wrap : p-M ≤ d) :
    (p < 2*x₁ ∧ p < 2*x₃ ∧ x₁%2 ≠ x₃%2) ∨
    (p < 2*x₀ ∧ p < 2*x₂ ∧ x₀%2 ≠ x₂%2) := by
  obtain ⟨u,hu⟩ := odd
  rcases s₀ with s₀|s₀ <;> rcases s₁ with s₁|s₁ <;>
  rcases s₂ with s₂|s₂ <;> rcases s₃ with s₃|s₃ <;> omega

/-- Restrict parity only for representatives strictly above p/2. Then an
oriented cyclic five-term progression inside [0,M] has no descending step. -/
theorem five_added_parity_no_wrap {p M : ℕ} [NeZero p] (a d : ZMod p)
    (odd : Odd p) (hM : 6*M < 4*p) (hd : 0 < d.val ∧ 2*d.val < p)
    (fit : ∀ (i : ℕ), i < 5 → (a+(i : ZMod p)*d).val ≤ M)
    (c : ℤ)
    (parity : ∀ (i : ℕ), i < 5 → p < 2*(a+(i : ZMod p)*d).val →
      ((a+(i : ZMod p)*d).val : ℤ)%2 = c) :
    ¬ ∃ i, i+1 < 5 ∧ (a+((i+1 : ℕ) : ZMod p)*d).val <
      (a+(i : ZMod p)*d).val := by
  intro wraps
  have wrap := (alternating_progression a d hM hd.2 fit wraps).1
  let x (i : ℕ) := ((a+(i : ZMod p)*d).val : ℤ)
  have bounds (i : ℕ) (hi : i < 5) : 0 ≤ x i ∧ x i ≤ M := by
    dsimp [x]
    exact ⟨by positivity, by exact_mod_cast fit i hi⟩
  have par (i : ℕ) (hi : i < 5) (h : (p : ℤ) < 2*x i) : x i%2 = c := by
    apply parity i hi
    dsimp [x] at h
    exact_mod_cast h
  have step (i : ℕ) : x (i+1)=x i+d.val ∨ x (i+1)=x i+d.val-p := by
    simpa only [x, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using
      val_add_step (a+(i : ZMod p)*d) d
  have oddZ : Odd (p : ℤ) := by exact_mod_cast odd
  have result := five_added_opposite_parity oddZ (by omega) (by omega)
    (bounds 0 (by decide)) (bounds 1 (by decide)) (bounds 2 (by decide))
    (bounds 3 (by decide)) (bounds 4 (by decide))
    (step 0) (step 1) (step 2) (step 3) (by omega)
  rcases result with ⟨h₁,h₂,ne⟩ | ⟨h₁,h₂,ne⟩
  · exact ne ((par 1 (by decide) h₁).trans
      (par 3 (by decide) h₂).symm)
  · exact ne ((par 0 (by decide) h₁).trans
      (par 2 (by decide) h₂).symm)

end Erdos142Rectifying

#print axioms Erdos142Rectifying.five_added_opposite_parity

#print axioms Erdos142Rectifying.five_added_parity_no_wrap
