import Mathlib

/-! Rectification of wrapped progressions in an interval slightly over half a modulus. -/

namespace Erdos142Rectifying

/-- Representatives of a residue in a chosen orientation differ by one of
the two signed lifts of the step. -/
theorem val_add_step {p : ℕ} [NeZero p] (a d : ZMod p) :
    ((a+d).val : ℤ) = (a.val : ℤ)+d.val ∨
      ((a+d).val : ℤ) = (a.val : ℤ)+d.val-p := by
  by_cases h : a.val+d.val < p
  · left
    exact_mod_cast ZMod.val_add_of_lt h
  · right
    have he := ZMod.val_add_of_le (le_of_not_gt h)
    have hl := ZMod.val_lt a
    have hr := ZMod.val_lt d
    omega

/-- The odd-step lift doubles the coordinate, subtracting p on the high band. -/
def unfoldPoint (p d x : ℤ) : ℤ := if x < d then 2*x else 2*x-p

/-- Once a wrap occurs, both transitions cross the gap between the two bands.
The inequality 6M<4p says the permitted interval exceeds p/2 by less than p/6. -/
theorem alternating_step {p M d x y : ℤ}
    (hM : 6*M < 4*p) (hd : 2*d < p) (wrap : p-M ≤ d)
    (hx : 0 ≤ x ∧ x ≤ M) (hy : 0 ≤ y ∧ y ≤ M)
    (step : y = x+d ∨ y = x+d-p) :
    (x < d ↔ d ≤ y) ∧ (x < d → x ≤ M-d) ∧ (y < d → y ≤ M-d) ∧
      unfoldPoint p d y - unfoldPoint p d x = -(p-2*d) := by
  rcases step with step | step
  · have xl : x < d := by omega
    have yh : d ≤ y := by omega
    simp [unfoldPoint, xl, not_lt.mpr yh]
    omega
  · have xh : d ≤ x := by omega
    have yl : y < d := by omega
    simp [unfoldPoint, yl, not_lt.mpr xh]
    omega

/-- In a cyclic progression with at least one wrap, all pairs of consecutive
representatives have alternating low/high classes and a common unfolded step. -/
theorem alternating_progression {p M k : ℕ} [NeZero p] (a d : ZMod p)
    (hM : 6*M < 4*p) (hd : 2*d.val < p)
    (fit : ∀ i < k, (a+(i : ZMod p)*d).val ≤ M)
    (hasWrap : ∃ i, i+1 < k ∧ (a+((i+1 : ℕ) : ZMod p)*d).val <
      (a+(i : ZMod p)*d).val) :
    p-M ≤ d.val ∧ ∀ i, i+1 < k →
      let x := ((a+(i : ZMod p)*d).val : ℤ)
      let y := ((a+((i+1 : ℕ) : ZMod p)*d).val : ℤ)
      (x < d.val ↔ (d.val : ℤ) ≤ y) ∧
      (x < d.val → x ≤ (M : ℤ)-d.val) ∧
      (y < d.val → y ≤ (M : ℤ)-d.val) ∧
      unfoldPoint p d.val y - unfoldPoint p d.val x = -((p : ℤ)-2*d.val) := by
  have step (i : ℕ) :
      let x := ((a+(i : ZMod p)*d).val : ℤ)
      let y := ((a+((i+1 : ℕ) : ZMod p)*d).val : ℤ)
      y = x+d.val ∨ y = x+d.val-p := by
    simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc] using
      val_add_step (a+(i : ZMod p)*d) d
  obtain ⟨j,hj,down⟩ := hasWrap
  have wrap : (p : ℤ)-M ≤ d.val := by
    have bx := fit j (by omega)
    rcases step j with h | h <;> omega
  refine ⟨by omega, fun i hi => ?_⟩
  exact alternating_step (by omega) (by omega) wrap
    ⟨by positivity, by have := fit i (by omega); omega⟩
    ⟨by positivity, by have := fit (i+1) hi; omega⟩ (step i)

/-- The transformed representatives form an ordinary arithmetic progression
with step minus the positive odd integer p-2*d. -/
theorem unfolded_formula {p M k : ℕ} [NeZero p] (a d : ZMod p)
    (hp : Odd p) (hM : 6*M < 4*p) (hd : 2*d.val < p)
    (fit : ∀ i < k, (a+(i : ZMod p)*d).val ≤ M)
    (hasWrap : ∃ i, i+1 < k ∧ (a+((i+1 : ℕ) : ZMod p)*d).val <
      (a+(i : ZMod p)*d).val) :
    let h := (p : ℤ)-2*d.val
    let v := fun i : ℕ => unfoldPoint p d.val ((a+(i : ZMod p)*d).val : ℤ)
    0 < h ∧ Odd h ∧ ∀ i < k, v i = v 0 - i*h := by
  dsimp
  have hs := (alternating_progression a d hM hd fit hasWrap).2
  refine ⟨by omega, ?_, ?_⟩
  · obtain ⟨u,hu⟩ := hp
    exact ⟨(u : ℤ)-d.val, by omega⟩
  · intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hz := ih (by omega)
      have hstep := (hs i hi).2.2.2
      push_cast at hz hstep ⊢
      linear_combination hz + hstep

/-- For five representatives, the range is exactly (p+3*(p-2*d))/2.
For the first upward step the extremes are x₁ and x₄, and for the first
downward step they are x₀ and x₃. In particular the unfolded range is
4*(p-2*d) and the excess bound is 3*(p-2*d) ≤ 2*M-p. -/
theorem five_span {p M d x₀ x₁ x₂ x₃ x₄ : ℤ}
    (hM : 6*M < 4*p) (hd : 0 < d ∧ 2*d < p)
    (fit₀ : 0 ≤ x₀ ∧ x₀ ≤ M) (fit₁ : 0 ≤ x₁ ∧ x₁ ≤ M)
    (fit₂ : 0 ≤ x₂ ∧ x₂ ≤ M) (fit₃ : 0 ≤ x₃ ∧ x₃ ≤ M)
    (fit₄ : 0 ≤ x₄ ∧ x₄ ≤ M)
    (s₀ : x₁ = x₀+d ∨ x₁ = x₀+d-p) (s₁ : x₂ = x₁+d ∨ x₂ = x₁+d-p)
    (s₂ : x₃ = x₂+d ∨ x₃ = x₂+d-p) (s₃ : x₄ = x₃+d ∨ x₄ = x₃+d-p)
    (wrap : p-M ≤ d) :
    (x₁ = x₀+d → 2*(x₁-x₄) = p+3*(p-2*d)) ∧
    (x₁ = x₀+d-p → 2*(x₀-x₃) = p+3*(p-2*d)) ∧
    3*(p-2*d) ≤ 2*M-p := by
  rcases s₀ with s₀|s₀ <;> rcases s₁ with s₁|s₁ <;>
  rcases s₂ with s₂|s₂ <;> rcases s₃ with s₃|s₃ <;> omega

end Erdos142Rectifying

#print axioms Erdos142Rectifying.alternating_progression

#print axioms Erdos142Rectifying.unfolded_formula
#print axioms Erdos142Rectifying.five_span
