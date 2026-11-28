import Mathlib

/-! A nine-point obstruction for scalar four-term progression heights. -/

namespace Erdos142Four

private def hasCertificate (s : Finset (ZMod 9)) : Prop :=
  (∃ x : ZMod 9, x ∈ s ∧ x + 3 ∈ s ∧ x + 6 ∈ s) ∨
  ∃ x d : ZMod 9, d ≠ 0 ∧ ∀ i : Fin 6, x + (i.val : ZMod 9) * d ∈ s

private instance (s : Finset (ZMod 9)) : Decidable (hasCertificate s) := by
  unfold hasCertificate
  infer_instance

private lemma occupancy : ∀ s : Finset (ZMod 9), 6 ≤ s.card → hasCertificate s := by
  decide +kernel

/-- No more than five sites of a nine-point grid can support a scalar height
with a strictly positive endpoint-minus-middle defect on every nonzero step. -/
theorem nine_grid_card_le_five (s : Finset (ZMod 9)) (h : ZMod 9 → ℝ)
    (strict : ∀ a d : ZMod 9, d ≠ 0 →
      a ∈ s → a + d ∈ s → a + 2*d ∈ s → a + 3*d ∈ s →
      0 < h a + h (a + 3*d) - h (a + d) - h (a + 2*d)) :
    s.card ≤ 5 := by
  by_contra! hlarge
  rcases occupancy s hlarge with ⟨x, h₀,h₁,h₂⟩ | ⟨x,d,hd,hmem⟩
  · have rotate₁ : ∀ a : ZMod 9,
        a + 3 + 3 = a + 6 ∧ a + 3 + 2*3 = a ∧ a + 3 + 3*3 = a + 3 := by
      decide +kernel
    have rotate₂ : ∀ a : ZMod 9,
        a + 6 + 3 = a ∧ a + 6 + 2*3 = a + 3 ∧ a + 6 + 3*3 = a + 6 := by
      decide +kernel
    have e₀ : 0 < 2*h x - h (x+3) - h (x+6) := by
      have h₂x : x + 2*(3 : ZMod 9) = x + 6 := by norm_num
      have h₃x : x + 3*(3 : ZMod 9) = x := by
        rw [show 3*(3 : ZMod 9) = 0 by decide, add_zero]
      have e := strict x 3 (by decide) h₀ h₁ (h₂x.symm ▸ h₂) (h₃x.symm ▸ h₀)
      rw [h₂x,h₃x] at e
      linarith
    obtain ⟨a₁,b₁,c₁⟩ := rotate₁ x
    obtain ⟨a₂,b₂,c₂⟩ := rotate₂ x
    have e₁ := strict (x+3) 3 (by decide) h₁ (a₁.symm ▸ h₂)
      (b₁.symm ▸ h₀) (c₁.symm ▸ h₁)
    have e₂ := strict (x+6) 3 (by decide) h₂ (a₂.symm ▸ h₀)
      (b₂.symm ▸ h₁) (c₂.symm ▸ h₂)
    rw [a₁,b₁,c₁] at e₁
    rw [a₂,b₂,c₂] at e₂
    linarith
  · let z (i : ℕ) := x + (i : ZMod 9)*d
    have hm (i : ℕ) (hi : i < 6) : z i ∈ s := hmem ⟨i, hi⟩
    have edge (a d' x₁ x₂ x₃ : ZMod 9) (hd' : d' ≠ 0)
        (m₀ : a ∈ s) (m₁ : x₁ ∈ s) (m₂ : x₂ ∈ s) (m₃ : x₃ ∈ s)
        (e₁ : a + d' = x₁) (e₂ : a + 2*d' = x₂) (e₃ : a + 3*d' = x₃) :
        0 < h a + h x₃ - h x₁ - h x₂ := by
      simpa only [e₁,e₂,e₃] using strict a d' hd' m₀
        (e₁.symm ▸ m₁) (e₂.symm ▸ m₂) (e₃.symm ▸ m₃)
    have hd' : 4*d ≠ 0 := by
      have key : ∀ d : ZMod 9, d ≠ 0 → 4*d ≠ 0 := by decide +kernel
      exact key d hd
    have e₀ := edge (z 0) d (z 1) (z 2) (z 3) hd (hm 0 (by decide))
      (hm 1 (by decide)) (hm 2 (by decide)) (hm 3 (by decide))
      (by simp [z]) (by simp [z]) (by simp [z])
    have step₁ : ∀ x d : ZMod 9,
        (x+d)+4*d=x+5*d ∧ (x+d)+2*(4*d)=x ∧ (x+d)+3*(4*d)=x+4*d := by
      decide +kernel
    have step₂ : ∀ x d : ZMod 9,
        (x+2*d)+d=x+3*d ∧ (x+2*d)+2*d=x+4*d ∧ (x+2*d)+3*d=x+5*d := by
      decide +kernel
    obtain ⟨a₁,b₁,c₁⟩ := step₁ x d
    obtain ⟨a₂,b₂,c₂⟩ := step₂ x d
    have e₁ := edge (z 1) (4*d) (z 5) (z 0) (z 4) hd' (hm 1 (by decide))
      (hm 5 (by decide)) (hm 0 (by decide)) (hm 4 (by decide))
      (by simpa [z] using a₁) (by simpa [z] using b₁) (by simpa [z] using c₁)
    have e₂ := edge (z 2) d (z 3) (z 4) (z 5) hd (hm 2 (by decide))
      (hm 3 (by decide)) (hm 4 (by decide)) (hm 5 (by decide))
      (by simpa [z] using a₂) (by simpa [z] using b₂) (by simpa [z] using c₂)
    linarith

end Erdos142Four

#print axioms Erdos142Four.nine_grid_card_le_five
