import FiveAddedParity

/-! An interval progression-free set with a one-parity extension is cyclically free. -/

namespace Erdos142Rectifying

/-- There is no nonzero-step cyclic progression whose representatives lie in S. -/
def CyclicFree (p k : ℕ) [NeZero p] (S : Finset ℕ) : Prop :=
  ∀ a d : ZMod p, (∀ i : Fin k, (a+(i.val : ZMod p)*d).val ∈ S) → d = 0

theorem cyclicFree_of_half_parity {p k M : ℕ} [NeZero p] (S : Finset ℕ)
    (odd : Odd p) (hk : 5 ≤ k) (hM : 6*M < 4*p)
    (fit : ∀ x ∈ S, x ≤ M)
    (free : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S)
    (c : ℤ) (parity : ∀ x ∈ S, p < 2*x → (x : ℤ)%2 = c) :
    CyclicFree p k S := by
  have oriented (a d : ZMod p) (hd : 0 < d.val ∧ 2*d.val < p)
      (hmem : ∀ i < k, (a+(i : ZMod p)*d).val ∈ S) : False := by
    have hn (i : ℕ) (hi : i+1 < k) :
        ¬ (a+((i+1 : ℕ) : ZMod p)*d).val < (a+(i : ZMod p)*d).val := by
      let j := min i (k-5)
      have hj : j ≤ i := min_le_left _ _
      have hwindow (t : ℕ) (ht : t < 5) : j+t < k := by
        have := min_le_right i (k-5)
        omega
      let a' := a+(j : ZMod p)*d
      have heq (t : ℕ) : a'+(t : ZMod p)*d = a+((j+t : ℕ) : ZMod p)*d := by
        simp only [a', Nat.cast_add, add_mul, add_assoc]
      have hfive := five_added_parity_no_wrap a' d odd hM hd
        (fun t ht => by rw [heq]; exact fit _ (hmem _ (hwindow t ht))) c
        (fun t ht h => by rw [heq] at h ⊢; exact parity _ (hmem _ (hwindow t ht)) h)
      intro hh
      have h₁ : j+(i-j) = i := by omega
      have h₂ : j+(i-j+1) = i+1 := by omega
      apply hfive
      refine ⟨i-j, ?_, ?_⟩
      · simp only [j]
        omega
      · simpa only [heq, h₁, h₂] using hh
    have formula (i : ℕ) (hi : i < k) : (a+(i : ZMod p)*d).val = a.val+i*d.val := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hstep := val_add_step (a+(i : ZMod p)*d) d
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
        have hnd := hn i (by omega)
        simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc] at hnd
        specialize ih (by omega)
        have hlt := ZMod.val_lt d
        rcases hstep with h | h <;> omega
    exact free ⟨a.val,d.val,hd.1,fun i hi => by rw [← formula i hi]; exact hmem i hi⟩
  intro a d hmem
  by_contra hd
  have dp : 0 < d.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero d).not.mpr hd)
  by_cases hs : 2*d.val < p
  · exact oriented a d ⟨dp,hs⟩ (fun i hi => hmem ⟨i,hi⟩)
  · let : NeZero d := ⟨hd⟩
    have hneg := ZMod.val_neg_of_ne_zero d
    have hlt := ZMod.val_lt d
    have hsmall : 0 < (-d).val ∧ 2*(-d).val < p := by obtain ⟨u,hu⟩ := odd; omega
    let a' := a+((k-1 : ℕ) : ZMod p)*d
    apply oriented a' (-d) hsmall
    intro i hi
    have he : (((k-1-i : ℕ) : ZMod p)) = ((k-1 : ℕ) : ZMod p)-(i : ZMod p) := by
      exact Nat.cast_sub (by omega)
    have ha : a'+(i : ZMod p)*(-d) = a+((k-1-i : ℕ) : ZMod p)*d := by
      rw [he]
      dsimp [a']
      ring
    rw [ha]
    exact hmem ⟨k-1-i, by omega⟩

/-- Reflecting representatives by p−1−x preserves cyclic freeness. -/
theorem CyclicFree.reflect {p k : ℕ} [NeZero p] {S : Finset ℕ}
    (hfree : CyclicFree p k S) (fit : ∀ x ∈ S, x < p) :
    CyclicFree p k (S.image fun x => p-1-x) := by
  classical
  intro a d hmem
  let z : ZMod p := ((p-1 : ℕ) : ZMod p)
  have hneg : -d = 0 := by
    apply hfree (z-a) (-d)
    intro i
    let v := a+(i.val : ZMod p)*d
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hmem i)
    have hfit := fit x hx
    have he' : p-1-x = v.val := he
    have hv : v = ((p-1-x : ℕ) : ZMod p) := by
      rw [he', ZMod.natCast_zmod_val]
    have hr : z-v = (x : ZMod p) := by
      rw [hv, Nat.cast_sub (by omega : x ≤ p-1)]
      dsimp [z]
      abel
    have hform : z-a+(i.val : ZMod p)*(-d) = z-v := by
      dsimp [v]
      ring
    rw [hform, hr, ZMod.val_natCast_of_lt hfit]
    exact hx
  exact neg_eq_zero.mp hneg

end Erdos142Rectifying
