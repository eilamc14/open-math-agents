import Mathlib

/-! Finite loss and full-block estimates for joining affine pieces of
a hitting set near the prime square. -/

namespace Erdos142PieceGrowth

/-- A fixed additive error can be absorbed into the initial discard count. -/
theorem discard_add_error_le (D : ℕ → ℕ) (E : ℕ)
    (hstep : ∀ i, D (i+1) ≤ 9 * D i + E) (j : ℕ) :
    D j + E ≤ 9^j * (D 0 + E) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      D (j+1) + E ≤ 9 * (D j + E) := by have := hstep j; omega
      _ ≤ 9 * (9^j * (D 0 + E)) := Nat.mul_le_mul_left _ ih
      _ = 9^(j+1) * (D 0 + E) := by rw [pow_succ', Nat.mul_assoc]

theorem discard_le (D : ℕ → ℕ) (E : ℕ)
    (hstep : ∀ i, D (i+1) ≤ 9 * D i + E) (j : ℕ) :
    D j ≤ 9^j * (D 0 + E) :=
  (Nat.le_add_right _ _).trans (discard_add_error_le D E hstep j)

/-- The terminal piece of each of the `d` residue classes has at most
`p - 1` sites. This leaves at least `p - d` full blocks. -/
theorem full_blocks_ge {p d t F : ℕ} (hp : 0 < p) (hd : 0 < d)
    (hpartition : p * (p-1) + t ≤ p * F + (p-1) * d) :
    p-d ≤ F := by
  by_contra! h
  have hsum : F + d ≤ p-1 := by omega
  have hmul := Nat.mul_le_mul_left p hsum
  have hpd : p * F + (p-1) * d + d = p * (F + d) := by
    rw [Nat.mul_add, Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (by omega : 1 ≤ p)]
  omega

end Erdos142PieceGrowth

#print axioms Erdos142PieceGrowth.discard_le
#print axioms Erdos142PieceGrowth.full_blocks_ge
