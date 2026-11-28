import Mathlib

/-! Correcting an opposite pair of radix carries preserves digit multiplicities. -/

namespace Erdos142AnagramCarry

/-- A high column with opposite defect cancels the carry from the low column. -/
theorem carry_cancel {b k x y z X Y Z : ℤ}
    (low : x+z-2*y=b*k) (high : X+Z-2*Y = -k) :
    (x+b*X)+(z+b*Z)=2*(y+b*Y) := by
  linear_combination low + b*high

/-- Value of a word of four digits, with its least significant digit first. -/
def value4 (b l h l' h' : ℤ) : ℤ :=
  l + b*h + b^2*l' + b^3*h'

private def histogram4 (l h l' h' : ℤ) : Multiset ℤ :=
  {l} + {h} + {l'} + {h'}

/-- Opposite low carries can be corrected using an adjacent pair of digits.
Each row receives one copy of each corrective digit. -/
theorem opposite_carries {b c x y z x' y' z' : ℤ}
    (minus : x+z-2*y = -b) (plus : x'+z'-2*y' = b) :
    value4 b x (c+1) x' c + value4 b z c z' (c+1) =
      2 * value4 b y c y' (c+1) := by
  unfold value4
  linear_combination minus + b^2*plus

/-- For even radix, an antipodal pair and an adjacent pair already give
three distinct four-digit words in arithmetic progression. The three
words have the same multiset of digits. -/
theorem even_antipodal_anagrams (a c q : ℤ) (hq : 1 ≤ q) :
    let b := 2*q
    let x := value4 b a (c+1) (a+q) c
    let y := value4 b (a+q) c a (c+1)
    let z := value4 b a c (a+q) (c+1)
    x < y ∧ y < z ∧ x+z=2*y ∧
      histogram4 a (c+1) (a+q) c = histogram4 (a+q) c a (c+1) ∧
      histogram4 a c (a+q) (c+1) = histogram4 (a+q) c a (c+1) := by
  dsimp only
  have hmid := opposite_carries (b := 2*q) (c := c)
    (x := a) (y := a+q) (z := a) (x' := a+q) (y' := a) (z' := a+q)
    (by ring) (by ring)
  have hdiff : value4 (2*q) a c (a+q) (c+1) -
      value4 (2*q) a (c+1) (a+q) c = (2*q)*((2*q)^2-1) := by
    unfold value4
    ring
  have hsquare : 1 < (2*q)^2 := by nlinarith
  have hpos : 0 < (2*q)*((2*q)^2-1) :=
    mul_pos (by omega) (sub_pos.mpr hsquare)
  refine ⟨by linarith, by linarith, hmid, ?_, ?_⟩
  · unfold histogram4
    ac_rfl
  · unfold histogram4
    ac_rfl

end Erdos142AnagramCarry

#print axioms Erdos142AnagramCarry.carry_cancel
#print axioms Erdos142AnagramCarry.even_antipodal_anagrams
