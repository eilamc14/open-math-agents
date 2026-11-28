import Mathlib

/-! Angular midpoint witnesses in the saturated strip of the trimmed polygon. -/

namespace Erdos142ShellRigidity

/-- The shifted folded coordinate belongs to the trimmed positive lobe. -/
def PositiveLobe (δ W w : ℝ) : Prop := δ < w ∧ w < W - δ

/-- The shifted folded coordinate belongs to the trimmed negative lobe. -/
def NegativeLobe (δ g w : ℝ) : Prop := 2*g + δ < w ∧ w < 1/2 + g - δ

/-- Undo the affine fold on a lobe, using sign +1 or −1. -/
noncomputable def unfoldedAngle (A w sign : ℝ) : ℝ := (A + w + sign/2)/2

/-- An ordinary angular midpoint is also a midpoint modulo 1. -/
def AngleMidpoint (x y z : ℝ) : Prop := ∃ n : ℤ, 2*y-x-z = (n : ℝ)

/-- The mixed positive carry produces an ordinary angular midpoint. The parameters
`Aleft, A₀, Aright` are the values of the affine coordinate shift on neighboring fibres. -/
theorem positive_carry_witness (δ τ g W Aleft A₀ Aright : ℝ)
    (hδ : 0 < δ) (hδmax : δ < 1/16) (hτ : 0 < τ) (hτδ : τ ≤ δ)
    (hg : g < 1/4) (hW : 3*δ < W) (hA : 2*A₀ = Aleft+Aright) :
    let x := 2*δ
    let y := 1/2+g-δ-τ
    let z := 2*g-4*δ-2*τ
    PositiveLobe δ W x ∧ NegativeLobe δ g y ∧ NegativeLobe δ (g-4*δ) z ∧
      2*y-x-z = 1 ∧
      2*unfoldedAngle A₀ y (-1) - unfoldedAngle Aleft x 1 -
        unfoldedAngle Aright z (-1) = 0 := by
  dsimp [PositiveLobe, NegativeLobe, unfoldedAngle]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by ring, ?_⟩
  linarith

/-- Equal folded endpoints in the two lobes reach a point just inside the
lower edge of the positive lobe, on the same primary fibre. -/
theorem negative_carry_witness (δ τ g W A : ℝ)
    (hδ : 0 < δ) (hτ : 0 < τ) (hg : g < 1/4)
    (hmargin : 2*δ+τ < g) (hW : 1/2+2*δ+τ < W) :
    let x := 1/2+δ+τ
    let y := δ+τ
    PositiveLobe δ W x ∧ NegativeLobe δ g x ∧ PositiveLobe δ W y ∧
      2*y-x-x = -1 ∧
      2*unfoldedAngle A y 1 - unfoldedAngle A x 1 -
        unfoldedAngle A x (-1) = 0 := by
  dsimp [PositiveLobe, NegativeLobe, unfoldedAngle]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, by ring, by ring⟩

/-- Opposite lobes at a common folded coordinate differ by a half turn, so
either is a midpoint of two copies of the other on the circle. -/
theorem opposite_lobes_half_turn (A w : ℝ) :
    AngleMidpoint (unfoldedAngle A w 1) (unfoldedAngle A w (-1))
      (unfoldedAngle A w 1) ∧
    AngleMidpoint (unfoldedAngle A w (-1)) (unfoldedAngle A w 1)
      (unfoldedAngle A w (-1)) := by
  refine ⟨⟨-1, ?_⟩, ⟨1, ?_⟩⟩ <;> norm_num [unfoldedAngle] <;> ring

/-- An upper carry with target at the middle fibre maximum transfers the
third point's deficit below its own fibre maximum to the second difference. -/
theorem maximum_second_difference {Mleft M₀ Mright Fx Fz defect : ℝ}
    (hx : Fx ≤ Mleft)
    (hcarry : defect ≤ Fx+Fz-2*M₀) :
    defect + (Mright-Fz) ≤ Mleft+Mright-2*M₀ := by
  linarith

/-- At a relatively interior anchor, a nonnegative concave gap controls
its value everywhere on the fibre. -/
theorem concave_anchor_bound {l r anchor ρ : ℝ} {G : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc l r) G) (hG : ∀ x ∈ Set.Icc l r, 0 ≤ G x)
    (hl : l < anchor) (hr : anchor < r) (hρ : 0 ≤ ρ)
    (hleft : ρ*(r-l) ≤ anchor-l) (hright : ρ*(r-l) ≤ r-anchor)
    {x : ℝ} (hx : x ∈ Set.Icc l r) :
    ρ * G x ≤ G anchor := by
  have hcombine {a edge : ℝ} (ha : ρ ≤ a) (ha1 : a ≤ 1)
      (he : edge ∈ Set.Icc l r) (heq : a*x+(1-a)*edge = anchor) :
      ρ * G x ≤ G anchor := by
    have hc := hconc.2 hx he (hρ.trans ha) (sub_nonneg.mpr ha1)
      (by ring : a+(1-a) = 1)
    simp only [smul_eq_mul, heq] at hc
    have hp := mul_nonneg (sub_nonneg.mpr ha1) (hG edge he)
    exact (mul_le_mul_of_nonneg_right ha (hG x hx)).trans (by linarith)
  by_cases hxa : x ≤ anchor
  · have hden : 0 < r-x := by linarith
    have ha : ρ ≤ (r-anchor)/(r-x) := by
      apply (le_div_iff₀ hden).mpr
      exact (mul_le_mul_of_nonneg_left (by linarith [hx.1] : r-x ≤ r-l) hρ).trans hright
    have h1 : (r-anchor)/(r-x) ≤ 1 := (div_le_one₀ hden).mpr (by linarith)
    apply hcombine ha h1 ⟨by linarith, le_rfl⟩
    field_simp
    ring
  · have hden : 0 < x-l := by linarith
    have ha : ρ ≤ (anchor-l)/(x-l) := by
      apply (le_div_iff₀ hden).mpr
      exact (mul_le_mul_of_nonneg_left (by linarith [hx.2] : x-l ≤ r-l) hρ).trans hleft
    have h1 : (anchor-l)/(x-l) ≤ 1 := (div_le_one₀ hden).mpr (by linarith)
    apply hcombine ha h1 ⟨le_rfl, by linarith⟩
    field_simp
    ring

end Erdos142ShellRigidity

#print axioms Erdos142ShellRigidity.positive_carry_witness
#print axioms Erdos142ShellRigidity.negative_carry_witness
#print axioms Erdos142ShellRigidity.opposite_lobes_half_turn
#print axioms Erdos142ShellRigidity.maximum_second_difference
#print axioms Erdos142ShellRigidity.concave_anchor_bound
