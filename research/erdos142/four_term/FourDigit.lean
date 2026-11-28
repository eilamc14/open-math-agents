import FourArc
import FourShell

/-! Exact integer energy of a modular four-term progression in the two-arc block. -/

namespace Erdos142FourDigit

open Erdos142FourArc Erdos142FourShell

/-- The integral distance of twice the step from the zero residue. -/
def stepDistance {q : ℕ} (d : ZMod q) : ℕ :=
  min (d+d).val (q-(d+d).val)

/-- The integer level obtained by scaling the torus height by 4q². -/
def digitHeight (q x : ℕ) : ℤ :=
  if 3*x < q then 4*(x : ℤ)^2 else (2*(x : ℤ)-q)^2-8*(q : ℤ)^2

theorem digitHeight_cast {q : ℕ} (hq : 0 < q) (x : ℕ) :
    (digitHeight q x : ℝ) = 4*(q : ℝ)^2*height ((x : ℝ)/(q : ℝ)) := by
  have property : (x : ℝ)/(q : ℝ) < 1/3 ↔ 3*x < q := by
    rw [div_lt_iff₀ (by exact_mod_cast hq : (0:ℝ)<q)]
    constructor
    · intro h
      exact_mod_cast (show (3:ℝ)*x < q by linarith)
    · intro h
      have e : (3:ℝ)*x < q := by exact_mod_cast h
      linarith
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  by_cases h : 3*x < q
  · rw [digitHeight, if_pos h, height, if_pos (property.mpr h)]
    simpa using (lower_height_scale (x : ℤ) q hq').symm
  · rw [digitHeight, if_neg h, height, if_neg (fun hh => h (property.mp hh))]
    simpa using (upper_height_scale (x : ℤ) q hq').symm

private theorem stepDistance_neg {q : ℕ} [NeZero q] (d : ZMod q) :
    stepDistance (-d) = stepDistance d := by
  unfold stepDistance
  rw [← neg_add]
  by_cases hz : d+d = 0
  · simp [hz]
  · have : NeZero (d+d) := ⟨hz⟩
    rw [ZMod.val_neg_of_ne_zero]
    have hv := ZMod.val_lt (d+d)
    rw [show q-(q-(d+d).val)=(d+d).val by omega, min_comm]

private theorem val_step_real {q : ℕ} [NeZero q] (u d : ZMod q) :
    ((u+d).val : ℝ) = (u.val : ℝ)+d.val ∨
      ((u+d).val : ℝ) = (u.val : ℝ)+d.val-q := by
  by_cases h : u.val+d.val<q
  · left
    exact_mod_cast ZMod.val_add_of_lt h
  · right
    have he := ZMod.val_add_of_le (le_of_not_gt h)
    exact_mod_cast (show ((u+d).val : ℤ) = (u.val : ℤ)+d.val-q by omega)

/-- Four residue representatives in the arcs give a quadratic defect
in the integral level. -/
theorem zmod_energy {q : ℕ} [NeZero q] (a d : ZMod q)
    (hfit : ∀ i : Fin 4, InArcs (((a+(i.val : ZMod q)*d).val : ℝ)/(q : ℝ))) :
    let H := fun i : ℕ => digitHeight q (a+(i : ZMod q)*d).val
    4*(stepDistance d : ℤ)^2 ≤ H 0+H 3-H 1-H 2 := by
  have qpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have qrpos : (0:ℝ)<q := by exact_mod_cast qpos
  have orient (u v : ZMod q) (small : 2*v.val ≤ q)
      (hfit : ∀ i : Fin 4, InArcs (((u+(i.val : ZMod q)*v).val : ℝ)/(q : ℝ))) :
      let H := fun i : ℕ => digitHeight q (u+(i : ZMod q)*v).val
      4*(stepDistance v : ℤ)^2 ≤ H 0+H 3-H 1-H 2 := by
    dsimp
    by_cases hz : v=0
    · subst v
      simp [stepDistance]
    let x := fun i : ℕ => (((u+(i : ZMod q)*v).val : ℝ)/(q : ℝ))
    let ρ := (v.val : ℝ)/(q : ℝ)
    let b := (stepDistance v : ℝ)/(q : ℝ)
    have rpos : 0 < ρ := div_pos (by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hz)) qrpos
    have rhalf : ρ ≤ 1/2 := by
      apply (div_le_iff₀ qrpos).mpr
      have hs : (2:ℝ)*v.val≤q := by exact_mod_cast small
      linarith
    have bnonneg : 0 ≤ b := by dsimp [b]; positivity
    have bounds : stepDistance v ≤ 2*v.val ∧ stepDistance v ≤ q-2*v.val := by
      by_cases eq : 2*v.val=q
      · have zero : stepDistance v = 0 := by
          unfold stepDistance
          rw [ZMod.val_add,← two_mul,eq,Nat.mod_self]
          simp
        omega
      · have lt : v.val+v.val < q := by omega
        rw [stepDistance,ZMod.val_add_of_lt lt,← two_mul]
        exact ⟨min_le_left _ _,min_le_right _ _⟩
    have bρ : b ≤ 2*ρ := by
      dsimp [b,ρ]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by exact_mod_cast bounds.1) qrpos.le
    have bhalf : b ≤ 1-2*ρ := by
      dsimp [b,ρ]
      rw [← mul_div_assoc,le_sub_iff_add_le,← add_div,
        div_le_iff₀ qrpos,one_mul]
      have e : stepDistance v + 2*v.val ≤ q := by omega
      exact_mod_cast e
    have step (i : ℕ) : x (i+1)=x i+ρ ∨ x (i+1)=x i+ρ-1 := by
      have lift := val_step_real (u+(i : ZMod q)*v) v
      have norm : u + ((i+1 : ℕ) : ZMod q)*v = u+(i : ZMod q)*v+v := by
        push_cast
        ring
      dsimp [x,ρ]
      rw [norm]
      rcases lift with h | h
      · left
        rw [h,add_div]
      · right
        rw [h,sub_div,add_div,div_self qrpos.ne']
    have arc := fun i : Fin 4 => hfit i
    have main := energy rpos rhalf bnonneg bρ bhalf
      (arc 0) (arc 1) (arc 2) (arc 3) (step 0) (step 1) (step 2)
    have scaled := mul_le_mul_of_nonneg_left main (show 0 ≤ 4*(q:ℝ)^2 by positivity)
    have bs : 4*(q:ℝ)^2*b^2=4*(stepDistance v : ℝ)^2 := by
      dsimp [b]
      field_simp
    rw [bs] at scaled
    have total : 4*(stepDistance v : ℝ)^2 ≤
        (digitHeight q (u+(0 : ℕ)*v).val : ℝ) +
        (digitHeight q (u+(3 : ℕ)*v).val : ℝ) -
        (digitHeight q (u+(1 : ℕ)*v).val : ℝ) -
        (digitHeight q (u+(2 : ℕ)*v).val : ℝ) := by
      simp only [digitHeight_cast qpos]
      dsimp [x] at scaled
      nlinarith
    exact_mod_cast total
  by_cases sm : 2*d.val ≤ q
  · exact orient a d sm hfit
  · have hd : d≠0 := by intro hd; subst d; simp at sm
    have : NeZero d := ⟨hd⟩
    have negSmall : 2*(-d).val ≤ q := by
      rw [ZMod.val_neg_of_ne_zero]
      omega
    let start := a+3*d
    have reverse (i : Fin 4) :
        start+(i.val : ZMod q)*(-d) = a+((3-i.val : ℕ) : ZMod q)*d := by
      have h : i.val ≤ 3 := by have := i.isLt; omega
      rw [Nat.cast_sub h]
      dsimp [start]
      ring
    have fitRev : ∀ i : Fin 4, InArcs (((start+(i.val : ZMod q)*(-d)).val : ℝ)/(q : ℝ)) := by
      intro i
      rw [reverse i]
      exact hfit ⟨3-i.val,by have := i.isLt; omega⟩
    have rev := orient start (-d) negSmall fitRev
    dsimp at rev ⊢
    rw [stepDistance_neg] at rev
    have eq₀ : start + (0 : ZMod q)*(-d) = a+(3 : ZMod q)*d := by dsimp [start]; ring
    have eq₁ : start + (1 : ZMod q)*(-d) = a+(2 : ZMod q)*d := by dsimp [start]; ring
    have eq₂ : start + (2 : ZMod q)*(-d) = a+(1 : ZMod q)*d := by dsimp [start]; ring
    have eq₃ : start + (3 : ZMod q)*(-d) = a+(0 : ZMod q)*d := by dsimp [start]; ring
    push_cast at rev ⊢
    rw [eq₀,eq₁,eq₂,eq₃] at rev
    linarith

/-- Exact digit-level energy in terms of integer remainders. -/
theorem digit_energy {q : ℕ} (hq : 0 < q) (a step : ℕ)
    (hfit : ∀ i : Fin 4, InArcs ((((a+i.val*step)%q : ℕ) : ℝ)/(q : ℝ))) :
    let H := fun i : ℕ => digitHeight q ((a+i*step)%q)
    4*((min ((2*step)%q) (q-(2*step)%q) : ℕ) : ℤ)^2 ≤ H 0+H 3-H 1-H 2 := by
  let : NeZero q := ⟨hq.ne'⟩
  have normalized (i : ℕ) :
      ((a : ZMod q)+(i : ZMod q)*(step : ZMod q)).val = (a+i*step)%q := by
    rw [← Nat.cast_mul,← Nat.cast_add,ZMod.val_natCast]
  have fit : ∀ i : Fin 4, InArcs ((((a : ZMod q)+(i.val : ZMod q)*(step : ZMod q)).val : ℝ)/(q : ℝ)) := by
    intro i
    rw [normalized]
    exact hfit i
  have dist : stepDistance (step : ZMod q) = min ((2*step)%q) (q-(2*step)%q) := by
    unfold stepDistance
    rw [← Nat.cast_add,ZMod.val_natCast,← two_mul]
  simpa only [dist,normalized] using zmod_energy (a : ZMod q) (step : ZMod q) fit

/-- The same digit energy in normalized real coordinates. -/
theorem normalized_digit_energy {q : ℕ} (hq : 0 < q) (a step : ℕ)
    (hfit : ∀ i : Fin 4, InArcs ((((a+i.val*step)%q : ℕ) : ℝ)/(q : ℝ))) :
    let x := fun i : ℕ => (((a+i*step)%q : ℕ) : ℝ)/(q : ℝ)
    (((min ((2*step)%q) (q-(2*step)%q) : ℕ) : ℝ)^2)/(q:ℝ)^2 ≤
      height (x 0)+height (x 3)-height (x 1)-height (x 2) := by
  let D := min ((2*step)%q) (q-(2*step)%q)
  let H (i : ℕ) := digitHeight q ((a+i*step)%q)
  have scaled : 4*(D:ℝ)^2 ≤ (H 0 : ℝ)+(H 3 : ℝ)-(H 1 : ℝ)-(H 2 : ℝ) := by
    exact_mod_cast digit_energy hq a step hfit
  simp only [H,digitHeight_cast hq] at scaled
  dsimp
  apply (div_le_iff₀ (show 0 < (q:ℝ)^2 by positivity)).mpr
  dsimp [D] at scaled
  nlinarith

end Erdos142FourDigit

#print axioms Erdos142FourDigit.digit_energy

#print axioms Erdos142FourDigit.normalized_digit_energy
