import Mathlib


/-!
# Uniform growth of the finite Roth number

For every natural n, 1055 R(2n) ≥ 1232 R(n), where R = rothNumberNat.
The proof interpolates the exact one-site saving in the interval gluing
lemma and applies a positive integer certificate on 240 subintervals.
The gluing lemma is due to Deldor14 (LeftToSolve note 152710).
-/

namespace Erdos142GridInterpolation

/-- Multiply the value of the straight-line interpolant at `x / m` by `m`. -/
def linear (f : ℕ → ℤ) (m x : ℕ) : ℤ :=
  ((m : ℤ) - (x % m : ℕ)) * f (x / m) + (x % m : ℕ) * f (x / m + 1)

/-- Couple the two interpolation steps with minimum overlap of their upper
endpoints. The resulting sum of the indices lies on the two adjacent grid
points of the sum. -/
theorem linear_add_le (f g h : ℕ → ℤ) (m x y : ℕ) (hm : 0 < m)
    (hpair : ∀ e j : ℕ, e ≤ 1 → j ≤ 1 →
      h (x / m + y / m + e + j) ≤ f (x / m + e) + g (y / m + j)) :
    linear h m (x + y) ≤ linear f m x + linear g m y := by
  let a := x / m
  let b := y / m
  let r := x % m
  let s := y % m
  have hr : r < m := Nat.mod_lt _ hm
  have hs : s < m := Nat.mod_lt _ hm
  have hsplit : x + y = m * (a + b) + (r + s) := by
    have hx := Nat.div_add_mod x m
    have hy := Nat.div_add_mod y m
    change m * a + r = x at hx
    change m * b + s = y at hy
    rw [Nat.mul_add]
    omega
  have hdiv : (x + y) / m = a + b + (r + s) / m := by
    rw [hsplit, Nat.mul_add_div hm]
  have hmod : (x + y) % m = (r + s) % m := by
    rw [hsplit, Nat.mul_add_mod]
  have h00 : h (a+b) ≤ f a + g b := by simpa [a,b] using hpair 0 0 (by decide) (by decide)
  have h10 : h (a+b+1) ≤ f (a+1) + g b := by simpa [a,b] using hpair 1 0 (by decide) (by decide)
  have h01 : h (a+b+1) ≤ f a + g (b+1) := by simpa [a,b] using hpair 0 1 (by decide) (by decide)
  have h11 : h (a+b+1+1) ≤ f (a+1) + g (b+1) := hpair 1 1 (by decide) (by decide)
  unfold linear
  rw [hdiv, hmod]
  change ((m : ℤ) - ((r+s)%m : ℕ)) * h (a+b+(r+s)/m) +
      (((r+s)%m : ℕ) : ℤ) * h (a+b+(r+s)/m+1) ≤
    ((m : ℤ) - r) * f a + (r : ℤ) * f (a+1) +
      (((m : ℤ) - s) * g b + (s : ℤ) * g (b+1))
  by_cases hrc : r+s < m
  · rw [Nat.div_eq_of_lt hrc, Nat.mod_eq_of_lt hrc, Nat.add_zero]
    push_cast
    have hw : 0 ≤ (m : ℤ) - r - s := by omega
    have w0 := mul_le_mul_of_nonneg_left h00 hw
    have w1 := mul_le_mul_of_nonneg_left h10 (Nat.cast_nonneg r : (0 : ℤ) ≤ r)
    have w2 := mul_le_mul_of_nonneg_left h01 (Nat.cast_nonneg s : (0 : ℤ) ≤ s)
    nlinarith only [w0, w1, w2]
  · have hrepr : r+s = m*1 + (r+s-m) := by omega
    have hrem : r+s-m < m := by omega
    have hq : (r+s)/m = 1 := by rw [hrepr, Nat.mul_add_div hm, Nat.div_eq_of_lt hrem]
    have hrem' : (r+s)%m = r+s-m := by
      calc
        (r+s)%m = (m*1+(r+s-m))%m := congrArg (· % m) hrepr
        _ = _ := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    rw [hq, hrem', Nat.cast_sub (by omega : m ≤ r+s)]
    push_cast
    have hw10 : 0 ≤ (m : ℤ) - s := by omega
    have hw01 : 0 ≤ (m : ℤ) - r := by omega
    have hw11 : 0 ≤ (r : ℤ) + s - m := by omega
    have w0 := mul_le_mul_of_nonneg_left h10 hw10
    have w1 := mul_le_mul_of_nonneg_left h01 hw01
    have w2 := mul_le_mul_of_nonneg_left h11 hw11
    nlinarith only [w0, w1, w2]

/-- Straight-line interpolation preserves monotonicity. -/
theorem linear_mono (f : ℕ → ℤ) (hf : Monotone f) (m : ℕ) (hm : 0 < m) :
    Monotone (linear f m) := by
  intro x y hxy
  have hx : (((x % m : ℕ) : ℤ)) ≤ m := by exact_mod_cast (Nat.mod_lt x hm).le
  have hy : (((y % m : ℕ) : ℤ)) ≤ m := by exact_mod_cast (Nat.mod_lt y hm).le
  have hq := Nat.div_le_div_right (c := m) hxy
  obtain heq | hlt := hq.eq_or_lt
  · have hrem : x % m ≤ y % m := by
      have hx' := Nat.div_add_mod x m
      have hy' := Nat.div_add_mod y m
      rw [heq] at hx'
      omega
    have hmul := mul_nonneg
      (show 0 ≤ (((y % m : ℕ) : ℤ)) - (((x % m : ℕ) : ℤ)) by exact sub_nonneg.mpr (by exact_mod_cast hrem))
      (sub_nonneg.mpr (hf (show y/m ≤ y/m+1 by omega)))
    unfold linear
    rw [heq]
    nlinarith only [hmul]
  · have h₁ := mul_le_mul_of_nonneg_left (hf (show x/m ≤ x/m+1 by omega)) (sub_nonneg.mpr hx)
    have h₂ := mul_le_mul_of_nonneg_left (hf (show y/m ≤ y/m+1 by omega))
      (Nat.cast_nonneg (y % m) : (0 : ℤ) ≤ y % m)
    have h₃ := mul_le_mul_of_nonneg_left (hf (show x/m+1 ≤ y/m by omega))
      (Nat.cast_nonneg m : (0 : ℤ) ≤ m)
    unfold linear
    nlinarith only [h₁, h₂, h₃]

/-- The numerator of the interpolated Roth number. -/
def interp (m x : ℕ) : ℕ :=
  (m - x % m) * rothNumberNat (x/m) + (x % m) * rothNumberNat (x/m+1)

theorem linear_roth (m x : ℕ) (hm : 0 < m) :
    linear (fun a => (rothNumberNat a : ℤ)) m x = (interp m x : ℤ) := by
  simp [linear, interp, Nat.cast_sub (Nat.mod_lt x hm).le]

theorem interp_subadd (m x y : ℕ) (hm : 0 < m) :
    interp m (x+y) ≤ interp m x + interp m y := by
  let f := fun a => (rothNumberNat a : ℤ)
  have H := linear_add_le f f f m x y hm (by
    intro e j _ _
    dsimp [f]
    rw [show x/m+y/m+e+j = (x/m+e)+(y/m+j) by omega]
    exact_mod_cast rothNumberNat_add_le (x/m+e) (y/m+j))
  dsimp [f] at H
  rw [linear_roth m (x+y) hm, linear_roth m x hm, linear_roth m y hm] at H
  exact_mod_cast H

theorem interp_mono (m : ℕ) (hm : 0 < m) : Monotone (interp m) := by
  intro x y hxy
  let f := fun a => (rothNumberNat a : ℤ)
  have H := linear_mono f (by
    intro a b hab
    change (rothNumberNat a : ℤ) ≤ (rothNumberNat b : ℤ)
    exact_mod_cast rothNumberNat.monotone hab) m hm hxy
  dsimp [f] at H
  rw [linear_roth m x hm, linear_roth m y hm] at H
  exact_mod_cast H

end Erdos142GridInterpolation

open Finset

namespace Erdos142DoublingGrowth

/-- Separate two arbitrary optimal sets by the shortest universal gap between
    two intervals of these lengths. Coordinates in the first interval start at zero. This lemma and its Lean proof
    are from @Deldor14’s Erdős #142 Roth-growth development. -/
private theorem glue (a b n : ℕ) (hb : 0 < b) (hba : b ≤ a) (hn : 2*a+b ≤ n+1) :
    rothNumberNat a + rothNumberNat b ≤ rothNumberNat n := by
  obtain ⟨A,hA,ca,fa⟩ := rothNumberNat_spec a
  obtain ⟨B,hB,cb,fb⟩ := rothNumberNat_spec b
  let s := 2*a-1
  let lift : ℕ → ℕ := fun x => s+x
  let U := A ∪ B.image lift
  have boundA {x} (h : x ∈ A) : x < a := mem_range.mp (hA h)
  have boundB {x} (h : x ∈ B) : x < b := mem_range.mp (hB h)
  have hs : s+1=2*a := by dsimp [s]; omega
  have separate : Disjoint A (B.image lift) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hy
    have := boundA hx
    dsimp [lift] at *
    omega
  have free : ThreeAPFree (↑U : Set ℕ) := by
    apply threeAPFree_iff_eq_right.mpr
    intro x hx y hy z hz eq
    have tag {v} (h : v ∈ U) : v ∈ A ∨ ∃ t ∈ B, v=s+t := by
      rcases mem_union.mp h with h|h
      · exact Or.inl h
      · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        exact Or.inr ⟨t,ht,rfl⟩
    rcases tag hx with x0|⟨u,hu,rfl⟩ <;>
      rcases tag hy with y0|⟨v,hv,rfl⟩ <;>
      rcases tag hz with z0|⟨w,hw,rfl⟩
    all_goals try exact threeAPFree_iff_eq_right.mp fa x0 y0 z0 eq
    all_goals try
      have mid : u+w=v+v := by omega
      have uw := threeAPFree_iff_eq_right.mp fb hu hv hw mid
      omega
    all_goals
      first | have bx := boundA x0 | have bx := boundB hu
      first | have by' := boundA y0 | have by' := boundB hv
      first | have bz := boundA z0 | have bz := boundB hw
      omega
  apply free.le_rothNumberNat
  · intro x hx
    rcases mem_union.mp hx with h|h
    · have := boundA h; omega
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have := boundB hy
      dsimp [lift]; omega
  · dsimp [U]
    rw [card_union_of_disjoint separate, card_image_of_injective _ (show Function.Injective lift by
      intro x y h; dsimp [lift] at h; omega), ca, cb]


open Erdos142GridInterpolation

private theorem shifted_pair (q j e f : ℕ) (hj : j ≤ q) (he : e ≤ 1) (hf : f ≤ 1) :
    rothNumberNat (q+e) + rothNumberNat (j+f) ≤ rothNumberNat (q+j+e+f+q) := by
  by_cases ha : q + e = 0
  · rw [ha, rothNumberNat_zero, zero_add]
    apply rothNumberNat.monotone
    omega
  by_cases hb : j + f = 0
  · rw [hb, rothNumberNat_zero, add_zero]
    apply rothNumberNat.monotone
    omega
  by_cases hab : j + f ≤ q + e
  · apply glue _ _ _ (by omega) hab (by omega)
  · rw [add_comm]
    apply glue _ _ _ (by omega) (by omega) (by omega)

/-- The one-site saving in the integer separation bound absorbs the rounding
of the longer interval. Thus splitting and gluing both survive interpolation. -/
theorem interp_glue (m x y : ℕ) (hm : 0 < m) (hy : y ≤ x) :
    interp m x + interp m y ≤ interp m (2*x+y) := by
  let R := fun n => (rothNumberNat n : ℤ)
  let q := x / m
  have hq : y/m ≤ q := Nat.div_le_div_right hy
  have H := linear_add_le (fun n => -R n) (fun n => -R n) (fun n => -R (n+q))
    m x y hm (by
      intro e j he hj
      have h := shifted_pair q (y/m) e j hq he hj
      dsimp [R, q] at *
      omega)
  have shift : linear R m (x+y+q*m) =
      linear (fun n => R (n+q)) m (x+y) := by
    unfold linear
    rw [Nat.add_mul_div_right (x+y) q hm, Nat.add_mul_mod_self_right (x+y) q m]
    rw [show (x+y)/m+q+1=(x+y)/m+1+q by omega]
  have neg (g : ℕ → ℤ) (z : ℕ) :
      linear (fun n => -g n) m z = -linear g m z := by unfold linear; ring
  rw [neg (fun n => R (n+q)), neg R, neg R, ← shift] at H
  dsimp [R] at H
  rw [linear_roth _ _ hm, linear_roth _ _ hm, linear_roth _ _ hm] at H
  have first : interp m x + interp m y ≤ interp m (x+y+q*m) := by omega
  apply first.trans (interp_mono m hm ?_)
  have hr : q*m ≤ x := Nat.div_mul_le_self _ _
  omega

set_option maxHeartbeats 4000000 in
/-- Exact positive combination of interval splitting and separation inequalities.
The coefficients are integers; all intermediate grid terms cancel. -/
theorem doubling_certificate (F : ℕ → ℤ)
    (sub : ∀ a b, F (a + b) ≤ F a + F b)
    (glue : ∀ a b, b ≤ a → F a + F b ≤ F (2 * a + b)) :
    1232 * F 240 ≤ 1055 * F 480 := by
  linear_combination
    2 * (glue 53 52 (by decide)) +
    10 * (glue 54 52 (by decide)) +
    50 * (glue 54 53 (by decide)) +
    12 * (glue 54 54 (by decide)) +
    4 * (glue 57 57 (by decide)) +
    84 * (glue 58 58 (by decide)) +
    8 * (glue 59 59 (by decide)) +
    12 * (glue 61 50 (by decide)) +
    4 * (glue 61 51 (by decide)) +
    48 * (glue 62 41 (by decide)) +
    12 * (glue 62 42 (by decide)) +
    48 * (glue 62 45 (by decide)) +
    12 * (glue 62 46 (by decide)) +
    48 * (glue 62 49 (by decide)) +
    16 * (sub 122 118) +
    168 * (sub 124 116) +
    8 * (sub 126 114) +
    84 * (sub 132 108) +
    52 * (sub 134 106) +
    12 * (sub 136 104) +
    4 * (sub 138 102) +
    12 * (sub 140 100) +
    48 * (sub 142 98) +
    12 * (sub 148 92) +
    48 * (sub 150 90) +
    12 * (sub 156 84) +
    48 * (sub 158 82) +
    5 * (glue 160 160 (by decide)) +
    50 * (glue 161 158 (by decide)) +
    12 * (glue 162 156 (by decide)) +
    48 * (glue 165 150 (by decide)) +
    12 * (glue 166 148 (by decide)) +
    48 * (glue 169 142 (by decide)) +
    12 * (glue 170 140 (by decide)) +
    4 * (glue 171 138 (by decide)) +
    12 * (glue 172 136 (by decide)) +
    52 * (glue 173 134 (by decide)) +
    84 * (glue 174 132 (by decide)) +
    8 * (glue 177 126 (by decide)) +
    168 * (sub 178 62) +
    168 * (glue 178 124 (by decide)) +
    16 * (sub 179 61) +
    16 * (glue 179 122 (by decide)) +
    16 * (sub 181 59) +
    16 * (glue 181 118 (by decide)) +
    168 * (sub 182 58) +
    168 * (glue 182 116 (by decide)) +
    8 * (sub 183 57) +
    8 * (glue 183 114 (by decide)) +
    84 * (sub 186 54) +
    84 * (glue 186 108 (by decide)) +
    52 * (sub 187 53) +
    52 * (glue 187 106 (by decide)) +
    12 * (sub 188 52) +
    12 * (glue 188 104 (by decide)) +
    4 * (sub 189 51) +
    4 * (glue 189 102 (by decide)) +
    12 * (sub 190 50) +
    12 * (glue 190 100 (by decide)) +
    48 * (sub 191 49) +
    48 * (glue 191 98 (by decide)) +
    12 * (sub 194 46) +
    12 * (glue 194 92 (by decide)) +
    48 * (sub 195 45) +
    48 * (glue 195 90 (by decide)) +
    12 * (sub 198 42) +
    12 * (glue 198 84 (by decide)) +
    48 * (sub 199 41) +
    48 * (glue 199 82 (by decide))

/-- Uniform doubling gain for the size of the largest three-term
progression-free subset of an integer interval. -/
theorem roth_doubling (n : ℕ) :
    1232 * rothNumberNat n ≤ 1055 * rothNumberNat (2*n) := by
  let F := fun i : ℕ => (interp 240 (i*n) : ℤ)
  have S (a b : ℕ) : F (a+b) ≤ F a + F b := by
    dsimp [F]
    rw [Nat.add_mul]
    exact_mod_cast interp_subadd 240 (a*n) (b*n) (by decide)
  have G (a b : ℕ) (h : b ≤ a) : F a + F b ≤ F (2*a+b) := by
    dsimp [F]
    rw [Nat.add_mul, Nat.mul_assoc]
    exact_mod_cast interp_glue 240 (a*n) (b*n) (by decide) (Nat.mul_le_mul_right n h)
  have h := doubling_certificate F S G
  have exactGrid (k : ℕ) : interp 240 (240*k) = 240 * rothNumberNat k := by
    simp only [interp, Nat.mul_mod_right, Nat.sub_zero, Nat.mul_div_cancel_left k (by decide : 0 < 240),
      Nat.zero_mul, Nat.add_zero]
  change 1232 * (interp 240 (240*n) : ℤ) ≤ 1055 * (interp 240 (480*n) : ℤ) at h
  rw [show 480*n=240*(2*n) by omega, exactGrid, exactGrid] at h
  push_cast at h
  omega

end Erdos142DoublingGrowth
