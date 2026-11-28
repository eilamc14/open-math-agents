import Mathlib

/-! Quantitative propagation of a small oscillation using splitting and gluing. -/

namespace Erdos142PlateauPropagation

/-- A step may grow in proportion to the distance from the left endpoint, or
shrink in proportion to the distance from the right endpoint. -/
theorem plateau_variable_step {f : ℝ → ℝ} (hmono : Monotone f) {a b e z h : ℝ}
    (hsplit : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u+v) ≤ f u + f v + e)
    (hglue : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f u + f v ≤ f (u+v+max u v))
    (hparent : b ≤ 2*a) (hhlo : 0 ≤ h)
    (hleft : h ≤ z - (2*a-b)) (hright : 2*h ≤ b-a-z) :
    f (z+h) - f z ≤ f b - f a + e := by
  have hz : 0 ≤ z := by linarith
  have hother : 0 ≤ a-z := by linarith
  have hlo := hsplit z (a-z) hz hother
  rw [show z + (a-z) = a by ring] at hlo
  have hsize : (z+h)+(a-z)+max (z+h) (a-z) ≤ b := by
    rw [show (z+h)+(a-z) = a+h by ring]
    have hmax : max (z+h) (a-z) ≤ b-(a+h) := max_le (by linarith) (by linarith)
    linarith
  have hhi := (hglue (z+h) (a-z) (by linarith) hother).trans (hmono hsize)
  linarith

/-- A short step inside the trimmed child interval costs at most the oscillation
on the parent interval plus the splitting error. -/
theorem plateau_short_step {f : ℝ → ℝ} (hmono : Monotone f) {a b η e z h : ℝ}
    (hsplit : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u+v) ≤ f u + f v + e)
    (hglue : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f u + f v ≤ f (u+v+max u v))
    (hη : 0 < η) (hparent : b ≤ 2*a)
    (hzlo : 2*a-b+η ≤ z) (hzhi : z ≤ b-a-η)
    (hhlo : 0 ≤ h) (hhhi : h ≤ η/2) :
    f (z+h) - f z ≤ f b - f a + e :=
  plateau_variable_step hmono hsplit hglue hparent hhlo (by linarith) (by linarith)

/-- The oscillation between two ordered points of the trimmed child interval
is at most the number of short steps times the parent oscillation plus error. -/
theorem approx_plateau_trim {f : ℝ → ℝ} (hmono : Monotone f) {a b η e x y : ℝ} {k : ℕ}
    (hsplit : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u+v) ≤ f u + f v + e)
    (hglue : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f u + f v ≤ f (u+v+max u v))
    (hη : 0 < η) (hparent : b ≤ 2*a) (hk : 0 < k)
    (hstepcount : 2*((b-a)-(2*a-b)) ≤ (k:ℝ)*η)
    (hx : 2*a-b+η ≤ x) (hxy : x ≤ y) (hy : y ≤ b-a-η) :
    f y - f x ≤ (k:ℝ)*(f b - f a + e) := by
  have hkreal : 0 < (k : ℝ) := by exact_mod_cast hk
  let h := (y-x)/(k:ℝ)
  have hhlo : 0 ≤ h := div_nonneg (by linarith) hkreal.le
  have hhhi : h ≤ η/2 := by
    dsimp [h]
    apply (div_le_iff₀ hkreal).2
    linarith
  have hend : x + (k:ℝ)*h = y := by
    dsimp [h]
    field_simp
    ring
  have htel (i : ℕ) (hi : i ≤ k) :
      f (x+(i:ℝ)*h) - f x ≤ (i:ℝ)*(f b - f a + e) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hik : i ≤ k := by omega
      have hcast : (i:ℝ) ≤ (k:ℝ) := by exact_mod_cast hik
      have hprod := mul_le_mul_of_nonneg_right hcast hhlo
      have hlo : 2*a-b+η ≤ x+(i:ℝ)*h := by
        have : 0 ≤ (i:ℝ)*h := by positivity
        linarith
      have hhi : x+(i:ℝ)*h ≤ b-a-η := by linarith
      have short := plateau_short_step hmono hsplit hglue hη hparent hlo hhi hhlo hhhi
      have prev := ih hik
      push_cast
      rw [show x + ((i:ℝ)+1)*h = (x+(i:ℝ)*h)+h by ring]
      linarith
  simpa only [hend] using htel k le_rfl

private theorem doubling_chain {f : ℝ → ℝ} {L U d : ℝ}
    (hstep : ∀ z h : ℝ, 0 ≤ h → h ≤ z-L → 2*h ≤ U-z → f (z+h)-f z ≤ d)
    (k : ℕ) {x y : ℝ} (hLx : L ≤ x) (hxy : x ≤ y) (hy : 3*y ≤ 2*L+U)
    (hreach : y-L ≤ (2:ℝ)^k*(x-L)) :
    f y-f x ≤ (k:ℝ)*d := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at hreach
    have heq : x = y := by linarith
    simp [heq]
  | succ k ih =>
    let z := min y (2*x-L)
    have hxz : x ≤ z := le_min hxy (by linarith)
    have hzy : z ≤ y := min_le_left _ _
    have hzx : z ≤ 2*x-L := min_le_right _ _
    have hcost := hstep x (z-x) (by linarith) (by linarith) (by linarith)
    rw [show x+(z-x) = z by ring] at hcost
    have hzreach : y-L ≤ (2:ℝ)^k*(z-L) := by
      dsimp only [z]
      rw [min_def]
      split_ifs with hc
      · have hpow : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
        have hprod := mul_le_mul_of_nonneg_right hpow (show 0 ≤ y-L by linarith)
        linarith
      · rw [pow_succ] at hreach
        linear_combination hreach
    have hrest := ih (hLx.trans hxz) hzy hzreach
    push_cast
    nlinarith only [hcost, hrest]

private theorem halving_chain {f : ℝ → ℝ} {L U d : ℝ}
    (hstep : ∀ z h : ℝ, 0 ≤ h → h ≤ z-L → 2*h ≤ U-z → f (z+h)-f z ≤ d)
    (k : ℕ) {x y : ℝ} (hx : 2*L+U ≤ 3*x) (hxy : x ≤ y) (hy : y ≤ U)
    (hreach : U-x ≤ (2:ℝ)^k*(U-y)) :
    f y-f x ≤ (k:ℝ)*d := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at hreach
    have heq : x = y := by linarith
    simp [heq]
  | succ k ih =>
    let z := min y ((U+x)/2)
    have hxz : x ≤ z := le_min hxy (by linarith)
    have hzy : z ≤ y := min_le_left _ _
    have hzx : z ≤ (U+x)/2 := min_le_right _ _
    have hcost := hstep x (z-x) (by linarith) (by linarith) (by linarith)
    rw [show x+(z-x) = z by ring] at hcost
    have hzreach : U-z ≤ (2:ℝ)^k*(U-y) := by
      dsimp only [z]
      rw [min_def]
      split_ifs with hc
      · have hpow : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
        have hprod := mul_le_mul_of_nonneg_right hpow (show 0 ≤ U-y by linarith)
        linarith
      · rw [pow_succ] at hreach
        linear_combination hreach / 2
    have hrest := ih (by linarith) hzy hzreach
    push_cast
    nlinarith only [hcost, hrest]

/-- Two geometric chains bound the oscillation on the trimmed child interval.
Only a logarithmic number of steps is needed in its relative trim size. -/
theorem approx_plateau_log {f : ℝ → ℝ} (hmono : Monotone f) {a b η e x y : ℝ} {k : ℕ}
    (hsplit : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f (u+v) ≤ f u + f v + e)
    (hglue : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f u + f v ≤ f (u+v+max u v))
    (hη : 0 < η) (hparent : b ≤ 2*a)
    (hstepcount : (b-a)-(2*a-b) ≤ (2:ℝ)^k*η)
    (hx : 2*a-b+η ≤ x) (hxy : x ≤ y) (hy : y ≤ b-a-η) :
    f y - f x ≤ (2*(k:ℝ))*(f b-f a+e) := by
  let L := 2*a-b
  let U := b-a
  let c := (2*L+U)/3
  let d := f b-f a+e
  have hlocal z h (hh : 0 ≤ h) (hL : h ≤ z-L) (hU : 2*h ≤ U-z) :
      f (z+h)-f z ≤ d :=
    plateau_variable_step hmono hsplit hglue hparent hh hL hU
  have hLx : L + η ≤ x := hx
  have hyU : y ≤ U - η := hy
  have hd : 0 ≤ d := by
    have hz := hlocal x 0 le_rfl (by linarith) (by linarith)
    simpa using hz
  have hreachL : y-L ≤ (2:ℝ)^k*(x-L) := by
    have hmul := mul_le_mul_of_nonneg_left (show η ≤ x-L by linarith) (by positivity : 0 ≤ (2:ℝ)^k)
    change U-L ≤ (2:ℝ)^k*η at hstepcount
    linarith
  have hreachU : U-x ≤ (2:ℝ)^k*(U-y) := by
    have hmul := mul_le_mul_of_nonneg_left (show η ≤ U-y by linarith) (by positivity : 0 ≤ (2:ℝ)^k)
    change U-L ≤ (2:ℝ)^k*η at hstepcount
    linarith
  have hk : 0 ≤ (k:ℝ)*d := mul_nonneg (by positivity) hd
  change f y - f x ≤ (2*(k:ℝ))*d
  by_cases hbelow : y ≤ c
  · have hb := doubling_chain hlocal k (by linarith) hxy
      (show 3*y ≤ 2*L+U by dsimp [c] at hbelow; linarith) hreachL
    nlinarith only [hb, hk]
  by_cases habove : c ≤ x
  · have hb := halving_chain hlocal k
      (show 2*L+U ≤ 3*x by dsimp [c] at habove; linarith) hxy (by linarith) hreachU
    nlinarith only [hb, hk]
  · have hxc : x ≤ c := le_of_lt (lt_of_not_ge habove)
    have hcy : c ≤ y := le_of_lt (lt_of_not_ge hbelow)
    have hl := doubling_chain hlocal k (by linarith) hxc
      (show 3*c ≤ 2*L+U by dsimp [c]; linarith) (by linarith)
    have hu := halving_chain hlocal k
      (show 2*L+U ≤ 3*c by dsimp [c]; linarith) hcy (by linarith) (by linarith)
    nlinarith only [hl, hu]

/-- Iterating the height estimate along a finite chain incurs at most twice
the geometric upper bound on the last error. -/
theorem finite_chain_height_lower_bound (H d : ℕ → ℝ) (s : ℕ) {K : ℝ}
    (hK : 1 ≤ K) (hd₀ : 0 ≤ d 0)
    (hd : ∀ i < s, d (i+1) ≤ K*d i)
    (hH : ∀ i < s, H i/2-d (i+1) ≤ H (i+1)) :
    H 0/(2:ℝ)^s-2*K^s*d 0 ≤ H s := by
  have hK₀ : 0 ≤ K := by linarith
  have hchain (i : ℕ) (hi : i ≤ s) :
      d i ≤ K^i*d 0 ∧ H 0/(2:ℝ)^i-2*K^i*d 0 ≤ H i := by
    induction i with
    | zero =>
      simp only [pow_zero, one_mul, div_one]
      constructor
      · exact le_rfl
      · linarith
    | succ i ih =>
      have his : i < s := by omega
      obtain ⟨hli, hhi⟩ := ih (by omega)
      have hnext : d (i+1) ≤ K^(i+1)*d 0 := by
        calc
          d (i+1) ≤ K*d i := hd i his
          _ ≤ K*(K^i*d 0) := mul_le_mul_of_nonneg_left hli hK₀
          _ = _ := by rw [pow_succ]; ring
      have hbound : K^i*d 0 ≤ K^(i+1)*d 0 := by
        have h := mul_le_mul_of_nonneg_left hK (pow_nonneg hK₀ i)
        simpa only [mul_one, ← pow_succ] using mul_le_mul_of_nonneg_right h hd₀
      refine ⟨hnext, ?_⟩
      have hdivide : H 0/(2:ℝ)^(i+1) = H 0/(2:ℝ)^i/2 := by
        rw [pow_succ, div_div]
      rw [hdivide]
      linarith only [hhi, hH i his, hnext, hbound]
  exact (hchain s le_rfl).2

end Erdos142PlateauPropagation
