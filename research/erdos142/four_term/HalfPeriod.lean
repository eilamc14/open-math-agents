import Mathlib

/-! Four-term height defects on a segment passing its half-period. -/

namespace Erdos142Four

/-- Along a segment of ordinary unit steps, a positive four-term defect
makes the increments over two sites strictly increase. -/
lemma twoStep_increases (f : ℕ → ℝ) (m : ℕ)
    (positive : ∀ i, 1 ≤ i → i < m →
      0 < f i + f (i+3) - f (i+1) - f (i+2)) :
    ∀ j, 1 < j → j ≤ m → f 3 - f 1 < f (j+2) - f j := by
  intro j hj hm
  induction j with
  | zero => omega
  | succ j ih =>
    have h := positive j (by omega) (by omega)
    by_cases h1 : j = 1
    · subst j
      norm_num at h ⊢
      linarith
    · have hi := ih (by omega) (by omega)
      change f 3 - f 1 < f (j+3) - f (j+1)
      linarith

/-- The four residues m,1,m+2,3 form a progression of step m+1
modulo 2m. Its defect has the opposite sign to the ordinary-chain sum. -/
theorem halfPeriod_obstruction (f : ℕ → ℝ) {m : ℕ} (hm : 2 ≤ m)
    (ordinary : ∀ i, 1 ≤ i → i < m →
      0 < f i + f (i+3) - f (i+1) - f (i+2)) :
    f m + f 3 - f 1 - f (m+2) < 0 := by
  have h := twoStep_increases f m ordinary m (by omega) (by omega)
  linarith

end Erdos142Four

namespace Erdos142Four

/-- A periodic list cannot have all of its consecutive two-site height
increments strictly increasing, even if each pair uses a different lift. -/
theorem no_periodic_pairs (lo hi : ℕ → ℝ) {q : ℕ} (hq : 0 < q)
    (clo : lo q = lo 0) (chi : hi q = hi 0)
    (pos : ∀ i < q, 0 < lo i + hi (i+1) - lo (i+1) - hi i) : False := by
  let D (i : ℕ) := hi i - lo i
  have inc (i : ℕ) (h : i < q) : D i < D (i+1) := by
    have := pos i h
    dsimp [D]
    linarith
  have grow (j : ℕ) (hj : j ≤ q) : D 0 ≤ D j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (ih (by omega)).trans (inc j (by omega)).le
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have last := (grow k (by omega)).trans_lt (inc k (by omega))
  dsimp [D] at last
  rw [chi, clo] at last
  exact (lt_irrefl _ last)

/-- In an additive group, if sheet offsets are killed by doubling, using
one offset on even sites and another on odd sites preserves the progression. -/
theorem alternate_pairs {G : Type*} [AddCommGroup G] (x t h j : G)
    (hh : h+h = 0) (hj : j+j = 0) :
    let d := t+j-h
    x+h+d = x+t+j ∧
      x+h+d+d = x+t+t+h ∧
      x+h+d+d+d = x+t+t+t+j := by
  dsimp
  constructor
  · abel
  constructor <;> abel_nf at * <;> grind

end Erdos142Four

namespace Erdos142Four

/-- A complete quotient orbit of admissible two-site pairs rules out a
height with positive defect at every step with nonzero double. -/
theorem periodic_pair_obstruction {G : Type*} [AddCommGroup G]
    (F : G → ℝ) (S : G → Prop) (x h : ℕ → G) (t : G) {q : ℕ}
    (hq : 0 < q) (ht : t+t ≠ 0) (half : ∀ i, h i+h i = 0)
    (next : ∀ i, x (i+1) = x i+t) (closes : x q+h q = x 0+h 0)
    (sites : ∀ i, S (x i+h i) ∧ S (x i+t+t+h i))
    (strict : ∀ a d, d+d ≠ 0 → S a → S (a+d) → S (a+d+d) → S (a+d+d+d) →
      0 < F a + F (a+d+d+d) - F (a+d) - F (a+d+d)) : False := by
  refine no_periodic_pairs (fun i => F (x i+h i))
    (fun i => F (x i+t+t+h i)) hq (congrArg F closes) ?_ ?_
  · apply congrArg F
    calc
      x q+t+t+h q = (x q+h q)+t+t := by abel
      _ = (x 0+h 0)+t+t := by rw [closes]
      _ = x 0+t+t+h 0 := by abel
  · intro i _
    let d := t+h (i+1)-h i
    have hdouble : d+d = t+t := by
      dsimp [d]
      calc
        _ = t+t+(h (i+1)+h (i+1))-(h i+h i) := by abel
        _ = _ := by simp [half]
    obtain ⟨e₁,e₂,e₃⟩ := alternate_pairs (x i) t (h i) (h (i+1)) (half i) (half (i+1))
    change x i+h i+d = _ at e₁
    change x i+h i+d+d = _ at e₂
    change x i+h i+d+d+d = _ at e₃
    rw [← next i] at e₁ e₃
    have result := strict (x i+h i) d (hdouble ▸ ht) (sites i).1
      (e₁.symm ▸ (sites (i+1)).1) (e₂.symm ▸ (sites i).2) (e₃.symm ▸ (sites (i+1)).2)
    rw [e₃, e₂, e₁] at result
    exact result

end Erdos142Four
