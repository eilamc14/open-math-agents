import Mathlib

/-! Repeated steps of a cyclic progression can have a unique small integral
lift and then force complete residue coverage along the corresponding strand. -/

namespace Erdos142Rectifying

/-- A short repeated step is the only lift compatible with representatives in [0,M]. -/
theorem repeated_step_eq {p M k b : ℕ} {a d : ℤ} (start : ZMod p)
    (x : ℕ → ℤ)
    (rep : ∀ i < k, (x i : ZMod p) = start+(i : ZMod p)*(d : ZMod p))
    (fit : ∀ i < k, 0 ≤ x i ∧ x i ≤ M)
    (small : |(b : ℤ)*d-a*p| < (p : ℤ)-M) :
    ∀ i, i+b < k → x (i+b)-x i = (b : ℤ)*d-a*p := by
  intro i hi
  have hi' : i < k := by omega
  have eq : ((x (i+b)-x i-((b : ℤ)*d-a*p) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [rep _ hi, rep _ hi']
    simp only [ZMod.natCast_self, mul_zero, sub_zero, Nat.cast_add]
    ring
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp eq
  have absolute : |x (i+b)-x i-((b : ℤ)*d-a*p)| < (p : ℤ) := by
    rw [abs_lt] at small ⊢
    have h₁ := fit (i+b) hi
    have h₂ := fit i hi'
    omega
  have e := Int.eq_zero_of_abs_lt_dvd dv absolute
  omega

/-- Reduced approximant numerators and prime host modulus force every
divisor of the repeated-step spacing to be coprime to the lifted step. -/
theorem coprime_repeated_step {p B b ℓ : ℕ} {a d : ℤ}
    (hp : p.Prime) (hpB : B < p) (bpos : 0 < b) (hb : b ≤ B)
    (divides : ℓ ∣ b) (reduced : IsCoprime (b : ℤ) a) :
    IsCoprime (ℓ : ℤ) ((b : ℤ)*d-a*p) := by
  have bp : Nat.Coprime b p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    have := Nat.le_of_dvd bpos dv
    omega
  have primeCop : IsCoprime (b : ℤ) (p : ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa using bp
  obtain ⟨u,v,bezout⟩ := reduced.mul_right primeCop
  have whole : IsCoprime (b : ℤ) ((b : ℤ)*d-a*p) := by
    refine ⟨u+v*d,-v,?_⟩
    linear_combination bezout
  exact whole.of_isCoprime_of_dvd_left (by exact_mod_cast divides)

/-- Every nontrivial divisor of the repeated-step spacing fails to divide the step. -/
theorem not_dvd_repeated_step {p B b ℓ : ℕ} {a d : ℤ}
    (hp : p.Prime) (hpB : B < p) (bpos : 0 < b) (hb : b ≤ B)
    (ℓnontrivial : 1 < ℓ) (divides : ℓ ∣ b) (reduced : IsCoprime (b : ℤ) a) :
    ¬ (ℓ : ℤ) ∣ ((b : ℤ)*d-a*p) := by
  intro dv
  have cop := coprime_repeated_step (d := d) hp hpB bpos hb divides reduced
  have unit := cop.isUnit_of_dvd dv
  have he : (ℓ : ℤ) ∣ 1 := isUnit_iff_dvd_one.mp unit
  have hn : ℓ ∣ 1 := by exact_mod_cast he
  exact ℓnontrivial.not_ge (Nat.le_of_dvd (by decide) hn)

/-- A run of m consecutive terms of an integral progression with step
coprime to m contains a representative of every residue class. -/
theorem affine_hits_zmod {m : ℕ} [NeZero m] {base h : ℤ}
    (cop : IsCoprime (m : ℤ) h) (r : ZMod m) :
    ∃ j : ℕ, j < m ∧ ((base+(j : ℤ)*h : ℤ) : ZMod m) = r := by
  obtain ⟨u,v,relation⟩ := cop
  have inv : (v : ZMod m)*(h : ZMod m) = 1 := by
    have eq := congrArg (fun t : ℤ => (t : ZMod m)) relation
    push_cast at eq
    simpa using eq
  let q := (r-(base : ZMod m))*(v : ZMod m)
  refine ⟨q.val,ZMod.val_lt q,?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  calc
    _ = (base : ZMod m)+(r-(base : ZMod m))*((v : ZMod m)*(h : ZMod m)) := by
      dsimp [q]
      ring
    _ = _ := by rw [inv]; ring

/-- Every residue modulo ℓ^e occurs on a b-spaced strand of suitable length. -/
theorem repeated_step_hits {p M k B b ℓ e i : ℕ} {a d : ℤ} (start : ZMod p)
    (x : ℕ → ℤ)
    (rep : ∀ j < k, (x j : ZMod p) = start+(j : ZMod p)*(d : ZMod p))
    (fit : ∀ j < k, 0 ≤ x j ∧ x j ≤ M)
    (small : |(b : ℤ)*d-a*p| < (p : ℤ)-M)
    (hp : p.Prime) (hpB : B < p) (bpos : 0 < b) (hb : b ≤ B)
    (ℓpos : 0 < ℓ) (divides : ℓ ∣ b) (reduced : IsCoprime (b : ℤ) a)
    (length : ∀ j < ℓ^e, i+j*b < k) (r : ZMod (ℓ^e)) :
    ∃ j : ℕ, j < ℓ^e ∧ (x (i+j*b) : ZMod (ℓ^e)) = r := by
  let h := (b : ℤ)*d-a*p
  have cop : IsCoprime ((ℓ^e : ℕ) : ℤ) h := by
    push_cast
    exact (coprime_repeated_step hp hpB bpos hb divides reduced).pow_left
  have formula (j : ℕ) (hj : j < ℓ^e) : x (i+j*b) = x i+(j : ℤ)*h := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have eq := repeated_step_eq start x rep fit small (i+j*b)
        (by simpa [Nat.succ_mul, Nat.add_assoc] using length (j+1) hj)
      have prev := ih (by omega)
      push_cast
      linear_combination eq + prev
  let : NeZero (ℓ^e) := ⟨(pow_pos ℓpos _).ne'⟩
  obtain ⟨j,hj,he⟩ := affine_hits_zmod (base := x i) cop r
  exact ⟨j,hj,by rwa [formula j hj]⟩

end Erdos142Rectifying

#print axioms Erdos142Rectifying.repeated_step_eq
#print axioms Erdos142Rectifying.not_dvd_repeated_step
#print axioms Erdos142Rectifying.repeated_step_hits
