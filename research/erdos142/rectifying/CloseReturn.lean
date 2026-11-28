import RepeatedStep

/-! Close returns across a mask with large prime-power modulus are impossible. -/

namespace Erdos142Rectifying

/-- For a reduced approximant, no nonzero return with fewer than k steps
can land in the same residue modulo a power of a divisor of its denominator.
The hypotheses allow every nonzero denominator below p. -/
theorem no_close_return_collision {p k b ℓ e g t : ℕ} {a d s Δ : ℤ}
    (hp : p.Prime) (bpos : 0 < b) (bp : b < p) (gpos : 0 < g)
    (hstep : t = g*b) (hlen : t < k)
    (reduced : IsCoprime (b : ℤ) a) (divides : ℓ ∣ b)
    (power : k ≤ ℓ^e) (hs : s = (g : ℤ)*a)
    (ret : (t : ℤ)*d-s*p = Δ) :
    ¬ ((ℓ^e : ℕ) : ℤ) ∣ Δ := by
  intro collision
  have gcd := coprime_repeated_step (B := b) (d := d) hp bp bpos le_rfl divides reduced
  have cop : IsCoprime ((ℓ^e : ℕ) : ℤ) ((b : ℤ)*d-a*p) := by
    push_cast
    exact gcd.pow_left
  have product : Δ = (g : ℤ)*((b : ℤ)*d-a*p) := by
    rw [← ret,hstep,hs]
    push_cast
    ring
  rw [product] at collision
  have dvd : ℓ^e ∣ g := by exact_mod_cast cop.dvd_of_dvd_mul_right collision
  have hglarge := Nat.le_of_dvd gpos dvd
  have hgsmall : g ≤ t := by
    simpa [hstep] using Nat.mul_le_mul_left g (show 1 ≤ b by omega)
  omega

end Erdos142Rectifying

#print axioms Erdos142Rectifying.no_close_return_collision
