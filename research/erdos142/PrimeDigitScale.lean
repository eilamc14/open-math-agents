import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib.Algebra.Field.ZMod

/-! Nonzero low digits in a prime radix preserve avoidance of long progressions. -/

namespace Erdos142PrimeDigitScale

open Finset Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- A step not divisible by the prime visits the zero low digit in fewer than
`p` steps, so a progression using only nonzero low digits has constant low digit. -/
private theorem hits_zero {p : ℕ} (hp : p.Prime) {a d : ℕ} (hd : ¬ p ∣ d) :
    ∃ i < p, p ∣ a + i*d := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let j : ZMod p := -(a : ZMod p) / (d : ZMod p)
  have hd' : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hd
  refine ⟨j.val, ZMod.val_lt j, (ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [j]
  rw [div_mul_cancel₀ _ hd', add_neg_cancel]

/-- A nonzero low digit contributes a factor of `p - 1` at scale `p`. -/
theorem r_prime_digit_mul (k p n : ℕ) (hk : 1 < k) (hp : p.Prime) (hle : p ≤ k) :
    (p - 1) * r k n ≤ r k (p*n) := by
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer hk n
  let digits := Ico 1 p
  let pack (uv : ℕ × ℕ) := p * (uv.2 - 1) + uv.1
  let B := (digits ×ˢ A).image pack
  have recover {v u : ℕ} (hv : v ∈ digits) (hu : u ∈ A) :
      pack (v,u) % p = v ∧ pack (v,u) / p + 1 = u := by
    have hlt : v < p := (mem_Ico.mp hv).2
    have hpos : 1 ≤ u := (mem_Icc.mp (hA hu)).1
    constructor
    · dsimp [pack]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    · dsimp [pack]
      rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt]
      omega
  have mem_of_pack {b : ℕ} (hb : b ∈ B) : b % p ∈ digits ∧ b / p + 1 ∈ A := by
    obtain ⟨⟨v,u⟩, hpair, rfl⟩ := mem_image.mp hb
    have ⟨hv,hu⟩ := mem_product.mp hpair
    obtain ⟨hm,hd⟩ := recover hv hu
    exact ⟨hm.symm ▸ hv, hd.symm ▸ hu⟩
  have size : B.card = (p-1) * A.card := by
    have hinj : Set.InjOn pack ↑(digits ×ˢ A) := by
      rintro ⟨v,u⟩ hpair ⟨v',u'⟩ hpair' he
      obtain ⟨hv,hu⟩ := mem_product.mp hpair
      obtain ⟨hv',hu'⟩ := mem_product.mp hpair'
      obtain ⟨hm,hd⟩ := recover hv hu
      obtain ⟨hm',hd'⟩ := recover hv' hu'
      apply Prod.ext
      · exact hm.symm.trans ((congrArg (· % p) he).trans hm')
      · exact hd.symm.trans ((congrArg (fun b : ℕ => b / p + 1) he).trans hd')
    simp [B, Finset.card_image_of_injOn hinj, digits]
  have hB : B ⊆ Icc 1 (p*n) := by
    intro b hb
    obtain ⟨⟨v,u⟩, hpair, rfl⟩ := mem_image.mp hb
    obtain ⟨hv,hu⟩ := mem_product.mp hpair
    obtain ⟨hvpos,hvlt⟩ := mem_Ico.mp hv
    obtain ⟨hupos,hule⟩ := mem_Icc.mp (hA hu)
    change 1 ≤ u at hupos
    apply mem_Icc.mpr
    constructor
    · simp only [pack]
      omega
    · change p*(u-1)+v ≤ p*n
      calc
        _ ≤ p*(u-1)+p := Nat.add_le_add_left (le_of_lt hvlt) _
        _ = p*u := by
          rw [← Nat.mul_succ]
          exact congrArg (p * ·) (Nat.sub_add_cancel hupos)
        _ ≤ _ := Nat.mul_le_mul_left p hule
  have hBfree : (B : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff hk] at hfree ⊢
    rintro ⟨a,d,hd,hterms⟩
    have hdiv : p ∣ d := by
      by_contra h
      obtain ⟨i,hi,hi0⟩ := hits_zero hp h
      have hv := (mem_Ico.mp (mem_of_pack (hterms i (hi.trans_le hle))).1).1
      rw [Nat.mod_eq_zero_of_dvd hi0] at hv
      omega
    obtain ⟨e,rfl⟩ := hdiv
    apply hfree
    have hepos : 0 < e := by
      by_contra he
      have he0 : e = 0 := by omega
      simp [he0] at hd
    refine ⟨a/p+1,e,hepos,?_⟩
    intro i hi
    have h := (mem_of_pack (hterms i hi)).2
    have he : (a + i * (p*e))/p + 1 = (a/p+1) + i*e := by
      rw [show i*(p*e)=p*(i*e) by ac_rfl, Nat.add_mul_div_left _ _ hp.pos]
      omega
    rwa [he] at h
  rw [hcard, ← size]
  exact card_le_r hB hBfree

/-- Iterating the nonzero-digit construction at a fixed prime radix. -/
theorem r_prime_digit_pow (k p n a : ℕ) (hk : 1 < k) (hp : p.Prime) (hle : p ≤ k) :
    (p-1)^a * r k n ≤ r k (p^a * n) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hstep := r_prime_digit_mul k p (p^a*n) hk hp hle
    calc
      _ = (p-1) * ((p-1)^a * r k n) := by rw [pow_succ']; ac_rfl
      _ ≤ (p-1) * r k (p^a*n) := Nat.mul_le_mul_left _ ih
      _ ≤ r k (p^(a+1)*n) := by simpa only [pow_succ', Nat.mul_assoc] using hstep

end Erdos142PrimeDigitScale

#print axioms Erdos142PrimeDigitScale.r_prime_digit_mul
#print axioms Erdos142PrimeDigitScale.r_prime_digit_pow
