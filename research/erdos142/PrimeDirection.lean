import Mathlib

/-! Progressions of a fixed step through any point of a sufficiently long interval. -/

namespace Erdos142PrimeDirection

/-- In an interval of at least `p * d` sites, each site belongs to a
`p`-term progression of step `d`. If `p` is prime and `0 < d < p`,
the other terms have a different residue modulo `p` from that site. -/
theorem exists_progression_through {p d N x : ℕ} (hp : p.Prime)
    (hd : 0 < d) (hdp : d < p) (hN : p * d ≤ N) (hx : x < N) :
    ∃ a j : ℕ, j < p ∧ x = a + j * d ∧
      (∀ i < p, a + i * d < N) ∧
      (∀ i < p, i ≠ j → (a + i * d) % p ≠ x % p) := by
  let q := x / d
  let r := x % d
  let s := q - (p - 1)
  let a := r + s * d
  let j := q - s
  have hr : r < d := Nat.mod_lt _ hd
  have hqr : r + q * d = x := by
    dsimp [r, q]
    simpa [Nat.mul_comm] using Nat.mod_add_div x d
  have hsj : s + j = q := Nat.add_sub_of_le (Nat.sub_le _ _)
  have hj : j < p := by
    dsimp [j, s]
    omega
  have hxj : x = a + j * d := by
    calc
      x = r + q * d := hqr.symm
      _ = r + (s + j) * d := by rw [hsj]
      _ = a + j * d := by simp [a, Nat.add_mul, Nat.add_assoc]
  refine ⟨a, j, hj, hxj, ?_, ?_⟩
  · intro i hi
    by_cases hq : p - 1 ≤ q
    · have hs : s + i ≤ q := by
        dsimp [s]
        omega
      have hle : a + i * d ≤ x := by
        calc
          a + i * d = r + (s + i) * d := by simp [a, Nat.add_mul, Nat.add_assoc]
          _ ≤ r + q * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hs) r
          _ = x := hqr
      exact lt_of_le_of_lt hle hx
    · have hs : s = 0 := by
        dsimp [s]
        omega
      calc
        a + i * d = r + i * d := by simp [a, hs]
        _ < d + i * d := Nat.add_lt_add_right hr _
        _ = (i + 1) * d := by rw [Nat.succ_mul, Nat.add_comm]
        _ ≤ p * d := Nat.mul_le_mul_right d (by omega)
        _ ≤ N := hN
  · intro i hi hij hmod
    let _ : Fact p.Prime := ⟨hp⟩
    have hcast := (ZMod.natCast_eq_natCast_iff' (a + i * d) (a + j * d) p).2
      (by simpa only [← hxj] using hmod)
    push_cast at hcast
    have hnonzero : (d : ZMod p) ≠ 0 := by
      intro he
      have hdvd := (ZMod.natCast_eq_zero_iff d p).1 he
      exact (not_le_of_gt hdp) (Nat.le_of_dvd hd hdvd)
    have hcastij : (i : ZMod p) = (j : ZMod p) :=
      mul_right_cancel₀ hnonzero (add_left_cancel hcast)
    have hmodij := (ZMod.natCast_eq_natCast_iff' i j p).1 hcastij
    exact hij (by simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using hmodij)

end Erdos142PrimeDirection
