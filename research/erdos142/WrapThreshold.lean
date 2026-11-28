import Mathlib

/-! A lower bound on the width of a modular arithmetic progression that wraps. -/

namespace Erdos142WrapThreshold

/-- A walk of length `k` with increments `d` and `d - (2*m+1)` requires this
width if it takes a down step and `d ≤ m`. -/
theorem width_of_wrapping_walk {k : ℕ} {m d L : ℤ} (x : ℕ → ℤ)
    (hk : 3 ≤ k) (hp : 3 * (k : ℤ) ≤ 2 * m + 1) (hd : d ≤ m)
    (hx : ∀ i < k, 0 ≤ x i ∧ x i ≤ L)
    (hstep : ∀ i, i + 1 < k →
      x (i + 1) - x i = d ∨ x (i + 1) - x i = d - (2 * m + 1))
    (hwrap : ∃ i, i + 1 < k ∧ x (i + 1) - x i = d - (2 * m + 1)) :
    m + (↑((k - 1) / 2) : ℤ) ≤ L := by
  let s : ℕ := (k - 1) / 2
  change m + (s : ℤ) ≤ L
  by_contra! hsmall
  obtain ⟨i, hi, hdown⟩ := hwrap
  have hd_lower : 2 * m + 1 - L ≤ d := by
    have hstart := hx i (by omega)
    have hend := hx (i + 1) hi
    omega
  have hup_wide : L < 2 * d := by
    dsimp [s] at hsmall
    omega
  have hdown_wide : L < 2 * (2 * m + 1 - d) := by omega
  have htwo (j : ℕ) (hj : j + 2 < k) :
      x (j + 2) = x j + (2 * d - (2 * m + 1)) := by
    have hfirst := hx j (by omega)
    have hlast := hx (j + 2) hj
    have hnext := hstep (j + 1) hj
    change x (j + 2) - x (j + 1) = d ∨
      x (j + 2) - x (j + 1) = d - (2 * m + 1) at hnext
    rcases hstep j (by omega) with hu | hdn <;>
      rcases hnext with hu' | hdn' <;> omega
  have horbit (b t : ℕ) (ht : b + 2 * t < k) :
      x (b + 2 * t) = x b + (t : ℤ) * (2 * d - (2 * m + 1)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have heq : b + 2 * (t + 1) = (b + 2 * t) + 2 := by omega
      rw [heq, htwo _ (by omega), ih (by omega)]
      push_cast
      ring
  have hs : 1 ≤ s := by dsimp [s]; omega
  have hsk : 2 * s < k := by dsimp [s]; omega
  have hpre : 1 + 2 * (s - 1) < k := by omega
  have hgap : d + (s : ℤ) * (2 * m + 1 - 2 * d) ≤ L := by
    rcases hstep 0 (by omega) with hu | hdn
    · have hlast := horbit 0 s (by omega)
      have hlast_lo := (hx (0 + 2 * s) (by omega)).1
      have hfirst_hi := (hx 1 (by omega)).2
      norm_num at hu
      linarith
    · have hlast := horbit 1 (s - 1) hpre
      have hlast_lo := (hx (1 + 2 * (s - 1)) hpre).1
      have hfirst_hi := (hx 0 (by omega)).2
      have hcast : ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 := by omega
      rw [hcast] at hlast
      norm_num at hdn
      linarith
  have hprod : 0 ≤ (2 * (s : ℤ) - 1) * (m - d) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

/-- Below the sharp span threshold, an oriented modular progression lifts
term-by-term to an increasing arithmetic progression of ordinary integers. -/
theorem short_cyclic_progression {k m L : ℕ} (a d : ZMod (2*m+1))
    (hk : 3 ≤ k) (hp : 3*k ≤ 2*m+1) (hd : d.val ≤ m)
    (small : L < m+(k-1)/2)
    (inside : ∀ i < k, (a+(i : ZMod (2*m+1))*d).val ≤ L) :
    ∀ i, i+1 < k →
      (a+((i+1 : ℕ) : ZMod (2*m+1))*d).val =
        (a+(i : ZMod (2*m+1))*d).val+d.val := by
  let term (i : ℕ) := a+(i : ZMod (2*m+1))*d
  let x (i : ℕ) : ℤ := (term i).val
  have step (i : ℕ) : term (i+1) = term i + d := by dsimp [term]; push_cast; ring
  have alternatives (i : ℕ) : x (i+1)-x i = d.val ∨
      x (i+1)-x i = (d.val : ℤ)-(2*(m : ℤ)+1) := by
    dsimp [x]
    rw [step]
    by_cases h : (term i).val+d.val < 2*m+1
    · left
      rw [ZMod.val_add_of_lt h]
      omega
    · right
      have eq := ZMod.val_add_val_of_le (Nat.le_of_not_gt h)
      omega
  intro i hi
  by_contra fail
  have ne : x (i+1)-x i ≠ d.val := by dsimp [x, term]; omega
  have wide := width_of_wrapping_walk x hk (by exact_mod_cast hp) (by exact_mod_cast hd)
    (L := (L : ℤ)) (fun j hj => ⟨by dsimp [x]; positivity, by dsimp [x, term]; exact_mod_cast inside j hj⟩)
    (fun j _ => alternatives j) ⟨i,hi,(alternatives i).resolve_left ne⟩
  omega

/-- At the threshold span the walk with common residue m mod (2m+1)
alternates between two runs of consecutive integers. -/
theorem matching_walk (k m : ℕ) (hk : 3 ≤ k) :
    ∃ x : ℕ → ℤ,
      (∀ i < k, 0 ≤ x i ∧ x i ≤ (m : ℤ) + ((k-1)/2 : ℕ)) ∧
      (∀ i, x (i+1) - x i = m ∨ x (i+1) - x i = -(m : ℤ)-1) ∧
      x 1-x 0=m ∧ x 2-x 1= -(m : ℤ)-1 ∧
      x 1=(m : ℤ)+((k-1)/2 : ℕ) ∧ x (2*((k-1)/2))=0 := by
  let s := (k-1)/2
  let x (i : ℕ) : ℤ := (s : ℤ)-(i/2 : ℕ)+(if i%2=0 then 0 else (m : ℤ))
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only [x, s]
    split <;> omega
  · intro i
    dsimp only [x]
    split <;> split <;> omega
  · dsimp [x,s]
    omega

end Erdos142WrapThreshold
