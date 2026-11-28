import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import PrimeDigitScale
import Mathlib

/-! A uniformly weighted transfer between two interval lengths. -/

namespace Erdos142Periodic

open Finset Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- A gap as long as the greatest possible step in the target interval
allows an extremizer on the source interval to be repeated periodically. -/
theorem weighted {k n N : ℕ} (hk : 1 < k) (hn : 0 < n) (w : ℕ → ℝ) :
    ∃ B ⊆ Icc 1 N, (B : Set ℕ).IsAPOfLengthFree k ∧
      (r k n : ℝ) * (∑ i ∈ Icc 1 N, w i) ≤
      ((n + (N-1)/(k-1) : ℕ) : ℝ) * ∑ i ∈ B, w i := by
  classical
  let g := (N-1)/(k-1)
  let P := n + g
  have hP : 0 < P := by change 0 < n + g; exact Nat.add_pos_left hn g
  let : NeZero P := ⟨hP.ne'⟩
  obtain ⟨A,hA,hfree,hcard⟩ := exists_maximizer (k := k) hk n
  let enc (a : ℕ) : ZMod P := (a-1 : ℕ)
  have undo {a : ℕ} (ha : a ∈ A) : (enc a).val+1 = a := by
    have hab := mem_Icc.mp (hA ha)
    have hlt : a-1 < P := (show a-1 < n by omega).trans_le (Nat.le_add_right n g)
    simp only [enc, ZMod.val_natCast_of_lt hlt]
    omega
  let D := A.image enc
  have size : D.card = A.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    exact (undo ha).symm.trans ((congrArg (fun z : ZMod P => z.val+1) he).trans (undo hb))
  have decode {z : ZMod P} (hz : z ∈ D) : z.val+1 ∈ A := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    rwa [undo ha]
  let B (s : ZMod P) := (Icc 1 N : Finset ℕ).filter (fun (x : ℕ) => (x : ZMod P)+s ∈ D)
  have free (s : ZMod P) : (B s : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk).mpr
    rintro ⟨a,d,hd,hits⟩
    have first : a ∈ B s := by simpa using hits 0 (by omega)
    have last := mem_Icc.mp (mem_filter.mp (hits (k-1) (by omega))).1
    have ha := (mem_Icc.mp (mem_filter.mp first).1).1
    have hstep : d ≤ g := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr
      rw [Nat.mul_comm]
      omega
    let z (i : ℕ) := ((a+i*d : ℕ) : ZMod P)+s
    have allowed (i : ℕ) (hi : i < k) : (z i).val+1 ∈ A :=
      decode (mem_filter.mp (hits i hi)).2
    have lift (i : ℕ) (hi : i < k) : (z i).val = (z 0).val+i*d := by
      induction i with
      | zero => simp
      | succ i ih =>
        have prev := allowed i (by omega)
        have old := (mem_Icc.mp (hA prev)).2
        have fit : (z i).val+d < P := by change (z i).val+d < n+g; omega
        have eqn : z (i+1) = ((z i).val+d : ℕ) := by
          push_cast
          simp only [ZMod.natCast_zmod_val, z, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
          ring
        rw [eqn,ZMod.val_natCast_of_lt fit,ih (by omega),Nat.succ_mul]
        omega
    apply (apFree_iff hk).mp hfree
    refine ⟨(z 0).val+1,d,hd,fun i hi => ?_⟩
    have mem := allowed i hi
    rw [lift i hi] at mem
    rwa [show (z 0).val + 1 + i*d = (z 0).val+i*d+1 by omega]
  have total : (∑ s : ZMod P, ∑ i ∈ B s, w i) =
      (A.card : ℝ) * ∑ i ∈ Icc 1 N, w i := by
    calc
      _ = ∑ s : ZMod P, ∑ i ∈ Icc 1 N, if (i : ZMod P)+s ∈ D then w i else 0 := by
        apply sum_congr rfl
        intro s _
        exact sum_filter _ _
      _ = ∑ i ∈ Icc 1 N, ∑ s : ZMod P, if (i : ZMod P)+s ∈ D then w i else 0 := sum_comm
      _ = ∑ i ∈ Icc 1 N, (A.card : ℝ)*w i := by
        apply sum_congr rfl
        intro i _
        rw [← size]
        calc
          _ = ∑ s : ZMod P, if s ∈ D then w i else 0 :=
            Equiv.sum_comp (Equiv.addLeft (i : ZMod P)) (fun s => if s ∈ D then w i else 0)
          _ = _ := by simp
      _ = _ := (mul_sum ..).symm
  obtain ⟨s,_,best⟩ := exists_max_image (univ : Finset (ZMod P))
      (fun t => ∑ i ∈ B t, w i) univ_nonempty
  have upper : (∑ t : ZMod P, ∑ i ∈ B t, w i) ≤ (P : ℝ) * ∑ i ∈ B s, w i := by
    simpa only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] using
      sum_le_sum (fun t ht => best t ht)
  exact ⟨B s,filter_subset _ _,free s,by rwa [total,← hcard] at upper⟩

theorem scale_bound {k n N : ℕ} (hk : 1 < k) (hn : 0 < n) :
    N * r k n ≤ (n+(N-1)/(k-1)) * r k N := by
  obtain ⟨B,hB,hfree,h⟩ := weighted (N := N) hk hn (fun _ => 1)
  have h' : r k n * N ≤ (n+(N-1)/(k-1)) * B.card := by
    exact_mod_cast (show (r k n : ℝ) * N ≤ ((n+(N-1)/(k-1) : ℕ) : ℝ) * B.card by simpa using h)
  rw [Nat.mul_comm N]
  exact h'.trans (Nat.mul_le_mul_left _ (card_le_r hB hfree))

/-- An arbitrary target length inherits the density of a source at the cost
of one prime digit per enlargement by a factor of p, plus the final gap. -/
theorem prime_scale_bound (k p n j N : ℕ) (hk : 1 < k) (hp : p.Prime)
    (hpk : p ≤ k) (hn : 0 < n) :
    N * ((p-1)^j * r k n) ≤ (p^j*n+(N-1)/(k-1)) * r k N :=
  (Nat.mul_le_mul_left N (Erdos142PrimeDigitScale.r_prime_digit_pow k p n j hk hp hpk)).trans
    (scale_bound hk (Nat.mul_pos (pow_pos hp.pos j) hn))

end Erdos142Periodic
