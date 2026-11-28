import FormalConjectures.ErdosProblems.«142»
import Mathlib

/-! Embed an extremal progression-free subset of [1,N] into a prime cyclic group
without introducing any nonzero-step progression of the prescribed length. -/

namespace Erdos142PrimeLift

open Finset Erdos142

-- The natural-number progression criterion and extremizer argument are from
-- @mucoucah's accepted reduction Erdos142.erdos_142.variants.lower.R3.
private lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

theorem lift_prime (k N : ℕ) (hk : 4 ≤ k) (hN : 2 ≤ N) :
    ∃ (p : ℕ) (_ : p.Prime) (A : Finset (ZMod p)), 2*N < p ∧ p ≤ 4*N ∧
      r k N = A.card ∧ ∀ a d : ZMod p, (∀ i : Fin k, a+(i.val : ZMod p)*d ∈ A) → d=0 := by
  classical
  obtain ⟨S, hS, hf, hcard⟩ := exists_maximizer (k := k) (by omega) N
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*N) (by omega)
  let : NeZero p := ⟨hp.ne_zero⟩
  have bound {x : ℕ} (hx : x ∈ S) : x ≤ N := (mem_Icc.mp (hS hx)).2
  let A := S.image (fun x : ℕ => (x : ZMod p))
  have recover {x : ℕ} (hx : x ∈ S) : (x : ZMod p).val = x :=
    ZMod.val_natCast_of_lt (by have := bound hx; omega)
  have size : A.card = S.card := by
    apply card_image_of_injOn
    intro x hx y hy he
    exact (recover hx).symm.trans ((congrArg ZMod.val he).trans (recover hy))
  refine ⟨p,hp,A,hlo,by omega,hcard.trans size.symm,?_⟩
  intro a d h
  let f (i : ℕ) := (a + (i : ZMod p)*d).val
  have memS {i : ℕ} (hi : i < k) : f i ∈ S := by
    obtain ⟨x,hx,he⟩ := mem_image.mp (h ⟨i,hi⟩)
    change (a + (i : ZMod p)*d).val ∈ S
    rw [← he, recover hx]
    exact hx
  have residue (i : ℕ) : (f i : ZMod p) = a + (i : ZMod p)*d :=
    ZMod.natCast_zmod_val _
  have midpoint (i : ℕ) (hi : i+2 < k) : f i + f (i+2) = f (i+1) + f (i+1) := by
    have he : ((f i + f (i+2) : ℕ) : ZMod p) = ((f (i+1)+f (i+1) : ℕ) : ZMod p) := by
      push_cast
      simp only [residue, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    have bi := bound (memS (i := i) (by omega))
    have bj := bound (memS (i := i+1) (by omega))
    have bl := bound (memS hi)
    simpa only [ZMod.val_natCast_of_lt (show f i+f (i+2)<p by omega),
      ZMod.val_natCast_of_lt (show f (i+1)+f (i+1)<p by omega)] using congrArg ZMod.val he
  let s : ℤ := (f 1 : ℤ) - f 0
  have slope (i : ℕ) (hi : i+1 < k) : (f (i+1) : ℤ) - f i = s := by
    induction i with
    | zero => rfl
    | succ j ih =>
      change (f (j+2) : ℤ) - f (j+1) = s
      have prev := ih (by omega)
      have mid := midpoint j hi
      omega
  have affine (i : ℕ) (hi : i < k) : (f i : ℤ) = f 0 + (i : ℤ)*s := by
    induction i with
    | zero => simp
    | succ j ih =>
      have prev := ih (by omega)
      have step := slope j hi
      push_cast
      linear_combination prev + step
  have noAP := (apFree_iff (by omega : 1 < k)).mp hf
  rcases lt_trichotomy s 0 with neg | eq | pos
  · exfalso
    refine noAP ⟨f (k-1), (-s).toNat, by omega, fun i hi => ?_⟩
    have x := affine (k-1) (by omega)
    have y := affine (k-1-i) (by omega)
    have t : ((k-1-i : ℕ) : ℤ) = ((k-1 : ℕ) : ℤ) - i := by omega
    have st : ((-s).toNat : ℤ) = -s := by omega
    have e : ((f (k-1) + i * (-s).toNat : ℕ) : ℤ) = f (k-1-i) := by
      push_cast
      rw [st,x,y,t]
      ring
    exact (show f (k-1) + i * (-s).toNat = f (k-1-i) by exact_mod_cast e) ▸
      memS (by omega : k-1-i < k)
  · have he : f 1 = f 0 := by dsimp [s] at eq; omega
    have hc := congrArg (fun x : ℕ => (x : ZMod p)) he
    simpa [residue] using hc
  · exfalso
    refine noAP ⟨f 0, s.toNat, by omega, fun i hi => ?_⟩
    have st : (s.toNat : ℤ) = s := by omega
    have he : ((f 0 + i*s.toNat : ℕ) : ℤ) = f i := by
      push_cast
      rw [st,affine i hi]
    have e : f 0 + i*s.toNat = f i := by exact_mod_cast he
    exact e ▸ memS hi

end Erdos142PrimeLift
