import Mathlib

namespace Erdos142Rectifying

open Finset

/-- Every modular four-term progression supported on the mask lifts without wrap. -/
def FourRectifying (p : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a b c d : ℕ, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
    (a : ZMod p) + (c : ZMod p) = 2*(b : ZMod p) →
    (b : ZMod p) + (d : ZMod p) = 2*(c : ZMod p) →
    a+c = 2*b ∧ b+d = 2*c

lemma fourRectifying_shift {p m : ℕ} {S : Finset ℕ}
    (h : FourRectifying p S) (hm : ∀ x ∈ S, m ≤ x) :
    FourRectifying p (S.image fun x => x-m) := by
  classical
  intro a b c d ha hb hc hd he₁ he₂
  obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
  obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
  obtain ⟨c',hc',rfl⟩ := mem_image.mp hc
  obtain ⟨d',hd',rfl⟩ := mem_image.mp hd
  rw [Nat.cast_sub (hm a' ha'), Nat.cast_sub (hm c' hc'), Nat.cast_sub (hm b' hb')] at he₁
  rw [Nat.cast_sub (hm b' hb'), Nat.cast_sub (hm d' hd'), Nat.cast_sub (hm c' hc')] at he₂
  have he₁' : (a' : ZMod p) + c' = 2*(b' : ZMod p) := by linear_combination he₁
  have he₂' : (b' : ZMod p) + d' = 2*(c' : ZMod p) := by linear_combination he₂
  obtain ⟨q₁,q₂⟩ := h a' b' c' d' ha' hb' hc' hd' he₁' he₂'
  have ha0 := hm a' ha'
  have hb0 := hm b' hb'
  have hc0 := hm c' hc'
  have hd0 := hm d' hd'
  omega

private theorem doubled_pair_absent {p : ℕ} {S : Finset ℕ}
    (h : FourRectifying p S) (h0 : 0 ∈ S) {d : ℕ}
    (hd : 0 < d) (hpd : 2*d < p) (h₁ : d ∈ S) (h₂ : p-d ∈ S) :
    2*d ∉ S ∧ p-2*d ∉ S := by
  have hc : ((p-d : ℕ) : ZMod p) = -(d : ZMod p) := by
    rw [Nat.cast_sub (by omega : d ≤ p), ZMod.natCast_self, zero_sub]
  have hc₂ : ((p-2*d : ℕ) : ZMod p) = -2*(d : ZMod p) := by
    rw [Nat.cast_sub (by omega : 2*d ≤ p), ZMod.natCast_self, zero_sub]
    push_cast
    ring
  constructor
  · intro ht
    have he := (h (p-d) 0 d (2*d) h₂ h0 h₁ ht
      (by simp [hc]) (by push_cast; ring)).1
    omega
  · intro ht
    have he := (h (p-2*d) (p-d) 0 d ht h₂ h0 h₁
      (by rw [hc₂,hc]; push_cast; ring) (by simp [hc])).2
    omega

private theorem four_rectifying_card_le_zero {p : ℕ} {S : Finset ℕ}
    (hp : Odd p) (fit : ∀ x ∈ S, x < p) (h0 : 0 ∈ S)
    (h : FourRectifying p S) : S.card ≤ p/2+1 := by
  classical
  obtain ⟨n,hn⟩ := hp
  let I := Icc 1 n
  let L := S.filter fun x => 0 < x ∧ x ≤ n
  let U₀ := S.filter fun x => n < x
  let U := U₀.image fun x => p-x
  have hI : I.card = n := by simp [I]
  have hL : L ⊆ I := by
    intro x hx
    obtain ⟨_,hlo,hhi⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨hlo,hhi⟩
  have hU : U ⊆ I := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hS,hy0⟩ := mem_filter.mp hy
    have hy1 := fit y hS
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hUc : U.card = U₀.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    have hx' := fit x (mem_filter.mp hx).1
    have hy' := fit y (mem_filter.mp hy).1
    change p-x = p-y at e
    omega
  have hSum : S.card = L.card + U.card + 1 := by
    have hsplit : L ∪ U₀ = S.erase 0 := by
      ext x
      simp only [L, U₀, mem_union, mem_filter, mem_erase]
      by_cases hz : x=0
      · subst x
        simp
      · have hxpos : 0 < x := by omega
        by_cases hxn : x ≤ n
        · simp [hz, hxpos, hxn, not_lt_of_ge hxn]
        · simp [hz, hxn, Nat.lt_of_not_ge hxn]
    have hdisj : Disjoint L U₀ := disjoint_left.mpr fun x hx hy =>
      (not_lt_of_ge (mem_filter.mp hx).2.2) (mem_filter.mp hy).2
    have hc : (L ∪ U₀).card = L.card+U₀.card := card_union_of_disjoint hdisj
    rw [hsplit, card_erase_of_mem h0, ← hUc] at hc
    have hne : 0 < S.card := card_pos.mpr ⟨0,h0⟩
    omega
  let dbl (x : ℕ) := min (2*x) (p-2*x)
  have hdbl : ∀ x ∈ L ∩ U, dbl x ∈ I \ (L ∪ U) := by
    intro x hx
    obtain ⟨hxl,hxu⟩ := mem_inter.mp hx
    obtain ⟨hxS,hx0,hx1⟩ := mem_filter.mp hxl
    obtain ⟨y,hy,he⟩ := mem_image.mp hxu
    have hyS := (mem_filter.mp hy).1
    have hyfit := fit y hyS
    have hy' : p-x = y := by omega
    have hnS := doubled_pair_absent h h0 hx0 (by omega) hxS (hy' ▸ hyS)
    apply mem_sdiff.mpr
    refine ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · dsimp [dbl]; omega
    · dsimp [dbl]; omega
    · intro hh
      have habs : dbl x ∉ S ∧ p-dbl x ∉ S := by
        dsimp [dbl]
        by_cases hh : 2*x ≤ p-2*x
        · rw [min_eq_left hh]
          exact hnS
        · rw [min_eq_right (by omega : p-2*x ≤ 2*x)]
          have heq : p-(p-2*x) = 2*x := by omega
          rw [heq]
          exact ⟨hnS.2,hnS.1⟩
      rcases mem_union.mp hh with hl|hu
      · exact habs.1 (mem_filter.mp hl).1
      · obtain ⟨z,hz,hez⟩ := mem_image.mp hu
        have hzS := (mem_filter.mp hz).1
        have hzfit := fit z hzS
        apply habs.2
        have hez' : p-dbl x = z := by omega
        rwa [hez']
  have hinj : Set.InjOn dbl (↑(L ∩ U) : Set ℕ) := by
    intro x hx y hy he
    have hxI := mem_Icc.mp (hL (mem_inter.mp hx).1)
    have hyI := mem_Icc.mp (hL (mem_inter.mp hy).1)
    dsimp [dbl] at he
    omega
  have hd : (L ∩ U).card ≤ (I \ (L ∪ U)).card :=
    card_le_card_of_injOn dbl hdbl hinj
  have hc := card_union_add_card_inter L U
  rw [card_sdiff_of_subset (union_subset hL hU), hI] at hd
  have hUnion : (L ∪ U).card ≤ n := by
    rw [← hI]
    exact card_le_card (union_subset hL hU)
  omega

/-- The lower half is optimal among all canonical four-term rectifying masks. -/
theorem four_rectifying_card_le {p : ℕ} {S : Finset ℕ}
    (hp : Odd p) (fit : ∀ x ∈ S, x < p) (h : FourRectifying p S) :
    S.card ≤ p/2+1 := by
  classical
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm : ∀ x ∈ S, m ≤ x := fun x hx => min'_le _ x hx
    let T := S.image fun x => x-m
    have hc : T.card = S.card := by
      apply card_image_of_injOn
      intro x hx y hy he
      have hx' := hm x hx
      have hy' := hm y hy
      change x-m = y-m at he
      omega
    rw [← hc]
    apply four_rectifying_card_le_zero hp _ _ (fourRectifying_shift h hm)
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      have := fit y hy
      omega
    · exact mem_image.mpr ⟨m, min'_mem _ _, Nat.sub_self _⟩
  · simp [not_nonempty_iff_eq_empty.mp hne]

/-- The full lower half attains the bound. -/
theorem four_rectifying_lower_half {p : ℕ} (hp : Odd p) :
    FourRectifying p (Icc 0 (p/2)) := by
  have hp' : p ≠ 0 := by obtain ⟨u,hu⟩ := hp; omega
  let : NeZero p := ⟨hp'⟩
  intro a b c d ha hb hc hd he₁ he₂
  have ha' := (mem_Icc.mp ha).2
  have hb' := (mem_Icc.mp hb).2
  have hc' := (mem_Icc.mp hc).2
  have hd' := (mem_Icc.mp hd).2
  have exactEq {x y : ℕ} (hx : x < p) (hy : y < p)
      (he : (x : ZMod p) = (y : ZMod p)) : x = y := by
    simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using
      congrArg ZMod.val he
  obtain ⟨u,hu⟩ := hp
  constructor
  · apply exactEq (by omega) (by omega)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using he₁
  · apply exactEq (by omega) (by omega)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using he₂

end Erdos142Rectifying
