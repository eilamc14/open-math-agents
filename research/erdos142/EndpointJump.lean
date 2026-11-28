import RankExcess

/-! Endpoint constraints for an AP-free set spanning two sampled rank gaps. -/

namespace Erdos142EndpointJump

open Finset OMA.R_Erdos142_erdos_142_variants_lower_R3

private theorem midpoint_ne {A : Set ℕ} (hfree : A.IsAPOfLengthFree 3)
    {a b c : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a < b) :
    a + c ≠ 2*b := by
  intro he
  apply (apFree_iff (by decide : 1 < 3)).mp hfree
  refine ⟨a,b-a,by omega,?_⟩
  intro i hi
  interval_cases i
  · simpa using ha
  · have h : a + 1*(b-a) = b := by omega
    rwa [h]
  · have h : a + 2*(b-a) = c := by omega
    rwa [h]

/-- The middle-ranked point is determined by which parity contains both
endpoints of its length-(2m) span. The two cases are exchanged by reflection. -/
theorem center_orientation {A : Set ℕ} (hfree : A.IsAPOfLengthFree 3)
    {x : ℕ → ℕ} {m s : ℕ} (hm : 2 ≤ m)
    (hmem : ∀ i ≤ 2*s, x i ∈ A) (upper : x (2*s) ≤ 2*m+1)
    (leftSpan : m ≤ x s - x 0) (rightSpan : m ≤ x (2*s) - x s)
    (endpoints : (0 ∈ A ∧ 2*m ∈ A) ∨ (1 ∈ A ∧ 2*m+1 ∈ A)) :
    (x s = m ∧ 1 ∈ A ∧ 2*m+1 ∈ A) ∨
      (x s = m+1 ∧ 0 ∈ A ∧ 2*m ∈ A) := by
  have hxs := hmem s (by omega)
  rcases endpoints with ⟨hzero, heven⟩ | ⟨hone, hodd⟩
  · have hne : x s ≠ m := by
      intro he
      exact midpoint_ne hfree hzero (he ▸ hxs) heven (by omega) (by omega)
    exact Or.inr ⟨by omega,hzero,heven⟩
  · have hne : x s ≠ m+1 := by
      intro he
      exact midpoint_ne hfree hone (he ▸ hxs) hodd (by omega) (by omega)
    exact Or.inl ⟨by omega,hone,hodd⟩

/-- In the orientation with middle rank equal to `m`, the points `2m-1`
and `2m` are absent. Exactly `s` sampled ranks ending one before the
maximum give `s` distinct sites in `[m,2m-2]`. -/
theorem oriented_endpoint_exclusion {A : Set ℕ} (hfree : A.IsAPOfLengthFree 3)
    {x : ℕ → ℕ} {m s : ℕ} (hm : 2 ≤ m) (hs : 0 < s)
    (hmono : StrictMonoOn x (Set.Iic (2*s)))
    (hmem : ∀ i ≤ 2*s, x i ∈ A) (upper : x (2*s) ≤ 2*m+1)
    (leftSpan : m ≤ x s - x 0) (rightSpan : m ≤ x (2*s) - x s)
    (hcenter : x s = m) (hone : 1 ∈ A) :
    2*m-1 ∉ A ∧ 2*m ∉ A ∧ x (2*s-1) ≤ 2*m-2 ∧
      ∃ B : Finset ℕ, B.card = s ∧ B ⊆ Icc m (2*m-2) ∧ (↑B : Set ℕ) ⊆ A := by
  have hx0 : x 0 = 0 := by omega
  have hzero : 0 ∈ A := hx0 ▸ hmem 0 (by omega)
  have hmA : m ∈ A := hcenter ▸ hmem s (by omega)
  have hn₁ : 2*m-1 ∉ A := by
    intro hx
    exact midpoint_ne hfree hone hmA hx (by omega) (by omega)
  have hn₂ : 2*m ∉ A := by
    intro hx
    exact midpoint_ne hfree hzero hmA hx (by omega) (by omega)
  have hlast : x (2*s) = 2*m+1 := by
    have hmem' := hmem (2*s) le_rfl
    by_contra h
    have he : x (2*s) = 2*m := by omega
    exact hn₂ (he ▸ hmem')
  have hprev : x (2*s-1) ≤ 2*m-2 := by
    have hxlt := hmono (Set.mem_Iic.mpr (by omega : 2*s-1 ≤ 2*s))
      (Set.mem_Iic.mpr le_rfl) (by omega : 2*s-1 < 2*s)
    have hmem' := hmem (2*s-1) (by omega)
    by_contra! h
    obtain he | he : x (2*s-1) = 2*m-1 ∨ x (2*s-1) = 2*m := by omega
    · exact hn₁ (he ▸ hmem')
    · exact hn₂ (he ▸ hmem')
  refine ⟨hn₁,hn₂,hprev,?_⟩
  let B := (range s).image (fun i => x (s+i))
  refine ⟨B,?_,?_,?_⟩
  · have hinj : Set.InjOn (fun i => x (s+i)) ↑(range s) := by
      intro i hi j hj he
      have hi' := mem_range.mp hi
      have hj' := mem_range.mp hj
      have h := hmono.injOn (Set.mem_Iic.mpr (by omega : s+i ≤ 2*s))
        (Set.mem_Iic.mpr (by omega : s+j ≤ 2*s)) he
      omega
    simp [B,card_image_of_injOn hinj]
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hi' := mem_range.mp hi
    have hlo := hmono.monotoneOn (Set.mem_Iic.mpr (by omega : s ≤ 2*s))
      (Set.mem_Iic.mpr (by omega : s+i ≤ 2*s)) (by omega : s ≤ s+i)
    have hhi := hmono.monotoneOn (Set.mem_Iic.mpr (by omega : s+i ≤ 2*s))
      (Set.mem_Iic.mpr (by omega : 2*s-1 ≤ 2*s)) (by omega : s+i ≤ 2*s-1)
    exact mem_Icc.mpr ⟨by simpa [hcenter] using hlo,hhi.trans hprev⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hi' := mem_range.mp hi
    exact hmem (s+i) (by omega)

private theorem affine_free {A B : Set ℕ} (hA : A.IsAPOfLengthFree 3)
    {a d : ℕ} (hd : 0 < d) (hmap : ∀ x ∈ B, a+d*x ∈ A) :
    B.IsAPOfLengthFree 3 := by
  apply (apFree_iff (by decide : 1 < 3)).mpr
  rintro ⟨b,e,he,ht⟩
  apply (apFree_iff (by decide : 1 < 3)).mp hA
  refine ⟨a+d*b, d*e, Nat.mul_pos hd he, ?_⟩
  intro i hi
  have h := hmap _ (ht i hi)
  convert h using 1
  ring

private theorem card_le_of_short_interval {B : Finset ℕ} (hf : (B : Set ℕ).IsAPOfLengthFree 3)
    {a M : ℕ} (bounds : ∀ b ∈ B, a ≤ b ∧ b < a+M) :
    B.card ≤ Erdos142.r 3 M := by
  let C := B.image (fun b => b-a+1)
  have cover : C ⊆ Icc 1 M := by
    intro c hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    obtain ⟨h₁,h₂⟩ := bounds b hb
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hcard : C.card = B.card := by
    apply card_image_of_injOn
    intro b hb c hc he
    have h₁ := (bounds b hb).1
    have h₂ := (bounds c hc).1
    change b-a+1 = c-a+1 at he
    omega
  have hfC : (C : Set ℕ).IsAPOfLengthFree 3 := by
    apply (apFree_iff (by decide : 1 < 3)).mpr
    rintro ⟨b,d,hd,hh⟩
    apply (apFree_iff (by decide : 1 < 3)).mp hf
    have hb : 1 ≤ b := (mem_Icc.mp (cover (by simpa using hh 0 (by decide)))).1
    refine ⟨b-1+a,d,hd,?_⟩
    intro j hj
    obtain ⟨c,hc,he⟩ := mem_image.mp (hh j hj)
    have hlo := (bounds c hc).1
    have he' : b-1+a+j*d=c := by omega
    rwa [he']
  rw [← hcard]
  exact card_le_r cover hfC

private theorem reflect_free {A : Set ℕ} (hA : A.IsAPOfLengthFree 3) (B : ℕ) :
    ({a : ℕ | a ≤ B ∧ B-a ∈ A} : Set ℕ).IsAPOfLengthFree 3 := by
  apply (apFree_iff (by decide : 1 < 3)).mpr
  rintro ⟨a,d,hd,ht⟩
  apply (apFree_iff (by decide : 1 < 3)).mp hA
  have ht₂ := ht 2 (by decide)
  change a+2*d ≤ B ∧ B-(a+2*d) ∈ A at ht₂
  refine ⟨B-(a+2*d),d,hd,?_⟩
  intro j hj
  have h := ht (2-j) (by omega)
  change a+(2-j)*d ≤ B ∧ B-(a+(2-j)*d) ∈ A at h
  have hmul : (2-j)*d+j*d=2*d := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have he : B-(a+2*d)+j*d = B-(a+(2-j)*d) := by omega
  rw [he]
  exact h.2

private theorem oriented_plateau {A : Set ℕ} (hA : A.IsAPOfLengthFree 3)
    {x : ℕ → ℕ} {m s : ℕ} (hm : 2 ≤ m) (hs : 0 < s)
    (hmono : StrictMonoOn x (Set.Iic (2*s))) (hmem : ∀ i ≤ 2*s, x i ∈ A)
    (hupper : x (2*s) ≤ 2*m+1)
    (hL : m ≤ x s-x 0) (hR : m ≤ x (2*s)-x s)
    (hcenter : x s=m) (hone : 1 ∈ A) :
    s ≤ Erdos142.r 3 (m-1) := by
  obtain ⟨_,_,_,B,hcard,hB,hBA⟩ :=
    oriented_endpoint_exclusion hA hm hs hmono hmem hupper hL hR hcenter hone
  have hfree : (B : Set ℕ).IsAPOfLengthFree 3 := by
    apply affine_free hA (a := 0) (d := 1) (by decide)
    intro b hb
    simpa using hBA hb
  rw [← hcard]
  apply card_le_of_short_interval hfree (a := m)
  intro b hb
  obtain ⟨hl,hr⟩ := mem_Icc.mp (hB hb)
  omega

/-- A large parity fiber forces one of the two endpoint pairs. -/
private theorem parity_endpoints {S : Finset ℕ} (hf : (S : Set ℕ).IsAPOfLengthFree 3)
    {m : ℕ} (upper : ∀ a ∈ S, a ≤ 2*m+1)
    (hcard : 2 * Erdos142.r 3 m < S.card) :
    (0 ∈ S ∧ 2*m ∈ S) ∨ (1 ∈ S ∧ 2*m+1 ∈ S) := by
  classical
  let P (e : ℕ) := S.filter fun a => a%2=e
  have hpart : (P 0).card+(P 1).card=S.card := by
    have hfilters : P 1 = S.filter (fun a => ¬ a%2=0) := by
      ext a
      simp only [P,mem_filter]
      have hmod : a%2 < 2 := Nat.mod_lt _ (by decide)
      constructor
      · rintro ⟨ha, h₁⟩
        exact ⟨ha, by omega⟩
      · rintro ⟨ha, h₀⟩
        exact ⟨ha, by omega⟩
    rw [hfilters]
    exact Finset.card_filter_add_card_filter_not (s := S) (fun a => a%2=0)
  have fiber (e : ℕ) (he : e < 2) (hl : Erdos142.r 3 m < (P e).card) :
      e ∈ S ∧ 2*m+e ∈ S := by
    let B := (P e).image (fun a => a/2)
    have packed (a : ℕ) (ha : a ∈ P e) : a = e+2*(a/2) := by
      have hm := (mem_filter.mp ha).2
      have hd := Nat.mod_add_div a 2
      omega
    have back (b : ℕ) (hb : b ∈ B) : e+2*b ∈ S := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      rw [← packed a ha]
      exact (mem_filter.mp ha).1
    have hBcard : B.card = (P e).card := by
      apply card_image_of_injOn
      intro a ha b hb he'
      change a/2=b/2 at he'
      have h₁ := packed a ha
      have h₂ := packed b hb
      omega
    have hBfree : (B : Set ℕ).IsAPOfLengthFree 3 := affine_free hf (by decide : 0 < 2) back
    have hBupper (b : ℕ) (hb : b ∈ B) : b ≤ m := by
      have h := upper _ (back b hb)
      omega
    have bot : e ∈ S := by
      by_contra hn
      have hcap : B.card ≤ Erdos142.r 3 m := by
        apply card_le_of_short_interval hBfree (a := 1)
        intro b hb
        have hh := hBupper b hb
        have hpos : b ≠ 0 := by
          intro hz
          subst b
          exact hn (by simpa using back 0 hb)
        omega
      omega
    have top : 2*m+e ∈ S := by
      by_contra hn
      have hcap : B.card ≤ Erdos142.r 3 m := by
        apply card_le_of_short_interval hBfree (a := 0)
        intro b hb
        have hh := hBupper b hb
        have hne : b ≠ m := by
          intro heq
          subst b
          exact hn (by simpa [add_comm] using back m hb)
        omega
      omega
    exact ⟨bot,top⟩
  by_cases h₀ : Erdos142.r 3 m < (P 0).card
  · exact Or.inl (by simpa using fiber 0 (by decide) h₀)
  · have h₁ : Erdos142.r 3 m < (P 1).card := by omega
    exact Or.inr (fiber 1 (by decide) h₁)

/-- If the upper endpoint two-block estimate fails, the shorter length
`m-1` is a plateau and the next length `m+1` is a jump. -/
theorem endpoint_jump {m : ℕ} (hm : 2 ≤ m)
    (hlarge : 2 * Erdos142.r 3 m < Erdos142.r 3 (2*m+2)) :
    Erdos142.r 3 (m-1) = Erdos142.r 3 m ∧
      Erdos142.r 3 (m+1) = Erdos142.r 3 m+1 := by
  classical
  let s := Erdos142.r 3 m
  let N := 2*m+1
  have hk : 1 < (3 : ℕ) := by decide
  have hs : 0 < s := by
    by_contra! h
    have hmono := r_mono hk (show 1 ≤ m by omega)
    have hpos : 1 ≤ Erdos142.r 3 1 := by
      have hf : (↑({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
        apply (apFree_iff hk).mpr
        rintro ⟨a,d,hd,ht⟩
        have h₀ := ht 0 (by decide)
        have h₁ := ht 1 (by decide)
        simp at h₀ h₁
        omega
      simpa using card_le_r (show ({1} : Finset ℕ) ⊆ Icc 1 1 by decide) hf
    change s ≤ 0 at h
    change Erdos142.r 3 1 ≤ s at hmono
    omega
  obtain ⟨A,hA,hAf,hcard⟩ := exists_maximizer hk (2*m+2)
  let S := A.image (fun a => a-1)
  have hSback (x : ℕ) : x ∈ S ↔ x+1 ∈ A := by
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      have h := (mem_Icc.mp (hA ha)).1
      rwa [Nat.sub_add_cancel h]
    · intro hx
      exact mem_image.mpr ⟨x+1,hx,by omega⟩
  have hSf : (S : Set ℕ).IsAPOfLengthFree 3 := by
    apply affine_free hAf (a := 1) (d := 1) (by decide)
    intro x hx
    simpa [add_comm] using (hSback x).mp hx
  have hScard : S.card = A.card := by
    apply card_image_of_injOn
    intro a ha b hb he
    have h₁ := (mem_Icc.mp (hA ha)).1
    have h₂ := (mem_Icc.mp (hA hb)).1
    change a-1=b-1 at he
    omega
  have hSupper (x : ℕ) (hx : x ∈ S) : x ≤ N := by
    have h := (mem_Icc.mp (hA ((hSback x).mp hx))).2
    dsimp [N]
    omega
  have hsize : 2*s < S.card := by dsimp [s]; omega
  have endpoints := parity_endpoints hSf (fun x hx => hSupper x hx) hsize
  let x (i : ℕ) : ℕ := if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have hx (i : ℕ) (hi : i ≤ 2*s) : x i ∈ S := by
    dsimp [x]
    rw [dif_pos (hi.trans_lt hsize)]
    exact S.orderEmbOfFin_mem rfl _
  have hmono : StrictMonoOn x (Set.Iic (2*s)) := by
    intro i hi j hj hij
    dsimp [x]
    rw [dif_pos ((Set.mem_Iic.mp hi).trans_lt hsize),
      dif_pos ((Set.mem_Iic.mp hj).trans_lt hsize)]
    exact (S.orderEmbOfFin rfl).strictMono (show (⟨i,_⟩ : Fin S.card) < ⟨j,_⟩ from hij)
  have hL : m ≤ x s-x 0 := by
    have hh : StrictMonoOn x (Set.Iic (0+s)) :=
      hmono.mono (fun i hi => Set.mem_Iic.mpr (by have := Set.mem_Iic.mp hi; omega))
    simpa using Erdos142RankExcess.inverse_span hSf hh
      (fun i hi => hx i (by omega)) (show Erdos142.r 3 m ≤ s by rfl)
  have hR : m ≤ x (2*s)-x s := by
    have hh : StrictMonoOn x (Set.Iic (s+s)) := by
      rwa [← two_mul]
    have hh' := Erdos142RankExcess.inverse_span hSf hh
      (fun i hi => hx i (by omega)) (show Erdos142.r 3 m ≤ s by rfl)
    simpa [← two_mul] using hh'
  have hup := hSupper _ (hx (2*s) le_rfl)
  have hplateau : s ≤ Erdos142.r 3 (m-1) := by
    rcases center_orientation hSf hm hx hup hL hR endpoints with
      ⟨hmid,hone,_⟩ | ⟨hmid,hzero,heven⟩
    · exact oriented_plateau hSf hm hs hmono hx hup hL hR hmid hone
    · let T : Set ℕ := {a | a ≤ N ∧ N-a ∈ (S : Set ℕ)}
      let y (i : ℕ) := N-x (2*s-i)
      have hy (i : ℕ) (hi : i ≤ 2*s) : y i ∈ T := by
        have hmem := hx (2*s-i) (by omega)
        have hu := hSupper _ hmem
        change N-x (2*s-i) ≤ N ∧ N-(N-x (2*s-i)) ∈ S
        have he : N-(N-x (2*s-i))=x (2*s-i) := by omega
        rw [he]
        exact ⟨by omega,hmem⟩
      have hymono : StrictMonoOn y (Set.Iic (2*s)) := by
        intro i hi j hj hij
        have hi' := Set.mem_Iic.mp hi
        have hj' := Set.mem_Iic.mp hj
        have h := hmono (Set.mem_Iic.mpr (by omega : 2*s-j ≤ 2*s))
          (Set.mem_Iic.mpr (by omega : 2*s-i ≤ 2*s)) (by omega : 2*s-j < 2*s-i)
        have hu := hSupper _ (hx (2*s-i) (by omega))
        dsimp [y]
        omega
      have hswap : 2*s-s=s := by omega
      have hys : y s=m := by dsimp [y,N]; rw [hswap,hmid]; omega
      have hyL : m ≤ y s-y 0 := by
        dsimp [y]
        rw [hswap]
        have hsupper := hSupper _ (hx s (by omega))
        omega
      have hyR : m ≤ y (2*s)-y s := by
        dsimp [y]
        rw [hswap,Nat.sub_self]
        have hsupper := hSupper _ (hx s (by omega))
        omega
      have hTone : 1 ∈ T := by
        change 1 ≤ N ∧ N-1 ∈ S
        have he : N-1=2*m := by simp [N]
        exact ⟨by dsimp [N]; omega, he.symm ▸ heven⟩
      exact oriented_plateau (reflect_free hSf N) hm hs hymono hy
        (by dsimp [y,N]; omega) hyL hyR hys hTone
  have hcomparison := r_mono hk (show m-1 ≤ m by omega)
  have hone : Erdos142.r 3 1 ≤ 1 := by
    obtain ⟨B,hB,_,hcardB⟩ := exists_maximizer hk 1
    rw [hcardB]
    simpa using card_le_card hB
  have hjumpU := r_add_le hk m 1
  have hjumpL := r_add_le hk (m+1) (m+1)
  have he : (m+1)+(m+1)=2*m+2 := by omega
  rw [he] at hjumpL
  change Erdos142.r 3 (m-1) ≤ s at hcomparison
  change Erdos142.r 3 (m+1) ≤ s + Erdos142.r 3 1 at hjumpU
  change 2*s < Erdos142.r 3 (2*m+2) at hlarge
  change Erdos142.r 3 (m-1)=s ∧ Erdos142.r 3 (m+1)=s+1
  omega

end Erdos142EndpointJump

#print axioms Erdos142EndpointJump.center_orientation
#print axioms Erdos142EndpointJump.oriented_endpoint_exclusion

#print axioms Erdos142EndpointJump.endpoint_jump
