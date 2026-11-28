import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3

/-! Sampling an ordered progression-free set at regular ranks gives a
nondecreasing sequence of excess spans with no midpoints at equally spaced indices. -/

namespace Erdos142RankExcess

open Finset Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Excess of the span from rank zero to rank `j*s` over the baseline `j*m`. -/
def prefixExcess (x : ℕ → ℤ) (s : ℕ) (m : ℤ) (j : ℕ) : ℤ :=
  x (j*s) - x 0 - (j : ℤ)*m

/-- Excess of one consecutive spacing at ranks divisible by `s`. -/
def step (x : ℕ → ℤ) (s : ℕ) (m : ℤ) (j : ℕ) : ℤ :=
  x ((j+1)*s) - x (j*s) - m

theorem prefix_succ_sub (x : ℕ → ℤ) (s : ℕ) (m : ℤ) (j : ℕ) :
    prefixExcess x s m (j+1) - prefixExcess x s m j = step x s m j := by
  simp only [prefixExcess, step, Nat.cast_add, Nat.cast_one]
  ring

theorem step_nonneg {x : ℕ → ℤ} {s t : ℕ} {m : ℤ}
    (spacing : ∀ j < t, m ≤ x ((j+1)*s) - x (j*s)) :
    ∀ j < t, 0 ≤ step x s m j := by
  intro j hj
  unfold step
  exact sub_nonneg.mpr (spacing j hj)

/-- The baseline-subtracted prefix span is monotone on the sampled ranks. -/
theorem prefix_mono {x : ℕ → ℤ} {s t : ℕ} {m : ℤ}
    (spacing : ∀ j < t, m ≤ x ((j+1)*s) - x (j*s)) :
    MonotoneOn (prefixExcess x s m) (Set.Iic t) := by
  intro i _ j hj hij
  change j ≤ t at hj
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have hstep := step_nonneg spacing j (by omega)
    rw [← prefix_succ_sub] at hstep
    exact (ih (by omega)).trans (sub_nonneg.mp hstep)

/-- Subtracting a linear baseline does not create an index midpoint. -/
theorem prefix_no_midpoint {x : ℕ → ℤ} {s t : ℕ} {m : ℤ} (hs : 0 < s)
    (noMid : ∀ i j k : ℕ, i < j → j < k → k ≤ t*s →
      x i + x k ≠ 2*x j) :
    ∀ j d : ℕ, 0 < d → j+2*d ≤ t →
      prefixExcess x s m j + prefixExcess x s m (j+2*d) ≠ 2*prefixExcess x s m (j+d) := by
  intro j d hd hbound he
  have h₁ : j*s < (j+d)*s := Nat.mul_lt_mul_of_pos_right (by omega) hs
  have h₂ : (j+d)*s < (j+2*d)*s := Nat.mul_lt_mul_of_pos_right (by omega) hs
  apply noMid _ _ _ h₁ h₂ (Nat.mul_le_mul_right s hbound)
  simp only [prefixExcess, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at he
  linarith

theorem sum_step_prefix (x : ℕ → ℤ) (s : ℕ) (m : ℤ) (j d : ℕ) :
    (∑ i ∈ range d, step x s m (j+i)) =
      prefixExcess x s m (j+d) - prefixExcess x s m j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ih, ← prefix_succ_sub]
    simp only [Nat.add_assoc]
    ring

/-- Adjacent blocks with the same positive number of sampled gaps have
different total excesses. -/
theorem adjacent_blocks_different {x : ℕ → ℤ} {s t : ℕ} {m : ℤ} (hs : 0 < s)
    (noMid : ∀ i j k : ℕ, i < j → j < k → k ≤ t*s →
      x i + x k ≠ 2*x j)
    (j d : ℕ) (hd : 0 < d) (hbound : j+2*d ≤ t) :
    (∑ i ∈ range d, step x s m (j+i)) ≠
      ∑ i ∈ range d, step x s m (j+d+i) := by
  intro he
  rw [sum_step_prefix, sum_step_prefix, show j+d+d = j+2*d by omega] at he
  apply prefix_no_midpoint hs noMid j d hd hbound
  linarith

/-- A lower bound on the total excess adds directly to the baseline span. -/
theorem span_ge_of_excess {x : ℕ → ℤ} {s t : ℕ} {m E : ℤ}
    (hE : E ≤ ∑ i ∈ range t, step x s m i) :
    (t : ℤ)*m + E ≤ x (t*s) - x 0 := by
  rw [show (∑ i ∈ range t, step x s m i) =
    prefixExcess x s m t by simpa [prefixExcess] using sum_step_prefix x s m 0 t] at hE
  dsimp [prefixExcess] at hE
  linarith

/-- Three ordered distinct sites of an ordinary AP-free set cannot form an
integer midpoint, supplying the hypothesis of `prefix_no_midpoint`. -/
theorem ordered_no_midpoint {A : Set ℕ} (hfree : A.IsAPOfLengthFree 3)
    {x : ℕ → ℕ} {t i j k : ℕ}
    (hmono : StrictMonoOn x (Set.Iic t)) (hmem : ∀ l ≤ t, x l ∈ A)
    (hij : i < j) (hjk : j < k) (hk : k ≤ t) :
    (x i : ℤ) + x k ≠ 2 * (x j : ℤ) := by
  intro h
  have hm : x i + x k = 2 * x j := by exact_mod_cast h
  have hl : x i < x j := hmono (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) hij
  have hfree' := (apFree_iff (by decide : 1 < 3)).mp hfree
  refine hfree' ⟨x i, x j - x i, by omega, ?_⟩
  intro l hn
  interval_cases l
  · simpa using hmem i (by omega)
  · have he : x i + 1 * (x j - x i) = x j := by omega
    rw [he]
    exact hmem j (by omega)
  · have he : x i + 2 * (x j - x i) = x k := by omega
    rw [he]
    exact hmem k hk

/-- If the interval extremum at length `m` is at most `s`, then any
`s + 1` ordered sites of a three-term-progression-free set span at least
`m` in endpoint difference. -/
theorem inverse_span {A : Set ℕ} (hfree : A.IsAPOfLengthFree 3)
    {x : ℕ → ℕ} {i s m : ℕ}
    (hmono : StrictMonoOn x (Set.Iic (i+s)))
    (hmem : ∀ j ≤ i+s, x j ∈ A)
    (hcap : r 3 m ≤ s) :
    m ≤ x (i+s) - x i := by
  classical
  by_contra! hshort
  let pack (j : ℕ) := x (i+j) - x i + 1
  let B := (Finset.range (s+1)).image pack
  have low (j : ℕ) (hj : j ≤ s) : x i ≤ x (i+j) :=
    hmono.monotoneOn (by show i ≤ i+s; omega)
      (by show i+j ≤ i+s; omega) (by omega)
  have recover (j : ℕ) (hj : j ≤ s) : pack j + x i = x (i+j) + 1 := by
    have h := low j hj
    dsimp [pack]
    omega
  have hB : B ⊆ Icc 1 m := by
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hj' : j ≤ s := by have := mem_range.mp hj; omega
    have hu : x (i+j) ≤ x (i+s) := hmono.monotoneOn
      (by show i+j ≤ i+s; omega) (Set.mem_Iic.mpr le_rfl) (by omega)
    have he := recover j hj'
    have htop := low s le_rfl
    apply mem_Icc.mpr
    dsimp [pack] at *
    omega
  have hcard : B.card = s+1 := by
    have hinj : Set.InjOn pack ↑(range (s+1)) := by
      intro j hj l hl h
      have hj' : j ≤ s := by have := mem_range.mp hj; omega
      have hl' : l ≤ s := by have := mem_range.mp hl; omega
      have h' : x (i+j) = x (i+l) := by
        have h₁ := recover j hj'
        have h₂ := recover l hl'
        omega
      have he := hmono.injOn (by show i+j ≤ i+s; omega)
        (by show i+l ≤ i+s; omega) h'
      omega
    simp [B, card_image_of_injOn hinj]
  have hBfree : (B : Set ℕ).IsAPOfLengthFree 3 := by
    have hfree' := (apFree_iff (by decide : 1 < 3)).mp hfree
    apply (apFree_iff (by decide : 1 < 3)).mpr
    rintro ⟨a,d,hd,hterms⟩
    have ha : 1 ≤ a := (mem_Icc.mp (hB (by simpa using hterms 0 (by decide)))).1
    refine hfree' ⟨a-1+x i,d,hd,?_⟩
    intro j hj
    obtain ⟨l,hl,he⟩ := mem_image.mp (hterms j hj)
    have hl' : l ≤ s := by have := mem_range.mp hl; omega
    have hx := recover l hl'
    have he' : a - 1 + x i + j*d = x (i+l) := by omega
    rw [he']
    exact hmem (i+l) (by omega)
  have hr : B.card ≤ r 3 m := card_le_r hB hBfree
  omega

/-- A universal excess bound for monotone midpoint-free prefixes gives
an upper bound for the interval Roth number at the corresponding span. -/
theorem r_three_le_of_prefix_excess {m t E : ℕ} (hm : 1 ≤ m) (_ht : 1 ≤ t)
    (universal : ∀ y : ℕ → ℤ, y 0 = 0 → MonotoneOn y (Set.Iic t) →
      (∀ j d : ℕ, 0 < d → j + 2*d ≤ t →
        y j + y (j+2*d) ≠ 2*y (j+d)) → (E : ℤ) ≤ y t) :
    r 3 (t*m+E) ≤ t * r 3 m := by
  classical
  let s := r 3 m
  let n := t*m+E
  have hsingleton : (↑({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
    apply (apFree_iff (by decide : 1 < 3)).mpr
    rintro ⟨a,d,hd,hterms⟩
    have ha := hterms 0 (by decide)
    have hb := hterms 1 (by decide)
    simp at ha hb
    omega
  have hs : 0 < s := by
    have hsub : ({1} : Finset ℕ) ⊆ Icc 1 m := by simpa
    have h := card_le_r hsub hsingleton
    have h' : 1 ≤ s := by simpa [s] using h
    omega
  change r 3 n ≤ t*s
  obtain ⟨A,hA,hAfree,hcard⟩ := exists_maximizer (by decide : 1 < 3) n
  by_contra! hlarge
  have htcard : t*s < A.card := by omega
  let x (i : ℕ) : ℕ := if h : i < A.card then
    A.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have hx (i : ℕ) (hi : i ≤ t*s) : x i ∈ A := by
    dsimp [x]
    rw [dif_pos (hi.trans_lt htcard)]
    exact A.orderEmbOfFin_mem rfl _
  have hmono : StrictMonoOn x (Set.Iic (t*s)) := by
    intro i hi j hj hij
    dsimp [x]
    rw [dif_pos ((Set.mem_Iic.mp hi).trans_lt htcard),
      dif_pos ((Set.mem_Iic.mp hj).trans_lt htcard)]
    exact (A.orderEmbOfFin rfl).strictMono (show (⟨i, _⟩ : Fin A.card) < ⟨j, _⟩ from hij)
  let z (i : ℕ) : ℤ := x i
  have spacing (j : ℕ) (hj : j < t) :
      (m : ℤ) ≤ z ((j+1)*s) - z (j*s) := by
    have hidx : j*s+s ≤ t*s := by
      calc
        _ = (j+1)*s := by simp [Nat.add_mul]
        _ ≤ _ := Nat.mul_le_mul_right s (by omega)
    have hsmall : StrictMonoOn x (Set.Iic (j*s+s)) :=
      hmono.mono (fun i hi => (Set.mem_Iic.mp hi).trans hidx)
    have hspan := inverse_span hAfree hsmall (fun i hi => hx i (hi.trans hidx)) (show r 3 m ≤ s by rfl)
    have hn : m + x (j*s) ≤ x (j*s+s) := by omega
    have hz : (m : ℤ) + z (j*s) ≤ z (j*s+s) := by
      dsimp [z]
      exact_mod_cast hn
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have noMid (i j k : ℕ) (hij : i < j) (hjk : j < k) (hk : k ≤ t*s) :
      z i + z k ≠ 2*z j := ordered_no_midpoint hAfree hmono hx hij hjk hk
  let y := prefixExcess z s m
  have he := universal y (by simp [y,prefixExcess]) (prefix_mono spacing)
    (prefix_no_midpoint hs noMid)
  have hlo : 1 ≤ x 0 := (mem_Icc.mp (hA (hx 0 (by omega)))).1
  have hhi : x (t*s) ≤ t*m+E := (mem_Icc.mp (hA (hx (t*s) le_rfl))).2
  change (E : ℤ) ≤ (x (t*s) : ℤ) - (x 0 : ℤ) - (t : ℤ)*(m : ℤ) at he
  have hhi' : (x (t*s) : ℤ) ≤ (t : ℤ)*(m : ℤ)+(E : ℤ) := by exact_mod_cast hhi
  omega

/-- Two sampled steps cannot both have zero excess. -/
theorem r_three_two_mul_add_one_le (m : ℕ) (hm : 1 ≤ m) :
    r 3 (2*m+1) ≤ 2 * r 3 m := by
  apply r_three_le_of_prefix_excess hm (by decide : 1 ≤ 2)
  intro y hz hmono hmid
  have h₁ : y 0 ≤ y 1 := hmono (by decide) (by decide) (by decide)
  have h₂ : y 1 ≤ y 2 := hmono (by decide) (by decide) (by decide)
  have he : y 0 + y 2 ≠ 2*y 1 := by simpa using hmid 0 1 (by decide) (by decide)
  omega

end Erdos142RankExcess

#print axioms Erdos142RankExcess.prefix_mono
#print axioms Erdos142RankExcess.adjacent_blocks_different
#print axioms Erdos142RankExcess.span_ge_of_excess
#print axioms Erdos142RankExcess.ordered_no_midpoint
#print axioms Erdos142RankExcess.inverse_span

#print axioms Erdos142RankExcess.r_three_le_of_prefix_excess
#print axioms Erdos142RankExcess.r_three_two_mul_add_one_le
