import Mathlib

/-!
# The maximum and multiplicities of arithmetic-progression incidence counts

Ahmed, Dybizbański and Snevily, *Unique sequences containing no k-term
arithmetic progressions*, EJC 20(4), P29 (2013), Section 2.
https://doi.org/10.37236/3007

The interval is indexed from 0 to N, inclusive. An occurrence through x in
position i of a (K+1)-term progression is determined by its positive step d.
It is legal precisely when i*d ≤ x and (K-i)*d ≤ N-x.

## Maximum incidence (Conjecture 1)

Let L be a positive multiple of 1,…,K. For position i write t = max(i,K-i)
and sum L/t over all positions to obtain G. If the interval span increases
from N to N+2L and x is shifted to x+L, the room for each positive side
increases by L divided by its number of steps. The count therefore gains
at least L/t at each position. In particular M(N+2L) ≥ M(N)+G.

For the reverse estimate, consider x and its reflection N-x. At a fixed
position i the longer side has t steps. The bounds obtained from this side
at the two reflected points sum to at most N/t. Since reflection preserves
the total incidence, summing gives 2L·M(N) ≤ N·G. The nonnegative integer
N·G−2L·M(N) decreases weakly on each residue class modulo 2L. It eventually
stabilizes on all the finitely many residue classes, giving equality in the
translation bound. For lengths 5 and 7 this recovers shifts 24 and 120 with
gains 20 and 94 respectively.

## Equal-incidence points (Conjecture 2)

Set K=2s with s≥1. On the left half the middle position contributes ⌊x/s⌋.
Pair each other position a<s with b=2s-a. The contribution is the minimum
of a nondecreasing quantity and ⌊x/b⌋+⌊(N-x)/b⌋. The latter is either
⌊N/b⌋ or one less, so the contribution of a pair can drop by at most one
between any two left-half points in increasing order. If x≤y have the
same count, then ⌊y/s⌋ ≤ ⌊x/s⌋+s. Taking x to be the least point of a given
level confines it to s(s+1) integers on this half. Reflection bounds the
full level by 2s(s+1) = (k²−1)/2 for k=2s+1. The degenerate k=1, in which
every point is its own singleton progression, has no uniform bound.

-/

namespace APIncidence
open Finset

/-- Largest possible step for one side. A side with zero steps imposes
no restriction beyond the universal bound N for nonconstant progressions. -/
def cap (N sides room : ℕ) : ℕ := if sides = 0 then N else room / sides

def slot (N a b x : ℕ) : ℕ := min (cap N a x) (cap N b (N-x))

/-- Count by the position of x. The interval has N+1 points and the progression K+1 terms. -/
def count (K N x : ℕ) : ℕ := ∑ i ∈ range (K+1), slot N i (K-i) x

/-- Direct enumeration by the position of x and its positive common difference. -/
theorem count_steps (K N x : ℕ) (hx : x ≤ N) :
    count K N x = ∑ i ∈ range (K+1),
      ((Icc 1 N).filter fun d => i*d ≤ x ∧ (K-i)*d ≤ N-x).card := by
  unfold count
  apply sum_congr rfl
  intro i hi
  have capacity (a r d : ℕ) (hr : r ≤ N) :
      d ≤ cap N a r ↔ d ≤ N ∧ a*d ≤ r := by
    by_cases ha : a = 0
    · simp [cap, ha]
    · simp only [cap, if_neg ha, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ha)]
      rw [Nat.mul_comm d a]
      exact ⟨fun h => ⟨(by nlinarith [show 1 ≤ a by omega]), h⟩, And.right⟩
  have eq : (Icc 1 N).filter (fun d => i*d ≤ x ∧ (K-i)*d ≤ N-x) =
      Icc 1 (slot N i (K-i) x) := by
    ext d
    simp only [mem_filter, mem_Icc, slot, le_min_iff, capacity _ x _ hx,
      capacity _ (N-x) _ (Nat.sub_le ..)]
    tauto
  simp [eq, Nat.card_Icc]

private lemma slot_reflect {N x : ℕ} (hx : x ≤ N) (a b : ℕ) :
    slot N a b (N-x) = slot N b a x := by
  simp [slot, Nat.sub_sub_self hx, min_comm]

theorem count_reflect {N x : ℕ} (hx : x ≤ N) (K : ℕ) :
    count K N (N-x) = count K N x := by
  unfold count
  simp_rw [slot_reflect hx]
  rw [← sum_range_reflect (fun i => slot N (K-i) i x) (K+1)]
  apply sum_congr rfl
  intro i hi
  simp only [mem_range] at hi
  congr 2
  omega

private lemma right_slot {N a b x : ℕ} (hab : a ≤ b) (hb : 0 < b) (hx : 2*x ≤ N) :
    slot N b a x = x/b := by
  simp only [slot, cap, if_neg (Nat.ne_of_gt hb)]
  apply min_eq_left
  split_ifs with ha
  · exact (Nat.div_le_self ..).trans (by omega)
  · exact (Nat.div_le_div_left hab (Nat.pos_of_ne_zero ha)).trans
      (Nat.div_le_div_right (show x ≤ N-x by omega))

private def pair (N a b x : ℕ) : ℕ := slot N a b x + slot N b a x

private lemma pair_formula {N a b x : ℕ} (hab : a ≤ b) (hb : 0 < b) (hx : 2*x ≤ N) :
    pair N a b x = min (cap N a x + x/b) ((N-x)/b + x/b) := by
  rw [pair, right_slot hab hb hx, slot, min_add_add_right]
  simp [cap, Nat.ne_of_gt hb]

/-- Each opposite pair of positions can lose at most one as x moves toward the center. -/
private lemma pair_drop {N a b x y : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (hxy : x ≤ y) (hy : 2*y ≤ N) : pair N a b x ≤ pair N a b y + 1 := by
  rw [pair_formula hab hb (by omega), pair_formula hab hb hy]
  have inc : cap N a x ≤ cap N a y := by
    unfold cap
    split_ifs <;> simp_all [Nat.div_le_div_right hxy]
  have lo : (N-x)/b + x/b ≤ (N-x+x)/b := Nat.div_add_div_le_add_div
  have hi := Nat.add_div_le_div_add_div_add_one (N-y) y b
  rw [Nat.sub_add_cancel (by omega)] at lo hi
  have hd : x/b ≤ y/b := Nat.div_le_div_right hxy
  omega

private lemma odd_split (s N x : ℕ) :
    count (2*s) N x = slot N s s x + ∑ i ∈ range s, pair N i (2*s-i) x := by
  let f (i : ℕ) := slot N i (2*s-i) x
  change ∑ i ∈ range (2*s+1), f i = _
  rw [show 2*s+1 = s+1+s by omega, sum_range_add, sum_range_succ,
    ← sum_range_reflect (fun i => f (s+1+i)) s]
  simp only [pair, sum_add_distrib]
  have reverse : ∀ i ∈ range s, f (s+1+(s-1-i)) = slot N (2*s-i) i x := by
    intro i hi
    simp only [mem_range] at hi
    unfold f
    congr 1 <;> omega
  rw [sum_congr rfl reverse]
  have middle : f s = slot N s s x := by simp [f, two_mul]
  rw [middle]
  dsimp [f]
  omega

private lemma quotient_of_le {s N x y : ℕ} (hs : 0 < s) (hxy : x ≤ y)
    (hy : 2*y ≤ N) (eq : count (2*s) N y ≤ count (2*s) N x) :
    y/s ≤ x/s+s := by
  rw [odd_split, odd_split, right_slot (x:=x) (le_refl s) hs (by omega),
    right_slot (le_refl s) hs hy] at eq
  have sum_bound := Finset.sum_le_sum (s := range s) (f := fun i => pair N i (2*s-i) x)
    (g := fun i => pair N i (2*s-i) y + 1) (fun i hi => by
      have : i < s := mem_range.mp hi
      exact pair_drop (by omega) (by omega) hxy hy)
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at sum_bound
  omega


private lemma quotient_span {s N x y : ℕ} (hs : 0 < s) (hxy : x ≤ y)
    (hy : 2*y ≤ N) (eq : count (2*s) N x = count (2*s) N y) :
    y/s ≤ x/s+s := quotient_of_le hs hxy hy eq.ge

/-- Every level of the incidence count in the left half occupies at most s(s+1) points. -/
private lemma half_card (s N v : ℕ) (hs : 0 < s) :
    ((range (N/2+1)).filter fun x => count (2*s) N x = v).card ≤ s*(s+1) := by
  let H := (range (N/2+1)).filter fun x => count (2*s) N x = v
  change H.card ≤ _
  by_cases hn : H.Nonempty
  · let a := H.min' hn
    have ha := mem_filter.mp (H.min'_mem hn)
    have sub : H ⊆ Ico ((a/s)*s) ((a/s+s+1)*s) := by
      intro y hy
      have hy' := mem_filter.mp hy
      have hay : a ≤ y := H.min'_le y hy
      have hcent : 2*y ≤ N := by have := mem_range.mp hy'.1; omega
      have span := quotient_span hs hay hcent (ha.2.trans hy'.2.symm)
      apply mem_Ico.mpr
      constructor
      · exact (Nat.div_mul_le_self a s).trans hay
      · apply (Nat.div_lt_iff_lt_mul hs).mp
        omega
    have bound := card_le_card sub
    rw [Nat.card_Ico] at bound
    have len : (a/s+s+1)*s - a/s*s = s*(s+1) := by
      rw [show (a/s+s+1)*s = a/s*s+s*(s+1) by ring]
      omega
    simpa [len] using bound
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem mirror_card (K N v B : ℕ)
    (hh : ((range (N/2+1)).filter fun x => count K N x = v).card ≤ B) :
    ((range (N+1)).filter fun x => count K N x = v).card ≤ 2*B := by
  let H := (range (N/2+1)).filter fun x => count K N x = v
  have sub : ((range (N+1)).filter fun x => count K N x = v) ⊆
      H ∪ H.image (N-·) := by
    intro x hx
    obtain ⟨hx, eq⟩ := mem_filter.mp hx
    have hxn : x ≤ N := by simpa using hx
    by_cases left : x ≤ N/2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), eq⟩)
    · apply mem_union_right
      apply mem_image.mpr
      refine ⟨N-x, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
      exact (count_reflect hxn _).trans eq
  have h := (card_le_card sub).trans (card_union_le ..)
  have hi : (H.image (N-·)).card ≤ H.card := card_image_le
  change H.card ≤ B at hh
  omega


/-- Ahmed–Dybizbański–Snevily Conjecture 2, for nondegenerate odd lengths
k = 2s+1 ≥ 3. Every incidence fiber has size at most (k²−1)/2. -/
theorem odd_fiber_bound (s N v : ℕ) (hs : 0 < s) :
    ((range (N+1)).filter fun x => count (2*s) N x = v).card ≤ 2*s*(s+1) := by
  simpa [Nat.mul_assoc] using mirror_card (2*s) N v (s*(s+1)) (half_card s N v hs)

/-- The maximum point-incidence in the interval from 0 to N. -/
def maximum (K N : ℕ) : ℕ := (range (N+1)).sup (count K N)

/-- The gain on a translation by 2L, where the step L is divisible by 1,…,K. -/
def gain (K L : ℕ) : ℕ := ∑ i ∈ range (K+1), L / max i (K-i)

private lemma maximum_attained (K N : ℕ) :
    ∃ x ≤ N, count K N x = maximum K N := by
  obtain ⟨x, hx, hmax⟩ := (range (N+1)).exists_max_image (count K N)
    ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
  refine ⟨x, by simpa using hx, le_antisymm (le_sup hx) ?_⟩
  exact Finset.sup_le hmax

/-- Adding L units of room on each side permits at least L/max(a,b) new
steps for a position with a steps to its left and b to its right. -/
private lemma slot_translate {N x a b L : ℕ} (hx : x ≤ N) (ht : 0 < max a b)
    (dvdA : 0 < a → a ∣ L) (dvdB : 0 < b → b ∣ L) :
    slot N a b x + L / max a b ≤ slot (N+2*L) a b (x+L) := by
  have side (a t r : ℕ) (hat : a ≤ t) (ht : 0 < t) (dvdA : 0 < a → a ∣ L) :
      cap N a r + L/t ≤ cap (N+2*L) a (r+L) := by
    by_cases h : a = 0
    · simp only [cap, h, if_true]
      have := Nat.div_le_self L t
      omega
    · have ha := Nat.pos_of_ne_zero h
      simp only [cap, if_neg h, Nat.add_div_of_dvd_left (dvdA ha)]
      exact Nat.add_le_add_left (Nat.div_le_div_left hat ha) _
  have left := side a (max a b) x (le_max_left ..) ht dvdA
  have right := side b (max a b) (N-x) (le_max_right ..) ht dvdB
  have sub : N+2*L-(x+L) = N-x+L := by omega
  unfold slot
  rw [sub]
  exact le_min ((Nat.add_le_add_right (min_le_left ..) _).trans left)
    ((Nat.add_le_add_right (min_le_right ..) _).trans right)

private lemma maximum_translate {K L : ℕ} (hK : 0 < K)
    (dvd : ∀ a, 0 < a → a ≤ K → a ∣ L) (N : ℕ) :
    maximum K N + gain K L ≤ maximum K (N+2*L) := by
  obtain ⟨x,hx,he⟩ := maximum_attained K N
  rw [← he, count, gain, ← Finset.sum_add_distrib]
  calc
    _ ≤ count K (N+2*L) (x+L) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      apply slot_translate hx (by omega)
      · intro h; exact dvd i h (by omega)
      · intro h; exact dvd _ h (Nat.sub_le ..)
    _ ≤ _ := le_sup (f := count K (N+2*L)) (mem_range.mpr (by omega))

/-- The counts at reflected points add to at most N/max(a,b) for each
position. Summing gives a linear ceiling with exactly the same slope. -/
private lemma maximum_ceiling {K L : ℕ} (hK : 0 < K)
    (dvd : ∀ a, 0 < a → a ≤ K → a ∣ L) (N : ℕ) :
    (2*L) * maximum K N ≤ N * gain K L := by
  obtain ⟨x,hx,he⟩ := maximum_attained K N
  rw [← he, show 2*L*count K N x = L*(count K N x+count K N (N-x)) by
    rw [count_reflect hx]; ring]
  unfold count gain
  rw [← sum_add_distrib, mul_sum, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  let a := i
  let b := K-i
  let t := max a b
  have ht : 0 < t := by dsimp [t,a,b]; omega
  have htK : t ≤ K := by dsimp [t,a,b]; omega
  have finite : slot N a b x + slot N a b (N-x) ≤ N/t := by
    have hd : N-(N-x)=x := by omega
    rcases le_total b a with h | h
    · have eq : t = a := max_eq_left h
      have ha : a ≠ 0 := by omega
      have h1 : slot N a b x ≤ x/a := by simp [slot,cap,ha]
      have h2 : slot N a b (N-x) ≤ (N-x)/a := by
        exact (min_le_left ..).trans_eq (by simp [cap,ha])
      have hc : x/a + (N-x)/a ≤ (x+(N-x))/a := Nat.div_add_div_le_add_div
      rw [eq, show x+(N-x)=N by omega] at *
      omega
    · have eq : t = b := max_eq_right h
      have hb : b ≠ 0 := by omega
      have h1 : slot N a b x ≤ (N-x)/b := by
        exact (min_le_right ..).trans_eq (by simp [cap,hb])
      have h2 : slot N a b (N-x) ≤ x/b := by
        exact (min_le_right ..).trans_eq (by simp [cap,hb,hd])
      have hc : (N-x)/b + x/b ≤ (N-x+x)/b := Nat.div_add_div_le_add_div
      rw [show N-x+x=N by omega] at hc
      rw [eq]
      exact (Nat.add_le_add h1 h2).trans hc
  change L * (slot N a b x + slot N a b (N-x)) ≤ N*(L/t)
  calc
    _ ≤ L*(N/t) := Nat.mul_le_mul_left L finite
    _ = L/t * ((N/t)*t) := by
      have e := Nat.div_mul_cancel (dvd t ht htK)
      calc
        _ = ((L/t)*t)*(N/t) := by rw [e]
        _ = _ := by ring
    _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (L/t) (Nat.div_mul_le_self N t)


/-- A natural-valued sequence which decreases under a fixed shift is eventually
constant under that shift. Take a minimum in each residue class. -/
private theorem stabilize (D : ℕ → ℕ) (p : ℕ) (hp : 0 < p)
    (step : ∀ n, D (n+p) ≤ D n) : ∃ B, ∀ n ≥ B, D (n+p) = D n := by
  classical
  have residue (r : Fin p) : ∃ t, ∀ j ≥ t, D (r.val+p*(j+1)) = D (r.val+p*j) := by
    let f (j : ℕ) := D (r.val+p*j)
    have anti : Antitone f := antitone_nat_of_succ_le fun j => by
      simpa [f, Nat.mul_add, Nat.add_assoc] using step (r.val+p*j)
    have exists_min : ∃ v, ∃ j, f j = v := ⟨f 0, 0, rfl⟩
    obtain ⟨t,ht⟩ := Nat.find_spec exists_min
    have minval (j : ℕ) : Nat.find exists_min ≤ f j := Nat.find_min' exists_min ⟨j,rfl⟩
    refine ⟨t, fun j hj => ?_⟩
    change f (j+1) = f j
    exact le_antisymm (anti (by omega)) ((anti hj).trans (ht ▸ minval (j+1)))
  choose t ht using residue
  let B := Finset.univ.sup t
  refine ⟨B*p, ?_⟩
  intro n hn
  let r : Fin p := ⟨n%p, Nat.mod_lt _ hp⟩
  have hB : t r ≤ B := Finset.le_sup (Finset.mem_univ r)
  have hj : t r ≤ n/p := hB.trans ((Nat.le_div_iff_mul_le hp).mpr hn)
  have stable := ht r (n/p) hj
  dsimp [r] at stable
  simpa only [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.mod_add_div] using stable

/-- Ahmed–Dybizbański–Snevily Conjecture 1 in its additive sense: for
every common multiple L of 1,…,K the maximum eventually increases by
the explicit integer gain(K,L) on advancing the interval length by 2L. -/
theorem eventual_maximum (K L : ℕ) (hK : 0 < K) (hL : 0 < L)
    (dvd : ∀ a, 0 < a → a ≤ K → a ∣ L) :
    ∃ B, ∀ N ≥ B, maximum K (N+2*L) = maximum K N + gain K L := by
  let P := 2*L
  let G := gain K L
  let M := maximum K
  let D (N : ℕ) := N*G-P*M N
  have hp : 0 < P := by dsimp [P]; omega
  have ceil (N : ℕ) : P*M N ≤ N*G := maximum_ceiling hK dvd N
  have growth (N : ℕ) : M N + G ≤ M (N+P) := maximum_translate hK dvd N
  have balance (N : ℕ) : D N + P*M N = N*G := Nat.sub_add_cancel (ceil N)
  have dec (N : ℕ) : D (N+P) ≤ D N := by
    have old := balance N
    have new := balance (N+P)
    have gain' := Nat.mul_le_mul_left P (growth N)
    rw [Nat.add_mul] at new
    rw [Nat.mul_add] at gain'
    omega
  obtain ⟨B, stable⟩ := stabilize D P hp dec
  refine ⟨B, fun N hN => ?_⟩
  have new := balance (N+P)
  rw [stable N hN, Nat.add_mul] at new
  apply Nat.mul_left_cancel hp
  change P * M (N+P) = P * (M N+G)
  rw [Nat.mul_add]
  have old := balance N
  omega

/-- Every nondegenerate progression length admits an additive period. -/
theorem exists_period (K : ℕ) (hK : 0 < K) :
    ∃ P G : ℕ, 0 < P ∧ ∃ B, ∀ N ≥ B, maximum K (N+P) = maximum K N + G := by
  refine ⟨2*K.factorial, gain K K.factorial, by positivity, ?_⟩
  exact eventual_maximum K K.factorial hK (Nat.factorial_pos _) (fun _ => Nat.dvd_factorial)

/-- The period and gain reported for length five. -/
theorem length_five : ∃ B, ∀ N ≥ B, maximum 4 (N+24) = maximum 4 N + 20 := by
  apply eventual_maximum 4 12 (by decide) (by decide)
  intro a ha hb
  interval_cases a <;> decide

/-- The period and gain reported for length seven. -/
theorem length_seven : ∃ B, ∀ N ≥ B, maximum 6 (N+120) = maximum 6 N + 94 := by
  apply eventual_maximum 6 60 (by decide) (by decide)
  intro a ha hb
  interval_cases a <;> decide


/-- The floor-sum carry for a complementary pair of positions. -/
def carry (b N x : ℕ) : ℕ := if N%b < x%b then 1 else 0

/-- A residue-dependent lower-order correction to the middle position. -/
def profile (s N x : ℕ) : ℤ :=
  (↑(x/s) : ℤ) - ↑(∑ i ∈ range s, carry (2*s-i) N x)

private lemma carry_sum {b N x : ℕ} (hb : 0 < b) (hx : x ≤ N) :
    x/b + (N-x)/b + carry b N x = N/b := by
  have eq : x+(N-x) = N := by omega
  by_cases wrap : b ≤ x%b + (N-x)%b
  · have h := Nat.add_div_eq_of_le_mod_add_mod wrap hb
    have m := Nat.add_mod_add_of_le_add_mod wrap
    rw [eq] at h m
    have rem := Nat.mod_lt (N-x) hb
    simp [carry, show N%b < x%b by omega, h]
  · have h := Nat.add_div_eq_of_add_mod_lt (Nat.lt_of_not_ge wrap)
    have m := Nat.add_mod_of_add_mod_lt (Nat.lt_of_not_ge wrap)
    rw [eq] at h m
    simp [carry, show ¬N%b < x%b by omega, h]

/-- Adding back the carry makes a pair's contribution nondecreasing on the left half. -/
private lemma corrected_pair_mono {N a b x y : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (hxy : x ≤ y) (hy : 2*y ≤ N) :
    pair N a b x + carry b N x ≤ pair N a b y + carry b N y := by
  rw [pair_formula hab hb (by omega), pair_formula hab hb hy]
  have inc : cap N a x ≤ cap N a y := by
    unfold cap
    split_ifs <;> simp_all [Nat.div_le_div_right hxy]
  have dec : (N-y)/b ≤ (N-x)/b := Nat.div_le_div_right (by omega)
  have cx := carry_sum (b:=b) (x:=x) (N:=N) hb (by omega)
  have cy := carry_sum (b:=b) (x:=y) (N:=N) hb (by omega)
  omega

/-- On any equal-incidence fiber in the left half the profile is nonincreasing. -/
theorem profile_antitone_on_fiber {s N x y : ℕ} (hs : 0 < s) (hxy : x ≤ y)
    (hy : 2*y ≤ N) (eq : count (2*s) N x = count (2*s) N y) :
    profile s N y ≤ profile s N x := by
  rw [odd_split, odd_split, right_slot (le_refl s) hs (by omega),
    right_slot (le_refl s) hs hy] at eq
  have h := Finset.sum_le_sum (s:=range s)
    (f:=fun i => pair N i (2*s-i) x + carry (2*s-i) N x)
    (g:=fun i => pair N i (2*s-i) y + carry (2*s-i) N y)
    (fun i hi => by
      have := mem_range.mp hi
      exact corrected_pair_mono (by omega) (by omega) hxy hy)
  simp only [sum_add_distrib] at h
  unfold profile
  omega

/-- Replacing the span by a residue modulo a common multiple preserves
the profile. Shifting the point by a multiple adds the same constant at
every position. -/
theorem profile_reduce {s L : ℕ} (dvd : ∀ b, s ≤ b → b ≤ 2*s → b ∣ L)
    (N x t : ℕ) :
    profile s N (L*t+x) = profile s (N%L) x + ↑((L*t)/s) := by
  have d : s ∣ L*t := dvd_mul_of_dvd_left (dvd s (le_refl _) (by omega)) _
  unfold profile
  rw [Nat.add_div_of_dvd_right d]
  have eq : (∑ i ∈ range s, carry (2*s-i) N (L*t+x)) =
      ∑ i ∈ range s, carry (2*s-i) (N%L) x := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have db := dvd (2*s-i) (by omega) (by omega)
    have dm : 2*s-i ∣ L*t := dvd_mul_of_dvd_left db _
    simp [carry, Nat.mod_mod_of_dvd N db, Nat.add_mod (L*t) x, Nat.mod_eq_zero_of_dvd dm]
  rw [eq]
  omega


/-- Width of the finite segment needed to represent all left-half fibers,
after shifting their smallest element into the first period. -/
def width (s L : ℕ) : ℕ := L+s*(s+1)-1

/-- A coloring certificate partitions each residue profile into B strictly
increasing subsequences. Any nonincreasing subsequence uses each color once. -/
def HasCover (s L B : ℕ) : Prop :=
  ∀ r : Fin L, ∃ color : Fin (width s L) → Fin B, ∀ i j, i < j → color i = color j →
    profile s r.val i.val < profile s r.val j.val

/-- A finite increasing-subsequence coloring certificate gives an upper bound
for all interval lengths and all incidence values simultaneously. -/
theorem bound_of_cover {s L B : ℕ} (hs : 0 < s) (hL : 0 < L)
    (dvd : ∀ b, s ≤ b → b ≤ 2*s → b ∣ L) (cover : HasCover s L B) (N v : ℕ) :
    ((range (N+1)).filter fun x => count (2*s) N x = v).card ≤ 2*B := by
  apply mirror_card
  let H := (range (N/2+1)).filter fun x => count (2*s) N x = v
  change H.card ≤ B
  by_cases hn : H.Nonempty
  · let a := H.min' hn
    let base := L*(a/L)
    have base_le : base ≤ a := Nat.mul_div_le _ _
    have ha := mem_filter.mp (H.min'_mem hn)
    have info (y : H) : a ≤ y.val ∧ 2*y.val ≤ N ∧ count (2*s) N y.val = v := by
      have h := mem_filter.mp y.property
      have := mem_range.mp h.1
      exact ⟨H.min'_le _ y.property, by omega, h.2⟩
    have small (y : H) : y.val-base < width s L := by
      obtain ⟨hay, hy, eq⟩ := info y
      have quot := quotient_span hs hay hy (ha.2.trans eq.symm)
      have upper : y.val < (a/s+s+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (by omega)
      have prod : (a/s+s+1)*s = a/s*s+s*(s+1) := by ring
      have delta := Nat.div_mul_le_self a s
      have modsum := Nat.mod_add_div a L
      have modlt := Nat.mod_lt a hL
      dsimp [base,width] at *
      omega
    let shift (y : H) : Fin (width s L) := ⟨y.val-base, small y⟩
    let r : Fin L := ⟨N%L, Nat.mod_lt _ hL⟩
    obtain ⟨color, valid⟩ := cover r
    have reduce (y : H) : profile s N y.val =
        profile s r.val (shift y).val + ↑(base/s) := by
      have := profile_reduce dvd N (y.val-base) (a/L)
      have e : L*(a/L)+(y.val-base) = y.val := by
        have := (info y).1
        change base + (y.val-base) = y.val
        omega
      simpa only [e] using this
    have diff (x y : H) (lt : x.val < y.val) : color (shift x) ≠ color (shift y) := by
      intro same
      have ix := info x
      have iy := info y
      have lt' : shift x < shift y := by change x.val-base < y.val-base; omega
      have inc := valid _ _ lt' same
      have dec := profile_antitone_on_fiber hs lt.le iy.2.1 (ix.2.2.trans iy.2.2.symm)
      rw [reduce x, reduce y] at dec
      omega
    have inj : Function.Injective (fun y : H => color (shift y)) := by
      intro x y eq
      rcases lt_trichotomy x.val y.val with lt | e | gt
      · exact False.elim (diff x y lt eq)
      · exact Subtype.ext e
      · exact False.elim (diff y x gt eq.symm)
    simpa using Fintype.card_le_of_injective _ inj
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]


private theorem lower_witness {s N v B : ℕ} (S : Finset ℕ) (hc : S.card = B)
    (check : ∀ x ∈ S, x ≤ N ∧ count (2*s) N x = v) :
    B ≤ ((range (N+1)).filter fun x => count (2*s) N x = v).card := by
  rw [← hc]
  apply card_le_card
  intro x hx
  obtain ⟨hn, eq⟩ := check x hx
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),eq⟩

/-- An interval and incidence value attaining multiplicity 4 for length 3. -/
theorem witness_3 :
    4 ≤ ((range (4+1)).filter fun x => count 2 4 x = 2).card := by
  exact lower_witness (s := 1)
    {0, 1, 3, 4} (by decide +kernel) (by decide +kernel)

/-- An interval and incidence value attaining multiplicity 8 for length 5. -/
theorem witness_5 :
    8 ≤ ((range (17+1)).filter fun x => count 4 17 x = 11).card := by
  exact lower_witness (s := 2)
    {4, 5, 6, 7, 10, 11, 12, 13} (by decide +kernel) (by decide +kernel)

/-- An interval and incidence value attaining multiplicity 14 for length 7. -/
theorem witness_7 :
    14 ≤ ((range (177+1)).filter fun x => count 6 177 x = 132).card := by
  exact lower_witness (s := 3)
    {72, 75, 76, 77, 78, 79, 83, 94, 98, 99,
      100, 101, 102, 105} (by decide +kernel) (by decide +kernel)

/-- An interval and incidence value attaining multiplicity 20 for length 9. -/
theorem witness_9 :
    20 ≤ ((range (1401+1)).filter fun x => count 8 1401 x = 1033).card := by
  exact lower_witness (s := 4)
    {585, 588, 589, 590, 591, 592, 593, 594, 598, 599,
      802, 803, 807, 808, 809, 810, 811, 812, 813, 816} (by decide +kernel) (by decide +kernel)

/-- An interval and incidence value attaining multiplicity 26 for length 11. -/
theorem witness_11 :
    26 ≤ ((range (10208+1)).filter fun x => count 10 10208 x = 7477).card := by
  exact lower_witness (s := 5)
    {4446, 4447, 4448, 4452, 4453, 4454, 4455, 4457, 4458, 4459,
      4462, 4463, 4469, 5739, 5745, 5746, 5749, 5750, 5751, 5753,
      5754, 5755, 5756, 5760, 5761, 5762} (by decide +kernel) (by decide +kernel)

/-- An interval and incidence value attaining multiplicity 38 for length 13. -/
theorem witness_13 :
    38 ≤ ((range (142027+1)).filter fun x => count 12 142027 x = 102885).card := by
  exact lower_witness (s := 6)
    {60690, 60691, 60697, 60698, 60699, 60700, 60701, 60702, 60703, 60704,
      60705, 60706, 60707, 60708, 60709, 60716, 60717, 60718, 60719, 81308,
      81309, 81310, 81311, 81318, 81319, 81320, 81321, 81322, 81323, 81324,
      81325, 81326, 81327, 81328, 81329, 81330, 81336, 81337} (by decide +kernel) (by decide +kernel)



/-- An interval attaining multiplicity 44 for fifteen-term progressions. -/
theorem witness_15 :
    44 ≤ ((range (1807033+1)).filter fun x => count 14 1807033 x = 1303900).card := by
  exact lower_witness (s := 7)
    {795216, 795217, 795223, 795224, 795225, 795228, 795229, 795230, 795231,
      795232, 795233, 795235, 795236, 795237, 795238, 795239, 795244, 795245,
      795246, 795247, 795254, 795255, 1011778, 1011779, 1011786, 1011787, 1011788,
      1011789, 1011794, 1011795, 1011796, 1011797, 1011798, 1011800, 1011801, 1011802,
      1011803, 1011804, 1011805, 1011808, 1011809, 1011810, 1011816, 1011817} (by decide +kernel) (by decide +kernel)

/-- Process the profile from left to right. Each position receives the first color
whose previous value is strictly smaller. -/
def scan {B : ℕ} (f : ℕ → ℤ) (start : ℕ) (n : ℕ) (last : Vector ℤ B) : Bool :=
  match n with
  | 0 => true
  | n+1 =>
    match (List.finRange B).find? (fun c => decide (last[c.val] < f start)) with
    | none => false
    | some c => scan f (start+1) n (last.set c.val (f start) c.isLt)

/-- A successful scan certifies an increasing-subsequence partition. -/
private theorem scan_sound {B : ℕ} (f : ℕ → ℤ) (n start : ℕ) (last : Vector ℤ B)
    (ok : scan f start n last = true) :
    ∃ color : Fin n → Fin B,
      (∀ i, last[(color i).val] < f (start+i.val)) ∧
      ∀ i j, i < j → color i = color j → f (start+i.val) < f (start+j.val) := by
  induction n generalizing start last with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    unfold scan at ok
    split at ok
    · contradiction
    rename_i c found
    have valid : last[c.val] < f start := of_decide_eq_true (List.find?_some (p := fun i : Fin B => decide (last[i.val] < f start)) found)
    obtain ⟨tail, hlast, horder⟩ := ih (start+1) _ ok
    refine ⟨Fin.cases c tail, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using valid
      · have hj := hlast j
        have goal : last[(tail j).val] < f (start+1+j.val) := by
          by_cases same : c.val = (tail j).val
          · have e : tail j = c := Fin.ext same.symm
            simp only [Vector.getElem_set, if_pos same] at hj
            simpa [e] using valid.trans hj
          · simpa [Vector.getElem_set_ne, same] using hj
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using goal
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i
      · refine Fin.cases (by simp) (fun b => ?_) j
        intro _ eq
        change c = tail b at eq
        have hb := hlast b
        simp only [Vector.getElem_set, if_pos (congrArg Fin.val eq)] at hb
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hb
      · refine Fin.cases (by simp) (fun b => ?_) j
        intro lt eq
        have h := horder a b (by simpa using lt) eq
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h


/-- Executable check of one of the finitely many residues. -/
def verifyResidue (s L B r : ℕ) : Bool :=
  scan (profile s r) 0 (width s L) (Vector.replicate B (-(s : ℤ)-1))

theorem cover_of_scan {s L B : ℕ} (ok : ∀ r : Fin L, verifyResidue s L B r.val = true) :
    HasCover s L B := by
  intro r
  obtain ⟨color, _, order⟩ := scan_sound (profile s r.val) (width s L) 0 _ (ok r)
  exact ⟨color, by simpa using order⟩

private theorem small_upper (s L B : ℕ) (hs : 0 < s) (hL : 0 < L)
    (dvd : ∀ b, s ≤ b → b ≤ 2*s → b ∣ L)
    (ok : ∀ r : Fin L, verifyResidue s L B r.val = true) (N v : ℕ) :
    ((range (N+1)).filter fun x => count (2*s) N x = v).card ≤ 2*B :=
  bound_of_cover hs hL dvd (cover_of_scan ok) N v

/-- Sharp uniform bound for length three, attained by witness_3. -/
theorem exact_upper_3 (N v : ℕ) :
    ((range (N+1)).filter fun x => count 2 N x = v).card ≤ 4 := by
  exact odd_fiber_bound 1 N v (by decide)

/-- Sharp uniform bound for length five, attained by witness_5. -/
theorem exact_upper_5 (N v : ℕ) :
    ((range (N+1)).filter fun x => count 4 N x = v).card ≤ 8 := by
  apply small_upper 2 12 4 (by decide) (by decide) _ _ N v
  · intro b hb hb'; interval_cases b <;> decide
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Sharp uniform bound for length seven, attained by witness_7. -/
theorem exact_upper_7 (N v : ℕ) :
    ((range (N+1)).filter fun x => count 6 N x = v).card ≤ 14 := by
  apply small_upper 3 60 7 (by decide) (by decide) _ _ N v
  · intro b hb hb'; interval_cases b <;> decide
  · decide +kernel


/-- A maximizing point on the left half lies within s(s+1) places of the
center, independently of the period and the span. -/
theorem central_near_max {s : ℕ} (hs : 0 < s) (N : ℕ) :
    ∃ x, 2*x ≤ N ∧ N < 2*(x+s*(s+1)) ∧ count (2*s) N x = maximum (2*s) N := by
  obtain ⟨u,hu,he⟩ := maximum_attained (2*s) N
  have exists_left : ∃ x, 2*x ≤ N ∧ count (2*s) N x = maximum (2*s) N := by
    by_cases h : 2*u ≤ N
    · exact ⟨u,h,he⟩
    · exact ⟨N-u, by omega, (count_reflect hu _).trans he⟩
  obtain ⟨x,hx,hm⟩ := exists_left
  have cmp : count (2*s) N (N/2) ≤ count (2*s) N x := by
    rw [hm]
    exact le_sup (f := count (2*s) N) (mem_range.mpr (by omega))
  have quot := quotient_of_le hs (show x ≤ N/2 by omega) (by omega) cmp
  have upper : N/2 < (x/s+s+1)*s := (Nat.div_lt_iff_lt_mul hs).mp (by omega)
  have prod : (x/s+s+1)*s = x/s*s+s*(s+1) := by ring
  have delta := Nat.div_mul_le_self x s
  exact ⟨x,hx,by omega,hm⟩
private theorem long_side {a b N x : ℕ} (hb : 0 < b)
    (enough : a*(N-x) ≤ b*x) : (N-x)/b ≤ cap N a x := by
  by_cases ha : a=0
  · simp only [cap,ha,if_true]
    exact (Nat.div_le_self ..).trans (Nat.sub_le ..)
  · rw [cap, if_neg ha, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ha)]
    apply Nat.le_of_mul_le_mul_left _ hb
    calc
      b*((N-x)/b*a) = ((N-x)/b*b)*a := by ring
      _ ≤ (N-x)*a := Nat.mul_le_mul_right a (Nat.div_mul_le_self _ _)
      _ ≤ b*x := by simpa [Nat.mul_comm] using enough

private def center_formula (s N x : ℕ) : ℕ :=
  x/s + ∑ i ∈ range s, ((N-x)/(2*s-i)+x/(2*s-i))

private theorem center_eq {s N x L : ℕ} (hs : 0 < s) (big : 2*s*L ≤ N)
    (left : 2*x ≤ N) (near : N < 2*(x+L)) : count (2*s) N x = center_formula s N x := by
  rw [odd_split, right_slot (le_refl s) hs left, center_formula]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  let b := 2*s-i
  have hb : 0 < b := by dsimp [b]; omega
  have eqb : i+b = 2*s := by dsimp [b]; omega
  have mul1 := Nat.mul_le_mul_right N (show i+1 ≤ s by omega)
  have mul2 := Nat.mul_le_mul_left s near.le
  have room : i*(N-x) ≤ b*x := by
    have hsub : N-x+x=N := Nat.sub_add_cancel (by omega)
    nlinarith [congrArg (i*·) hsub, congrArg (·*x) eqb]
  change pair N i b x = _
  rw [pair_formula (by dsimp [b]; omega) hb left]
  exact min_eq_right (Nat.add_le_add_right (long_side hb room) _)

def oddGain (s L : ℕ) : ℕ := L/s + ∑ i ∈ range s, (L/(2*s-i)+L/(2*s-i))

private theorem center_shift {s N x L : ℕ} (dvd : ∀ b, s ≤ b → b ≤ 2*s → b ∣ L)
    (hx : x ≤ N) : center_formula s (N+2*L) (x+L) = center_formula s N x + oddGain s L := by
  have ds := dvd s (le_refl _) (by omega)
  unfold center_formula oddGain
  rw [show N+2*L-(x+L)=N-x+L by omega, Nat.add_div_of_dvd_left ds]
  have h : (∑ i ∈ range s, ((N-x+L)/(2*s-i)+(x+L)/(2*s-i))) =
      (∑ i ∈ range s, ((N-x)/(2*s-i)+x/(2*s-i))) +
      ∑ i ∈ range s, (L/(2*s-i)+L/(2*s-i)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    have db := dvd (2*s-i) (by omega) (by omega)
    rw [Nat.add_div_of_dvd_left db, Nat.add_div_of_dvd_left db]
    omega
  omega

/-- For odd lengths the period formula holds from the explicit span 2s²(s+1) onward. -/
theorem effective_odd_period {s L : ℕ} (hs : 0 < s) 
    (dvd : ∀ b, s ≤ b → b ≤ 2*s → b ∣ L) (N : ℕ) (big : 2*s*(s*(s+1)) ≤ N) :
    maximum (2*s) (N+2*L) = maximum (2*s) N + oddGain s L := by
  have shift (x : ℕ) (left : 2*x ≤ N) (near : N < 2*(x+s*(s+1))) :
      count (2*s) (N+2*L) (x+L) = count (2*s) N x + oddGain s L := by
    rw [center_eq (L:=s*(s+1)) hs (by omega) (by omega) (by omega), center_eq hs big left near]
    exact center_shift dvd (by omega)
  apply le_antisymm
  · obtain ⟨y, left, near, eq⟩ := central_near_max hs (N+2*L)
    have enough : 2*(s*(s+1)) ≤ N := by nlinarith [Nat.mul_le_mul_right (2*(s*(s+1))) hs]
    let x := y-L
    have e : x+L=y := by dsimp [x]; omega
    have h := shift x (by omega) (by omega)
    rw [e,eq] at h
    have bound : count (2*s) N x ≤ maximum (2*s) N :=
      le_sup (f := count (2*s) N) (mem_range.mpr (by omega))
    omega
  · obtain ⟨x,left,near,eq⟩ := central_near_max hs N
    rw [← eq, ← shift x left near]
    exact le_sup (f := count (2*s) (N+2*L)) (mem_range.mpr (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem five_initial : ∀ n : Fin 24, 5 ≤ n.val →
    maximum 4 (n.val+24) = maximum 4 n.val + 20 := by decide +kernel

/-- For five-term progressions, the period holds from interval length 6. -/
theorem five_from_span_five {N : ℕ} (hn : 5 ≤ N) :
    maximum 4 (N+24) = maximum 4 N + 20 := by
  by_cases large : 24 ≤ N
  · apply effective_odd_period (s:=2) (L:=12) (by decide) _ N large
    intro b hb hb'; interval_cases b <;> decide
  · exact five_initial ⟨N,by omega⟩ hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem seven_initial : ∀ n : Fin 72, 9 ≤ n.val →
    maximum 6 (n.val+120) = maximum 6 n.val + 94 := by decide +kernel

/-- For seven-term progressions, the period holds from interval length 10. -/
theorem seven_from_span_nine {N : ℕ} (hn : 9 ≤ N) :
    maximum 6 (N+120) = maximum 6 N + 94 := by
  by_cases large : 72 ≤ N
  · apply effective_odd_period (s:=3) (L:=60) (by decide) _ N large
    intro b hb hb'; interval_cases b <;> decide
  · exact seven_initial ⟨N,by omega⟩ hn

/-- Both starting lengths are best possible for the indicated periods. -/
theorem preceding_exceptions :
    maximum 4 (4+24) ≠ maximum 4 4 + 20 ∧ maximum 6 (8+120) ≠ maximum 6 8 + 94 := by
  decide +kernel


private lemma even_split (s N x : ℕ) :
    count (2*s+1) N x = ∑ i ∈ range (s+1), pair N i (2*s+1-i) x := by
  let f (i : ℕ) := slot N i (2*s+1-i) x
  change ∑ i ∈ range (2*s+1+1), f i = _
  rw [show 2*s+1+1 = (s+1)+(s+1) by omega, sum_range_add,
    ← sum_range_reflect (fun i => f (s+1+i)) (s+1)]
  simp only [pair,sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  unfold f
  congr 1 <;> omega
/-- The maximum on the left half is represented within L of the center. -/
private theorem even_central_max {s L : ℕ} (hL : 0 < L)
    (dvd : ∀ b, s+1 ≤ b → b ≤ 2*s+1 → b ∣ L) (N : ℕ) :
    ∃ x, 2*x ≤ N ∧ N < 2*(x+L) ∧ count (2*s+1) N x = maximum (2*s+1) N := by
  let H := (range (N/2+1)).filter fun x => count (2*s+1) N x = maximum (2*s+1) N
  obtain ⟨u,hu,he⟩ := maximum_attained (2*s+1) N
  have nonempty : H.Nonempty := by
    by_cases h : 2*u ≤ N
    · exact ⟨u, mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩⟩
    · exact ⟨N-u, mem_filter.mpr ⟨mem_range.mpr (by omega), (count_reflect hu _).trans he⟩⟩
  let x := H.max' nonempty
  obtain ⟨hx, hm⟩ := mem_filter.mp (H.max'_mem nonempty)
  have hx' := mem_range.mp hx
  refine ⟨x, by omega, ?_, hm⟩
  by_contra! far
  have mono : count (2*s+1) N x ≤ count (2*s+1) N (x+L) := by
    rw [even_split, even_split]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    have db := dvd (2*s+1-i) (by omega) (by omega)
    have e : carry (2*s+1-i) N (x+L) = carry (2*s+1-i) N x := by
      simp [carry, Nat.add_mod x L, Nat.mod_eq_zero_of_dvd db]
    have h := corrected_pair_mono (N:=N) (a:=i) (b:=2*s+1-i) (by omega) (by omega)
      (show x ≤ x+L by omega) far
    omega
  have hi : x+L ∈ H := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), le_antisymm ?_ (hm ▸ mono)⟩
    exact le_sup (f := count (2*s+1) N) (mem_range.mpr (by omega))
  have := H.le_max' (x+L) hi
  change x+L ≤ x at this
  omega


private def evenFormula (s N x : ℕ) : ℕ :=
  ∑ i ∈ range (s+1), ((N-x)/(2*s+1-i)+x/(2*s+1-i))

private theorem even_center_eq {s N x L : ℕ} (big : 2*(2*s+1)*L ≤ N)
    (left : 2*x ≤ N) (near : N < 2*(x+L)) : count (2*s+1) N x = evenFormula s N x := by
  rw [even_split, evenFormula]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  let b := 2*s+1-i
  have hb : 0 < b := by dsimp [b]; omega
  have eqb : i+b=2*s+1 := by dsimp [b]; omega
  have mul1 := Nat.mul_le_mul_right N (show 2*i+1 ≤ 2*s+1 by omega)
  have mul2 := Nat.mul_le_mul_left (2*s+1) near.le
  have room : i*(N-x) ≤ b*x := by
    have hsub : N-x+x=N := Nat.sub_add_cancel (by omega)
    nlinarith [congrArg (i*·) hsub, congrArg (·*x) eqb]
  change pair N i b x = _
  rw [pair_formula (by dsimp [b]; omega) hb left]
  exact min_eq_right (Nat.add_le_add_right (long_side hb room) _)

def evenGain (s L : ℕ) : ℕ := ∑ i ∈ range (s+1), (L/(2*s+1-i)+L/(2*s+1-i))

private theorem even_shift {s N x L : ℕ} (dvd : ∀ b, s+1 ≤ b → b ≤ 2*s+1 → b ∣ L)
    (hx : x ≤ N) : evenFormula s (N+2*L) (x+L) = evenFormula s N x + evenGain s L := by
  unfold evenFormula evenGain
  rw [show N+2*L-(x+L)=N-x+L by omega, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have db := dvd (2*s+1-i) (by omega) (by omega)
  rw [Nat.add_div_of_dvd_left db, Nat.add_div_of_dvd_left db]
  omega
/-- For even lengths k=2s+2, the period formula holds from span 2(k−1)L onward. -/
theorem effective_even_period {s L : ℕ} (hL : 0 < L)
    (dvd : ∀ b, s+1 ≤ b → b ≤ 2*s+1 → b ∣ L) (N : ℕ) (big : 2*(2*s+1)*L ≤ N) :
    maximum (2*s+1) (N+2*L) = maximum (2*s+1) N + evenGain s L := by
  have shift (x : ℕ) (left : 2*x ≤ N) (near : N < 2*(x+L)) :
      count (2*s+1) (N+2*L) (x+L) = count (2*s+1) N x + evenGain s L := by
    rw [even_center_eq (L:=L) (by omega) (by omega) (by omega), even_center_eq big left near]
    exact even_shift dvd (by omega)
  apply le_antisymm
  · obtain ⟨y, left, near, eq⟩ := even_central_max hL dvd (N+2*L)
    have enough : 2*L ≤ N := by nlinarith [Nat.zero_le (s*L)]
    let x := y-L
    have e : x+L=y := by dsimp [x]; omega
    have h := shift x (by omega) (by omega)
    rw [e,eq] at h
    have bound : count (2*s+1) N x ≤ maximum (2*s+1) N :=
      le_sup (f := count (2*s+1) N) (mem_range.mpr (by omega))
    omega
  · obtain ⟨x,left,near,eq⟩ := even_central_max hL dvd N
    rw [← eq, ← shift x left near]
    exact le_sup (f := count (2*s+1) (N+2*L)) (mem_range.mpr (by omega))

/-- Evaluate the largest incidence using a number of candidate points
depending only on the odd progression length, even for enormous spans. -/
def bandMaximum (s N : ℕ) : ℕ :=
  (range (s*(s+1))).sup (fun j => count (2*s) N (N/2-j))

theorem maximum_eq_band {s : ℕ} (hs : 0 < s) (N : ℕ) :
    maximum (2*s) N = bandMaximum s N := by
  apply le_antisymm
  · obtain ⟨x,left,near,eq⟩ := central_near_max hs N
    have bound : N/2-x ∈ range (s*(s+1)) := mem_range.mpr (by omega)
    have h := le_sup (f := fun j => count (2*s) N (N/2-j)) bound
    simpa only [bandMaximum, show N/2-(N/2-x)=x by omega, eq] using h
  · apply Finset.sup_le
    intro j _
    exact le_sup (f := count (2*s) N) (mem_range.mpr (by omega))

/-- Finite checks over the central band certify any proposed starting span
below the uniform cutoff. -/
theorem odd_start_of_check {s L start : ℕ} (hs : 0 < s)
    (dvd : ∀ b, s ≤ b → b ≤ 2*s → b ∣ L)
    (check : ∀ n : Fin (2*s*(s*(s+1))), start ≤ n.val →
      bandMaximum s (n.val+2*L) = bandMaximum s n.val + oddGain s L)
    {N : ℕ} (hn : start ≤ N) :
    maximum (2*s) (N+2*L) = maximum (2*s) N + oddGain s L := by
  by_cases h : 2*s*(s*(s+1)) ≤ N
  · exact effective_odd_period hs dvd N h
  · rw [maximum_eq_band hs, maximum_eq_band hs]
    exact check ⟨N,by omega⟩ hn

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
/-- Length nine has period 1680 and gain 1276 from interval length 25. -/
theorem nine_from_span_24 {N : ℕ} (hn : 24 ≤ N) :
    maximum 8 (N+1680) = maximum 8 N + 1276 := by
  apply odd_start_of_check (s:=4) (L:=840) (start:=24) (by decide) _ _ hn
  · intro b hb hb'; interval_cases b <;> decide
  · decide +kernel

theorem nine_preceding_exception :
    maximum 8 (23+1680) ≠ maximum 8 23 + 1276 := by
  rw [maximum_eq_band (s:=4) (by decide), maximum_eq_band (s:=4) (by decide)]
  decide +kernel

end APIncidence
