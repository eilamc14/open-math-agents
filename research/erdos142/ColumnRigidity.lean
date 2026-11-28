import Mathlib

/-! A rigidity lemma for bounded, congruence-preserving sequences of increments. -/

namespace Erdos142ColumnRigidity

open Finset

private theorem exists_small_pair (a : ℕ → ℕ) {K n l : ℕ}
    (hbad : ((range n).filter (fun i => K ≤ a i)).card ≤ K)
    (hfit : l+2*(K+1) ≤ n) :
    ∃ j, l ≤ j ∧ j+1 < l+2*(K+1) ∧ a j < K ∧ a (j+1) < K := by
  by_contra! hno
  let pick (i : ℕ) := l+2*i+(if K ≤ a (l+2*i) then 0 else 1)
  have hpick (i : ℕ) : l+2*i ≤ pick i ∧ pick i ≤ l+2*i+1 := by
    dsimp [pick]
    split_ifs <;> omega
  have hinj : Function.Injective pick := by
    intro i j he
    have hi := hpick i
    have hj := hpick j
    omega
  have hsub : (range (K+1)).image pick ⊆ (range n).filter (fun i => K ≤ a i) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hi' := mem_range.mp hi
    have hib := hpick i
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    dsimp [pick]
    split_ifs with h
    · simpa using h
    · exact hno (l+2*i) (by omega) (by omega) (by omega)
  have hcard := (card_le_card hsub).trans hbad
  rw [card_image_of_injective _ hinj, card_range] at hcard
  omega

private theorem eq_of_far_small {a : ℕ → ℕ} {K n i j : ℕ}
    (hdiv : ∀ u < n, ∀ v < n, Nat.dist u v ∣ Nat.dist (a u) (a v))
    (hi : i < n) (hj : j < n) (hai : a i < K) (haj : a j < K)
    (hfar : K ≤ Nat.dist i j) : a i = a j := by
  by_contra hne
  have hpos := Nat.dist_pos_of_ne hne
  have hle := Nat.le_of_dvd hpos (hdiv i hi j hj)
  unfold Nat.dist at *
  omega

private theorem eq_of_far_pair {K d a b : ℕ}
    (hK : 0 < K) (hfar : K ≤ d) (ha : a ≤ K*K) (hb : b ≤ K*K)
    (hd : d ∣ Nat.dist a b) (hd' : d+1 ∣ Nat.dist a b) : a = b := by
  by_contra hne
  have hcop : d.Coprime (d+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hprod := Nat.le_of_dvd (Nat.dist_pos_of_ne hne) (hcop.mul_dvd_of_dvd_of_dvd hd hd')
  have hlarge : K*K < d*(d+1) := by
    calc
      K*K ≤ d*d := Nat.mul_le_mul hfar hfar
      _ < d*(d+1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (hK.trans_le hfar)
  unfold Nat.dist at hprod
  omega

/-- If at most `K` increments are at least `K`, no increment exceeds `K²`,
and differences of indices divide differences of increments, a run of
at least `20*K` increments is constant. -/
theorem constant_of_few_large (a : ℕ → ℕ) {K n : ℕ} (hK : 0 < K) (hn : 20*K ≤ n)
    (hbad : ((range n).filter (fun i => K ≤ a i)).card ≤ K)
    (hbound : ∀ i < n, a i ≤ K*K)
    (hdiv : ∀ i < n, ∀ j < n, Nat.dist i j ∣ Nat.dist (a i) (a j)) :
    ∃ c, ∀ i < n, a i = c := by
  obtain ⟨l, _, hl, hls, hls'⟩ :=
    exists_small_pair a (l := 0) hbad (by omega)
  obtain ⟨r, hrl, hr, hrs, hrs'⟩ :=
    exists_small_pair a (l := n-2*(K+1)) hbad (by omega)
  have hlr : l+4*K+2 ≤ r := by omega
  have hl' : l+1 < n := by omega
  have hr' : r+1 < n := by omega
  have hll : a (l+1) = a r := by
    apply eq_of_far_small hdiv hl' (by omega) hls' hrs
    rw [Nat.dist_eq_sub_of_le (by omega : l+1 ≤ r)]
    omega
  have hlr' : a l = a r := by
    apply eq_of_far_small hdiv (by omega) (by omega) hls hrs
    rw [Nat.dist_eq_sub_of_le (by omega : l ≤ r)]
    omega
  have hrr : a (r+1) = a l := by
    apply eq_of_far_small hdiv hr' (by omega) hrs' hls
    rw [Nat.dist_eq_sub_of_le_right (by omega : l ≤ r+1)]
    omega
  refine ⟨a l, fun i hi => ?_⟩
  by_cases hcase : i ≤ l+2*K+1
  · have h₁ := hdiv i hi r (by omega)
    have h₂ := hdiv i hi (r+1) hr'
    rw [Nat.dist_eq_sub_of_le (by omega : i ≤ r), ← hlr'] at h₁
    rw [Nat.dist_eq_sub_of_le (by omega : i ≤ r+1), hrr,
      show r+1-i = (r-i)+1 by omega] at h₂
    exact eq_of_far_pair hK (by omega) (hbound i hi) (hbound l (by omega)) h₁ h₂
  · have h₁ := hdiv i hi (l+1) hl'
    have h₂ := hdiv i hi l (by omega)
    rw [Nat.dist_eq_sub_of_le_right (by omega : l+1 ≤ i), hll, ← hlr'] at h₁
    rw [Nat.dist_eq_sub_of_le_right (by omega : l ≤ i),
      show i-l = (i-(l+1))+1 by omega] at h₂
    exact eq_of_far_pair hK (by omega) (hbound i hi) (hbound l (by omega)) h₁ h₂

/-- An upper bound of `K²` on the sum supplies both hypotheses on large
increments in `constant_of_few_large`. -/
theorem constant_of_sum_le_square (a : ℕ → ℕ) {K n : ℕ} (hK : 0 < K) (hn : 20*K ≤ n)
    (hsum : ∑ i ∈ range n, a i ≤ K*K)
    (hdiv : ∀ i < n, ∀ j < n, Nat.dist i j ∣ Nat.dist (a i) (a j)) :
    ∃ c, ∀ i < n, a i = c := by
  apply constant_of_few_large a hK hn ?_ ?_ hdiv
  · let t := (range n).filter (fun i => K ≤ a i)
    have hsmall : t.card*K ≤ ∑ i ∈ t, a i := by
      simpa [nsmul_eq_mul] using
        (card_nsmul_le_sum t a K (fun i hi => (mem_filter.mp hi).2))
    have hsub : t ⊆ range n := filter_subset _ _
    have hsubsum : ∑ i ∈ t, a i ≤ ∑ i ∈ range n, a i := sum_le_sum_of_subset hsub
    exact Nat.le_of_mul_le_mul_right ((hsmall.trans hsubsum).trans hsum) hK
  · intro i hi
    exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans hsum

end Erdos142ColumnRigidity
