import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3
import Mathlib

/-! A finite exceptional-set bound for near-maximal growth of r_k at geometric
scales. The analytic input is Mathlib's formalized Behrend construction. -/

namespace Erdos142GeometricScales
open Finset Real Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R3

private theorem behrend_le {k : ℕ} (hk : 3 ≤ k) (N : ℕ) :
    (N : ℝ)*exp (-4*√(log N)) ≤ r k N := by
  have same : addRothNumber (Icc 1 N) = rothNumberNat N := by
    rw [← Ico_add_one_right_eq_Icc, addRothNumber_Ico]
    simp
  obtain ⟨S,hs,hcard,hfree⟩ := addRothNumber_spec (Icc 1 N)
  have good : (S : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff (by omega)).mpr
    rintro ⟨a,d,hd,h⟩
    have h0 : a ∈ S := by simpa using h 0 (by omega)
    have h1 : a+d ∈ S := by simpa using h 1 (by omega)
    have eq := hfree h0 h1 (h 2 (by omega)) (show a+(a+2*d) = a+d+(a+d) by omega)
    omega
  have lower := card_le_r hs good
  rw [hcard, same] at lower
  exact (Behrend.roth_lower_bound).trans (by exact_mod_cast lower)

/-- Logarithm of the inverse density at q^j. -/
noncomputable def loss (k q j : ℕ) : ℝ :=
  (j : ℝ)*log q - log (r k (q^j) : ℝ)

private theorem loss_properties {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q) :
    Monotone (loss k q) ∧ 0 ≤ loss k q 0 ∧
      ∀ j, loss k q j ≤ 4 * √((j : ℝ)*log q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have pos (j : ℕ) : 0 < (r k (q^j) : ℝ) := by
    have lower := behrend_le hk (q^j)
    exact lt_of_lt_of_le (by push_cast; positivity) lower
  have mono (j : ℕ) : loss k q j ≤ loss k q (j+1) := by
    have u := r_mul_le (k := k) (by omega) (q^j) q
    rw [← pow_succ'] at u
    have hu : (r k (q^(j+1)) : ℝ) ≤ (q : ℝ) * r k (q^j) := by exact_mod_cast u
    have v := log_le_log (pos _) hu
    rw [log_mul hq'.ne' (pos j).ne'] at v
    unfold loss
    push_cast
    linarith
  have bound (j : ℕ) : loss k q j ≤ 4 * √((j : ℝ)*log q) := by
    have u := behrend_le hk (q^j)
    push_cast at u
    have v := log_le_log (by positivity) u
    rw [log_mul (pow_pos hq' _).ne' (exp_pos _).ne', log_exp, log_pow] at v
    unfold loss
    linarith
  have start : 0 ≤ loss k q 0 := by
    obtain ⟨S,hs,_,hc⟩ := exists_maximizer (k := k) (by omega) 1
    have hcard : S.card ≤ 1 := by simpa using card_le_card hs
    have upper : (r k 1 : ℝ) ≤ 1 := by exact_mod_cast hc.trans_le hcard
    simpa [loss] using (neg_nonneg.mpr (log_nonpos (by positivity) upper))
  exact ⟨monotone_nat_of_le_succ mono, start, bound⟩

/-- A sliding-window counting bound independent of the density estimate
used at the largest scale. Each one-step increase is counted at most w times. -/
theorem sliding_windows (D : ℕ → ℝ) (mono : Monotone D) (start : 0 ≤ D 0)
    (J w : ℕ) (δ : ℝ) :
    δ * ((range J).filter (fun j => δ ≤ D (j+w) - D j)).card ≤
      (w : ℝ) * D (J+w) := by
  classical
  have step (t : ℕ) : (∑ j ∈ range J, (D (j+t+1)-D (j+t))) = D (J+t)-D t := by
    simpa [Nat.succ_add] using sum_range_sub (fun j => D (j+t)) J
  have mass (t : ℕ) (ht : t ≤ w) :
      (∑ j ∈ range J, (D (j+t)-D j)) ≤ (t : ℝ)*D (J+w) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have prev := ih (by omega)
      have rem := mono (show J+t ≤ J+w by omega)
      have base := start.trans (mono (Nat.zero_le t))
      calc
        _ = ∑ j ∈ range J, ((D (j+t)-D j)+(D (j+t+1)-D (j+t))) := by
          apply sum_congr rfl
          intro j _
          simp only [Nat.add_succ]
          ring
        _ = (∑ j ∈ range J, (D (j+t)-D j)) + (D (J+t)-D t) := by
          rw [sum_add_distrib, step]
        _ ≤ _ := by push_cast; linarith
  let bad := (range J).filter (fun j => δ ≤ D (j+w) - D j)
  calc
    δ * (bad.card : ℝ) = ∑ _j ∈ bad, δ := by simp [mul_comm]
    _ ≤ ∑ j ∈ bad, (D (j+w)-D j) := sum_le_sum (fun j hj => (mem_filter.mp hj).2)
    _ ≤ ∑ j ∈ range J, (D (j+w)-D j) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun j _ _ => sub_nonneg.mpr (mono (Nat.le_add_right _ _)))
    _ ≤ (w : ℝ)*D (J+w) := mass w le_rfl

/-- Count the starting exponents whose density falls by a factor of at least
exp(δ) over a window of w successive powers. With J starting points, the
exceptional fraction goes to zero whenever w = o(√J) for fixed q and δ. -/
theorem exceptional_windows {k q : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (J w : ℕ) (δ : ℝ) :
    δ * ((range J).filter (fun j => δ ≤ loss k q (j+w) - loss k q j)).card ≤
      (w : ℝ) * (4 * √(((J+w : ℕ) : ℝ) * log q)) := by
  classical
  obtain ⟨mono, start, bound⟩ := loss_properties hk hq
  exact (sliding_windows _ mono start J w δ).trans
    (mul_le_mul_of_nonneg_left (bound _) (by positivity))

/-- Cover a large interval with translates of a smaller one, losing at most
one final interval. This comparison holds at arbitrary integer lengths. -/
private theorem cross_density {k : ℕ} (hk : 3 ≤ k) (t s : ℕ) (hs : 0 < s) :
    s*r k t ≤ (t+s)*r k s := by
  have cover : t ≤ (t/s+1)*s := by
    simpa only [Nat.mul_comm s] using (Nat.lt_mul_div_succ t hs).le
  have rcover := (r_mono (k := k) (by omega) cover).trans
    (r_mul_le (k := k) (by omega) s (t/s+1))
  calc
    s*r k t ≤ s*((t/s+1)*r k s) := Nat.mul_le_mul_left _ rcover
    _ = (t/s*s+s)*r k s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self t s) s)

/-- On the interior of a window with density loss at most δ, every interval
length has density close to the starting density, including lengths between
consecutive powers of q. L measures distance from the two ends. -/
theorem window_interpolation {k q j w M L : ℕ} (hk : 3 ≤ k) (hq : 2 ≤ q)
    (hL : 0 < L) (left : L*q^j ≤ M) (right : L*M ≤ q^(j+w)) {δ : ℝ}
    (good : loss k q (j+w) - loss k q j ≤ δ) :
    let density (n : ℕ) := (r k n : ℝ) / n
    density (q^j) * exp (-δ) ≤ (1 + 1/(L : ℝ)) * density M ∧
      density M ≤ (1 + 1/(L : ℝ)) * density (q^j) := by
  let density (n : ℕ) := (r k n : ℝ) / n
  have hq' : 0 < q := by omega
  have len : 0 < M := lt_of_lt_of_le (Nat.mul_pos hL (pow_pos hq' j)) left
  have rp (i : ℕ) : 0 < (r k (q^i) : ℝ) :=
    lt_of_lt_of_le (by push_cast; positivity) (behrend_le hk _)
  have D (i : ℕ) : exp (-(loss k q i)) = density (q^i) := by
    unfold loss density
    push_cast
    rw [neg_sub, exp_sub, exp_log (rp i), ← log_pow, exp_log (by positivity)]
  have endpoint : density (q^j) * exp (-δ) ≤ density (q^(j+w)) := by
    rw [← D, ← D, ← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have cmp (t s : ℕ) (hs : 0 < s) (fit : L*s ≤ t) :
      density t ≤ (1+1/(L : ℝ))*density s := by
    have ht : 0 < t := lt_of_lt_of_le (Nat.mul_pos hL hs) fit
    have c : (s : ℝ)* r k t ≤ ((t : ℝ)+s)*r k s := by
      exact_mod_cast cross_density hk t s hs
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have f : (L : ℝ)*s ≤ t := by exact_mod_cast fit
    unfold density
    field_simp [hs'.ne',ht'.ne',hL'.ne']
    nlinarith [mul_le_mul_of_nonneg_right c hL'.le,
      mul_le_mul_of_nonneg_right f (by positivity : (0 : ℝ) ≤ r k s)]
  exact ⟨endpoint.trans (cmp _ _ len right), cmp _ _ (pow_pos hq' _) left⟩

end Erdos142GeometricScales
