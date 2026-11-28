import OAI.Combinatorics.Progressions.Model
import FiniteVarnavides
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3

/-! Transfer OpenAI's formal log-log density bound to the event's extremal function. -/

namespace Erdos142DensityTransfer

open Filter Real Erdos142 OAI.Erdos3
open OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Positive-step natural progressions give the same extremal number in both projects. -/
theorem extremal_eq {k : ℕ} (hk : 1 < k) (N : ℕ) : extremalNumber k N = r k N := by
  classical
  unfold extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro S hS
    obtain ⟨hs,hf⟩ := Finset.mem_filter.mp hS
    exact card_le_r (Finset.mem_powerset.mp hs) ((apFree_iff hk).mpr hf)
  · obtain ⟨S,hs,hf,he⟩ := exists_maximizer hk N
    rw [he]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hs, (apFree_iff hk).mp hf⟩)

/-- Absorb the fixed leading constant in the exponent. The input is precisely the
proposition proved by the authors in their separate Conclusions module. -/
theorem eventual_bound (source : QuantitativeDensityTheorem) (k : ℕ) (hk : 3 ≤ k) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ N * exp (-c * log (log (N : ℝ)) ^ A) := by
  obtain ⟨C,c,η,hC,hc,hη,h⟩ := source k hk
  refine ⟨1+η,c/2,by linarith,by positivity,?_⟩
  have grow : Tendsto (fun N : ℕ => log (log (N : ℝ)) ^ (1+η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1+η)).comp
      (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop 3, grow.eventually_ge_atTop (log C / (c/2))]
    with N hN hlarge
  have small : log C ≤ log (log (N : ℝ)) ^ (1+η) * (c/2) :=
    (div_le_iff₀ (by positivity)).mp hlarge
  have combined : log C + -c * log (log (N : ℝ)) ^ (1+η) ≤
      -(c/2) * log (log (N : ℝ)) ^ (1+η) := by linarith
  calc
    (r k N : ℝ) = (extremalNumber k N : ℝ) := by rw [extremal_eq (by omega)]
    _ ≤ C * N * exp (-c * log (log (N : ℝ)) ^ (1+η)) := h N hN
    _ = N * exp (log C + -c * log (log (N : ℝ)) ^ (1+η)) := by
      rw [exp_add, exp_log hC]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr combined) (by positivity)

/-- If the shortest input interval already has half the ambient density as its
extremal bound, affine averaging yields many nonzero-step progressions. -/
theorem prime_count_of_half_density (k M p : ℕ) (hp : p.Prime) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    2 ≤ k → 0 < M → M < p → ∀ S : Finset (ZMod p),
      2 * p * extremalNumber k M ≤ M * S.card →
      (p-1) * S.card ≤ 2 * M *
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun u =>
          u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ S).card := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  intro hk hM hMp S hd
  let R := extremalNumber k M
  let E := ((Finset.univ : Finset (ZMod p × ZMod p)).filter fun u =>
      u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ S).card
  have inc := Erdos142Varnavides.sharp_varnavides_excess k M p R hp hk hMp S
    (fun T ht hf => Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ht, (show APFree (T : Set ℕ) k from hf)⟩))
  change (p-1)*(M*S.card-p*R) ≤ _ * E at inc
  have idx : (Erdos142Varnavides.indexProgressions k M).card ≤ M*M := by
    simpa [Erdos142Varnavides.indexProgressions, Finset.card_product] using
      (Finset.card_filter_le ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M))
        (fun ad : ℕ × ℕ => ad.1 + (k-1)*ad.2 ≤ M))
  have half : M*S.card ≤ 2*(M*S.card-p*R) := by
    change 2*p*R ≤ M*S.card at hd
    rw [Nat.mul_assoc] at hd
    omega
  change (p-1)*S.card ≤ 2*M*E
  apply Nat.le_of_mul_le_mul_left _ hM
  calc
    M*((p-1)*S.card) = (p-1)*(M*S.card) := by ring
    _ ≤ (p-1)*(2*(M*S.card-p*R)) := Nat.mul_le_mul_left _ half
    _ = 2*((p-1)*(M*S.card-p*R)) := by ring
    _ ≤ 2*(M*M*E) := Nat.mul_le_mul_left _ (inc.trans (Nat.mul_le_mul_right E idx))
    _ = M*(2*M*E) := by ring

end Erdos142DensityTransfer
