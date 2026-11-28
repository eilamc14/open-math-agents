import Mathlib

/-! The power-counting step from the incidence and cyclic-progression
arguments in dwilfand-sys's fork PRs #90 and #91. -/

namespace Erdos142PrimeCountPower

/-- Evaluating the incidence bound at twice the extremal threshold. -/
theorem power_le {k R m E : ℕ} (hk : 1 ≤ k) (hR : 0 < R)
    (hkm : k ≤ 2 * R) (hm : 2 * R ≤ m)
    (incidence : ∀ t : ℕ, k ≤ t → t ≤ m → (t - R) * m ^ k ≤ t ^ k * E) :
    m ^ k ≤ 2 ^ k * R ^ (k - 1) * E := by
  have h := incidence (2 * R) hkm hm
  rw [show 2 * R - R = R by omega] at h
  have hpower : (2 * R) ^ k = R * (2 ^ k * R ^ (k - 1)) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [mul_pow, Nat.succ_sub_one, pow_succ' R]
    ac_rfl
  rw [hpower, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h hR

/-- A strict comparison with the prime then forces a larger edge count. -/
theorem lt_count {k R m E p : ℕ} (hk : 1 ≤ k) (hR : 0 < R)
    (hkm : k ≤ 2 * R) (hm : 2 * R ≤ m)
    (incidence : ∀ t : ℕ, k ≤ t → t ≤ m → (t - R) * m ^ k ≤ t ^ k * E)
    (hp : 2 ^ k * R ^ (k - 1) * p < m ^ k) : p < E := by
  by_contra! h
  exact (not_lt_of_ge (Nat.mul_le_mul_left (2 ^ k * R ^ (k - 1)) h))
    (hp.trans_le (power_le hk hR hkm hm incidence))

/-- The point set of a progression encoded by its start and difference. -/
def progressionPoints {G : Type*} [DecidableEq G] [AddMonoid G]
    (k : ℕ) (a d : G) : Finset G :=
  (Finset.range k).image fun i => a + i • d

/-- Passing from ordered progression parameters to their point sets
can only decrease the count. In a cyclic group, one can take the
parameters to be the pairs with nonzero difference contained in the host. -/
theorem edge_count_le_ordered_count {G : Type*} [DecidableEq G] [AddMonoid G]
    (k : ℕ) (parameters : Finset (G × G)) :
    (parameters.image fun pair => progressionPoints k pair.1 pair.2).card ≤ parameters.card :=
  Finset.card_image_le

/-- Ordered parameters for proper progressions in a finite cyclic host. -/
def orderedCyclicProgressions (p k : ℕ) (host : Finset (ZMod p)) [NeZero p] :
    Finset (ZMod p × ZMod p) :=
  Finset.univ.filter fun pair =>
    pair.2 ≠ 0 ∧ (progressionPoints k pair.1 pair.2).card = k ∧
      progressionPoints k pair.1 pair.2 ⊆ host

/-- The number of distinct proper cyclic progression edges is at most the
number of filtered start-and-difference pairs. -/
theorem cyclic_edge_count_le_ordered_count
    (p k : ℕ) (host : Finset (ZMod p)) [NeZero p] :
    ((orderedCyclicProgressions p k host).image
      fun pair => progressionPoints k pair.1 pair.2).card ≤
      (orderedCyclicProgressions p k host).card :=
  edge_count_le_ordered_count k _

end Erdos142PrimeCountPower
