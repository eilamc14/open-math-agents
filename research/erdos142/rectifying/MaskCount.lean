import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3

/-! The two orientations and two high-band parities give a weighted mask cover. -/

namespace Erdos142Rectifying

def parityMask (p M c x : ℕ) : Prop :=
  x ≤ M ∧ (2 * x ≤ p ∨ x % 2 = c)

instance (p M c x : ℕ) : Decidable (parityMask p M c x) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private def hit (P : ℕ → Prop) [DecidablePred P] (x : ℕ) : ℕ :=
  if P x then 1 else 0

private theorem hit_sum (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ x ∈ A, hit P x = (A.filter P).card := by
  exact (Finset.card_filter P A).symm

private lemma parity_total (p M x : ℕ) :
    hit (parityMask p M 0) x + hit (parityMask p M 1) x =
      if x ≤ M then (if 2 * x ≤ p then 2 else 1) else 0 := by
  by_cases hx : x ≤ M <;> by_cases hlo : 2 * x ≤ p
  · simp [hit, parityMask, hx, hlo]
  · have hp : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hp with hp | hp <;> simp [hit, parityMask, hx, hlo, hp]
  all_goals simp [hit, parityMask, hx]

private lemma point_count {p M x : ℕ} (hp : 0 < p) (hx : x < p)
    (hM : p - 1 ≤ 2 * M) :
    2 + hit (fun x => p - 1 - M ≤ x ∧ x ≤ M) x ≤
      hit (parityMask p M 0) x + hit (parityMask p M 1) x +
      hit (fun x => parityMask p M 0 (p - 1 - x)) x +
      hit (fun x => parityMask p M 1 (p - 1 - x)) x := by
  rw [add_assoc (hit (parityMask p M 0) x + hit (parityMask p M 1) x),
    parity_total]
  change 2 + hit (fun x => p - 1 - M ≤ x ∧ x ≤ M) x ≤
    (if x ≤ M then (if 2 * x ≤ p then 2 else 1) else 0) +
    (hit (parityMask p M 0) (p - 1 - x) + hit (parityMask p M 1) (p - 1 - x))
  rw [parity_total]
  unfold hit
  split_ifs <;> omega

private lemma reflect_card {p : ℕ} {A : Finset ℕ} (hA : ∀ x ∈ A, x < p) :
    (A.image (fun x => p - 1 - x)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have h₁ := hA x hx
  have h₂ := hA y hy
  change p - 1 - x = p - 1 - y at hxy
  omega

private lemma filter_free {k : ℕ} (hk : 1 < k) {A : Finset ℕ}
    (hf : (A : Set ℕ).IsAPOfLengthFree k) (P : ℕ → Prop) [DecidablePred P] :
    ((A.filter P : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  rw [OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff hk] at hf ⊢
  rintro ⟨a, d, hd, ha⟩
  exact hf ⟨a, d, hd, fun i hi => (Finset.mem_filter.mp (ha i hi)).1⟩

private lemma reflect_free {p k : ℕ} (hk : 1 < k) {A : Finset ℕ}
    (hA : ∀ x ∈ A, x < p) (hf : (A : Set ℕ).IsAPOfLengthFree k) :
    ((A.image (fun x => p - 1 - x) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  let refl (x : ℕ) := p - 1 - x
  have hk' : k - 1 < k := by omega
  rw [OMA.R_Erdos142_erdos_142_variants_lower_R3.apFree_iff hk] at hf ⊢
  rintro ⟨a, d, hd, ha⟩
  have mem (j : ℕ) (hj : j < k) : refl (a + j * d) ∈ A ∧ a + j * d < p := by
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp (ha j hj)
    have hy' := hA y hy
    have he' : p - 1 - y = a + j * d := he
    have he'' : refl (a + j * d) = y := by dsimp [refl]; omega
    exact ⟨he'' ▸ hy, by omega⟩
  apply hf
  refine ⟨refl (a + (k - 1) * d), d, hd, ?_⟩
  intro i hi
  have hi' : k - 1 - i < k := by omega
  have hsplit : (k - 1 - i) * d + i * d = (k - 1) * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have htop := (mem (k - 1) hk').2
  have hr : refl (a + (k - 1 - i) * d) = refl (a + (k - 1) * d) + i * d := by
    dsimp [refl]
    omega
  exact hr ▸ (mem (k - 1 - i) hi').1

/-- One orientation and parity retains at least half the original set and an
additional quarter of its portion in the overlap of the orientation intervals. -/
theorem exists_parity_mask {p k : ℕ} (hp : 0 < p) (hk : 1 < k) (A : Finset ℕ)
    (hA : ∀ x ∈ A, x < p) (hf : (A : Set ℕ).IsAPOfLengthFree k) :
    let M := (2 * p - 1) / 3
    ∃ (B : Finset ℕ) (c : ℕ), c < 2 ∧
      (∀ x ∈ B, x < p ∧ parityMask p M c x) ∧
      (B : Set ℕ).IsAPOfLengthFree k ∧
      2 * A.card + (A.filter (fun x => p - 1 - M ≤ x ∧ x ≤ M)).card ≤ 4 * B.card := by
  let M := (2 * p - 1) / 3
  let refl (x : ℕ) := p - 1 - x
  let L (c : ℕ) := A.filter (parityMask p M c)
  let R (c : ℕ) := A.filter (fun x => parityMask p M c (refl x))
  let middle := A.filter (fun x => p - 1 - M ≤ x ∧ x ≤ M)
  change ∃ (B : Finset ℕ) (c : ℕ), c < 2 ∧
    (∀ x ∈ B, x < p ∧ parityMask p M c x) ∧
    (B : Set ℕ).IsAPOfLengthFree k ∧ 2 * A.card + middle.card ≤ 4 * B.card
  have hM : p - 1 ≤ 2 * M := by dsimp [M]; omega
  have hsum : 2 * A.card + middle.card ≤ (L 0).card + (L 1).card + (R 0).card + (R 1).card := by
    have hs := Finset.sum_le_sum (s := A) (fun x hx => point_count hp (hA x hx) hM)
    rw [Nat.mul_comm 2 A.card]
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hit_sum,
      L, R, refl, middle] using hs
  have chooseL (c : ℕ) (hc : c < 2) (h : 2 * A.card + middle.card ≤ 4 * (L c).card) :
      ∃ (B : Finset ℕ) (c : ℕ), c < 2 ∧
        (∀ x ∈ B, x < p ∧ parityMask p M c x) ∧
        (B : Set ℕ).IsAPOfLengthFree k ∧ 2 * A.card + middle.card ≤ 4 * B.card := by
    refine ⟨L c, c, hc, ?_, ?_, h⟩
    · intro x hx
      exact ⟨hA x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    · exact filter_free hk hf _
  have chooseR (c : ℕ) (hc : c < 2) (h : 2 * A.card + middle.card ≤ 4 * (R c).card) :
      ∃ (B : Finset ℕ) (c : ℕ), c < 2 ∧
        (∀ x ∈ B, x < p ∧ parityMask p M c x) ∧
        (B : Set ℕ).IsAPOfLengthFree k ∧ 2 * A.card + middle.card ≤ 4 * B.card := by
    have hsub (x : ℕ) (hx : x ∈ R c) : x < p := hA x (Finset.mem_filter.mp hx).1
    refine ⟨(R c).image refl, c, hc, ?_, reflect_free hk hsub
      (filter_free hk hf _), ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨?_, (Finset.mem_filter.mp hy).2⟩
      dsimp [refl]
      omega
    · rw [reflect_card hsub]
      exact h
  by_cases h₀ : 2 * A.card + middle.card ≤ 4 * (L 0).card
  · exact chooseL 0 (by decide) h₀
  by_cases h₁ : 2 * A.card + middle.card ≤ 4 * (L 1).card
  · exact chooseL 1 (by decide) h₁
  by_cases h₂ : 2 * A.card + middle.card ≤ 4 * (R 0).card
  · exact chooseR 0 (by decide) h₂
  exact chooseR 1 (by decide) (by omega)

end Erdos142Rectifying

#print axioms Erdos142Rectifying.exists_parity_mask
