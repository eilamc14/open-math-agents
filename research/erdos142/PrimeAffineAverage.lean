import Mathlib

/-! Affine reindexing for Varnavides averaging over a prime cyclic group. -/

namespace Erdos142PrimeAffineAverage

/-- An affine map with nonzero slope is determined by the image of
a start-and-step pair whose step is nonzero. -/
theorem existsUnique_affine {F : Type*} [Field F] (i d a e : F)
    (hd : d ≠ 0) (he : e ≠ 0) :
    ∃! f : F × F, f.2 ≠ 0 ∧ f.1 + f.2 * i = a ∧ f.2 * d = e := by
  have hb : e / d ≠ 0 := div_ne_zero he hd
  refine ⟨(a - (e / d) * i, e / d), ⟨hb, sub_add_cancel _ _, div_mul_cancel₀ _ hd⟩, ?_⟩
  rintro ⟨x, b⟩ ⟨_, hx, hbe⟩
  have hbd : b = e / d := (eq_div_iff hd).2 hbe
  rw [hbd] at hx
  exact Prod.ext ((eq_sub_iff_add_eq).2 hx) hbd

/-- A nonzero index step shorter than the prime stays nonzero after casting. -/
theorem cast_step_ne_zero (p d : ℕ) [Fact p.Prime] (hd : 0 < d) (hlt : d < p) :
    (d : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  intro h
  have hv := ZMod.val_natCast_of_lt hlt
  rw [h, ZMod.val_zero] at hv
  omega

/-- In prime cyclic order, each proper target progression is obtained from a
fixed proper index start and step by exactly one affine embedding. -/
theorem existsUnique_prime_affine (p i d : ℕ) [Fact p.Prime] (hd : 0 < d)
    (hlt : d < p) (a e : ZMod p) (he : e ≠ 0) :
    ∃! f : ZMod p × ZMod p,
      f.2 ≠ 0 ∧ f.1 + f.2 * (i : ZMod p) = a ∧ f.2 * (d : ZMod p) = e :=
  existsUnique_affine _ _ _ _ (cast_step_ne_zero p d hd hlt) he

/-- An affine map on the plane of ordered progression parameters. -/
def affineProgressionImage {F : Type*} [Field F] (f index : F × F) : F × F :=
  (f.1 + f.2 * index.1, f.2 * index.2)

/-- Total witnesses count each target once per proper index progression. -/
theorem card_affine_witnesses {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (indices targets : Finset (F × F)) (hI : ∀ z ∈ indices, z.2 ≠ 0)
    (hT : ∀ z ∈ targets, z.2 ≠ 0) :
    (((Finset.univ : Finset (F × F)) ×ˢ indices).filter fun pair =>
      pair.1.2 ≠ 0 ∧ affineProgressionImage pair.1 pair.2 ∈ targets).card =
      targets.card * indices.card := by
  let image (pair : (F × F) × (F × F)) :=
    (affineProgressionImage pair.1 pair.2, pair.2)
  rw [← Finset.card_product]
  apply Finset.card_nbij image
  · intro pair hp
    obtain ⟨hprod, _, hmem⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨hmem, (Finset.mem_product.mp hprod).2⟩
  · rintro ⟨f, i⟩ hf ⟨g, j⟩ hg eq
    obtain rfl := congrArg Prod.snd eq
    have hf' := (Finset.mem_filter.mp hf).2.1
    have hg' := (Finset.mem_filter.mp hg).2.1
    have hi := hI i (Finset.mem_product.mp (Finset.mem_filter.mp hf).1).2
    obtain ⟨w, _, unique⟩ := existsUnique_affine i.1 i.2
      (affineProgressionImage f i).1 (affineProgressionImage f i).2 hi
      (mul_ne_zero hf' hi)
    have fe : f = w := unique f ⟨hf', rfl, rfl⟩
    have ge : g = w := by
      have he : affineProgressionImage f i = affineProgressionImage g i :=
        congrArg Prod.fst eq
      exact unique g ⟨hg', (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
    exact Prod.ext (fe.trans ge.symm) rfl
  · rintro ⟨a, i⟩ hai
    obtain ⟨ha, hi⟩ := Finset.mem_product.mp hai
    obtain ⟨f, ⟨hf, hs, hd⟩, _⟩ := existsUnique_affine i.1 i.2 a.1 a.2
      (hI i hi) (hT a ha)
    have e : affineProgressionImage f i = a := Prod.ext hs hd
    exact ⟨(f, i), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩, hf, e ▸ ha⟩, Prod.ext e rfl⟩

/-- Point incidences under all nonzero-slope affine maps. -/
theorem card_affine_point_witnesses {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (indices targets : Finset F) :
    (((Finset.univ : Finset (F × F)) ×ˢ indices).filter fun pair =>
      pair.1.2 ≠ 0 ∧ pair.1.1 + pair.1.2 * pair.2 ∈ targets).card =
      targets.card * (Fintype.card F - 1) * indices.card := by
  let slopes : Finset F := Finset.univ.erase 0
  have hs : slopes.card = Fintype.card F - 1 := by simp [slopes]
  rw [← hs, ← Finset.card_product, ← Finset.card_product]
  let forward (pair : (F × F) × F) :=
    ((pair.1.1 + pair.1.2 * pair.2, pair.1.2), pair.2)
  let backward (pair : (F × F) × F) :=
    ((pair.1.1 - pair.1.2 * pair.2, pair.1.2), pair.2)
  apply Finset.card_nbij' forward backward
  · rintro ⟨⟨a, d⟩, i⟩ hp
    simpa [forward, slopes, and_assoc, and_comm, and_left_comm] using hp
  · rintro ⟨⟨a, d⟩, i⟩ hp
    simpa [backward, slopes, and_assoc, and_comm, and_left_comm] using hp
  · rintro ⟨⟨a, d⟩, i⟩ _
    simp [forward, backward]
  · rintro ⟨⟨a, d⟩, i⟩ _
    simp [forward, backward]

end Erdos142PrimeAffineAverage
