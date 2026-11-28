import PrimeAffineAverage

/-! A finite Varnavides bound with the exact number of interval progressions
as its incidence coefficient. The window argument marks at most one vertex per edge. -/

namespace Erdos142Varnavides

open Finset Erdos142PrimeAffineAverage

/-- Mark one vertex of every forbidden edge, then erase the marked vertices. -/
theorem finite_alteration {V E : Type*} [DecidableEq V] (S : Finset V)
    (edges : Finset E) (inside : E → V → Prop)
    (nonempty : ∀ e ∈ edges, ∃ v ∈ S, inside e v) :
    ∃ T ⊆ S, S.card ≤ T.card + edges.card ∧
      ∀ e ∈ edges, ∃ v, inside e v ∧ v ∉ T := by
  classical
  have h (e : edges) : ∃ v ∈ S, inside e.1 v := nonempty _ e.2
  choose mark hm hi using h
  let removed := edges.attach.image mark
  have hremoved : removed ⊆ S := by
    intro v hv
    obtain ⟨e, _, rfl⟩ := mem_image.mp hv
    exact hm e
  refine ⟨S \ removed, sdiff_subset, ?_, ?_⟩
  · have hc : removed.card ≤ edges.card := by
      simpa [removed] using (card_image_le (s := edges.attach) (f := mark))
    have hsum := card_sdiff_add_card_eq_card hremoved
    omega
  · intro e he
    let w : edges := ⟨e, he⟩
    refine ⟨mark w, hi w, ?_⟩
    intro hw
    exact (mem_sdiff.mp hw).2 (mem_image.mpr ⟨w, mem_attach _ _, rfl⟩)

/-- Positive ordered index progressions in the interval `[1,M]`. -/
def indexProgressions (k M : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 M) ×ˢ (Icc 1 M)).filter fun ad => ad.1 + (k-1)*ad.2 ≤ M

/-- Each window can lose at most one point per progression to become progression-free. -/
theorem interval_alteration (k M R : ℕ) (hk : 2 ≤ k) (S : Finset ℕ)
    (hS : S ⊆ Icc 1 M)
    (hR : ∀ T : Finset ℕ, T ⊆ Icc 1 M →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ T) → T.card ≤ R) :
    S.card ≤ R + ((indexProgressions k M).filter fun ad =>
      ∀ i : Fin k, ad.1+i.val*ad.2 ∈ S).card := by
  classical
  let edges := (indexProgressions k M).filter fun ad =>
    ∀ i : Fin k, ad.1+i.val*ad.2 ∈ S
  let inside (ad : ℕ × ℕ) (v : ℕ) := ∃ i : Fin k, v = ad.1+i.val*ad.2
  have hmark : ∀ e ∈ edges, ∃ v ∈ S, inside e v := by
    intro e he
    let i : Fin k := ⟨0, by omega⟩
    exact ⟨_, (mem_filter.mp he).2 i, i, rfl⟩
  obtain ⟨T, hTS, hcard, hall⟩ := finite_alteration S edges inside hmark
  have hf : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ T := by
    rintro ⟨a,d,hd,hAP⟩
    have ha : a ∈ Icc 1 M := hS (hTS (by simpa using hAP 0 (by omega)))
    have had : a+d ∈ Icc 1 M := hS (hTS (by simpa using hAP 1 (by omega)))
    have hdI : d ∈ Icc 1 M := mem_Icc.mpr ⟨hd, (Nat.le_add_left d a).trans (mem_Icc.mp had).2⟩
    have hlast : a+(k-1)*d ∈ Icc 1 M := hS (hTS (hAP (k-1) (by omega)))
    have he : (a,d) ∈ edges := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hdI⟩, (mem_Icc.mp hlast).2⟩,
        fun i => hTS (hAP i.val i.isLt)⟩
    obtain ⟨_,⟨i,rfl⟩,hn⟩ := hall (a,d) he
    exact hn (hAP i.val i.isLt)
  exact hcard.trans (Nat.add_le_add_right (hR T (hTS.trans hS) hf) _)

theorem card_indexed_affine_witnesses {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {J : Type*} [DecidableEq J] (indices : Finset J) (targets : Finset (F × F))
    (params : J → F × F) (hI : ∀ z ∈ indices, (params z).2 ≠ 0)
    (hT : ∀ z ∈ targets, z.2 ≠ 0) :
    (((Finset.univ : Finset (F × F)) ×ˢ indices).filter fun pair =>
      pair.1.2 ≠ 0 ∧ affineProgressionImage pair.1 (params pair.2) ∈ targets).card =
      targets.card * indices.card := by
  let image (pair : (F × F) × J) :=
    (affineProgressionImage pair.1 (params pair.2), pair.2)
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
    obtain ⟨w, _, unique⟩ := existsUnique_affine (params i).1 (params i).2
      (affineProgressionImage f (params i)).1 (affineProgressionImage f (params i)).2 hi
      (mul_ne_zero hf' hi)
    have fe : f = w := unique f ⟨hf', rfl, rfl⟩
    have ge : g = w := by
      have he : affineProgressionImage f (params i) = affineProgressionImage g (params i) :=
        congrArg Prod.fst eq
      exact unique g ⟨hg', (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
    exact Prod.ext (fe.trans ge.symm) rfl
  · rintro ⟨a, i⟩ hai
    obtain ⟨ha, hi⟩ := Finset.mem_product.mp hai
    obtain ⟨f, ⟨hf, hs, hd⟩, _⟩ := existsUnique_affine (params i).1 (params i).2 a.1 a.2
      (hI i hi) (hT a ha)
    have e : affineProgressionImage f (params i) = a := Prod.ext hs hd
    exact ⟨(f, i), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩, hf, e ▸ ha⟩, Prod.ext e rfl⟩


/-- Exact incidence coefficient for the finite cyclic Varnavides bound. -/
theorem sharp_varnavides (k M p R : ℕ) (hp : p.Prime) :
    have : NeZero p := ⟨hp.ne_zero⟩
    2 ≤ k → M < p → ∀ A : Finset (ZMod p),
      (∀ T : Finset ℕ, T ⊆ Icc 1 M →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ T) → T.card ≤ R) →
      (p-1)*M*A.card ≤ (p-1)*p*R + (indexProgressions k M).card *
        ((univ : Finset (ZMod p × ZMod p)).filter fun u =>
          u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p)*u.2 ∈ A).card := by
  classical
  dsimp only
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  intro hk hMp A hR
  let I := Icc 1 M
  let L := indexProgressions k M
  let affine := (univ : Finset (ZMod p × ZMod p)).filter (fun f => f.2 ≠ 0)
  let present (f : ZMod p × ZMod p) (i : ℕ) : Prop := f.1+(i:ZMod p)*f.2 ∈ A
  let window (f : ZMod p × ZMod p) := I.filter (present f)
  let targets := (univ : Finset (ZMod p × ZMod p)).filter fun u =>
    u.2 ≠ 0 ∧ ∀ i : Fin k, u.1+(i.val:ZMod p)*u.2 ∈ A
  let params (ad : ℕ × ℕ) : ZMod p × ZMod p := (ad.1,ad.2)
  have hparams : ∀ ad ∈ L, (params ad).2 ≠ 0 := by
    intro ad ha
    have hd := mem_Icc.mp (mem_product.mp (mem_filter.mp ha).1).2
    exact cast_step_ne_zero p ad.2 hd.1 (hd.2.trans_lt hMp)
  have htarget : ∀ t ∈ targets, t.2 ≠ 0 := fun _ ht => (mem_filter.mp ht).2.1
  have hI : I.card = M := by simp [I]
  have hAff : affine.card = p*(p-1) := by
    have he : affine = (univ : Finset (ZMod p)) ×ˢ (univ.erase 0) := by
      ext f
      simp [affine]
    simp [he, ZMod.card]
  have hpoints (i : ℕ) : (affine.filter (fun f => present f i)).card = A.card*(p-1) := by
    let slopes : Finset (ZMod p) := univ.erase 0
    have hs : slopes.card = p-1 := by simp [slopes, ZMod.card]
    rw [← hs, ← card_product]
    let forward (f : ZMod p × ZMod p) := (f.1+(i:ZMod p)*f.2, f.2)
    let backward (g : ZMod p × ZMod p) := (g.1-(i:ZMod p)*g.2, g.2)
    apply card_nbij' forward backward
    · intro f hf
      simpa [forward, slopes, present, affine, and_comm] using hf
    · intro g hg
      simpa [backward, slopes, present, affine, and_comm] using hg
    · rintro ⟨x,d⟩ _
      simp [forward,backward]
    · rintro ⟨x,d⟩ _
      simp [forward,backward]
  have hsum : ∑ f ∈ affine, (window f).card = A.card*(p-1)*M := by
    calc
      ∑ f ∈ affine, (window f).card = ∑ f ∈ affine, ∑ i ∈ I, if present f i then 1 else 0 := by
        apply sum_congr rfl
        intro f _
        rw [← sum_filter]
        simp [window]
      _ = ∑ i ∈ I, ∑ f ∈ affine, if present f i then 1 else 0 := sum_comm
      _ = ∑ _i ∈ I, A.card*(p-1) := by
        apply sum_congr rfl
        intro i _
        rw [← sum_filter]
        simpa using hpoints i
      _ = _ := by simp [hI, Nat.mul_comm]
  let valid (f : ZMod p × ZMod p) (ad : ℕ × ℕ) : Prop :=
    ∀ i : Fin k, ad.1+i.val*ad.2 ∈ window f
  have hvalid (f : ZMod p × ZMod p) (hf : f.2 ≠ 0) (ad : ℕ × ℕ) (ha : ad ∈ L) :
      valid f ad ↔ affineProgressionImage f (params ad) ∈ targets := by
    obtain ⟨hprod, hlast⟩ := mem_filter.mp ha
    have hstart := (mem_Icc.mp (mem_product.mp hprod).1).1
    have hin (i : Fin k) : ad.1+i.val*ad.2 ∈ I := by
      apply mem_Icc.mpr
      exact ⟨hstart.trans (Nat.le_add_right _ _), (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (by omega : i.val ≤ k-1)) _).trans hlast⟩
    have heq (i : Fin k) : f.1 + ((ad.1+i.val*ad.2 : ℕ) : ZMod p)*f.2 =
      (affineProgressionImage f (params ad)).1 + (i.val : ZMod p) *
        (affineProgressionImage f (params ad)).2 := by
      simp only [affineProgressionImage, params, Nat.cast_add, Nat.cast_mul]
      ring
    simp only [valid, targets, mem_filter, mem_univ, true_and, window, present]
    constructor
    · intro h
      refine ⟨mul_ne_zero hf (hparams _ ha), ?_⟩
      intro i
      rw [← heq]
      exact (h i).2
    · rintro ⟨_, h⟩ i
      exact ⟨hin i, by rw [heq]; exact h i⟩
  have hinc : ∑ f ∈ affine, (L.filter (valid f)).card = targets.card*L.card := by
    rw [← card_indexed_affine_witnesses L targets params hparams htarget]
    rw [card_filter, sum_product]
    simp only [affine, sum_filter]
    apply sum_congr rfl
    intro f _
    by_cases hf : f.2 ≠ 0
    · rw [if_pos hf, card_filter]
      apply sum_congr rfl
      intro ad ha
      by_cases hv : valid f ad
      · rw [if_pos hv, if_pos ⟨hf, (hvalid f hf ad ha).mp hv⟩]
      · rw [if_neg hv, if_neg (fun ht => hv ((hvalid f hf ad ha).mpr ht.2))]
    · simp [hf]
  have htotal : ∑ f ∈ affine, (window f).card ≤
      ∑ f ∈ affine, (R + (L.filter (valid f)).card) := by
    apply sum_le_sum
    intro f _
    exact interval_alteration k M R hk (window f) (filter_subset _ _) hR
  rw [hsum, sum_add_distrib, hinc] at htotal
  simpa [hAff, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, L, targets] using htotal


/-- The equivalent form with the window excess truncated at zero. -/
theorem sharp_varnavides_excess (k M p R : ℕ) (hp : p.Prime) :
    have : NeZero p := ⟨hp.ne_zero⟩
    2 ≤ k → M < p → ∀ A : Finset (ZMod p),
      (∀ T : Finset ℕ, T ⊆ Icc 1 M →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ T) → T.card ≤ R) →
      (p-1)*(M*A.card-p*R) ≤ (indexProgressions k M).card *
        ((univ : Finset (ZMod p × ZMod p)).filter fun u =>
          u.2 ≠ 0 ∧ ∀ i : Fin k, u.1 + (i.val : ZMod p)*u.2 ∈ A).card := by
  dsimp only
  let : NeZero p := ⟨hp.ne_zero⟩
  intro hk hMp A hR
  rw [Nat.mul_sub_left_distrib, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.sub_le_of_le_add (by
    rw [Nat.add_comm]
    exact sharp_varnavides k M p R hp hk hMp A hR)

end Erdos142Varnavides
