import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3

/-! A carry-free product bound for progression-free subsets of intervals.
See Morris, Ortega and Rué, "Counting subsets of integers free of arithmetic
configurations", Lemma 5.1 (https://arxiv.org/abs/2607.17746) for the related
general product bound. -/

namespace Erdos142BlockProduct

open Finset Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R3

/-- Place the first nonempty block at the beginning of the target interval. -/
private theorem r_mul_lower_shifted (k M N : ℕ) (hk : 3 ≤ k) :
    r k M * r k N ≤ r k ((2 * N + 1) * (M - 1) + N) := by
  have hk' : 1 < k := by omega
  obtain ⟨U, hU, hUf, hUcard⟩ := exists_maximizer hk' M
  obtain ⟨S, hS, hSf, hScard⟩ := exists_maximizer hk' N
  let B := 2 * N + 1
  have hB : 0 < B := by dsimp [B]; omega
  let pack (p : ℕ × ℕ) := B * (p.1 - 1) + p.2
  let T := (U ×ˢ S).image pack
  have digit {v : ℕ} (hv : v ∈ S) : v ≤ N := (mem_Icc.mp (hS hv)).2
  have div_pack {u v : ℕ} (hv : v < B) : (B * u + v) / B = u := by
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hv, Nat.add_zero]
  have mod_pack {u v : ℕ} (hv : v < B) : (B * u + v) % B = v := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  have digits_lt {v : ℕ} (hv : v ∈ S) : v < B := by
    have := digit hv
    dsimp [B]
    omega
  have recover {x : ℕ} (hx : x ∈ T) : x / B + 1 ∈ U ∧ x % B ∈ S := by
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have hu1 := (mem_Icc.mp (hU hu)).1
    have shift : u - 1 + 1 = u := by omega
    exact ⟨by rw [show pack (u, v) / B = u - 1 from div_pack (digits_lt hv), shift]; exact hu,
      (mod_pack (digits_lt hv)).symm ▸ hv⟩
  have hcard : T.card = U.card * S.card := by
    rw [show T = (U ×ˢ S).image pack from rfl, card_image_of_injOn, card_product]
    rintro ⟨u, v⟩ hp ⟨u', v'⟩ hp' he
    have hv := digits_lt (mem_product.mp hp).2
    have hv' := digits_lt (mem_product.mp hp').2
    change B * (u - 1) + v = B * (u' - 1) + v' at he
    have hquot := congrArg (· / B) he
    have hrem := congrArg (· % B) he
    rw [div_pack hv, div_pack hv'] at hquot
    rw [mod_pack hv, mod_pack hv'] at hrem
    have hu := (mem_Icc.mp (hU (mem_product.mp hp).1)).1
    have hu' := (mem_Icc.mp (hU (mem_product.mp hp').1)).1
    exact Prod.ext (by omega) hrem
  have hT : T ⊆ Icc 1 (B * (M - 1) + N) := by
    intro x hx
    obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have hu' := (mem_Icc.mp (hU hu)).2
    have hv' := mem_Icc.mp (hS hv)
    apply mem_Icc.mpr
    exact ⟨by simpa [pack] using Nat.le_add_left_of_le hv'.1,
      Nat.add_le_add (Nat.mul_le_mul_left B (Nat.sub_le_sub_right hu' 1)) hv'.2⟩
  have hTf : (T : Set ℕ).IsAPOfLengthFree k := by
    apply (apFree_iff hk').mpr
    rintro ⟨a, d, hd, terms⟩
    let x (i : ℕ) := a + i * d
    let q (i : ℕ) := x i / B
    let v (i : ℕ) := x i % B
    have hmem {i : ℕ} (hi : i < k) : q i + 1 ∈ U ∧ v i ∈ S := recover (terms i hi)
    have split (i : ℕ) : B * q i + v i = x i := by
      dsimp [q, v]
      rw [Nat.add_comm]
      exact Nat.mod_add_div _ _
    have midpoint (i : ℕ) (hi : i + 2 < k) : q i + q (i+2) = q (i+1) + q (i+1) := by
      have hex : x i + x (i+2) = x (i+1) + x (i+1) := by dsimp [x]; ring
      have hleft : v i + v (i+2) < B := by
        have := digit (hmem (by omega : i < k)).2
        have := digit (hmem hi).2
        dsimp [B]
        omega
      have hright : v (i+1) + v (i+1) < B := by
        have := digit (hmem (by omega : i+1 < k)).2
        dsimp [B]
        omega
      have hpack :
          B * (q i + q (i+2)) + (v i + v (i+2)) =
          B * (q (i+1) + q (i+1)) + (v (i+1) + v (i+1)) := by
        simp only [Nat.mul_add]
        calc
          _ = (B * q i + v i) + (B * q (i+2) + v (i+2)) := by ac_rfl
          _ = (B * q (i+1) + v (i+1)) + (B * q (i+1) + v (i+1)) := by
            simpa only [split] using hex
          _ = _ := by ac_rfl
      simpa only [div_pack hleft, div_pack hright] using congrArg (· / B) hpack
    let step := q 1 - q 0
    have hq01 : q 0 ≤ q 1 := Nat.div_le_div_right (by simp [x])
    have slope (i : ℕ) (hi : i+1 < k) : q (i+1) = q i + step := by
      induction i with
      | zero =>
        change q 1 = q 0 + (q 1 - q 0)
        omega
      | succ j ih =>
        have prev := ih (by omega)
        have mid := midpoint j hi
        change q (j+2) = q (j+1) + step
        omega
    have affine (i : ℕ) (hi : i < k) : q i = q 0 + i * step := by
      induction i with
      | zero => simp
      | succ j ih =>
        rw [slope j hi, ih (by omega), Nat.succ_mul, Nat.add_assoc]
    by_cases hstep : step = 0
    · apply (apFree_iff hk').mp hSf
      refine ⟨v 0, d, hd, fun i hi => ?_⟩
      have hqi : q i = q 0 := by simp [affine i hi, hstep]
      have s0 := split 0
      have si := split i
      rw [hqi] at si
      simp only [x, zero_mul, add_zero] at s0
      change B * q 0 + v i = a + i * d at si
      have hvi : v i = v 0 + i * d := by omega
      exact hvi ▸ (hmem hi).2
    · exact (apFree_iff hk').mp hUf
        ⟨q 0 + 1, step, by omega, fun i hi => by
          change q 0 + 1 + i * step ∈ U
          simpa only [affine i hi, Nat.add_right_comm] using (hmem hi).1⟩
  rw [hUcard, hScard, ← hcard]
  exact card_le_r hT hTf

/-- Extremal sets in two intervals give a progression-free set of product size. -/
theorem r_mul_lower (k M N : ℕ) (hk : 3 ≤ k) :
    r k M * r k N ≤ r k ((2 * N + 1) * M + N) :=
  (r_mul_lower_shifted k M N hk).trans <|
    r_mono (k := k) (by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)

private theorem product_of_le (k M N : ℕ) (hk : 3 ≤ k) (hMN : M ≤ N) :
    r k M * r k N ≤ 2 * r k (M * N) := by
  have hk' : 1 < k := by omega
  by_cases hM : M = 0
  · subst M
    obtain ⟨U, hU, _, hcard⟩ := exists_maximizer hk' 0
    have hUempty : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := mem_Icc.mp (hU hx)
      omega
    simp [hcard, hUempty]
  · have fit : (2 * N + 1) * (M - 1) + N ≤ 2 * (M * N) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
      simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.add_mul, one_mul]
      rw [Nat.mul_comm m N]
      omega
    have upper := r_add_le (k := k) hk' (M * N) (M * N)
    rw [← two_mul, ← two_mul] at upper
    exact (r_mul_lower_shifted k M N hk).trans <|
      (r_mono hk' fit).trans upper

/-- At the product scale, two copies of the extremal cardinality dominate the
product of the two smaller extremal cardinalities. -/
theorem two_mul_product (k s t : ℕ) (hk : 3 ≤ k) :
    r k s * r k t ≤ 2 * r k (s * t) := by
  rcases le_total s t with h | h
  · exact product_of_le k s t hk h
  · simpa only [Nat.mul_comm t s, Nat.mul_comm (r k t) (r k s)] using
      product_of_le k t s hk h

/-- An extremizer at scale M controls the relative increase when extending
an interval by h. The estimate holds for every length N satisfying fit. -/
theorem increment_product (k M N h : ℕ) (hk : 3 ≤ k) (fit : (2*h+1)*M+h ≤ N) :
    r k M * (r k (N+h) - r k N) ≤ r k N := by
  have add := r_add_le (k := k) (by omega) N h
  have mono := r_mono (k := k) (by omega) fit
  calc
    _ ≤ r k M * r k h := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := (r_mul_lower k M h hk).trans mono

end Erdos142BlockProduct
