import Mathlib

/-!
# A 44-point digit block for three-term progressions in powers of F₁₁²

The search started with @Deldor14's 43-point block in LeftToSolve note #139118.
The non-midpoint digit construction follows Elsholtz, Proske and Sauermann,
https://arxiv.org/abs/2401.12802. The finite-field statements below are
auxiliary to the integer interval problem Erdős #142.
-/

namespace MidpointBlock

/-- A largest height-sum level in a Cartesian power of a strictly convex digit set. -/
theorem lift_block {G : Type*} [AddCommGroup G] [DecidableEq G] {q H : ℕ}
    (d : Fin q ↪ G) (h : Fin q → ℕ) (bounded : ∀ x, h x ≤ H)
    (convex : ∀ x y z, d x + d z = d y + d y →
      x = y ∧ y = z ∨ h y + h y < h x + h z) (m : ℕ) :
    ∃ A : Finset (Fin m → G), ThreeAPFree (A : Set (Fin m → G)) ∧
      q ^ m ≤ (m * H + 1) * A.card := by
  classical
  let total (x : Fin m → Fin q) := ∑ i, h (x i)
  let level (v : ℕ) := Finset.univ.filter fun x : Fin m → Fin q => total x = v
  let levels := Finset.range (m * H + 1)
  have bound (x : Fin m → Fin q) : total x ∈ levels := by
    apply Finset.mem_range.mpr
    have : total x ≤ ∑ _i : Fin m, H := Finset.sum_le_sum fun i _ => bounded (x i)
    simpa [Nat.lt_succ_iff] using this
  obtain ⟨v, _, hv⟩ := levels.exists_max_image (fun k => (level k).card)
    (⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)
  let encode : (Fin m → Fin q) ↪ (Fin m → G) :=
    ⟨fun x i => d (x i), fun _ _ eq => funext fun i => d.injective (congrFun eq i)⟩
  refine ⟨(level v).map encode, ?_, ?_⟩
  · intro a ha b hb c hc eq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hc
    have hxy : x = y := by
      by_contra ne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
      have local_rule (i : Fin m) := convex (x i) (y i) (z i) (congrFun eq i)
      have weak (i : Fin m) : h (y i) + h (y i) ≤ h (x i) + h (z i) := by
        rcases local_rule i with ⟨h1, h2⟩ | hlt
        · rw [h1, h2]
        · exact hlt.le
      have strict := (local_rule j).resolve_left fun both => hj both.1
      have lt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => weak i)
        ⟨j, Finset.mem_univ _, strict⟩
      simp only [Finset.sum_add_distrib] at lt
      have tx := (Finset.mem_filter.mp hx).2
      have ty := (Finset.mem_filter.mp hy).2
      have tz := (Finset.mem_filter.mp hz).2
      change total y + total y < total x + total z at lt
      omega
    rw [hxy]
  · rw [Finset.card_map]
    have partition := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Fin m → Fin q)) levels total
    have all_words : (Finset.univ.filter fun x : Fin m → Fin q => total x ∈ levels) =
        Finset.univ := Finset.filter_true_of_mem fun x _ => bound x
    rw [all_words] at partition
    calc
      q ^ m = ∑ t ∈ levels, (level t).card := by simpa [level] using partition.symm
      _ ≤ ∑ _t ∈ levels, (level v).card := Finset.sum_le_sum hv
      _ = _ := by simp [levels]


open Finset

private def score {q m : ℕ} (h : Fin q → ℤ) (x : Fin m → Fin q) : ℤ := ∑ i, h (x i)

private lemma split_sum {q m : ℕ} (h : Fin q → ℤ) (f : ℤ → ℤ) :
    (∑ x : Fin (m+1) → Fin q, f (score h x)) =
    ∑ a : Fin q, ∑ x : Fin m → Fin q, f (h a + score h x) := by
  rw [← Fintype.sum_prod_type (fun p : Fin q × (Fin m → Fin q) => f (h p.1 + score h p.2))]
  symm
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m+1) => Fin q))
  rintro ⟨a,x⟩
  simp [score, Fin.sum_univ_succ]

/-- The first two moments of the sum of independent, centered digit heights,
written as integer sums so the estimate can be verified by the kernel. -/
private theorem moments {q : ℕ} (h : Fin q → ℤ) (mean : ∑ a, h a = 0) (m : ℕ) :
    (∑ x : Fin m → Fin q, score h x) = 0 ∧
      (q : ℤ) * (∑ x : Fin m → Fin q, score h x ^ 2) =
        (q : ℤ) ^ m * m * ∑ a, h a ^ 2 := by
  induction m with
  | zero => simp [score]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · rw [split_sum h (fun x => x)]
      simp [Finset.sum_add_distrib, ih1, ← Finset.mul_sum, mean]
    · rw [split_sum h (fun t => t ^ 2)]
      simp_rw [add_sq, Finset.sum_add_distrib]
      simp [← Finset.mul_sum, ih1]
      linear_combination (q : ℤ) * ih2

/-- A purely finite second-moment pigeonhole bound. At least three quarters
of all words have height sum in the indicated window. -/
private theorem popular_height {q : ℕ} (hq : 0 < q) (h : Fin q → ℤ)
    (mean : ∑ a, h a = 0) (m R : ℕ) (hR : 0 < R)
    (wide : 4 * (m : ℤ) * (∑ a, h a ^ 2) ≤ (q : ℤ) * (R : ℤ) ^ 2) :
    ∃ v : ℤ, 3 * q^m ≤ 4 * (2*R+1) *
        (Finset.univ.filter fun x : Fin m → Fin q => score h x = v).card := by
  classical
  let window : Finset ℤ := Icc (-(R : ℤ)) R
  let bad := Finset.univ.filter (fun x : Fin m → Fin q => score h x ∉ window)
  have outside (x : Fin m → Fin q) (hx : x ∈ bad) : (R : ℤ)^2 ≤ score h x ^ 2 := by
    have := (Finset.mem_filter.mp hx).2
    simp only [window, Finset.mem_Icc, not_and_or, not_le] at this
    rcases this with hl | hr
    · nlinarith [mul_nonneg (show 0 ≤ -score h x - R by omega)
        (show 0 ≤ -score h x + R by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ score h x - R by omega)
        (show 0 ≤ score h x + R by omega)]
  have raw : (bad.card : ℤ) * (R : ℤ)^2 ≤ ∑ x : Fin m → Fin q, score h x ^ 2 := by
    calc
      _ = ∑ _x ∈ bad, (R : ℤ)^2 := by simp
      _ ≤ ∑ x ∈ bad, score h x^2 := Finset.sum_le_sum outside
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  have second := (moments h mean m).2
  have scale : (4 * (bad.card : ℤ)) * ((q : ℤ) * (R : ℤ)^2) ≤
      (q : ℤ)^m * ((q : ℤ) * (R : ℤ)^2) := by
    have h1 := mul_le_mul_of_nonneg_left raw (show 0 ≤ (4 : ℤ) * q by positivity)
    have h2 := mul_le_mul_of_nonneg_left wide (show 0 ≤ (q : ℤ)^m by positivity)
    linarith only [h1, h2, second]
  have small : 4 * bad.card ≤ q^m := by
    exact_mod_cast (le_of_mul_le_mul_right scale (show 0 < (q : ℤ) * (R : ℤ)^2 by positivity))
  let good := Finset.univ.filter fun x : Fin m → Fin q => score h x ∈ window
  have split : good.card + bad.card = q^m := by
    simpa [good, bad] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → Fin q))) (fun x => score h x ∈ window)
  have mass : 3 * q^m ≤ 4 * good.card := by omega
  let count (v : ℤ) := (Finset.univ.filter fun x : Fin m → Fin q => score h x = v).card
  obtain ⟨v, _, hv⟩ := window.exists_max_image count
    (⟨0, Finset.mem_Icc.mpr (by constructor <;> omega)⟩)
  refine ⟨v, ?_⟩
  have length : window.card = 2*R+1 := by
    rw [show window = _ from rfl, Int.card_Icc]
    omega
  have bound : good.card ≤ (2*R+1) * count v := by
    calc
      good.card = ∑ t ∈ window, count t :=
        (Finset.sum_card_fiberwise_eq_card_filter Finset.univ window (score h)).symm
      _ ≤ ∑ _t ∈ window, count v := Finset.sum_le_sum hv
      _ = _ := by simp [length]
  simpa [count, Nat.mul_assoc] using mass.trans (Nat.mul_le_mul_left 4 bound)


/-- A centered height with small second moment gives a square-root loss in the
number of coordinate pairs when a level set is lifted to the group power. -/
theorem lift_concentrated {G : Type*} [AddCommGroup G] [DecidableEq G] {q : ℕ}
    (hq : 0 < q) (d : Fin q ↪ G) (h : Fin q → ℤ) (mean : ∑ a, h a = 0)
    (convex : ∀ x y z, d x + d z = d y + d y →
      x = y ∧ y = z ∨ h y + h y < h x + h z) (m R : ℕ) (hR : 0 < R)
    (wide : 4 * (m : ℤ) * (∑ a, h a ^ 2) ≤ (q : ℤ) * (R : ℤ) ^ 2) :
    ∃ A : Finset (Fin m → G), ThreeAPFree (A : Set (Fin m → G)) ∧
      3 * q ^ m ≤ 4 * (2*R+1) * A.card := by
  classical
  let level (v : ℤ) := Finset.univ.filter fun x : Fin m → Fin q => score h x = v
  obtain ⟨v, hv⟩ := popular_height hq h mean m R hR wide
  let encode : (Fin m → Fin q) ↪ (Fin m → G) :=
    ⟨fun x i => d (x i), fun _ _ eq => funext fun i => d.injective (congrFun eq i)⟩
  refine ⟨(level v).map encode, ?_, ?_⟩
  · intro a ha b hb c hc eq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hc
    have hxy : x = y := by
      by_contra ne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
      have local_rule (i : Fin m) := convex (x i) (y i) (z i) (congrFun eq i)
      have weak (i : Fin m) : h (y i) + h (y i) ≤ h (x i) + h (z i) := by
        rcases local_rule i with ⟨h1, h2⟩ | hlt
        · rw [h1, h2]
        · exact hlt.le
      have strict := (local_rule j).resolve_left fun both => hj both.1
      have lt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => weak i)
        ⟨j, Finset.mem_univ _, strict⟩
      simp only [Finset.sum_add_distrib] at lt
      have tx := (Finset.mem_filter.mp hx).2
      have ty := (Finset.mem_filter.mp hy).2
      have tz := (Finset.mem_filter.mp hz).2
      change score h y + score h y < score h x + score h z at lt
      omega
    rw [hxy]
  · simpa [level] using hv

namespace F11

abbrev Plane := ZMod 11 × ZMod 11

/-- The two field coordinates and the integer height of each digit. -/
private def table : Array (ZMod 11 × ZMod 11 × ℕ) :=
  #[(1, 10, 33), (2, 0, 23), (2, 1, 25264), (2, 7, 2538),
    (2, 9, 72), (2, 10, 21), (3, 0, 6), (3, 1, 16),
    (3, 7, 8848), (3, 8, 285), (3, 9, 25), (3, 10, 11),
    (4, 0, 0), (4, 1, 0), (4, 2, 13), (4, 8, 1276),
    (4, 9, 15), (4, 10, 5), (5, 0, 0), (5, 1, 1),
    (5, 2, 5), (5, 3, 12), (5, 9, 7), (5, 10, 2),
    (6, 1, 18), (6, 2, 14), (6, 3, 13), (6, 4, 23),
    (6, 8, 12), (6, 9, 17), (7, 2, 56), (7, 3, 47),
    (7, 4, 51), (7, 7, 73), (7, 8, 50), (7, 9, 48),
    (8, 1, 12639), (8, 2, 424), (8, 3, 96), (8, 7, 5006),
    (8, 8, 91), (9, 2, 5060), (9, 3, 148), (9, 8, 779)]

private def point (i : Fin 44) : Plane := ((table[i.val]!).1, (table[i.val]!).2.1)
private def height (i : Fin 44) : ℕ := (table[i.val]!).2.2

private theorem distinct_points : ∀ i j : Fin 44, point i = point j → i = j := by
  decide +kernel

private theorem height_bound : ∀ i, height i ≤ 25264 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem strict_midpoints : ∀ x y z, point x + point z = point y + point y →
    x = y ∧ y = z ∨ height y + height y < height x + height z := by
  decide +kernel

/-- For every number of coordinate pairs there is a progression-free set
of size at least 44^m / (25264m + 1). -/
theorem progression_free (m : ℕ) :
    ∃ A : Finset (Fin m → Plane), ThreeAPFree (A : Set (Fin m → Plane)) ∧
      44 ^ m ≤ (m * 25264 + 1) * A.card :=
  lift_block ⟨point, fun _ _ => distinct_points _ _⟩ height height_bound strict_midpoints m


/-- An integer-centered convex height for the same 44 digits. -/
private def centeredTable : Array ℤ := #[-556, -560, 9396, 432, -541, -562, -566, -563,
    2921, -457, -553, -566, -569, -568, -565, -66,
    -564, -568, -570, -570, -568, -565, -567, -569,
    -562, -564, -565, -560, -565, -563, -547, -550,
    -549, -541, -549, -550, 4416, -402, -531, 1542,
    -530, 1427, -511, -262]
private def centered (i : Fin 44) : ℤ := centeredTable[i.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem centered_midpoints : ∀ x y z, point x + point z = point y + point y →
    x = y ∧ y = z ∨ centered y + centered y < centered x + centered z := by
  decide +kernel

/-- A progression-free set of order 44^m / √m in (F₁₁²)^m,
with an explicit constant valid for every m, including zero. -/
theorem progression_free_sqrt (m : ℕ) :
    ∃ A : Finset (Fin m → Plane), ThreeAPFree (A : Set (Fin m → Plane)) ∧
      3 * 44 ^ m ≤ 4 * (2 * (3464 * (m.sqrt+1))+1) * A.card := by
  apply lift_concentrated (by decide) ⟨point, fun _ _ => distinct_points _ _⟩ centered
    (by decide +kernel) centered_midpoints m _ (by positivity)
  have moment : ∑ a, centered a ^ 2 = 131926896 := by decide +kernel
  rw [moment]
  have bound : (m : ℤ) ≤ ((m.sqrt : ℤ)+1)^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' m).le
  push_cast
  nlinarith [sq_nonneg ((m.sqrt : ℤ)+1)]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- All residues except (4,2) are sums of two distinct digits. -/
theorem restricted_pair_sums : ∀ v : Plane,
    (∃ i j : Fin 44, i ≠ j ∧ point i + point j = v) ↔ v ≠ (4,2) := by
  decide +kernel

/-- A strict midpoint height on two layers. The common endpoint layer is
indexed by s and the midpoint layer by t. When the layers differ, u is
the carry between them, with sign determined by the midpoint layer. -/
def LayerHeight {ι G : Type*} [AddCommGroup G] (digit : ι → G) (u : G)
    (h : ι → Bool → ℝ) : Prop :=
  ∀ i j k s t, digit i ≠ digit k →
    digit i + digit k = digit j + digit j +
      (if s = t then 0 else if t then u else -u) →
    h j t + h j t < h i s + h k s

/-- If the missing restricted sums contain no two elements differing by u,
every point in the two layers is the midpoint of a pair of distinct points. -/
theorem no_layer_height {ι G : Type*} [Fintype ι] [Nonempty ι] [AddCommGroup G]
    (digit : ι → G) (u : G)
    (cover : ∀ v : G, ∀ w ∈ ({u,-u} : Set G),
      ∃ i k, digit i ≠ digit k ∧ (digit i+digit k=v ∨ digit i+digit k=v+w)) :
    ¬ ∃ h, LayerHeight digit u h := by
  classical
  rintro ⟨h, hh⟩
  obtain ⟨⟨j,t⟩, _, hmax⟩ := Finset.univ.exists_max_image
    (fun p : ι × Bool => h p.1 p.2) Finset.univ_nonempty
  have impossible (i k : ι) (s : Bool) (hi : h j t + h j t < h i s + h k s) : False := by
    have h1 := hmax (i,s) (Finset.mem_univ _)
    have h2 := hmax (k,s) (Finset.mem_univ _)
    dsimp at h1 h2
    linarith
  let w := if t then u else -u
  have hw : w ∈ ({u,-u} : Set G) := by cases t <;> simp [w]
  obtain ⟨i,k,hik,hik' | hik'⟩ := cover (digit j+digit j) w hw
  · exact impossible i k t (hh i j k t t hik (by simpa using hik'))
  · exact impossible i k (!t) (hh i j k (!t) t hik (by cases t <;> simpa [w] using hik'))

/-- An invertible additive change of basis and a translation of the 44 digits
still leave exactly one missing restricted sum. Every nonzero carry is blocked. -/
theorem affine_block_no_layer_height (A : Plane ≃+ Plane) (b u : Plane) (hu : u ≠ 0) :
    ¬ ∃ h, LayerHeight (fun i => A (point i)+b) u h := by
  apply no_layer_height
  intro v w hw
  have hw' : w ≠ 0 := by
    rcases hw with he | he
    · simpa [he] using hu
    · have : w = -u := he
      simpa [this] using hu
  let missing := A (4,2)+b+b
  have hit (z : Plane) (hz : z ≠ missing) :
      ∃ i k, A (point i)+b ≠ A (point k)+b ∧ A (point i)+b+(A (point k)+b)=z := by
    let v' := A.symm (z-(b+b))
    have hv : v' ≠ (4,2) := by
      intro e
      have eq := congrArg A e
      change A (A.symm (z-(b+b))) = A (4,2) at eq
      rw [A.apply_symm_apply] at eq
      apply hz
      dsimp [missing]
      rw [← eq]
      abel
    obtain ⟨i,k,hik,hs⟩ := (restricted_pair_sums v').mpr hv
    refine ⟨i,k,fun e => hik (distinct_points _ _ (A.injective (add_right_cancel e))),?_⟩
    calc
      _ = A (point i+point k)+(b+b) := by rw [map_add]; abel
      _ = z := by rw [hs]; dsimp [v']; simp
  by_cases hv : v = missing
  · have hshift : v+w ≠ missing := by
      rw [← hv]
      simpa using hw'
    obtain ⟨i,k,ne,he⟩ := hit (v+w) hshift
    exact ⟨i,k,ne,Or.inr he⟩
  · obtain ⟨i,k,ne,he⟩ := hit v hv
    exact ⟨i,k,ne,Or.inl he⟩

end F11

end MidpointBlock
