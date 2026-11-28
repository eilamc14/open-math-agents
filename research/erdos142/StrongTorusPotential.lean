import Mathlib

/-! The analytic block estimate for the perspective height. The polygon geometry
supplies the midpoint order, small numerator, and primary carry hypotheses. -/

namespace Erdos142StrongTorusPotential

open Finset

/-- A quadratic perspective term in the height. -/
noncomputable def perspective (g t : ℝ) : ℝ := g^2/t

private theorem sq_div_rewrite (g t : ℝ) (ht : 0 < t) :
    t*(g/t)^2 = perspective g t := by
  unfold perspective
  field_simp

/-- The endpoint energies always control the difference of their ratios,
even when the denominator order fails at the midpoint. -/
theorem endpoint_ratio_bound {gx gz tx tz : ℝ} (htx : 1 ≤ tx) (htz : 1 ≤ tz) :
    (gx/tx-gz/tz)^2/2 ≤ perspective gx tx + perspective gz tz := by
  have hx := mul_le_mul_of_nonneg_right htx (sq_nonneg (gx/tx))
  have hz := mul_le_mul_of_nonneg_right htz (sq_nonneg (gz/tz))
  rw [one_mul, sq_div_rewrite gx tx (by linarith)] at hx
  rw [one_mul, sq_div_rewrite gz tz (by linarith)] at hz
  nlinarith only [hx, hz, sq_nonneg (gx/tx+gz/tz)]

/-- A semiconvex error in the midpoint numerator contributes an error
quadratic in the primary difference. -/
theorem ordered_perspective_gap {gx gy gz tx ty tz G D ds : ℝ}
    (hgx : 0 ≤ gx) (hgy : 0 ≤ gy) (hgz : 0 ≤ gz)
    (hGx : gx ≤ G) (hGy : gy ≤ G) (hGz : gz ≤ G) (hD : 0 ≤ D)
    (htx : 1 ≤ tx) (htz : 1 ≤ tz)
    (hnum : gy ≤ (gx+gz)/2+D*ds^2) (hdenom : (tx+tz)/2 ≤ ty) :
    (gx/tx-gz/tz)^2/2-4*G*D*ds^2 ≤
      perspective gx tx + perspective gz tz - 2*perspective gy ty := by
  let μ := (gx+gz)/2
  have hμ : 0 ≤ μ := by dsimp [μ]; linarith
  have hμG : μ ≤ G := by dsimp [μ]; linarith
  have hG : 0 ≤ G := hgy.trans hGy
  have hmean : 1 ≤ (tx+tz)/2 := by linarith
  have hty : 1 ≤ ty := hmean.trans hdenom
  have hsq : gy^2 ≤ μ^2+2*G*D*ds^2 := by
    by_cases h : gy ≤ μ
    · have hb := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ μ+gy by linarith)
      have he : 0 ≤ 2*G*D*ds^2 := by positivity
      nlinarith only [hb, he]
    · have hprod := mul_le_mul (show gy-μ ≤ D*ds^2 by dsimp [μ]; linarith)
        (show gy+μ ≤ 2*G by linarith) (show 0 ≤ gy+μ by linarith) (by positivity : 0 ≤ D*ds^2)
      nlinarith only [hprod]
  have hcost : 2*perspective gy ty ≤ (gx+gz)^2/(tx+tz)+4*G*D*ds^2 := by
    have h1 := div_le_div_of_nonneg_right hsq (show 0 ≤ ty by linarith)
    rw [add_div] at h1
    have h2 := div_le_self (show 0 ≤ 2*G*D*ds^2 by positivity) hty
    have h3 := div_le_div_of_nonneg_left (sq_nonneg μ)
      (show 0 < (tx+tz)/2 by linarith) hdenom
    have h4 : 2*(μ^2/((tx+tz)/2)) = (gx+gz)^2/(tx+tz) := by
      dsimp [μ]
      field_simp
    unfold perspective
    linarith only [h1,h2,h3,h4]
  have hid : perspective gx tx + perspective gz tz - (gx+gz)^2/(tx+tz) =
      (tx*tz/(tx+tz))*(gx/tx-gz/tz)^2 := by
    unfold perspective
    have htp : 0 < tx := by linarith
    have hzp : 0 < tz := by linarith
    field_simp
    ring
  have hweight : (1/2:ℝ) ≤ tx*tz/(tx+tz) := by
    apply (le_div_iff₀ (by linarith : 0 < tx+tz)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr htx) (sub_nonneg.mpr htz),htx,htz]
  have hweighted := mul_le_mul_of_nonneg_right hweight (sq_nonneg (gx/tx-gz/tz))
  linarith only [hcost,hid,hweighted]

/-- When the midpoint numerator is small, no denominator order is needed. -/
theorem small_perspective_gap {gx gy gz tx ty tz B ds : ℝ}
    (hgy : 0 ≤ gy) (htx : 1 ≤ tx) (hty : 1 ≤ ty) (htz : 1 ≤ tz)
    (hsmall : gy ≤ B*|ds|) :
    (gx/tx-gz/tz)^2/2-2*B^2*ds^2 ≤
      perspective gx tx + perspective gz tz - 2*perspective gy ty := by
  have hcontrol := endpoint_ratio_bound (gx := gx) (gz := gz) htx htz
  have hgy2 : gy^2 ≤ (B*|ds|)^2 := by gcongr
  rw [mul_pow, sq_abs] at hgy2
  have hyt := div_le_self (sq_nonneg gy) hty
  unfold perspective at *
  linarith only [hcontrol, hgy2,hyt]

/-- The primary quadratic and linear term, plus one perspective per active region. -/
noncomputable def blockHeight {ι : Type*} (regions : Finset ι) (quadratic linear s t : ℝ)
    (g : ι → ℝ) : ℝ :=
  quadratic*s^2+linear*s+∑ i ∈ regions, perspective (g i) t

/-- For an ordinary primary midpoint, each region has either a semiconvex
numerator with the correct denominator order, or a small numerator. A
downward primary carry of at least one pays for arbitrary midpoint terms. -/
theorem block_height_gap {ι : Type*} (regions : Finset ι)
    (gx gy gz : ι → ℝ) {sx sy sz tx ty tz G D B C L : ℝ}
    (hsy : 0 ≤ sy) (htx : 1 ≤ tx) (hty : 1 ≤ ty) (htz : 1 ≤ tz)
    (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hg : ∀ i ∈ regions, 0 ≤ gx i ∧ gx i ≤ G ∧ 0 ≤ gy i ∧ gy i ≤ G ∧ 0 ≤ gz i ∧ gz i ≤ G)
    (hC : 1+2*(regions.card:ℝ)*(4*G*D+2*B^2) ≤ C)
    (hL : 2*(regions.card:ℝ)*G^2 ≤ L)
    (hwrap : sx+sz = 2*sy ∨ 2*sy+1 ≤ sx+sz)
    (hlocal : sx+sz = 2*sy → ∀ i ∈ regions,
      (gy i ≤ (gx i+gz i)/2+D*(sx-sz)^2 ∧ (tx+tz)/2 ≤ ty) ∨ gy i ≤ B*|sx-sz|) :
    (sx-sz)^2/2 + ∑ i ∈ regions, (gx i/tx-gz i/tz)^2/2 ≤
      blockHeight regions C L sx tx gx + blockHeight regions C L sz tz gz -
        2*blockHeight regions C L sy ty gy := by
  let d := sx-sz
  let cost := 4*G*D+2*B^2
  have hcost : 0 ≤ cost := by dsimp [cost]; positivity
  have hC₁ : 1 ≤ C := by
    have hz : 0 ≤ 2*(regions.card:ℝ)*cost := by positivity
    change 1+2*(regions.card:ℝ)*cost ≤ C at hC
    linarith
  have hL₀ : 0 ≤ L := (by positivity : 0 ≤ 2*(regions.card:ℝ)*G^2).trans hL
  have hsum_sq : d^2/2 ≤ sx^2+sz^2-2*sy^2 := by
    have hss : 2*sy ≤ sx+sz := hwrap.elim (fun h => h.symm.le) (by intro h; linarith)
    have hb := mul_nonneg (show 0 ≤ sx+sz-2*sy by linarith)
      (show 0 ≤ sx+sz+2*sy by linarith)
    dsimp [d]
    nlinarith only [hb]
  have hC_sq := mul_le_mul_of_nonneg_left hsum_sq (show 0 ≤ C by linarith)
  have hw := mul_le_mul_of_nonneg_right hC₁ (show 0 ≤ d^2/2 by positivity)
  rcases hwrap with heq | hdrop
  · have hper : ∀ i ∈ regions, (gx i/tx-gz i/tz)^2/2-cost*d^2 ≤
        perspective (gx i) tx + perspective (gz i) tz - 2*perspective (gy i) ty := by
      intro i hi
      obtain ⟨hx,hxG,hy,hyG,hz,hzG⟩ := hg i hi
      rcases hlocal heq i hi with ⟨hn,ht⟩ | hs
      · have hh := ordered_perspective_gap hx hy hz hxG hyG hzG hD htx htz hn ht
        have hnneg : 0 ≤ 2*B^2*d^2 := by positivity
        change _ - 4*G*D*d^2 ≤ _ at hh
        dsimp only [cost]
        nlinarith only [hh, hnneg]
      · have hh := small_perspective_gap (gx := gx i) (gz := gz i) hy htx hty htz hs
        have hnneg : 0 ≤ 4*G*D*d^2 := by positivity
        change _ - 2*B^2*d^2 ≤ _ at hh
        dsimp only [cost]
        nlinarith only [hh, hnneg]
    have htotal := sum_le_sum hper
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at htotal
    have hpad := mul_le_mul_of_nonneg_right hC (show 0 ≤ d^2/2 by positivity)
    change (1+2*(regions.card:ℝ)*cost)*(d^2/2) ≤ _ at hpad
    have hlin : L*sx+L*sz-2*(L*sy) = 0 := by linear_combination L * heq
    unfold blockHeight
    change d^2/2 + _ ≤ _
    nlinarith only [htotal, hpad, hC_sq, hlin]
  · have hper : ∀ i ∈ regions, (gx i/tx-gz i/tz)^2/2-2*G^2 ≤
        perspective (gx i) tx + perspective (gz i) tz - 2*perspective (gy i) ty := by
      intro i hi
      have hg_i := hg i hi
      have hge := endpoint_ratio_bound (gx := gx i) (gz := gz i) htx htz
      have hgy2 : (gy i)^2 ≤ G^2 := by have := hg_i.2.2.1; have := hg_i.2.2.2.1; gcongr
      have hyt := div_le_self (sq_nonneg (gy i)) hty
      unfold perspective at *
      linarith only [hge, hgy2,hyt]
    have htotal := sum_le_sum hper
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at htotal
    have hpad := mul_le_mul_of_nonneg_left (show 1 ≤ sx+sz-2*sy by linarith) hL₀
    unfold blockHeight
    change d^2/2 + _ ≤ _
    nlinarith only [htotal,hpad,hL,hC_sq,hw]

/-- The positive part of a quadratic band has an explicit semiconvex
midpoint error. For `a ≤ b` it is supported on `[a,b]`. -/
theorem quadratic_band_midpoint (a b x y z : ℝ) (hy : x+z = 2*y) :
    max 0 ((y-a)*(b-y)) ≤
      (max 0 ((x-a)*(b-x)) + max 0 ((z-a)*(b-z)))/2 + (x-z)^2/4 := by
  have hid : (y-a)*(b-y) = ((x-a)*(b-x)+(z-a)*(b-z))/2+(x-z)^2/4 := by
    linear_combination (x+z+2*y-2*(a+b))/4 * hy
  apply max_le
  · positivity
  · rw [hid]
    gcongr <;> exact le_max_right _ _

/-- The upper-lobe width can exceed its aligned bound only by an amount
controlled by the displacement of the negative endpoint's primary coordinate. -/
theorem upper_lobe_deficit {b R G V u v : ℝ}
    (hb : 0 ≤ b) (hVG : V ≤ G) (hidentity : b*(2*R-G-V) = 1/2) :
    2*b*(R-u)-b*max 0 (V-u)-b*max 0 (G-v) ≤
      1/2-b*max 0 (u-V)+b*|v-u| := by
  have hlip : max 0 (G-u) ≤ max 0 (G-v)+|v-u| := by
    apply max_le
    · positivity
    · have h₁ := le_max_right (0:ℝ) (G-v)
      have h₂ := le_abs_self (v-u)
      linarith only [h₁,h₂]
  have hshift := mul_le_mul_of_nonneg_left hlip hb
  have halign : 2*b*(R-u)-b*max 0 (V-u)-b*max 0 (G-u) ≤
      1/2-b*max 0 (u-V) := by
    by_cases hu : u ≤ V
    · rw [max_eq_right (by linarith : 0 ≤ V-u), max_eq_right (by linarith : 0 ≤ G-u),
        max_eq_left (by linarith : u-V ≤ 0)]
      nlinarith only [hidentity]
    · rw [max_eq_left (by linarith : V-u ≤ 0), max_eq_right (by linarith : 0 ≤ u-V)]
      by_cases hGu : u ≤ G
      · rw [max_eq_right (by linarith : 0 ≤ G-u)]
        nlinarith only [hidentity]
      · rw [max_eq_left (by linarith : G-u ≤ 0)]
        nlinarith only [hidentity, mul_nonneg hb (show 0 ≤ u-G by linarith)]
  linarith only [hshift, halign]

end Erdos142StrongTorusPotential
