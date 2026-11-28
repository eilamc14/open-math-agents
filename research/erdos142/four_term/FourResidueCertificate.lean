import FourCertificate
import FourDigit

/-! Specialize the generic shell certificate to the exact two-arc digit energies. -/

namespace Erdos142FourCertificate

open Finset Erdos142FourArc Erdos142FourDigit
open scoped BigOperators

/-- The normalized representative of a digit on an affine index line. -/
noncomputable def digitPoint {q : ℕ} (a slope : ZMod q) (index : ℕ) : ℝ :=
  ((a+(index : ZMod q)*slope).val : ℝ)/(q : ℝ)

/-- Affine digit lines with a verified integer short-vector exclusion
produce a certified lower bound for the pinned interval extremal function. -/
theorem residue_window_card_le_r {ι : Type*} (I : Finset ι) (N : ℕ)
    (q : ι → ℕ) (base slope : (i : ι) → ZMod (q i)) (Q m : ℕ)
    (lower width : ℝ) (hq : ∀ i ∈ I, 0 < q i ∧ q i ≤ Q)
    (hwidth : 2*width*(Q : ℝ)^2 ≤ (m : ℝ))
    (noShort : ∀ d : ℕ, 0 < d → d < N →
      m < ∑ i ∈ I, (stepDistance ((d : ZMod (q i))*slope i))^2) :
    (windowSet I N (fun i n => InArcs (digitPoint (base i) (slope i) n))
      (fun i n => height (digitPoint (base i) (slope i) n)) lower width).card ≤
      Erdos142.r 4 N := by
  let stepSq (i : ι) (d : ℕ) :=
    ((stepDistance ((d : ZMod (q i))*slope i) : ℝ)/(q i : ℝ))^2
  apply windowSet_card_le_r I N _ _ stepSq lower width
  · intro i hi a d ha
    let : NeZero (q i) := ⟨(hq i hi).1.ne'⟩
    let x := base i+(a : ZMod (q i))*slope i
    let t := (d : ZMod (q i))*slope i
    have heq (j : ℕ) : x+(j : ZMod (q i))*t =
        base i+((a+j*d : ℕ) : ZMod (q i))*slope i := by
      dsimp [x,t]
      push_cast
      ring
    have hfit (j : Fin 4) : InArcs (((x+(j.val : ZMod (q i))*t).val : ℝ)/(q i : ℝ)) := by
      rw [heq]
      exact ha j
    have h := zmod_energy x t hfit
    dsimp at h
    have hreal : (4 : ℝ)*(stepDistance t : ℝ)^2 ≤
        (digitHeight (q i) (x+(0 : ZMod (q i))*t).val : ℝ) +
        (digitHeight (q i) (x+(3 : ZMod (q i))*t).val : ℝ) -
        (digitHeight (q i) (x+(1 : ZMod (q i))*t).val : ℝ) -
        (digitHeight (q i) (x+(2 : ZMod (q i))*t).val : ℝ) := by
      exact_mod_cast h
    simp only [digitHeight_cast (hq i hi).1] at hreal
    have qpos : (0:ℝ) < q i := by exact_mod_cast (hq i hi).1
    have hdiv : (4*(stepDistance t : ℝ)^2) / (4*(q i : ℝ)^2) ≤
        height (((x+(0 : ZMod (q i))*t).val : ℝ)/(q i : ℝ)) +
        height (((x+(3 : ZMod (q i))*t).val : ℝ)/(q i : ℝ)) -
        height (((x+(1 : ZMod (q i))*t).val : ℝ)/(q i : ℝ)) -
        height (((x+(2 : ZMod (q i))*t).val : ℝ)/(q i : ℝ)) := by
      apply (div_le_iff₀ (by positivity : 0 < 4*(q i : ℝ)^2)).mpr
      linarith only [hreal]
    have hquot : (4*(stepDistance t : ℝ)^2) / (4*(q i : ℝ)^2) =
        ((stepDistance t : ℝ)/(q i : ℝ))^2 := by
      rw [div_pow]
      field_simp
    rw [hquot] at hdiv
    have h0 := heq 0
    have h1 := heq 1
    have h2 := heq 2
    have h3 := heq 3
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero]
      at h0 h1 h2 h3
    simp only [zero_mul, add_zero, one_mul] at hdiv
    rw [h1, h2, h3, h0] at hdiv
    simpa [stepSq, digitPoint, t] using hdiv
  · intro d hd hdN
    exact short_real_of_integer I q
      (fun i => stepDistance ((d : ZMod (q i))*slope i)) Q m width hq hwidth
      (noShort d hd hdN)

/-- Natural remainder form of a digit point. -/
noncomputable def natPoint (q base slope index : ℕ) : ℝ :=
  (((base+index*slope)%q : ℕ) : ℝ)/(q:ℝ)

/-- Integer circular distance used by the external CRT checker. -/
def natStepDistance (q slope d : ℕ) : ℕ :=
  min ((2*d*slope)%q) (q-(2*d*slope)%q)

theorem digitPoint_natCast (q base slope index : ℕ) :
    digitPoint (base : ZMod q) (slope : ZMod q) index = natPoint q base slope index := by
  unfold digitPoint natPoint
  rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]

theorem stepDistance_natCast (q slope d : ℕ) :
    stepDistance ((d : ZMod q)*(slope : ZMod q)) = natStepDistance q slope d := by
  unfold stepDistance natStepDistance
  rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast, ← two_mul]
  ring_nf

/-- Fully natural-number input form for a CRT slope verification. -/
theorem natural_window_card_le_r {ι : Type*} (I : Finset ι) (N : ℕ)
    (q base slope : ι → ℕ) (Q m : ℕ)
    (lower width : ℝ) (hq : ∀ i ∈ I, 0 < q i ∧ q i ≤ Q)
    (hwidth : 2*width*(Q : ℝ)^2 ≤ (m : ℝ))
    (noShort : ∀ d : ℕ, 0 < d → d < N →
      m < ∑ i ∈ I, (natStepDistance (q i) (slope i) d)^2) :
    (windowSet I N (fun i n => InArcs (natPoint (q i) (base i) (slope i) n))
      (fun i n => height (natPoint (q i) (base i) (slope i) n)) lower width).card ≤
      Erdos142.r 4 N := by
  simpa only [digitPoint_natCast] using
    residue_window_card_le_r I N q (fun i => (base i : ZMod (q i)))
      (fun i => (slope i : ZMod (q i))) Q m lower width hq hwidth (by
        simpa only [stepDistance_natCast] using noShort)

/-- Arc membership using only natural-number comparisons. -/
def integerArc (q x : ℕ) : Prop :=
  (0 < x ∧ 9*x < 2*q) ∨ (4*q < 9*x ∧ 9*x < 7*q)

instance (q x : ℕ) : Decidable (integerArc q x) := by
  unfold integerArc
  infer_instance

theorem integerArc_iff {q x : ℕ} (hq : 0 < q) :
    integerArc q x ↔ InArcs ((x : ℝ)/(q : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  unfold integerArc InArcs
  have ha : (0 < x) ↔ 0 < (x : ℝ)/(q : ℝ) := by
    rw [lt_div_iff₀ hqR, zero_mul]
    exact_mod_cast (Iff.rfl : 0 < x ↔ 0 < x)
  have hb : (9*x < 2*q) ↔ (x : ℝ)/(q : ℝ) < 2/9 := by
    rw [div_lt_iff₀ hqR]
    constructor
    · intro h
      have hh : (9 : ℝ)*x < 2*q := by exact_mod_cast h
      linarith
    · intro h
      exact_mod_cast (show (9 : ℝ)*x < 2*q by linarith)
  have hc : (4*q < 9*x) ↔ 4/9 < (x : ℝ)/(q : ℝ) := by
    rw [lt_div_iff₀ hqR]
    constructor
    · intro h
      have hh : (4 : ℝ)*q < 9*x := by exact_mod_cast h
      linarith
    · intro h
      exact_mod_cast (show (4 : ℝ)*q < 9*x by linarith)
  have hd : (9*x < 7*q) ↔ (x : ℝ)/(q : ℝ) < 7/9 := by
    rw [div_lt_iff₀ hqR]
    constructor
    · intro h
      have hh : (9 : ℝ)*x < 7*q := by exact_mod_cast h
      linarith
    · intro h
      exact_mod_cast (show (9 : ℝ)*x < 7*q by linarith)
  rw [ha,hb,hc,hd]

/-- Executable window with the unnormalized digit-specific integer height. -/
def integerWindow {ι : Type*} (I : Finset ι) (N : ℕ)
    (q base slope : ι → ℕ) (lower width : ℤ) : Finset ℕ :=
  (Icc 1 N).filter fun n =>
    (I.filter fun i => integerArc (q i) ((base i+n*slope i)%q i)).card = I.card ∧
    lower ≤ ∑ i ∈ I, digitHeight (q i) ((base i+n*slope i)%q i) ∧
    (∑ i ∈ I, digitHeight (q i) ((base i+n*slope i)%q i)) ≤ lower+width

/-- The executable integer shell certifies a lower bound for the pinned r₄. -/
theorem integer_window_card_le_r {ι : Type*} (I : Finset ι) (N : ℕ)
    (q base slope : ι → ℕ) (m : ℕ) (lower width : ℤ)
    (hq : ∀ i ∈ I, 0 < q i) (hwidth : 2*width ≤ 4*(m : ℤ))
    (noShort : ∀ d : ℕ, 0 < d → d < N →
      m < ∑ i ∈ I, (natStepDistance (q i) (slope i) d)^2) :
    (integerWindow I N q base slope lower width).card ≤ Erdos142.r 4 N := by
  classical
  let allowed (i : ι) (n : ℕ) := integerArc (q i) ((base i+n*slope i)%q i)
  let H (i : ι) (n : ℕ) : ℝ := digitHeight (q i) ((base i+n*slope i)%q i)
  let stepSq (i : ι) (d : ℕ) : ℝ := 4*(natStepDistance (q i) (slope i) d : ℝ)^2
  apply candidate_card_le_r I N allowed H stepSq (lower : ℝ) (width : ℝ)
  · intro i hi a d fit
    have heq (j : ℕ) :
        base i+a*slope i+j*(d*slope i) = base i+(a+j*d)*slope i := by ring
    have fit' (j : Fin 4) :
        InArcs ((((base i+a*slope i+j.val*(d*slope i))%q i : ℕ) : ℝ)/(q i : ℝ)) := by
      rw [heq]
      exact (integerArc_iff (hq i hi)).mp (fit j)
    have he := digit_energy (hq i hi) (base i+a*slope i) (d*slope i) fit'
    dsimp at he
    rw [heq 0, heq 1, heq 2, heq 3] at he
    simp only [zero_mul, add_zero, one_mul] at he
    change 4*(natStepDistance (q i) (slope i) d : ℝ)^2 ≤
        (digitHeight (q i) ((base i+a*slope i)%q i) : ℝ) +
        (digitHeight (q i) ((base i+(a+3*d)*slope i)%q i) : ℝ) -
        (digitHeight (q i) ((base i+(a+d)*slope i)%q i) : ℝ) -
        (digitHeight (q i) ((base i+(a+2*d)*slope i)%q i) : ℝ)
    unfold natStepDistance
    rw [mul_assoc 2 d (slope i)]
    have hcast := (Int.cast_le (R := ℝ)).mpr he
    norm_num only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_add, Int.cast_sub] at hcast
    exact hcast
  · intro d hd hdN
    have hw : 2*(width : ℝ) ≤ 4*(m : ℝ) := by exact_mod_cast hwidth
    have hs : (m : ℝ) < ∑ i ∈ I, (natStepDistance (q i) (slope i) d : ℝ)^2 := by
      exact_mod_cast noShort d hd hdN
    simp only [stepSq, ← Finset.mul_sum]
    linarith
  · intro n hn
    have ha := Finset.mem_filter.mp hn
    simp only [windowSet, Finset.mem_filter]
    refine ⟨ha.1, Finset.card_filter_eq_iff.mp ha.2.1, ?_, ?_⟩
    · have hcast := (Int.cast_le (R := ℝ)).mpr ha.2.2.1
      push_cast at hcast
      simpa only [H] using hcast
    · have hcast := (Int.cast_le (R := ℝ)).mpr ha.2.2.2
      push_cast at hcast
      simpa only [H] using hcast

end Erdos142FourCertificate

#print axioms Erdos142FourCertificate.residue_window_card_le_r
#print axioms Erdos142FourCertificate.natural_window_card_le_r
#print axioms Erdos142FourCertificate.integer_window_card_le_r
