import Mathlib

/-! The binary carry estimate for a comparison function with geometric digit weights. -/

namespace Erdos142BinaryCarry

/-- The complement estimate pays for a carry into the next power of two. -/
theorem full_carry_estimate {q P a b c : ℝ}
    (hq : 2 ≤ q) (hcritical : q-2 ≤ 1/(q-1)) (hP : 0 ≤ P)
    (hsum : (P-1)/(q-1) ≤ a+b) (hc : c ≤ a) :
    q*P+c ≤ 2*(P+a)+b+1 := by
  have hdenom : 0 < q-1 := by linarith
  have hquad := (le_div_iff₀ hdenom).mp hcritical
  have hproduct := mul_le_mul_of_nonneg_right hquad hP
  have hgeom : (q-2)*P-1 ≤ (P-1)/(q-1) := by
    apply (le_div_iff₀ hdenom).mpr
    nlinarith only [hproduct,hq]
  linarith

/-- The upper bound for the weighted binary sum corresponding to interval
gluing. The hypotheses abstract the leading-bit and complementary-digit
identities. -/
theorem binary_glue_bound {q : ℝ} (hq : 2 ≤ q) (hthree : q ≤ 3)
    (hcritical : q-2 ≤ 1/(q-1))
    (G : ℕ → ℝ) (hmono : Monotone G) (hzero : G 0 = 0)
    (hleading : ∀ k u : ℕ, u < 2^k → G (2^k+u) = q^k+G u)
    (hcomp : ∀ k u : ℕ, u < 2^k →
      G (2^k-1-u)+G u = (q^k-1)/(q-1))
    (m n : ℕ) (hnm : n ≤ m) :
    G (m+n+1) ≤ 2*G m+G n+1 := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases hm : m = 0
    · have hn : n = 0 := by omega
      have hone : G 1 = 1 := by simpa [hzero] using hleading 0 0 (by decide)
      simp [hm, hn, hzero, hone]
    let k := m.log2
    let M : ℕ := 2^k
    have hM : 0 < M := by positivity
    have hlo : M ≤ m := Nat.log2_self_le hm
    have hhi' : m < 2^(k+1) := Nat.lt_log2_self
    have hnext : (2:ℕ)^(k+1) = 2*M := by rw [pow_succ, mul_comm]
    have hhi : m < 2*M := by rwa [hnext] at hhi'
    let u := m-M
    have hmu : m = M+u := by dsimp [u]; omega
    have hu : u < M := by omega
    have hult : u < m := by omega
    have hGm : G m = q^k+G u := hmu ▸ hleading k u hu
    have hpow : 0 ≤ q^k := by positivity
    by_cases hn : M ≤ n
    · let v := n-M
      have hnv : n = M+v := by dsimp [v]; omega
      have hv : v < M := by omega
      have hvu : v ≤ u := by omega
      have hGv : G n = q^k+G v := hnv ▸ hleading k v hv
      have hsum : m+n+1 = 2^(k+1)+(u+v+1) := by rw [hnext]; omega
      have hrest := ih u hult v hvu
      rw [hsum, hleading (k+1) (u+v+1) (by rw [hnext]; omega),
        hGm, hGv, pow_succ]
      have hprod := mul_le_mul_of_nonneg_left hthree hpow
      linarith
    · by_cases hcarry : u+n+1 < M
      · have hnlt : n < m := by omega
        have hGcap : G n ≤ q^k := by
          have hGM : G M = q^k := by simpa [M,hzero] using hleading k 0 hM
          rw [← hGM]
          exact hmono (by omega)
        have hGu : 0 ≤ G u := by
          rw [← hzero]
          exact hmono (Nat.zero_le _)
        have hsum : m+n+1 = 2^k+(u+n+1) := by change _ = M+(u+n+1); omega
        rw [hsum, hleading k (u+n+1) hcarry, hGm]
        by_cases hnu : n ≤ u
        · have hrest := ih u hult n hnu
          linarith
        · have hrest := ih n hnlt u (by omega)
          rw [Nat.add_comm n u] at hrest
          linarith
      · let w := u+n+1-M
        have hwu : w ≤ u := by dsimp [w]; omega
        have hw : w < 2^(k+1) := by rw [hnext]; omega
        have hsum : m+n+1 = 2^(k+1)+w := by rw [hnext]; dsimp [w]; omega
        have hcomp' := hcomp k u hu
        have hsmall : 2^k-1-u ≤ n := by change M-1-u ≤ n; omega
        have hGn := hmono hsmall
        have hGw := hmono hwu
        rw [hsum, hleading (k+1) w hw, hGm, pow_succ, mul_comm (q^k) q]
        exact full_carry_estimate hq hcritical hpow (by linarith) hGw

end Erdos142BinaryCarry
