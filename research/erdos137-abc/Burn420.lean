import Bands420

/-!
# Explicit dyadic Chebyshev estimates

The constants 0.398 and 0.590 leave a gap after dilation by 3/2.
They are only used to locate a minimum, not as asymptotic constants.
-/

namespace E137Proof.Periodic
open Real Chebyshev

def mature (n : ℕ) : Prop := 10^40 ≤ n

lemma mature.mono {n m : ℕ} (hn : mature n) (he : n ≤ m) : mature m :=
  le_trans hn he

lemma mature.big {n : ℕ} (hn : mature n) : 10^40 ≤ (n:ℝ) := by
  unfold mature at hn
  exact_mod_cast hn

lemma mature.floor {n : ℕ} (hn : mature n) : 1024 ≤ n :=
  le_trans (by decide : 1024 ≤ 10^40) hn

lemma budget {x : ℝ} (hx : 10^40 ≤ x) :
    10^8 * (1+log x) ≤ x ∧ 10^8 * (√x * log x) ≤ x := by
  have h : (1:ℝ) ≤ x := le_trans (by norm_num) hx
  let t := √(√x)
  have ht : (10:ℝ)^10 ≤ t := by
    have he : (10:ℝ)^20 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).mpr
      (le_trans (by norm_num) hx)
    exact (Real.le_sqrt (by norm_num) (sqrt_nonneg _)).mpr (le_trans (by norm_num) he)
  have ht' : (0:ℝ) < t := lt_of_lt_of_le (by norm_num) ht
  have he : t^2 = √x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy : (√x)^2 = x := Real.sq_sqrt (by linarith)
  have hl := log_le_sub_one_of_pos ht'
  unfold t at hl
  rw [log_sqrt (sqrt_nonneg _),log_sqrt (by linarith : 0 ≤ x)] at hl
  have hlog : 1 + log x ≤ 4*t := by unfold t; linarith only [hl]
  have hd : 10^8 * (1 + log x) ≤ √x := calc
    _ ≤ 10^8 * (4*t) := mul_le_mul_of_nonneg_left hlog (by norm_num)
    _ = (4*10^8)*t := by ring
    _ ≤ t*t := mul_le_mul_of_nonneg_right (le_trans (by norm_num) ht) ht'.le
    _ = _ := by rw [←sq,he]
  constructor
  · exact hd.trans (by linarith only [hy,h,sq_nonneg (√x - 1)])
  · have hv : 10^8 * log x ≤ √x := by linarith only [hd]
    calc
      _ = √x * (10^8 * log x) := by ring
      _ ≤ √x * √x := mul_le_mul_of_nonneg_left hv (sqrt_nonneg _)
      _ = _ := by rw [←sq,hy]

lemma error_term {n a : ℕ} (hn : mature n) (ha : 1 ≤ a) (hu : a ≤ n) :
    psi a - theta a ≤ (n:ℝ) / 10^7 := by
  have h : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hl : (a:ℝ) ≤ n := by exact_mod_cast hu
  have he := abs_psi_sub_theta_le_sqrt_mul_log h
  have hz : psi a - theta a ≤ 2 * √(n:ℝ) * log n :=
    (le_abs_self _).trans (he.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) (by norm_num))
      (log_le_log (by linarith) hl) (log_nonneg h) (by positivity)))
  linarith only [hz,(budget hn.big).2, Nat.cast_nonneg (α:=ℝ) n]

lemma value_error {n : ℕ} (hn : mature n) (s : Table)
    (hs : good s ∧ weight s 420 = 0 ∧ cost s ≤ 32) :
    |value s n - coeff s * n| ≤ (n:ℝ) / 10^6 := by
  have h := value_estimate s hs.1 n (le_trans (by decide : 420 ≤ 1024) hn.floor)
  rw [hs.2.1,Int.cast_zero,zero_mul,add_zero] at h
  have he : (cost s : ℝ) ≤ 32 := by exact_mod_cast hs.2.2
  have hlog := Real.log_natCast_nonneg n
  apply h.trans
  apply (mul_le_mul_of_nonneg_right he (by linarith : (0:ℝ) ≤ 1 + log n)).trans
  linarith only [(budget hn.big).1,Nat.cast_nonneg (α:=ℝ) n]

lemma tail_estimate {n : ℕ} (hn : mature n) {d : ℕ} (hd : 0 < d) (he : d ≤ n) :
    psi (↑(n/d):ℝ) ≤ 1.387 * ((n:ℝ)/d) + (n:ℝ)/10^7 := by
  have hl : log 4 ≤ 1.387 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have h₁ := theta_le_log4_mul_x (Nat.cast_nonneg (α:=ℝ) (n/d))
  have h₂ := mul_le_mul hl (Nat.cast_div_le (m:=n) (n:=d) (α:=ℝ)) (by positivity : (0:ℝ) ≤ ↑(n/d))
    (by norm_num : (0:ℝ) ≤ 1.387)
  linarith only [h₁,h₂,error_term hn (Nat.div_pos he hd) (Nat.div_le_self n d)]

theorem theta_limits {n : ℕ} (hn : mature n) :
    0.398 * n ≤ theta n - theta (↑(n/2):ℝ) ∧
    theta n - theta (↑(n/2):ℝ) ≤ 0.590 * n ∧
    theta n ≤ 1.16 * n := by
  have hb := hn.floor
  have h₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hL := mul_le_mul_of_nonneg_right coefficients.1 h₀
  have hU := mul_le_mul_of_nonneg_right coefficients.2.1 h₀
  have hG := mul_le_mul_of_nonneg_right coefficients.2.2 h₀
  have ha := tail_estimate hn (by decide : 0 < 421) (by omega)
  have he := tail_estimate hn (by decide : 0 < 6) (by omega)
  norm_num only [Nat.cast_ofNat] at ha he
  refine ⟨?_,?_,?_⟩
  · have hz := error_term hn (by omega) (le_refl n)
    linarith only [h₀,ha,hL,lower_comparison n,(abs_le.mp (value_error hn L specL)).1,
      hz,theta_le_psi (↑(n/2):ℝ)]
  · have hz := error_term hn (by omega : 1 ≤ n/2) (Nat.div_le_self n 2)
    linarith only [h₀,hU,upper_comparison n,(abs_le.mp (value_error hn U specU)).2,
      hz,theta_le_psi n]
  · linarith only [h₀,hG,full_comparison n,(abs_le.mp (value_error hn G specG)).2,
      he,theta_le_psi n]

end E137Proof.Periodic
