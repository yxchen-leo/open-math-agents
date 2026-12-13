import ExplicitMinimum137
import Edge420

/-!
# A short integer formula for a sufficient length

For all k the Ramanujan prime is bounded above by the maximum of 10^40
and 2 k ⌈log₂ k⌉.  Combining this with the exact minimum removes the
large factor in the elementary length estimate. It also works for zero
starting offset and separate positions simultaneously.
-/

namespace E137Proof.Periodic
open Real E137Proof.Sharp

lemma log_base {n : ℕ} (hn : mature n) : 1 ≤ log n := by
  have h := hn.floor
  have hl := log_le_log (by norm_num : (0:ℝ) < 4)
    (by exact_mod_cast (show 4 ≤ n by omega) : (4:ℝ) ≤ n)
  rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at hl
  linarith only [hl,log_two_gt_d9]

theorem ram_log {n k : ℕ} (hn : mature n) (h : k*log n ≤ 0.398*n) : ram k ≤ n := by
  have hb := hn.floor
  have hh := log_base hn
  apply (ram_le (by omega)).mpr
  intro y hy
  have hr : (n:ℝ) ≤ y := by exact_mod_cast hy
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk : (k:ℝ) ≤ 0.398*n :=
    (le_mul_of_one_le_right (Nat.cast_nonneg k) hh).trans h
  have he := log_le_sub_one_of_pos (div_pos (hp.trans_le hr) hp)
  rw [log_div (hp.trans_le hr).ne' hp.ne'] at he
  have h₁ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) k)
  have h₂ : (k:ℝ)*(y / (n:ℝ) - 1) ≤ 0.398*((y:ℝ)-n) := calc
    _ ≤ (0.398*n) * (y / (n:ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr ((one_le_div hp).mpr hr))
    _ = _ := by rw [mul_assoc,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one]
  have ht : k*log y ≤ halfCount y * log y := by
    linarith only [h₁,h₂,h,half_lower (hn.mono hy)]
  have hg : 0 < log y := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (log_base (hn.mono hy))
  exact Nat.cast_le (α:=ℝ) |>.mp (le_of_mul_le_mul_right ht hg)

def twice_clog (k : ℕ) : ℕ := 2*k*Nat.clog 2 k

lemma log_test {n k : ℕ} (hn : mature n) (hk : twice_clog k ≤ n) :
    k*log n ≤ 0.398*n := by
  by_cases h : 0 < k
  swap
  · rw [show k=0 by omega,Nat.cast_zero,zero_mul]
    positivity
  let j := Nat.clog 2 k
  change 2*k*j ≤ n at hk
  have hj : k ≤ 2^j := Nat.le_pow_clog (by decide : 1 < 2) k
  have hd : 128*k ≤ n := by
    by_cases hc : 64 ≤ j
    · exact (show 128*k = 2*k*64 by ring).le.trans ((Nat.mul_le_mul_left _ hc).trans hk)
    have h' : k ≤ 2^64 := hj.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.mul_le_mul_left _ h').trans (le_trans (by decide : 128*2^64 ≤ 10^40) hn)
  have hb := hn.floor
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : (0:ℝ) < k := by exact_mod_cast h
  have hj' := log_le_log hq (show (k:ℝ) ≤ (2:ℝ)^j by exact_mod_cast hj)
  rw [log_pow] at hj'
  have hlog := log_le_sub_one_of_pos (div_pos hp (by positivity : (0:ℝ) < 128*k))
  rw [log_div hp.ne' (by positivity),log_mul (by norm_num) hq.ne',
    show (128:ℝ)=2^7 by norm_num,log_pow,Nat.cast_ofNat] at hlog
  have hz := (le_div_iff₀ (by positivity : (0:ℝ) < 128*k)).mp
    (show log n - (7 * log 2 + log k) + 1 ≤ (n:ℝ)/(128*k) by linarith only [hlog])
  have h₁ := mul_le_mul_of_nonneg_left hj' hq.le
  have h₂ := mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity : (0:ℝ) ≤ k*(j:ℝ))
  have h₃ := mul_le_mul_of_nonneg_left log_two_lt_d9.le hq.le
  have h₄ : 2*(k:ℝ)*j ≤ n := by exact_mod_cast hk
  have h₅ : 128*(k:ℝ) ≤ n := by exact_mod_cast hd
  linarith only [hp,hq,hz,h₁,h₂,h₃,h₄,h₅]

theorem ram_bound (k : ℕ) : ram k ≤ max (10^40) (twice_clog k) := by
  have hn : mature (max (10^40) (twice_clog k)) := le_max_left _ _
  exact ram_log hn (log_test hn (le_max_right _ _))

end E137Proof.Periodic

namespace E137Proof.Explicit
open E137Proof.Elementary E137Proof.Sharp E137Proof.Periodic

theorem weighted_rule {k n : ℕ} (hn : cutoffBase ≤ n) (hk : k*Real.log n ≤ 0.398*n) :
    ∀ m : ℕ, Separated m n k := by
  have he := ram_log (large_at hn).mature hk
  exact fun m => (exact_all hn (by omega : 100*0 ≤ n) k).2.mpr (by omega) m (Nat.zero_le _)

noncomputable def shortLength (k : ℕ) := max cutoffBase (twice_clog k)

theorem short_rule {k n : ℕ} (hn : shortLength k ≤ n) :
    ∀ m : ℕ, Separated m n k := by
  have hb : cutoffBase ≤ n := le_trans (le_max_left _ _) hn
  exact weighted_rule hb (log_test (large_at hb).mature (le_trans (le_max_right _ _) hn))

theorem short_solution : Goal := by
  intro k
  filter_upwards [Filter.eventually_ge_atTop (shortLength k)] with n hn
  exact fun m _ => separated_implies (short_rule hn m)

end E137Proof.Explicit

#print axioms E137Proof.Periodic.lower_comparison
#print axioms E137Proof.Periodic.coefficients
#print axioms E137Proof.Periodic.theta_limits
#print axioms E137Proof.Periodic.far_half
#print axioms E137Proof.Periodic.many_factors
#print axioms E137Proof.Periodic.rival
#print axioms E137Proof.Explicit.exact_necessity
#print axioms E137Proof.Explicit.exact_sufficiency
#print axioms E137Proof.Explicit.exact_all
#print axioms E137Proof.Explicit.moving_minimum
#print axioms E137Proof.Explicit.exact_minima
#print axioms E137Proof.Explicit.endpoint_minimum
#print axioms E137Proof.Explicit.moving_threshold
#print axioms E137Proof.Explicit.exact_thresholds
#print axioms E137Proof.Periodic.ram_log
#print axioms E137Proof.Periodic.ram_bound
#print axioms E137Proof.Explicit.weighted_rule
#print axioms E137Proof.Explicit.short_rule
#print axioms E137Proof.Explicit.short_solution
#print axioms E137Proof.Periodic.full_limits
#print axioms E137Proof.Periodic.outer_effective
#print axioms E137Proof.Explicit.outer_rows
#print axioms E137Proof.Explicit.last_failure_test
#print axioms E137Proof.Explicit.three_radius
#print axioms E137Proof.Explicit.shift_rule
#print axioms E137Proof.Explicit.first_change
