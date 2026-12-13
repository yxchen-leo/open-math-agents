import Burn420
import Half

/-!
# Prime counts in dyadic intervals, uniformly above a stated bound

All arguments of Chebyshev functions in this file are integers.  The
extra accuracy needed to move from log n to log y is kept explicit.
-/

namespace E137Proof.Periodic
open Finset Real Chebyshev E137Proof.Sharp

def large (n : ℕ) : Prop := 10^48 ≤ n ∧ 10000 ≤ log n

lemma large.mature {n : ℕ} (hn : large n) : mature n :=
  le_trans (by decide : 10^40 ≤ 10^48) hn.1

lemma large.mono {n y : ℕ} (hn : large n) (hny : n ≤ y) : large y := by
  have he := hn.mature.floor
  exact ⟨hn.1.trans hny,hn.2.trans (log_le_log (by exact_mod_cast
    (by omega : 0 < n)) (by exact_mod_cast hny))⟩

lemma of_pow {n : ℕ} (hn : 2^16384 ≤ n) : large n := by
  have he : 10^48 ≤ 2^16384 := le_trans (by decide +kernel : 10^48 ≤ 2^200)
    (Nat.pow_le_pow_right (by decide) (by decide))
  refine ⟨he.trans hn,?_⟩
  have ht := log_le_log (by positivity : (0:ℝ) < (2:ℝ)^16384)
    (by exact_mod_cast hn : (2:ℝ)^16384 ≤ n)
  rw [log_pow,Nat.cast_ofNat] at ht
  linarith only [ht,Real.log_two_gt_d9]

lemma weighted_half {y : ℕ} (hy : 0 < y) :
    halfCount y * (log y - log 2) ≤ theta y - theta (↑(y/2):ℝ) ∧
    theta y - theta (↑(y/2):ℝ) ≤ halfCount y * log y := by
  rw [←strip_half,strip_mass (Nat.div_le_self _ _)]
  have h : (0:ℝ) < y := by exact_mod_cast hy
  constructor
  · calc
      _ = ∑ _p ∈ strip (y/2) y, (log y - log 2) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        have hl := (strip_aux hp).1
        rw [←log_div h.ne' (by norm_num)]
        apply log_le_log (by positivity)
        apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        exact_mod_cast (show y ≤ p*2 by omega)
  · calc
      _ ≤ ∑ _p ∈ strip (y/2) y, log (y:ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,hu,he⟩ := strip_aux hp
        exact log_le_log (by exact_mod_cast he.pos) (by exact_mod_cast hu)
      _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem half_lower {y : ℕ} (hy : mature y) :
    0.398*y ≤ halfCount y * log y := by
  have he := hy.floor
  exact (theta_limits hy).1.trans (weighted_half (by omega : 0 < y)).2

theorem half_upper {n y : ℕ} (hn : large n) (h : n ≤ y) (hy : 100*y ≤ 101*n) :
    halfCount y * log n ≤ 0.596*n := by
  have hb := hn.mature.floor
  have ht := hn.mono h
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr := log_le_log hp (Nat.cast_le.mpr h)
  have hc := (weighted_half (by omega : 0 < y)).1.trans (theta_limits ht.mature).2.1
  have h₁ : 0.9999 * log n ≤ log y - log 2 := by
    linarith only [hr,hn.2,Real.log_two_lt_d9]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (halfCount y))
  have hu : 100*(y:ℝ) ≤ 101*n := by exact_mod_cast hy
  have hm : (10:ℝ)^48 ≤ n := by exact_mod_cast hn.1
  linarith only [hc,h₂,hu,hm]

theorem far_half {n u y : ℕ} (hn : large n) (h : n ≤ y) (hy : 100*y ≤ 101*n)
    (hu : 3*n ≤ 2*u) :
    halfCount y < halfCount u := by
  have hm := hn.mature.floor
  have h₁ := half_lower (hn.mature.mono (show n ≤ u by omega))
  have h₂ := half_upper hn h hy
  have hnu : 3*(n:ℝ) ≤ 2*u := by exact_mod_cast hu
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu0 : (0:ℝ) < u := by linarith only [hnu,hn0]
  have hln : 0 < log n := by linarith only [hn.2]
  have hlu : 0 < log u := log_pos (by exact_mod_cast (show 1 < u by omega))
  have hlog := log_le_sub_one_of_pos (div_pos hu0 hn0)
  rw [log_div hu0.ne' hn0.ne'] at hlog
  have h' : (log u-log n+1)*n ≤ (u:ℝ) :=
    (le_div_iff₀ hn0).mp (by linarith only [hlog])
  have hfac := mul_le_mul_of_nonneg_right hn.2
    (by linarith only [hnu,hn0] : 0 ≤ 0.398*(u:ℝ)-0.596*n)
  have hgap : 0.596*(n:ℝ)*log u < 0.398*u*log n := by
    linarith only [h',hfac,hnu,hn0]
  by_contra! hc
  have he : halfCount u * log n ≤ halfCount y * log n :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hln.le
  have h₃ := (mul_le_mul_of_nonneg_right (he.trans h₂) hlu.le).trans_lt hgap
  have h₄ := mul_le_mul_of_nonneg_right h₁ hln.le
  linarith only [h₃,h₄]

end E137Proof.Periodic
