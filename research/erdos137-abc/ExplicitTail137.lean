import Refined137

/-!
# The binomial factors suffice throughout the intermediate range
-/

namespace E137Proof.Periodic
open Finset Real E137Proof.Elementary E137Proof.Sharp

lemma log_range {n N : ℕ} (hn : large n) (hl : 2*n ≤ N) (hu : N ≤ n^2) :
    log N ≤ 2*log n ∧ (N ≤ 1024*n → log N ≤ 1.001 * log n) := by
  have hb := hn.mature.floor
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hP : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  constructor
  · have hh := log_le_log hP (show (N:ℝ) ≤ (n:ℝ)^2 by exact_mod_cast hu)
    rw [log_pow,Nat.cast_ofNat] at hh
    exact hh
  intro he
  have hv := log_le_log hP (show (N:ℝ) ≤ 1024*n by exact_mod_cast he)
  rw [log_mul (by norm_num) hp.ne',show (1024:ℝ)=2^10 by norm_num,
    log_pow,Nat.cast_ofNat] at hv
  linarith only [hv,log_two_lt_d9,hn.2]

lemma small_error {n N : ℕ} (hn : large n) (hl : 2*n ≤ N) (hu : N ≤ n^2) :
    log n + small n * log N ≤ 0.001*n := by
  have hs : (small n:ℝ) ≤ 32 * √(n:ℝ) := by
    have hh : (small n:ℝ)^2 ≤ 1024*n := by exact_mod_cast Nat.sqrt_le' (1024*n)
    have he : (32 * √(n:ℝ))^2 = 1024*n := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      ring
    exact le_of_sq_le_sq (hh.trans_eq he.symm) (by positivity)
  have he := mul_le_mul hs (log_range hn hl hu).1 (Real.log_natCast_nonneg N) (by positivity)
  obtain ⟨ha,hb⟩ := budget hn.mature.big
  linarith only [he,ha,hb,Nat.cast_nonneg (α:=ℝ) n]

theorem many_factors {n N : ℕ} (hn : large n) (hl : 2*n ≤ N) (hu : N ≤ n^2) :
    0.60*n ≤ (tailFactors N n).card * log n := by
  have hb := hn.mature.floor
  have h := (total_gain hn hl).trans (basic_gain (by omega) hl hu)
  have he := small_error hn hl hu
  have hp : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have ht := Nat.cast_nonneg (α:=ℝ) (tailFactors N n).card
  by_cases hd : N ≤ 1024*n
  · rw [if_pos hd] at h
    have hh := mul_le_mul_of_nonneg_left ((log_range hn hl hu).2 hd) ht
    linarith only [hp,h,he,hh]
  rw [if_neg hd] at h
  have hh := mul_le_mul_of_nonneg_left (log_range hn hl hu).1 ht
  linarith only [hp,h,he,hh]

theorem rival {n m y : ℕ} (hn : large n) (hy : n ≤ y) (hyt : 100*y ≤ 101*n)
    (hm : n ≤ m) (hu : m+n ≤ n^2) :
    halfCount y < (tailFactors (m+n) n).card := by
  have h₁ := many_factors hn (by omega : 2*n ≤ m+n) hu
  have h₂ := half_upper hn hy hyt
  have h₃ := hn.mature.floor
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_contra! h
  have hm' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr h) (Real.log_natCast_nonneg n)
  linarith only [h₁,h₂,hp,hm']

end E137Proof.Periodic
