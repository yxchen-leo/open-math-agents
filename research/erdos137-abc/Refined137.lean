import PrimeRange137
import ChooseUpper

/-!
# Explicit lower bounds away from the factorial endpoint

Retain the primorial in the elementary upper bound of ChooseUpper.lean
and bound its logarithm by the third inequality of theta_limits.
-/

namespace E137Proof.Periodic
open Finset Real Chebyshev E137Proof.Elementary

lemma refined {N n : ℕ} (hn : 4 ≤ n) (hl : 2*n ≤ N) (hu : N ≤ n^2) :
    N.choose n ≤ N ^ ((tailFactors N n).card + small n) * (primorial (cut N n))^(degree N n) := by
  let S := (N.choose n).primeFactors
  have hN : 0 < N := by omega
  have hx : S.filter (fun p => p ≤ small n) ⊆ Icc 1 (small n) := by
    intro p hp
    obtain ⟨hp,hps⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,hps⟩
  have hy : S.filter (fun p => p ≤ cut N n) ⊆ Nat.primesLE (cut N n) := by
    intro p hp
    obtain ⟨hp,hps⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hps,Nat.prime_of_mem_primeFactors hp⟩
  have hS : (S.filter (fun p => p ≤ small n)).card ≤ small n :=
    (card_le_card hx).trans_eq (by simp)
  have hP : ∏ p ∈ S.filter (fun p => p ≤ cut N n), p ≤ primorial (cut N n) := by
    rw [primorial_eq_prod_primesLE]
    exact prod_le_prod_of_subset_of_one_le' hy (fun p hp _ => (Nat.prime_of_mem_primesLE hp).pos)
  calc
    _ = ∏ p ∈ S, p ^ (N.choose n).factorization p :=
      (Nat.prod_factorization_pow_eq_self (Nat.choose_pos (by omega : n ≤ N)).ne').symm
    _ ≤ ∏ p ∈ S, ((if n < p then N else 1) * (if p ≤ small n then N else 1) *
        (if p ≤ cut N n then p ^ degree N n else 1)) :=
      prod_le_prod' fun _ hp => factor_bound hn hl hu hp
    _ = N^(tailFactors N n).card * N^(S.filter (fun p => p ≤ small n)).card *
        (∏ p ∈ S.filter (fun p => p ≤ cut N n), p)^degree N n := by
      rw [prod_mul_distrib,prod_mul_distrib,←prod_filter,←prod_filter,←prod_filter,
        prod_const,prod_const,prod_pow]
      rfl
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN hS))
        (Nat.pow_le_pow_left hP _)

lemma basic_gain {n N : ℕ} (hn : 4 ≤ n) (hl : 2*n ≤ N) (hu : N ≤ n^2) :
    (n:ℝ) * (log 4 + log (N/(2*(n:ℝ)))) ≤ log n +
      (((tailFactors N n).card:ℝ) + small n)*log N + (degree N n:ℝ)*theta (cut N n) := by
  have h1 := (Nat.four_pow_lt_mul_centralBinom n hn).le
  have h2 := comparison (a:=N) (b:=2*n) hl hl (by rw [Nat.mul_comm N])
  have he : N^n * 4^n ≤ n*((2*n)^n * (N^((tailFactors N n).card+small n)
      * (primorial (cut N n))^(degree N n))) := calc
    _ ≤ N^n * (n*Nat.centralBinom n) := Nat.mul_le_mul_left _ h1
    _ = n*(N^n * Nat.centralBinom n) := by ring
    _ ≤ n*((2*n)^n * N.choose n) := Nat.mul_le_mul_left _ h2
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (refined hn hl hu))
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : (0:ℝ) < primorial (cut N n) := by exact_mod_cast primorial_pos _
  have hr := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast at hr
  have hz := Real.log_le_log (by positivity) hr
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,log_pow,Nat.cast_add] at hz
  rw [log_div hN0.ne' (by positivity),theta_eq_log_primorial,Nat.floor_natCast]
  linarith only [hz]

lemma chord {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 3/2) :
    0.8*(r-1) ≤ log r := by
  have hh : (0.4:ℝ) ≤ log (3/2) := by
    rw [log_div (by norm_num) (by norm_num)]
    linarith only [log_three_gt_d9,log_two_lt_d9]
  have ha : 0 ≤ 3-2*r := by linarith
  have hb : 0 ≤ 2*r-2 := by linarith
  have ht := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (3/2:ℝ) ∈ Set.Ioi 0 by norm_num) ha hb (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,zero_add] at ht
  rw [show (3-2*r)*1 + (2*r-2)*(3/2) = r by ring] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hh hb]

lemma pointwise_gain {r : ℝ} (hr : 1 ≤ r) {s : ℝ}
    (hs : 3*s ≤ 2*r) (hs' : s ≤ 1) :
    0.61 + 1.16*s ≤ log 4 + log r := by
  have h4 : log 4 = log 2 + log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  by_cases hu : r ≤ 3/2
  · linarith only [h4,hr,hs,chord hr hu,log_two_gt_d9]
  have hh := log_le_log (by norm_num : (0:ℝ) < 3/2) (le_of_not_ge hu)
  rw [log_div (by norm_num) (by norm_num)] at hh
  linarith only [hh,hs',h4,log_three_gt_d9,log_two_gt_d9]

lemma total_gain {n N : ℕ} (hn : large n) (hl : 2*n ≤ N) :
    (if N ≤ 1024*n then (0.61:ℝ) else 2) * n + (degree N n:ℝ)*theta (cut N n) ≤
      (n:ℝ)*(log 4 + log (N/(2*(n:ℝ)))) := by
  have hb := hn.mature.floor
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu : cut N n ≤ n := min_le_left _ _
  have h₁ : 3 * cut N n ≤ N := by unfold cut;omega
  have hc : mature (cut N n) := by
    have h' := hn.1
    unfold mature cut
    omega
  have hh := (theta_limits hc).2.2
  have h₂ : (cut N n:ℝ) ≤ n := by exact_mod_cast hu
  have h₃ : 3*(cut N n:ℝ) ≤ N := by exact_mod_cast h₁
  have hl' : 2*(n:ℝ) ≤ N := by exact_mod_cast hl
  unfold degree
  by_cases he : N ≤ 1024*n
  · rw [if_pos he,if_pos he,Nat.cast_one,one_mul]
    have hr : 1 ≤ (N:ℝ)/(2*n) := (one_le_div (by positivity)).mpr hl'
    have hs : 3*((cut N n:ℝ)/n) ≤ 2*((N:ℝ)/(2*n)) := by
      field_simp
      linarith only [h₃]
    have hx := pointwise_gain hr hs ((div_le_one hp).mpr h₂)
    have hg := mul_le_mul_of_nonneg_left hx hp.le
    rw [mul_add,mul_left_comm (n:ℝ) 1.16,mul_div_cancel₀ _ hp.ne'] at hg
    linarith only [hg,hh]
  rw [if_neg he,if_neg he,Nat.cast_ofNat]
  have hs : 512 ≤ (N:ℝ)/(2*n) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (show 512*(2*n) ≤ N by omega)
  have hlog := log_le_log (by norm_num : (0:ℝ) < 512) hs
  rw [show (512:ℝ)=2^9 by norm_num,log_pow,Nat.cast_ofNat] at hlog
  have h4 : log 4 = log 2 + log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  have hmain : 7 ≤ log 4 + log ((N:ℝ)/(2*n)) := by
    linarith only [h4,hlog,log_two_gt_d9]
  linarith only [hh,h₂,mul_le_mul_of_nonneg_left hmain hp.le,hp]

end E137Proof.Periodic
