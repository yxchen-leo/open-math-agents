import FormalConjectures.ErdosProblems.«137»
import OAI.NumberTheory.ABC.FiniteObstruction
import OAI.NumberTheory.ABC.Rational.ListAux
import OAI.NumberTheory.ABC.Rational.Assembly
import OAI.NumberTheory.ABC.Rational.Transfer
import OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Vanishing.Target
import OAI.NumberTheory.ABC.Count.Main
import OAI.NumberTheory.ABC.Zero.Main
import OAI.NumberTheory.ABC.Rational.ProbesMain
import OAI.NumberTheory.ABC.Rational.Residual
import OAI.NumberTheory.ABC.Rational.Split

-- Problem: Erdős Problem 137 — multiple powerful factors
-- Credit: @yxchen-leo
-- OpenAI, integer ABC, 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Alternative proof using a single scale of the finite-list theorem.
-- Apache-2.0. Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.lean#L166-L195 (via LTS Wiki)
-- @FelixDou, truncated to the two transfer lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2.R1.lean (via LTS Wiki)
-- @nathanrblum-lab, truncated to the single row estimate.

/-! # Erdős 137 from a single finite-list scale at defect 1/9 -/

namespace E137Proof

def Goal : Prop :=
  ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
    ∀ (m : ℕ) (_hm : 0 < m),
    letI N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
    p ∣ N ∧ ¬ p ^ 2 ∣ N

end E137Proof

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2
lemma unique_multiple {m n p x y : ℕ} (hsize : n ≤ p ∨ m + n < 2 * p)
    (hx : x ∈ Finset.Ioc m (m + n)) (hy : y ∈ Finset.Ioc m (m + n))
    (hpx : p ∣ x) (hpy : p ∣ y) : x = y := by
  have impossible (u v : ℕ) (hu : m < u) (hv : v ≤ m + n) (huv : u < v)
      (hpu : p ∣ u) (hpv : p ∣ v) : False := by
    have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) (Nat.dvd_sub hpv hpu)
    have hlo := Nat.le_of_dvd (by omega : 0 < u) hpu
    omega
  obtain ⟨hxl, hxr⟩ := Finset.mem_Ioc.mp hx
  obtain ⟨hyl, hyr⟩ := Finset.mem_Ioc.mp hy
  rcases lt_trichotomy x y with h | h | h
  · exact (impossible x y hxl hyr h hpx hpy).elim
  · exact h
  · exact (impossible y x hyl hxr h hpy hpx).elim

lemma transfer_factor {m n p x : ℕ} (hsize : n ≤ p ∨ m + n < 2 * p)
    (hx : x ∈ Finset.Ioc m (m + n)) (hp : p.Prime) (hd : p ∣ x) (hsq : ¬ p ^ 2 ∣ x) :
    p ∣ (∏ y ∈ Finset.Ioc m (m + n), y) ∧ ¬ p ^ 2 ∣ (∏ y ∈ Finset.Ioc m (m + n), y) := by
  let s := Finset.Ioc m (m + n)
  have hrest : ¬ p ∣ ∏ y ∈ s.erase x, y := by
    intro h
    obtain ⟨y, hy, hpy⟩ := (hp.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp h
    obtain ⟨hne, hym⟩ := Finset.mem_erase.mp hy
    exact hne (unique_multiple hsize hym hx hpy hd)
  have hcop := (hp.coprime_iff_not_dvd.mpr hrest).pow_left 2
  change p ∣ (∏ y ∈ s, y) ∧ ¬ p ^ 2 ∣ (∏ y ∈ s, y)
  rw [← Finset.mul_prod_erase s (fun y : ℕ => y) hx]
  exact ⟨dvd_mul_of_dvd_left hd _, fun h => hsq (hcop.dvd_of_dvd_mul_right h)⟩
end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1
open UniqueFactorizationMonoid
lemma radical_sq_le_single (n : ℕ) (hn : n ≠ 0) :
    radical n ^ 2 ≤ n * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ^ 2 ∣ n), p := by
  calc
    _ = ∏ p ∈ n.primeFactors, p ^ 2 := by
      rw [Nat.radical_eq_prod_primeFactors, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors,
        p ^ n.factorization p * (if ¬ p ^ 2 ∣ n then p else 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      by_cases hd : p ^ 2 ∣ n
      · simpa [hd] using Nat.pow_le_pow_right hprime.pos
          ((hprime.pow_dvd_iff_le_factorization hn).mp hd)
      · have hpos := hprime.factorization_pos_of_dvd hn hdvd
        have hlt : ¬ 2 ≤ n.factorization p :=
          fun h => hd ((hprime.pow_dvd_iff_le_factorization hn).mpr h)
        have he : n.factorization p = 1 := by omega
        rw [if_pos hd, he, pow_one, pow_two]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn, Finset.prod_filter]
end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1

/-
# An elementary count of simple primes below the square threshold

The ratio argument uses the idea of SylvesterSchur.choose_ratio,
indexed by the LTS Wiki at
https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/Erdos930.erdos_930.R1.H1.lean#L134-L150.
The product split generalizes the no-large-prime bound in
https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos288.erdos_288.R6.lean#L381-L456.
We keep all primes above the cutoff instead of assuming that set empty.
-/

namespace E137Proof.Elementary
open Finset

def tailFactors (N n : ℕ) :=
  (N.choose n).primeFactors.filter (fun p => n < p)

def degree (N n : ℕ) := if N ≤ 1024*n then 1 else 4

def cut (N n : ℕ) := min n (N/3)

def small (n : ℕ) := Nat.sqrt (1024*n)

lemma comparison {n N a b : ℕ} (_hn : 2*n ≤ N)
    (hab : b ≤ a) (h : a*(2*n) ≤ b*N) :
    a^n * Nat.centralBinom n ≤ b^n * N.choose n := by
  suffices a^n * (2*n).descFactorial n ≤ b^n * N.descFactorial n by
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
        mul_left_comm, mul_left_comm (b^n)] at this
    exact Nat.le_of_mul_le_mul_left this (Nat.factorial_pos _)
  rw [Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_prod_range]
  have hprod (x : ℕ) : x^n = ∏ _ ∈ range n, x := by simp
  rw [hprod a,hprod b,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_le_prod'
  intro i hi
  have h1 : a*i ≥ b*i := Nat.mul_le_mul_right i hab
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

lemma two_le_ratio {n N : ℕ} (hn4 : 4 ≤ n) (hN : 2*n ≤ N) :
    2^n * (4^(degree N n * cut N n))^8 ≤ (n * N.choose n)^8 := by
  have hn : 0 < n := by omega
  have h1 := (Nat.four_pow_lt_mul_centralBinom n hn4).le
  by_cases h : 1024*n < N
  · have h2 := comparison (a:=512) (b:=1) hN (by decide) (by omega)
    rw [one_pow,one_mul] at h2
    have h3 : 512^n ≤ n * N.choose n := by
      have hc := Nat.centralBinom_pos n
      exact (Nat.le_mul_of_pos_right _ hc).trans (h2.trans (Nat.le_mul_of_pos_left _ hn))
    refine (le_trans ?_ (Nat.pow_le_pow_left h3 8))
    rw [degree,if_neg h.not_ge]
    have hc : cut N n ≤ n := min_le_left _ _
    calc
      _ ≤ 2^n * (4^(4*n))^8 := by gcongr; all_goals norm_num
      _ = (2 * (4^4)^8)^n := by
        rw [mul_pow (2:ℕ),←pow_mul,←pow_mul,←pow_mul,show 4*n*8=4*(8*n) by ring]
      _ ≤ _ := by
        rw [←pow_mul (512:ℕ),mul_comm n 8,pow_mul (512:ℕ)]
        exact Nat.pow_le_pow_left (by decide) n
  have hdeg : degree N n = 1 := by unfold degree;rw [if_pos (by omega)]
  rw [hdeg,one_mul]
  by_cases h' : 9*n ≤ 4*N
  · have h2 := comparison (a:=9) (b:=8) hN (by decide) (by omega)
    have h3 : 9^n*4^n ≤ 8^n * (n * N.choose n) :=
      (Nat.mul_le_mul_left _ h1).trans (by
        rw [mul_left_comm,mul_left_comm (8^n)]
        exact Nat.mul_le_mul_left n h2)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (8^n)^8)
    rw [←mul_pow (8^n) (n * _)]
    refine le_trans ?_ (Nat.pow_le_pow_left h3 8)
    have hc : cut N n ≤ n := min_le_left _ _
    calc
      _ ≤ (8^n)^8 * (2^n * (4^n)^8) := by gcongr; all_goals norm_num
      _ = ((8^8)*2)^n * (4^n)^8 := by
        rw [←mul_assoc,←pow_mul (8:ℕ),mul_comm n 8,pow_mul,←mul_pow]
      _ ≤ _ := by
        rw [mul_pow (9^n),←pow_mul (9:ℕ),mul_comm n 8,pow_mul]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) n)
  · have h2 := comparison (a:=1) (b:=1) hN le_rfl (by simpa using hN)
    simp only [one_pow,one_mul] at h2
    have hc : 4*cut N n ≤ 3*n := by unfold cut; omega
    refine (le_trans ?_ (Nat.pow_le_pow_left (h1.trans (Nat.mul_le_mul_left _ h2)) 8))
    rw [show (4:ℕ) = 2^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)

end E137Proof.Elementary

namespace E137Proof.Elementary
open Finset

lemma factor_bound {N n p : ℕ} (hn : 4 ≤ n) (hl : 2*n ≤ N) (hu : N ≤ n^2)
    (hp : p ∈ (N.choose n).primeFactors) :
    p ^ (N.choose n).factorization p ≤
      (if n < p then N else 1) * (if p ≤ small n then N else 1) *
        (if p ≤ cut N n then p ^ degree N n else 1) := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hf := Nat.pow_factorization_choose_le (k:=n) (p:=p) (by omega : 0 < N)
  have hpos := hpp.pos
  have h1 : 0 < (if p ≤ cut N n then p ^ degree N n else 1) := by split <;> positivity
  by_cases hb : n < p
  · rw [if_pos hb]
    exact hf.trans ((Nat.le_mul_of_pos_right _ (by split <;> omega)).trans
      (Nat.le_mul_of_pos_right _ h1))
  rw [if_neg hb,one_mul]
  by_cases hs : p ≤ small n
  · rw [if_pos hs]
    exact hf.trans (Nat.le_mul_of_pos_right _ h1)
  rw [if_neg hs,one_mul]
  have hc : p ≤ cut N n := by
    unfold cut
    refine le_min (by omega) ?_
    by_contra! h
    have hz := Nat.factorization_choose_of_lt_three_mul (p:=p) (n:=N) (k:=n)
      (by omega) (by omega) (by omega) (by omega)
    have hpos := hpp.factorization_pos_of_dvd
      (Nat.choose_pos (by omega : n ≤ N)).ne' (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [if_pos hc]
  have hs' : 1024*n < p^2 := Nat.sqrt_lt'.mp (lt_of_not_ge hs)
  unfold degree
  split
  next h =>
    exact Nat.pow_le_pow_right hpos (Nat.factorization_choose_le_one (h.trans_lt hs'))
  next _ =>
    have hsq : n < p^2 := by omega
    have h4 : N < p^4 := by
      rw [show 4=2*2 by decide,pow_mul]
      exact hu.trans_lt (Nat.pow_lt_pow_left hsq (by decide))
    exact (hf.trans_lt h4).le

lemma upper {N n : ℕ} (hn : 4 ≤ n) (hl : 2*n ≤ N) (hu : N ≤ n^2) :
    N.choose n ≤ N ^ ((tailFactors N n).card + small n) * 4^(degree N n * cut N n) := by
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
  have hP : ∏ p ∈ S.filter (fun p => p ≤ cut N n), p ≤ 4 ^ cut N n := by
    refine le_trans ?_ (primorial_le_four_pow (cut N n))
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
      rw [pow_add,mul_comm (degree N n) _,pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN hS))
        (Nat.pow_le_pow_left hP _)

theorem tail_bound {N n : ℕ} (hn : 4 ≤ n) (hl : 2*n ≤ N) (hu : N ≤ n^2) :
    2^n ≤ n^(8 + 16 * ((tailFactors N n).card + small n)) := by
  have h := two_le_ratio hn hl
  let e := (tailFactors N n).card + small n
  let v := 4^(degree N n * cut N n)
  have hc : N.choose n ≤ (n^2)^e * v :=
    (upper hn hl hu).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _))
  apply Nat.le_of_mul_le_mul_right _ (by unfold v; positivity : 0 < v^8)
  calc
    _ ≤ _ := h
    _ ≤ (n*((n^2)^e*v))^8 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hc) 8
    _ = n^(8+16*e) * v^8 := by
      rw [←mul_assoc,mul_pow,mul_pow,←pow_mul,←pow_mul,pow_add]
      rw [show 2*(e*8)=16*e by ring]

end E137Proof.Elementary

/-
# Uniformly many witnesses up to the square threshold

A fixed exponential margin beats the cost of all prime powers with
base at most √(1024 n), without using the prime number theorem.
-/

namespace E137Proof.Elementary
open Finset Filter Real
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

lemma negligible : ∀ᶠ n : ℕ in atTop, n^(32*(small n+1)) < 2^n := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/2)).bound
    (by positivity : (0:ℝ)<Real.log 2/2048)
  have cast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,cast.eventually h] with n hn h
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  change ‖(log (n:ℝ))^(1:ℝ)‖ ≤ log 2/2048*‖(n:ℝ)^(1/2:ℝ)‖ at h
  rw [Real.rpow_one,←Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (log_nonneg hn1),abs_of_nonneg (sqrt_nonneg _)] at h
  have hs : (small n:ℝ) ≤ 32*√(n:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hn0.le]
    norm_num
    exact_mod_cast Nat.sqrt_le' (1024*n)
  have hs1 : 1 ≤ √(n:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,Real.sq_sqrt hn0.le]
    exact hn1
  apply Nat.cast_lt (α:=ℝ) |>.mp
  push_cast
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  push_cast
  calc
    _ ≤ (32*(33*√(n:ℝ)))*(log 2/2048*√(n:ℝ)) := mul_le_mul
      (by linarith) h (log_nonneg hn1) (by positivity)
    _ = 33/64*((n:ℝ)*log 2) := by
      have := Real.sq_sqrt hn0.le
      linear_combination (33/64*log 2)*this
    _ < _ := by nlinarith [mul_pos hn0 hc]

theorem supply : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 2*n ≤ N → N ≤ n^2 →
    ∀ k : ℕ, n^(32*k) ≤ 2^n → k ≤ (tailFactors N n).card := by
  filter_upwards [negligible,eventually_ge_atTop 4] with n h hn
  intro N hl hu k hk
  have hh := tail_bound hn hl hu
  by_contra! hbad
  have slow : (2^n)^2 < (2^n)^2 := calc
    _ ≤ (n^(8 + 16 * ((tailFactors N n).card + small n)))^2 := Nat.pow_le_pow_left hh _
    _ ≤ n^(32*k) * n^(32*(small n+1)) := by
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ 2^n * n^(32*(small n+1)) := Nat.mul_le_mul_right _ hk
    _ < _ := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  exact slow.false

-- Adapted via the Left to Solve Wiki from @Ciphore's proof.
-- https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H1.lean#L8620-L8631
lemma member_term {m n p : ℕ} (hp : p ∈ tailFactors (m+n) n) :
    ∃ x ∈ Ioc m (m+n), p ∣ x := by
  have h₁ := (mem_filter.mp hp).1
  have hprime := Nat.prime_of_mem_primeFactors h₁
  have hd : p ∣ (m+n).descFactorial n := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors h₁) _
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨i, hi, hpi⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
  rw [mem_range] at hi
  exact ⟨m+n-i,mem_Ioc.mpr ⟨by omega,by omega⟩,hpi⟩

def HasPrimes (m n k : ℕ) : Prop :=
  ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
    p ∣ (∏ x ∈ Ioc m (m+n), x) ∧ ¬p^2 ∣ (∏ x ∈ Ioc m (m+n), x)

lemma transfer {t b m n k : ℕ} (hc : k ≤ (tailFactors (t+b) b).card)
    (hm : m ≤ t) (ht : t+b ≤ m+n) (hq : t+b ≤ b^2)
    (hu : n ≤ b ∨ m+n < 2*(b+1)) : HasPrimes m n k := by
  obtain ⟨P,hP,hk⟩ := exists_subset_card_eq hc
  refine ⟨P,hk,?_⟩
  intro p hp
  have h := hP hp
  have hprim := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have hpb : b < p := (mem_filter.mp h).2
  obtain ⟨x,hx,hd⟩ := member_term h
  obtain ⟨hw,hx⟩ := mem_Ioc.mp hx
  refine ⟨hprim,transfer_factor (by omega : n ≤ p ∨ m+n < 2*p)
    (mem_Ioc.mpr ⟨by omega,by omega⟩) hprim hd ?_⟩
  intro hb
  have hx' := Nat.le_of_dvd (by omega : 0 < x) hb
  exact (Nat.pow_lt_pow_left hpb (by decide : 2 ≠ 0)).not_ge (hx'.trans (hx.trans hq))

theorem low : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m+n ≤ n^2 →
    ∀ k : ℕ, n^(64*k) ≤ 2^n → HasPrimes m n k := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp supply
  filter_upwards [eventually_ge_atTop (2*B+4)] with n hn
  intro m hm hu k hk
  by_cases h : n ≤ m
  · exact transfer (hB n (by omega) (m+n) (by omega) hu k
        ((Nat.pow_le_pow_right (by omega) (show 32*k ≤ 64*k by omega)).trans hk))
        le_rfl le_rfl hu (Or.inl le_rfl)
  let b := (m+n)/2
  have hb : b ≤ n := by unfold b; omega
  have h₁ : n ≤ 2*b := by unfold b; omega
  have h₂ : 2 ≤ b := by omega
  have h₃ : b+b ≤ b^2 := by nlinarith
  have h₄ : b^(32*k) ≤ 2^b := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = b^(64*k) := by rw [←pow_mul,show 32*k*2=64*k by ring]
      _ ≤ n^(64*k) := Nat.pow_le_pow_left hb _
      _ ≤ 2^n := hk
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact transfer (hB b (by omega) (b+b) (by omega) h₃ k h₄)
    (by unfold b; omega) (by unfold b; omega) h₃ (Or.inr (by unfold b; omega))

end E137Proof.Elementary

namespace E137Proof.Elementary
open UniqueFactorizationMonoid Filter

def Primitive (a b c : ℕ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧ a+b = c

lemma rad_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) :
    radical a ≤ radical b :=
  Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical h hb.ne')

lemma rad_mul (a b : ℕ) : radical (a*b) ≤ radical a * radical b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd

lemma rad_pow (a i : ℕ) : radical (a^i) ≤ radical a :=
  Nat.le_of_dvd (Nat.radical_pos _) radical_pow_dvd

lemma primitive_of_add {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (he : A+B=C)
    {g : ℕ} (hg : g = Nat.gcd A B) :
    ∃ a b c : ℕ, Primitive a b c ∧ A = g*a ∧ B = g*b ∧ C = g*c ∧
      radical (a*b*c) ≤ radical (A*B*C) := by
  subst g
  have hg := Nat.gcd_pos_of_pos_left B hA
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left A B
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right A B
  have ha' : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at ha; omega)
  have hb' : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hb; omega)
  have hc : C = Nat.gcd A B * (a+b) := by rw [mul_add,← ha,← hb,he]
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hda : A / Nat.gcd A B = a := by
    exact (congrArg (fun u => u / Nat.gcd A B) ha).trans (Nat.mul_div_cancel_left _ hg)
  have hdb : B / Nat.gcd A B = b := by
    exact (congrArg (fun u => u / Nat.gcd A B) hb).trans (Nat.mul_div_cancel_left _ hg)
  rw [hda,hdb] at hcop
  refine ⟨a,b,a+b,⟨ha',hb',by omega,hcop,rfl⟩,ha,hb,hc,?_⟩
  have hC : 0 < C := by omega
  apply rad_mono _ (by positivity)
  exact mul_dvd_mul (mul_dvd_mul (ha.symm ▸ dvd_mul_left _ _) (hb.symm ▸ dvd_mul_left _ _))
    (hc.symm ▸ dvd_mul_left _ _)

lemma Primitive.pairwise {a b c : ℕ} (h : Primitive a b c) :
    ({a,b,c} : Set ℕ).Pairwise Nat.Coprime := by
  obtain ⟨_,_,_,hab,he⟩ := h
  have hac : a.Coprime c := he ▸ (Nat.coprime_self_add_right.mpr hab)
  have hbc : b.Coprime c := he ▸ (Nat.coprime_add_self_right.mpr hab.symm)
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | contradiction | assumption | exact hab.symm | exact hac.symm | exact hbc.symm

namespace Sextic

def A (x d : ℕ) := x * (x+4*d)^3 * (x+9*d)^2
def B (x d : ℕ) := 432*d^5 * (x+5*d)
def C (x d : ℕ) := (x+10*d) * (x+6*d)^3 * (x+d)^2
def G (x d : ℕ) := Nat.gcd (A x d) (B x d)

lemma identity (x d : ℕ) : A x d + B x d = C x d := by
  unfold A B C
  ring

lemma gcd_bound {x d : ℕ} (hc : x.Coprime d) : G x d ∣ 34560 := by
  have hA : G x d ∣ A x d := Nat.gcd_dvd_left _ _
  have hB : G x d ∣ B x d := Nat.gcd_dvd_right _ _
  have hcop : (A x d).Coprime d :=
    (hc.mul_left (((Nat.coprime_add_mul_right_left _ _ _).mpr hc).pow_left 3)).mul_left
      (((Nat.coprime_add_mul_right_left _ _ _).mpr hc).pow_left 2)
  apply ((Nat.Coprime.of_dvd_left hA hcop).pow_right 11).dvd_of_dvd_mul_right
  let Q := 1040*d^4*x + 800*d^3*x^2 + 220*d^2*x^3 + 25*d*x^4 + x^5
  have he : 34560*d^11 + B x d * Q = 432*d^5*A x d + B x d * (16*d^5) := by
    unfold A B Q
    ring
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hB Q)).mpr
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_left hB _)

lemma rad_bound {x d : ℕ} (hd : 0 < d) :
    radical (A x d * B x d * C x d) ≤ 432*d *
      (radical x * radical (x+4*d) * radical (x+9*d) *
       radical (x+5*d) * radical (x+10*d) * radical (x+6*d) * radical (x+d)) := by
  have ha : radical (A x d) ≤ radical x * radical (x+4*d) * radical (x+9*d) :=
    (rad_mul _ _).trans (Nat.mul_le_mul
      ((rad_mul _ _).trans (Nat.mul_le_mul_left _ (rad_pow _ _))) (rad_pow _ _))
  have hb : radical (B x d) ≤ 432*d * radical (x+5*d) :=
    (rad_mul _ _).trans (Nat.mul_le_mul_right _ <| (rad_mul _ _).trans (Nat.mul_le_mul
      (Nat.radical_le_self_iff.mpr (by decide))
      ((rad_pow _ _).trans (Nat.radical_le_self_iff.mpr hd.ne'))))
  have hc : radical (C x d) ≤ radical (x+10*d) * radical (x+6*d) * radical (x+d) :=
    (rad_mul _ _).trans (Nat.mul_le_mul
      ((rad_mul _ _).trans (Nat.mul_le_mul_left _ (rad_pow _ _))) (rad_pow _ _))
  refine (rad_mul _ _).trans ((Nat.mul_le_mul ((rad_mul _ _).trans
    (Nat.mul_le_mul ha hb)) hc).trans ?_)
  exact le_of_eq (by ring)

lemma c_lower (x d : ℕ) : x^6 ≤ C x d := by
  calc
    _ = x * x^3 * x^2 := by ring
    _ ≤ C x d := Nat.mul_le_mul (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)

noncomputable def Z (x : ℕ) := radical x * radical (x+4) * radical (x+9) *
  radical (x+5) * radical (x+10) * radical (x+6) * radical (x+1)

end Sextic
end E137Proof.Elementary

/-
# Radical budget for the entire interval

Each small prime is charged once per multiple in the interval. We can
then save a full power of the height on rows lacking a witness.
Parts of the prime count are adapted from @FelixDou's R2. The estimate
for the radical of one row comes from @nathanrblum-lab's R2.H2.R1.
-/

namespace E137Proof.Elementary
open Finset UniqueFactorizationMonoid Filter
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1

def smallRad (k x : ℕ) : ℕ :=
  ∏ p ∈ (Nat.primesLE k).filter (fun p => p ∣ x), p

lemma smallRad_pos (k x : ℕ) : 0 < smallRad k x :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos

lemma smallRad_dvd (k x : ℕ) : smallRad k x ∣ x := by
  by_cases hx : x = 0
  · rw [hx]; exact dvd_zero _
  refine dvd_trans ?_ (Nat.prod_primeFactors_dvd x)
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE h₁,h₂,hx⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.lean#L60-L67 (via LTS Wiki)
lemma switch_product (s P : Finset ℕ) :
    (∏ x ∈ s, ∏ p ∈ P.filter (fun p => p ∣ x), p) =
      ∏ p ∈ P, p ^ (s.filter (fun x => p ∣ x)).card := by
  simp only [prod_filter]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro p hp
  rw [← prod_filter, prod_const]

lemma multiples (m n p : ℕ) :
    ((Ioc m (m+n)).filter (fun x => p ∣ x)).card = (m+n)/p - m/p := by
  have hsub : ((Ioc 0 m).filter (fun x => p ∣ x)) ⊆
      ((Ioc 0 (m+n)).filter (fun x => p ∣ x)) := by
    intro x hx
    simp only [mem_filter,mem_Ioc] at hx ⊢
    omega
  have he : ((Ioc m (m+n)).filter (fun x => p ∣ x)) =
      ((Ioc 0 (m+n)).filter (fun x => p ∣ x)) \
        ((Ioc 0 m).filter (fun x => p ∣ x)) := by
    ext x
    simp only [mem_filter,mem_Ioc,Finset.mem_sdiff]
    omega
  rw [he,card_sdiff_of_subset hsub,Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]

lemma scaled_multiples {n k p : ℕ} (m : ℕ) (hp : 0 < p) (hk : k ≤ n) :
    ((Ioc m (m+n)).filter (fun x => p ∣ x)).card * k ≤
      (((Ioc 0 k).filter (fun x => p ∣ x)).card + 2) * n := by
  rw [multiples,Nat.Ioc_filter_dvd_card_eq_div]
  have h₁ : (m+n)/p - m/p ≤ n/p + 1 := by
    rw [Nat.add_div hp, add_assoc, Nat.add_sub_cancel_left]
    split <;> simp
  have h₂ : n/p*k ≤ (k/p+1)*n := by
    have h := Nat.mul_le_mul_left (n/p) (Nat.lt_mul_div_succ k hp).le
    have h' := Nat.mul_le_mul_right (k/p+1) (Nat.div_mul_le_self n p)
    linarith only [h,h']
  linarith only [Nat.mul_le_mul_right k h₁, h₂, hk]

/-- The product of the distinct primes up to k in each of n rows has
geometric mean at most 16 k. No estimate for prime gaps is used. -/
lemma interval_product {k n : ℕ} (m : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (∏ x ∈ Ioc m (m+n), smallRad k x) ≤ (16*k)^n := by
  have hbase : (∏ x ∈ Ioc 0 k, smallRad k x) ≤ k^k := calc
    _ ≤ ∏ _x ∈ Ioc 0 k, k := by
      apply prod_le_prod'
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
      exact (Nat.le_of_dvd h₁ (smallRad_dvd k x)).trans h₂
    _ = k^k := by simp
  have hb : (∏ p ∈ Nat.primesLE k,
        p^(((Ioc 0 k).filter (fun x => p ∣ x)).card + 2)) ≤ (16*k)^k := calc
    _ = (∏ x ∈ Ioc 0 k, smallRad k x) * (primorial k)^2 := by
      simp only [pow_add, prod_mul_distrib, smallRad, switch_product, primorial_eq_prod_primesLE,
        prod_pow]
    _ ≤ k^k * (4^k)^2 := Nat.mul_le_mul hbase (Nat.pow_le_pow_left (primorial_le_four_pow k) _)
    _ = (16*k)^k := by
      rw [mul_pow, mul_comm (k^k), ← pow_mul, mul_comm k 2, pow_mul]
      rfl
  have hpow : (∏ x ∈ Ioc m (m+n), smallRad k x)^k ≤ ((16*k)^n)^k := calc
    _ ≤ ∏ p ∈ Nat.primesLE k, (p^(((Ioc 0 k).filter (fun x => p ∣ x)).card + 2))^n := by
      unfold smallRad
      rw [switch_product,← prod_pow]
      apply prod_le_prod'
      intro p hp
      have hp' := (Nat.prime_of_mem_primesLE hp).pos
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_le_pow_right hp' (scaled_multiples m hp' hkn)
    _ ≤ ((16*k)^k)^n := by rw [prod_pow]; exact Nat.pow_le_pow_left hb _
    _ = ((16*k)^n)^k := by rw [← pow_mul,← pow_mul,mul_comm k n]
  by_contra! h
  exact hpow.not_gt (Nat.pow_lt_pow_left h hk.ne')

def Witness (n x : ℕ) : Prop := ∃ p : ℕ, n < p ∧ p.Prime ∧ p ∣ x ∧ ¬ p^2 ∣ x

lemma smallRad_eq (k : ℕ) {c : ℕ} (hc : c ≠ 0) :
    smallRad k c = ∏ p ∈ c.primeFactors.filter (fun p => p ≤ k), p := by
  unfold smallRad
  have he : (Nat.primesLE k).filter (fun p => p ∣ c) =
      c.primeFactors.filter (fun p => p ≤ k) := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE,Nat.mem_primeFactors]
    tauto
  rw [he]

noncomputable def witnessRows (m n : ℕ) := by
  classical
  exact (Ioc m (m+n)).filter (Witness n)

lemma mem_witnessRows {m n x : ℕ} :
    x ∈ witnessRows m n ↔ x ∈ Ioc m (m+n) ∧ Witness n x := by
  classical
  exact mem_filter

noncomputable def P (m n : ℕ) := ∏ x ∈ Ioc m (m+n), radical x

lemma row_bound {m n x : ℕ} (hx : x ∈ Ioc m (m+n)) (hnm : n ≤ m)
    [Decidable (Witness n x)] :
    radical x ^ 2 ≤ 2*m * smallRad n x * (if Witness n x then 2*m else 1) := by
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  have h0 : 0 < x := by omega
  have hxm : x ≤ 2*m := by omega
  have hs := smallRad_pos n x
  split
  · have hr := (Nat.radical_le_self_iff.mpr h0.ne').trans hxm
    rw [sq]
    exact Nat.mul_le_mul (hr.trans (Nat.le_mul_of_pos_right _ hs)) hr
  next hw =>
    rw [mul_one]
    refine (radical_sq_le_single x h0.ne').trans (Nat.mul_le_mul hxm ?_)
    rw [smallRad_eq n h0.ne']
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      obtain ⟨hp,hp₂⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨hp,le_of_not_gt ?_⟩
      intro hp₁
      exact hw ⟨p,hp₁,Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp,hp₂⟩
    · exact fun p hp _ => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

lemma upper_two {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    (P m n)^2 ≤ (32*m*n)^n * (2*m)^(witnessRows m n).card := by
  classical
  calc
    _ = ∏ x ∈ Ioc m (m+n), (radical x)^2 := (prod_pow ..).symm
    _ ≤ ∏ x ∈ Ioc m (m+n), 2*m * smallRad n x * (if Witness n x then 2*m else 1) :=
      prod_le_prod' fun _ hx => row_bound hx hnm
    _ = (2*m)^n * (∏ x ∈ Ioc m (m+n), smallRad n x) * (2*m)^(witnessRows m n).card := by
      rw [prod_mul_distrib,prod_mul_distrib,←prod_filter,prod_const,prod_const,
        Nat.card_Ioc,Nat.add_sub_cancel_left]
      rfl
    _ ≤ (2*m)^n * (16*n)^n * (2*m)^(witnessRows m n).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (interval_product m hn le_rfl))
    _ = _ := by rw [←mul_pow,show 2*m*(16*n)=32*m*n by ring]

lemma upper_four {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hs : n^2 ≤ 2*m) :
    (P m n)^4 ≤ 8192^n * m^(3*n+2*(witnessRows m n).card) := by
  let W := (witnessRows m n).card
  have hW : W ≤ n := by
    have hsub : witnessRows m n ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp hx).1
    exact (card_le_card hsub).trans_eq (by simp)
  have hbase : (32*m*n)^2 ≤ 2048*m^3 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left ((32*m)^2) hs).trans_eq (by ring)
  calc
    _ = ((P m n)^2)^2 := by rw [←pow_mul]
    _ ≤ ((32*m*n)^n * (2*m)^W)^2 := Nat.pow_le_pow_left (upper_two hn hnm) _
    _ = ((32*m*n)^2)^n * (4^W * (m^2)^W) := by
      rw [mul_pow,←pow_mul,←pow_mul (2*m),mul_comm n 2,mul_comm W 2,pow_mul,
        pow_mul (2*m),mul_pow (2:ℕ) m,mul_pow (2^2:ℕ)]
      rfl
    _ ≤ (2048*m^3)^n * (4^n * (m^2)^W) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hW))
    _ = _ := by
      rw [mul_pow,mul_mul_mul_comm,←mul_pow,←pow_mul,←pow_mul,←pow_add]
      rfl

end E137Proof.Elementary

namespace E137Proof.Elementary
open UniqueFactorizationMonoid Finset Filter

lemma shifted {j n : ℕ} (m : ℕ) (hn : 10 ≤ n) (hj : j ≤ 10) :
    (∏ x ∈ Ioc m (m+(n-10)), radical (x+j)) ≤ P m n := by
  let f : ℕ → ℕ := fun x => x+j
  have hi : Function.Injective f := fun _ _ h => Nat.add_right_cancel h
  have hs : (Ioc m (m+(n-10))).image f ⊆ Ioc m (m+n) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    exact mem_Ioc.mpr ⟨by unfold f; omega,by unfold f; omega⟩
  have h := prod_le_prod_of_subset_of_one_le' (f:=fun x : ℕ => radical x) hs
    (fun x _ _ => Nat.radical_pos x)
  rwa [prod_image hi.injOn] at h

lemma seven_product {m n : ℕ} (hn : 10 ≤ n) :
    (∏ x ∈ Ioc m (m+(n-10)), Sextic.Z x) ≤ (P m n)^7 := by
  have h₀ := shifted m hn (show 0 ≤ 10 by decide)
  simp only [add_zero] at h₀
  simp only [Sextic.Z,prod_mul_distrib]
  rw [show (P m n)^7 = P m n * P m n * P m n * P m n * P m n * P m n * P m n by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul h₀ (shifted m hn (by decide))) (shifted m hn (by decide)))
    (shifted m hn (by decide))) (shifted m hn (by decide))) (shifted m hn (by decide)))
    (shifted m hn (by decide))

end E137Proof.Elementary

namespace E137Proof.Elementary
open Finset Filter
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

-- Uses unique_multiple and transfer_factor from @FelixDou's R2.
/-- Distinct good rows give distinct prime witnesses in the full product. -/
lemma from_witness_rows {m n k : ℕ} (h : k ≤ (witnessRows m n).card) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
      p ∣ (∏ x ∈ Ioc m (m+n), x) ∧ ¬ p^2 ∣ (∏ x ∈ Ioc m (m+n), x) := by
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq h
  have hw : ∀ x ∈ s, ∃ p : ℕ, n < p ∧ p.Prime ∧ p ∣ x ∧ ¬p^2 ∣ x :=
    fun _ hx => (mem_witnessRows.mp (hs hx)).2
  have hi : s ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp (hs hx)).1
  choose! p hn hp hd hn2 using hw
  refine ⟨s.image p,?_,?_⟩
  · rw [card_image_of_injOn, hc]
    intro x hx y hy e
    exact unique_multiple (Or.inl (hn x hx).le) (hi hx) (hi hy) (hd x hx)
      (e.symm ▸ hd y hy)
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact ⟨hp _ hx, transfer_factor (Or.inl (hn _ hx).le) (hi hx) (hp _ hx)
      (hd _ hx) (hn2 _ hx)⟩

def Uniform : Prop := ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
    ∀ k : ℕ, n^(64*k) ≤ 2^n → HasPrimes m n k

lemma eventually_bound (k : ℕ) : ∀ᶠ n : ℕ in atTop, n^(64*k) ≤ 2^n := by
  filter_upwards [negligible,eventually_ge_atTop ((2*k)^2),eventually_ge_atTop 1]
    with n h hn hn'
  have hsmall : 2*k ≤ small n := Nat.le_sqrt'.mpr (by omega)
  exact (Nat.pow_le_pow_right hn' (by omega : 64*k ≤ 32*(small n+1))).trans h.le

theorem fixed_of_uniform (h : Uniform) : Goal := by
  intro k
  filter_upwards [h,eventually_bound k] with n hw hn
  intro m hm
  exact hw m hm k hn

end E137Proof.Elementary

/-
# A numerical high-range bound under a single power inequality

Only the last application in Effective137 needs the effective ABC theorem.
All constants and exponents in this file are natural numbers.
-/

namespace E137Proof.Explicit
open Finset UniqueFactorizationMonoid E137Proof.Elementary

def Control (L : ℕ) : Prop := ∀ a b c : ℕ, Primitive a b c → L ≤ c →
    c^64 ≤ radical (a*b*c)^72

open E137Proof.Elementary.Sextic in
lemma sextic_at {L x : ℕ} (hL : Control L) (hx : L ≤ 2*x) (h0 : 2^2048 ≤ x) :
    x^383 ≤ (Z x)^72 := by
  let K : ℕ := 34560^64 * 432^72
  have hK : K ≤ x := le_trans (by decide +kernel : 34560^64 * 432^72 ≤ 2^2048) h0
  have hgx : 69120 ≤ x := le_trans (by decide +kernel : 69120 ≤ 2^2048) h0
  have hx0 : 0 < x := by omega
  obtain ⟨a,b,c,hp,_,_,hc,hr⟩ := primitive_of_add (by unfold A; positivity)
    (by unfold B; positivity) (identity x 1) (show G x 1 = _ from rfl)
  have hg : G x 1 ≤ 34560 := Nat.le_of_dvd (by decide) (gcd_bound (Nat.coprime_one_right x))
  have hxc : x^6 ≤ 34560*c :=
    (c_lower x 1).trans (hc.le.trans (Nat.mul_le_mul_right _ hg))
  have hcL : L ≤ c := by
    have : 34560*L ≤ 34560*c := calc
      _ ≤ 34560*(2*x) := Nat.mul_le_mul_left _ hx
      _ = 69120*x := by ring
      _ ≤ x*x := Nat.mul_le_mul_right _ hgx
      _ ≤ x^6 := by rw [←sq];exact Nat.pow_le_pow_right hx0 (by decide)
      _ ≤ _ := hxc
    omega
  have hr' : radical (a*b*c) ≤ 432 * Z x := by
    exact hr.trans (by simpa only [Z,mul_one] using rad_bound (x:=x) (d:=1) (by decide))
  apply Nat.le_of_mul_le_mul_left _ hx0
  calc
    _ = x^384 := (pow_succ' x 383).symm
    _ = (x^6)^64 := by rw [←pow_mul]
    _ ≤ (34560*c)^64 := Nat.pow_le_pow_left hxc _
    _ = 34560^64 * c^64 := by rw [mul_pow]
    _ ≤ 34560^64 * (432 * Z x)^72 :=
      Nat.mul_le_mul_left _ ((hL a b c hp hcL).trans (Nat.pow_le_pow_left hr' _))
    _ = K * (Z x)^72 := by unfold K; rw [mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hK

lemma combined_at {L m n : ℕ} (hL : Control L) (hm : L ≤ 2*m) (h0 : 2^2048 ≤ m)
    (hn : 10 ≤ n) : m^(383*(n-10)) ≤ (P m n)^504 := by
  calc
    _ = ∏ _x ∈ Ioc m (m+(n-10)), m^383 := by
      rw [prod_const,Nat.card_Ioc,Nat.add_sub_cancel_left,pow_mul]
    _ ≤ ∏ x ∈ Ioc m (m+(n-10)), (Sextic.Z x)^72 := by
      apply prod_le_prod'
      intro x hx
      have h := (mem_Ioc.mp hx).1.le
      exact (Nat.pow_le_pow_left h _).trans (sextic_at hL (hm.trans (Nat.mul_le_mul_left 2 h)) (h0.trans h))
    _ ≤ ((P m n)^7)^72 := by rw [prod_pow]; exact Nat.pow_le_pow_left (seven_product hn) _
    _ = _ := by rw [←pow_mul]

lemma upper_quarter_at {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hs : n^2 ≤ 8*m) :
    (P m n)^4 ≤ 32768^n * m^(3*n+2*(witnessRows m n).card) := by
  let W := (witnessRows m n).card
  have hW : W ≤ n := by
    have hsub : witnessRows m n ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp hx).1
    exact (card_le_card hsub).trans_eq (by simp)
  have hbase : (32*m*n)^2 ≤ 8192*m^3 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left ((32*m)^2) hs).trans_eq (by ring)
  calc
    _ = ((P m n)^2)^2 := by rw [←pow_mul]
    _ ≤ ((32*m*n)^n * (2*m)^W)^2 := Nat.pow_le_pow_left (upper_two hn hnm) _
    _ = ((32*m*n)^2)^n * (4^W * (m^2)^W) := by
      rw [mul_pow,←pow_mul,←pow_mul (2*m),mul_comm n 2,mul_comm W 2,pow_mul,
        pow_mul (2*m),mul_pow (2:ℕ) m,mul_pow (2^2:ℕ)]
      rfl
    _ ≤ (8192*m^3)^n * (4^n * (m^2)^W) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hW))
    _ = _ := by
      rw [mul_pow,mul_mul_mul_comm,←mul_pow,←pow_mul,←pow_mul,←pow_add]
      rfl

theorem rows_quarter_at {L m n : ℕ} (hL : Control L) (hl : L ≤ 2*m) (hm0 : 2^2048 ≤ m)
    (hn : 61280 ≤ n) (h : n^2 < 4*(m+n)) : n ≤ 64 * (witnessRows m n).card := by
  have hd : 8*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hnm : n ≤ m := by omega
  have hm : 1 < m := by omega
  have hs : n^2 ≤ 8*m := by omega
  have hbig : 32768^126 ≤ m :=
    le_trans (by decide +kernel : 32768^126 ≤ 2^2048) hm0
  have hlo := combined_at hL hl hm0 (by omega : 10 ≤ n)
  let W := (witnessRows m n).card
  have hle : m^(383*(n-10)) ≤ m^(379*n+252*W) := calc
    _ ≤ (P m n)^504 := hlo
    _ = ((P m n)^4)^126 := by rw [←pow_mul]
    _ ≤ (32768^n * m^(3*n+2*W))^126 :=
      Nat.pow_le_pow_left (upper_quarter_at (by omega) hnm hs) _
    _ = (32768^126)^n * m^((3*n+2*W)*126) := by
      rw [mul_pow,←pow_mul,←pow_mul, mul_comm n 126,pow_mul (32768:ℕ)]
    _ ≤ m^n * m^((3*n+2*W)*126) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbig _)
    _ = _ := by rw [←pow_add,show n+(3*n+2*W)*126=379*n+252*W by ring]
  have hcount := (Nat.pow_le_pow_iff_right hm).mp hle
  change n ≤ 64 * W
  omega

theorem rows_at {L m n : ℕ} (hL : Control L) (hl : L ≤ n) (hn0 : 2^2048 ≤ n)
    (h : n^2 < m+n) : n ≤ 64 * (witnessRows m n).card := by
  have hn : 61280 ≤ n := le_trans (by decide +kernel : 61280 ≤ 2^2048) hn0
  have hd : 2*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hm : n ≤ m := by omega
  exact rows_quarter_at hL (by omega) (hn0.trans hm) hn (by omega)

end E137Proof.Explicit

/-
# One defect at one scale, sufficient for the seven-shift proof

Only defect 1/9 occurs here. The argument uses the finite-list ingredients
directly. The final theorem needs neither a prime number theorem nor the
general integer ABC theorem as an intermediate declaration.

The list selection, triple ordering and choice of inputs to assemble adapt
OpenAI's Rational/{Deduction,Reduction}.lean in openai/math
at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/

namespace E137Proof.OneScale

open Filter OAI.NumberTheory.ABC.Rational
open E137Proof.Elementary E137Proof.Explicit

def AtOneScale : Prop :=
  ∃ P : Param, 100 * P.eps = 1/9 ∧
    ∀ t : Fin P.length → Triple, (∀ i, P.Bad (t i)) → ¬ P.Spaced t

open OAI.NumberTheory.ABC in
theorem one_scale : AtOneScale := by
  obtain ⟨P,hP,he,_⟩ := Param.choose (η := 1/9) (by norm_num) (by norm_num)
  exact ⟨P,he,Rational.assemble (integerObstruction_of_finiteObstruction finite_obstruction)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma P hP⟩

theorem bounded (hs : AtOneScale) :
    ∃ B : ℝ, ∀ t : Triple, t.R ≤ (1-1/9) * t.H → t.H ≤ B := by
  obtain ⟨P,he,hno⟩ := hs
  by_contra! hu
  have step : ∀ s : Finset Triple, (∀ t ∈ s, P.Bad t) →
      ∃ y : Triple, P.Bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B,hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y,hy,hy'⟩ := hu (max ((P.k : ℝ)^3) B)
    refine ⟨y,⟨le_trans (le_max_left ..) hy'.le, ?_⟩,?_⟩
    · rw [he]
      exact hy
    · intro t ht
      exact le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hy'.le)
  obtain ⟨t,hbad,hspace⟩ := exists_seq_of_forall_finset_exists P.Bad
    (fun x y => P.scale.separation * x.H ≤ y.H) step
  exact hno (fun i => t i.val) (fun i => hbad i.val) (fun i j => hspace i.val j.val)

theorem one_power : ∃ L, Control L := by
  obtain ⟨B,hB⟩ := bounded one_scale
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp B)
  refine ⟨L,?_⟩
  intro a b c hp hc
  rcases hp with ⟨ha,hb,hc0,hcop,hadd⟩
  obtain ⟨t,ht,hs⟩ : ∃ t : Triple, t.c = c ∧ t.a * t.b = a*b := by
    rcases le_total a b with h | h
    · exact ⟨⟨a,b,c,ha,h,hadd,hcop⟩,rfl,rfl⟩
    · exact ⟨⟨b,a,c,hb,h,(add_comm ..).trans hadd,hcop.symm⟩,rfl,mul_comm ..⟩
  have htB : B < t.H := by
    rw [Triple.H,ht]
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hc0)).2
      (hL.trans_le (by exact_mod_cast hc))
  have hh : (1-1/9) * t.H < t.R := lt_of_not_ge (fun h => htB.not_ge (hB t h))
  unfold Triple.H Triple.R at hh
  rw [ht,hs] at hh
  have hr : 0 < UniqueFactorizationMonoid.radical (a*b*c) := Nat.radical_pos _
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Nat.radical_eq_prod_primeFactors]
  change (1-1/9:ℝ) * Real.log c < Real.log ((((a*b*c).primeFactors.prod id : ℕ) : ℝ)) at hh
  change (64:ℝ) * Real.log c ≤ 72 * Real.log ((((a*b*c).primeFactors.prod id : ℕ) : ℝ))
  linarith only [hh]

theorem many : Uniform := by
  obtain ⟨L,hL⟩ := one_power
  filter_upwards [low,eventually_ge_atTop L,eventually_ge_atTop (2^2048),
    eventually_ge_atTop 2] with n hlo hl hbig hn
  intro m hm k hk
  by_cases h : m+n ≤ n^2
  · exact hlo m hm h k hk
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hn (64*k)).trans hk)
  have hw := rows_at hL hl hbig (lt_of_not_ge h)
  exact from_witness_rows (by omega)

theorem solution : Goal := fixed_of_uniform many

end E137Proof.OneScale

theorem OMA.solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := by
  exact E137Proof.OneScale.solution

#print axioms E137Proof.OneScale.one_scale
#print axioms E137Proof.OneScale.bounded
#print axioms E137Proof.OneScale.one_power
#print axioms E137Proof.OneScale.many
#print axioms E137Proof.OneScale.solution
#print axioms OMA.solution
