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
-- Three shifts. A square family at defect 1/64. Requires external results.
-- Apache-2.0. Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.lean#L166-L195 (via LTS Wiki)
-- @FelixDou, truncated to the two transfer lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2.R1.lean (via LTS Wiki)
-- @nathanrblum-lab, truncated to the single row estimate.

/-! # Erdős 137 via three shifts, decreasing gaps and a square family -/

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

end E137Proof.Elementary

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

end E137Proof.Elementary

/-
# A prime count from a sixfold dilation

Cover every prime in (m, 6m] by two binomial coefficients. Then bound
the number of different prime factors of a single binomial coefficient
without any finer information on their exponents. This supplies a
separate low-range proof, avoiding the prime number theorem.
-/

namespace E137Proof.Quartic
open Finset Filter Chebyshev Real E137Proof.Elementary

lemma carry {p N k : ℕ} (hp : p.Prime) (hk : k ≤ N)
    (hc : p ≤ k%p + (N-k)%p) : p ∣ N.choose k := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hp hk (show Nat.log p N < Nat.log p N + 2 by omega)]
  apply ne_of_gt
  apply card_pos.mpr
  refine ⟨1,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,?_⟩⟩
  simpa only [pow_one] using hc

lemma cover {m p : ℕ} (hp : p.Prime) (lo : m < p) (hi : p ≤ 6*m) :
    p ∣ (6*m).choose (3*m) * (3*m).choose m := by
  have rem (a : ℕ) (ha : p ≤ a) (hb : a < 2*p) : a%p = a-p := by
    rw [Nat.mod_eq_sub_mod ha,Nat.mod_eq_of_lt (by omega)]
  by_cases h3 : 3*m < p
  · exact dvd_mul_of_dvd_left (hp.dvd_choose h3 (by omega) hi) _
  by_cases h2 : 2*m < p
  · exact dvd_mul_of_dvd_right (hp.dvd_choose lo (by omega) (by omega)) _
  by_cases h : 2*p ≤ 3*m
  · apply dvd_mul_of_dvd_right
    apply carry hp (by omega)
    rw [Nat.mod_eq_of_lt lo,rem _ (by omega) (by omega)]
    omega
  · apply dvd_mul_of_dvd_left
    apply carry hp (by omega)
    rw [show 6*m-3*m=3*m by omega,rem _ (by omega) (by omega)]
    omega

theorem primorial_six (m : ℕ) : primorial (6*m) ≤ 2^(11*m) := by
  have hd : primorial (6*m) ∣ primorial m * ((6*m).choose (3*m) * (3*m).choose m) := by
    rw [primorial_eq_prod_primesLE]
    apply prod_primes_dvd _ (fun _ hp => (Nat.prime_of_mem_primesLE hp).prime)
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    by_cases h : p ≤ m
    · exact dvd_mul_of_dvd_left (hpp.dvd_primorial_iff.mpr h) _
    · exact dvd_mul_of_dvd_right (cover hpp (by omega) (Nat.mem_primesLE.mp hp).1) _
  have ha := Nat.choose_pos (by omega : 3*m ≤ 6*m)
  have hb := Nat.choose_pos (by omega : m ≤ 3*m)
  calc
    _ ≤ primorial m * ((6*m).choose (3*m) * (3*m).choose m) :=
      Nat.le_of_dvd (Nat.mul_pos (primorial_pos m) (Nat.mul_pos ha hb)) hd
    _ ≤ 4^m * (2^(6*m) * 2^(3*m)) := Nat.mul_le_mul (primorial_le_four_pow m)
      (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _))
    _ = _ := by
      rw [show (4:ℕ) = 2^2 by decide,←pow_mul,←pow_add,←pow_add]
      congr 1
      omega

lemma theta_six {n : ℕ} (h : 10000 ≤ n) : theta n ≤ 1.28*(n:ℝ) := by
  let m := (n+5)/6
  have hs : n ≤ 6*m := by unfold m; omega
  have hu : 6*(m:ℝ) ≤ n+5 := by exact_mod_cast (by unfold m; omega : 6*m ≤ n+5)
  have hb : (10000:ℝ) ≤ n := by exact_mod_cast h
  have hp := (primorial_mono hs).trans (primorial_six m)
  rw [theta_eq_log_primorial,Nat.floor_natCast]
  calc
    _ ≤ log ((2:ℝ)^(11*m)) := log_le_log
      (by exact_mod_cast primorial_pos n) (by exact_mod_cast hp)
    _ = (11*(m:ℝ))*log 2 := by rw [log_pow,Nat.cast_mul,Nat.cast_ofNat]
    _ ≤ _ := by
      have hle := mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity : (0:ℝ) ≤ 11*m)
      linarith only [hle,hu,hb]

lemma pi_eventual : ∀ᶠ n : ℕ in atTop,
    (Nat.primeCounting n:ℝ)*log n ≤ 1.30*n := by
  have herr := integral_theta_div_log_sq_isLittleO.bound (by norm_num : (0:ℝ) < 0.01)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually herr,
    eventually_ge_atTop 10000] with n he hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hl : 0 < log (n:ℝ) := log_pos (by linarith)
  have ht := primeCounting_eq_theta_div_log_add_integral h2
  rw [Nat.floor_natCast] at ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ) < n / log n)] at he
  apply (le_div_iff₀ hl).mp
  rw [ht]
  have hθ := theta_six hn
  rw [←mul_div_assoc] at he
  refine (add_le_add le_rfl ((le_abs_self _).trans he)).trans ?_
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by linarith) hl.le

lemma choose_power {N n : ℕ} (hn : 4 ≤ n) (hl : 2*n ≤ N) :
    Nat.centralBinom n ≤ (2*n)^(N.choose n).primeFactors.card := by
  let r := (N.choose n).primeFactors.card
  change Nat.centralBinom n ≤ (2*n)^r
  by_cases hr : n ≤ r
  · calc
      _ ≤ 2^(2*n) := Nat.choose_le_two_pow _ _
      _ = 4^n := by rw [pow_mul];rfl
      _ ≤ (2*n)^r := (Nat.pow_le_pow_left (by omega : 4 ≤ 2*n) _).trans
        (Nat.pow_le_pow_right (by omega) hr)
  have hpos := Nat.choose_pos (by omega : n ≤ N)
  have hu : N.choose n ≤ N^r := calc
    _ = ∏ p ∈ (N.choose n).primeFactors, p^(N.choose n).factorization p :=
      (Nat.prod_factorization_pow_eq_self hpos.ne').symm
    _ ≤ ∏ _ ∈ (N.choose n).primeFactors, N :=
      prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
    _ = N^r := by rw [prod_const]
  have h := comparison (a:=N) (b:=2*n) hl hl (by rw [mul_comm])
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < N) : 0 < N^n)
  calc
    _ ≤ (2*n)^n * N^r := h.trans (Nat.mul_le_mul_left _ hu)
    _ = (2*n)^(n-r) * (2*n)^r * N^r := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    _ ≤ N^(n-r) * (2*n)^r * N^r := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _))
    _ = N^n * (2*n)^r := by rw [mul_right_comm,←pow_add,Nat.sub_add_cancel (by omega)]

lemma total_card (N n : ℕ) :
    (N.choose n).primeFactors.card ≤ Nat.primeCounting n + (tailFactors N n).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply le_trans _ (card_union_le (Nat.primesLE n) (tailFactors N n))
  apply card_le_card
  intro p hp
  rcases le_or_gt p n with h|h
  · exact mem_union.mpr (Or.inl (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors hp⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp,h⟩))

lemma contradiction_log {n k : ℕ} (hn : 2^100 ≤ n) (hk : 1 ≤ k)
    (hpi : (Nat.primeCounting n:ℝ)*log n ≤ 1.30*n)
    (hkn : n^(32*k) ≤ 2^n)
    (hf : 4^n ≤ n * (2*n)^(Nat.primeCounting n+k)) : False := by
  have hnn : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hlarge := log_le_log (by positivity : (0:ℝ)<2^100)
    (by exact_mod_cast hn : (2:ℝ)^100 ≤ n)
  rw [log_pow,Nat.cast_ofNat] at hlarge
  have hkn' := log_le_log (by positivity : (0:ℝ)<(n:ℝ)^(32*k))
    (by exact_mod_cast hkn : (n:ℝ)^(32*k) ≤ 2^n)
  rw [log_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat] at hkn'
  have hf' := log_le_log (by positivity : (0:ℝ)<4^n)
    (by exact_mod_cast hf : (4:ℝ)^n ≤ (n:ℝ)*(2*n)^(Nat.primeCounting n+k))
  rw [log_pow,show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat,
      log_mul hn'.ne' (by positivity),log_pow,log_mul (by norm_num) hn'.ne',Nat.cast_add] at hf'
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hgap := mul_le_mul_of_nonneg_left hlarge
    (show (0:ℝ) ≤ (Nat.primeCounting n:ℝ)+k by positivity)
  have hlow := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hn'.le
  have hupp := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hn'.le
  linarith only [hlow,hupp,hgap,hkn',hf',hpi,hn',mul_le_mul_of_nonneg_right hk' hlog]

theorem ratio_supply : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 2*n ≤ N →
    ∀ k : ℕ, n^(32*k) ≤ 2^n → k ≤ (tailFactors N n).card := by
  filter_upwards [pi_eventual,eventually_ge_atTop (2^100)] with n hpi hn
  intro N hN k hk
  by_contra! h
  have h1 : 4 ≤ n := by omega
  refine contradiction_log hn (by omega : 1 ≤ k) hpi hk ?_
  have hcount := total_card N n
  have hc := Nat.four_pow_lt_mul_centralBinom n h1
  exact hc.le.trans (Nat.mul_le_mul_left _
    ((choose_power h1 hN).trans (Nat.pow_le_pow_right (by omega) (by omega))))

theorem ratio_low : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m+n ≤ n^2 →
    ∀ k : ℕ, n^(64*k) ≤ 2^n → HasPrimes m n k := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp ratio_supply
  filter_upwards [eventually_ge_atTop (2*B+4)] with n hn
  intro m hm hu k hk
  by_cases h : n ≤ m
  · exact transfer (hB n (by omega) (m+n) (by omega) k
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
  exact transfer (hB b (by omega) (b+b) (by omega) k h₄)
    (by unfold b; omega) (by unfold b; omega) h₃ (Or.inr (by unfold b; omega))

end E137Proof.Quartic

namespace E137Proof.Elementary
open UniqueFactorizationMonoid

lemma rad_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) :
    radical a ≤ radical b :=
  Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical h hb.ne')

lemma rad_mul (a b : ℕ) : radical (a*b) ≤ radical a * radical b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd

lemma rad_pow (a i : ℕ) : radical (a^i) ≤ radical a :=
  Nat.le_of_dvd (Nat.radical_pos _) radical_pow_dvd

end E137Proof.Elementary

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

namespace E137Proof.Cubic
open Finset Filter E137Proof.Elementary
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

lemma gap {p q n d : ℕ} (hp : n < p) (hpq : p < q) (hd : 0 < d) :
    p^2*d+n < q^2*d := by
  calc
    _ < (p^2+n+1)*d := by
      rw [add_mul,add_mul,one_mul]
      have : n ≤ n*d := Nat.le_mul_of_pos_right _ hd
      omega
    _ ≤ q^2*d := Nat.mul_le_mul_right d (by nlinarith)

lemma quotient_count {m n : ℕ} (hn : 0 < n) (s : Finset ℕ)
    (hall : ∀ p ∈ s, n < p ∧ ∃ x ∈ Ioc m (m+n), p^2 ∣ x) :
    s.card ≤ (m+n)/n^2 := by
  have ex : ∀ p ∈ s, ∃ d, p^2*d ∈ Ioc m (m+n) := by
    intro p hp
    obtain ⟨x,hx,d,rfl⟩ := (hall p hp).2
    exact ⟨d,hx⟩
  choose! f hf using ex
  have lo : ∀ p ∈ s, 0 < f p := by
    intro p hp
    have h := (mem_Ioc.mp (hf p hp)).1
    exact Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at h; omega)
  have ne : ∀ p ∈ s, ∀ q ∈ s, p < q → f p ≠ f q := by
    intro p hp q hq hlt e
    have a := gap (hall p hp).1 hlt (lo p hp)
    have b := (mem_Ioc.mp (hf p hp)).1
    have c := (mem_Ioc.mp (hf q hq)).2
    rw [←e] at c
    omega
  calc
    s.card ≤ (Ioc 0 ((m+n)/n^2)).card := by
      apply card_le_card_of_injOn f
      · intro p hp
        refine mem_Ioc.mpr ⟨lo p hp,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
        rw [mul_comm]
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hall p hp).1.le _)).trans
          (mem_Ioc.mp (hf p hp)).2
      · intro p hp q hq he
        exact le_antisymm (le_of_not_gt fun h => ne _ hq _ hp h he.symm)
          (le_of_not_gt fun h => ne _ hp _ hq h he)
    _ = _ := by rw [Nat.card_Ioc,Nat.sub_zero]

end E137Proof.Cubic

/-
# Distinct gap vectors for large square divisors in a short interval

For p > n, put a(p) = a if p²a lies in (m,m+n]. For each fixed positive
h, the difference a(p) - a(p+h) strictly decreases as p increases
through admissible pairs. No primality condition is used.
-/

namespace E137Proof.Pairs
open Finset

lemma gap {p q n d : ℕ} (hp : n < p) (hpq : p < q) (hd : 0 < d) :
    p^2*d+n < q^2*d := by
  calc
    _ < (p^2+n+1)*d := by
      rw [add_mul,add_mul,one_mul]
      have : n ≤ n*d := Nat.le_mul_of_pos_right _ hd
      omega
    _ ≤ q^2*d := Nat.mul_le_mul_right d (by nlinarith)

lemma anti {m n p r a c : ℕ} (hp : n < p) (hr : p < r)
    (ha : p^2*a ∈ Ioc m (m+n)) (hc : r^2*c ∈ Ioc m (m+n)) : c < a := by
  obtain ⟨hl,_⟩ := mem_Ioc.mp ha
  obtain ⟨_,hu⟩ := mem_Ioc.mp hc
  have h := gap hp hr (Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hl; omega) : 0 < a)
  by_contra! hh
  have := Nat.mul_le_mul_left (r^2) hh
  omega

lemma bounds {m n p h a b : ℕ} (hp : n < p) (hh : 0 < h)
    (ha : p^2*a ∈ Ioc m (m+n)) (hb : (p+h)^2*b ∈ Ioc m (m+n)) :
    p^2*(a-b) < (2*p*h+h^2)*b+p ∧ (2*p*h+h^2)*b < p^2*(a-b)+p := by
  have hba := anti hp (by omega) ha hb
  have e : p^2*a + (2*p*h+h^2)*b = p^2*(a-b) + (p+h)^2*b := by
    conv_lhs => lhs; rhs; rw [←Nat.sub_add_cancel hba.le]
    ring
  obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp hb
  omega

theorem gap_drop {m n p r h a b c d : ℕ} (hp : n < p) (hr : p < r) (hh : 0 < h)
    (ha : p^2*a ∈ Ioc m (m+n)) (hb : (p+h)^2*b ∈ Ioc m (m+n))
    (hc : r^2*c ∈ Ioc m (m+n)) (hd : (r+h)^2*d ∈ Ioc m (m+n)) :
    c-d < a-b := by
  have hdb := anti (by omega) (by omega) hb hd
  have h₁ := (bounds hp hh ha hb).2
  have h₂ := (bounds (show n < r by omega) hh hc hd).1
  have v : p*(2*r*h+h^2)*d+2*p*r ≤ r*(2*p*h+h^2)*b := by
    calc
      _ ≤ p*(2*r*h+h^2)*(d+1) := by
        rw [Nat.mul_succ]
        apply Nat.add_le_add_left
        calc
          _ ≤ 2*p*r*h := Nat.le_mul_of_pos_right _ hh
          _ = p*(2*r*h) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      _ ≤ p*(2*r*h+h^2)*b := Nat.mul_le_mul_left _ hdb
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        rw [mul_add,mul_add r,show p*(2*r*h)=r*(2*p*h) by ring]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr.le) _
  have z : p*r*r*(c-d) < p*r*p*(a-b) := by
    have h₃ := Nat.mul_lt_mul_of_pos_left h₁ (show 0 < r by omega)
    have h₄ := Nat.mul_lt_mul_of_pos_left h₂ (show 0 < p by omega)
    nlinarith only [v,h₃,h₄]
  by_contra! h
  exact (not_le_of_gt z) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr.le) h)

end E137Proof.Pairs

/-
# Counting square divisors with a bounded base and quotient

Map each point either to a short forward gap vector or to a block
number along the coordinate p + M - a(p).
-/

namespace E137Proof.Pairs
open Finset

theorem bounded {m n G M : ℕ} (hG : 0 < G) (s : Finset ℕ)
    (f : ℕ → ℕ) (hs : ∀ p ∈ s,
      n < p ∧ p ≤ M ∧ f p ≤ M ∧ p^2*f p ∈ Ioc m (m+n)) :
    s.card ≤ G^2 + (2*M)/G + 1 := by
  classical
  have dec : ∀ p ∈ s, ∀ q ∈ s, p < q → f q < f p := by
    intro p hp q hq h
    exact anti (hs p hp).1 h (hs p hp).2.2.2 (hs q hq).2.2.2
  let a := s.filter (fun p => ∃ q ∈ s, p < q ∧ q-p ≤ G ∧ f p-f q ≤ G)
  have ha : ∀ p ∈ a, p ∈ s ∧ ∃ q ∈ s, p < q ∧ q-p ≤ G ∧ f p-f q ≤ G :=
    fun _ hp => mem_filter.mp hp
  choose! t ht using (show ∀ p ∈ a, ∃ q ∈ s, p < q ∧ q-p ≤ G ∧ f p-f q ≤ G from
    fun p hp => (ha p hp).2)
  let v := fun p => (t p-p, f p-f (t p))
  have collide : ∀ p ∈ a, ∀ r ∈ a, p < r → v p ≠ v r := by
    intro p hp r hr h e
    have he : t p-p=t r-r := congrArg Prod.fst e
    have hj : f p-f (t p)=f r-f (t r) := congrArg Prod.snd e
    obtain ⟨hp',_⟩ := ha p hp
    obtain ⟨hr',_⟩ := ha r hr
    obtain ⟨hp₁,hp₂,_⟩ := ht p hp
    obtain ⟨hr₁,hr₂,_⟩ := ht r hr
    let k := t p-p
    have hp₃ : (p+k)^2*f (t p) ∈ Ioc m (m+n) := by
      rw [show p+k=t p by unfold k; omega]
      exact (hs _ hp₁).2.2.2
    have hr₃ : (r+k)^2*f (t r) ∈ Ioc m (m+n) := by
      rw [show r+k=t r by unfold k; omega]
      exact (hs _ hr₁).2.2.2
    have := gap_drop (hs p hp').1 h (show 0 < k by unfold k; omega)
      (hs p hp').2.2.2 hp₃ (hs r hr').2.2.2 hr₃
    omega
  have ca : a.card ≤ G^2 := by
    calc
      _ ≤ ((Ioc 0 G) ×ˢ (Ioc 0 G)).card := by
        apply card_le_card_of_injOn v
        · intro p hp
          obtain ⟨hi,hj,hk,hl⟩ := ht p hp
          have := dec p (ha p hp).1 _ hi hj
          change (t p-p, f p-f (t p)) ∈ _
          exact mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega,hk⟩,mem_Ioc.mpr ⟨by omega,hl⟩⟩
        · intro p hp q hq e
          exact le_antisymm (le_of_not_gt fun h => collide _ hq _ hp h e.symm)
            (le_of_not_gt fun h => collide _ hp _ hq h e)
      _ = _ := by rw [card_product,Nat.card_Ioc,Nat.sub_zero,sq]
  let z := fun p => p+M-f p
  have wide : ∀ p ∈ s \ a, ∀ q ∈ s \ a, p < q → z p / G < z q / G := by
    intro p hp q hq h
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
    have hq' := (mem_sdiff.mp hq).1
    have neg : ¬ (q-p ≤ G ∧ f p-f q ≤ G) :=
      fun e => hn (mem_filter.mpr ⟨hp',q,hq',h,e⟩)
    have hf := dec p hp' q hq' h
    have hsmall := (hs p hp').2.2.1
    have he : z p + G ≤ z q := by unfold z; omega
    have hw : (z p + G) / G ≤ z q / G := Nat.div_le_div_right he
    rw [Nat.add_div_right _ hG] at hw
    exact hw
  have cw : (s \ a).card ≤ 2*M/G+1 := by
    refine le_trans ?_ (le_of_eq (card_range (2*M/G+1)))
    apply card_le_card_of_injOn (fun p => z p/G)
    · intro p hp
      have := (hs p (mem_sdiff.mp hp).1).2.1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by unfold z; omega)))
    · intro p hp q hq e
      exact le_antisymm (le_of_not_gt fun h => (wide _ hq _ hp h).ne e.symm)
        (le_of_not_gt fun h => (wide _ hp _ hq h).ne e)
  rw [card_sdiff_of_subset (show a ⊆ s from filter_subset _ _)] at cw
  omega

end E137Proof.Pairs

/-
# An elementary height range extending past the cube

T is one more than the integer eighth root of n. Split at p = nT².
The complementary bases and quotients belong to a box of side 2nT².
-/

namespace E137Proof.Pairs
open Finset

def T (n : ℕ) := (n.sqrt.sqrt.sqrt)+1

lemma bounds_T {n : ℕ} (hn : 1 ≤ n) : n ≤ T n^8 ∧ T n^8 ≤ 256*n := by
  let r := n.sqrt.sqrt.sqrt
  have h : r^8 ≤ n := by
    have hs := Nat.sqrt_le' n
    have ht := Nat.sqrt_le' n.sqrt
    have hu := Nat.sqrt_le' n.sqrt.sqrt
    exact le_trans (show r^8 ≤ n.sqrt^2 by
      rw [show 8=2*2*2 by decide,pow_mul,pow_mul r]
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hu 2).trans ht) _) hs
  have u : n < T n^8 := by
    by_contra! e
    rw [show 8=2*2*2 by decide,pow_mul,pow_mul (T n)] at e
    have hle : T n ≤ r := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr e))
    exact (Nat.not_succ_le_self r) hle
  have hr : 1 ≤ r := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    simpa using hn
  refine ⟨u.le,?_⟩
  calc
    _ ≤ (2*r)^8 := Nat.pow_le_pow_left (by change r + 1 ≤ _; omega) _
    _ = 256*r^8 := by rw [mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem count {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) (hh : m^4 < n^13)
    (s : Finset ℕ) (hall : ∀ p ∈ s, n < p ∧ ∃ x ∈ Ioc m (m+n), p^2 ∣ x) :
    s.card ≤ 8*(T n)^7 := by
  let t := T n
  have ht : 1 ≤ t := Nat.succ_pos _
  have ht8 : n ≤ t^8 := (bounds_T hn).1
  have e : m ≤ n^3*t^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ ≤ n^13 := hh.le
      _ = n^12*n := by ring
      _ ≤ n^12*t^8 := Nat.mul_le_mul_left _ ht8
      _ = _ := by ring
  have hu : m+n ≤ 2*n^3*t^2 := by
    rw [mul_assoc]
    omega
  let L := n*t^2
  let a := s.filter (fun p => p ≤ L)
  have hL : 0 < L := by unfold L; positivity
  have hfar : (s \ a).card ≤ 2*t^6 := by
    have hnL : n ≤ L := Nat.le_mul_of_pos_right _ (by positivity : 0 < t^2)
    have hu' : m+L ≤ 2*n^3*t^2 := by
      have ha : L ≤ n^3*t^2 :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 3 ≠ 0) n)
      rw [mul_assoc]
      omega
    refine (Cubic.quotient_count (m:=m) hL _ ?_).trans ?_
    · intro p hp
      obtain ⟨hs,hn'⟩ := mem_sdiff.mp hp
      obtain ⟨x,hx,hd⟩ := (hall p hs).2
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
      exact ⟨lt_of_not_ge (fun e => hn' (mem_filter.mpr ⟨hs,e⟩)),x,mem_Ioc.mpr ⟨lo,by omega⟩,hd⟩
    · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < L^2)
      calc
        _ ≤ m+L := Nat.div_mul_le_self _ _
        _ ≤ 2*n^3*t^2 := hu'
        _ = 2*n^2*t^2*n := by ring
        _ ≤ 2*n^2*t^2*t^8 := Nat.mul_le_mul_left _ ht8
        _ = _ := by unfold L; ring
  have ex : ∀ p ∈ a, ∃ d, p^2*d ∈ Ioc m (m+n) := by
    intro p hp
    obtain ⟨x,hx,d,rfl⟩ := (hall p (mem_filter.mp hp).1).2
    exact ⟨d,hx⟩
  choose! f hf using ex
  have hnear : a.card ≤ t^6+4*t^7+1 := by
    refine (bounded (show 0 < t^3 by positivity) a f (M:=2*L) (m:=m) (n:=n) ?_).trans ?_
    · intro p hp
      obtain ⟨hps,hpL⟩ := mem_filter.mp hp
      have hnp := (hall _ hps).1
      refine ⟨hnp,by omega,?_,hf p hp⟩
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < n^2)
      calc
        _ ≤ p^2*f p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hnp.le _)
        _ ≤ m+n := (mem_Ioc.mp (hf p hp)).2
        _ ≤ 2*n^3*t^2 := hu
        _ = _ := by unfold L; ring
    · have hd : 2*(2*L)/t^3 ≤ 4*t^7 := by
        apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^3)
        calc
          _ ≤ 2*(2*L) := Nat.div_mul_le_self _ _
          _ = 4*t^2*n := by unfold L; ring
          _ ≤ 4*t^2*t^8 := Nat.mul_le_mul_left _ ht8
          _ = _ := by ring
      rw [←pow_mul]
      exact Nat.succ_le_succ (Nat.add_le_add_left hd _)
  rw [card_sdiff_of_subset (show a ⊆ s from filter_subset _ _)] at hfar
  have h₁ : t^6 ≤ t^7 := Nat.pow_le_pow_right ht (by decide)
  have h₂ : 0 < t^7 := by positivity
  change s.card ≤ 8*t^7
  omega

end E137Proof.Pairs

/-
# The elementary part of the three-shift proof
-/

namespace E137Proof.Pairs
open Finset Filter E137Proof.Elementary
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

lemma slack : ∀ᶠ n : ℕ in atTop, n^(64*(8*T n^7)) ≤ 2^n := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_bound 16384)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (B^8)] with n hn hb
  obtain ⟨hl,hh⟩ := bounds_T hn
  have ht := (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp (hb.trans hl)
  apply (Nat.pow_le_pow_iff_left (by decide : 256 ≠ 0)).mp
  calc
    _ ≤ ((T n^8)^(64*(8*T n^7)))^256 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hl _) _
    _ = ((T n)^(64*16384))^(T n^7) := by
      simp only [←pow_mul]
      refine congrArg (fun e : ℕ => (T n)^e) ?_
      ring
    _ ≤ (2^(T n))^(T n^7) := Nat.pow_le_pow_left (hB _ ht) _
    _ = 2^(T n^8) := by rw [←pow_mul,show T n*T n^7=T n^8 by ring]
    _ ≤ 2^(256*n) := Nat.pow_le_pow_right (by decide) hh
    _ = _ := by rw [←pow_mul, mul_comm (256:ℕ) n]

theorem low : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m^4 < n^13 →
    ∀ k : ℕ, n^(64*k) ≤ 2^n → HasPrimes m n k := by
  classical
  filter_upwards [Quartic.ratio_low,Quartic.ratio_supply,slack,eventually_ge_atTop 2]
    with n hsmall hlarge hne hn
  intro m hm hu k hk
  by_cases hl : n ≤ m
  case neg => exact hsmall m hm (by nlinarith) k hk
  let d := 8*T n^7
  have hk' : n^(32*(k+d)) ≤ 2^n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = n^(64*k)*n^(64*d) := by
        rw [←pow_add,←pow_mul]
        refine congrArg (fun e : ℕ => n^e) ?_
        ring
      _ ≤ 2^n * 2^n := Nat.mul_le_mul hk
        hne
      _ = _ := (sq _).symm
  let s := tailFactors (m+n) n
  let bad := s.filter (fun p => ∃ x ∈ Ioc m (m+n), p^2 ∣ x)
  have hbad : bad.card ≤ d := by
    apply count (by omega) hl hu
    intro p hp
    obtain ⟨hs,hx⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hs).2,hx⟩
  have hsize : k+d ≤ s.card := hlarge (m+n) (by omega) _ hk'
  have hc : k ≤ (s \ bad).card := by
    rw [card_sdiff_of_subset (show bad ⊆ s from filter_subset _ _)]
    omega
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq hc
  refine ⟨W,hw,?_⟩
  intro p hp
  obtain ⟨hs,hb⟩ := mem_sdiff.mp (hW hp)
  have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1
  have hnp : n < p := (mem_filter.mp hs).2
  obtain ⟨x,hx,hpx⟩ := member_term hs
  exact ⟨hpr,transfer_factor (Or.inl hnp.le) hx hpr hpx
    (fun he => hb (mem_filter.mpr ⟨hs,x,hx,he⟩))⟩

end E137Proof.Pairs

/-
# Three consecutive terms at heights beyond the cube

The only input concerning radicals is a bound on (t+1)(t+2)(t+3).
-/

namespace E137Proof.Pairs
open Finset Filter UniqueFactorizationMonoid E137Proof.Elementary

def Input : Prop := ∀ᶠ t : ℕ in atTop,
    (t+2)^63 < radical ((t+1)*(t+2)*(t+3))^32

noncomputable def Z (x : ℕ) := radical x * radical (x+1) * radical (x+2)

lemma shifted_two {j n : ℕ} (m : ℕ) (hn : 2 ≤ n) (hj : j ≤ 2) :
    (∏ x ∈ Ioc m (m+(n-2)), radical (x+j)) ≤ P m n := by
  let f : ℕ → ℕ := fun x => x+j
  have hi : Function.Injective f := fun _ _ h => Nat.add_right_cancel h
  have hs : (Ioc m (m+(n-2))).image f ⊆ Ioc m (m+n) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    exact mem_Ioc.mpr ⟨by unfold f; omega,by unfold f; omega⟩
  have h := prod_le_prod_of_subset_of_one_le' (f:=fun x : ℕ => radical x) hs
    (fun x _ _ => Nat.radical_pos x)
  rwa [prod_image hi.injOn] at h

lemma three_product {m n : ℕ} (hn : 2 ≤ n) :
    (∏ x ∈ Ioc m (m+(n-2)), Z x) ≤ (P m n)^3 := by
  have h₀ := shifted_two m hn (show 0 ≤ 2 by decide)
  simp only [add_zero] at h₀
  simp only [Z,prod_mul_distrib]
  rw [show (P m n)^3 = P m n * P m n * P m n by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul h₀ (shifted_two m hn (by decide)))
    (shifted_two m hn (by decide))

lemma lower (hi : Input) : ∀ᶠ m : ℕ in atTop, ∀ n ≥ 2,
    m^(63*(n-2)) ≤ (P m n)^96 := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hi
  filter_upwards [eventually_ge_atTop L] with m hm
  intro n hn
  calc
    _ = ∏ _x ∈ Ioc m (m+(n-2)), m^63 := by
      rw [prod_const,Nat.card_Ioc,Nat.add_sub_cancel_left,pow_mul]
    _ ≤ ∏ x ∈ Ioc m (m+(n-2)), (Z x)^32 := by
      apply prod_le_prod'
      intro x hx
      have h := (mem_Ioc.mp hx).1
      have hw := hL (x-1) (by omega)
      rw [show x-1+1=x by omega,show x-1+2=x+1 by omega,show x-1+3=x+2 by omega] at hw
      refine (Nat.pow_le_pow_left (by omega : m ≤ x+1) _).trans (hw.le.trans ?_)
      apply Nat.pow_le_pow_left
      exact (rad_mul _ _).trans (Nat.mul_le_mul_right _ (rad_mul _ _))
    _ ≤ ((P m n)^3)^32 := by rw [prod_pow]; exact Nat.pow_le_pow_left (three_product hn) _
    _ = _ := by rw [←pow_mul]

lemma upper_rows {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hs : n^13 ≤ m^4) :
    (P m n)^26 ≤ (2^78)^n * m^(17*n+13*(witnessRows m n).card) := by
  let W := (witnessRows m n).card
  have hW : W ≤ n := by
    have hsub : witnessRows m n ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp hx).1
    exact (card_le_card hsub).trans_eq (by simp)
  have hbase : (32*m*n)^13 ≤ 2^65*m^17 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left ((32*m)^13) hs).trans_eq (by ring)
  calc
    _ = ((P m n)^2)^13 := by rw [←pow_mul]
    _ ≤ ((32*m*n)^n * (2*m)^W)^13 := Nat.pow_le_pow_left (upper_two hn hnm) _
    _ = ((32*m*n)^13)^n * ((2^13)^W * (m^13)^W) := by
      rw [mul_pow,←pow_mul,←pow_mul (2*m),mul_comm n 13,mul_comm W 13,pow_mul,
        pow_mul (2*m),mul_pow (2:ℕ) m,mul_pow (2^13:ℕ)]
    _ ≤ (2^65*m^17)^n * ((2^13)^n * (m^13)^W) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hW))
    _ = _ := by
      rw [mul_pow,mul_mul_mul_comm,←mul_pow,←pow_mul (m:ℕ),←pow_mul (m:ℕ),←pow_add,←pow_add m]

theorem high (hi : Input) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → n^13 ≤ m^4 →
    n ≤ 312*(witnessRows m n).card := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (lower hi)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 3276,eventually_ge_atTop ((2^78)^96)]
    with n hn hn' hn''
  intro m hmn hs
  let W := (witnessRows m n).card
  have h : m^(1638*(n-2)) ≤ m^(1633*n+1248*W) := calc
    _ = (m^(63*(n-2)))^26 := by rw [←pow_mul]; congr 1; ring
    _ ≤ ((P m n)^96)^26 := Nat.pow_le_pow_left (hL m (by omega) n (by omega)) _
    _ = ((P m n)^26)^96 := by rw [←pow_mul,←pow_mul,mul_comm (96:ℕ)]
    _ ≤ ((2^78)^n * m^(17*n+13*W))^96 :=
      Nat.pow_le_pow_left (upper_rows (by omega) hmn hs) _
    _ = ((2^78)^96)^n * m^((17*n+13*W)*96) := by
      rw [mul_pow,←pow_mul (2^78:ℕ),mul_comm n 96,pow_mul,←pow_mul m]
    _ ≤ m^n * m^((17*n+13*W)*96) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hn''.trans hmn) _)
    _ = _ := by rw [←pow_add,show n+(17*n+13*W)*96=1633*n+1248*W by ring]
  have := (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp h
  change n ≤ 312*W
  omega

end E137Proof.Pairs

/-
# Only the family 1 + (u² - 1) = u² at a single defect

This proof omits the three final modules and the effective proof.
It uses the finite obstruction and
the ingredients of the finite-list lemma, specialized to this family.

Adapted from OpenAI, openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/ABC/Rational/{Deduction,Reduction}.lean (Apache-2.0).
The greedy sequence below is indexed by the natural parameter of a square.
The conclusion is slightly stronger than the radical threshold in
@nathanrblum-lab's R2.H2.R1 on Left to Solve.
-/

namespace E137Proof.Square64

open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational

def sqTriple (t : ℕ) : Triple where
  a := 1
  b := (t+1)*(t+3)
  c := (t+2)^2
  apos := by decide
  ab := Nat.succ_le_of_lt (by positivity)
  add := by ring
  cop := Nat.coprime_one_left _

noncomputable def radius (t : ℕ) := UniqueFactorizationMonoid.radical ((t+1)*(t+2)*(t+3))

lemma same_radius (t : ℕ) :
    radical ((sqTriple t).a * (sqTriple t).b * (sqTriple t).c) = radius t := by
  change radical (1*((t+1)*(t+3))*(t+2)^2) = _
  unfold radical radius
  rw [Nat.radical_eq_prod_primeFactors,one_mul]
  have h : 0 < (t+1)*(t+3) := by positivity
  rw [Nat.primeFactors_mul h.ne' (by positivity),
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
      show (t+1)*(t+2)*(t+3) = (t+1)*(t+3)*(t+2) by ring,
      Nat.primeFactors_mul h.ne' (by positivity)]
  rfl

lemma small_log {t : ℕ} (h : radius t ^ 32 ≤ (t+2)^63) :
    (sqTriple t).R ≤ (1-1/64) * (sqTriple t).H := by
  have hp : 0 < radius t := Nat.radical_pos _
  have hle := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_pow] at hle
  have hreal : (0:ℝ) < (radius t : ℝ) := Nat.cast_pos.mpr hp
  have hh := Real.log_le_log (pow_pos hreal 32) hle
  rw [Real.log_pow,Real.log_pow] at hh
  unfold Triple.R Triple.H
  rw [same_radius,show (sqTriple t).c = (t+2)^2 from rfl,Nat.cast_pow,Real.log_pow]
  push_cast at hh ⊢
  linarith only [hh]

/-- There is one scale at defect 1/64 at which no separated list of
exceptional square triples of the specified length can occur. -/
def SquareList : Prop :=
  ∃ P : Param, 100 * P.eps = 1/64 ∧
    ∀ t : Fin P.length → ℕ,
      (∀ i, P.Bad (sqTriple (t i))) → ¬ P.Spaced (fun i => sqTriple (t i))

theorem square_list : SquareList := by
  obtain ⟨P,hP,he,_⟩ := Param.choose (η := 1/64) (by norm_num) (by norm_num)
  refine ⟨P,he,?_⟩
  intro t
  exact Rational.assemble (integerObstruction_of_finiteObstruction finite_obstruction)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma
    P hP (fun i => sqTriple (t i))

theorem of_list (hs : SquareList) :
    ∀ᶠ t : ℕ in atTop, (t+2)^63 < radius t ^ 32 := by
  obtain ⟨P,he,hno⟩ := hs
  rw [eventually_atTop]
  by_contra! hu
  have step : ∀ s : Finset ℕ, (∀ t ∈ s, P.Bad (sqTriple t)) →
      ∃ y : ℕ, P.Bad (sqTriple y) ∧
        ∀ t ∈ s, P.scale.separation * (sqTriple t).H ≤ (sqTriple y).H := by
    intro s _
    obtain ⟨B,hB⟩ := (s.finite_toSet.image
      (fun t => P.scale.separation * (sqTriple t).H)).bddAbove
    let U := max ((P.k : ℝ)^3) B
    obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp U)
    obtain ⟨y,hy,hfail⟩ := hu L
    have hheight : U < (sqTriple y).H := by
      have hLy : L ≤ (sqTriple y).c :=
        hy.trans ((show y ≤ y+2 by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
      exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (sqTriple y).cpos)).2
        (hL.trans_le (by exact_mod_cast hLy))
    refine ⟨y,⟨le_trans (le_max_left ..) hheight.le, ?_⟩,?_⟩
    · rw [he]
      exact small_log hfail
    · intro t ht
      exact le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hheight.le)
  obtain ⟨t,hbad,hspace⟩ := exists_seq_of_forall_finset_exists
    (fun y => P.Bad (sqTriple y))
    (fun x y => P.scale.separation * (sqTriple x).H ≤ (sqTriple y).H) step
  exact hno (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)

theorem strong : ∀ᶠ t : ℕ in atTop, (t+2)^63 < radius t ^ 32 :=
  of_list square_list

end E137Proof.Square64

namespace E137Proof.Pairs
open Filter E137Proof.Elementary

theorem many_of_input (hi : Input) : Uniform := by
  filter_upwards [Pairs.low,Pairs.high hi,eventually_ge_atTop (2^5)] with n hlo hhi hn
  intro m hm k hk
  by_cases h : m^4 < n^13
  · exact hlo m hm h k hk
  have hmn : n ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    exact (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 13)).trans (le_of_not_gt h)
  have hkn : 5*(64*k) ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hn _).trans hk
  have hw := hhi m hmn (le_of_not_gt h)
  exact from_witness_rows (by omega)

theorem many : Uniform := many_of_input Square64.strong

theorem solution : Goal := fixed_of_uniform many

end E137Proof.Pairs

theorem OMA.solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := by
  exact E137Proof.Pairs.solution

#print axioms E137Proof.Pairs.gap_drop
#print axioms E137Proof.Pairs.bounded
#print axioms E137Proof.Pairs.count
#print axioms E137Proof.Pairs.slack
#print axioms E137Proof.Pairs.low
#print axioms E137Proof.Pairs.three_product
#print axioms E137Proof.Pairs.high
#print axioms E137Proof.Square64.square_list
#print axioms E137Proof.Square64.of_list
#print axioms E137Proof.Square64.strong
#print axioms E137Proof.Pairs.many_of_input
#print axioms E137Proof.Pairs.many
#print axioms E137Proof.Pairs.solution
#print axioms OMA.solution
