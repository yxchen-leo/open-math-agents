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
-- Four shifts. A single cubic family at defect 1/30. Requires external results.
-- Apache-2.0. Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.lean#L166-L195 (via LTS Wiki)
-- @FelixDou, truncated to the two transfer lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2.R1.lean (via LTS Wiki)
-- @nathanrblum-lab, truncated to the single row estimate.

/-! # Erdős 137 via four shifts, a fixed parameter and a single cubic family -/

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

/-
# Large prime squares up to height n^(5/2)

If p > n and p²d lies in the interval, d identifies p. The quotient
is small enough to be covered by the slack in the binomial argument.
This part is independent of any radical estimate or prime number theorem.
-/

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

lemma quotient_small {m n : ℕ} (hn : 0 < n) (hl : n ≤ m) (hu : m^2 < n^5) :
    2*((m+n)/n^2) ≤ small n := by
  let d := (m+n)/n^2
  have h : d*n^2 ≤ m+n := Nat.div_mul_le_self _ _
  have he : d^2*n^4 ≤ (4*n)*n^4 := calc
    _ = (d*n^2)^2 := by ring
    _ ≤ (2*m)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 4*m^2 := by ring
    _ ≤ 4*n^5 := Nat.mul_le_mul_left _ hu.le
    _ = _ := by ring
  have hd : d^2 ≤ 4*n := Nat.le_of_mul_le_mul_right he (by positivity)
  apply Nat.le_sqrt'.mpr
  change (2*d)^2 ≤ 1024*n
  rw [mul_pow]
  norm_num
  omega

theorem low : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m^2 < n^5 →
    ∀ k : ℕ, n^(64*k) ≤ 2^n → HasPrimes m n k := by
  classical
  filter_upwards [Quartic.ratio_low,Quartic.ratio_supply,negligible,eventually_ge_atTop 2]
    with n hsmall hlarge hne hn
  intro m hm hu k hk
  by_cases hl : n ≤ m
  case neg => exact hsmall m hm (by nlinarith) k hk
  let d := (m+n)/n^2
  have hd : 2*d ≤ small n := quotient_small (by omega) hl hu
  have hk' : n^(32*(k+d)) ≤ 2^n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = n^(64*k)*n^(64*d) := by rw [←pow_add,←pow_mul]; congr 1; ring
      _ ≤ 2^n * 2^n := Nat.mul_le_mul hk
        ((Nat.pow_le_pow_right (by omega) (show 64*d ≤ 32*(small n+1) by omega)).trans hne.le)
      _ = _ := (sq _).symm
  let s := tailFactors (m+n) n
  let bad := s.filter (fun p => ∃ x ∈ Ioc m (m+n), p^2 ∣ x)
  have hbad : bad.card ≤ d := by
    apply quotient_count (by omega)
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

end E137Proof.Cubic

/-
# A cubic family in four shifts

The identity 1 + (2t+1)(t+2)^2 = (t+1)^2(2t+5) links four rows in the
interval. The first two and last two form disjoint pairs as t varies,
with overlaps allowed between the two families. The only estimate needed
from outside the elementary argument is the proposition Input below.
-/

namespace E137Proof.Cubic
open Finset Filter UniqueFactorizationMonoid E137Proof.Elementary

def B (t : ℕ) := (2*t+1)*(t+2)^2
def C (t : ℕ) := (t+1)^2*(2*t+5)

theorem identity (t : ℕ) : 1+B t=C t := by unfold B C; ring

def Input : Prop := ∀ᶠ t : ℕ in atTop, C t ^ 29 ≤ radical (B t * C t) ^ 30

noncomputable def pair (t j : ℕ) := radical (2*t+j)*radical (2*t+j+1)
noncomputable def four (t : ℕ) := pair t 1 * pair t 4

lemma rad_bound (t : ℕ) : radical (B t * C t) ≤ four t := by
  have h₁ : radical ((t+1)^2) ≤ radical (2*t+2) :=
    (rad_pow _ _).trans (rad_mono ⟨2,by ring⟩ (by positivity))
  have h₂ : radical ((t+2)^2) ≤ radical (2*t+4) :=
    (rad_pow _ _).trans (rad_mono ⟨2,by ring⟩ (by positivity))
  calc
    _ ≤ radical (B t) * radical (C t) := rad_mul _ _
    _ ≤ (radical (2*t+1)*radical (2*t+4)) *
        (radical (2*t+2)*radical (2*t+5)) :=
      Nat.mul_le_mul ((rad_mul _ _).trans (Nat.mul_le_mul_left _ h₂))
        ((rad_mul _ _).trans (Nat.mul_le_mul_right _ h₁))
    _ = four t := by unfold four pair; rw [mul_mul_mul_comm]

def centers (m n : ℕ) := Ico ((m+1)/2) ((m+n-3)/2)

lemma product_pair (m n j : ℕ) (hj : 1 ≤ j ∧ j ≤ 4) :
    (∏ t ∈ centers m n, pair t j) ≤ P m n := by
  let a := fun t : ℕ => 2*t+j
  let b := fun t : ℕ => 2*t+j+1
  let s := centers m n
  have ia : Function.Injective a := by intro x y h; unfold a at h; omega
  have ib : Function.Injective b := by intro x y h; unfold b at h; omega
  have dis : Disjoint (s.image a) (s.image b) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i',_,e⟩ := mem_image.mp hx'
    unfold a b at e
    omega
  have sub : s.image a ∪ s.image b ⊆ Ioc m (m+n) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨l,u⟩ := mem_Ico.mp ht
      exact mem_Ioc.mpr ⟨by unfold a; omega,by unfold a; omega⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨l,u⟩ := mem_Ico.mp ht
      exact mem_Ioc.mpr ⟨by unfold b; omega,by unfold b; omega⟩
  have h := prod_le_prod_of_subset_of_one_le' (f:=fun x : ℕ => radical x) sub
    (fun x _ _ => Nat.radical_pos x)
  rw [prod_union dis,prod_image ia.injOn,prod_image ib.injOn,←prod_mul_distrib] at h
  exact h

lemma product_four (m n : ℕ) : (∏ t ∈ centers m n, four t) ≤ (P m n)^2 := by
  unfold four
  rw [prod_mul_distrib,sq]
  exact Nat.mul_le_mul (product_pair m n 1 (by decide)) (product_pair m n 4 (by decide))

lemma lower (hi : Input) : ∀ᶠ m : ℕ in atTop, ∀ n ≥ 5,
    m^(87*(n-5)) ≤ (2^58)^n * (P m n)^120 := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hi
  filter_upwards [eventually_ge_atTop (2*L+1)] with m hm
  intro n hn
  let s := centers m n
  have h1 : n-5 ≤ s.card*2 := by unfold s centers; rw [Nat.card_Ico]; omega
  have h2 : s.card*2 ≤ n := by unfold s centers; rw [Nat.card_Ico]; omega
  have each : ∀ t ∈ s, m^87 ≤ 2^58*(four t)^30 := by
    intro t ht
    obtain ⟨l,u⟩ := mem_Ico.mp ht
    have hbase : m^3 ≤ 4*C t := calc
      _ ≤ (2*t+2)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 4*((t+1)^2*(2*t+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    calc
      _ = (m^3)^29 := by rw [←pow_mul]
      _ ≤ (4*C t)^29 := Nat.pow_le_pow_left hbase _
      _ = 2^58*(C t)^29 := by rw [mul_pow]; rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ((hL t (by omega)).trans (Nat.pow_le_pow_left (rad_bound t) _))
  have all : (m^87)^s.card ≤ (2^58)^s.card * ((P m n)^2)^30 := calc
    _ = ∏ _ ∈ s, m^87 := by rw [prod_const]
    _ ≤ ∏ t ∈ s, 2^58*(four t)^30 := prod_le_prod' each
    _ = (2^58)^s.card * (∏ t ∈ s, four t)^30 := by rw [prod_mul_distrib,prod_const,prod_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (product_four m n) _)
  calc
    _ ≤ ((m^87)^s.card)^2 := by
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ ((2^58)^s.card * ((P m n)^2)^30)^2 := Nat.pow_le_pow_left all _
    _ = (2^58)^(s.card*2) * (P m n)^120 := by
      rw [mul_pow,←pow_mul (2^58:ℕ),←pow_mul (P m n),←pow_mul (P m n)]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h2)

lemma upper_ten {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hs : n^5 ≤ m^2) :
    (P m n)^10 ≤ (2^30)^n * m^(7*n+5*(witnessRows m n).card) := by
  let W := (witnessRows m n).card
  have hW : W ≤ n := by
    have hsub : witnessRows m n ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp hx).1
    exact (card_le_card hsub).trans_eq (by simp)
  have hbase : (32*m*n)^5 ≤ 2^25*m^7 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left ((32*m)^5) hs).trans_eq (by ring)
  calc
    _ = ((P m n)^2)^5 := by rw [←pow_mul]
    _ ≤ ((32*m*n)^n * (2*m)^W)^5 := Nat.pow_le_pow_left (upper_two hn hnm) _
    _ = ((32*m*n)^5)^n * ((2^5)^W * (m^5)^W) := by
      rw [mul_pow,←pow_mul,←pow_mul (2*m),mul_comm n 5,mul_comm W 5,pow_mul,
        pow_mul (2*m),mul_pow (2:ℕ) m,mul_pow (2^5:ℕ)]
    _ ≤ (2^25*m^7)^n * ((2^5)^n * (m^5)^W) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hW))
    _ = _ := by
      rw [mul_pow,mul_mul_mul_comm,←mul_pow,←pow_mul (m:ℕ),←pow_mul (m:ℕ),←pow_add,←pow_add m]

theorem high (hi : Input) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → n^5 ≤ m^2 →
    n ≤ 60*(witnessRows m n).card := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (lower hi)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 435,eventually_ge_atTop (2^58*(2^30)^12)]
    with n hn hn' hn''
  intro m hmn hs
  let W := (witnessRows m n).card
  have h : m^(87*(n-5)) ≤ m^(85*n+60*W) := calc
    _ ≤ (2^58)^n * (P m n)^120 := hL m (by omega) n (by omega)
    _ = (2^58)^n * ((P m n)^10)^12 := by rw [←pow_mul (P m n)]
    _ ≤ (2^58)^n * ((2^30)^n * m^(7*n+5*W))^12 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (upper_ten (by omega) hmn hs) _)
    _ = (2^58*(2^30)^12)^n * m^((7*n+5*W)*12) := by
      rw [mul_pow,←pow_mul (2^30:ℕ),mul_comm n 12,pow_mul (2^30:ℕ),←pow_mul m,
        ←mul_assoc,←mul_pow]
    _ ≤ m^n * m^((7*n+5*W)*12) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hn''.trans hmn) _)
    _ = _ := by rw [←pow_add,show n+(7*n+5*W)*12=85*n+60*W by ring]
  have := (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp h
  change n ≤ 60*W
  omega

end E137Proof.Cubic

/-
# Only consecutive values from one cubic identity

The proof uses a single defect (1/30) and the family indexed by t.
The reduction to a separated list adapts the argument in OpenAI,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/ABC/Rational/{Deduction,Reduction}.lean (Apache-2.0).
-/

namespace E137Proof.Cubic
open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open E137Proof.Elementary

def tri (t : ℕ) : Triple where
  a := 1
  b := B t
  c := C t
  apos := by decide
  ab := by unfold B; exact Nat.succ_le_of_lt (by positivity)
  add := identity t
  cop := Nat.coprime_one_left _

lemma small_log {t : ℕ}
    (h : UniqueFactorizationMonoid.radical (B t * C t) ^ 30 ≤ C t ^ 29) :
    (tri t).R ≤ (1-1/30) * (tri t).H := by
  have hr : 0 < UniqueFactorizationMonoid.radical (B t * C t) := Nat.radical_pos _
  have hh := Real.log_le_log
    (by positivity : (0:ℝ) < ((UniqueFactorizationMonoid.radical (B t * C t) : ℕ) : ℝ)^30)
    (by exact_mod_cast h :
      ((UniqueFactorizationMonoid.radical (B t * C t) : ℕ) : ℝ)^30 ≤ (C t : ℝ)^29)
  rw [Real.log_pow,Real.log_pow,Nat.radical_eq_prod_primeFactors] at hh
  unfold Triple.R Triple.H radical
  change Real.log (((1 * B t * C t).primeFactors.prod id : ℕ) : ℝ) ≤
    (1-1/30) * Real.log (C t : ℝ)
  rw [one_mul]
  push_cast at hh ⊢
  change Real.log (∏ i ∈ (B t * C t).primeFactors, (i : ℝ)) ≤
    (1-1/30) * Real.log (C t : ℝ)
  linarith only [hh]

def CubicList : Prop :=
  ∃ P : Param, 100 * P.eps = 1/30 ∧
    ∀ t : Fin P.length → ℕ,
      (∀ i, P.Bad (tri (t i))) → ¬ P.Spaced (fun i => tri (t i))

theorem cubic_list : CubicList := by
  obtain ⟨P,hP,he,_⟩ := Param.choose (η := 1/30) (by norm_num) (by norm_num)
  refine ⟨P,he,?_⟩
  intro t
  exact Rational.assemble (integerObstruction_of_finiteObstruction finite_obstruction)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma P hP (fun i => tri (t i))

theorem of_list (hs : CubicList) : Input := by
  obtain ⟨P,he,hno⟩ := hs
  unfold Input
  rw [eventually_atTop]
  by_contra! hu
  have step : ∀ s : Finset ℕ, (∀ t ∈ s, P.Bad (tri t)) →
      ∃ y : ℕ, P.Bad (tri y) ∧
        ∀ t ∈ s, P.scale.separation * (tri t).H ≤ (tri y).H := by
    intro s _
    obtain ⟨B,hB⟩ := (s.finite_toSet.image
      (fun t => P.scale.separation * (tri t).H)).bddAbove
    let U := max ((P.k : ℝ)^3) B
    obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp U)
    obtain ⟨y,hy,hfail⟩ := hu L
    have hheight : U < (tri y).H := by
      have hLy : L ≤ (tri y).c :=
        hy.trans ((show y ≤ y+1 by omega).trans
          ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
            (Nat.le_mul_of_pos_right _ (show 0 < 2*y+5 by omega))))
      exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (tri y).cpos)).2
        (hL.trans_le (by exact_mod_cast hLy))
    refine ⟨y,⟨le_trans (le_max_left ..) hheight.le, ?_⟩,?_⟩
    · rw [he]
      exact small_log hfail.le
    · intro t ht
      exact le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hheight.le)
  obtain ⟨t,hbad,hspace⟩ := exists_seq_of_forall_finset_exists
    (fun y => P.Bad (tri y))
    (fun x y => P.scale.separation * (tri x).H ≤ (tri y).H) step
  exact hno (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)

theorem many_of_input (hi : Input) : Uniform := by
  filter_upwards [Cubic.low,Cubic.high hi,eventually_ge_atTop 2] with n hlo hhi hn
  intro m hm k hk
  by_cases h : m^2 < n^5
  · exact hlo m hm h k hk
  have hmn : n ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)).trans (le_of_not_gt h)
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hn (64*k)).trans hk)
  have hw := hhi m hmn (le_of_not_gt h)
  exact from_witness_rows (by omega)

theorem many : Uniform := many_of_input (of_list cubic_list)

theorem solution : Goal := fixed_of_uniform many

end E137Proof.Cubic

theorem OMA.solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := by
  exact E137Proof.Cubic.solution

#print axioms E137Proof.Cubic.quotient_count
#print axioms E137Proof.Cubic.quotient_small
#print axioms E137Proof.Cubic.low
#print axioms E137Proof.Cubic.identity
#print axioms E137Proof.Cubic.product_four
#print axioms E137Proof.Cubic.high
#print axioms E137Proof.Cubic.cubic_list
#print axioms E137Proof.Cubic.of_list
#print axioms E137Proof.Cubic.many_of_input
#print axioms E137Proof.Cubic.many
#print axioms E137Proof.Cubic.solution
#print axioms OMA.solution
