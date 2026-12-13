import ChooseUpper
import Reduction137

/-!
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
