import Mathlib

/-!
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
      _ ≤ 2^n * (4^(4*n))^8 := by gcongr <;> norm_num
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
      _ ≤ (8^n)^8 * (2^n * (4^n)^8) := by gcongr <;> norm_num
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
