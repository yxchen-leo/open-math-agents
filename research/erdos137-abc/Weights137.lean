import Quotient137

/-!
# Factorial identities with periodic floor weights

A signed product of factorials has logarithm equal to a weighted sum
of the von Mangoldt function. All divisors in our tables divide 420.
The weight has period 420 exactly when its drift is zero.
-/

namespace E137Proof.Periodic
open Real Finset
open ArithmeticFunction hiding log id

lemma factorial_sum (n d : ℕ) (_hd : 0 < d) :
    log ((n/d).factorial:ℝ) = ∑ a ∈ Ioc 0 n, Λ a * (↑(n/a/d) : ℝ) := by
  rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,
    Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))]
  calc
    _ = ∑ i ∈ range (n/d), ∑ a ∈ Ioc 0 n, if a ∣ i+1 then Λ a else 0 := by
      apply sum_congr rfl
      intro i hi
      have he : (Ioc 0 n).filter (fun a => a ∣ i+1) = (i+1).divisors := by
        ext x
        rw [mem_filter,mem_Ioc,Nat.mem_divisors]
        constructor
        · exact fun h => ⟨h.2,by omega⟩
        rintro ⟨hx,_⟩
        have hu := (mem_range.mp hi).trans_le (Nat.div_le_self n d)
        exact ⟨⟨Nat.pos_of_dvd_of_pos hx (by omega), (Nat.le_of_dvd (by omega) hx).trans hu⟩,hx⟩
      rw [←sum_filter,he,vonMangoldt_sum]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [←sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul,mul_comm,
        Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm d a]

abbrev Table := List (ℕ × ℤ)

def weight : Table → ℕ → ℤ
  | [], _ => 0
  | (d,c)::s, k => c * ((k/d:ℕ):ℤ) + weight s k

def cost : Table → ℕ
  | [] => 0
  | (_,c)::s => c.natAbs + cost s

def good (s : Table) := ∀ p ∈ s, 0 < p.1 ∧ p.1 ∣ 420

noncomputable def coeff : Table → ℝ
  | [] => 0
  | (d,c)::s => -(c:ℝ) * (log d / d) + coeff s

noncomputable def value : Table → ℕ → ℝ
  | [], _ => 0
  | (d,c)::s, n => (c:ℝ) * log ((n/d).factorial:ℝ) + value s n

lemma weight_shift (s : Table) (hs : good s) (n : ℕ) :
    weight s (n+420) = weight s n + weight s 420 := by
  induction s with
  | nil => simp [weight]
  | cons p s ih =>
    rcases p with ⟨d,c⟩
    obtain ⟨⟨hd,hv⟩,hh⟩ : (0 < d ∧ d ∣ 420) ∧ good s := by simpa [good] using hs
    have he : (n+420)/d = n/d + 420/d := by
      obtain ⟨q,hq⟩ := hv
      rw [hq,Nat.add_mul_div_left _ _ hd,Nat.mul_div_cancel_left _ hd]
    rw [weight,weight,weight,ih hh,he,Nat.cast_add]
    ring

lemma periodic (s : Table) (hs : good s) (hz : weight s 420 = 0) (n : ℕ) :
    weight s n = weight s (n%420) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 420
    · exact (congrArg (weight s) (Nat.mod_eq_of_lt hn)).symm
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 420 ≤ n)
    rw [weight_shift s hs,hz,add_zero,ih k (by omega),Nat.add_mod_right]

lemma value_sum (s : Table) (hs : good s) (n : ℕ) :
    value s n = ∑ a ∈ Ioc 0 n, Λ a * (weight s (n/a) : ℝ) := by
  induction s with
  | nil => simp [value,weight]
  | cons p s ih =>
    rcases p with ⟨d,c⟩
    obtain ⟨⟨hd,_⟩,hh⟩ : (0 < d ∧ d ∣ 420) ∧ good s := by simpa [good] using hs
    rw [value,factorial_sum n d hd,ih hh,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    rw [weight,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring

lemma value_estimate (s : Table) (hs : good s) (n : ℕ) (hn : 420 ≤ n) :
    |value s n - (coeff s*n + (weight s 420:ℝ)*(F n/420))| ≤
      (cost s:ℝ)*(1+log n) := by
  induction s with
  | nil => simp [value,weight,coeff,cost]
  | cons p s ih =>
    rcases p with ⟨d,c⟩
    obtain ⟨⟨hd,hv⟩,hh⟩ : (0 < d ∧ d ∣ 420) ∧ good s := by simpa [good] using hs
    have he : ((420/d:ℕ):ℝ) = 420/(d:ℝ) := by
      have h0 : (0:ℝ) < d := by exact_mod_cast hd
      apply (eq_div_iff h0.ne').mpr
      exact_mod_cast Nat.div_mul_cancel hv
    have hd' := Nat.le_of_dvd (by decide : 0 < 420) hv
    have hh' := quotient_error n d hd (hd'.trans hn)
    have eq : value ((d,c)::s) n -
        (coeff ((d,c)::s)*n + (weight ((d,c)::s) 420:ℝ)*(F n/420)) =
        (c:ℝ) * (log ((n/d).factorial:ℝ) - (F n/d - (n:ℝ)*(log d/d))) +
        (value s n - (coeff s*n + (weight s 420:ℝ)*(F n/420))) := by
      rw [value,coeff,weight,Int.cast_add,Int.cast_mul,Int.cast_natCast,he]
      ring
    rw [eq,cost,Nat.cast_add,add_mul]
    apply (abs_add_le _ _).trans
    apply add_le_add _ (ih hh)
    rw [abs_mul,Nat.cast_natAbs,Int.cast_abs]
    exact mul_le_mul_of_nonneg_left hh' (abs_nonneg _)

end E137Proof.Periodic
