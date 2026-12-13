import Table420

/-!
# Comparison with the Chebyshev functions

The positive residues of the lower weight repeat. The correction
2 ψ(⌊n/421⌋) below includes every repeat after the first.
-/

namespace E137Proof.Periodic
open Finset Real Chebyshev
open ArithmeticFunction hiding log id

lemma whole (n : ℕ) : psi n = ∑ a ∈ Ioc 0 n, Λ a := by
  rw [psi,Nat.floor_natCast]

lemma tail (n d : ℕ) (hd : 0 < d) :
    psi (↑(n/d):ℝ) = ∑ a ∈ Ioc 0 n, if d ≤ n/a then Λ a else 0 := by
  have he : (Ioc 0 n).filter (fun a => d ≤ n/a) = Ioc 0 (n/d) := by
    ext a
    rw [mem_filter,mem_Ioc,mem_Ioc]
    constructor
    · rintro ⟨⟨ha,_⟩,h⟩
      rw [Nat.le_div_iff_mul_le ha,mul_comm] at h
      exact ⟨ha,(Nat.le_div_iff_mul_le hd).mpr h⟩
    rintro ⟨ha,h⟩
    refine ⟨⟨ha,h.trans (Nat.div_le_self n d)⟩,?_⟩
    rw [Nat.le_div_iff_mul_le ha,mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp h
  rw [whole,←sum_filter,he]

theorem lower_comparison (n : ℕ) :
    value L n ≤ 2*(psi n - psi (↑(n/2):ℝ)) + 2*psi (↑(n/421):ℝ) := by
  rw [value_sum L specL.1,whole,tail n 2 (by decide),tail n 421 (by decide),
    ←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro a ha
  have h := lower_weight (n/a)
  have hk : 1 ≤ n/a := Nat.div_pos (mem_Ioc.mp ha).2 (mem_Ioc.mp ha).1
  have hn : 0 ≤ Λ a := vonMangoldt_nonneg
  split_ifs at * <;> first
    | have h' : (weight L (n/a):ℝ) ≤ 0 := by exact_mod_cast (show weight L (n/a) ≤ 0 by omega)
      linarith only [hn,mul_le_mul_of_nonneg_left h' hn]
    | have h' : (weight L (n/a):ℝ) ≤ 2 := by exact_mod_cast (show weight L (n/a) ≤ 2 by omega)
      linarith only [hn,mul_le_mul_of_nonneg_left h' hn]

lemma majorant (s : Table) (hs : good s) (d : ℕ) (hd : 0 < d)
    (hw : ∀ k : ℕ, 1 ≤ k → (if k < d then 1 else 0) ≤ weight s k) (n : ℕ) :
    psi n - psi (↑(n/d):ℝ) ≤ value s n := by
  rw [value_sum s hs,whole,tail n d hd,←sum_sub_distrib]
  apply sum_le_sum
  intro a ha
  have hk := hw (n/a) (Nat.div_pos (mem_Ioc.mp ha).2 (mem_Ioc.mp ha).1)
  have hn : 0 ≤ Λ a := vonMangoldt_nonneg
  by_cases h : d ≤ n/a
  · rw [if_pos h,sub_self]
    rw [if_neg (not_lt_of_ge h)] at hk
    exact mul_nonneg hn (by exact_mod_cast hk)
  rw [if_neg h,sub_zero]
  rw [if_pos (lt_of_not_ge h)] at hk
  exact le_mul_of_one_le_right hn (by exact_mod_cast hk)

theorem upper_comparison (n : ℕ) : psi n - psi (↑(n/2):ℝ) ≤ value U n := by
  apply majorant U specU.1 2 (by decide)
  intro k hk
  have h := upper_weight k
  split_ifs at * <;> omega

theorem full_comparison (n : ℕ) : psi n - psi (↑(n/6):ℝ) ≤ value G n := by
  apply majorant G specG.1 6 (by decide)
  intro k hk
  simpa only [show 0 < k by omega,true_and] using full_weight k

end E137Proof.Periodic
