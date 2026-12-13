import ChooseBound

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
