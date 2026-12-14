import Mathlib

/-!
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

#print axioms E137Proof.Pairs.gap_drop
