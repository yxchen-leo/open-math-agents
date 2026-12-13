import Pell137

/-!
# Example with more simple primes than occupied terms

Use d = 3, u = 17, v = 6 at positions 2 and 5 among six terms.
The existence of six primes, and the impossibility of occupying five terms,
are both proved by integer arithmetic without invoking abc.
-/

namespace E137Proof.Demo
open Finset E137Proof.Elementary E137Proof.Sharp E137Proof.Fold

def six : Finset ℕ := {5,7,31,173,433,863}

lemma product_value :
    block 862 6 = 420336748393793280 := by
  have h : Ioc 862 (862+6) = ({863,864,865,866,867,868} : Finset ℕ) := by
    ext x
    simp only [mem_Ioc,mem_insert,mem_singleton]
    omega
  unfold block
  rw [h]
  norm_num [prod_insert]

lemma six_primes : simples 862 6 = six := by
  have ha : ∀ q ∈ six, q.Prime ∧ q ∣ 420336748393793280 ∧ ¬q^2 ∣ 420336748393793280 := by
    intro q hq
    unfold six at hq
    fin_cases hq <;> norm_num
  have hf : 420336748393793280 = 2448^2 * ∏ p ∈ six, p := by
    norm_num [six,prod_insert]
  ext p
  rw [mem_simples,product_value]
  refine ⟨?_,ha p⟩
  rintro ⟨hp,hd,hs⟩
  rw [hf] at hd hs
  rcases hp.dvd_mul.mp hd with h|h
  · exact False.elim (hs (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) _) _))
  obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp h
  exact ((Nat.prime_dvd_prime_iff_eq hp (ha q hq).1).mp hd).symm ▸ hq

lemma four_terms : 4 ≤ (witnessRows 862 6).card := by
  have hs : ({863,865,866,868} : Finset ℕ) ⊆ witnessRows 862 6 := by
    intro x hx
    rw [mem_witnessRows]
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨by norm_num,863,by norm_num⟩
    · exact ⟨by norm_num,173,by norm_num⟩
    · exact ⟨by norm_num,433,by norm_num⟩
    · exact ⟨by norm_num,31,by norm_num⟩
  exact (show 4 ≤ ({863,865,866,868} : Finset ℕ).card by decide).trans (card_le_card hs)

theorem example_862 :
    count 862 6 = 6 ∧ (occupied 862 6).card = 4 ∧
      Separated 862 6 4 ∧ ¬Separated 862 6 5 := by
  have hr : 862+2 ∉ occupied 862 6 ∧ 862+5 ∉ occupied 862 6 := by
    constructor <;> intro h <;> obtain ⟨_,p,hp,hd⟩ := mem_occupied.mp h <;>
      rw [six_primes,six] at hp <;> fin_cases hp <;> norm_num at hd
  have hut : (occupied 862 6).card ≤ 4 := miss_two (by decide : 0<2)
    (by decide : 2<5) (by decide : 5≤6) hr.1 hr.2
  refine ⟨?_,le_antisymm hut (four_terms.trans (card_le_card occupy)),
      separated_rows four_terms, fun h => ?_⟩
  · rw [count,six_primes];decide
  · have := (separated_card h).trans hut
    omega

end E137Proof.Demo

#print axioms E137Proof.Demo.product_value
#print axioms E137Proof.Demo.six_primes
#print axioms E137Proof.Demo.example_862
