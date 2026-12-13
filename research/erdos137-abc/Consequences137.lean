import FoldMain137
import Center137

/-!
# Three further consequences for the proposed reductions in PR 277120

The targets on the three routes are by @bennybuoy in
https://github.com/lefttosolve2/open-math-agents/pull/277120
at d4ae474b699520df752e589579825b515eba0fa9. None of the proposals
is imported. The separate 4.33.1 check compares actual types by rfl.

We prove a power bound in the binomial problem, take h = 1 in the second
problem and prove a variable width estimate before specializing to 12.
-/

namespace E137Proof.Consequences
open Filter Finset UniqueFactorizationMonoid
open E137Proof.Elementary E137Proof.Fold
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1

lemma whole_product (m k : ℕ) :
    (∏ x ∈ Ioc m (m+k), x) = k.factorial * (m+k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
  refine prod_bij (fun x _ => x-m-1) ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_Ioc] at hx
    rw [mem_range]
    omega
  · intro x hx y hy he
    rw [mem_Ioc] at hx hy
    omega
  · intro i hi
    rw [mem_range] at hi
    exact ⟨m+1+i,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro x hx
    rw [mem_Ioc] at hx
    omega

theorem binomial_bound : ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k^2 < n →
    ∃ P : Finset ℕ, k ≤ 5*P.card ∧ (k+1)^k ≤ (∏ p ∈ P, p)^5 ∧
      ∀ p ∈ P, k < p ∧ p.Prime ∧ p ∣ n.choose k ∧ ¬p^2 ∣ n.choose k := by
  filter_upwards [many_high] with k h
  intro n hn
  have hkn : k ≤ n := by
    have hkk : k ≤ k^2 := by
      cases k with
      | zero => decide
      | succ u => nlinarith
    omega
  obtain ⟨m,rfl⟩ : ∃ m, n = m+k := ⟨n-k,(Nat.sub_add_cancel hkn).symm⟩
  have hrows := h m hn
  let s := witnessRows m k
  have hw : ∀ x ∈ s, ∃ p : ℕ, k < p ∧ p.Prime ∧ p ∣ x ∧ ¬p^2 ∣ x :=
    fun _ hx => (mem_witnessRows.mp hx).2
  have hi : s ⊆ Ioc m (m+k) := fun _ hx => (mem_witnessRows.mp hx).1
  choose! p hpk hp hd hs using hw
  let P := s.image p
  have hc : k ≤ 5*P.card := by
    unfold P
    rw [card_image_of_injOn]
    · exact hrows
    · intro x hx y hy he
      exact unique_multiple (Or.inl (hpk x hx).le) (hi hx) (hi hy) (hd x hx)
        (he.symm ▸ hd y hy)
  have hP : ∀ q ∈ P, k < q ∧ q.Prime ∧ q ∣ (m+k).choose k ∧ ¬q^2 ∣ (m+k).choose k := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨hd',hs'⟩ := transfer_factor (Or.inl (hpk _ hx).le) (hi hx) (hp _ hx)
      (hd _ hx) (hs _ hx)
    rw [whole_product] at hd' hs'
    have hc' := (hp x hx).coprime_iff_not_dvd.mpr
      (mt (hp x hx).dvd_factorial.mp (not_le.mpr (hpk x hx)))
    exact ⟨hpk x hx,hp x hx,hc'.dvd_of_dvd_mul_left hd',
      fun he => hs' (dvd_mul_of_dvd_right he _)⟩
  refine ⟨P,hc,?_,hP⟩
  calc
    _ ≤ (k+1)^(5*P.card) := Nat.pow_le_pow_right (by omega) hc
    _ = (∏ _q ∈ P, (k+1))^5 := by rw [prod_const,mul_comm 5,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (prod_le_prod' fun q hq => (hP q hq).1) 5

theorem superexponential : ∀ C : ℕ, ∀ᶠ k in Filter.atTop, ∀ n : ℕ, k ^ 2 < n →
    ∃ s : Finset ℕ, C ^ k < (∏ p ∈ s, p) ∧
      ∀ p ∈ s, Nat.Prime p ∧ p ∣ n.choose k ∧ ¬ p ^ 2 ∣ n.choose k := by
  intro c
  filter_upwards [binomial_bound,eventually_ge_atTop (c^5),eventually_ge_atTop 1]
    with k h hc hk
  intro n hn
  obtain ⟨P,_,hb,hP⟩ := h n hn
  refine ⟨P,?_,fun p hp => (hP p hp).2⟩
  by_contra! he
  have hle := hb.trans (Nat.pow_le_pow_left he 5)
  rw [←pow_mul,mul_comm k,pow_mul] at hle
  exact (Nat.pow_lt_pow_left (by omega : c^5 < k+1) (show k ≠ 0 by omega)).not_ge hle

def simple (x : ℕ) := ∏ p ∈ x.primeFactors.filter (fun p => ¬p^2 ∣ x), p

lemma row_simple {x : ℕ} (hx : 0 < x) : x ≤ loss x ^ 2 * simple x := by
  apply Nat.le_of_mul_le_mul_left _ hx
  calc
    _ = (loss x * radical x)^2 := by rw [loss_eq,sq]
    _ = loss x ^ 2 * radical x ^ 2 := by rw [mul_pow]
    _ ≤ loss x ^ 2 * (x * simple x) := Nat.mul_le_mul_left _
      (radical_sq_le_single x hx.ne')
    _ = _ := by ring

theorem simple_window (h k : ℕ) (hk : 0 < k) : ∀ᶠ m : ℕ in atTop,
    m^(h*k) ≤ m^(2*(k+1)) * (∏ x ∈ Ioc m (m+h), simple x)^k := by
  filter_upwards [cluster h k hk] with m hm
  have hl := hm (Ioc m (m+h)) fun _ hx =>
    ⟨(mem_Ioc.mp hx).1.le,(mem_Ioc.mp hx).2⟩
  have hs : m^h ≤ (∏ x ∈ Ioc m (m+h), loss x)^2 * ∏ x ∈ Ioc m (m+h), simple x := by
    calc
      _ = ∏ _x ∈ Ioc m (m+h), m := by simp
      _ ≤ ∏ x ∈ Ioc m (m+h), loss x ^ 2 * simple x := by
        apply prod_le_prod'
        intro x hx
        have hu := (mem_Ioc.mp hx).1
        exact hu.le.trans (row_simple (by omega))
      _ = _ := by rw [prod_mul_distrib,prod_pow]
  have hu := Nat.pow_le_pow_left hs k
  rw [mul_pow,←pow_mul (∏ x ∈ Ioc m (m+h), loss x),mul_comm 2,
      pow_mul (∏ x ∈ Ioc m (m+h), loss x), ←pow_mul m] at hu
  refine hu.trans (Nat.mul_le_mul_right _ ?_)
  rw [mul_comm 2, pow_mul]
  exact Nat.pow_le_pow_left hl 2

theorem twelve : ∀ᶠ a : ℕ in atTop, (a+12)^9 ≤
    (∏ x ∈ Ioc a (a+12), ∏ p ∈ (x.primeFactors.filter (fun p => ¬ p^2 ∣ x)), p) := by
  filter_upwards [simple_window 12 4 (by decide),eventually_ge_atTop (2^18)]
    with a h ha
  let S := ∏ x ∈ Ioc a (a+12), simple x
  change (a+12)^9 ≤ S
  have hpos : 0 < a := by omega
  have hs : ((a+12)^9)^4 ≤ S^4 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a^10 by positivity)
    calc
      _ ≤ a^10 * (2*a)^36 := by
        rw [←pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = a^10 * ((2^18)^2 * a^36) := by rw [mul_pow,←pow_mul]
      _ ≤ a^10 * (a^2 * a^36) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _))
      _ = a^(12*4) := by rw [←pow_add,←pow_add]
      _ ≤ _ := h
  exact le_of_not_gt fun he => (Nat.pow_lt_pow_left he (by decide : 4 ≠ 0)).not_ge hs

end E137Proof.Consequences

#print axioms E137Proof.Consequences.binomial_bound
#print axioms E137Proof.Consequences.superexponential
#print axioms E137Proof.Consequences.every_center
#print axioms E137Proof.Consequences.no_run
#print axioms E137Proof.Consequences.simple_window
#print axioms E137Proof.Consequences.twelve
