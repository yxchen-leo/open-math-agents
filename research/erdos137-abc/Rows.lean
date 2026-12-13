import Fixed137

/-!
# Radical budget for the entire interval

Each small prime is charged once per multiple in the interval. We can
then save a full power of the height on rows lacking a witness.
Parts of the prime count are adapted from @FelixDou's R2. The estimate
for the radical of one row comes from @nathanrblum-lab's R2.H2.R1.
-/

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

lemma upper_four {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hs : n^2 ≤ 2*m) :
    (P m n)^4 ≤ 8192^n * m^(3*n+2*(witnessRows m n).card) := by
  let W := (witnessRows m n).card
  have hW : W ≤ n := by
    have hsub : witnessRows m n ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp hx).1
    exact (card_le_card hsub).trans_eq (by simp)
  have hbase : (32*m*n)^2 ≤ 2048*m^3 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left ((32*m)^2) hs).trans_eq (by ring)
  calc
    _ = ((P m n)^2)^2 := by rw [←pow_mul]
    _ ≤ ((32*m*n)^n * (2*m)^W)^2 := Nat.pow_le_pow_left (upper_two hn hnm) _
    _ = ((32*m*n)^2)^n * (4^W * (m^2)^W) := by
      rw [mul_pow,←pow_mul,←pow_mul (2*m),mul_comm n 2,mul_comm W 2,pow_mul,
        pow_mul (2*m),mul_pow (2:ℕ) m,mul_pow (2^2:ℕ)]
      rfl
    _ ≤ (2048*m^3)^n * (4^n * (m^2)^W) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hW))
    _ = _ := by
      rw [mul_pow,mul_mul_mul_comm,←mul_pow,←pow_mul,←pow_mul,←pow_add]
      rfl

end E137Proof.Elementary
