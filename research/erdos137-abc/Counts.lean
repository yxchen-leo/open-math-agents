import Uniform

/-!
# The minimum number of simple prime factors

A prime larger than both m and (m+n)/2 occurs exactly once. For m = 1 this
characterization is exact. Farther out, the binomial estimate gives many
more primes, even before the square cutoff.
-/

namespace E137Proof.Sharp
open E137Proof.Elementary Finset Filter
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

def block (m n : ℕ) := ∏ x ∈ Ioc m (m+n), x

def simples (m n : ℕ) := (block m n).primeFactors.filter (fun p => ¬ p^2 ∣ block m n)

def count (m n : ℕ) := (simples m n).card

noncomputable def worst (n : ℕ) := sInf (Set.range fun t : ℕ => count (t+1) n)

def cutAt (m n : ℕ) := max m ((m+n)/2)

def band (m n : ℕ) := Nat.primesLE (m+n) \ Nat.primesLE (cutAt m n)

lemma worst_le (m n : ℕ) (hm : 0 < m) : worst n ≤ count m n :=
  Nat.sInf_le ⟨m-1,by change count (m-1+1) n = _;rw [Nat.sub_add_cancel hm]⟩

lemma worst_attained (n : ℕ) : ∃ m > 0, count m n = worst n := by
  obtain ⟨t,ht⟩ := Nat.sInf_mem (Set.range_nonempty (fun t : ℕ => count (t+1) n))
  exact ⟨t+1,by omega,ht⟩

lemma mem_simples {m n p : ℕ} : p ∈ simples m n ↔
    p.Prime ∧ p ∣ block m n ∧ ¬ p^2 ∣ block m n := by
  have he : block m n ≠ 0 := (prod_pos (s:=Ioc m (m+n)) (f:=fun i => i)
    (fun i hi => Nat.zero_lt_of_lt (mem_Ioc.mp hi).1)).ne'
  simp [simples,Nat.mem_primeFactors,he,and_assoc]

lemma count_lb {m n k : ℕ} (h : HasPrimes m n k) : k ≤ count m n := by
  obtain ⟨P,hP,hp⟩ := h
  exact hP.ge.trans (card_le_card (show P ⊆ simples m n from
    fun _ hi => mem_simples.mpr (hp _ hi)))

lemma mem_band {m n p : ℕ} : p ∈ band m n ↔
    p.Prime ∧ cutAt m n < p ∧ p ≤ m+n := by
  simp only [band,Finset.mem_sdiff,Nat.mem_primesLE,not_and]
  aesop

lemma band_sub (m n : ℕ) : band m n ⊆ simples m n := by
  intro p hp
  obtain ⟨hp,hl,hu⟩ := mem_band.mp hp
  unfold cutAt at hl
  apply mem_simples.mpr
  refine ⟨hp,transfer_factor (Or.inr (by omega : m+n < 2*p))
    (mem_Ioc.mpr ⟨by omega,hu⟩) hp dvd_rfl ?_⟩
  have hlt : p < p^2 := by
    rw [sq]
    exact (mul_one p).symm.trans_lt (Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos)
  exact Nat.not_dvd_of_pos_of_lt hp.pos hlt

lemma band_one (n : ℕ) : simples 1 n = band 1 n := by
  refine Subset.antisymm ?_ (band_sub _ _)
  intro p hp
  obtain ⟨hp,hd,h₂⟩ := mem_simples.mp hp
  have hp₁ := hp.one_lt
  obtain ⟨x,hx,hpx⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp hd
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  have hu := (Nat.le_of_dvd (by omega : 0 < x) hpx).trans hx₂
  apply mem_band.mpr
  refine ⟨hp,?_,hu⟩
  unfold cutAt
  by_contra! h
  have hs : ({p,2*p} : Finset ℕ) ⊆ Ioc 1 (1+n) := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  apply h₂
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hs)
  rw [prod_insert (by simp;omega),prod_singleton,sq]
  exact mul_dvd_mul_left _ (dvd_mul_left _ _)

lemma far_gain {m n : ℕ} (hn : 4 ≤ n) (hs : n^(32*(small n+1)) < 2^n)
    (hf : 65536*n ≤ m+n) (hu : m+n ≤ n^2) :
    2^(2*n) ≤ n^count m n := by
  let t := (tailFactors (m+n) n).card
  have ht : t ≤ count m n :=
    count_lb (transfer le_rfl le_rfl le_rfl hu (Or.inl le_rfl))
  have hlow : 32768^n ≤ (m+n).choose n := by
    have hh := comparison (n:=n) (N:=m+n) (a:=32768) (b:=1) (by omega)
      (by decide) (by omega)
    rw [one_pow,one_mul] at hh
    exact (Nat.le_mul_of_pos_right _ (Nat.centralBinom_pos _)).trans hh
  have hcut : degree (m+n) n * cut (m+n) n ≤ 4*n := by
    unfold degree cut
    split <;> omega
  have hhi : (m+n).choose n ≤ (n^t)^2 * (2^n * (2^n)^8) := by
    refine (upper hn (by omega) hu).trans ?_
    have hs' : n^(2*small n) ≤ 2^n :=
      (Nat.pow_le_pow_right (by omega) (by omega : 2*small n ≤ 32*(small n+1))).trans hs.le
    calc
      _ ≤ (n^2)^(t+small n) * 4^(4*n) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hu _) (Nat.pow_le_pow_right (by decide) hcut)
      _ = (n^t)^2 * (n^(2*small n) * (2^n)^8) := by
        rw [←pow_mul,mul_add,pow_add,mul_comm 2 t,pow_mul n t,mul_assoc]
        rw [show (4:ℕ)=2^2 by decide,←pow_mul (2:ℕ),←pow_mul (2:ℕ),
          show 2*(2^2*n)=n*8 by ring]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs')
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega : 0<n) ht)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^n * (2^n)^8)
  refine le_trans ?_ (hlow.trans hhi)
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add,show (32768:ℕ)=2^15 by decide,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end E137Proof.Sharp
