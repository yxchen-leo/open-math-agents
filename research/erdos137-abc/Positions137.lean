import Extensions137
import Short137

/-!
# Requiring the prime witnesses on distinct terms

A prime of multiplicity one in a block of length n exceeds n/2. If
4*(m+n) ≤ n², two such primes cannot divide the same integer. Otherwise
the same seven-shift argument works with a different absolute constant.
We get primes on distinct terms, with the exact same uniform thresholds.
-/

namespace E137Proof.Elementary
open UniqueFactorizationMonoid Finset Filter
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

lemma upper_quarter {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hs : n^2 ≤ 8*m) :
    (P m n)^4 ≤ 32768^n * m^(3*n+2*(witnessRows m n).card) := by
  let W := (witnessRows m n).card
  have hW : W ≤ n := by
    have hsub : witnessRows m n ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp hx).1
    exact (card_le_card hsub).trans_eq (by simp)
  have hbase : (32*m*n)^2 ≤ 8192*m^3 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left ((32*m)^2) hs).trans_eq (by ring)
  calc
    _ = ((P m n)^2)^2 := by rw [←pow_mul]
    _ ≤ ((32*m*n)^n * (2*m)^W)^2 := Nat.pow_le_pow_left (upper_two hn hnm) _
    _ = ((32*m*n)^2)^n * (4^W * (m^2)^W) := by
      rw [mul_pow,←pow_mul,←pow_mul (2*m),mul_comm n 2,mul_comm W 2,pow_mul,
        pow_mul (2*m),mul_pow (2:ℕ) m,mul_pow (2^2:ℕ)]
      rfl
    _ ≤ (8192*m^3)^n * (4^n * (m^2)^W) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hW))
    _ = _ := by
      rw [mul_pow,mul_mul_mul_comm,←mul_pow,←pow_mul,←pow_mul,←pow_add]
      rfl

lemma combine_quarter {m n : ℕ} (hn : 14300 ≤ n) (hm : 1 < m) (hnm : n ≤ m) (hs : n^2 ≤ 8*m)
    (hbig : 32768^420 ≤ m) (hl : m^(1430*(n-10)) ≤ (P m n)^1680) :
    n ≤ 5 * (witnessRows m n).card := by
  let W := (witnessRows m n).card
  have hle : m^(1430*(n-10)) ≤ m^(1261*n+840*W) := calc
    _ ≤ (P m n)^1680 := hl
    _ = ((P m n)^4)^420 := by rw [←pow_mul]
    _ ≤ (32768^n * m^(3*n+2*W))^420 :=
      Nat.pow_le_pow_left (upper_quarter (by omega) hnm hs) _
    _ = (32768^420)^n * m^((3*n+2*W)*420) := by
      rw [mul_pow,←pow_mul,←pow_mul, mul_comm n 420,pow_mul (32768:ℕ)]
    _ ≤ m^n * m^((3*n+2*W)*420) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbig _)
    _ = _ := by rw [←pow_add,show n+(3*n+2*W)*420=1261*n+840*W by ring]
  have hcount := (Nat.pow_le_pow_iff_right hm).mp hle
  change n ≤ 5 * W
  omega

lemma high_quarter : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    n^2 < 4*(m+n) → n ≤ 5 * (witnessRows m n).card := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (seven_lower OAI.NumberTheory.ABC.abc)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 14300,
    eventually_ge_atTop (32768^420)] with n hn hn' hn''
  intro m hm
  have hs : 8*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hnm : n ≤ m := by omega
  exact combine_quarter hn' (by omega) hnm (by omega) (hn''.trans hnm)
    (hL m (hn.trans hnm) n (by omega))

end E137Proof.Elementary

namespace E137Proof.Sharp
open Finset Filter E137Proof.Elementary
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

/-- We can additionally require that no term contains two selected primes. -/
def Separated (m n k : ℕ) : Prop :=
  ∃ P : Finset ℕ, P.card = k ∧
    (∀ p ∈ P, n < 2*p ∧ p.Prime ∧ p ∣ block m n ∧ ¬ p^2 ∣ block m n) ∧
    (∀ x ∈ Ioc m (m+n), ∀ p ∈ P, ∀ q ∈ P, p ∣ x → q ∣ x → p=q)

lemma separated_implies {m n k : ℕ} (h : Separated m n k) : HasPrimes m n k := by
  obtain ⟨P,hP,hp,_⟩ := h
  exact ⟨P,hP,fun p hi => (hp p hi).2⟩

lemma large_simple {m n p : ℕ} (hp : p.Prime) (h₂ : ¬ p^2 ∣ block m n) : n < 2*p := by
  by_contra! h
  let a := p*(m/p+1)
  have hma : m < a := Nat.lt_mul_div_succ m hp.pos
  have hau : a ≤ m+p := by
    unfold a
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le m p) _
  have hs : ({a,a+p} : Finset ℕ) ⊆ Ioc m (m+n) := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hpa : p ∣ a := dvd_mul_right _ _
  apply h₂
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hs)
  have := hp.pos
  rw [prod_insert (by simp;omega),prod_singleton,sq]
  exact mul_dvd_mul hpa (dvd_add hpa dvd_rfl)

lemma separated_low {m n k : ℕ} (hm : 4*(m+n) ≤ n^2)
    (h : HasPrimes m n k) : Separated m n k := by
  obtain ⟨P,hP,hp⟩ := h
  have hbig (p : ℕ) (hi : p ∈ P) := large_simple (m:=m) (n:=n)
    (hp p hi).1 (hp p hi).2.2
  refine ⟨P,hP,fun p hi => ⟨hbig p hi,hp p hi⟩,?_⟩
  intro x hx p hi q hj hd he
  obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
  by_contra hne
  have hc := (Nat.coprime_primes (hp p hi).1 (hp q hj).1).mpr hne
  have hlo := Nat.le_of_dvd (by omega : 0 < x) (hc.mul_dvd_of_dvd_of_dvd hd he)
  have hlt : n*n < 2*p*(2*q) := Nat.mul_lt_mul_of_lt_of_lt (hbig p hi) (hbig q hj)
  nlinarith only [hlo,hlt,hm,hx2]

lemma separated_rows {m n k : ℕ} (h : k ≤ (witnessRows m n).card) : Separated m n k := by
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq h
  have hw : ∀ x ∈ s, ∃ p : ℕ, n < p ∧ p.Prime ∧ p ∣ x ∧ ¬p^2 ∣ x :=
    fun _ hx => (mem_witnessRows.mp (hs hx)).2
  have hi : s ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp (hs hx)).1
  choose! p hn hp hd hn2 using hw
  refine ⟨s.image p,?_,?_,?_⟩
  · rw [card_image_of_injOn, hc]
    intro x hx y hy e
    exact unique_multiple (Or.inl (hn x hx).le) (hi hx) (hi hy) (hd x hx)
      (e.symm ▸ hd y hy)
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact ⟨by have := hn x hx;omega, hp _ hx,
      transfer_factor (Or.inl (hn _ hx).le) (hi hx) (hp _ hx) (hd _ hx) (hn2 _ hx)⟩
  · intro x hx u hu v hv hux hvx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hv
    have he := unique_multiple (Or.inl (hn i hi').le) (hi hi') hx (hd i hi') hux
    have hf := unique_multiple (Or.inl (hn j hj').le) (hi hj') hx (hd j hj') hvx
    exact congrArg p (he.trans hf.symm)

theorem separated_iff :
    ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, 5*k ≤ n → (Separated m n k ↔ HasPrimes m n k) := by
  filter_upwards [high_quarter] with n h
  intro m k hk
  refine ⟨separated_implies,fun hs => ?_⟩
  rcases le_or_gt (4*(m+n)) (n^2) with he|he
  · exact separated_low he hs
  · have := h m he
    exact separated_rows (by omega)

theorem separated_many :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → ∀ k : ℕ,
      n^(64*k) ≤ 2^n → Separated m n k := by
  filter_upwards [many,separated_iff,eventually_ge_atTop 2] with n h hs hn
  intro m hm k hk
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hn (64*k)).trans hk)
  exact (hs m k (by omega)).mpr (h m hm k hk)

def SeparatedFrom (a n k : ℕ) := ∀ m : ℕ, a ≤ m → Separated m n k

theorem separated_from :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 2*a ≤ n → ∀ k : ℕ,
      SeparatedFrom a n k ↔ From a n k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (E137Proof.Short.sparse_primes 10)
  filter_upwards [separated_iff,eventually_ge_atTop N] with n h hn
  intro a ha k
  refine ⟨fun hh m hm => separated_implies (hh m hm),?_⟩
  intro hf m hm
  have hx := count_lb (hf a le_rfl)
  rw [eq_half ha,halfCount] at hx
  have := hN (a+n) (by omega)
  exact (h m k (by omega)).mpr (hf m hm)

theorem separated_thresholds :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ, 3*a < ram k →
      IsLeast {n : ℕ | ∀ t ≥ n, SeparatedFrom a t k} (ram k - a) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp separated_from
  filter_upwards [all_cutoffs,eventually_ge_atTop (2*N+3)] with k h hk
  intro a ha
  have hr := k_le_ram k
  have hs := (h a ha).1
  refine ⟨fun t ht => (hN t (by omega) a (by omega) k).mpr (hs.1 t ht),?_⟩
  intro n hn
  exact hs.2 (show ∀ t ≥ n, From a t k from
    fun t ht m hm => separated_implies (hn t ht m hm))

end E137Proof.Sharp

#print axioms E137Proof.Sharp.separated_iff
#print axioms E137Proof.Sharp.separated_many
#print axioms E137Proof.Sharp.separated_from
#print axioms E137Proof.Sharp.separated_thresholds
