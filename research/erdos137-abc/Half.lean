import Localize

/-!
# Comparisons with the primes in a half interval

The use of the function D and its relation to the extremal problem was
set out in S. Venkat, "Ramanujan primes and primes of exponent one in
products of consecutive integers", Lemma 2.1 and Theorem 1.1,
https://hexagonmath.org/pdf/2611.00598v1 (conditional in the paper).
Our count restricts to positive offsets, one less admissible offset
than the unrestricted classical minimum.
-/

namespace E137Proof.Sharp
open Finset Filter Real

def halfCount (y : ℕ) := Nat.primeCounting y - Nat.primeCounting (y/2)

lemma band_small {m n : ℕ} (hm : 2*m ≤ n) : simples m n = band m n := by
  refine Subset.antisymm ?_ (band_sub _ _)
  intro p hp
  obtain ⟨hp,hd,h2⟩ := mem_simples.mp hp
  have hp₁ := hp.one_lt
  obtain ⟨x,hx,hpx⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp hd
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  have hu := (Nat.le_of_dvd (by omega : 0 < x) hpx).trans hx₂
  apply mem_band.mpr
  refine ⟨hp,?_,hu⟩
  unfold cutAt
  by_contra! h
  let a := p*(m/p+1)
  have hma : m < a := Nat.lt_mul_div_succ m hp.pos
  have hau : a+p ≤ m+n := by
    by_cases hpm : p ≤ m
    · unfold a
      rw [mul_add,mul_one,mul_comm p (m/p)]
      have := Nat.div_mul_le_self m p
      omega
    · unfold a
      rw [Nat.div_eq_of_lt (by omega : m < p),zero_add,mul_one]
      omega
  have hs : ({a,a+p} : Finset ℕ) ⊆ Ioc m (m+n) := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hpa : p ∣ a := dvd_mul_right _ _
  apply h2
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hs)
  rw [prod_insert (by simp;omega),prod_singleton,sq]
  exact mul_dvd_mul hpa (dvd_add hpa dvd_rfl)

lemma strip_half (y : ℕ) : (strip (y/2) y).card = halfCount y := by
  have h := strip_card (Nat.div_le_self y 2)
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at h
  unfold halfCount
  omega

lemma eq_half {m n : ℕ} (hm : 2*m ≤ n) : count m n = halfCount (m+n) := by
  rw [count,band_small hm,←strip_half]
  have h : cutAt m n = (m+n)/2 := by unfold cutAt;omega
  rw [band,h]
  rfl

lemma one_half {n : ℕ} (hn : 1 ≤ n) : count 1 n = halfCount (1+n) := by
  rw [count,band_one,←strip_half]
  have h : cutAt 1 n = (1+n)/2 := by unfold cutAt;omega
  rw [band,h]
  rfl

lemma distant :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, 4*n ≤ 3*x → count 1 n < count 1 x := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (band_lower (by norm_num : (9:ℝ)/20 < 1/2))
  filter_upwards [one_upper (by norm_num : (1:ℝ)/2 < 11/20),
    log_diverges.eventually_ge_atTop 16,eventually_ge_atTop L,
    eventually_ge_atTop 6] with n h hn hL' hn'
  intro x hx
  have h₁ := hL x (by omega) 1 (by omega)
  change 16 ≤ log n at hn
  have hnx : 4*(n:ℝ) ≤ 3*x := by exact_mod_cast hx
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx0 : 0 < (x:ℝ) := by linarith
  have hln : 0 < log n := by linarith
  have hlx : 0 < log x := log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlog := log_le_sub_one_of_pos (div_pos hx0 hn0)
  rw [log_div hx0.ne' hn0.ne'] at hlog
  have hlog' : (log x-log n+1)*n ≤ (x:ℝ) :=
    (le_div_iff₀ hn0).mp (by linarith)
  have hfac := mul_le_mul_of_nonneg_right hn
    (by linarith : 0 ≤ 9*(x:ℝ)-11*n)
  have hgap : (11/20:ℝ)*n*log x ≤ 9/20*x*log n := by
    linarith only [hlog',hfac,hnx,hn0,hx0]
  by_contra! hc
  have hcm : count 1 x * log n ≤ (count 1 n:ℝ) * log n :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hln.le
  have ht := (mul_le_mul_of_nonneg_right (hcm.trans h.le) hlx.le).trans hgap
  have hu := mul_lt_mul_of_pos_right h₁ hln
  linarith only [ht,hu]

end E137Proof.Sharp
