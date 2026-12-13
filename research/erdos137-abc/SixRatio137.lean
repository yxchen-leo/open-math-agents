import ChooseMany

/-!
# A prime count from a sixfold dilation

Cover every prime in (m, 6m] by two binomial coefficients. Then bound
the number of different prime factors of a single binomial coefficient
without any finer information on their exponents. This supplies a
separate low-range proof, avoiding the prime number theorem.
-/

namespace E137Proof.Quartic
open Finset Filter Chebyshev Real E137Proof.Elementary

lemma carry {p N k : ℕ} (hp : p.Prime) (hk : k ≤ N)
    (hc : p ≤ k%p + (N-k)%p) : p ∣ N.choose k := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hp hk (show Nat.log p N < Nat.log p N + 2 by omega)]
  apply ne_of_gt
  apply card_pos.mpr
  refine ⟨1,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,?_⟩⟩
  simpa only [pow_one] using hc

lemma cover {m p : ℕ} (hp : p.Prime) (lo : m < p) (hi : p ≤ 6*m) :
    p ∣ (6*m).choose (3*m) * (3*m).choose m := by
  have rem (a : ℕ) (ha : p ≤ a) (hb : a < 2*p) : a%p = a-p := by
    rw [Nat.mod_eq_sub_mod ha,Nat.mod_eq_of_lt (by omega)]
  by_cases h3 : 3*m < p
  · exact dvd_mul_of_dvd_left (hp.dvd_choose h3 (by omega) hi) _
  by_cases h2 : 2*m < p
  · exact dvd_mul_of_dvd_right (hp.dvd_choose lo (by omega) (by omega)) _
  by_cases h : 2*p ≤ 3*m
  · apply dvd_mul_of_dvd_right
    apply carry hp (by omega)
    rw [Nat.mod_eq_of_lt lo,rem _ (by omega) (by omega)]
    omega
  · apply dvd_mul_of_dvd_left
    apply carry hp (by omega)
    rw [show 6*m-3*m=3*m by omega,rem _ (by omega) (by omega)]
    omega

theorem primorial_six (m : ℕ) : primorial (6*m) ≤ 2^(11*m) := by
  have hd : primorial (6*m) ∣ primorial m * ((6*m).choose (3*m) * (3*m).choose m) := by
    rw [primorial_eq_prod_primesLE]
    apply prod_primes_dvd _ (fun _ hp => (Nat.prime_of_mem_primesLE hp).prime)
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    by_cases h : p ≤ m
    · exact dvd_mul_of_dvd_left (hpp.dvd_primorial_iff.mpr h) _
    · exact dvd_mul_of_dvd_right (cover hpp (by omega) (Nat.mem_primesLE.mp hp).1) _
  have ha := Nat.choose_pos (by omega : 3*m ≤ 6*m)
  have hb := Nat.choose_pos (by omega : m ≤ 3*m)
  calc
    _ ≤ primorial m * ((6*m).choose (3*m) * (3*m).choose m) :=
      Nat.le_of_dvd (Nat.mul_pos (primorial_pos m) (Nat.mul_pos ha hb)) hd
    _ ≤ 4^m * (2^(6*m) * 2^(3*m)) := Nat.mul_le_mul (primorial_le_four_pow m)
      (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _))
    _ = _ := by
      rw [show (4:ℕ) = 2^2 by decide,←pow_mul,←pow_add,←pow_add]
      congr 1
      omega

lemma theta_six {n : ℕ} (h : 10000 ≤ n) : theta n ≤ 1.28*(n:ℝ) := by
  let m := (n+5)/6
  have hs : n ≤ 6*m := by unfold m; omega
  have hu : 6*(m:ℝ) ≤ n+5 := by exact_mod_cast (by unfold m; omega : 6*m ≤ n+5)
  have hb : (10000:ℝ) ≤ n := by exact_mod_cast h
  have hp := (primorial_mono hs).trans (primorial_six m)
  rw [theta_eq_log_primorial,Nat.floor_natCast]
  calc
    _ ≤ log ((2:ℝ)^(11*m)) := log_le_log
      (by exact_mod_cast primorial_pos n) (by exact_mod_cast hp)
    _ = (11*(m:ℝ))*log 2 := by rw [log_pow,Nat.cast_mul,Nat.cast_ofNat]
    _ ≤ _ := by
      have hle := mul_le_mul_of_nonneg_left log_two_lt_d9.le (by positivity : (0:ℝ) ≤ 11*m)
      linarith only [hle,hu,hb]

lemma pi_eventual : ∀ᶠ n : ℕ in atTop,
    (Nat.primeCounting n:ℝ)*log n ≤ 1.30*n := by
  have herr := integral_theta_div_log_sq_isLittleO.bound (by norm_num : (0:ℝ) < 0.01)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually herr,
    eventually_ge_atTop 10000] with n he hn
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hl : 0 < log (n:ℝ) := log_pos (by linarith)
  have ht := primeCounting_eq_theta_div_log_add_integral h2
  rw [Nat.floor_natCast] at ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ) < n / log n)] at he
  apply (le_div_iff₀ hl).mp
  rw [ht]
  have hθ := theta_six hn
  rw [←mul_div_assoc] at he
  refine (add_le_add le_rfl ((le_abs_self _).trans he)).trans ?_
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by linarith) hl.le

lemma choose_power {N n : ℕ} (hn : 4 ≤ n) (hl : 2*n ≤ N) :
    Nat.centralBinom n ≤ (2*n)^(N.choose n).primeFactors.card := by
  let r := (N.choose n).primeFactors.card
  change Nat.centralBinom n ≤ (2*n)^r
  by_cases hr : n ≤ r
  · calc
      _ ≤ 2^(2*n) := Nat.choose_le_two_pow _ _
      _ = 4^n := by rw [pow_mul];rfl
      _ ≤ (2*n)^r := (Nat.pow_le_pow_left (by omega : 4 ≤ 2*n) _).trans
        (Nat.pow_le_pow_right (by omega) hr)
  have hpos := Nat.choose_pos (by omega : n ≤ N)
  have hu : N.choose n ≤ N^r := calc
    _ = ∏ p ∈ (N.choose n).primeFactors, p^(N.choose n).factorization p :=
      (Nat.prod_factorization_pow_eq_self hpos.ne').symm
    _ ≤ ∏ _ ∈ (N.choose n).primeFactors, N :=
      prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
    _ = N^r := by rw [prod_const]
  have h := comparison (a:=N) (b:=2*n) hl hl (by rw [mul_comm])
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < N) : 0 < N^n)
  calc
    _ ≤ (2*n)^n * N^r := h.trans (Nat.mul_le_mul_left _ hu)
    _ = (2*n)^(n-r) * (2*n)^r * N^r := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
    _ ≤ N^(n-r) * (2*n)^r * N^r := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl _))
    _ = N^n * (2*n)^r := by rw [mul_right_comm,←pow_add,Nat.sub_add_cancel (by omega)]

lemma total_card (N n : ℕ) :
    (N.choose n).primeFactors.card ≤ Nat.primeCounting n + (tailFactors N n).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply le_trans _ (card_union_le (Nat.primesLE n) (tailFactors N n))
  apply card_le_card
  intro p hp
  rcases le_or_gt p n with h|h
  · exact mem_union.mpr (Or.inl (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors hp⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp,h⟩))

lemma contradiction_log {n k : ℕ} (hn : 2^100 ≤ n) (hk : 1 ≤ k)
    (hpi : (Nat.primeCounting n:ℝ)*log n ≤ 1.30*n)
    (hkn : n^(32*k) ≤ 2^n)
    (hf : 4^n ≤ n * (2*n)^(Nat.primeCounting n+k)) : False := by
  have hnn : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hlarge := log_le_log (by positivity : (0:ℝ)<2^100)
    (by exact_mod_cast hn : (2:ℝ)^100 ≤ n)
  rw [log_pow,Nat.cast_ofNat] at hlarge
  have hkn' := log_le_log (by positivity : (0:ℝ)<(n:ℝ)^(32*k))
    (by exact_mod_cast hkn : (n:ℝ)^(32*k) ≤ 2^n)
  rw [log_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat] at hkn'
  have hf' := log_le_log (by positivity : (0:ℝ)<4^n)
    (by exact_mod_cast hf : (4:ℝ)^n ≤ (n:ℝ)*(2*n)^(Nat.primeCounting n+k))
  rw [log_pow,show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat,
      log_mul hn'.ne' (by positivity),log_pow,log_mul (by norm_num) hn'.ne',Nat.cast_add] at hf'
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 ≤ log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hgap := mul_le_mul_of_nonneg_left hlarge
    (show (0:ℝ) ≤ (Nat.primeCounting n:ℝ)+k by positivity)
  have hlow := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hn'.le
  have hupp := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hn'.le
  linarith only [hlow,hupp,hgap,hkn',hf',hpi,hn',mul_le_mul_of_nonneg_right hk' hlog]

theorem ratio_supply : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 2*n ≤ N →
    ∀ k : ℕ, n^(32*k) ≤ 2^n → k ≤ (tailFactors N n).card := by
  filter_upwards [pi_eventual,eventually_ge_atTop (2^100)] with n hpi hn
  intro N hN k hk
  by_contra! h
  have h1 : 4 ≤ n := by omega
  refine contradiction_log hn (by omega : 1 ≤ k) hpi hk ?_
  have hcount := total_card N n
  have hc := Nat.four_pow_lt_mul_centralBinom n h1
  exact hc.le.trans (Nat.mul_le_mul_left _
    ((choose_power h1 hN).trans (Nat.pow_le_pow_right (by omega) (by omega))))

theorem ratio_low : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m+n ≤ n^2 →
    ∀ k : ℕ, n^(64*k) ≤ 2^n → HasPrimes m n k := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp ratio_supply
  filter_upwards [eventually_ge_atTop (2*B+4)] with n hn
  intro m hm hu k hk
  by_cases h : n ≤ m
  · exact transfer (hB n (by omega) (m+n) (by omega) k
        ((Nat.pow_le_pow_right (by omega) (show 32*k ≤ 64*k by omega)).trans hk))
        le_rfl le_rfl hu (Or.inl le_rfl)
  let b := (m+n)/2
  have hb : b ≤ n := by unfold b; omega
  have h₁ : n ≤ 2*b := by unfold b; omega
  have h₂ : 2 ≤ b := by omega
  have h₃ : b+b ≤ b^2 := by nlinarith
  have h₄ : b^(32*k) ≤ 2^b := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = b^(64*k) := by rw [←pow_mul,show 32*k*2=64*k by ring]
      _ ≤ n^(64*k) := Nat.pow_le_pow_left hb _
      _ ≤ 2^n := hk
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact transfer (hB b (by omega) (b+b) (by omega) k h₄)
    (by unfold b; omega) (by unfold b; omega) h₃ (Or.inr (by unfold b; omega))

end E137Proof.Quartic
