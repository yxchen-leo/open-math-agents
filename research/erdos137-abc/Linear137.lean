import Range137

/-!
# Uniform counts on the linear scale

Use a common logarithmic weight for all prime counts. This also handles
very short strips, since the error is absolute on the scale n/log n.
The two linear expressions below agree with the first two pieces of
Sunay Venkat's limiting profile in Theorem 4.1 (https://hexagonmath.org/pdf/2611.00598v1).
-/

namespace E137Proof.Sharp
open Filter Finset Chebyshev Real E137Proof.Elementary

lemma absorb_const {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ ε*n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (C/ε)] with n hn
  exact (div_le_iff₀' hε).mp hn

lemma strip_weight_bound {n u v : ℕ} (hn : 1 ≤ n)
    (hu : n ≤ 3*u) (hv : v ≤ 65536*n) (huv : u ≤ v) :
    |(strip u v).card * log n - (theta v - theta u)|
      ≤ (Nat.primeCounting (65536*n) : ℝ)*65536 := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcard : (strip u v).card ≤ Nat.primeCounting (65536*n) := by
    rw [exact_strip]
    exact (Nat.sub_le _ _).trans (Nat.monotone_primeCounting hv)
  have he : (strip u v).card * log n - (theta v - theta u) =
      ∑ p ∈ strip u v, (log n - log (p:ℝ)) := by
    rw [strip_mass huv,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [he]
  calc
    _ ≤ ∑ p ∈ strip u v, |log n - log (p:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ strip u v, (65536:ℝ) := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨hl,hh,hp⟩ := strip_aux hp
      have hpr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
      have h₁ : (n:ℝ) ≤ 3*p := by exact_mod_cast (show n ≤ 3*p by omega)
      have h₂ : (p:ℝ) ≤ 65536*n := by exact_mod_cast hh.trans hv
      have h₃ := log_le_log hnr h₁
      have h₄ := log_le_log hpr h₂
      rw [log_mul (by norm_num) hpr.ne'] at h₃
      rw [log_mul (by norm_num) hnr.ne'] at h₄
      rw [abs_le]
      constructor <;> linarith only [h₃,h₄,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
        log_le_sub_one_of_pos (by norm_num : (0:ℝ)<65536)]
    _ = (strip u v).card * (65536:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by norm_num)

theorem strip_est {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℕ, n ≤ 3*u → u ≤ v → v ≤ 65536*n →
      |(strip u v).card * log n - ((v:ℝ)-u)| ≤ ε*n := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((65536:ℝ)*65536*3/ε)
  have hmr := (div_lt_iff₀ hε).mp hM
  obtain ⟨L,hL⟩ := eventually_atTop.mp (E137Proof.Short.sparse_primes M)
  filter_upwards [theta_uniform 0 (by positivity : 0 < ε/3),eventually_ge_atTop (L+1)]
    with n ht hn
  have hs : (M:ℝ)*Nat.primeCounting (65536*n) ≤ 65536*n := by
    exact_mod_cast hL (65536*n) (by omega)
  have he := mul_le_mul_of_nonneg_left hs hε.le
  have hh := mul_le_mul_of_nonneg_right hmr.le (Nat.cast_nonneg (α:=ℝ)
    (Nat.primeCounting (65536*n)))
  have hsmall : (Nat.primeCounting (65536*n):ℝ)*65536 ≤ ε/3*n := by
    linarith only [he,hh]
  intro u v hu huv hv
  have h₁ := ht u hu (by omega)
  have h₂ := ht v (by omega) hv
  have h₃ := (strip_weight_bound (by omega) hu hv huv).trans hsmall
  rw [pow_zero,mul_one,abs_le] at h₁ h₂
  rw [abs_le] at h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

theorem half_est {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, n ≤ y → y ≤ 3*n →
      |6*halfCount y*log n - 3*(y:ℝ)| ≤ ε*n := by
  filter_upwards [strip_est (by positivity : 0 < ε/12),absorb_const hε 6,
    eventually_ge_atTop 6] with n h hεn hn
  intro y hy hy'
  have h₁ := h (y/2) y (by omega) (by omega) (by omega)
  rw [strip_half,abs_le] at h₁
  have h₂ : 2*((y/2:ℕ):ℝ) ≤ y := by exact_mod_cast (show 2*(y/2) ≤ y by omega)
  have h₃ : (y:ℝ) ≤ 2*(y/2:ℕ)+1 := by exact_mod_cast (show y ≤ 2*(y/2)+1 by omega)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,hεn]

theorem first_two {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m ≤ n →
      |6*count m n*log n - max (3*((n:ℝ)+m)) ((n:ℝ)+7*m)| ≤ ε*n := by
  filter_upwards [half_est (by positivity : 0 < ε/3),strip_est (by positivity : 0 < ε/18),
    absorb_const hε 12,eventually_ge_atTop 9] with n h hs hεn hn
  intro m hm
  have hh := h (m+n) (by omega) (by omega)
  rw [abs_le] at hh
  push_cast at hh
  rcases le_or_gt (2*m) n with h₁|h₁
  · have hm' : 2*(m:ℝ) ≤ n := by exact_mod_cast h₁
    rw [eq_half h₁,max_eq_left (by linarith only [hm']),abs_le]
    constructor <;> linarith only [hh,hεn]
  have hm' : (n:ℝ) < 2*m := by exact_mod_cast h₁
  let v := (m+n)/3
  have hv : 3*v ≤ m+n ∧ m+n ≤ 3*v+2 := by unfold v;omega
  have hs' := hs v m (by omega) (by omega) (by omega)
  have h₂ : 3*(v:ℝ) ≤ m+n := by exact_mod_cast hv.1
  have h₃ : (m:ℝ)+n ≤ 3*v+2 := by exact_mod_cast hv.2
  rw [count_exact hm (by omega),excess,←exact_strip,Nat.cast_add,
      max_eq_right (by linarith only [hm']),abs_le]
  rw [abs_le] at hs'
  change -(ε*n) ≤ 6*((halfCount (m+n):ℝ)+(strip v m).card)*log n - (n+7*(m:ℝ)) ∧
    6*((halfCount (m+n):ℝ)+(strip v m).card)*log n - (n+7*(m:ℝ)) ≤ ε*n
  constructor <;> linarith only [hh,h₂,h₃,hs',hεn]

end E137Proof.Sharp

#print axioms E137Proof.Sharp.first_two
