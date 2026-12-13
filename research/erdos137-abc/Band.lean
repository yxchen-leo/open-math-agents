import Counts
import Polynomial137

/-!
# Chebyshev weights in the range m+n ≤ 65536 n

We use the quantitative prime number theorem in the merged R2.H1 proof.
Only its consequence giving a logarithmic error bound for theta
is required. For every fixed log power there is a uniform estimate over
all scaled subintervals with endpoints between n/3 and 65536 n.
-/

namespace E137Proof.Sharp
open Finset Filter Real
open Chebyshev

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H1.lean#L8432-L8552 (via LTS Wiki)
lemma theta_uniform (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, n ≤ 3*u → u ≤ 65536*n →
       |theta u - u| * (log n)^B ≤ ε*n := by
  have h := H1ShortPrimes.theta_error MediumPNT B
    (show 0 < ε/(65536*2^B) by positivity)
  have ht : Tendsto (fun u : ℕ => (u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually h)
  filter_upwards [eventually_ge_atTop (3*M),eventually_ge_atTop 9] with n hn hn'
  intro u hlu hhu
  have hu : 3 ≤ u := by omega
  have huR : (3:ℝ) ≤ u := by exact_mod_cast hu
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hu0 : 0 < (u:ℝ) := by linarith
  have hluR : (n:ℝ) ≤ 3*u := by exact_mod_cast hlu
  have hhuR : (u:ℝ) ≤ 65536*n := by exact_mod_cast hhu
  have hl : log n ≤ 2*log u := by
    refine (log_le_log hn0 hluR).trans ?_
    rw [log_mul (by norm_num) hu0.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<3) huR]
  have h' := hM u (by omega)
  change |theta u - u| * (log u)^B ≤ ε/(65536*2^B)*u at h'
  calc
    _ ≤ |theta u - u| * (2*log u)^B := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_nonneg hnR) hl _) (abs_nonneg _)
    _ = (|theta u - u| * (log u)^B)*2^B := by rw [mul_pow];ring
    _ ≤ ε/(65536*2^B)*u*2^B := mul_le_mul_of_nonneg_right h' (by positivity)
    _ ≤ ε/(65536*2^B)*(65536*n)*2^B := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hhuR (by positivity)) (by positivity)
    _ = _ := by field_simp

noncomputable def mass (m n : ℕ) := theta (m+n : ℕ) - theta (cutAt m n)

lemma mass_eq (m n : ℕ) :
    mass m n = ∑ p ∈ band m n, log (p:ℝ) := by
  have hs : Nat.primesLE (cutAt m n) ⊆ Nat.primesLE (m+n) := by
    intro p hp
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans (by unfold cutAt; omega),hp⟩
  rw [mass,Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
  exact sub_eq_of_eq_add (sum_sdiff hs).symm

lemma mass_error (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m+n ≤ 65536*n →
      |mass m n - ((m:ℝ)+n-cutAt m n)| * (log n)^B ≤ ε*n := by
  filter_upwards [theta_uniform B (half_pos hε),eventually_ge_atTop 3] with n h hn
  intro m hm
  have hcut : n ≤ 3*cutAt m n := by unfold cutAt;omega
  have hhi : cutAt m n ≤ 65536*n := by unfold cutAt;omega
  have h1 := h (m+n) (by omega) hm
  have h2 := h _ hcut hhi
  have h3 : 0 ≤ (log n)^B := pow_nonneg (log_nonneg (by exact_mod_cast
    (show 1 ≤ n by omega))) _
  rw [mass, show (theta (m+n : ℕ) - theta (cutAt m n)) - ((m:ℝ)+n-cutAt m n) =
    (theta (m+n : ℕ) - (m+n : ℕ)) - (theta (cutAt m n) - cutAt m n) by push_cast;ring]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) h3).trans ?_
  rw [add_mul]
  linarith only [h1,h2]

lemma mass_est {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m+n ≤ 65536*n →
      (1/2-ε)*n ≤ mass m n ∧ mass m n ≤ ((m:ℝ)+n-cutAt m n)+ε*n := by
  filter_upwards [mass_error 0 hε] with n h
  intro m hm
  have ha := h m hm
  rw [pow_zero,mul_one,abs_le] at ha
  have hb : (2:ℝ)*cutAt m n ≤ 2*m+(n:ℝ) := by
    exact_mod_cast (show 2*cutAt m n ≤ 2*m+n by unfold cutAt;omega)
  constructor <;> linarith

lemma mass_bounds {m n : ℕ} (hn : 0 < n) (h : m+n ≤ 65536*n) :
    (band m n).card * (log n - log 2) ≤ mass m n ∧
     mass m n ≤ (band m n).card * (log n + log 65536) := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [mass_eq]
  constructor
  · calc
      _ = ∑ _p ∈ band m n, (log n - log 2) := by simp [mul_sub]
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro p hp
        obtain ⟨_,hc,_⟩ := mem_band.mp hp
        have hl : (n:ℝ) ≤ 2*p := by
          exact_mod_cast (show n ≤ 2*p by unfold cutAt at hc;omega)
        rw [←log_div hnR.ne' (by norm_num)]
        exact log_le_log (by positivity) ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
          (by linarith))
  · calc
      _ ≤ ∑ _p ∈ band m n, (log n + log 65536) := by
        refine sum_le_sum ?_
        intro p hp
        obtain ⟨hp,_,hu⟩ := mem_band.mp hp
        have hl : (p:ℝ) ≤ 65536*n := by exact_mod_cast hu.trans h
        rw [add_comm,←log_mul (by norm_num) hnR.ne']
        exact log_le_log (by exact_mod_cast hp.pos) hl
      _ = _ := by simp [mul_add]

end E137Proof.Sharp
