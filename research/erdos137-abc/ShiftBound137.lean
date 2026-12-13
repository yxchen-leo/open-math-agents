import ExactMin
import Quantitative137

/-!
# Uniform estimates for a changing lower bound on the offset

This extends the offset comparison to all cutoffs a ≤ n/2 simultaneously.
The fixed-proportion version of the tail minimum is in S. Venkat, Corollary
4.2, https://hexagonmath.org/pdf/2611.00598v1. For the shrinking margin
treated below we compare differences of Chebyshev sums.
-/

namespace E137Proof.Sharp
open Finset Filter Real Chebyshev

lemma half_lower {m n : ℕ} (h : m ≤ n) : halfCount (m+n) ≤ count m n := by
  have he : (band m n).card = halfCount (m+n) := by
    rw [← strip_half,band,show cutAt m n = (m+n)/2 by unfold cutAt;omega]
    rfl
  rw [← he]
  exact card_le_card (band_sub m n)

lemma all_far :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 2*a ≤ n → ∀ m : ℕ, n ≤ m →
      halfCount (a+n) < count m n := by
  filter_upwards [generous OAI.NumberTheory.ABC.abc,
    mass_error 0 (show (0:ℝ) < 1/100 by norm_num),
    log_diverges.eventually_ge_atTop (10*log 2),
    log_diverges.eventually_ge_atTop (9*log 65536),
    eventually_ge_atTop 100] with n hf he hL hR hn
  intro a ha m hm
  change 10*log 2 ≤ log n at hL
  change 9*log 65536 ≤ log n at hR
  have hnr : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_nonneg (show (1:ℝ) ≤ n by linarith)
  have hU : (count a n : ℝ)*log n < 7/8*n := by
    have h := he a (by omega)
    rw [pow_zero,mul_one,abs_le] at h
    have hwidth : (4:ℝ)*(a+n-(cutAt a n:ℝ)) ≤ 3*n+4 := by
      rw [mul_sub, sub_le_iff_le_add]
      exact_mod_cast (show 4*(a+n) ≤ 3*n+4+4*cutAt a n by unfold cutAt;omega)
    have hb := (mass_bounds (m:=a) (by omega : 0 < n) (by omega)).1
    have hscaled := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) (band a n).card)
    rw [count,band_small ha]
    linarith only [h.2,hwidth,hb,hscaled,hnr]
  have hD : 7/8*(n:ℝ) ≤ count m n * log n := by
    rcases le_total (65536*n) (m+n) with h|h
    · exact le_trans (by linarith only [hnr]) (hf m h)
    have h' := he m h
    rw [pow_zero,mul_one,abs_le,show cutAt m n = m by unfold cutAt;omega] at h'
    have hb := (mass_bounds (by omega : 0 < n) h).2
    have hscaled := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α:=ℝ) (band m n).card)
    have hc := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (band_sub m n))) hlog
    unfold count
    linarith only [h'.1,hb,hscaled,hnr,hc]
  rw [←eq_half ha]
  by_contra! h
  exact hU.not_ge (hD.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hlog))

lemma shift_ineq {u v n : ℕ} (hu : n ≤ u) (huv : u ≤ v) (hv : v ≤ 2*n)
    (hn : 3 ≤ n) {L δ : ℝ} (hL : 0 ≤ L)
    (he : ∀ x : ℕ, n ≤ 3*x → x ≤ 65536*n → |theta x - x| * L ≤ δ)
    (hc : 2*(theta v - theta u) ≤ 3*(theta (v/2:ℕ) - theta (u/2:ℕ))) :
    ((v:ℝ)-u)*L ≤ 3*L+20*δ := by
  have herr (t : ℕ) (ht : n ≤ 3*t) (ht' : t ≤ 65536*n) :
      -δ ≤ (theta t-t)*L ∧ (theta t-t)*L ≤ δ := by
    have h := he t ht ht'
    rw [←abs_of_nonneg hL,←abs_mul,abs_le] at h
    exact h
  have h1 := (herr v (by omega) (by omega)).1
  have h2 := (herr u (by omega) (by omega)).2
  have h3 := (herr (v/2) (by omega) (by omega)).2
  have h4 := (herr (u/2) (by omega) (by omega)).1
  have h5 : (2:ℝ)*((v/2:ℕ) : ℝ)+u ≤ 2*((u/2:ℕ) : ℝ)+v+1 := by
    exact_mod_cast (show 2*(v/2)+u ≤ 2*(u/2)+v+1 by omega)
  have h6 := mul_le_mul_of_nonneg_right h5 hL
  have h7 := mul_le_mul_of_nonneg_right hc hL
  linarith only [h1,h2,h3,h4,h6,h7]

lemma strip_le_of_half {u v : ℕ} (huv : u ≤ v) (h : halfCount v ≤ halfCount u) :
    (strip u v).card ≤ (strip (u/2) (v/2)).card := by
  have h1 := strip_card huv
  have h2 := strip_card (show u/2 ≤ v/2 by omega)
  have h3 := strip_card (Nat.div_le_self u 2)
  have h4 := strip_card (Nat.div_le_self v 2)
  rw [strip_half] at h3 h4
  omega

/-- A uniform estimate on every later half interval with no more primes. -/
lemma half_dips (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℕ, n ≤ u → 2*u ≤ 3*n → u ≤ v →
       halfCount v ≤ halfCount u → ((v:ℝ)-u)*(log n)^B ≤ ε*n := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (B:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by positivity : 0 < ε/6)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp distant
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (log_diverges.eventually_ge_atTop (3*log 2+2*log 65536))
  filter_upwards [theta_uniform B (by positivity : 0 < ε/40),ht.eventually hsmall,
    eventually_ge_atTop (N+M+4)] with n he hs hn
  intro u v hu hu' huv hc
  have hv : v ≤ 2*n := by
    by_contra! hx
    have h := hN (u-1) (by omega) (v-1) (by omega)
    rw [one_half (by omega : 1 ≤ u-1),one_half (by omega : 1 ≤ v-1),
      show 1+(u-1)=u by omega,show 1+(v-1)=v by omega] at h
    exact h.not_ge hc
  have hcmp := compare (show 2 ≤ n-1 by omega) (hM (n-1) (by omega)) huv
    (by omega) (show u/2 ≤ v/2 by omega) (by omega) (strip_le_of_half huv hc)
  have hL := pow_nonneg (log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)) B
  change ‖(log (n:ℝ))^(B:ℝ)‖ ≤ ε/6 * ‖(n:ℝ)^(1:ℝ)‖ at hs
  rw [rpow_natCast,rpow_one,norm_eq_abs,norm_eq_abs,abs_of_nonneg hL,
    abs_of_nonneg (Nat.cast_nonneg _)] at hs
  refine (shift_ineq hu huv hv (by omega) hL he hcmp).trans ?_
  linarith only [hs]

end E137Proof.Sharp
