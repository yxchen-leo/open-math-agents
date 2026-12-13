import Band

/-!
# Exact leading constant for the worst starting point

The proof is uniform in m. The only dependence on ABC is the density
of good rows above the square threshold.
-/

namespace E137Proof.Sharp
open Finset Filter Real
open E137Proof.Elementary
open scoped Topology

lemma log_two_half : (1/2:ℝ) ≤ log 2 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ)<(2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  linarith

lemma log_diverges : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma generous (habc : FiniteABC) : ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, 65536*n ≤ m+n → (n:ℝ) ≤ count m n * log n := by
  filter_upwards [negligible,high habc,eventually_ge_atTop 4,
    log_diverges.eventually_ge_atTop 5] with n hs hhi hn hl
  intro m hf
  change 5 ≤ log n at hl
  by_cases hu : m+n ≤ n^2
  · have h := far_gain hn hs hf hu
    have hn' : 0 < n := by omega
    have hr := log_le_log (by positivity : 0 < (2:ℝ)^(2*n))
      (by exact_mod_cast h : (2:ℝ)^(2*n) ≤ (n:ℝ)^count m n)
    rw [log_pow,log_pow] at hr
    push_cast at hr
    have h₂ := mul_le_mul_of_nonneg_right log_two_half (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [h₂,hr]
  · have hW := hhi m (lt_of_not_ge hu)
    have hc : (witnessRows m n).card ≤ count m n :=
      count_lb (from_witness_rows le_rfl)
    calc
      _ ≤ 5*(count m n:ℝ) := by exact_mod_cast (show n ≤ 5*count m n by omega)
      _ ≤ _ := by rw [mul_comm];exact mul_le_mul_of_nonneg_left hl (by positivity)

lemma band_lower {a : ℝ} (ha : a < 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m+n ≤ 65536*n →
      a*n < count m n * log n := by
  let ε := (1/2-a)/2
  have hε : 0 < ε := by unfold ε;linarith
  filter_upwards [mass_est hε,eventually_ge_atTop 2,
    log_diverges.eventually (eventually_gt_atTop (a*log 65536/ε))] with n h hn hl
  intro m hm
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hl0 := log_pos hn'
  have hL : 0 < log n + log 65536 := add_pos hl0 (log_pos (by norm_num))
  change a*log 65536/ε < log n at hl
  have hb : a*(log n+log 65536) < (1/2-ε)*log n := by
    have hp := (div_lt_iff₀ hε).mp hl
    unfold ε at *
    linarith
  have hcard : (band m n).card ≤ count m n := card_le_card (band_sub m n)
  have hs : (1/2-ε)*n ≤ count m n * (log n+log 65536) :=
    ((h m hm).1.trans (mass_bounds (by omega) hm).2).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hL.le)
  apply lt_of_mul_lt_mul_right _ hL.le
  calc
    _ = a*(log n+log 65536)*n := by ring
    _ < (1/2-ε)*log n*n := mul_lt_mul_of_pos_right hb hn0
    _ = (1/2-ε)*n*log n := by ring
    _ ≤ count m n * (log n+log 65536)*log n := mul_le_mul_of_nonneg_right hs hl0.le
    _ = _ := by ring

lemma one_upper {a : ℝ} (ha : 1/2 < a) :
    ∀ᶠ n : ℕ in atTop, count 1 n * log n < a*n := by
  let ε := (a-1/2)/3
  have hε : 0 < ε := by unfold ε;linarith
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [mass_est hε,eventually_ge_atTop 3, ht.eventually_ge_atTop (1/ε),
      log_diverges.eventually (eventually_gt_atTop (a*log 2/ε))]
      with n h hn hnε hl
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hLn : 0 < log n := log_pos (by linarith)
  have hL := sub_pos.mpr (log_lt_log (by norm_num) hn')
  have hm : 1+n ≤ 65536*n := by omega
  change 1/ε ≤ (n:ℝ) at hnε
  have h1 : 1 ≤ (n:ℝ)*ε := (div_le_iff₀ hε).mp hnε
  change a*log 2/ε < log n at hl
  have hb : (1/2+2*ε)*log n < a*(log n-log 2) := by
    have h2 := (div_lt_iff₀ hε).mp hl
    unfold ε at *
    linarith
  have hh : (n:ℝ) ≤ 2*cutAt 1 n := by
    exact_mod_cast (show n ≤ 2*cutAt 1 n by unfold cutAt;omega)
  have hs : count 1 n * (log n-log 2) ≤ (1/2+2*ε)*n := by
    unfold count
    rw [band_one]
    refine ((mass_bounds (by omega) hm).1.trans (h _ hm).2).trans ?_
    push_cast
    linarith
  apply lt_of_mul_lt_mul_right _ hL.le
  calc
    _ = count 1 n*(log n-log 2)*log n := by ring
    _ ≤ (1/2+2*ε)*n*log n := mul_le_mul_of_nonneg_right hs hLn.le
    _ = (1/2+2*ε)*log n*n := by ring
    _ < a*(log n-log 2)*n := mul_lt_mul_of_pos_right hb hn0
    _ = _ := by ring

theorem asymptotic_of_abc (habc : FiniteABC) :
    Tendsto (fun n : ℕ => (worst n:ℝ) * log n / n) atTop (𝓝 (1/2:ℝ)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    filter_upwards [band_lower ha,generous habc,eventually_ge_atTop 1] with n hlo hhi hn
    obtain ⟨m,_,hm⟩ := worst_attained n
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    change a < (worst n:ℝ) * log n / n
    rw [←hm,lt_div_iff₀ hnR]
    rcases le_total (m+n) (65536*n) with h | h
    · exact hlo m h
    exact (show a*(n:ℝ)<n by nlinarith).trans_le (hhi m h)
  · intro a ha
    filter_upwards [one_upper ha,eventually_ge_atTop 1] with n h hn
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    change (worst n:ℝ) * log n / n < a
    rw [div_lt_iff₀ (by linarith : 0 < (n:ℝ))]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (worst_le 1 n (by decide)))
      (log_nonneg hnR)).trans_lt h

end E137Proof.Sharp
