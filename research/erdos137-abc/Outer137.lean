import Linear137

/-!
# Sharp lower bound past the diagonal

Uniformly for m ≥ n the count is at least (4/3-o(1)) n/log n.
At m=n the first two bands give exactly this coefficient.
-/

namespace E137Proof.Sharp
open Filter Real E137Proof.Elementary

lemma outermost : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 65536*n ≤ m+n →
    8*(n:ℝ) ≤ 6*(count m n:ℝ)*log n := by
  filter_upwards [negligible,high OAI.NumberTheory.ABC.abc,eventually_ge_atTop 4,
    log_diverges.eventually_ge_atTop 7] with n hs hhi hn hl
  intro m hf
  change 7 ≤ log n at hl
  by_cases hu : m+n ≤ n^2
  · have h := far_gain hn hs hf hu
    have hr := log_le_log (by positivity : 0 < (2:ℝ)^(2*n))
      (by exact_mod_cast h : (2:ℝ)^(2*n) ≤ (n:ℝ)^count m n)
    rw [log_pow,log_pow] at hr
    push_cast at hr
    have h₂ := mul_le_mul_of_nonneg_right (show (2:ℝ)/3 ≤ log 2 by
      linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [h₂,hr]
  · have hW := hhi m (lt_of_not_ge hu)
    have hc : (witnessRows m n).card ≤ count m n :=
      count_lb (from_witness_rows le_rfl)
    have hb : (n:ℝ) ≤ 5*count m n := by exact_mod_cast (show n ≤ 5*count m n by omega)
    have he := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (count m n))
    linarith only [hb,he,Nat.cast_nonneg (α:=ℝ) (count m n)]

theorem beyond_diagonal {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m →
      (8-ε)*n ≤ 6*(count m n:ℝ)*log n := by
  filter_upwards [strip_est (by positivity : 0 < ε/24),outermost,absorb_const hε 12,
    eventually_ge_atTop 6] with n h hf hεn hn
  intro m hm
  rcases le_total (65536*n) (m+n) with hu|hu
  · linarith only [hf m hu,hεn]
  let u := max (m/2) ((m+n)/3)
  let v := (m+n)/2
  have hv : 6*u+2*n ≤ 6*v+6 := by unfold u v;omega
  have hu' : n ≤ 3*u ∧ u ≤ v ∧ v ≤ 65536*n := by unfold u v;omega
  have hw : 6*(u:ℝ)+2*n ≤ 6*v+6 := by exact_mod_cast hv
  have h₁ := h m (m+n) (by omega) (by omega) hu
  have h₂ := h u v hu'.1 hu'.2.1 hu'.2.2
  have h₃ : ((strip m (m+n)).card:ℝ)+(strip u v).card ≤ count m n := by
    exact_mod_cast next_lower hm hn
  have h₄ := mul_le_mul_of_nonneg_right h₃ (log_nonneg
    (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n))
  rw [abs_le] at h₁ h₂
  push_cast at h₁
  linarith only [h₁.1,h₂.1,h₄,hεn,hw]

theorem away_diagonal {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, (a:ℝ)+δ*n ≤ n →
      ∀ m : ℕ, n ≤ m → count a n < count m n := by
  filter_upwards [first_two hδ,beyond_diagonal hδ,eventually_ge_atTop 6] with n h hf hn
  intro a ha m hm
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd := mul_pos hδ hn'
  have han : a ≤ n := by exact_mod_cast (show (a:ℝ) ≤ n by linarith only [hd,ha])
  have h₁ := (abs_le.mp (h a han)).2
  have h₂ := hf m hm
  have hb : max (3*((n:ℝ)+a)) ((n:ℝ)+7*a) ≤ 8*n-3*δ*n := by
    apply max_le <;> linarith only [ha,hd,hn']
  by_contra! hle
  have hc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle : (count m n:ℝ) ≤ count a n)
    (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n))
  linarith only [h₁,h₂,hb,hc,hd]

end E137Proof.Sharp

#print axioms E137Proof.Sharp.beyond_diagonal
#print axioms E137Proof.Sharp.away_diagonal
