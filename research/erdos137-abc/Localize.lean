import Near

/-!
# The offset and the error in replacing the minimum by m = 1

The minimum is attained because the counts are natural numbers. Even an
offset that just matches the first count must be o(n/(log n)^B) for every
fixed natural B. All estimates are uniform over such offsets.
-/

namespace E137Proof.Sharp
open Finset Filter Real Chebyshev

lemma offset_ineq {m n : ℕ} (h₁ : 0 < m) (h₂ : m < n) (hn : 3 ≤ n)
    {L δ : ℝ} (hL : 0 ≤ L)
    (he : ∀ u : ℕ, n ≤ 3*u → u ≤ 65536*n → |theta u - u| * L ≤ δ)
    (hc : 2*(theta (m+n:ℕ) - theta (1+n:ℕ)) ≤
      3*(theta (cutAt m n) - theta (cutAt 1 n))) :
    (m:ℝ)*L ≤ 4*L + 20*δ := by
  have herr (t : ℕ) (ht : n ≤ 3*t) (ht' : t ≤ 65536*n) :
      -δ ≤ (theta t-t)*L ∧ (theta t-t)*L ≤ δ := by
    have h := he t ht ht'
    rw [←abs_of_nonneg hL,←abs_mul,abs_le] at h
    exact h
  have h1 := (herr (m+n) (by omega) (by omega)).1
  have h2 := (herr (1+n) (by omega) (by omega)).2
  have h3 := (herr (cutAt m n) (by unfold cutAt;omega) (by unfold cutAt;omega)).2
  have h4 := (herr (cutAt 1 n) (by unfold cutAt;omega) (by unfold cutAt;omega)).1
  have h5 : (2:ℝ)*(cutAt m n - (cutAt 1 n:ℝ)) ≤ m := by
    rw [mul_sub,sub_le_iff_le_add]
    exact_mod_cast (show 2*cutAt m n ≤ m+2*cutAt 1 n by unfold cutAt;omega)
  have h6 := mul_le_mul_of_nonneg_right h5 hL
  have h7 := mul_le_mul_of_nonneg_right hc hL
  push_cast at h1 h2 h7
  linarith only [h1,h2,h3,h4,h6,h7]

theorem offsets (habc : FiniteABC) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → count m n ≤ count 1 n →
      (m:ℝ) * (log n)^B ≤ ε*n := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (B:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (by positivity : 0 < ε/8)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [near habc,theta_uniform B (by positivity : 0 < ε/40), ht.eventually hsmall,
    eventually_ge_atTop 3] with n h hn hs hn'
  intro m hm hc
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hL := pow_nonneg (log_nonneg hnR) B
  change ‖(log (n:ℝ))^(B:ℝ)‖ ≤ ε/8 * ‖(n:ℝ)^(1:ℝ)‖ at hs
  rw [rpow_natCast,rpow_one,norm_eq_abs,norm_eq_abs,abs_of_nonneg hL,
    abs_of_nonneg (Nat.cast_nonneg _)] at hs
  obtain ⟨hmn,hcmp⟩ := h m hm hc
  refine (offset_ineq hm hmn hn' hL hn hcmp).trans ?_
  linarith only [hs]

lemma loss {m n : ℕ} (hm : 0 < m) : count 1 n ≤ count m n + m := by
  have h : band 1 n ⊆ band m n ∪ Ioc (cutAt 1 n) (cutAt m n) := by
    intro p hp
    obtain ⟨hp,hl,hu⟩ := mem_band.mp hp
    by_cases h : cutAt m n < p
    · exact mem_union_left _ (mem_band.mpr ⟨hp,h,by omega⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨hl,by omega⟩)
  calc
    _ = (band 1 n).card := by unfold count;rw [band_one]
    _ ≤ _ := card_le_card h
    _ ≤ _ := card_union_le _ _
    _ ≤ count m n + m := Nat.add_le_add (card_le_card (band_sub m n))
      (by rw [Nat.card_Ioc];unfold cutAt;omega)

theorem close_to_first (habc : FiniteABC) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((count 1 n:ℝ)-worst n) * (log n)^B ≤ ε*n := by
  filter_upwards [offsets habc B hε,eventually_ge_atTop 1] with n h hn
  obtain ⟨m,hm,he⟩ := worst_attained n
  have hl : (count 1 n:ℝ) ≤ worst n + (m:ℝ) := by
    rw [←he]
    exact_mod_cast loss (n:=n) hm
  have hu := h m hm (he.le.trans (worst_le 1 n (by decide)))
  refine le_trans ?_ hu
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg
    (log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)) B)

end E137Proof.Sharp
