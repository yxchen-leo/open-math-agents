import Theta420
import ExplicitTail137
import ThreeBands137

/-!
# A numerical lower bound beyond the diagonal

For n ≤ m we use two prime intervals up to m=2n, three up to m=13n/5,
and a primorial bound on the binomial coefficient for larger m.
-/

namespace E137Proof.Periodic
open Real Finset Chebyshev E137Proof.Sharp E137Proof.Elementary

lemma strip_lower {n a b : ℕ} (hn : large n) (ha : n ≤ 2*a)
    (hab : a ≤ b) (hb : b ≤ 4*n) :
    0.921*b - 1.075*a ≤ 1.001 * ((strip a b).card:ℝ) * log n := by
  have h₀ := hn.1
  have h₁ : mature a := by unfold mature;omega
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc
    _ ≤ theta b - theta a :=
      sub_le_sub (full_limits (h₁.mono hab)).1 (full_limits h₁).2
    _ = _ := strip_mass hab
    _ ≤ ∑ _p ∈ strip a b, 1.001 * log n := by
      apply sum_le_sum
      intro p h
      obtain ⟨_,hu,hp'⟩ := strip_aux h
      have he := log_le_log (by exact_mod_cast hp'.pos : (0:ℝ) < p)
        (by exact_mod_cast hu.trans hb : (p:ℝ) ≤ 4*n)
      rw [log_mul (by norm_num) hp.ne',show (4:ℝ) = 2*2 by norm_num,
        log_mul (by norm_num) (by norm_num)] at he
      linarith only [he,hn.2,log_two_lt_d9]
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

lemma add_third {n m : ℕ} (hn : 6 ≤ n) (hm : 2*n ≤ m) (hu : m ≤ 3*n) :
    (strip m (m+n)).card + (strip (m/2) ((m+n)/2)).card +
    (strip ((m+n)/4) ((m+n)/3)).card ≤ count m n := by
  let s := strip m (m+n)
  let t := strip (m/2) ((m+n)/2)
  let u := strip ((m+n)/4) ((m+n)/3)
  have hs : s = band m n := by
    rw [band,show cutAt m n = m by unfold cutAt;omega]
    rfl
  have hst : Disjoint s t := by
    apply disjoint_left.mpr
    intro p hp hq
    have := (strip_aux hp).1
    have := (strip_aux hq).2.1
    omega
  have hsu : Disjoint (s ∪ t) u := by
    apply disjoint_left.mpr
    intro p hp hq
    have := (strip_aux hq).2.1
    rcases mem_union.mp hp with h|h <;> have := (strip_aux h).1 <;> omega
  change s.card + t.card + u.card ≤ (simples m n).card
  rw [←card_union_of_disjoint hst,←card_union_of_disjoint hsu]
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with h|h
  · rcases mem_union.mp h with h|h
    · exact band_sub _ _ (hs ▸ h)
    obtain ⟨hl,ht,hp⟩ := strip_aux h
    exact twice_simple hp (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hl,ht,hp⟩ := strip_aux h
  exact thrice_simple hp (by omega) (by omega) (by omega) (by omega) (by omega)

lemma near_diagonal {n m : ℕ} (hn : large n) (hm : n ≤ m) (hu : m ≤ 2*n) :
    0.89*n ≤ count m n * log n := by
  have h₀ := hn.mature.floor
  have H : (1024:ℝ) ≤ n := by exact_mod_cast h₀
  have U : (m:ℝ) ≤ 2*n := by exact_mod_cast hu
  have h₁ := strip_lower hn (by omega : n ≤ 2*m) (by omega : m ≤ m+n) (by omega)
  have h₂ := strip_lower hn (by omega : n ≤ 2*((m+n)/3))
    (by omega : (m+n)/3 ≤ (m+n)/2) (by omega)
  have hc := next_lower hm (by omega)
  rw [max_eq_right (by omega : m/2 ≤ (m+n)/3)] at hc
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) (log_natCast_nonneg n)
  have ha : 3*(↑((m+n)/3):ℝ) ≤ m+(n:ℝ) := by exact_mod_cast (show 3*((m+n)/3) ≤ m+n by omega)
  have hb : (m:ℝ)+n ≤ 2*(↑((m+n)/2):ℝ)+1 :=
    by exact_mod_cast (show m+n ≤ 2*((m+n)/2)+1 by omega)
  rw [Nat.cast_add] at h₁ h₃
  linarith only [H,U,h₁,h₂,h₃,ha,hb]

lemma past_two {n m : ℕ} (hn : large n) (hm : 2*n ≤ m) (hu : 5*m ≤ 13*n) :
    0.89*n ≤ count m n * log n := by
  have h₀ := hn.mature.floor
  have H : (1024:ℝ) ≤ n := by exact_mod_cast h₀
  have U : 5*(m:ℝ) ≤ 13*n := by exact_mod_cast hu
  have h₁ := strip_lower hn (by omega : n ≤ 2*m) (by omega : m ≤ m+n) (by omega)
  have h₂ := strip_lower hn (by omega : n ≤ 2*(m/2)) (by omega : m/2 ≤ (m+n)/2) (by omega)
  have h₃ := strip_lower hn (by omega : n ≤ 2*((m+n)/4))
    (by omega : (m+n)/4 ≤ (m+n)/3) (by omega)
  have hc := add_third (by omega) hm (by omega)
  have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) (log_natCast_nonneg n)
  have ha : 2*(↑(m/2):ℝ) ≤ m := by exact_mod_cast (show 2*(m/2) ≤ m by omega)
  have hb : (m:ℝ)+n ≤ 2*(↑((m+n)/2):ℝ)+1 :=
    by exact_mod_cast (show m+n ≤ 2*((m+n)/2)+1 by omega)
  have hd : (m:ℝ)+n ≤ 3*(↑((m+n)/3):ℝ)+2 :=
    by exact_mod_cast (show m+n ≤ 3*((m+n)/3)+2 by omega)
  have he : 4*(↑((m+n)/4):ℝ) ≤ m+(n:ℝ) := by exact_mod_cast (show 4*((m+n)/4) ≤ m+n by omega)
  rw [Nat.cast_add] at h₁
  rw [Nat.cast_add,Nat.cast_add] at h₄
  linarith only [H,U,h₁,h₂,h₃,h₄,ha,hb,hd,he]

lemma far_diagonal {n N : ℕ} (hn : large n) (hl : 18*n ≤ 5*N) (hu : N ≤ n^2) :
    0.89*n ≤ (tailFactors N n).card * log n := by
  have hb := hn.mature.floor
  have he : 2*n ≤ N := by omega
  have h := basic_gain (by omega) he hu
  have hs := small_error hn he hu
  have h0 := Nat.cast_nonneg (α:=ℝ) n
  have ht := Nat.cast_nonneg (α:=ℝ) (tailFactors N n).card
  by_cases hd : N ≤ 1024*n
  · have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hr : (3:ℝ)^2 / 5 ≤ N/(2*(n:ℝ)) := by
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
      have hv : 18*(n:ℝ) ≤ 5*N := by exact_mod_cast hl
      linarith only [hv]
    have hr' := log_le_log (by norm_num) hr
    rw [log_div (by norm_num) (by norm_num),log_pow,Nat.cast_ofNat] at hr'
    have hh : 1.973 ≤ log 4 + log (N/(2*(n:ℝ))) := by
      rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
      linarith only [hr',log_two_gt_d9,log_three_gt_d9,log_five_lt_d9]
    rw [degree,if_pos hd,Nat.cast_one,one_mul,show cut N n = n by unfold cut;omega] at h
    have hw := mul_le_mul_of_nonneg_left ((log_range hn he hu).2 hd) ht
    linarith only [h0,h,hs,hw,(full_limits hn.mature).2,mul_le_mul_of_nonneg_left hh h0]
  have hw := (total_gain hn he).trans h
  rw [if_neg hd] at hw
  have hm := mul_le_mul_of_nonneg_left (log_range hn he hu).1 ht
  linarith only [h0,hs,hw,hm]

theorem outer_effective {n m : ℕ} (hn : large n) (hm : n ≤ m) (hu : m+n ≤ n^2) :
    0.89*n ≤ count m n * log n := by
  by_cases h : m ≤ 2*n
  · exact near_diagonal hn hm h
  by_cases h' : 5*m ≤ 13*n
  · exact past_two hn (by omega) h'
  have hc : (tailFactors (m+n) n).card ≤ count m n :=
    count_lb (transfer le_rfl le_rfl le_rfl hu (.inl le_rfl))
  exact (far_diagonal hn (by omega : 18*n ≤ 5*(m+n)) hu).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (log_natCast_nonneg n))

end E137Proof.Periodic
