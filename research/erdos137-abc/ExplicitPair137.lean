import Effective137
import RowContent137

/-!
# An explicit bound for triples of prescribed diameter

We revisit the two-point argument with its full dependence on the
diameter. The application needs just one step of the folding argument.
-/

namespace E137Proof.Explicit
open Finset UniqueFactorizationMonoid E137Proof.Fold E137Proof.Elementary
open OAI.NumberTheory.ABC.Effective (heightThreshold log_radical_bound)

noncomputable def level (r : ℕ) := 3 ^ heightThreshold (1/((r:ℝ)+1))

theorem level_value (r : ℕ) : level r = tower (64000*(r+1)) := by
  have hh : (64000:ℝ) / (1/((r:ℝ)+1)) = ((64000*(r+1):ℕ):ℝ) := by
    push_cast
    rw [one_div,div_inv_eq_mul]
  have hh' : ⌈(64000:ℝ)/(1/((r:ℝ)+1))⌉₊ = 64000*(r+1) := by
    rw [hh,Nat.ceil_natCast]
  exact congrArg tower hh'

theorem power_abc {r : ℕ} (hr : 2 ≤ r) :
    ∀ a b c : ℕ, Primitive a b c → level r < c →
      c^r ≤ radical (a*b*c)^(r+1) := by
  intro a b c h hc
  let η : ℝ := 1/((r:ℝ)+1)
  have hη : 0 < η := by unfold η; positivity
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hη' : η < 1/2 := by
    unfold η
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have h3 : (1:ℝ) ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  have ht : 0 < ((level r):ℝ) := by unfold level;positivity
  have hl : (heightThreshold η : ℝ) ≤ Real.log c := calc
    _ ≤ (heightThreshold η : ℝ) * Real.log 3 := le_mul_of_one_le_right (by positivity) h3
    _ = Real.log ((level r):ℝ) := by
      unfold level η
      rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    _ ≤ _ := Real.log_le_log ht (Nat.cast_le.mpr hc.le)
  have hs := log_radical_bound η hη hη' a b c h.1 h.2.1 h.2.2.2.2 h.2.2.2.1 hl
  have hd : ((r:ℝ)+1)*(1-η) = r := by
    unfold η
    field_simp
    ring
  have hv : 0 < radical (a*b*c) := Nat.radical_pos _
  have hp : 0 < c := h.2.2.1
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Nat.radical_eq_prod_primeFactors,Nat.cast_add,Nat.cast_one]
  have hu := mul_le_mul_of_nonneg_left hs.le (by positivity : 0 ≤ (r:ℝ)+1)
  rw [← mul_assoc,hd] at hu
  exact hu

noncomputable def pairLimit (D k : ℕ) : ℕ :=
  let r := k*4
  max (D*level r + 1) (max (D^r * D^(r+1) * 4^(r+1)) (max D (2^k)))

lemma pair_at {D k m : ℕ} (hk : 0 < k) (hb : pairLimit D k ≤ m) :
    ∀ x y : ℕ, m ≤ x → x < y → y ≤ m+D →
      (loss x * loss y)^k ≤ m^(k+1) := by
  let r := k*4
  let L := level r
  have hL := power_abc (r:=r) (by unfold r;omega)
  let C := D^r * D^(r+1) * 4^(r+1)
  change max (D*L+1) (max C (max D (2^k))) ≤ m at hb
  simp only [max_le_iff] at hb
  have hm : D*L < m := hb.1
  have hC := hb.2.1
  have hD := hb.2.2.1
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hm
  intro x y hmx hxy hy
  let d := y-x
  have hd : 0 < d := by unfold d;omega
  have hd' : d ≤ D := by unfold d;omega
  have hx : 0 < x := hm0.trans_le hmx
  let g := x.gcd d
  obtain ⟨a,b,c,hp,_,_,hc,hr⟩ := primitive_of_add hx hd
    (show x+d=y by unfold d;omega) (show g = _ from rfl)
  have hg : g ≤ D := (Nat.le_of_dvd hd (Nat.gcd_dvd_right x d)).trans hd'
  have hmc : m ≤ D*c := (show m ≤ y by omega).trans (hc.le.trans (Nat.mul_le_mul_right _ hg))
  have hcL : L < c := by
    by_contra! hn
    exact hm.not_ge (hmc.trans (Nat.mul_le_mul_left _ hn))
  let R := radical x * radical y
  let T := loss x * loss y
  have hR : radical (a*b*c) ≤ D * R := calc
    _ ≤ radical (x*d*y) := hr
    _ ≤ radical (x*d) * radical y := rad_mul _ _
    _ ≤ radical x * D * radical y := Nat.mul_le_mul_right _
      ((rad_mul x d).trans (Nat.mul_le_mul_left _ ((Nat.radical_le_self_iff.mpr hd.ne').trans hd')))
    _ = _ := by unfold R;ring
  have hT : R*T ≤ 4*m^2 := calc
    _ = loss x * radical x * (loss y * radical y) := by unfold R T;ring
    _ = x*y := by rw [loss_eq,loss_eq]
    _ ≤ (2*m)*(2*m) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  have hTl : 1 ≤ T := Nat.mul_pos (loss_pos hx) (loss_pos (hx.trans hxy))
  have hmain : m^r * T^r ≤ m^r * (m^(k+1))^4 := calc
    _ ≤ (D*c)^r * T^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmc r)
    _ = D^r*c^r*T^r := by rw [mul_pow]
    _ ≤ D^r * (D*R)^(r+1) * T^(r+1) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ ((hL a b c hp hcL).trans (Nat.pow_le_pow_left hR _)))
        (Nat.pow_le_pow_right hTl (by omega))
    _ = D^r * D^(r+1) * (R*T)^(r+1) := by rw [mul_pow,mul_pow];ring
    _ ≤ D^r * D^(r+1) * (4*m^2)^(r+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT _)
    _ = C * m^(2*(r+1)) := by unfold C;rw [mul_pow,←pow_mul];ring
    _ ≤ m^2 * m^(2*(r+1)) := Nat.mul_le_mul_right _
      (hC.trans (Nat.le_self_pow (by decide : 2 ≠ 0) m))
    _ = m^r * (m^(k+1))^4 := by
      rw [←pow_add,←pow_mul,←pow_add,show 2+2*(r+1)=r+(k+1)*4 by unfold r;omega]
  have he := Nat.le_of_mul_le_mul_left hmain (by positivity)
  exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (by rw [←pow_mul];exact he)

lemma at_most_pair {D k m : ℕ} (hk : 0 < k) (hb : pairLimit D k ≤ m)
    (s : Finset ℕ) (hs : s.card ≤ 2) (hc : Cluster m D s) :
    (∏ x ∈ s, loss x)^k ≤ m^(k+1) := by
  have hp := pair_at hk hb
  simp only [pairLimit,max_le_iff] at hb
  have hd := hb.2.2.1
  have hm := hb.2.2.2
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  rcases (show s.card=0 ∨ s.card=1 ∨ s.card=2 by omega) with he|he|he
  · rw [card_eq_zero.mp he,prod_empty,one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · obtain ⟨x,rfl⟩ := card_eq_one.mp he
    have hx := hc x (by simp)
    rw [prod_singleton]
    calc
      _ ≤ (2*m)^k := Nat.pow_le_pow_left ((loss_le x).trans (by omega)) _
      _ = 2^k*m^k := by rw [mul_pow]
      _ ≤ m*m^k := Nat.mul_le_mul_right _ hm
      _ = m^(k+1) := (pow_succ' m k).symm
  · obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he
    rw [prod_insert (by simpa using hxy),prod_singleton]
    have hx := hc x (by simp)
    have hy := hc y (by simp)
    rcases lt_or_gt_of_ne hxy with h|h
    · exact hp x y hx.1 h hy.2
    rw [mul_comm]
    exact hp y x hy.1 h hx.2

noncomputable def tripleLimit (D : ℕ) : ℕ :=
  max (pairLimit (2*D^D) (3*(2*D))+D^D+1) (max D (2^(D*(3*(2*D)+1))))

lemma triple_at {m D : ℕ} (hm : tripleLimit D ≤ m) {s : Finset ℕ}
    (hs : s.card=3) (hc : Cluster m D s) :
    (∏ x ∈ s, loss x)^3 ≤ m^4 := by
  unfold tripleLimit at hm
  simp only [max_le_iff] at hm
  obtain ⟨d,M,t,hd,hd',hlo,hu,ht,ht',hprod⟩ := Fold.reduce (by omega) hm.2.1
    (by omega : 2 < s.card) hc
  have hq := at_most_pair (by omega : 0 < 3*(2*D))
    (by omega : pairLimit (2*D^D) (3*(2*D)) ≤ M) t (by omega) ht
  exact exponents hd hd' hu (by omega) hm.2.2 hprod hq

theorem two_small {D m B H : ℕ} (hm : tripleLimit D ≤ m)
    (hB : (4^B * H)^9 < m) : (weak m D B H).card ≤ 2 := by
  by_contra! he
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (show 3 ≤ (weak m D B H).card by omega)
  have ht : Cluster m D s := by
    intro x hx
    have hmx := mem_Ioc.mp (mem_filter.mp (hs hx)).1
    exact ⟨hmx.1.le,hmx.2⟩
  have hw := weak_ineq m D B H s hs
  rw [hc] at hw
  have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hB
  have hu : m^9 < m^9 := calc
    _ = (m^3)^3 := pow_mul _ 3 3
    _ ≤ ((∏ x ∈ s, loss x)^2 * (4^B*H)^3)^3 := Nat.pow_le_pow_left hw _
    _ = ((∏ x ∈ s, loss x)^3)^2 * (4^B*H)^9 := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]
    _ ≤ (m^4)^2 * (4^B*H)^9 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (triple_at hm hc ht) _)
    _ < (m^4)^2 * m := Nat.mul_lt_mul_of_pos_left hB (by positivity)
    _ = m^9 := by rw [←pow_mul,←pow_succ]
  exact hu.false

end E137Proof.Explicit
