import Statement137

/-!
# Folding a cluster of distinct integers

If x < y < z with gaps a,b, the polynomial T^a (T+a+b)^b
has a stationary point at -a. For the fold, use the values at each
translated root in the cluster. The two endpoints coalesce, the
stationary point gives an additional factor y, and interior values to
its right have distinct images. All polynomial computations use integers.
This is the elementary rational-points step of the Belyi construction.
-/

namespace E137Proof.Fold
open Finset

def difference (x z a b w : ℕ) : ℤ :=
  (x:ℤ)^a * (z:ℤ)^b - ((x:ℤ)-w)^a * ((z:ℤ)-w)^b

def imageAt (x z a b w : ℕ) : ℕ := (difference x z a b w).toNat

lemma taylor (x t : ℤ) (n : ℕ) :
    ∃ q : ℤ, (x+t)^n = x^n + t*(n:ℤ)*x^(n-1) + t^2*q := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨q,h⟩ := ih
    refine ⟨q*(x+t)+(n:ℤ)*x^(n-1),?_⟩
    have e : (n:ℤ)*x^(n-1)*x = (n:ℤ)*x^n := by
      cases n with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one,mul_assoc,←pow_succ]
    rw [pow_succ,h,Nat.succ_sub_one,Nat.cast_succ,pow_succ x]
    linear_combination t * e

lemma hit (x z a b w : ℕ) : w ∣ imageAt x z a b w := by
  have h₁ : (x:ℤ) ≡ (x:ℤ)-w [ZMOD (w:ℤ)] := by
    rw [Int.modEq_iff_dvd]; simpa using (dvd_neg.mpr (dvd_refl (w:ℤ)))
  have h₂ : (z:ℤ) ≡ (z:ℤ)-w [ZMOD (w:ℤ)] := by
    rw [Int.modEq_iff_dvd]; simpa using (dvd_neg.mpr (dvd_refl (w:ℤ)))
  have hd : (w:ℤ) ∣ difference x z a b w :=
    Int.modEq_iff_dvd.mp ((h₁.pow a).mul (h₂.pow b)).symm
  unfold imageAt
  by_cases h : 0 ≤ difference x z a b w
  · exact Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg h];exact hd)
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    exact dvd_zero _

lemma double_hit {x y z a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hxy : x+a=y) (hyz : y+b=z) : y^2 ∣ imageAt x z a b y := by
  have h : ((y:ℤ)^2) ∣ difference x z a b y := by
    obtain ⟨q₁,h₁⟩ := taylor (-(a:ℤ)) y a
    obtain ⟨q₂,h₂⟩ := taylor (b:ℤ) y b
    have hx : (x:ℤ) = - (a:ℤ) + y := by omega
    have hz : (z:ℤ) = (b:ℤ) + y := by omega
    have hax : (x:ℤ) - y = -(a:ℤ) := by omega
    have hbz : (z:ℤ) - y = (b:ℤ) := by omega
    have ea : (-(a:ℤ))^(a-1) * (-(a:ℤ)) = (-(a:ℤ))^a := by
      rw [←pow_succ,Nat.sub_add_cancel ha]
    have eb : (b:ℤ)^(b-1) * (b:ℤ) = (b:ℤ)^b := by
      rw [←pow_succ,Nat.sub_add_cancel hb]
    unfold difference
    rw [hax,hbz,hx,hz,h₁,h₂]
    refine ⟨q₁*((b:ℤ)^b+(y:ℤ)*b*(b:ℤ)^(b-1)+(y:ℤ)^2*q₂)
      + q₂*((-(a:ℤ))^a+(y:ℤ)*a*(-(a:ℤ))^(a-1))
      + (a:ℤ)*(-(a:ℤ))^(a-1)*b*(b:ℤ)^(b-1),?_⟩
    rw [←ea,←eb]
    ring
  unfold imageAt
  by_cases hn : 0 ≤ difference x z a b y
  · exact Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg hn,Nat.cast_pow];exact h)
  · rw [Int.toNat_eq_zero.mpr (by omega)]
    exact dvd_zero _

lemma fall_real {a b : ℕ} {p q r s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : (a:ℝ) ≤ p) (hq : q ≤ (b:ℝ)) (hr : p < r) (hs : 0 ≤ s)
    (he : p+q=r+s) : r^a * s^b < p^a * q^b := by
  have hp' : 0 < p := lt_of_lt_of_le (by exact_mod_cast ha) hp
  have hq' : 0 < q := by linarith
  have hr' : 0 < r := hp'.trans hr
  have he₁ : r/p < Real.exp (r/p-1) := by
    have hne : r/p-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt ((one_lt_div hp').mpr hr))
    simpa using Real.add_one_lt_exp hne
  have he₂ : s/q ≤ Real.exp (s/q-1) := by simpa using Real.add_one_le_exp (s/q-1)
  have e₁ : a*(r/p-1) ≤ r-p := by
    rw [show r/p-1=(r-p)/p by rw [sub_div,div_self hp'.ne'],←mul_div_assoc,div_le_iff₀ hp',mul_comm _ p]
    exact mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hr.le)
  have e₂ : b*(s/q-1) ≤ s-q := by
    rw [show s/q-1=(s-q)/q by rw [sub_div,div_self hq'.ne'],←mul_div_assoc,div_le_iff₀ hq',mul_comm _ q]
    exact mul_le_mul_of_nonpos_right hq (by linarith only [hr,he])
  have hl : (r/p)^a*(s/q)^b < 1 := calc
    _ ≤ (r/p)^a*(Real.exp (s/q-1))^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he₂ b) (by positivity)
    _ < (Real.exp (r/p-1))^a*(Real.exp (s/q-1))^b :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ he₁ (by positivity) ha.ne') (by positivity)
    _ = Real.exp (a*(r/p-1)+b*(s/q-1)) := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [e₁,e₂,he])
  rwa [div_pow,div_pow,div_mul_div_comm,div_lt_one (by positivity)] at hl

lemma fall {x z a b u v : ℕ} (ha : 0 < a) (hb : 0 < b) (hz : x+a+b=z)
    (hu : x+a ≤ u) (huv : u < v) (hv : v ≤ z) :
    (v-x)^a * (z-v)^b < (u-x)^a * (z-u)^b := by
  have h : (((v-x:ℕ):ℝ))^a * ((z-v:ℕ):ℝ)^b < ((u-x:ℕ):ℝ)^a * ((z-u:ℕ):ℝ)^b := by
    apply fall_real ha hb
    · exact_mod_cast (show a ≤ u-x by omega)
    · exact_mod_cast (show z-u ≤ b by omega)
    · exact_mod_cast (show u-x < v-x by omega)
    · positivity
    · exact_mod_cast (show (u-x)+(z-u)=(v-x)+(z-v) by omega)
  exact_mod_cast h

end E137Proof.Fold
