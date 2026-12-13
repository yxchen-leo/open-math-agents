import Seven

/-!
# Multiplicative defect and the two-point estimate

For n positive, loss n is n divided by its radical. It is
supermultiplicative. Integer abc bounds the product of two losses in
any interval of bounded length. The parameter r clears real exponents.
-/

namespace E137Proof.Fold
open UniqueFactorizationMonoid Filter Finset E137Proof.Elementary

noncomputable def loss (n : ℕ) : ℕ := n / radical n

lemma loss_eq (n : ℕ) : loss n * radical n = n :=
  Nat.div_mul_cancel radical_dvd_self

lemma loss_le (n : ℕ) : loss n ≤ n :=
  Nat.div_le_self _ _

lemma loss_pos {n : ℕ} (h : 0 < n) : 0 < loss n := by
  have := loss_eq n
  by_contra! hu
  rw [Nat.eq_zero_of_le_zero hu,zero_mul] at this
  omega

lemma loss_mul (x y : ℕ) : loss x * loss y ≤ loss (x*y) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.radical_pos (x*y))
  calc
    _ ≤ loss x * loss y * (radical x * radical y) := Nat.mul_le_mul_left _ (rad_mul x y)
    _ = loss x * radical x * (loss y * radical y) := by ring
    _ = _ := by rw [loss_eq,loss_eq,loss_eq]

lemma loss_mono {x y : ℕ} (hd : x ∣ y) (hy : 0 < y) : loss x ≤ loss y := by
  obtain ⟨t,rfl⟩ := hd
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h => by simp [h] at hy)
  exact (Nat.le_mul_of_pos_right (loss x) (loss_pos ht)).trans (loss_mul x t)

lemma loss_pow (x : ℕ) {a : ℕ} (ha : 0 < a) : x^(a-1) * loss x ≤ loss (x^a) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.radical_pos (x^a))
  calc
    _ ≤ x^(a-1) * loss x * radical x := Nat.mul_le_mul_left _ (rad_pow x a)
    _ = _ := by rw [mul_assoc,loss_eq,loss_eq,←pow_succ,Nat.sub_add_cancel ha]

lemma abc_power (habc : FiniteABC) {r : ℕ} (hr : 0 < r) :
    ∃ L : ℕ, ∀ a b c : ℕ, Primitive a b c → L < c →
      c^r ≤ radical (a*b*c)^(r+1) := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  obtain ⟨L,hL⟩ := ((habc (1/r) (by positivity)).image
    (fun q : ℕ × ℕ × ℕ => q.2.2)).bddAbove
  refine ⟨L,?_⟩
  intro a b c hp hc
  have h : (c:ℝ) ≤ ((radical (a*b*c) : ℕ) : ℝ)^(1+1/r:ℝ) := by
    by_contra! hu
    rw [Nat.radical_eq_prod_primeFactors] at hu
    exact hc.not_ge (hL ⟨(a,b,c), ⟨hp.1,hp.2.1,hp.2.2.1,
      hp.pairwise,hp.2.2.2.2,hu⟩,rfl⟩)
  have hb := pow_le_pow_left₀ (by positivity) h r
  rw [←Real.rpow_mul_natCast (by positivity),
    show (1+1/r:ℝ)*(r:ℝ) = ((r+1:ℕ):ℝ) by push_cast;field_simp,
    Real.rpow_natCast] at hb
  exact_mod_cast hb

def Cluster (m D : ℕ) (s : Finset ℕ) := ∀ x ∈ s, m ≤ x ∧ x ≤ m+D

def Bound (h : ℕ) : Prop :=
  ∀ (D k : ℕ), 0 < k → ∀ᶠ m : ℕ in atTop, ∀ s : Finset ℕ,
    s.card ≤ h → Cluster m D s → (∏ x ∈ s, loss x)^k ≤ m^(k+1)

lemma pair_le (habc : FiniteABC) (D k : ℕ) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∀ x y : ℕ, m ≤ x → x < y → y ≤ m+D →
      (loss x * loss y)^k ≤ m^(k+1) := by
  let r := k*4
  obtain ⟨L,hL⟩ := abc_power habc (show 0 < r by unfold r;omega)
  let C := D^r * D^(r+1) * 4^(r+1)
  filter_upwards [eventually_gt_atTop (D*L),eventually_ge_atTop C,
    eventually_ge_atTop D] with m hm hC hD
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

theorem start (habc : FiniteABC) : Bound 2 := by
  intro D k hk
  filter_upwards [pair_le habc D k hk,eventually_ge_atTop D,eventually_ge_atTop (2^k)]
    with m hp hd hm
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  intro s hs hc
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

end E137Proof.Fold
