import SixRatio137
import Loss137
import Uniform
import OAI.NumberTheory.ABC.Main

/-!
# A five-shift proof

The quartic identity x(x+4)³ + 16(x+3) = (x+2)³(x+6) has five different
linear factors and a gcd dividing 48. We use only the primitive triple
estimate, the binomial bound for the low range and the small-prime count.
The root proofs do not use the sextic inequality or a prime number theorem.
-/

namespace E137Proof.Quartic
open Filter Finset UniqueFactorizationMonoid E137Proof.Elementary

def A (x : ℕ) := x * (x+4)^3
def B (x : ℕ) := 16*(x+3)
def C (x : ℕ) := (x+2)^3 * (x+6)
def G (x : ℕ) := Nat.gcd (A x) (B x)

lemma identity (x : ℕ) : A x + B x = C x := by
  unfold A B C
  ring

lemma gcd_bound (x : ℕ) : G x ∣ 48 := by
  have hA : G x ∣ A x := Nat.gcd_dvd_left _ _
  have hB : G x ∣ B x := Nat.gcd_dvd_right _ _
  let q := x^3+9*x^2+21*x+1
  have he : 48 + 16*A x = B x * q := by
    unfold A B q
    ring
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hA 16)).mpr
  rw [he]
  exact dvd_mul_of_dvd_left hB q

noncomputable def Z (x : ℕ) :=
  radical x * radical (x+4) * radical (x+3) * radical (x+2) * radical (x+6)

lemma rad_bound (x : ℕ) : radical (A x * B x * C x) ≤ 16 * Z x := by
  have ha : radical (A x) ≤ radical x * radical (x+4) :=
    (rad_mul _ _).trans (Nat.mul_le_mul_left _ (rad_pow _ _))
  have hb : radical (B x) ≤ 16 * radical (x+3) :=
    (rad_mul _ _).trans (Nat.mul_le_mul_right _ (Nat.radical_le_self_iff.mpr (by decide)))
  have hc : radical (C x) ≤ radical (x+2) * radical (x+6) :=
    (rad_mul _ _).trans (Nat.mul_le_mul_right _ (rad_pow _ _))
  refine (rad_mul _ _).trans ((Nat.mul_le_mul ((rad_mul _ _).trans
    (Nat.mul_le_mul ha hb)) hc).trans ?_)
  exact le_of_eq (by unfold Z; ring)

lemma lower (habc : FiniteABC) : ∀ᶠ x : ℕ in atTop, x^155 ≤ (Z x)^40 := by
  obtain ⟨L,hL⟩ := Fold.abc_power habc (show 0 < 39 by decide)
  let K : ℕ := 48^39 * 16^40
  filter_upwards [eventually_gt_atTop (48*L),eventually_ge_atTop K] with x hx hK
  have hx0 : 0 < x := (Nat.zero_le _).trans_lt hx
  obtain ⟨a,b,c,hp,_,_,hc,hr⟩ := primitive_of_add (by unfold A; positivity)
    (by unfold B; positivity) (identity x) (show G x = _ from rfl)
  have hg : G x ≤ 48 := Nat.le_of_dvd (by decide) (gcd_bound x)
  have hxc : x^4 ≤ 48*c := calc
    _ = x^3*x := by ring
    _ ≤ C x := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
    _ ≤ 48*c := hc.le.trans (Nat.mul_le_mul_right _ hg)
  have hcL : L < c := by
    have : 48*L < 48*c :=
      (hx.trans_le (Nat.le_self_pow (by decide : 4 ≠ 0) x)).trans_le hxc
    omega
  have hr' := hr.trans (rad_bound x)
  have hbig : x^156 ≤ K * (Z x)^40 := calc
    _ = (x^4)^39 := by rw [←pow_mul]
    _ ≤ (48*c)^39 := Nat.pow_le_pow_left hxc _
    _ = 48^39 * c^39 := by rw [mul_pow]
    _ ≤ 48^39 * (16 * Z x)^40 :=
      Nat.mul_le_mul_left _ ((hL a b c hp hcL).trans (Nat.pow_le_pow_left hr' _))
    _ = K * (Z x)^40 := by unfold K; rw [mul_pow,mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ hx0
  rw [←pow_succ',show 155+1=156 by decide]
  exact hbig.trans (Nat.mul_le_mul_right _ hK)

lemma shifted_six {j n : ℕ} (m : ℕ) (hn : 6 ≤ n) (hj : j ≤ 6) :
    (∏ x ∈ Ioc m (m+(n-6)), radical (x+j)) ≤ P m n := by
  let f : ℕ → ℕ := fun x => x+j
  have hi : Function.Injective f := fun _ _ h => Nat.add_right_cancel h
  have hs : (Ioc m (m+(n-6))).image f ⊆ Ioc m (m+n) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    exact mem_Ioc.mpr ⟨by unfold f; omega,by unfold f; omega⟩
  have h := prod_le_prod_of_subset_of_one_le' (f:=fun x : ℕ => radical x) hs
    (fun x _ _ => Nat.radical_pos x)
  rwa [prod_image hi.injOn] at h

lemma five_product {m n : ℕ} (hn : 6 ≤ n) :
    (∏ x ∈ Ioc m (m+(n-6)), Z x) ≤ (P m n)^5 := by
  have h₀ := shifted_six m hn (show 0 ≤ 6 by decide)
  simp only [add_zero] at h₀
  simp only [Z,prod_mul_distrib]
  rw [show (P m n)^5 = P m n * P m n * P m n * P m n * P m n by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul h₀ (shifted_six m hn (by decide))) (shifted_six m hn (by decide)))
    (shifted_six m hn (by decide))) (shifted_six m hn (by decide))

lemma five_lower (habc : FiniteABC) : ∀ᶠ m : ℕ in atTop,
    ∀ n ≥ 6, m^(155*(n-6)) ≤ (P m n)^200 := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (lower habc)
  filter_upwards [eventually_ge_atTop L] with m hm
  intro n hn
  calc
    _ = ∏ _x ∈ Ioc m (m+(n-6)), m^155 := by
      rw [prod_const,Nat.card_Ioc,Nat.add_sub_cancel_left,pow_mul]
    _ ≤ ∏ x ∈ Ioc m (m+(n-6)), (Z x)^40 := by
      apply prod_le_prod'
      intro x hx
      have h := (mem_Ioc.mp hx).1
      exact (Nat.pow_le_pow_left h.le _).trans (hL x (hm.trans h.le))
    _ ≤ ((P m n)^5)^40 := by rw [prod_pow]; exact Nat.pow_le_pow_left (five_product hn) _
    _ = _ := by rw [←pow_mul]

lemma five_combine {m n : ℕ} (hn : 1064 ≤ n) (hm : 1 < m) (hnm : n ≤ m) (hs : n^2 ≤ 2*m)
    (hbig : 8192^50 ≤ m) (hl : m^(155*(n-6)) ≤ (P m n)^200) :
    n ≤ 32 * (witnessRows m n).card := by
  let W := (witnessRows m n).card
  have hle : m^(155*(n-6)) ≤ m^(151*n+100*W) := calc
    _ ≤ (P m n)^200 := hl
    _ = ((P m n)^4)^50 := by rw [←pow_mul]
    _ ≤ (8192^n * m^(3*n+2*W))^50 :=
      Nat.pow_le_pow_left (upper_four (by omega) hnm hs) _
    _ = (8192^50)^n * m^((3*n+2*W)*50) := by
      rw [mul_pow,←pow_mul,←pow_mul, mul_comm n 50,pow_mul (8192:ℕ)]
    _ ≤ m^n * m^((3*n+2*W)*50) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbig _)
    _ = _ := by rw [←pow_add,show n+(3*n+2*W)*50=151*n+100*W by ring]
  have hcount := (Nat.pow_le_pow_iff_right hm).mp hle
  change n ≤ 32 * W
  omega

theorem five_high (habc : FiniteABC) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    n^2 < m+n → n ≤ 32 * (witnessRows m n).card := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (five_lower habc)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 1064,
    eventually_ge_atTop (8192^50)] with n hn hn' hn''
  intro m hm
  have hs : 2*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hnm : n ≤ m := by omega
  exact five_combine hn' (by omega) hnm (by omega) (hn''.trans hnm)
    (hL m (hn.trans hnm) n (by omega))


theorem high_rows : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    n^2 < m+n → n ≤ 32 * (witnessRows m n).card :=
  five_high OAI.NumberTheory.ABC.abc

theorem many : Uniform := by
  filter_upwards [ratio_low,high_rows,eventually_ge_atTop 2] with n hlo hhi hn
  intro m hm k hk
  by_cases h : m+n ≤ n^2
  · exact hlo m hm h k hk
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hn (64*k)).trans hk)
  have hw := hhi m (lt_of_not_ge h)
  exact from_witness_rows (by omega)

theorem solution : Goal := fixed_of_uniform many

end E137Proof.Quartic

#print axioms E137Proof.Quartic.primorial_six
#print axioms E137Proof.Quartic.ratio_supply
#print axioms E137Proof.Quartic.ratio_low
#print axioms E137Proof.Quartic.high_rows
#print axioms E137Proof.Quartic.many
#print axioms E137Proof.Quartic.solution
