import Seven
import Rows

/-!
# At least n/5 distinct witness rows at every height above n²

We multiply the seven-term inequalities with all possible starting
points. Each one of the seven translated subproducts is at most P.
The upper bound for P has already charged every prime up to n.
-/

namespace E137Proof.Elementary
open UniqueFactorizationMonoid Finset Filter

lemma shifted {j n : ℕ} (m : ℕ) (hn : 10 ≤ n) (hj : j ≤ 10) :
    (∏ x ∈ Ioc m (m+(n-10)), radical (x+j)) ≤ P m n := by
  let f : ℕ → ℕ := fun x => x+j
  have hi : Function.Injective f := fun _ _ h => Nat.add_right_cancel h
  have hs : (Ioc m (m+(n-10))).image f ⊆ Ioc m (m+n) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    exact mem_Ioc.mpr ⟨by unfold f; omega,by unfold f; omega⟩
  have h := prod_le_prod_of_subset_of_one_le' (f:=fun x : ℕ => radical x) hs
    (fun x _ _ => Nat.radical_pos x)
  rwa [prod_image hi.injOn] at h

lemma seven_product {m n : ℕ} (hn : 10 ≤ n) :
    (∏ x ∈ Ioc m (m+(n-10)), Sextic.Z x) ≤ (P m n)^7 := by
  have h₀ := shifted m hn (show 0 ≤ 10 by decide)
  simp only [add_zero] at h₀
  simp only [Sextic.Z,prod_mul_distrib]
  rw [show (P m n)^7 = P m n * P m n * P m n * P m n * P m n * P m n * P m n by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul h₀ (shifted m hn (by decide))) (shifted m hn (by decide)))
    (shifted m hn (by decide))) (shifted m hn (by decide))) (shifted m hn (by decide)))
    (shifted m hn (by decide))

lemma seven_lower (habc : FiniteABC) : ∀ᶠ m : ℕ in atTop,
    ∀ n ≥ 10, m^(1430*(n-10)) ≤ (P m n)^1680 := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (Sextic.lower habc)
  filter_upwards [eventually_ge_atTop L] with m hm
  intro n hn
  calc
    _ = ∏ _x ∈ Ioc m (m+(n-10)), m^1430 := by
      rw [prod_const,Nat.card_Ioc,Nat.add_sub_cancel_left,pow_mul]
    _ ≤ ∏ x ∈ Ioc m (m+(n-10)), (Sextic.Z x)^240 := by
      apply prod_le_prod'
      intro x hx
      have h := (mem_Ioc.mp hx).1
      exact (Nat.pow_le_pow_left h.le _).trans (hL x (hm.trans h.le))
    _ ≤ ((P m n)^7)^240 := by rw [prod_pow]; exact Nat.pow_le_pow_left (seven_product hn) _
    _ = _ := by rw [←pow_mul]

lemma combine {m n : ℕ} (hn : 14300 ≤ n) (hm : 1 < m) (hnm : n ≤ m) (hs : n^2 ≤ 2*m)
    (hbig : 8192^420 ≤ m) (hl : m^(1430*(n-10)) ≤ (P m n)^1680) :
    n ≤ 5 * (witnessRows m n).card := by
  let W := (witnessRows m n).card
  have hle : m^(1430*(n-10)) ≤ m^(1261*n+840*W) := calc
    _ ≤ (P m n)^1680 := hl
    _ = ((P m n)^4)^420 := by rw [←pow_mul]
    _ ≤ (8192^n * m^(3*n+2*W))^420 :=
      Nat.pow_le_pow_left (upper_four (by omega) hnm hs) _
    _ = (8192^420)^n * m^((3*n+2*W)*420) := by
      rw [mul_pow,←pow_mul,←pow_mul, mul_comm n 420,pow_mul (8192:ℕ)]
    _ ≤ m^n * m^((3*n+2*W)*420) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbig _)
    _ = _ := by rw [←pow_add,show n+(3*n+2*W)*420=1261*n+840*W by ring]
  have hcount := (Nat.pow_le_pow_iff_right hm).mp hle
  change n ≤ 5 * W
  omega

theorem high (habc : FiniteABC) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    n^2 < m+n → n ≤ 5 * (witnessRows m n).card := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (seven_lower habc)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 14300,
    eventually_ge_atTop (8192^420)] with n hn hn' hn''
  intro m hm
  have hs : 2*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hnm : n ≤ m := by omega
  exact combine hn' (by omega) hnm (by omega) (hn''.trans hnm)
    (hL m (hn.trans hnm) n (by omega))

end E137Proof.Elementary
