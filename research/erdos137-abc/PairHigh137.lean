import Uniform

/-!
# Three consecutive terms at heights beyond the cube

The only input concerning radicals is a bound on (t+1)(t+2)(t+3).
-/

namespace E137Proof.Pairs
open Finset Filter UniqueFactorizationMonoid E137Proof.Elementary

def Input : Prop := ∀ᶠ t : ℕ in atTop,
    (t+2)^63 < radical ((t+1)*(t+2)*(t+3))^32

noncomputable def Z (x : ℕ) := radical x * radical (x+1) * radical (x+2)

lemma shifted_two {j n : ℕ} (m : ℕ) (hn : 2 ≤ n) (hj : j ≤ 2) :
    (∏ x ∈ Ioc m (m+(n-2)), radical (x+j)) ≤ P m n := by
  let f : ℕ → ℕ := fun x => x+j
  have hi : Function.Injective f := fun _ _ h => Nat.add_right_cancel h
  have hs : (Ioc m (m+(n-2))).image f ⊆ Ioc m (m+n) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
    exact mem_Ioc.mpr ⟨by unfold f; omega,by unfold f; omega⟩
  have h := prod_le_prod_of_subset_of_one_le' (f:=fun x : ℕ => radical x) hs
    (fun x _ _ => Nat.radical_pos x)
  rwa [prod_image hi.injOn] at h

lemma three_product {m n : ℕ} (hn : 2 ≤ n) :
    (∏ x ∈ Ioc m (m+(n-2)), Z x) ≤ (P m n)^3 := by
  have h₀ := shifted_two m hn (show 0 ≤ 2 by decide)
  simp only [add_zero] at h₀
  simp only [Z,prod_mul_distrib]
  rw [show (P m n)^3 = P m n * P m n * P m n by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul h₀ (shifted_two m hn (by decide)))
    (shifted_two m hn (by decide))

lemma lower (hi : Input) : ∀ᶠ m : ℕ in atTop, ∀ n ≥ 2,
    m^(63*(n-2)) ≤ (P m n)^96 := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hi
  filter_upwards [eventually_ge_atTop L] with m hm
  intro n hn
  calc
    _ = ∏ _x ∈ Ioc m (m+(n-2)), m^63 := by
      rw [prod_const,Nat.card_Ioc,Nat.add_sub_cancel_left,pow_mul]
    _ ≤ ∏ x ∈ Ioc m (m+(n-2)), (Z x)^32 := by
      apply prod_le_prod'
      intro x hx
      have h := (mem_Ioc.mp hx).1
      have hw := hL (x-1) (by omega)
      rw [show x-1+1=x by omega,show x-1+2=x+1 by omega,show x-1+3=x+2 by omega] at hw
      refine (Nat.pow_le_pow_left (by omega : m ≤ x+1) _).trans (hw.le.trans ?_)
      apply Nat.pow_le_pow_left
      exact (rad_mul _ _).trans (Nat.mul_le_mul_right _ (rad_mul _ _))
    _ ≤ ((P m n)^3)^32 := by rw [prod_pow]; exact Nat.pow_le_pow_left (three_product hn) _
    _ = _ := by rw [←pow_mul]

lemma upper_rows {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hs : n^13 ≤ m^4) :
    (P m n)^26 ≤ (2^78)^n * m^(17*n+13*(witnessRows m n).card) := by
  let W := (witnessRows m n).card
  have hW : W ≤ n := by
    have hsub : witnessRows m n ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp hx).1
    exact (card_le_card hsub).trans_eq (by simp)
  have hbase : (32*m*n)^13 ≤ 2^65*m^17 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left ((32*m)^13) hs).trans_eq (by ring)
  calc
    _ = ((P m n)^2)^13 := by rw [←pow_mul]
    _ ≤ ((32*m*n)^n * (2*m)^W)^13 := Nat.pow_le_pow_left (upper_two hn hnm) _
    _ = ((32*m*n)^13)^n * ((2^13)^W * (m^13)^W) := by
      rw [mul_pow,←pow_mul,←pow_mul (2*m),mul_comm n 13,mul_comm W 13,pow_mul,
        pow_mul (2*m),mul_pow (2:ℕ) m,mul_pow (2^13:ℕ)]
    _ ≤ (2^65*m^17)^n * ((2^13)^n * (m^13)^W) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hW))
    _ = _ := by
      rw [mul_pow,mul_mul_mul_comm,←mul_pow,←pow_mul (m:ℕ),←pow_mul (m:ℕ),←pow_add,←pow_add m]

theorem high (hi : Input) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → n^13 ≤ m^4 →
    n ≤ 312*(witnessRows m n).card := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (lower hi)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 3276,eventually_ge_atTop ((2^78)^96)]
    with n hn hn' hn''
  intro m hmn hs
  let W := (witnessRows m n).card
  have h : m^(1638*(n-2)) ≤ m^(1633*n+1248*W) := calc
    _ = (m^(63*(n-2)))^26 := by rw [←pow_mul]; congr 1; ring
    _ ≤ ((P m n)^96)^26 := Nat.pow_le_pow_left (hL m (by omega) n (by omega)) _
    _ = ((P m n)^26)^96 := by rw [←pow_mul,←pow_mul,mul_comm (96:ℕ)]
    _ ≤ ((2^78)^n * m^(17*n+13*W))^96 :=
      Nat.pow_le_pow_left (upper_rows (by omega) hmn hs) _
    _ = ((2^78)^96)^n * m^((17*n+13*W)*96) := by
      rw [mul_pow,←pow_mul (2^78:ℕ),mul_comm n 96,pow_mul,←pow_mul m]
    _ ≤ m^n * m^((17*n+13*W)*96) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hn''.trans hmn) _)
    _ = _ := by rw [←pow_add,show n+(17*n+13*W)*96=1633*n+1248*W by ring]
  have := (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp h
  change n ≤ 312*W
  omega

end E137Proof.Pairs

#print axioms E137Proof.Pairs.three_product
#print axioms E137Proof.Pairs.high
