import Uniform

/-!
# A cubic family in four shifts

The identity 1 + (2t+1)(t+2)^2 = (t+1)^2(2t+5) links four rows in the
interval. The first two and last two form disjoint pairs as t varies,
with overlaps allowed between the two families. The only estimate needed
from outside the elementary argument is the proposition Input below.
-/

namespace E137Proof.Cubic
open Finset Filter UniqueFactorizationMonoid E137Proof.Elementary

def B (t : ℕ) := (2*t+1)*(t+2)^2
def C (t : ℕ) := (t+1)^2*(2*t+5)

theorem identity (t : ℕ) : 1+B t=C t := by unfold B C; ring

def Input : Prop := ∀ᶠ t : ℕ in atTop, C t ^ 29 ≤ radical (B t * C t) ^ 30

noncomputable def pair (t j : ℕ) := radical (2*t+j)*radical (2*t+j+1)
noncomputable def four (t : ℕ) := pair t 1 * pair t 4

lemma rad_bound (t : ℕ) : radical (B t * C t) ≤ four t := by
  have h₁ : radical ((t+1)^2) ≤ radical (2*t+2) :=
    (rad_pow _ _).trans (rad_mono ⟨2,by ring⟩ (by positivity))
  have h₂ : radical ((t+2)^2) ≤ radical (2*t+4) :=
    (rad_pow _ _).trans (rad_mono ⟨2,by ring⟩ (by positivity))
  calc
    _ ≤ radical (B t) * radical (C t) := rad_mul _ _
    _ ≤ (radical (2*t+1)*radical (2*t+4)) *
        (radical (2*t+2)*radical (2*t+5)) :=
      Nat.mul_le_mul ((rad_mul _ _).trans (Nat.mul_le_mul_left _ h₂))
        ((rad_mul _ _).trans (Nat.mul_le_mul_right _ h₁))
    _ = four t := by unfold four pair; rw [mul_mul_mul_comm]

def centers (m n : ℕ) := Ico ((m+1)/2) ((m+n-3)/2)

lemma product_pair (m n j : ℕ) (hj : 1 ≤ j ∧ j ≤ 4) :
    (∏ t ∈ centers m n, pair t j) ≤ P m n := by
  let a := fun t : ℕ => 2*t+j
  let b := fun t : ℕ => 2*t+j+1
  let s := centers m n
  have ia : Function.Injective a := by intro x y h; unfold a at h; omega
  have ib : Function.Injective b := by intro x y h; unfold b at h; omega
  have dis : Disjoint (s.image a) (s.image b) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i',_,e⟩ := mem_image.mp hx'
    unfold a b at e
    omega
  have sub : s.image a ∪ s.image b ⊆ Ioc m (m+n) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨l,u⟩ := mem_Ico.mp ht
      exact mem_Ioc.mpr ⟨by unfold a; omega,by unfold a; omega⟩
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      obtain ⟨l,u⟩ := mem_Ico.mp ht
      exact mem_Ioc.mpr ⟨by unfold b; omega,by unfold b; omega⟩
  have h := prod_le_prod_of_subset_of_one_le' (f:=fun x : ℕ => radical x) sub
    (fun x _ _ => Nat.radical_pos x)
  rw [prod_union dis,prod_image ia.injOn,prod_image ib.injOn,←prod_mul_distrib] at h
  exact h

lemma product_four (m n : ℕ) : (∏ t ∈ centers m n, four t) ≤ (P m n)^2 := by
  unfold four
  rw [prod_mul_distrib,sq]
  exact Nat.mul_le_mul (product_pair m n 1 (by decide)) (product_pair m n 4 (by decide))

lemma lower (hi : Input) : ∀ᶠ m : ℕ in atTop, ∀ n ≥ 5,
    m^(87*(n-5)) ≤ (2^58)^n * (P m n)^120 := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp hi
  filter_upwards [eventually_ge_atTop (2*L+1)] with m hm
  intro n hn
  let s := centers m n
  have h1 : n-5 ≤ s.card*2 := by unfold s centers; rw [Nat.card_Ico]; omega
  have h2 : s.card*2 ≤ n := by unfold s centers; rw [Nat.card_Ico]; omega
  have each : ∀ t ∈ s, m^87 ≤ 2^58*(four t)^30 := by
    intro t ht
    obtain ⟨l,u⟩ := mem_Ico.mp ht
    have hbase : m^3 ≤ 4*C t := calc
      _ ≤ (2*t+2)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 4*((t+1)^2*(2*t+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    calc
      _ = (m^3)^29 := by rw [←pow_mul]
      _ ≤ (4*C t)^29 := Nat.pow_le_pow_left hbase _
      _ = 2^58*(C t)^29 := by rw [mul_pow]; rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ((hL t (by omega)).trans (Nat.pow_le_pow_left (rad_bound t) _))
  have all : (m^87)^s.card ≤ (2^58)^s.card * ((P m n)^2)^30 := calc
    _ = ∏ _ ∈ s, m^87 := by rw [prod_const]
    _ ≤ ∏ t ∈ s, 2^58*(four t)^30 := prod_le_prod' each
    _ = (2^58)^s.card * (∏ t ∈ s, four t)^30 := by rw [prod_mul_distrib,prod_const,prod_pow]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (product_four m n) _)
  calc
    _ ≤ ((m^87)^s.card)^2 := by
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ ((2^58)^s.card * ((P m n)^2)^30)^2 := Nat.pow_le_pow_left all _
    _ = (2^58)^(s.card*2) * (P m n)^120 := by
      rw [mul_pow,←pow_mul (2^58:ℕ),←pow_mul (P m n),←pow_mul (P m n)]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h2)

lemma upper_ten {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hs : n^5 ≤ m^2) :
    (P m n)^10 ≤ (2^30)^n * m^(7*n+5*(witnessRows m n).card) := by
  let W := (witnessRows m n).card
  have hW : W ≤ n := by
    have hsub : witnessRows m n ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp hx).1
    exact (card_le_card hsub).trans_eq (by simp)
  have hbase : (32*m*n)^5 ≤ 2^25*m^7 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left ((32*m)^5) hs).trans_eq (by ring)
  calc
    _ = ((P m n)^2)^5 := by rw [←pow_mul]
    _ ≤ ((32*m*n)^n * (2*m)^W)^5 := Nat.pow_le_pow_left (upper_two hn hnm) _
    _ = ((32*m*n)^5)^n * ((2^5)^W * (m^5)^W) := by
      rw [mul_pow,←pow_mul,←pow_mul (2*m),mul_comm n 5,mul_comm W 5,pow_mul,
        pow_mul (2*m),mul_pow (2:ℕ) m,mul_pow (2^5:ℕ)]
    _ ≤ (2^25*m^7)^n * ((2^5)^n * (m^5)^W) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hW))
    _ = _ := by
      rw [mul_pow,mul_mul_mul_comm,←mul_pow,←pow_mul (m:ℕ),←pow_mul (m:ℕ),←pow_add,←pow_add m]

theorem high (hi : Input) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → n^5 ≤ m^2 →
    n ≤ 60*(witnessRows m n).card := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (lower hi)
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 435,eventually_ge_atTop (2^58*(2^30)^12)]
    with n hn hn' hn''
  intro m hmn hs
  let W := (witnessRows m n).card
  have h : m^(87*(n-5)) ≤ m^(85*n+60*W) := calc
    _ ≤ (2^58)^n * (P m n)^120 := hL m (by omega) n (by omega)
    _ = (2^58)^n * ((P m n)^10)^12 := by rw [←pow_mul (P m n)]
    _ ≤ (2^58)^n * ((2^30)^n * m^(7*n+5*W))^12 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (upper_ten (by omega) hmn hs) _)
    _ = (2^58*(2^30)^12)^n * m^((7*n+5*W)*12) := by
      rw [mul_pow,←pow_mul (2^30:ℕ),mul_comm n 12,pow_mul (2^30:ℕ),←pow_mul m,
        ←mul_assoc,←mul_pow]
    _ ≤ m^n * m^((7*n+5*W)*12) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hn''.trans hmn) _)
    _ = _ := by rw [←pow_add,show n+(7*n+5*W)*12=85*n+60*W by ring]
  have := (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp h
  change n ≤ 60*W
  omega

end E137Proof.Cubic

#print axioms E137Proof.Cubic.product_four
#print axioms E137Proof.Cubic.high
