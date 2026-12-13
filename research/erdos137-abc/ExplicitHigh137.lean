import High

/-!
# A numerical high-range bound under a single power inequality

Only the last application in Effective137 needs the effective ABC theorem.
All constants and exponents in this file are natural numbers.
-/

namespace E137Proof.Explicit
open Finset UniqueFactorizationMonoid E137Proof.Elementary

def Control (L : ℕ) : Prop := ∀ a b c : ℕ, Primitive a b c → L ≤ c →
    c^64 ≤ radical (a*b*c)^72

open E137Proof.Elementary.Sextic in
lemma sextic_at {L x : ℕ} (hL : Control L) (hx : L ≤ 2*x) (h0 : 2^2048 ≤ x) :
    x^383 ≤ (Z x)^72 := by
  let K : ℕ := 34560^64 * 432^72
  have hK : K ≤ x := le_trans (by decide +kernel : 34560^64 * 432^72 ≤ 2^2048) h0
  have hgx : 69120 ≤ x := le_trans (by decide +kernel : 69120 ≤ 2^2048) h0
  have hx0 : 0 < x := by omega
  obtain ⟨a,b,c,hp,_,_,hc,hr⟩ := primitive_of_add (by unfold A; positivity)
    (by unfold B; positivity) (identity x 1) (show G x 1 = _ from rfl)
  have hg : G x 1 ≤ 34560 := Nat.le_of_dvd (by decide) (gcd_bound (Nat.coprime_one_right x))
  have hxc : x^6 ≤ 34560*c :=
    (c_lower x 1).trans (hc.le.trans (Nat.mul_le_mul_right _ hg))
  have hcL : L ≤ c := by
    have : 34560*L ≤ 34560*c := calc
      _ ≤ 34560*(2*x) := Nat.mul_le_mul_left _ hx
      _ = 69120*x := by ring
      _ ≤ x*x := Nat.mul_le_mul_right _ hgx
      _ ≤ x^6 := by rw [←sq];exact Nat.pow_le_pow_right hx0 (by decide)
      _ ≤ _ := hxc
    omega
  have hr' : radical (a*b*c) ≤ 432 * Z x := by
    exact hr.trans (by simpa only [Z,mul_one] using rad_bound (x:=x) (d:=1) (by decide))
  apply Nat.le_of_mul_le_mul_left _ hx0
  calc
    _ = x^384 := (pow_succ' x 383).symm
    _ = (x^6)^64 := by rw [←pow_mul]
    _ ≤ (34560*c)^64 := Nat.pow_le_pow_left hxc _
    _ = 34560^64 * c^64 := by rw [mul_pow]
    _ ≤ 34560^64 * (432 * Z x)^72 :=
      Nat.mul_le_mul_left _ ((hL a b c hp hcL).trans (Nat.pow_le_pow_left hr' _))
    _ = K * (Z x)^72 := by unfold K; rw [mul_pow,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hK

lemma combined_at {L m n : ℕ} (hL : Control L) (hm : L ≤ 2*m) (h0 : 2^2048 ≤ m)
    (hn : 10 ≤ n) : m^(383*(n-10)) ≤ (P m n)^504 := by
  calc
    _ = ∏ _x ∈ Ioc m (m+(n-10)), m^383 := by
      rw [prod_const,Nat.card_Ioc,Nat.add_sub_cancel_left,pow_mul]
    _ ≤ ∏ x ∈ Ioc m (m+(n-10)), (Sextic.Z x)^72 := by
      apply prod_le_prod'
      intro x hx
      have h := (mem_Ioc.mp hx).1.le
      exact (Nat.pow_le_pow_left h _).trans (sextic_at hL (hm.trans (Nat.mul_le_mul_left 2 h)) (h0.trans h))
    _ ≤ ((P m n)^7)^72 := by rw [prod_pow]; exact Nat.pow_le_pow_left (seven_product hn) _
    _ = _ := by rw [←pow_mul]

lemma upper_quarter_at {m n : ℕ} (hn : 0 < n) (hnm : n ≤ m) (hs : n^2 ≤ 8*m) :
    (P m n)^4 ≤ 32768^n * m^(3*n+2*(witnessRows m n).card) := by
  let W := (witnessRows m n).card
  have hW : W ≤ n := by
    have hsub : witnessRows m n ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp hx).1
    exact (card_le_card hsub).trans_eq (by simp)
  have hbase : (32*m*n)^2 ≤ 8192*m^3 := by
    rw [mul_pow]
    exact (Nat.mul_le_mul_left ((32*m)^2) hs).trans_eq (by ring)
  calc
    _ = ((P m n)^2)^2 := by rw [←pow_mul]
    _ ≤ ((32*m*n)^n * (2*m)^W)^2 := Nat.pow_le_pow_left (upper_two hn hnm) _
    _ = ((32*m*n)^2)^n * (4^W * (m^2)^W) := by
      rw [mul_pow,←pow_mul,←pow_mul (2*m),mul_comm n 2,mul_comm W 2,pow_mul,
        pow_mul (2*m),mul_pow (2:ℕ) m,mul_pow (2^2:ℕ)]
      rfl
    _ ≤ (8192*m^3)^n * (4^n * (m^2)^W) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) hW))
    _ = _ := by
      rw [mul_pow,mul_mul_mul_comm,←mul_pow,←pow_mul,←pow_mul,←pow_add]
      rfl

theorem rows_quarter_at {L m n : ℕ} (hL : Control L) (hl : L ≤ 2*m) (hm0 : 2^2048 ≤ m)
    (hn : 61280 ≤ n) (h : n^2 < 4*(m+n)) : n ≤ 64 * (witnessRows m n).card := by
  have hd : 8*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hnm : n ≤ m := by omega
  have hm : 1 < m := by omega
  have hs : n^2 ≤ 8*m := by omega
  have hbig : 32768^126 ≤ m :=
    le_trans (by decide +kernel : 32768^126 ≤ 2^2048) hm0
  have hlo := combined_at hL hl hm0 (by omega : 10 ≤ n)
  let W := (witnessRows m n).card
  have hle : m^(383*(n-10)) ≤ m^(379*n+252*W) := calc
    _ ≤ (P m n)^504 := hlo
    _ = ((P m n)^4)^126 := by rw [←pow_mul]
    _ ≤ (32768^n * m^(3*n+2*W))^126 :=
      Nat.pow_le_pow_left (upper_quarter_at (by omega) hnm hs) _
    _ = (32768^126)^n * m^((3*n+2*W)*126) := by
      rw [mul_pow,←pow_mul,←pow_mul, mul_comm n 126,pow_mul (32768:ℕ)]
    _ ≤ m^n * m^((3*n+2*W)*126) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbig _)
    _ = _ := by rw [←pow_add,show n+(3*n+2*W)*126=379*n+252*W by ring]
  have hcount := (Nat.pow_le_pow_iff_right hm).mp hle
  change n ≤ 64 * W
  omega

theorem rows_at {L m n : ℕ} (hL : Control L) (hl : L ≤ n) (hn0 : 2^2048 ≤ n)
    (h : n^2 < m+n) : n ≤ 64 * (witnessRows m n).card := by
  have hn : 61280 ≤ n := le_trans (by decide +kernel : 61280 ≤ 2^2048) hn0
  have hd : 2*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hm : n ≤ m := by omega
  exact rows_quarter_at hL (by omega) (hn0.trans hm) hn (by omega)

end E137Proof.Explicit
