import Fold137
import Loss137

/-!
# Bounding the image and comparing products of losses

Fold a finite set of diameter D with endpoints x,z at its second
smallest element y. Deleting x before taking the image avoids
counting the common image of x,z twice.
-/

namespace E137Proof.Fold
open Finset Filter

lemma diff_factor {x z w : ℕ} (a b : ℕ) (hx : x ≤ w) (hz : w ≤ z) :
    difference x z a b w =
      ((x^a*z^b:ℕ):ℤ) - (-1:ℤ)^a * ((((w-x)^a*(z-w)^b:ℕ)):ℤ) := by
  have h : (x:ℤ)-w = -1*((w-x:ℕ):ℤ) := by omega
  unfold difference
  rw [h,mul_pow]
  push_cast [Nat.cast_sub hz]
  ring

lemma diff_abs {D x z w a b : ℕ} (hx : x ≤ w) (hw : w ≤ z) (hz : z ≤ x+D)
    (hd : a+b ≤ D) (hd' : 0 < D) :
    |difference x z a b w - ((x^a*z^b:ℕ):ℤ)| ≤ ((D^D:ℕ):ℤ) := by
  rw [diff_factor a b hx hw,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_pow]
  simp only [abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
  exact_mod_cast (show (w-x)^a*(z-w)^b ≤ D^D from
    (Nat.mul_le_mul (Nat.pow_le_pow_left (show w-x ≤ D by omega) a)
      (Nat.pow_le_pow_left (show z-w ≤ D by omega) b)).trans
      (by rw [←pow_add];exact Nat.pow_le_pow_right hd' hd))

lemma end_image {x a b : ℕ} (z : ℕ) (hb : 0 < b) :
    imageAt x z a b z = x^a*z^b := by
  unfold imageAt difference
  rw [sub_self,zero_pow hb.ne',mul_zero,sub_zero]
  rw [←Nat.cast_pow,←Nat.cast_pow,←Nat.cast_mul,Int.toNat_natCast]

lemma inj_diff {x z a b u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hz : x+a+b=z) (hu : x+a ≤ u) (huv : u < v) (hv : v ≤ z) :
    difference x z a b u ≠ difference x z a b v := by
  have hl := fall ha hb hz hu huv hv
  rw [diff_factor a b (by omega) (by omega),diff_factor a b (by omega) hv]
  intro he
  have hh := mul_left_cancel₀ (pow_ne_zero a (by decide : (-1:ℤ) ≠ 0)) (sub_right_inj.mp he)
  exact hl.ne' (by exact_mod_cast hh)

lemma loss_ends {m x z a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : m ≤ x) (hz : m ≤ z) :
    m^(a+b-2) * (loss x * loss z) ≤ loss (imageAt x z a b z) := by
  rw [end_image _ hb,show a+b-2=a-1+(b-1) by omega,pow_add]
  calc
    _ ≤ x^(a-1)*z^(b-1) * (loss x * loss z) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hz _))
    _ = x^(a-1)*loss x * (z^(b-1)*loss z) := by ring
    _ ≤ loss (x^a)*loss (z^b) := Nat.mul_le_mul (loss_pow x ha) (loss_pow z hb)
    _ ≤ loss _ := loss_mul _ _

lemma step_product {m x y z a b : ℕ} {s : Finset ℕ}
    (ha : 0 < a) (hb : 0 < b) (hxy : x+a=y) (hyz : y+b=z)
    (hx : m ≤ x)
    (hys : y ∈ s) (hzs : z ∈ s)
    (hpos : ∀ w ∈ s, 0 < imageAt x z a b w) :
    m^(a+b-1) * (loss x * ∏ w ∈ s, loss w) ≤ ∏ w ∈ s, loss (imageAt x z a b w) := by
  let f := imageAt x z a b
  let t := (s.erase z).erase y
  have hy' : y ∈ s.erase z := mem_erase.mpr ⟨by omega,hys⟩
  have ht : ∀ v : ℕ → ℕ, (∏ w ∈ s, v w) = v z * (v y * ∏ w ∈ t, v w) := by
    intro v
    rw [←mul_prod_erase _ _ hzs,←mul_prod_erase _ _ hy']
  have he : m^(a+b-2) * (loss x * loss z) ≤ loss (f z) :=
    loss_ends ha hb hx (by omega)
  have hy : m * loss y ≤ loss (f y) := calc
    _ ≤ y^(2-1)*loss y := Nat.mul_le_mul_right _ (by simpa using (show m ≤ y by omega))
    _ ≤ loss (y^2) := loss_pow y (by decide)
    _ ≤ loss (f y) := loss_mono (double_hit ha hb hxy hyz) (hpos _ hys)
  have hrest : (∏ w ∈ t, loss w) ≤ ∏ w ∈ t, loss (f w) := by
    apply prod_le_prod'
    intro w hw
    exact loss_mono (hit _ _ _ _ _) (hpos _ (mem_erase.mp (mem_erase.mp hw).2).2)
  rw [ht loss,ht (fun w => loss (imageAt x z a b w))]
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul he (Nat.mul_le_mul hy hrest))
  rw [show a+b-1=(a+b-2)+1 by omega,pow_succ]
  ring

end E137Proof.Fold
