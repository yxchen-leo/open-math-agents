import RowContent137

/-!
# The simple prime mass in long intervals

Repeat the fixed-length bound for losses on disjoint chunks. The
height error can then be made arbitrarily small relative to the
logarithm of the full product. No prime number theorem is used here.
-/

namespace E137Proof.Fold
open Finset Filter E137Proof.Elementary

noncomputable def defect (m n : ℕ) := ∏ x ∈ Ioc m (m+n), loss x

def weight (m n : ℕ) := ∏ x ∈ Ioc m (m+n), mass n x

lemma split_defect (m n h : ℕ) :
    defect m (n+h) = defect m n * defect (m+n) h := by
  unfold defect
  rw [←add_assoc m n h,←Ioc_union_Ioc_eq_Ioc (show m ≤ m+n by omega)
    (show m+n ≤ m+n+h by omega),prod_union (Ioc_disjoint_Ioc_of_le le_rfl)]

lemma defect_trivial {m n : ℕ} (hm : 2 ≤ m) (hn : n ≤ m) :
    defect m n ≤ (m^2)^n := by
  have hh : 2*m ≤ m^2 := by nlinarith
  calc
    _ ≤ ∏ _x ∈ Ioc m (m+n), m^2 := by
      apply prod_le_prod'
      intro x hx
      have := (mem_Ioc.mp hx).2
      exact (loss_le x).trans (by omega)
    _ = _ := by simp

lemma defect_chunks {h m : ℕ} (hh : 0 < h) (hm : 2 ≤ m)
    (hL : ∀ u : ℕ, m ≤ u → defect u h ≤ u^2) (n : ℕ) (hn : n ≤ m) :
    defect m n ^ h ≤ m^(4*n+2*h^2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm0 : 0 < m := by omega
    rcases lt_or_ge n h with hl|hl
    · refine (Nat.pow_le_pow_left (defect_trivial hm hn) _).trans ?_
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right hm0 (by nlinarith)
    have hp : m + (n-h) ≤ m^2 := by
      have : 2*m ≤ m^2 := by nlinarith
      omega
    have hblock : defect (m+(n-h)) h ≤ m^4 := by
      refine (hL _ (by omega)).trans ((Nat.pow_le_pow_left hp 2).trans_eq ?_)
      rw [←pow_mul]
    have e : defect m n = defect m (n-h) * defect (m+(n-h)) h := by
      rw [←split_defect,Nat.sub_add_cancel hl]
    rw [e,mul_pow]
    refine (Nat.mul_le_mul (ih (n-h) (by omega) (by omega))
      (Nat.pow_le_pow_left hblock h)).trans_eq ?_
    rw [←pow_mul,←pow_add,show 4*(n-h)+2*h^2+4*h=4*n+2*h^2 by omega]

theorem defect_long (habc : FiniteABC) (h : ℕ) (hh : 0 < h) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, defect m n ^ h ≤ m^(6*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cluster_bound habc h 1 (by decide))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2,
    eventually_ge_atTop (h^2)] with n hn hn' hn''
  intro m hm
  have hL : ∀ u : ℕ, m ≤ u → defect u h ≤ u^2 := by
    intro u hu
    have hc : Cluster u h (Ioc u (u+h)) := by
      intro x hx
      exact ⟨(mem_Ioc.mp hx).1.le,(mem_Ioc.mp hx).2⟩
    simpa only [defect,pow_one] using hN u (by omega) _ hc
  exact (defect_chunks hh (by omega) hL n hm).trans
    (Nat.pow_le_pow_right (by omega) (by omega))

lemma product_charge {m n : ℕ} (hn : 0 < n) :
    m^n ≤ defect m n ^ 2 * (16*n)^n * weight m n := by
  calc
    _ = ∏ _x ∈ Ioc m (m+n), m := by simp
    _ ≤ ∏ x ∈ Ioc m (m+n), loss x ^ 2 * smallRad n x * mass n x := by
      apply prod_le_prod'
      intro x hx
      have hm := (mem_Ioc.mp hx).1
      exact hm.le.trans (mass_row _ (by omega))
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_mul_distrib,prod_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (interval_product _ hn le_rfl))

lemma product_ceiling {m n : ℕ} (hn : n ≤ m) :
    weight m n ≤ (2*m)^(witnessRows m n).card := by
  classical
  calc
    _ ≤ ∏ x ∈ Ioc m (m+n), if Witness n x then 2*m else 1 := by
      apply prod_le_prod'
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hx
      split
      · exact (mass_le n (by omega : 0 < x)).trans (by omega)
      next hw => exact (no_witness hw).le
    _ = _ := by rw [←prod_filter,prod_const];rfl

lemma w_le (m n : ℕ) : (witnessRows m n).card ≤ n := by
  have hs : witnessRows m n ⊆ Ioc m (m+n) := fun _ h => (mem_witnessRows.mp h).1
  exact (card_le_card hs).trans_eq (by simp)

lemma combined {m n : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    m^(n-(witnessRows m n).card) ≤ defect m n ^ 2 * (32*n)^n := by
  let w := (witnessRows m n).card
  have hw : w ≤ n := w_le m n
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^w from Nat.pow_pos (by omega))
  rw [←pow_add,Nat.sub_add_cancel hw]
  calc
    _ ≤ _ := product_charge (m:=m) hn
    _ ≤ defect m n ^ 2 * (16*n)^n * (2*m)^w :=
      Nat.mul_le_mul_left _ (product_ceiling hm)
    _ ≤ defect m n ^ 2 * (16*n)^n * (2^n*m^w) := by
      rw [mul_pow (2:ℕ) m]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide : 0 < 2) hw))
    _ = _ := by
      rw [show 32*n=(16*n)*2 by omega,mul_pow (16*n)]
      ring

lemma discard {k m n A C : ℕ} (hq : defect m n ^ (13*k) ≤ m^(6*n))
    (hc : C^(13*k) ≤ m) (hl : A ≤ defect m n ^ 2 * (C*n)^n) :
    A^k ≤ m^n * n^(k*n) := by
  let r := 13*k
  have hu : A^r ≤ (m^n * n^(k*n))^13 := calc
    _ ≤ (defect m n ^ 2 * (C*n)^n)^r := Nat.pow_le_pow_left hl _
    _ = (defect m n ^ r)^2 * ((C^r)^n * n^(r*n)) := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
        Nat.mul_comm 2 r,Nat.mul_comm n r,mul_pow]
    _ ≤ (m^(6*n))^2 * (m^n * n^(r*n)) := Nat.mul_le_mul
      (Nat.pow_le_pow_left hq _) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _))
    _ = _ := by
      rw [←mul_assoc,←pow_mul,←pow_add,mul_pow,←pow_mul,←pow_mul,
        show 6*n*2+n=n*13 by omega,show r*n=k*n*13 by unfold r;ring]
  exact (Nat.pow_le_pow_iff_left (by decide : 13 ≠ 0)).mp
    (by rw [←pow_mul,Nat.mul_comm k 13];exact hu)

theorem weight_lower (habc : FiniteABC) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n,
      m^(k*n) ≤ m^n * n^(k*n) * (weight m n)^k := by
  filter_upwards [defect_long habc (13*k) (by omega),
    eventually_ge_atTop (16^(13*k)),eventually_gt_atTop 0] with n h hn hn'
  intro m hm
  have he := discard (C:=16) (h m hm) (hn.trans hm) (le_refl _)
  calc
    _ = (m^n)^k := by rw [←pow_mul,Nat.mul_comm k n]
    _ ≤ (defect m n ^ 2 * (16*n)^n * weight m n)^k :=
      Nat.pow_le_pow_left (product_charge hn') _
    _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_right _ he

theorem row_density (habc : FiniteABC) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n,
      m^(k*(n-(witnessRows m n).card)) ≤ m^n * n^(k*n) := by
  filter_upwards [defect_long habc (13*k) (by omega),
    eventually_ge_atTop (32^(13*k)),eventually_gt_atTop 0] with n h hn hn'
  intro m hm
  rw [Nat.mul_comm k (n-_),pow_mul]
  exact discard (h m hm) (hn.trans hm) (combined hn' hm)

theorem height_ratio (habc : FiniteABC) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ a b : ℕ, n^b ≤ m^a →
      b*k*(n-(witnessRows m n).card) ≤ (a*k+b)*n := by
  filter_upwards [row_density habc k hk,eventually_gt_atTop 1] with n h hn
  intro m hm a b hab
  apply (Nat.pow_le_pow_iff_right (hn.trans_le hm)).mp
  let w := (witnessRows m n).card
  calc
    _ = (m^(k*(n-w)))^b := by
      rw [←pow_mul,show b*k*(n-w)=k*(n-w)*b by ring]
    _ ≤ (m^n*n^(k*n))^b := Nat.pow_le_pow_left (h m hm) _
    _ = m^(n*b)*(n^b)^(k*n) := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm (k*n) b]
    _ ≤ m^(n*b)*(m^a)^(k*n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)
    _ = _ := by rw [←pow_mul,←pow_add,show n*b+a*(k*n)=(a*k+b)*n by ring]

end E137Proof.Fold

#print axioms E137Proof.Fold.weight_lower
#print axioms E137Proof.Fold.row_density
#print axioms E137Proof.Fold.height_ratio
