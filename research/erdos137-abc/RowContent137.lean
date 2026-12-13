import Cluster137
import Rows

/-!
# Single prime factors on a row

The mass at cutoff B on a positive integer x is the product of its
primes exceeding B of multiplicity one. The loss estimate controls
small masses even when the cutoff is allowed to depend on the height.
-/

namespace E137Proof.Fold
open UniqueFactorizationMonoid Finset Filter E137Proof.Elementary
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1

def mass (B x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (fun p => ¬ p^2 ∣ x ∧ B < p), p

lemma mass_le (B : ℕ) {x : ℕ} (hx : 0 < x) : mass B x ≤ x :=
  Nat.le_of_dvd hx (dvd_trans (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i)
    (filter_subset _ x.primeFactors)) (Nat.prod_primeFactors_dvd x))

lemma no_witness {B x : ℕ} (h : ¬Witness B x) : mass B x = 1 := by
  unfold mass
  apply prod_eq_one
  intro p hp
  obtain ⟨hp,hs,hl⟩ := mem_filter.mp hp
  exact False.elim (h ⟨p,hl,Nat.prime_of_mem_primeFactors hp,Nat.dvd_of_mem_primeFactors hp,hs⟩)

lemma crude (B x : ℕ) : smallRad B x ≤ 4^B := by
  have : smallRad B x ≤ primorial B := by
    rw [primorial_eq_prod_primesLE]
    exact prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun _ hp _ =>
      (Nat.prime_of_mem_primesLE hp).pos
  exact this.trans (primorial_le_four_pow B)

lemma single_bound (B : ℕ) {x : ℕ} (hx : 0 < x) :
    (∏ p ∈ x.primeFactors.filter (fun p => ¬ p^2 ∣ x), p) ≤ smallRad B x * mass B x := by
  let s := x.primeFactors.filter (fun p => ¬ p^2 ∣ x)
  have h : (∏ p ∈ s.filter (fun p => p ≤ B), p) ≤ smallRad B x := by
    rw [smallRad_eq B hx.ne']
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
    · exact fun _ hp _ => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  have he : s.filter (fun p => ¬p ≤ B) =
      x.primeFactors.filter (fun p => ¬ p^2 ∣ x ∧ B < p) := by
    ext p
    simp [s,not_le,and_assoc]
  change (∏ p ∈ s, p) ≤ _
  rw [←prod_filter_mul_prod_filter_not s (fun p => p ≤ B), he]
  exact Nat.mul_le_mul_right _ h

lemma mass_row (B : ℕ) {x : ℕ} (hx : 0 < x) :
    x ≤ loss x ^ 2 * smallRad B x * mass B x := by
  have hu := (radical_sq_le_single x hx.ne').trans
    (Nat.mul_le_mul_left _ (single_bound B hx))
  apply Nat.le_of_mul_le_mul_left _ hx
  calc
    _ = (loss x * radical x)^2 := by rw [loss_eq,sq]
    _ = loss x ^ 2 * radical x ^ 2 := by rw [mul_pow]
    _ ≤ loss x ^ 2 * (x * (smallRad B x * mass B x)) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

noncomputable def weak (m n B H : ℕ) : Finset ℕ :=
  (Ioc m (m+n)).filter fun x => mass B x ≤ H

lemma weak_ineq (m n B H : ℕ) (s : Finset ℕ) (hs : s ⊆ weak m n B H) :
    m^s.card ≤ (∏ x ∈ s, loss x)^2 * (4^B*H)^s.card := by
  have h : (∏ _ ∈ s, m) ≤ ∏ x ∈ s, loss x ^ 2 * (4^B*H) := by
    apply prod_le_prod'
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hs hx)
    have hmx := (mem_Ioc.mp h₁).1
    have hr := mass_row B (show 0 < x by omega)
    rw [mul_assoc] at hr
    exact hmx.le.trans (hr.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (crude _ _) h₂)))
  rwa [prod_const,prod_mul_distrib,prod_pow,prod_const] at h

theorem two_exceptions (habc : FiniteABC) (n r : ℕ) (hr : 2 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ B H : ℕ, (4^B * H)^(3*r) < m^(r-2) →
      (weak m n B H).card ≤ 2 := by
  filter_upwards [cluster_bound habc n r (by omega), eventually_gt_atTop 0] with m h hm
  intro B H hB
  by_contra! he
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq (show 3 ≤ (weak m n B H).card by omega)
  have ht : Cluster m n s := by
    intro x hx
    have hmx := mem_Ioc.mp (mem_filter.mp (hs hx)).1
    exact ⟨hmx.1.le,hmx.2⟩
  have hw := weak_ineq m n B H s hs
  rw [hc] at hw
  have hu : m^(3*r) < m^(3*r) := calc
    _ = (m^3)^r := pow_mul _ _ _
    _ ≤ ((∏ x ∈ s, loss x)^2 * (4^B*H)^3)^r := Nat.pow_le_pow_left hw _
    _ = ((∏ x ∈ s, loss x)^r)^2 * (4^B*H)^(3*r) := by
      rw [mul_pow,←pow_mul,←pow_mul,←pow_mul, Nat.mul_comm 2 r]
    _ ≤ (m^(r+1))^2 * (4^B*H)^(3*r) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h s ht) _)
    _ < (m^(r+1))^2 * m^(r-2) := Nat.mul_lt_mul_of_pos_left hB (by positivity)
    _ = m^(3*r) := by rw [←pow_mul,←pow_add,show (r+1)*2+(r-2)=3*r by omega]
  exact (lt_irrefl _) hu

lemma rows_from_weak {m n B : ℕ} (hnB : n ≤ B) (h : (weak m n B 1).card ≤ 2) :
    n ≤ (witnessRows m n).card+2 := by
  have hs : Ioc m (m+n) ⊆ witnessRows m n ∪ weak m n B 1 := by
    intro x hx
    by_cases hw : Witness B x
    · obtain ⟨p,hp,h₁,h₂,h₃⟩ := hw
      exact mem_union_left _ (mem_witnessRows.mpr ⟨hx,p,hnB.trans_lt hp,h₁,h₂,h₃⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,(no_witness hw).le⟩)
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at ht
  omega

theorem fixed_width (habc : FiniteABC) (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, n ≤ (witnessRows m n).card + 2 := by
  filter_upwards [two_exceptions habc n 3 (by decide),eventually_gt_atTop ((4^n)^9)]
    with m h hm
  exact rows_from_weak le_rfl (h n 1 (by simpa using hm))

end E137Proof.Fold

#print axioms E137Proof.Fold.two_exceptions
#print axioms E137Proof.Fold.fixed_width
