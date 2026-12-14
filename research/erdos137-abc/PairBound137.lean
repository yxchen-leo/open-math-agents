import PairCount137
import CubicLow137

/-!
# An elementary height range extending past the cube

T is one more than the integer eighth root of n. Split at p = nT².
The complementary bases and quotients belong to a box of side 2nT².
-/

namespace E137Proof.Pairs
open Finset

def T (n : ℕ) := (n.sqrt.sqrt.sqrt)+1

lemma bounds_T {n : ℕ} (hn : 1 ≤ n) : n ≤ T n^8 ∧ T n^8 ≤ 256*n := by
  let r := n.sqrt.sqrt.sqrt
  have h : r^8 ≤ n := by
    have hs := Nat.sqrt_le' n
    have ht := Nat.sqrt_le' n.sqrt
    have hu := Nat.sqrt_le' n.sqrt.sqrt
    exact le_trans (show r^8 ≤ n.sqrt^2 by
      rw [show 8=2*2*2 by decide,pow_mul,pow_mul r]
      exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left hu 2).trans ht) _) hs
  have u : n < T n^8 := by
    by_contra! e
    rw [show 8=2*2*2 by decide,pow_mul,pow_mul (T n)] at e
    have hle : T n ≤ r := Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr (Nat.le_sqrt'.mpr e))
    exact (Nat.not_succ_le_self r) hle
  have hr : 1 ≤ r := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sqrt'.mpr
    simpa using hn
  refine ⟨u.le,?_⟩
  calc
    _ ≤ (2*r)^8 := Nat.pow_le_pow_left (by change r + 1 ≤ _; omega) _
    _ = 256*r^8 := by rw [mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem count {m n : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) (hh : m^4 < n^13)
    (s : Finset ℕ) (hall : ∀ p ∈ s, n < p ∧ ∃ x ∈ Ioc m (m+n), p^2 ∣ x) :
    s.card ≤ 8*(T n)^7 := by
  let t := T n
  have ht : 1 ≤ t := Nat.succ_pos _
  have ht8 : n ≤ t^8 := (bounds_T hn).1
  have e : m ≤ n^3*t^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ ≤ n^13 := hh.le
      _ = n^12*n := by ring
      _ ≤ n^12*t^8 := Nat.mul_le_mul_left _ ht8
      _ = _ := by ring
  have hu : m+n ≤ 2*n^3*t^2 := by
    rw [mul_assoc]
    omega
  let L := n*t^2
  let a := s.filter (fun p => p ≤ L)
  have hL : 0 < L := by unfold L; positivity
  have hfar : (s \ a).card ≤ 2*t^6 := by
    have hnL : n ≤ L := Nat.le_mul_of_pos_right _ (by positivity : 0 < t^2)
    have hu' : m+L ≤ 2*n^3*t^2 := by
      have ha : L ≤ n^3*t^2 :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 3 ≠ 0) n)
      rw [mul_assoc]
      omega
    refine (Cubic.quotient_count (m:=m) hL _ ?_).trans ?_
    · intro p hp
      obtain ⟨hs,hn'⟩ := mem_sdiff.mp hp
      obtain ⟨x,hx,hd⟩ := (hall p hs).2
      obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
      exact ⟨lt_of_not_ge (fun e => hn' (mem_filter.mpr ⟨hs,e⟩)),x,mem_Ioc.mpr ⟨lo,by omega⟩,hd⟩
    · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < L^2)
      calc
        _ ≤ m+L := Nat.div_mul_le_self _ _
        _ ≤ 2*n^3*t^2 := hu'
        _ = 2*n^2*t^2*n := by ring
        _ ≤ 2*n^2*t^2*t^8 := Nat.mul_le_mul_left _ ht8
        _ = _ := by unfold L; ring
  have ex : ∀ p ∈ a, ∃ d, p^2*d ∈ Ioc m (m+n) := by
    intro p hp
    obtain ⟨x,hx,d,rfl⟩ := (hall p (mem_filter.mp hp).1).2
    exact ⟨d,hx⟩
  choose! f hf using ex
  have hnear : a.card ≤ t^6+4*t^7+1 := by
    refine (bounded (show 0 < t^3 by positivity) a f (M:=2*L) (m:=m) (n:=n) ?_).trans ?_
    · intro p hp
      obtain ⟨hps,hpL⟩ := mem_filter.mp hp
      have hnp := (hall _ hps).1
      refine ⟨hnp,by omega,?_,hf p hp⟩
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < n^2)
      calc
        _ ≤ p^2*f p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hnp.le _)
        _ ≤ m+n := (mem_Ioc.mp (hf p hp)).2
        _ ≤ 2*n^3*t^2 := hu
        _ = _ := by unfold L; ring
    · have hd : 2*(2*L)/t^3 ≤ 4*t^7 := by
        apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^3)
        calc
          _ ≤ 2*(2*L) := Nat.div_mul_le_self _ _
          _ = 4*t^2*n := by unfold L; ring
          _ ≤ 4*t^2*t^8 := Nat.mul_le_mul_left _ ht8
          _ = _ := by ring
      rw [←pow_mul]
      exact Nat.succ_le_succ (Nat.add_le_add_left hd _)
  rw [card_sdiff_of_subset (show a ⊆ s from filter_subset _ _)] at hfar
  have h₁ : t^6 ≤ t^7 := Nat.pow_le_pow_right ht (by decide)
  have h₂ : 0 < t^7 := by positivity
  change s.card ≤ 8*t^7
  omega

end E137Proof.Pairs

#print axioms E137Proof.Pairs.bounds_T
#print axioms E137Proof.Pairs.count
