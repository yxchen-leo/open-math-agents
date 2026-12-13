import Positions137

/-!
# The additional primes at twice a prime

When m ≤ n and m+n ≥ 6, the primes occurring just once are precisely
the primes in ((m+n)/2, m+n] together with those in ((m+n)/3, m].
For m ≥ n we keep the primes whose first or second multiple is the
only one in the interval. This already gives the sharp leading constant
4/3 at m = n.
-/

namespace E137Proof.Sharp
open Finset

lemma mem_strip {u v p : ℕ} : p ∈ strip u v ↔ u < p ∧ p ≤ v ∧ p.Prime := by
  refine ⟨strip_aux,?_⟩
  rintro ⟨hl,hu,hp⟩
  exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hp⟩,
    fun h => hl.not_ge (Nat.mem_primesLE.mp h).1⟩

lemma exact_strip (u v : ℕ) : (strip u v).card = Nat.primeCounting v - Nat.primeCounting u := by
  rcases le_total u v with huv|huv
  · have h := strip_card huv
    rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at h
    omega
  have he : strip u v = ∅ := eq_empty_iff_forall_notMem.mpr (by
    intro p hp
    obtain ⟨hl,hu,_⟩ := strip_aux hp
    omega)
  rw [he,card_empty,Nat.sub_eq_zero_of_le (Nat.monotone_primeCounting huv)]

lemma twice_simple {m n p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hl : p ≤ m)
    (hm : m < 2*p) (hu : 2*p ≤ m+n) (h₃ : m+n < 3*p) :
    p ∈ simples m n := by
  let s := Ioc m (m+n)
  have hx : 2*p ∈ s := mem_Ioc.mpr ⟨hm,hu⟩
  have hd : p ∣ 2*p := dvd_mul_left _ _
  have hrest : ¬ p ∣ ∏ x ∈ s.erase (2*p), x := by
    intro h
    obtain ⟨x,hx',hpx⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp h
    obtain ⟨hne,hxs⟩ := mem_erase.mp hx'
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hxs
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hd hpx)
      omega
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (Nat.dvd_sub hpx hd)
      omega
  have hcop := (hp.coprime_iff_not_dvd.mpr hrest).pow_left 2
  have hsmall : 2*p < p^2 := by rw [sq];exact Nat.mul_lt_mul_of_pos_right hp2 hp.pos
  apply mem_simples.mpr
  refine ⟨hp,?_⟩
  change p ∣ (∏ x ∈ s, x) ∧ ¬ p^2 ∣ (∏ x ∈ s, x)
  rw [←mul_prod_erase s (fun x : ℕ => x) hx]
  exact ⟨dvd_mul_of_dvd_left hd _, fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega) hsmall (hcop.dvd_of_dvd_mul_right h)⟩

lemma twice_impossible {m n p : ℕ} (hp : p ∈ simples m n)
    {u v : ℕ} (hu : m < u) (huv : u < v) (hv : v ≤ m+n) (hpu : p ∣ u) (hpv : p ∣ v) :
    False := by
  have hs : ({u,v} : Finset ℕ) ⊆ Ioc m (m+n) := by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  apply (mem_simples.mp hp).2.2
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hs)
  rw [prod_insert (by simp [huv.ne]),prod_singleton,sq]
  exact mul_dvd_mul hpu hpv

lemma two_bands {m n : ℕ} (hm : m ≤ n) (hy : 6 ≤ m+n) :
    simples m n = band m n ∪ strip ((m+n)/3) m := by
  ext p
  rw [mem_union]
  have hc : cutAt m n = (m+n)/2 := by unfold cutAt;omega
  constructor
  · intro h
    obtain ⟨hp,hd,h₂⟩ := mem_simples.mp h
    have hbig := large_simple hp h₂
    obtain ⟨x,hx,hpx⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp hd
    obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
    have hu := (Nat.le_of_dvd (by omega : 0 < x) hpx).trans hx2
    by_cases hp' : m < p
    · left
      refine mem_band.mpr ⟨hp,?_,hu⟩
      by_contra! hsmall
      exact twice_impossible h hp' (by omega : p < 2*p) (by omega) dvd_rfl (dvd_mul_left _ _)
    right
    refine mem_strip.mpr ⟨?_,by omega,hp⟩
    by_contra! hsmall
    exact twice_impossible h (by omega : m < 2*p) (by omega : 2*p < 3*p)
      (by omega) (dvd_mul_left _ _) (dvd_mul_left _ _)
  · rintro (h|h)
    · exact band_sub m n h
    obtain ⟨hl,hu,hp⟩ := strip_aux h
    exact twice_simple hp (by omega) hu (by omega) (by omega) (by omega)

def excess (a y : ℕ) := Nat.primeCounting a - Nat.primeCounting (y/3)

theorem count_exact {m n : ℕ} (hm : m ≤ n) (hy : 6 ≤ m+n) :
    count m n = halfCount (m+n) + excess m (m+n) := by
  have hd : Disjoint (band m n) (strip ((m+n)/3) m) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have h := (mem_band.mp hp).2.1
    have h' := (strip_aux hq).2.1
    unfold cutAt at h
    omega
  have he : band m n = strip ((m+n)/2) (m+n) := by
    rw [band,show cutAt m n = (m+n)/2 by unfold cutAt;omega]
    rfl
  rw [count,two_bands hm hy,card_union_of_disjoint hd,he,strip_half,exact_strip,excess]

lemma next_lower {m n : ℕ} (hm : n ≤ m) (hn : 6 ≤ n) :
    (strip m (m+n)).card + (strip (max (m/2) ((m+n)/3)) ((m+n)/2)).card ≤ count m n := by
  let u := strip m (m+n)
  let v := strip (max (m/2) ((m+n)/3)) ((m+n)/2)
  have hd : Disjoint u v := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have h := (strip_aux hp).1
    have h' := (strip_aux hq).2.1
    omega
  have he : u = band m n := by
    rw [band,show cutAt m n = m by unfold cutAt;omega]
    rfl
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro p hp
  rcases mem_union.mp hp with h|h
  · exact band_sub _ _ (he ▸ h)
  obtain ⟨hl,hu,hp⟩ := strip_aux h
  exact twice_simple hp (by omega) (by omega) (by omega) (by omega) (by omega)

end E137Proof.Sharp

#print axioms E137Proof.Sharp.count_exact
#print axioms E137Proof.Sharp.next_lower
