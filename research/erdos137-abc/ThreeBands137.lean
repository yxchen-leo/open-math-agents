import Range137

/-!
# The exact count between lengths n and offsets 3n/2

A third strip is needed once the offset exceeds the length. Its simple
primes divide exactly their third multiples. This also gives a direct
way to verify two finite examples by small prime counts.
-/

namespace E137Proof.Sharp
open Finset

lemma thrice_simple {m n p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hl : 2*p ≤ m)
    (hm : m < 3*p) (hu : 3*p ≤ m+n) (h₄ : m+n < 4*p) :
    p ∈ simples m n := by
  let s := Ioc m (m+n)
  have hx : 3*p ∈ s := mem_Ioc.mpr ⟨hm,hu⟩
  have hd : p ∣ 3*p := dvd_mul_left _ _
  have hrest : ¬ p ∣ ∏ x ∈ s.erase (3*p), x := by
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
  have hsmall : 3*p < p^2 := by rw [sq];exact Nat.mul_lt_mul_of_pos_right hp3 hp.pos
  apply mem_simples.mpr
  refine ⟨hp,?_⟩
  change p ∣ (∏ x ∈ s, x) ∧ ¬ p^2 ∣ (∏ x ∈ s, x)
  rw [←mul_prod_erase s (fun x : ℕ => x) hx]
  exact ⟨dvd_mul_of_dvd_left hd _, fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega) hsmall (hcop.dvd_of_dvd_mul_right h)⟩

lemma three_bands {m n : ℕ} (hm : n ≤ m) (hm' : 2*m ≤ 3*n) (hn : 6 ≤ n) :
    simples m n = strip m (m+n) ∪ strip ((m+n)/3) ((m+n)/2) ∪ strip ((m+n)/4) (m/2) := by
  have he : strip m (m+n) = band m n := by
    rw [band,show cutAt m n = m by unfold cutAt;omega]
    rfl
  ext p
  rw [mem_union,mem_union]
  constructor
  · intro h
    obtain ⟨hp,hd,h₂⟩ := mem_simples.mp h
    have hbig := large_simple hp h₂
    obtain ⟨x,hx,hpx⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp hd
    obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
    by_cases hp' : m < p
    · exact Or.inl (Or.inl (mem_strip.mpr ⟨hp',
        (Nat.le_of_dvd (by omega : 0 < x) hpx).trans hx2,hp⟩))
    have hh := Nat.le_of_dvd (show 0 < x-p by omega) (Nat.dvd_sub hpx dvd_rfl)
    by_cases ht : m < 2*p
    · refine Or.inl (Or.inr (mem_strip.mpr ⟨?_,by omega,hp⟩))
      by_contra! hsmall
      exact twice_impossible h ht (by omega : 2*p < 3*p) (by omega) (dvd_mul_left _ _) (dvd_mul_left _ _)
    refine Or.inr (mem_strip.mpr ⟨?_,by omega,hp⟩)
    by_contra! hsmall
    exact twice_impossible h (by omega : m < 3*p) (by omega : 3*p < 4*p)
      (by omega) (dvd_mul_left _ _) (dvd_mul_left _ _)
  · rintro ((h|h)|h)
    · exact band_sub m n (he ▸ h)
    · obtain ⟨hl,hu,hp⟩ := strip_aux h
      exact twice_simple hp (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨hl,hu,hp⟩ := strip_aux h
    exact thrice_simple hp (by omega) (by omega) (by omega) (by omega) (by omega)

theorem count_next {m n : ℕ} (hm : n ≤ m) (hm' : 2*m ≤ 3*n) (hn : 6 ≤ n) :
    count m n = Nat.primeCounting (m+n)-Nat.primeCounting m +
      (Nat.primeCounting ((m+n)/2)-Nat.primeCounting ((m+n)/3)) +
      (Nat.primeCounting (m/2)-Nat.primeCounting ((m+n)/4)) := by
  have disj {a b c d : ℕ} (h : d ≤ a) : Disjoint (strip a b) (strip c d) := by
    refine disjoint_left.mpr ?_
    intro p hp hq
    have h₁ := (strip_aux hp).1
    have h₂ := (strip_aux hq).2.1
    omega
  rw [count,three_bands hm hm' hn,card_union_of_disjoint (disjoint_union_left.mpr
      ⟨disj (by omega),disj (by omega)⟩),card_union_of_disjoint (disj (by omega)),
      exact_strip,exact_strip,exact_strip]

end E137Proof.Sharp

#print axioms E137Proof.Sharp.count_next
