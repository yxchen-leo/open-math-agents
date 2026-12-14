import PairGap137

/-!
# Counting square divisors with a bounded base and quotient

Map each point either to a short forward gap vector or to a block
number along the coordinate p + M - a(p).
-/

namespace E137Proof.Pairs
open Finset

theorem bounded {m n G M : ℕ} (hG : 0 < G) (s : Finset ℕ)
    (f : ℕ → ℕ) (hs : ∀ p ∈ s,
      n < p ∧ p ≤ M ∧ f p ≤ M ∧ p^2*f p ∈ Ioc m (m+n)) :
    s.card ≤ G^2 + (2*M)/G + 1 := by
  classical
  have dec : ∀ p ∈ s, ∀ q ∈ s, p < q → f q < f p := by
    intro p hp q hq h
    exact anti (hs p hp).1 h (hs p hp).2.2.2 (hs q hq).2.2.2
  let a := s.filter (fun p => ∃ q ∈ s, p < q ∧ q-p ≤ G ∧ f p-f q ≤ G)
  have ha : ∀ p ∈ a, p ∈ s ∧ ∃ q ∈ s, p < q ∧ q-p ≤ G ∧ f p-f q ≤ G :=
    fun _ hp => mem_filter.mp hp
  choose! t ht using (show ∀ p ∈ a, ∃ q ∈ s, p < q ∧ q-p ≤ G ∧ f p-f q ≤ G from
    fun p hp => (ha p hp).2)
  let v := fun p => (t p-p, f p-f (t p))
  have collide : ∀ p ∈ a, ∀ r ∈ a, p < r → v p ≠ v r := by
    intro p hp r hr h e
    have he : t p-p=t r-r := congrArg Prod.fst e
    have hj : f p-f (t p)=f r-f (t r) := congrArg Prod.snd e
    obtain ⟨hp',_⟩ := ha p hp
    obtain ⟨hr',_⟩ := ha r hr
    obtain ⟨hp₁,hp₂,_⟩ := ht p hp
    obtain ⟨hr₁,hr₂,_⟩ := ht r hr
    let k := t p-p
    have hp₃ : (p+k)^2*f (t p) ∈ Ioc m (m+n) := by
      rw [show p+k=t p by unfold k; omega]
      exact (hs _ hp₁).2.2.2
    have hr₃ : (r+k)^2*f (t r) ∈ Ioc m (m+n) := by
      rw [show r+k=t r by unfold k; omega]
      exact (hs _ hr₁).2.2.2
    have := gap_drop (hs p hp').1 h (show 0 < k by unfold k; omega)
      (hs p hp').2.2.2 hp₃ (hs r hr').2.2.2 hr₃
    omega
  have ca : a.card ≤ G^2 := by
    calc
      _ ≤ ((Ioc 0 G) ×ˢ (Ioc 0 G)).card := by
        apply card_le_card_of_injOn v
        · intro p hp
          obtain ⟨hi,hj,hk,hl⟩ := ht p hp
          have := dec p (ha p hp).1 _ hi hj
          change (t p-p, f p-f (t p)) ∈ _
          exact mem_product.mpr ⟨mem_Ioc.mpr ⟨by omega,hk⟩,mem_Ioc.mpr ⟨by omega,hl⟩⟩
        · intro p hp q hq e
          exact le_antisymm (le_of_not_gt fun h => collide _ hq _ hp h e.symm)
            (le_of_not_gt fun h => collide _ hp _ hq h e)
      _ = _ := by rw [card_product,Nat.card_Ioc,Nat.sub_zero,sq]
  let z := fun p => p+M-f p
  have wide : ∀ p ∈ s \ a, ∀ q ∈ s \ a, p < q → z p / G < z q / G := by
    intro p hp q hq h
    obtain ⟨hp',hn⟩ := mem_sdiff.mp hp
    have hq' := (mem_sdiff.mp hq).1
    have neg : ¬ (q-p ≤ G ∧ f p-f q ≤ G) :=
      fun e => hn (mem_filter.mpr ⟨hp',q,hq',h,e⟩)
    have hf := dec p hp' q hq' h
    have hsmall := (hs p hp').2.2.1
    have he : z p + G ≤ z q := by unfold z; omega
    have hw : (z p + G) / G ≤ z q / G := Nat.div_le_div_right he
    rw [Nat.add_div_right _ hG] at hw
    exact hw
  have cw : (s \ a).card ≤ 2*M/G+1 := by
    refine le_trans ?_ (le_of_eq (card_range (2*M/G+1)))
    apply card_le_card_of_injOn (fun p => z p/G)
    · intro p hp
      have := (hs p (mem_sdiff.mp hp).1).2.1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by unfold z; omega)))
    · intro p hp q hq e
      exact le_antisymm (le_of_not_gt fun h => (wide _ hq _ hp h).ne e.symm)
        (le_of_not_gt fun h => (wide _ hp _ hq h).ne e)
  rw [card_sdiff_of_subset (show a ⊆ s from filter_subset _ _)] at cw
  omega

end E137Proof.Pairs

#print axioms E137Proof.Pairs.bounded
