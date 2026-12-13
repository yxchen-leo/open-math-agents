import Range137

/-!
# A finite formula for the last failing right endpoint

At a lower offset a define T as the largest R_j with
j + (π(a)-π(floor((R_j-1)/3)))₊ ≤ k. Take 0 for the empty maximum.
The proof only uses the monotonicity of the correction with respect
to the right endpoint. No monotonicity of π(y)-π(y/2) is assumed.
-/

namespace E137Proof.Sharp
open Finset

noncomputable def edge (a k : ℕ) := (Icc 1 k).sup fun j =>
  if j + excess a (ram j-1) ≤ k then ram j else 0

lemma excess_anti {u v a : ℕ} (huv : u ≤ v) : excess a v ≤ excess a u := by
  unfold excess
  have := Nat.monotone_primeCounting (show u/3 ≤ v/3 by omega)
  omega

lemma excess_mono {a b y : ℕ} (hab : a ≤ b) : excess a y ≤ excess b y := by
  unfold excess
  have := Nat.monotone_primeCounting hab
  omega

lemma edge_gt {a k z : ℕ} : z < edge a k ↔
    ∃ j > 0, z < ram j ∧ j + excess a (ram j-1) ≤ k := by
  rw [edge,Finset.lt_sup_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    have hj' := (mem_Icc.mp hj).1
    split at h
    · exact ⟨j,hj',h,by assumption⟩
    · omega
  · rintro ⟨j,hj,hl,hh⟩
    exact ⟨j,mem_Icc.mpr ⟨hj,by omega⟩,by rw [if_pos hh];exact hl⟩

lemma edge_single {a k j : ℕ} (hj : 0 < j) (he : j + excess a (ram j-1) ≤ k) :
    ram j ≤ edge a k := by
  by_contra! h
  exact (lt_irrefl _ <| edge_gt.mpr ⟨j,hj,h,he⟩)

lemma edge_le (a k : ℕ) : edge a k ≤ ram k := by
  by_contra! h
  obtain ⟨j,hj,hl,hh⟩ := edge_gt.mp h
  have hle : j ≤ k := by omega
  rcases hle.eq_or_lt with rfl|hlt
  · omega
  · exact hl.not_ge (ram_strict hj hlt).le

theorem edge_tail {a k u : ℕ} : edge a k ≤ u ↔
    ∀ y ≥ u, k ≤ halfCount y + excess a y := by
  constructor
  · intro h y hy
    by_contra! hh
    let j := halfCount y + 1
    have hr : y < ram j := by
      by_contra! he
      have := (ram_spec j).2 _ he
      change halfCount y + 1 ≤ halfCount y at this
      omega
    have he := excess_anti (a:=a) (show y ≤ ram j-1 by omega)
    have h₁ := edge_single (a:=a) (k:=k) (j:=j) (by unfold j;omega)
      (by have hj : j = halfCount y + 1 := rfl;omega)
    omega
  · intro h
    by_contra! hh
    obtain ⟨j,hj,hl,he⟩ := edge_gt.mp hh
    have hf := h (ram j-1) (by omega)
    rw [previous_value hj] at hf
    omega

theorem edge_index {a k : ℕ} (h : 0 < edge a k) :
    ∃ j > 0, edge a k = ram j ∧ j + excess a (ram j-1) = k := by
  obtain ⟨j,hj,hl,he⟩ := edge_gt.mp (show edge a k-1 < edge a k by omega)
  have hm := edge_single hj he
  have hc : edge a k = ram j := by omega
  have hv := (edge_tail (a:=a) (k:=k)).mp hc.le (ram j) le_rfl
  rw [(ram_value hj).2] at hv
  have ht := excess_anti (a:=a) (show ram j-1 ≤ ram j by omega)
  exact ⟨j,hj,hc,by omega⟩

lemma edge_previous {a k : ℕ} (h : 0 < edge a k) :
    halfCount (edge a k-1) + excess a (edge a k-1) + 1 = k := by
  obtain ⟨j,hj,hj',he⟩ := edge_index h
  rw [hj',previous_value hj]
  omega

theorem edge_boundary {a k : ℕ} (hk : 0 < k) :
    edge a k = ram k ↔ ∀ p : ℕ, p.Prime → p ≤ a → 3*p < ram k := by
  have h₀ : edge a k = ram k ↔ excess a (ram k-1) = 0 := by
    constructor
    · intro hh
      have hp := (ram_spec k).1
      obtain ⟨j,hj,hj',he⟩ := edge_index (show 0 < edge a k by omega)
      have hjk : j = k := by
        by_contra hne
        have hlt := ram_strict hj (show j < k by omega)
        omega
      subst j
      omega
    · intro he
      exact (edge_le a k).antisymm (edge_single hk (by omega))
  rw [h₀,excess,← exact_strip,card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro h p hp ha
    by_contra! hl
    have := (ram_spec k).1
    exact h p (mem_strip.mpr ⟨by omega,ha,hp⟩)
  · intro h p hp
    obtain ⟨hl,hu,hp⟩ := strip_aux hp
    have := h p hp hu
    omega

theorem edge_correct {a k n : ℕ} (ha : a ≤ n) (hn : 6 ≤ n) :
    edge a k ≤ a+n ↔ ∀ t ≥ n, k ≤ count a t := by
  rw [edge_tail]
  constructor
  · intro h t ht
    rw [count_exact (by omega) (by omega)]
    exact h _ (by omega)
  · intro h y hy
    have he := h (y-a) (by omega)
    rwa [count_exact (by omega) (by omega),show a+(y-a)=y by omega] at he

theorem edge_low {a k n : ℕ} (hn : 6 ≤ n) (he : edge a k ≤ a+n) :
    ∀ t ≥ n, ∀ m : ℕ, a ≤ m → m ≤ t → k ≤ count m t := by
  intro t ht m hm hmt
  have h := edge_tail.mp he (m+t) (by omega)
  rw [count_exact hmt (by omega)]
  exact h.trans (Nat.add_le_add_left (excess_mono hm) _)

end E137Proof.Sharp

#print axioms E137Proof.Sharp.edge_tail
#print axioms E137Proof.Sharp.edge_index
#print axioms E137Proof.Sharp.edge_boundary
#print axioms E137Proof.Sharp.edge_correct
#print axioms E137Proof.Sharp.edge_low
