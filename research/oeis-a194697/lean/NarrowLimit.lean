import NarrowPascal
import DyadicMaximum

/-!
Every positive dyadic row already has its extremal steps. Just a
one-sided numerical estimate on the total number of births suffices
to infer reset, the exact prefix and the strict deficit on the next step.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

lemma face_size (H : ℕ) : (face H).card = 2*H := by
  have inj (v : Point) :
      ((range H).image (fun i => (foot H i,foot H i+v))).card = H := by
    rw [card_image_of_injOn,card_range]
    intro i _ j _ eq
    simp only [Prod.mk.injEq,foot] at eq
    omega
  unfold face
  rw [card_union_of_disjoint,inj,inj]
  · omega
  · rw [disjoint_left]
    intro x a b
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨j,_,g⟩ := mem_image.mp b
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,foot] at g
    omega

lemma face_lower (k : ℕ) :
    let H := (2:ℕ)^k
    face H ⊆ addedEdges narrowActive (narrowGraph (2*H-2)) := by
  let H := (2:ℕ)^k
  have pos : 0 < H := Nat.pow_pos (by decide)
  have arrive (i : ℕ) (hi : i < H) (v : Point) (d : v=(1,0) ∨ v=(0,1)) :
      (foot H i,foot H i+v) ∈ addedEdges narrowActive (narrowGraph (2*H-2)) := by
    have b := lamp_full k (i:ℤ) (by omega) (by omega)
    change lamp (H-1) (i:ℤ) at b
    have f : foot H i = tip (H-1) (i:ℤ) := by
      simp only [foot,tip,Prod.mk.injEq]; omega
    have eq : (foot H i,foot H i+v) = mkEdge (foot H i) (foot H i+v) := by
      rcases d with rfl|rfl <;> simp [mkEdge]
    rw [eq,f,show 2*H-2=2*(H-1) by omega]
    rw [show addedEdges narrowActive (narrowGraph (2*(H-1))) =
          Free narrowActive (narrowGraph (2*(H-1))) from narrow_unobstructed _]
    exact free_iff.mpr ⟨_,_,_,(odd_row (H-1)).offer b (q:=tip (H-1) (i:ℤ)+v)
      (by rcases d with rfl|rfl <;> simp),rfl⟩
  change face H ⊆ addedEdges narrowActive (narrowGraph (2*H-2))
  intro e he
  rcases mem_union.mp he with g|g <;> obtain ⟨i,r,rfl⟩ := mem_image.mp g
  · exact arrive i (mem_range.mp r) _ (.inl rfl)
  · exact arrive i (mem_range.mp r) _ (.inr rfl)

lemma row_card (H : ℕ) (h : 0 < H) :
    narrowCount (2*H) = (addedEdges narrowActive (narrowGraph (2*H-2))).card := by
  conv => lhs; rw [show 2*H=2*H-2+2 by omega]
  rfl

theorem dyadic_lower (k : ℕ) : 2^(k+1) ≤ narrowCount (2^(k+1)) := by
  have h : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  have b := card_le_card (face_lower k)
  rw [face_size] at b
  rw [pow_succ',row_card _ h]
  exact b

theorem reset_iff_upper (k : ℕ) :
    Reset (2^k) ↔ narrowCount (2^(k+1)) ≤ 2^(k+1) := by
  have h : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
  rw [pow_succ',row_card _ h]
  conv => rhs; rhs; rw [← face_size]
  constructor
  · intro e
    rw [show addedEdges narrowActive (narrowGraph (2*2^k-2)) = face (2^k) from e]
  · intro b
    exact (eq_of_subset_of_card_le (face_lower k) b).symm

theorem of_counts (h : ∀ k : ℕ, narrowCount (2^(k+4)) ≤ 2^(k+4)) : DyadicFaces :=
  fun k => (reset_iff_upper (k+3)).mpr (h k)

theorem from_counts (h : ∀ k : ℕ, narrowCount (2^(k+4)) ≤ 2^(k+4)) :
    type_of% @OMA.S_oeis_a194697.main := stabilization (of_counts h)

theorem loss_from_row (k : ℕ) (hk : 4 ≤ k) (h : narrowCount (2^k) ≤ 2^k) :
    narrowCount (2^k+(width k+1)) < 2*cornerCount (width k+1) := by
  obtain ⟨r,rfl⟩ := (show ∃ r : ℕ, k = r+4 from ⟨k-4,by omega⟩)
  have b := (reset_iff_upper (r+3)).mpr h
  have s := dyadic_size r
  have hp : 2 ≤ 2^(r+3) := by omega
  have sh : Shell (2^(r+3)) (narrowGraph (2^(r+4)-1)) := by
    rw [pow_succ' 2 (r+3)]
    exact shell_of_reset hp b
  have pn : 0 < (2:ℕ)^(r+4) := Nat.pow_pos (by decide)
  let H : ℕ := 2^(r+3)
  let j := (H-1)/3
  have res : H % 3 = 1 ∨ H % 3 = 2 := two_residue _
  have sel : H = 3*j+1 ∨ H = 3*j+2 := by dsimp [j]; omega
  have cap : width (r+4) = 2*j+2 := by
    rw [width,show (2:ℕ)^(r+4) = 2*H from pow_succ' _ _]
    omega
  have big : 8 ≤ H := s
  have st : 2*j+2 < H := by omega
  rw [cap,row_count _ _ pn]
  exact sh.first_loss hp st (m:=2*j+3+1) (by omega) sel (independent_clear _)

theorem from_row (k n : ℕ) (hk : 4 ≤ k) (h : narrowCount (2^k) ≤ 2^k) :
    (∀ j : ℕ, 1 ≤ j → j ≤ n → narrowCount (2^k+j) = 2*cornerCount j) ↔
      n ≤ width k := by
  constructor
  · intro p
    by_contra bad
    exact (ne_of_lt (loss_from_row k hk h)) (p (width k+1) (by omega) (by omega))
  · intro p j hj hjn
    obtain ⟨r,rfl⟩ := (show ∃ r : ℕ, k = r+4 from ⟨k-4,by omega⟩)
    have b := (reset_iff_upper (r+3)).mpr h
    have s := dyadic_size r
    have hp : 2 ≤ 2^(r+3) := by omega
    have sh : Shell (2^(r+3)) (narrowGraph (2^(r+4)-1)) := by
      rw [pow_succ' 2 (r+3)]
      exact shell_of_reset hp b
    have pn : 0 < (2:ℕ)^(r+4) := Nat.pow_pos (by decide)
    obtain ⟨t,rfl⟩ := (show ∃ t : ℕ, j=t+1 from ⟨j-1,by omega⟩)
    rw [row_count _ _ pn]
    unfold width at p
    rw [pow_succ' 2 (r+3)] at p
    exact sh.count hp (m:=t+1+1) (by omega) (by omega)

theorem from_eventual (h : ∀ᶠ k : ℕ in Filter.atTop, narrowCount (2^k) ≤ 2^k) :
    type_of% @OMA.S_oeis_a194697.main := by
  intro n hn
  obtain ⟨K,upper⟩ := Filter.eventually_atTop.1 h
  apply Filter.eventually_atTop.2
  refine ⟨K+4+3*n,fun k hk => ?_⟩
  have big : k < 2^k := Nat.lt_two_pow_self
  exact (from_row k n (by omega) (upper k (by omega))).mpr
    (by unfold width; omega) n hn le_rfl

end ForkCorner
