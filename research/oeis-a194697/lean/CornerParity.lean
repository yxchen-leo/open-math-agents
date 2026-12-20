import CornerCrest

/-!
Independent parity argument. In either model a free proposal
always comes from the preceding layer. All such sources have one
checkerboard color and all incoming edges have the same type.
No two free proposals can therefore cross. This works even for a
short corner whose staircase has ceased to shield the lower levels.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def Phase (a : Mask) (E : Net) (t : ℕ) : Prop :=
  ∀ u p q, Offer a E u p q → Adj p u ∧ (Axial p u ↔ t%2 = 0) ∧
    ht p % 2 = ((t:ℤ)/2)%2

variable {E : Net} {a : Mask} {u p q : Point} {t m : ℕ}

theorem Phase.clear (h : Phase a E t) : addedEdges a E = Free a E := by
  change uncrossed (Free a E) = _
  apply filter_true_of_mem
  intro e he
  obtain ⟨u,p,q,o,rfl⟩ := free_iff.mp he
  rintro ⟨d,hit⟩
  rw [edge_diag] at d
  rw [edge_cross] at hit
  obtain ⟨v,x,y,o',eq⟩ := free_iff.mp hit
  obtain ⟨adj,_,color⟩ := h _ _ _ o
  have size := turn_step adj o.2.2.1
  have same := (h _ _ _ o').2.2
  rcases (edge_eq _ _ _ _).mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [ht] at same color <;> unfold Adj at size <;> omega

theorem Phase.fresh (h : Phase a E t) (o : Offer a (step a E) u p q) (w : Point) :
    ¬Near E p w := by
  intro hit
  have old := offer_back (S:=E) (T:=step a E) subset_union_left o hit
  have mem : mkEdge p q ∈ Free a E := free_iff.mpr ⟨u,p,q,old,rfl⟩
  rw [← h.clear] at mem
  exact o.2.2.2.1 (mem_union_right E mem)

lemma Phase.incoming (h : Phase a E t) (o : Offer a (step a E) u p q) :
    ∃ w, Offer a E w u p := by
  have hit : Near (addedEdges a E) p u :=
    (near_union.mp o.touch).resolve_left (h.fresh o u)
  obtain ⟨w,g|g⟩ := near_free (near_mono (next_subset _ _) hit)
  · exact False.elim (h.fresh o w g.touch)
  · exact ⟨w,g⟩

theorem Phase.advance (h : Phase a E t) : Phase a (step a E) (t+1) := by
  intro u p q o
  obtain ⟨w,old⟩ := h.incoming o
  obtain ⟨adj,axis,color⟩ := h _ _ _ old
  have turn := old.2.2.1
  have size := adj_symm (turn_step adj turn)
  have key : Axial p u ↔ (t+1)%2 = 0 := by
    rw [flip_axis adj turn,axis]
    omega
  refine ⟨size,key,?_⟩
  unfold Axial at key
  unfold ht at *
  simp only [Adj,ne_eq,Prod.ext_iff] at size
  omega

theorem corner_phase (m t : ℕ) :
    Phase (cornerActive m) ((step (cornerActive m))^[t] (cornerBoundary m)) t := by
  induction t with
  | zero =>
    change Phase (cornerActive m) (cornerBoundary m) 0
    intro u p q o
    have a := o.touch
    have b : Offer (cornerActive m) (cornerBoundary m ∪ ∅) u p q := by simpa using o
    have z := wall_only b a
    have mm : 0 < m := by obtain ⟨i,lt,_⟩ := wall_side a; omega
    subst p
    have eq := (near_single.mp (wall_tip mm) _).mp a
    subst u
    simp [Adj,Axial,ht]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.advance

theorem corner_unobstructed (m t : ℕ) :
    let E := (step (cornerActive m))^[t] (cornerBoundary m)
    addedEdges (cornerActive m) E = Free (cornerActive m) E :=
  (corner_phase m t).clear

theorem independent_clear (m : ℕ) : CornerClear m :=
  fun t _ => corner_unobstructed m t

theorem narrow_phase (t : ℕ) : Phase narrowActive ((step narrowActive)^[t] narrowSeed) (t+1) := by
  induction t with
  | zero =>
    change Phase narrowActive narrowSeed 1
    intro u p q o
    have a := near_iff.mp o.touch
    have b := (of_decide_eq_true o.1 :
      p ≠ (0,0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1).1
    simp [narrowSeed,mkEdge] at a
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · contradiction
    · simp [Adj,Axial,ht]
  | succ t ih =>
    rw [Function.iterate_succ_apply' (step narrowActive) t]
    exact ih.advance

theorem narrow_unobstructed (t : ℕ) :
    let E := (step narrowActive)^[t] narrowSeed
    addedEdges narrowActive E = Free narrowActive E :=
  (narrow_phase t).clear

end ForkCorner
