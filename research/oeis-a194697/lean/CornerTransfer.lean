import CornerShell

/-!
The sum of the two transverse coordinates is preserved by switching
diagonals of a cell. Its sign separates the two copies even on the last
tick, when one endpoint can lie on the line of reflection.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def transverse (e : Edge) : ℤ := inward e.1 + inward e.2

def uncrossed (D : Net) : Net :=
  D.filter (fun e => ¬(isDiag e = true ∧ oppDiag e ∈ D))

variable {H t m : ℕ} {S D : Net} {e : Edge}

lemma transverse_mk (p q : Point) :
    transverse (mkEdge p q) = inward p + inward q := by
  rcases edge_cases p q with g|g <;> rw [g] <;> simp [transverse,add_comm]

lemma transverse_tr (H : ℕ) (b : Bool) (f : Edge) :
    transverse (tr H b f) =
      if b then 2*(H:ℤ) - transverse f else transverse f - 2*(H:ℤ) := by
  rw [tr,transverse_mk]
  cases b <;> simp [pl,transverse,inward] <;> omega

lemma transverse_cross (f : Edge) : transverse (oppDiag f) = transverse f := by
  rw [oppDiag,transverse_mk]
  simp only [inward,transverse]
  omega

lemma OneSide.bound (side : OneSide H D) (he : e ∈ D) : transverse e < 2*(H:ℤ) := by
  have a := side _ _ (near_iff.mpr (.inl he))
  have c := (side _ _ (near_iff.mpr (.inr he))).1
  unfold transverse
  omega

lemma cross_iff (b : Bool) (pcs : Pieces t D) (side : OneSide H D) (he : e ∈ D) :
    oppDiag (tr H b e) ∈ both H D ↔ oppDiag e ∈ D := by
  rw [tr_cross]
  constructor
  · intro h
    obtain ⟨c,f,hf,eq⟩ := mem_both.mp h
    have a := side.bound he
    have d := side.bound hf
    have r := congrArg transverse eq
    rw [transverse_tr,transverse_tr,transverse_cross] at r
    have bc : b = c := by
      cases b <;> cases c <;> simp at r ⊢ <;> omega
    subst c
    have z := tr_eq.mp eq
    rw [(pcs _ hf).norm,oppDiag,edge_norm] at z
    change f = oppDiag e at z
    rwa [← z]
  · exact fun h => mem_both.mpr ⟨b,_,h,rfl⟩

lemma both_uncrossed (pcs : Pieces t D) (side : OneSide H D) :
    uncrossed (both H D) = both H (uncrossed D) := by
  ext e
  constructor
  · intro g
    obtain ⟨h,a⟩ := mem_filter.mp g
    obtain ⟨b,f,hf,rfl⟩ := mem_both.mp h
    rw [tr_diag,cross_iff b pcs side hf] at a
    exact mem_both.mpr ⟨b,f,mem_filter.mpr ⟨hf,a⟩,rfl⟩
  · intro g
    obtain ⟨b,f,hf,rfl⟩ := mem_both.mp g
    obtain ⟨h,a⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨mem_both.mpr ⟨b,f,h,rfl⟩,?_⟩
    rwa [tr_diag,cross_iff b pcs side h]

lemma Shell.next (s : Shell H S) (hp : 2 ≤ H) (sz : t < m)
    (pcs : Pieces t D) (v : Speed t D) (w : 3*t ≤ 2*H + 1) :
    addedEdges narrowActive (S ∪ both H D) =
      both H (addedEdges (cornerActive m) (cornerBoundary m ∪ D)) := by
  change uncrossed (Free narrowActive (S ∪ both H D)) =
    both H (uncrossed (Free (cornerActive m) (cornerBoundary m ∪ D)))
  rw [s.free sz (by omega) pcs (v.interior w)]
  exact both_uncrossed (build_pieces sz pcs) (on_side sz pcs v w (by omega))

lemma next_subset (a : Mask) (E : Net) : addedEdges a E ⊆ Free a E := filter_subset _ _

lemma advance (sz : t < m) (pcs : Pieces t D) (v : Speed t D) :
    let D' := D ∪ addedEdges (cornerActive m) (cornerBoundary m ∪ D)
    Pieces (t+1) D' ∧ Speed (t+1) D' := by
  constructor
  · intro e he
    rcases mem_union.mp he with h|h
    · exact pcs.step _ h
    · exact build_pieces sz pcs _ (next_subset _ _ h)
  · intro p u h
    rcases near_union.mp h with h|h
    · have b := v _ _ h
      omega
    · exact free_speed sz pcs v _ _ (near_mono (next_subset _ _) h)

/-- At time t, the two copies have disjoint edges. Their last points
may be on the axis. We keep all old edges, including those no longer incident to
a live tip. -/
theorem Shell.history (s : Shell H S) (hp : 2 ≤ H) (sz : t ≤ m) (w : 3*t ≤ 2*H + 4) :
    ∃ D, Pieces t D ∧ Speed t D ∧
      (step narrowActive)^[t] S = S ∪ both H D ∧
      (step (cornerActive m))^[t] (cornerBoundary m) = cornerBoundary m ∪ D := by
  induction t with
  | zero =>
    refine ⟨∅,?_,?_,?_,?_⟩
    · intro e he
      simp at he
    · intro p u h
      simp [near_iff] at h
    · simp [both,replica]
    · simp
  | succ t ih =>
    have a : t < m := by omega
    have w' : 3*t ≤ 2*H + 1 := by omega
    obtain ⟨D,pcs,v,r,l⟩ := ih (by omega) (by omega)
    let F := addedEdges (cornerActive m) (cornerBoundary m ∪ D)
    have b := advance a pcs v
    refine ⟨D ∪ F,b.1,b.2,?_,?_⟩
    · rw [Function.iterate_succ_apply',r,step,s.next hp a pcs v w',both_union,union_assoc]
    · rw [Function.iterate_succ_apply',l,step,union_assoc]

/-- Equality of the complete layers, including the final layer of the
window. Both copies are related to the corner by grid isometries. -/
theorem Shell.layers (s : Shell H S) (hp : 2 ≤ H) (sz : t < m) (w : 3*t ≤ 2*H + 1) :
    let F := addedEdges (cornerActive m) ((step (cornerActive m))^[t] (cornerBoundary m))
    addedEdges narrowActive ((step narrowActive)^[t] S) = both H F ∧
    (both H F).card = 2*F.card := by
  obtain ⟨D,pcs,v,r,l⟩ := s.history hp sz.le (by omega)
  dsimp only
  rw [r,l,s.next hp sz pcs v w]
  refine ⟨rfl,both_card (t:=t+1) ?_ ?_⟩
  · exact fun _ he => build_pieces sz pcs _ (next_subset _ _ he)
  · exact fun _ _ h => on_side sz pcs v w (by omega) _ _ (near_mono (next_subset _ _) h)

theorem Shell.count (s : Shell H S) (hp : 2 ≤ H) (sz : t < m) (w : 3*t ≤ 2*H + 1) :
    (addedEdges narrowActive ((step narrowActive)^[t] S)).card = 2 * cornerCountWith m (t+1) := by
  obtain ⟨a,c⟩ := s.layers hp sz w
  rw [a]
  exact c

end ForkCorner
