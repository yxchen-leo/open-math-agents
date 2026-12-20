import CornerOverlap

/-!
A distinguished path along the highest reachable horizontal line.
It starts with NE, N and continues with NW, N in pairs. At every
stage the chosen point has only one predecessor. We do not have to
classify all the other points of the moving front.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def walk : ℕ → Point
  | 0 => (0,0)
  | t+1 => (1-((t/2:ℕ):ℤ), (t:ℤ)+1)

def predPoint : ℕ → Point
  | 0 => (-1,0)
  | t+1 => walk t

def Axial (p u : Point) : Prop := p.1 = u.1 ∨ p.2 = u.2

def Top (t : ℕ) (D : Net) : Prop :=
  ∀ p u, Near D p u → p.2 = t → (Axial p u ↔ t%2 = 0)

def CornerClear (m : ℕ) : Prop :=
  ∀ t, t < m →
    let E := (step (cornerActive m))^[t] (cornerBoundary m)
    addedEdges (cornerActive m) E = Free (cornerActive m) E

variable {t m : ℕ} {D : Net} {p q u : Point}

lemma walk_y (s : ℕ) : (walk s).2 = s := by
  cases s <;> simp [walk]

lemma walk_pos (s : ℕ) : 0 < ht (walk (s+1)) := by
  simp only [walk,ht]
  omega

lemma walk_active (sz : t < m) : cornerActive m (walk t) = true := by
  cases t <;> simp only [walk,cornerActive,decide_eq_true_eq,ne_eq,Prod.ext_iff] <;> omega

lemma top_turn (a : p.2 = u.2+1) (c : q.2 = p.2+1)
    (b : (p.1=u.1 ∧ q.1=p.1-1) ∨ (p.1≠u.1 ∧ q.1=p.1)) : Turn u p q := by
  unfold Turn branchDirs
  split
  · simp
    omega
  split <;> simp <;> omega

lemma walk_turn (t : ℕ) : Turn (predPoint t) (walk t) (walk (t+1)) := by
  rcases t with _|(_|j)
  · unfold Turn; decide
  · unfold Turn; decide
  apply top_turn <;> simp only [walk,predPoint] <;> omega

lemma flip_axis (h : Adj p u) (v : Turn u p q) : Axial q p ↔ ¬Axial p u := by
  simp only [Adj,ne_eq,Prod.ext_iff] at h
  unfold Axial
  unfold Turn branchDirs at v
  split at v
  · simp at v
    omega
  split at v <;> simp at v <;> omega

lemma height_of_source (sz : t < m) (pcs : Pieces t D)
    (o : Offer (cornerActive m) (cornerBoundary m ∪ D) u p q) (y : q.2 = (t:ℤ)+1) :
    p.2 = t := by
  have a := local_source sz pcs o
  have b := a.1
  have h := a.2.2.1
  unfold box at b
  unfold Adj at h
  omega

lemma top_orientation (sz : t < m) (pcs : Pieces t D) (top : Top t D)
    (o : Offer (cornerActive m) (cornerBoundary m ∪ D) u p q) (y : q.2 = (t:ℤ)+1) :
    Axial q p ↔ (t+1)%2 = 0 := by
  have a := height_of_source sz pcs o y
  rw [flip_axis (corner_adj pcs o.2.1) o.2.2.1]
  rcases near_union.mp o.touch with n|n
  · have z := wall_only o n
    subst p
    have b := (near_single.mp (wall_tip (by omega)) _).mp n
    subst u
    have ht0 : t = 0 := by simp at a; omega
    simp [Axial,ht0]
  · rw [top _ _ n a]
    omega

lemma grow_top (sz : t < m) (pcs : Pieces t D) (top : Top t D) :
    Top (t+1) (D ∪ addedEdges (cornerActive m) (cornerBoundary m ∪ D)) := by
  intro p q h y
  rcases near_union.mp h with n|n
  · have b := (pcs.near n).1
    unfold box at b
    omega
  obtain ⟨u,o|o⟩ := near_free (near_mono (next_subset _ _) n)
  · have b := (local_source sz pcs o).1
    unfold box at b
    omega
  · exact top_orientation sz pcs top o (by omega)

lemma top_offer (pcs : Pieces t D) (act : cornerActive m p = true)
    (one : neighbors (cornerBoundary m ∪ D) p = {u}) (turn : Turn u p q)
    (y : q.2 = (t:ℤ)+1) :
    Offer (cornerActive m) (cornerBoundary m ∪ D) u p q := by
  refine ⟨act,one,turn,no_repeat one (no_return (corner_adj pcs one).1 turn),?_⟩
  rintro ⟨d,h⟩
  rcases mem_union.mp h with h|h
  · apply wall_no_diag h
    rw [edge_cross,edge_diag]
    rw [edge_diag] at d
    exact ⟨d.1,Ne.symm d.2⟩
  · rw [edge_cross] at h
    have b := (pcs.near (edge_near h)).1
    simp only [box] at b
    omega

lemma top_unique (sz : t < m) (pcs : Pieces t D) (v : Speed t D) (top : Top t D)
    (o : Offer (cornerActive m) (cornerBoundary m ∪ D) u p (walk (t+1))) : p = walk t := by
  have y : (walk (t+1)).2 = (t:ℤ)+1 := rfl
  have a := height_of_source sz pcs o y
  have edge := (local_source sz pcs o).2.2.1
  have rule := top_orientation sz pcs top o y
  have b := (local_source sz pcs o).1
  unfold box at b
  cases t with
  | zero =>
    simp only [walk,Prod.ext_iff]
    omega
  | succ t =>
    have n : Near D p u := by
      rcases near_union.mp o.touch with n|n
      · have z := wall_only o n
        rw [z] at a
        simp at a
        omega
      · exact n
    have speed := v _ _ n
    have lim : 2*inward p ≤ 3*((t+1:ℕ):ℤ)-3 := by
      unfold charge at speed
      split at speed <;> omega
    unfold inward at lim
    simp only [Axial,walk] at rule
    simp only [Adj,walk] at edge
    simp only [walk,Prod.ext_iff]
    omega

lemma expose_next (sz : t < m) (pcs : Pieces t D) (v : Speed t D) (top : Top t D)
    (one : neighbors (cornerBoundary m ∪ D) (walk t) = {predPoint t})
    (clear : addedEdges (cornerActive m) (cornerBoundary m ∪ D) =
      Free (cornerActive m) (cornerBoundary m ∪ D)) :
    neighbors (step (cornerActive m) (cornerBoundary m ∪ D)) (walk (t+1)) = {walk t} := by
  have off := top_offer pcs (walk_active sz) one (walk_turn t) rfl
  have y : (walk (t+1)).2 = (t:ℤ)+1 := rfl
  apply near_single.mpr
  intro p
  rw [step,clear,near_union]
  constructor
  · rintro (n|n)
    · rcases near_union.mp n with n|n
      · exact False.elim ((not_lt_of_ge (wall_low n).1) (walk_pos t))
      · have b := (pcs.near n).1
        unfold box at b
        omega
    · obtain ⟨u,o|o⟩ := near_free n
      · have b := (local_source sz pcs o).1
        unfold box at b
        omega
      · exact top_unique sz pcs v top o
  · rintro rfl
    exact .inr (near_symm (edge_near (free_iff.mpr ⟨_,_,_,off,rfl⟩)))

theorem walk_history (clear : CornerClear m) (sz : t ≤ m) :
    ∃ D, Pieces t D ∧ Speed t D ∧ Top t D ∧
      (step (cornerActive m))^[t] (cornerBoundary m) = cornerBoundary m ∪ D ∧
      (0 < m → neighbors (cornerBoundary m ∪ D) (walk t) = {predPoint t}) := by
  induction t with
  | zero =>
    refine ⟨∅,?_,?_,?_,?_,?_⟩
    · intro e he
      simp at he
    · intro p u h
      simp [near_iff] at h
    · intro p u h
      simp [near_iff] at h
    · simp
    · intro h
      rw [union_empty]
      exact wall_tip h
  | succ t ih =>
    obtain ⟨D,pcs,v,top,r,one⟩ := ih (by omega)
    have a : t < m := by omega
    have c := clear t a
    rw [r] at c
    have b := advance a pcs v
    refine ⟨_,b.1,b.2,grow_top a pcs top,?_,?_⟩
    · rw [Function.iterate_succ_apply',r,step,union_assoc]
    · intro mm
      have w := expose_next a pcs v top (one mm) c
      rw [step,union_assoc] at w
      exact w

theorem walk_exposed (clear : CornerClear m) (sz : t < m) :
    neighbors ((step (cornerActive m))^[t] (cornerBoundary m)) (walk t) = {predPoint t} := by
  obtain ⟨_,_,_,_,e,a⟩ := walk_history clear sz.le
  rw [e]
  exact a (by omega)

end ForkCorner
