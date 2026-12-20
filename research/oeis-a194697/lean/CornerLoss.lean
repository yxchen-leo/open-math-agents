import CornerCrest

/-!
At the first layer beyond the window, one edge agrees with its
reflection as an unoriented segment. When the source is on the line
of symmetry the NE edge lies on that line. When the source is one
unit short in the transverse coordinate the NW edge is reversed.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

variable {H t m : ℕ} {S F : Net}

lemma clear_back (H : ℕ) (c : uncrossed (both H F) = both H F) : uncrossed F = F := by
  apply filter_true_of_mem
  intro e he
  rintro ⟨a,g⟩
  have h : tr H false e ∈ uncrossed (both H F) := by
    rw [c]
    exact mem_both.mpr ⟨_,_,he,rfl⟩
  apply (mem_filter.mp h).2
  rw [tr_diag,tr_cross]
  exact ⟨a,mem_both.mpr ⟨_,_,g,rfl⟩⟩

lemma Shell.clear (s : Shell H S) (hp : 2 ≤ H) (sz : t < m) (w : 3*t ≤ 2*H+1)
    (c : addedEdges narrowActive ((step narrowActive)^[t] S) =
      Free narrowActive ((step narrowActive)^[t] S)) :
    addedEdges (cornerActive m) ((step (cornerActive m))^[t] (cornerBoundary m)) =
      Free (cornerActive m) ((step (cornerActive m))^[t] (cornerBoundary m)) := by
  obtain ⟨D,pcs,v,r,l⟩ := s.history hp sz.le (by omega)
  change uncrossed (Free narrowActive _) = _ at c
  rw [r,s.free sz (by omega) pcs (v.interior w)] at c
  rw [l]
  exact clear_back H c

lemma common_choice (j H : ℕ) (a : H = 3*j+1 ∨ H = 3*j+2) :
    ∃ q, q.2 = ((2*j+2:ℕ):ℤ)+1 ∧
      Turn (predPoint (2*j+2)) (walk (2*j+2)) q ∧
      tr H false (mkEdge (walk (2*j+2)) q) = tr H true (mkEdge (walk (2*j+2)) q) := by
  let p := walk (2*j+2)
  let u := predPoint (2*j+2)
  have px : p.1 = 1-(j:ℤ) := by simp only [p,walk]; omega
  have ux : u.1 = p.1 := by simp only [p,u,predPoint,walk]; omega
  have py : p.2 = ((2*j+2:ℕ):ℤ) := walk_y _
  have uy : u.2 = p.2-1 := by simp only [p,u,predPoint,walk]; omega
  change ∃ q, q.2 = _ ∧ Turn u p q ∧ tr H false (mkEdge p q) = tr H true (mkEdge p q)
  rcases a with a|a
  · refine ⟨(p.1+1,p.2+1),by simp only [py],?_,?_⟩
    · simp [Turn,branchDirs,ux,uy]
    · rw [tr_mk,tr_mk]
      congr 1 <;> simp [pl] <;> omega
  · refine ⟨(p.1-1,p.2+1),by simp only [py],?_,?_⟩
    · exact top_turn (by omega) rfl (.inl ⟨ux.symm,rfl⟩)
    · rw [tr_mk,tr_mk,edge_comm]
      congr 1 <;> simp [pl] <;> omega

lemma crest_overlap {j : ℕ} (sz : 2*j+2 < m) (a : H = 3*j+1 ∨ H = 3*j+2)
    (cl : CornerClear m) :
    let E := (step (cornerActive m))^[2*j+2] (cornerBoundary m)
    let F := Free (cornerActive m) E
    (both H F).card < 2*F.card := by
  obtain ⟨q,y,v,eq⟩ := common_choice j H a
  obtain ⟨D,pcs,_,_,r,one⟩ := walk_history cl sz.le
  dsimp only
  rw [r]
  have off := top_offer pcs (walk_active sz) (one (by omega)) v y
  exact one_overlap (free_iff.mpr ⟨_,_,_,off,rfl⟩) eq

theorem Shell.first_loss {j : ℕ} (s : Shell H S) (hp : 2 ≤ H) (st : 2*j+2 < H)
    (sz : 2*j+2 < m) (a : H = 3*j+1 ∨ H = 3*j+2) (cl : CornerClear m) :
    (addedEdges narrowActive ((step narrowActive)^[2*j+2] S)).card <
      2*cornerCountWith m (2*j+3) := by
  obtain ⟨D,pcs,_,r,l⟩ := s.history hp sz.le (by omega)
  have c := cl _ sz
  have overlap := crest_overlap sz a cl
  change _ < 2*(addedEdges (cornerActive m)
    ((step (cornerActive m))^[2*j+2] (cornerBoundary m))).card
  rw [c,r,l]
  rw [l] at overlap
  exact lt_of_le_of_lt (card_le_card (s.subset st sz pcs)) overlap

end ForkCorner
