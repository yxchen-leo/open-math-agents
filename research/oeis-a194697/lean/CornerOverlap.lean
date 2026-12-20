import CornerIndependence

/-!
The first interaction. Past the disjoint regime we only need an
inclusion of proposals. A global offer can be pulled back to one
corner, even if the other copy touches the source. Thus a single
common proposed edge suffices for strict loss when the corner is clear.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

variable {H t m : ℕ} {S D F : Net} {u p q : Point} {b : Bool}

lemma Shell.trace_source (s : Shell H S) (st : t < H) (pcs : Pieces t D)
    (o : Offer narrowActive (S ∪ both H D) u p q) :
    ∃ b x, p = pl H b x ∧ box t x ∧ Reach x ∧ (x = (0,0) ∨ ∃ y, Near D x y) := by
  have old {w} (a : Near S p w) :
      ∃ b x, p = pl H b x ∧ box t x ∧ Reach x ∧ (x = (0,0) ∨ ∃ y, Near D x y) := by
    obtain ⟨c,eq⟩ := s.only u p q (offer_back subset_union_left o a)
    exact ⟨c,_,eq,by simp [box],.inl rfl,.inl rfl⟩
  rcases near_union.mp o.touch with n|n
  · exact old n
  obtain ⟨c,x,y,eq,_,n'⟩ := both_near.mp n
  have a := pcs.near n'
  by_cases z : 0 < ht x
  · exact ⟨c,x,eq,a.1,.inr z,.inr ⟨_,n'⟩⟩
  · have ax := o.1
    rw [eq] at ax
    have active := (pl_active c st st a.1).mp ax
    have side := (of_decide_eq_true active : x ≠ hi H ∧ x.1 ≤ 2*x.2).2
    obtain ⟨w,hw⟩ := s.cover (b:=c) st a.1 side a.2.1 (le_of_not_gt z)
    exact old (eq.symm ▸ hw)

lemma Shell.pull (s : Shell H S) (st : t < H) (sz : t < m) (pcs : Pieces t D)
    (o : Offer narrowActive (S ∪ both H D) (pl H b u) (pl H b p) (pl H b q))
    (boxp : box t p) (reach : Reach p) (src : p = (0,0) ∨ ∃ y, Near D p y) :
    Offer (cornerActive m) (cornerBoundary m ∪ D) u p q := by
  have inject (v : Point) (h : Near (cornerBoundary m ∪ D) p v) : v = u := by
    apply pl_inj (H:=H) (b:=b) |>.mp
    apply (near_single.mp o.2.1 _).mp
    rw [near_union] at h ⊢
    rcases h with h|h
    · rcases reach with z|z
      · left
        subst p
        have g := (near_single.mp (wall_tip (by omega)) v).mp h
        exact (near_single.mp (s.tip b) _).mpr (congrArg _ g)
      · exact False.elim ((not_lt_of_ge (wall_low h).1) z)
    · exact .inr (both_near.mpr ⟨b,p,v,rfl,rfl,h⟩)
  have witness : ∃ v, Near (cornerBoundary m ∪ D) p v := by
    rcases src with a|⟨y,a⟩
    · subst p
      exact ⟨(-1,0),near_union.mpr (.inl ((near_single.mp (wall_tip (by omega)) _).mpr rfl))⟩
    · exact ⟨y,near_union.mpr (.inr a)⟩
  have one : neighbors (cornerBoundary m ∪ D) p = {u} := by
    obtain ⟨y,hy⟩ := witness
    have g := inject y hy
    subst y
    exact near_single.mpr (fun v => ⟨inject v,fun h => h.symm ▸ hy⟩)
  have n := (corner_adj pcs one).1
  have turn := (pl_turn H b n).mp o.2.2.1
  refine ⟨(pl_active b sz st boxp).mp o.1,one,turn,no_repeat one (no_return n turn),?_⟩
  rintro ⟨d,h⟩
  rcases mem_union.mp h with h|h
  · apply wall_no_diag h
    rw [edge_cross,edge_diag]
    rw [edge_diag] at d
    exact ⟨d.1,Ne.symm d.2⟩
  · apply o.2.2.2.2
    rw [← tr_mk,tr_diag,tr_cross]
    exact ⟨d,mem_union_right _ (mem_both.mpr ⟨b,_,h,rfl⟩)⟩

lemma Shell.subset (s : Shell H S) (st : t < H) (sz : t < m) (pcs : Pieces t D) :
    addedEdges narrowActive (S ∪ both H D) ⊆
      both H (Free (cornerActive m) (cornerBoundary m ∪ D)) := by
  intro e he
  obtain ⟨u,p,q,o,rfl⟩ := free_iff.mp (next_subset _ _ he)
  obtain ⟨c,x,rfl,a,z,d⟩ := s.trace_source st pcs o
  obtain ⟨y,rfl⟩ := pl_onto H c u
  obtain ⟨w,rfl⟩ := pl_onto H c q
  have l := s.pull st sz pcs o a z d
  exact mem_both.mpr ⟨c,_,free_iff.mpr ⟨y,x,w,l,rfl⟩,tr_mk _ _ _ _⟩

lemma one_overlap {e : Edge} (he : e ∈ F) (common : tr H false e = tr H true e) :
    (both H F).card < 2*F.card := by
  have a : tr H false e ∈ replica H false F ∩ replica H true F :=
    mem_inter.mpr ⟨mem_image.mpr ⟨e,he,rfl⟩,mem_image.mpr ⟨e,he,common.symm⟩⟩
  have pos := card_pos.mpr ⟨_,a⟩
  have b (c : Bool) : (replica H c F).card ≤ F.card := card_image_le
  have g := card_union_add_card_inter (replica H false F) (replica H true F)
  unfold both
  have bl := b false
  have br := b true
  omega

end ForkCorner
