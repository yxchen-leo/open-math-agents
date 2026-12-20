import CornerCharts

/-!
A shell is an old graph which has filled its top two levels with the
staircase, has the two prescribed tips, and has no other free proposals.
The interior is otherwise arbitrary. In particular we do not prescribe
the ages or directions of its individual edges.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

structure Shell (H : ℕ) (S : Net) : Prop where
  upper : ∀ p u, Near S p u → ht p ≤ 3*(H:ℤ)
  below : ∀ e ∈ S, isDiag e = true → ht e.1 < 3*(H:ℤ) ∧ ht e.2 < 3*(H:ℤ)
  tip : ∀ b, neighbors S (pl H b (0,0)) = {pl H b (-1,0)}
  wall : ∀ b i, i < H → Near S (pl H b (hi i)) (pl H b (lo i))
  only : ∀ u p q, Offer narrowActive S u p q → ∃ b, p = pl H b (0,0)

def Scope (t H : ℕ) (p : Point) : Prop := box t p ∧ Reach p ∧ inward p < H

lemma Scope.zero {t H : ℕ} (hp : 0 < H) : Scope t H (0,0) := by
  simp [Scope,box,Reach,inward,hp]

variable {H t m : ℕ} {S D : Net} {p u q : Point} {b : Bool}

lemma Shell.cover (s : Shell H S) (st : t < H) (a : box t p)
    (side : p.1 ≤ 2*p.2) (low : -1 ≤ ht p) (top : ht p ≤ 0) :
    ∃ w, Near S (pl H b p) w := by
  let i := p.2.toNat
  unfold box at a
  unfold ht at low top
  have a' : i < H := by dsimp [i]; omega
  have h : p = hi i ∨ p = lo i := by
    simp only [Prod.ext_iff,hi,lo,i]
    omega
  rcases h with h|h
  · rw [h]
    exact ⟨_,s.wall b i a'⟩
  · rw [h]
    exact ⟨_,near_symm (s.wall b i a')⟩

lemma corner_scope (sz : t < m) (st : t < H) (pcs : Pieces t D) (h : Interior H D)
    (o : Offer (cornerActive m) (cornerBoundary m ∪ D) u p q) : Scope t H p := by
  rcases near_union.mp o.touch with a|a
  · rw [wall_only o a]
    exact Scope.zero (by omega)
  · have e := local_source sz pcs o
    exact ⟨e.1,e.2.1,h p u a⟩

lemma Shell.global_scope (s : Shell H S) (st : t < H) (pcs : Pieces t D)
    (h : Interior H D) (o : Offer narrowActive (S ∪ both H D) u p q) :
    ∃ b x, p = pl H b x ∧ Scope t H x := by
  have old {w} (a : Near S p w) : ∃ b x, p = pl H b x ∧ Scope t H x := by
    obtain ⟨c,eq⟩ := s.only u p q (offer_back subset_union_left o a)
    exact ⟨c,_,eq,Scope.zero (by omega)⟩
  rcases near_union.mp o.touch with n|n
  · exact old n
  obtain ⟨c,x,y,eq,_,n'⟩ := both_near.mp n
  have b' := pcs.near n'
  by_cases a : 0 < ht x
  · exact ⟨c,x,eq,b'.1,.inr a,h x y n'⟩
  · have ax := o.1
    rw [eq] at ax
    have active := (pl_active c st st b'.1).mp ax
    have side := (of_decide_eq_true active : x ≠ hi H ∧ x.1 ≤ 2*x.2).2
    obtain ⟨w,hw⟩ := s.cover (b:=c) st b'.1 side b'.2.1 (le_of_not_gt a)
    exact old (eq.symm ▸ hw)

lemma Shell.near (s : Shell H S) (sz : t < m) (h : Interior H D) (a : Scope t H p) :
    Near (S ∪ both H D) (pl H b p) (pl H b u) ↔ Near (cornerBoundary m ∪ D) p u := by
  rw [near_union,near_union,near_inside h a.2.2.le]
  have old : Near S (pl H b p) (pl H b u) ↔ Near (cornerBoundary m) p u := by
    rcases a.2.1 with z|z
    · rw [z,near_single.mp (s.tip b),near_single.mp (wall_tip (by omega)),pl_inj]
    · constructor
      · intro n
        have le := s.upper _ _ n
        rw [pl_ht] at le
        omega
      · intro n
        have le := (wall_low n).1
        omega
  rw [old]

lemma Shell.single (s : Shell H S) (sz : t < m) (h : Interior H D) (a : Scope t H p) :
    neighbors (S ∪ both H D) (pl H b p) = {pl H b u} ↔
      neighbors (cornerBoundary m ∪ D) p = {u} := by
  rw [near_single,near_single]
  constructor
  · intro f w
    simpa only [s.near sz h a,pl_inj] using f (pl H b w)
  · intro f w
    obtain ⟨x,rfl⟩ := pl_onto H b w
    rw [s.near sz h a,pl_inj]
    exact f x

lemma no_return (n : p ≠ u) (a : Turn u p q) : q ≠ u := by
  rintro rfl
  simp only [ne_eq,Prod.ext_iff] at n
  unfold Turn branchDirs at a
  split at a
  · simp at a
    omega
  split at a <;> simp at a <;> omega

lemma no_repeat {E : Net} (one : neighbors E p = {u}) (ne : q ≠ u) :
    mkEdge p q ∉ E :=
  fun h => ne ((near_single.mp one q).mp (edge_near h))

lemma corner_adj (pcs : Pieces t D) (one : neighbors (cornerBoundary m ∪ D) p = {u}) :
    Adj p u := by
  rcases near_union.mp ((near_single.mp one u).mpr rfl) with h|h
  · exact (wall_low h).2
  · exact (pcs.near h).2.2

lemma turn_high (sz : t < m) (pcs : Pieces t D) (a : Scope t H p)
    (one : neighbors (cornerBoundary m ∪ D) p = {u}) (v : Turn u p q) :
    0 ≤ ht p + ht q := by
  rcases a.2.1 with z|z
  · subst p
    have n : Near (cornerBoundary m) (0,0) (-1,0) :=
      (near_single.mp (wall_tip (by omega)) _).mpr rfl
    have eq := (near_single.mp one _).mp (near_union.mpr (.inl n))
    rw [← eq] at v
    change (q.1 - 0,q.2 - 0) ∈ [(1,1),(1,-1)] at v
    simp only [List.mem_cons] at v
    simp only [ht]
    rcases v with g|g|g
    · have h₁ : q.1 - 0 = 1 := congrArg Prod.fst g
      have h₂ : q.2 - 0 = 1 := congrArg Prod.snd g
      omega
    · have h₁ : q.1 - 0 = 1 := congrArg Prod.fst g
      have h₂ : q.2 - 0 = -1 := congrArg Prod.snd g
      omega
    · cases g
  · have e := turn_step (corner_adj pcs one) v
    unfold Adj at e
    unfold ht at *
    omega

lemma Shell.no_old_cross (s : Shell H S) (z : 0 ≤ ht p + ht q)
    (d : isDiag (mkEdge p q) = true) :
    oppDiag (mkEdge (pl H b p) (pl H b q)) ∉ S := by
  intro g
  rw [← tr_mk,tr_cross,edge_cross,tr_mk] at g
  have t' := (tr_diag H b (mkEdge (p.1,q.2) (q.1,p.2))).mpr (by
    rw [edge_diag] at d ⊢
    exact ⟨d.1,Ne.symm d.2⟩)
  rw [tr_mk] at t'
  have w := s.below _ g t'
  rcases edge_cases (pl H b (p.1,q.2)) (pl H b (q.1,p.2)) with r|r <;>
    rw [r] at w <;> simp only [pl_ht] at w <;> unfold ht at * <;> omega

lemma Shell.allowed (s : Shell H S) (sz : t < m) (pcs : Pieces t D)
    (h : Interior H D) (a : Scope t H p) (one : neighbors (cornerBoundary m ∪ D) p = {u})
    (v : Turn u p q) :
    Allowed (S ∪ both H D) (mkEdge (pl H b p) (pl H b q)) ↔
    Allowed (cornerBoundary m ∪ D) (mkEdge p q) := by
  have adj := corner_adj pcs one
  have n := no_return adj.1 v
  have ng : pl H b q ≠ pl H b u := fun eq => n (pl_inj.mp eq)
  have ug := no_repeat ((s.single sz h a).mpr one) ng
  have ul := no_repeat one n
  have dg := tr_diag H b (mkEdge p q)
  rw [tr_mk] at dg
  simp only [Allowed,ug,ul,not_false_eq_true,true_and,dg]
  by_cases d : isDiag (mkEdge p q) = true
  · have dn : isDiag (oppDiag (mkEdge p q)) = true := by
      rw [edge_cross,edge_diag]
      rw [edge_diag] at d
      exact ⟨d.1,Ne.symm d.2⟩
    have ds : oppDiag (mkEdge (pl H b p) (pl H b q)) ∉ S :=
      s.no_old_cross (turn_high sz pcs a one v) d
    have dl : oppDiag (mkEdge p q) ∉ cornerBoundary m := fun x => wall_no_diag x dn
    have inside : inward (p.1,q.2) ≤ H := by
      have l := a.2.2
      have r := turn_step adj v
      unfold Adj at r
      simp only [inward] at *
      omega
    simp only [mem_union,ds,dl,false_or]
    rw [← tr_mk,tr_cross,edge_cross,tr_mk,mem_inside pcs h inside]
  · simp [d]

lemma Shell.offer (s : Shell H S) (sz : t < m) (st : t < H) (pcs : Pieces t D)
    (h : Interior H D) (a : Scope t H p) :
    Offer narrowActive (S ∪ both H D) (pl H b u) (pl H b p) (pl H b q) ↔
    Offer (cornerActive m) (cornerBoundary m ∪ D) u p q := by
  unfold Offer
  rw [pl_active b sz st a.1,s.single sz h a]
  by_cases one : neighbors (cornerBoundary m ∪ D) p = {u}
  · rw [pl_turn H b (corner_adj pcs one).1]
    by_cases v : Turn u p q
    · rw [s.allowed sz pcs h a one v]
    · simp [v]
  · simp [one]

lemma Shell.free (s : Shell H S) (sz : t < m) (st : t < H) (pcs : Pieces t D)
    (h : Interior H D) :
    Free narrowActive (S ∪ both H D) =
      both H (Free (cornerActive m) (cornerBoundary m ∪ D)) := by
  ext e
  constructor
  · intro he
    obtain ⟨u,p,q,o,rfl⟩ := free_iff.mp he
    obtain ⟨c,x,rfl,a⟩ := s.global_scope st pcs h o
    obtain ⟨y,rfl⟩ := pl_onto H c u
    obtain ⟨z,rfl⟩ := pl_onto H c q
    have l := (s.offer sz st pcs h a).mp o
    exact mem_both.mpr ⟨c,_,free_iff.mpr ⟨y,x,z,l,rfl⟩,tr_mk _ _ _ _⟩
  · intro he
    obtain ⟨c,f,hf,rfl⟩ := mem_both.mp he
    obtain ⟨u,p,q,o,rfl⟩ := free_iff.mp hf
    have a := corner_scope sz st pcs h o
    exact free_iff.mpr ⟨_,_,_,(s.offer (b:=c) sz st pcs h a).mpr o,tr_mk _ _ _ _⟩

end ForkCorner
