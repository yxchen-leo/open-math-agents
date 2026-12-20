import CornerGeometry

/-!
A finite staircase. Its interior is inert, including every point of the
two boundary levels in the reachable side of a growing corner.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def hi (i : ℕ) : Point := (-(i:ℤ),i)
def lo (i : ℕ) : Point := (-(i:ℤ)-1,i)

lemma wall_iff {m : ℕ} {e : Edge} : e ∈ cornerBoundary m ↔
    ∃ i : ℕ, i < m ∧ (e = mkEdge (hi i) (lo i) ∨ e = mkEdge (lo i) (hi (i+1))) := by
  simp only [cornerBoundary,mem_biUnion,mem_range,mem_insert,mem_singleton]
  have eq (i : ℕ) : hi (i+1) = (-(i:ℤ)-1,(i:ℤ)+1) := by
    simp only [hi,Prod.mk.injEq]
    omega
  simp only [eq]
  rfl

lemma wall_left {i m : ℕ} (a : i < m) : Near (cornerBoundary m) (hi i) (lo i) :=
  edge_near (wall_iff.mpr ⟨i,a,.inl rfl⟩)

lemma wall_up {i m : ℕ} (a : i < m) : Near (cornerBoundary m) (lo i) (hi (i+1)) :=
  edge_near (wall_iff.mpr ⟨i,a,.inr rfl⟩)

lemma wall_side {m : ℕ} {p u : Point} (h : Near (cornerBoundary m) p u) :
    ∃ i : ℕ, i < m ∧
      ((p = hi i ∧ u = lo i) ∨ (p = lo i ∧ u = hi i) ∨
       (p = lo i ∧ u = hi (i+1)) ∨ (p = hi (i+1) ∧ u = lo i)) := by
  have mem : mkEdge p u ∈ cornerBoundary m := by
    rcases near_iff.mp h with h|h <;>
      obtain ⟨i,a,g⟩ := wall_iff.mp h <;>
      apply wall_iff.mpr <;> refine ⟨i,a,?_⟩
    · rcases g with g|g
      · exact .inl (by simpa only [← g] using edge_norm (hi i) (lo i))
      · exact .inr (by simpa only [← g] using edge_norm (lo i) (hi (i+1)))
    · rw [edge_comm]
      rcases g with g|g
      · exact .inl (by simpa only [← g] using edge_norm (hi i) (lo i))
      · exact .inr (by simpa only [← g] using edge_norm (lo i) (hi (i+1)))
  obtain ⟨i,a,g⟩ := wall_iff.mp mem
  simp only [edge_eq] at g
  exact ⟨i,a,by tauto⟩

lemma wall_low {m : ℕ} {p u : Point} (h : Near (cornerBoundary m) p u) :
    ht p ≤ 0 ∧ Adj p u := by
  obtain ⟨i,_,a⟩ := wall_side h
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [ht,Adj,hi,lo,ne_eq,Prod.ext_iff] <;> omega

lemma wall_no_diag {m : ℕ} {e : Edge} (a : e ∈ cornerBoundary m) :
    isDiag e ≠ true := by
  intro hd
  obtain ⟨i,_,rfl|rfl⟩ := wall_iff.mp a <;>
    rw [edge_diag] at hd <;> simp only [hi,lo] at hd <;> omega

lemma wall_tip {m : ℕ} (a : 0 < m) :
    neighbors (cornerBoundary m) (0,0) = {(-1,0)} := by
  apply near_single.mpr
  intro u
  constructor
  · intro n
    obtain ⟨i,_,h⟩ := wall_side n
    simp only [hi,lo,Prod.ext_iff] at *
    omega
  · rintro rfl
    exact wall_left (i:=0) a

lemma wall_covers {m t : ℕ} {p : Point} (sz : t < m) (b : box t p)
    (side : p.1 ≤ 2*p.2) (low : -1 ≤ ht p) (top : ht p ≤ 0) :
    ∃ u, Near (cornerBoundary m) p u := by
  let i := p.2.toNat
  unfold box at b
  unfold ht at low top
  have a : i < m := by dsimp [i]; omega
  have h : p = hi i ∨ p = lo i := by
    simp only [Prod.ext_iff,hi,lo,i]
    omega
  rcases h with h|h
  · rw [h]
    exact ⟨_,wall_left a⟩
  · rw [h]
    exact ⟨_,wall_up a⟩

lemma wall_only {m : ℕ} {D : Net} {p u q w : Point}
    (o : Offer (cornerActive m) (cornerBoundary m ∪ D) u p q)
    (hit : Near (cornerBoundary m) p w) : p = (0,0) := by
  have act : p ≠ hi m := (of_decide_eq_true o.1 : p ≠ hi m ∧ p.1 ≤ 2*p.2).1
  have unique {z} (h : Near (cornerBoundary m) p z) : z = u :=
    (near_single.mp o.2.1 z).mp (near_union.mpr (.inl h))
  have tie {z z'} (h : Near (cornerBoundary m) p z)
      (h' : Near (cornerBoundary m) p z') : z = z' := (unique h).trans (unique h').symm
  obtain ⟨i,a,h⟩ := wall_side hit
  have high (j : ℕ) (jm : j ≤ m) (eq : p = hi j) : p = (0,0) := by
    cases j with
    | zero => simpa [hi] using eq
    | succ j =>
      have b : j+1 < m := by
        by_contra h
        have : j+1 = m := by omega
        rw [this] at eq
        exact act eq
      have same : lo j = lo (j+1) :=
        tie (eq.symm ▸ near_symm (wall_up (i:=j) (by omega))) (eq.symm ▸ wall_left b)
      simp [lo] at same
  have bottom (eq : p = lo i) : p = (0,0) := by
    have same : hi i = hi (i+1) :=
      tie (eq.symm ▸ near_symm (wall_left a)) (eq.symm ▸ wall_up a)
    simp [hi] at same
  rcases h with h|h|h|h
  · exact high i a.le h.1
  · exact bottom h.1
  · exact bottom h.1
  · exact high (i+1) a h.1

structure Piece (t : ℕ) (e : Edge) : Prop where
  norm : mkEdge e.1 e.2 = e
  adj : Adj e.1 e.2
  left : box t e.1
  right : box t e.2
  lowL : -1 ≤ ht e.1
  lowR : -1 ≤ ht e.2

def Pieces (t : ℕ) (D : Net) : Prop := ∀ e ∈ D, Piece t e

lemma Pieces.step {t : ℕ} {D : Net} (a : Pieces t D) : Pieces (t+1) D := by
  intro e he
  have h := a e he
  exact ⟨h.norm,h.adj,box_mono h.left (by omega),box_mono h.right (by omega),h.lowL,h.lowR⟩

lemma Pieces.near {t : ℕ} {D : Net} {p u : Point} (a : Pieces t D)
    (h : Near D p u) : box t p ∧ -1 ≤ ht p ∧ Adj p u := by
  rcases near_iff.mp h with h|h
  · exact ⟨(a _ h).left,(a _ h).lowL,(a _ h).adj⟩
  · exact ⟨(a _ h).right,(a _ h).lowR,adj_symm (a _ h).adj⟩

lemma local_source {t m : ℕ} {D : Net} {u p q : Point}
    (sz : t < m) (pcs : Pieces t D)
    (o : Offer (cornerActive m) (cornerBoundary m ∪ D) u p q) :
    box t p ∧ Reach p ∧ Adj p q ∧ -1 ≤ ht q ∧ (p = (0,0) → 0 ≤ ht q) := by
  have s : Adj p u := by
    rcases near_union.mp o.touch with h|h
    · exact (wall_low h).2
    · exact (pcs.near h).2.2
  have a := turn_step s o.2.2.1
  have root (h : p = (0,0)) : 0 ≤ ht q := by
    have z : Near (cornerBoundary m) (0,0) (-1,0) :=
      (near_single.mp (wall_tip (by omega)) _).mpr rfl
    subst p
    have eq := (near_single.mp o.2.1 _).mp (near_union.mpr (.inl z))
    have g := o.2.2.1
    rw [← eq] at g
    change (q.1 - 0,q.2 - 0) ∈ [(1,1),(1,-1)] at g
    simp only [List.mem_cons] at g
    unfold ht
    rcases g with g|g|g
    · have h₁ : q.1 - 0 = 1 := congrArg Prod.fst g
      have h₂ : q.2 - 0 = 1 := congrArg Prod.snd g
      omega
    · have h₁ : q.1 - 0 = 1 := congrArg Prod.fst g
      have h₂ : q.2 - 0 = -1 := congrArg Prod.snd g
      omega
    · cases g
  refine ⟨?_,?_,a,?_,root⟩
  · rcases near_union.mp o.touch with h|h
    · rw [wall_only o h]
      simp [box]
    · exact (pcs.near h).1
  · by_cases hit : ∃ w, Near (cornerBoundary m) p w
    · exact .inl (wall_only o hit.choose_spec)
    · right
      have hd := (near_union.mp o.touch).resolve_left (fun h => hit ⟨_,h⟩)
      have v := pcs.near hd
      have side := (of_decide_eq_true o.1 : p ≠ hi m ∧ p.1 ≤ 2*p.2).2
      exact lt_of_not_ge (fun h => hit (wall_covers sz v.1 side v.2.1 h))
  · by_cases hit : ∃ w, Near (cornerBoundary m) p w
    · exact le_trans (by decide : (-1:ℤ) ≤ 0) (root (wall_only o hit.choose_spec))
    · have hd := (near_union.mp o.touch).resolve_left (fun h => hit ⟨_,h⟩)
      have v := pcs.near hd
      have side := (of_decide_eq_true o.1 : p ≠ hi m ∧ p.1 ≤ 2*p.2).2
      have pos : 0 < ht p := lt_of_not_ge (fun h => hit (wall_covers sz v.1 side v.2.1 h))
      unfold ht at *
      unfold Adj at a
      omega

lemma build_pieces {t m : ℕ} {D : Net} (sz : t < m) (pcs : Pieces t D) :
    Pieces (t+1) (Free (cornerActive m) (cornerBoundary m ∪ D)) := by
  intro e he
  obtain ⟨u,p,q,o,rfl⟩ := free_iff.mp he
  obtain ⟨b,r,a,l,_⟩ := local_source sz pcs o
  have b' := box_step b a
  have b'' := box_mono b (Nat.le_succ _)
  have l' : -1 ≤ ht p := by
    rcases r with r|r
    · rw [r]; decide
    · omega
  rcases edge_cases p q with f|f <;> rw [f]
  · exact ⟨f,a,b'',b',l',l⟩
  · exact ⟨(edge_comm _ _).trans f,adj_symm a,b',b'',l,l'⟩

end ForkCorner
