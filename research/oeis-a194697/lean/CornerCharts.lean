import CornerSpeed

/-!
Place a corner at either end of a staircase. We commute these maps
with the normalization of an unoriented edge, the other diagonal of a
cell, the active-region test, and the two possible turns.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def pl (H : ℕ) (b : Bool) (p : Point) : Point :=
  if b then ((H:ℤ)+p.2,2*(H:ℤ)+p.1) else (2*(H:ℤ)+p.1,(H:ℤ)+p.2)

def tr (H : ℕ) (b : Bool) (e : Edge) : Edge := mkEdge (pl H b e.1) (pl H b e.2)

def replica (H : ℕ) (b : Bool) (D : Net) : Net := D.image (tr H b)

def both (H : ℕ) (D : Net) : Net := replica H false D ∪ replica H true D

lemma pl_inj {H : ℕ} {b : Bool} {p q : Point} : pl H b p = pl H b q ↔ p = q := by
  cases b <;> simp [pl,Prod.ext_iff,and_comm]

lemma pl_onto (H : ℕ) (b : Bool) (p : Point) : ∃ q, p = pl H b q := by
  cases b
  · refine ⟨(p.1-2*(H:ℤ),p.2-H),?_⟩
    simp [pl]
  · refine ⟨(p.2-2*(H:ℤ),p.1-H),?_⟩
    simp [pl]

lemma pl_ht (H : ℕ) (b : Bool) (p : Point) : ht (pl H b p) = 3*(H:ℤ) + ht p := by
  cases b <;> simp [ht,pl] <;> omega

lemma pl_separate {H : ℕ} {b c : Bool} {p q : Point}
    (hp : inward p ≤ H) (hq : inward q < H) (eq : pl H b p = pl H c q) :
    b = c := by
  unfold inward at *
  cases b <;> cases c <;> simp [pl] at eq ⊢ <;> omega

lemma tr_mk (H : ℕ) (b : Bool) (p q : Point) :
    tr H b (mkEdge p q) = mkEdge (pl H b p) (pl H b q) := by
  rcases edge_cases p q with h|h <;> rw [h]
  · rfl
  · exact edge_comm _ _

lemma tr_eq {H : ℕ} {b : Bool} {e f : Edge} :
    tr H b e = tr H b f ↔ mkEdge e.1 e.2 = mkEdge f.1 f.2 := by
  simp only [tr,edge_eq,pl_inj]

lemma tr_diag (H : ℕ) (b : Bool) (e : Edge) :
    isDiag (tr H b e) = true ↔ isDiag e = true := by
  rw [tr,edge_diag]
  cases b <;> simp [isDiag,pl,and_comm]

lemma tr_cross (H : ℕ) (b : Bool) (e : Edge) :
    oppDiag (tr H b e) = tr H b (oppDiag e) := by
  rw [tr,edge_cross,oppDiag,tr_mk]
  cases b
  · rfl
  · exact edge_comm _ _

lemma tr_near {H : ℕ} {b : Bool} {D : Net} {p u : Point} :
    Near (replica H b D) (pl H b p) (pl H b u) ↔ Near D p u := by
  constructor
  · intro h
    rcases near_iff.mp h with h|h <;> obtain ⟨e,he,g⟩ := mem_image.mp h <;>
      unfold tr at g <;>
      rcases edge_cases (pl H b e.1) (pl H b e.2) with a|a <;> rw [a] at g <;>
      simp only [Prod.mk.injEq,pl_inj] at g <;>
      rcases g with ⟨rfl,rfl⟩ <;> apply near_iff.mpr
    · exact .inl he
    · exact .inr he
    · exact .inr he
    · exact .inl he
  · intro h
    rcases near_iff.mp h with a|a
    · exact edge_near (mem_image.mpr ⟨_,a,rfl⟩)
    · exact near_symm (edge_near (mem_image.mpr ⟨_,a,rfl⟩))

lemma both_near {H : ℕ} {D : Net} {p u : Point} :
    Near (both H D) p u ↔ ∃ b x y, p = pl H b x ∧ u = pl H b y ∧ Near D x y := by
  constructor
  · intro h
    have one (b : Bool) (a : Near (replica H b D) p u) :
        ∃ c x y, p = pl H c x ∧ u = pl H c y ∧ Near D x y := by
      obtain ⟨x,rfl⟩ := pl_onto H b p
      obtain ⟨y,rfl⟩ := pl_onto H b u
      exact ⟨b,x,y,rfl,rfl,tr_near.mp a⟩
    rcases near_union.mp h with a|a
    · exact one false a
    · exact one true a
  · rintro ⟨b,x,y,rfl,rfl,a⟩
    cases b
    · exact near_union.mpr (.inl (tr_near.mpr a))
    · exact near_union.mpr (.inr (tr_near.mpr a))

lemma near_inside {H : ℕ} {b : Bool} {D : Net} {p u : Point}
    (h : Interior H D) (a : inward p ≤ H) :
    Near (both H D) (pl H b p) (pl H b u) ↔ Near D p u := by
  constructor
  · intro n
    obtain ⟨c,x,y,e,f,g⟩ := both_near.mp n
    have eq := pl_separate a (h x y g) e
    subst c
    rw [pl_inj] at e f
    rwa [e,f]
  · exact fun n => both_near.mpr ⟨b,p,u,rfl,rfl,n⟩

lemma mem_both {H : ℕ} {D : Net} {e : Edge} :
    e ∈ both H D ↔ ∃ b f, f ∈ D ∧ tr H b f = e := by
  simp only [both,replica,mem_union,mem_image,Bool.exists_bool]

lemma both_union (H : ℕ) (D E : Net) : both H (D ∪ E) = both H D ∪ both H E := by
  ext e
  simp only [mem_both,mem_union]
  constructor
  · rintro ⟨b,f,h|h,g⟩
    · exact .inl ⟨b,f,h,g⟩
    · exact .inr ⟨b,f,h,g⟩
  · rintro (⟨b,f,h,g⟩|⟨b,f,h,g⟩)
    · exact ⟨b,f,.inl h,g⟩
    · exact ⟨b,f,.inr h,g⟩

lemma mem_inside {t H : ℕ} {b : Bool} {D : Net} {p u : Point}
    (pcs : Pieces t D) (h : Interior H D) (a : inward p ≤ H) :
    mkEdge (pl H b p) (pl H b u) ∈ both H D ↔ mkEdge p u ∈ D := by
  constructor
  · intro he
    have n := (near_inside h a).mp (edge_near he)
    rcases near_iff.mp n with n|n
    · rw [(pcs _ n).norm]
      exact n
    · rw [edge_comm,(pcs _ n).norm]
      exact n
  · exact fun he => mem_both.mpr ⟨b,_,he,tr_mk _ _ _ _⟩

lemma both_card {H t : ℕ} {D : Net} (pcs : Pieces t D) (side : OneSide H D) :
    (both H D).card = 2*D.card := by
  have size (b : Bool) : (replica H b D).card = D.card := by
    refine card_image_of_injOn ?_
    intro e he f hf eq
    exact (pcs e he).norm.symm.trans ((tr_eq.mp eq).trans (pcs f hf).norm)
  have dis : Disjoint (replica H false D) (replica H true D) := by
    apply disjoint_left.mpr
    intro e h g
    obtain ⟨f,a,rfl⟩ := mem_image.mp h
    obtain ⟨k,c,d⟩ := mem_image.mp g
    have fk := side _ _ (near_iff.mpr (.inl a))
    have kl := (side _ _ (near_iff.mpr (.inl c))).1
    have kr := (side _ _ (near_iff.mpr (.inr c))).1
    rcases (edge_eq _ _ _ _).mp d with ⟨e₁,e₂⟩|⟨e₁,e₂⟩ <;> rcases fk.2 with z|z
    · cases pl_separate kl z e₁
    · cases pl_separate kr z e₂
    · cases pl_separate kr z e₂
    · cases pl_separate kl z e₁
  rw [both,card_union_of_disjoint dis,size,size]
  omega

lemma pl_turn {u p q : Point} (H : ℕ) (b : Bool) (ne : p ≠ u) :
    Turn (pl H b u) (pl H b p) (pl H b q) ↔ Turn u p q := by
  simp only [ne_eq,Prod.ext_iff] at ne
  cases b <;> simp [Turn,pl,branchDirs]
  split_ifs <;> simp <;> omega

lemma pl_active {H t m : ℕ} {p : Point} (b : Bool) (sz : t < m) (st : t < H)
    (a : box t p) :
    narrowActive (pl H b p) = true ↔ cornerActive m p = true := by
  unfold box at a
  cases b <;> simp [pl,narrowActive,cornerActive,Prod.ext_iff] <;> omega

end ForkCorner
