import OMAStatements.S_oeis_a194697
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Tauto

/-!
Local geometry for the D-toothpick corner, using the unmodified definitions
of OEIS A194697. Candidates are described by the ordered triple consisting
of the predecessor, the exposed endpoint, and the proposed successor.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

abbrev Net := Finset Edge
abbrev Mask := Point → Bool

def ht (p : Point) : ℤ := p.1 + p.2

def box (t : ℕ) (p : Point) : Prop :=
  -(t : ℤ) ≤ p.1 ∧ p.1 ≤ t ∧ -(t : ℤ) ≤ p.2 ∧ p.2 ≤ t

def Adj (p q : Point) : Prop :=
  p ≠ q ∧ p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 ∧ p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1

def Reach (p : Point) : Prop := p = (0,0) ∨ 0 < ht p

def Near (E : Net) (p u : Point) : Prop := u ∈ neighbors E p

def Turn (u p q : Point) : Prop :=
  (q.1 - p.1, q.2 - p.2) ∈ branchDirs (p.1 - u.1, p.2 - u.2)

def Allowed (E : Net) (e : Edge) : Prop :=
  e ∉ E ∧ ¬(isDiag e = true ∧ oppDiag e ∈ E)

def Offer (a : Mask) (E : Net) (u p q : Point) : Prop :=
  a p = true ∧ neighbors E p = {u} ∧ Turn u p q ∧ Allowed E (mkEdge p q)

def Free (a : Mask) (E : Net) : Net :=
  (rawCandidates a E).filter (fun e => e ∉ E ∧ ¬(isDiag e = true ∧ oppDiag e ∈ E))

lemma box_mono {s t : ℕ} {p : Point} (h : box s p) (st : s ≤ t) : box t p := by
  unfold box at *
  omega

lemma adj_symm {p q : Point} (h : Adj p q) : Adj q p := by
  unfold Adj at *
  exact ⟨Ne.symm h.1, by omega⟩

lemma box_step {t : ℕ} {p q : Point} (b : box t p) (s : Adj p q) :
    box (t+1) q := by
  unfold box at *
  unfold Adj at s
  omega

lemma turn_step {u p q : Point} (a : Adj p u) (b : Turn u p q) : Adj p q := by
  simp only [Adj, ne_eq, Prod.ext_iff] at a ⊢
  unfold Turn branchDirs at b
  split at b
  · simp at b
    omega
  split at b <;> simp at b <;> omega

lemma edge_cases (p q : Point) :
    mkEdge p q = (p,q) ∨ mkEdge p q = (q,p) := by
  unfold mkEdge
  split <;> simp

lemma edge_comm (p q : Point) : mkEdge p q = mkEdge q p := by
  unfold mkEdge
  split <;> split <;> simp only [Prod.ext_iff] <;> omega

lemma edge_eq (p q r s : Point) :
    mkEdge p q = mkEdge r s ↔ (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  constructor
  · intro h
    rcases edge_cases p q with a|a <;> rcases edge_cases r s with b|b <;>
      rw [a,b] at h <;> simp only [Prod.mk.injEq] at h <;> tauto
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact edge_comm _ _

lemma edge_norm (p q : Point) :
    mkEdge (mkEdge p q).1 (mkEdge p q).2 = mkEdge p q := by
  rcases edge_cases p q with h|h <;> rw [h] <;> dsimp
  · exact h
  · exact (edge_comm _ _).trans h

lemma edge_diag (p q : Point) :
    isDiag (mkEdge p q) = true ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  rcases edge_cases p q with h|h <;> rw [h] <;> simp [isDiag, ne_comm]

lemma edge_cross (p q : Point) :
    oppDiag (mkEdge p q) = mkEdge (p.1,q.2) (q.1,p.2) := by
  rcases edge_cases p q with h|h <;> rw [h]
  · rfl
  · exact edge_comm _ _

lemma near_iff {S : Net} {p u : Point} :
    Near S p u ↔ (p,u) ∈ S ∨ (u,p) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨r,s⟩,he,eq⟩ := mem_image.mp (show u ∈ neighbors S p from h)
    simp only [mem_filter] at he
    rcases he with ⟨mem,rfl|rfl⟩
    · simp at eq
      subst u
      exact .inl mem
    · split at eq
      · dsimp at *
        subst_vars
        exact .inr mem
      · dsimp at eq
        subst u
        exact .inr mem
  · rintro (h|h)
    · exact mem_image.mpr ⟨(p,u), mem_filter.mpr ⟨h,.inl rfl⟩, by simp⟩
    · refine mem_image.mpr ⟨(u,p), mem_filter.mpr ⟨h,.inr rfl⟩, ?_⟩
      by_cases a : u = p <;> simp [a]

lemma edge_near {S : Net} {p u : Point} (h : mkEdge p u ∈ S) : Near S p u := by
  apply near_iff.mpr
  rcases edge_cases p u with a|a <;> rw [a] at h <;> tauto

lemma near_union {S T : Net} {p u : Point} :
    Near (S ∪ T) p u ↔ Near S p u ∨ Near T p u := by
  simp only [near_iff,mem_union]
  tauto

lemma near_symm {S : Net} {p u : Point} (a : Near S p u) : Near S u p := by
  rw [near_iff] at *
  tauto

lemma near_mono {S T : Net} {p u : Point} (sub : S ⊆ T) (a : Near S p u) :
    Near T p u := by
  rw [near_iff] at *
  exact Or.imp (@sub _) (@sub _) a

lemma near_single {S : Net} {p u : Point} :
    neighbors S p = {u} ↔ ∀ w, Near S p w ↔ w = u := by
  simp only [Near, Finset.ext_iff,mem_singleton]

lemma Offer.touch {a : Mask} {S : Net} {u p q : Point} (o : Offer a S u p q) :
    Near S p u := (near_single.mp o.2.1 u).mpr rfl

lemma offer_back {a : Mask} {S T : Net} {u p q w : Point}
    (sub : S ⊆ T) (o : Offer a T u p q) (h : Near S p w) : Offer a S u p q := by
  have eq := (near_single.mp o.2.1 w).mp (near_mono sub h)
  subst w
  exact ⟨o.1,near_single.mpr (fun z =>
    ⟨fun hz => (near_single.mp o.2.1 z).mp (near_mono sub hz), fun e => e.symm ▸ h⟩),
    o.2.2.1,fun he => o.2.2.2.1 (sub he),fun ⟨d,hc⟩ => o.2.2.2.2 ⟨d,sub hc⟩⟩

lemma free_iff {a : Mask} {S : Net} {e : Edge} :
    e ∈ Free a S ↔ ∃ u p q, Offer a S u p q ∧ e = mkEdge p q := by
  constructor
  · intro h
    obtain ⟨raw,ok⟩ := mem_filter.mp h
    obtain ⟨p,_,pt⟩ := mem_biUnion.mp raw
    dsimp only at pt
    split at pt
    · rename_i g
      obtain ⟨u,near,hu⟩ := mem_biUnion.mp pt
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hu
      refine ⟨u,p,(p.1+d.1,p.2+d.2),⟨g.2,?_,?_,ok⟩,rfl⟩
      · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr near) (by simp [g.1])).symm
      · simpa [Turn] using List.mem_toFinset.mp hd
    · simp at pt
  · rintro ⟨u,p,q,⟨act,nbr,turn,ok⟩,rfl⟩
    refine mem_filter.mpr ⟨?_,ok⟩
    apply mem_biUnion.mpr
    have adj : Near S p u := (near_single.mp nbr u).mpr rfl
    refine ⟨p,?_,?_⟩
    · rcases near_iff.mp adj with h|h
      · exact mem_biUnion.mpr ⟨(p,u),h,by simp⟩
      · exact mem_biUnion.mpr ⟨(u,p),h,by simp⟩
    · dsimp only
      rw [if_pos ⟨by simp [nbr],act⟩]
      refine mem_biUnion.mpr ⟨u,adj,mem_image.mpr ⟨_,List.mem_toFinset.mpr turn,?_⟩⟩
      simp

end ForkCorner
