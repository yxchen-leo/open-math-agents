import CornerWall

/-!
A direction-sensitive propagation bound. Each turn changes axial edges
into diagonals or diagonals into axial edges. Charging one unit for an
axial incoming edge gives a single inequality valid at both parities.
The predicted window is from ckpxgfnksd-max, comment 7603214726.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def inward (p : Point) : ℤ := p.2 - p.1

def charge (p u : Point) : ℤ := if p.1 = u.1 ∨ p.2 = u.2 then 1 else 0

def Speed (t : ℕ) (D : Net) : Prop :=
  ∀ p u, Near D p u → 2 * inward p + charge p u ≤ 3*(t:ℤ) - 3

def Interior (H : ℕ) (D : Net) : Prop :=
  ∀ p u, Near D p u → inward p < H

def OneSide (H : ℕ) (D : Net) : Prop :=
  ∀ p u, Near D p u → inward p ≤ H ∧ (inward p < H ∨ inward u < H)

lemma charge_symm (p u : Point) : charge p u = charge u p := by
  simp only [charge, eq_comm]

lemma turn_cost {u p q : Point} (s : Adj p u) (a : Turn u p q) :
    2 * inward q + charge q p ≤ 2 * inward p + charge p u + 3 := by
  unfold Turn branchDirs at a
  simp only [Adj,ne_eq,Prod.ext_iff] at s
  unfold inward charge
  split at a
  · simp at a
    split <;> split <;> omega
  split at a <;> simp at a <;> split <;> split <;> omega

lemma root_cost {q : Point} (a : Turn (-1,0) (0,0) q) :
    2 * inward q + charge q (0,0) ≤ 0 ∧ 2 * inward (0,0) + charge (0,0) q ≤ 0 := by
  change (q.1 - 0,q.2 - 0) ∈ [(1,1),(1,-1)] at a
  simp only [List.mem_cons] at a
  simp only [inward,charge]
  rcases a with h|h|h
  · have h₁ : q.1 - 0 = 1 := congrArg Prod.fst h
    have h₂ : q.2 - 0 = 1 := congrArg Prod.snd h
    split <;> split <;> omega
  · have h₁ : q.1 - 0 = 1 := congrArg Prod.fst h
    have h₂ : q.2 - 0 = -1 := congrArg Prod.snd h
    split <;> split <;> omega
  · cases h

lemma speed_at {t m : ℕ} {D : Net} {u p q : Point}
    (sz : t < m) (pcs : Pieces t D) (v : Speed t D)
    (o : Offer (cornerActive m) (cornerBoundary m ∪ D) u p q) :
    2 * inward q + charge q p ≤ 3*((t+1:ℕ):ℤ) - 3 ∧
    2 * inward p + charge p q ≤ 3*((t+1:ℕ):ℤ) - 3 := by
  rcases near_union.mp o.touch with h|h
  · have z := wall_only o h
    subst p
    have eq := near_single.mp (wall_tip (m:=m) (by omega)) u |>.mp h
    subst u
    have b := root_cost o.2.2.1
    omega
  · have b := turn_cost (pcs.near h).2.2 o.2.2.1
    have c := v _ _ h
    have d : charge p q ≤ 1 := by unfold charge; split <;> omega
    have a : 0 ≤ charge p u := by unfold charge; split <;> omega
    omega

lemma near_free {a : Mask} {E : Net} {p q : Point} (h : Near (Free a E) p q) :
    ∃ u, Offer a E u p q ∨ Offer a E u q p := by
  have mem : mkEdge p q ∈ Free a E := by
    rcases near_iff.mp h with h|h
    · obtain ⟨u,x,y,o,e⟩ := free_iff.mp h
      exact free_iff.mpr ⟨u,x,y,o,by simpa only [← e] using edge_norm x y⟩
    · rw [edge_comm]
      obtain ⟨u,x,y,o,e⟩ := free_iff.mp h
      exact free_iff.mpr ⟨u,x,y,o,by simpa only [← e] using edge_norm x y⟩
  obtain ⟨u,x,y,o,g⟩ := free_iff.mp mem
  rcases (edge_eq _ _ _ _).mp g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨u,by tauto⟩

lemma free_speed {t m : ℕ} {D : Net} (sz : t < m) (pcs : Pieces t D) (v : Speed t D) :
    Speed (t+1) (Free (cornerActive m) (cornerBoundary m ∪ D)) := by
  intro p q h
  obtain ⟨u,o|o⟩ := near_free h
  · exact (speed_at sz pcs v o).2
  · exact (speed_at sz pcs v o).1

lemma Speed.interior {t H : ℕ} {D : Net} (v : Speed t D) (w : 3*t ≤ 2*H + 1) :
    Interior H D := by
  intro p u h
  have b := v p u h
  unfold charge at b
  split at b <;> omega

lemma on_side {t m H : ℕ} {D : Net} (sz : t < m) (pcs : Pieces t D)
    (v : Speed t D) (w : 3*t ≤ 2*H + 1) (hp : 0 < H) :
    OneSide H (Free (cornerActive m) (cornerBoundary m ∪ D)) := by
  intro p q h
  have b := free_speed sz pcs v p q h
  have b' : inward p ≤ H := by
    unfold charge at b
    split at b <;> omega
  refine ⟨b',?_⟩
  have src {u p q : Point} (o : Offer (cornerActive m) (cornerBoundary m ∪ D) u p q) :
      inward p < H := by
    rcases near_union.mp o.touch with a|a
    · rw [wall_only o a]
      simp [inward,hp]
    · exact v.interior w _ _ a
  obtain ⟨u,a|a⟩ := near_free h
  · exact .inl (src a)
  · exact .inr (src a)

end ForkCorner
