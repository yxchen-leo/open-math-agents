import NarrowFace

/-!
The leading row of the narrow process. An integer index on a slant row
lets the Pascal recurrence treat the two ends without special rules.
The proofs here use only the A194697 graph, including its original filter.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def lamp : ℕ → ℤ → Prop
  | 0, j => j = 0
  | a+1, j => ¬ (lamp a j ↔ lamp a (j-1))

lemma lamp_range (a : ℕ) (j : ℤ) (h : lamp a j) : 0 ≤ j ∧ j ≤ a := by
  induction a generalizing j with
  | zero => simp only [lamp] at h; omega
  | succ a ih =>
    by_contra e
    apply h
    exact ⟨fun b => by have := ih _ b; omega, fun b => by have := ih _ b; omega⟩

lemma lamp_double (a : ℕ) (j : ℤ) :
    (lamp (2*a) (2*j) ↔ lamp a j) ∧ ¬lamp (2*a) (2*j+1) := by
  induction a generalizing j with
  | zero => simp only [lamp]; omega
  | succ a ih =>
    have h := ih j
    have g := ih (j-1)
    rw [show 2*(a+1)=2*a+1+1 by omega]
    simp only [lamp,show 2*j+1-1 = 2*j by omega,
      show 2*j-1 = 2*(j-1)+1 by omega,show 2*(j-1)+1-1 = 2*(j-1) by omega]
    tauto

lemma lamp_twice (a : ℕ) (j : ℤ) :
    (lamp (2*a+1) (2*j) ↔ lamp a j) ∧ (lamp (2*a+1) (2*j+1) ↔ lamp a j) := by
  have h := lamp_double a j
  have g := lamp_double a (j-1)
  simp only [lamp,show 2*j+1-1 = 2*j by omega,show 2*j-1 = 2*(j-1)+1 by omega]
  tauto

theorem lamp_full (k : ℕ) (j : ℤ) (lo : 0 ≤ j) (hi : j < ((2^k : ℕ) : ℤ)) :
    lamp (2^k-1) j := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero] at hi
    simp only [pow_zero,Nat.sub_self,lamp]
    omega
  | succ k ih =>
    have p : 0 < (2:ℕ)^k := Nat.pow_pos (by decide)
    rw [pow_succ] at hi
    rw [pow_succ,show (2:ℕ)^k*2-1=2*(2^k-1)+1 by omega]
    have h := lamp_twice (2^k-1) (j/2)
    have g := ih (j/2) (by omega) (by omega)
    rcases show j=2*(j/2) ∨ j=2*(j/2)+1 by omega with e|e
    · exact e.symm ▸ (h.1.mpr g)
    · exact e.symm ▸ (h.2.mpr g)

def tip (a : ℕ) (j : ℤ) : Point := ((a:ℤ)+1+j,2*(a:ℤ)+1-j)
def land (a : ℕ) (j : ℤ) : Point := ((a:ℤ)+1+j,2*(a:ℤ)+2-j)
def southwest (p : Point) : Point := (p.1-1,p.2-1)

lemma tip_active {a : ℕ} {j : ℤ} (h : lamp a j) : narrowActive (tip a j) = true := by
  have b := lamp_range a j h
  simp only [narrowActive,decide_eq_true_eq,tip,ne_eq,Prod.mk.injEq]
  omega

lemma land_active {a : ℕ} {j : ℤ} (h : lamp a j ∨ lamp a (j-1)) :
    narrowActive (land a j) = true := by
  simp only [narrowActive,decide_eq_true_eq,land,ne_eq,Prod.mk.injEq]
  rcases h with h|h <;> have b := lamp_range a _ h <;> omega

lemma new_high {t : ℕ} {p q : Point} (bound : (3*((t:ℤ)+1)+1)/2 < ht q) :
    Near (narrowGraph (t+1)) q p ↔ ∃ u, Offer narrowActive (narrowGraph t) u p q := by
  rw [narrow_succ,step,near_union]
  constructor
  · rintro (a|a)
    · exact False.elim (not_lt_of_ge (narrow_bound _ _ _ a) bound)
    obtain ⟨u,h|h⟩ := near_free (near_mono (next_subset _ _) a)
    · exact False.elim (not_lt_of_ge (narrow_bound _ _ _ h.touch) bound)
    · exact ⟨u,h⟩
  · rintro ⟨u,h⟩
    right
    rw [show addedEdges narrowActive (narrowGraph t) = Free narrowActive (narrowGraph t)
        from narrow_unobstructed t]
    exact near_symm (edge_near (free_iff.mpr ⟨u,p,q,h,rfl⟩))

lemma above_allowed {t : ℕ} {p q : Point} (h : ht p = (3*((t:ℤ)+1)+1)/2)
    (x : p.1 ≤ q.1) (y : p.2 ≤ q.2) (b : p ≠ q) :
    Allowed (narrowGraph t) (mkEdge p q) := by
  constructor
  · intro m
    have r := narrow_bound _ _ _ (near_symm (edge_near m))
    simp only [ne_eq, Prod.ext_iff, ht] at *
    omega
  · rintro ⟨d,m⟩
    rw [edge_diag] at d
    rw [edge_cross] at m
    have r := narrow_bound _ _ _ (edge_near m)
    simp only [ht] at *
    omega

lemma high_axis {a : ℕ} {u p q : Point} (o : Offer narrowActive (narrowGraph (2*a)) u p q)
    (z : ht q = 3*(a:ℤ)+3) :
    ht p = 3*(a:ℤ)+2 ∧ (q = p+(0,1) ∨ q = p+(1,0)) := by
  have b := narrow_bound _ _ _ o.touch
  obtain ⟨e,s,_⟩ := narrow_phase (2*a) _ _ _ o
  have g := turn_step e o.2.2.1
  have l := flip_axis e o.2.2.1
  simp only [Axial,Adj,ht,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at *
  omega

lemma high_diag {a : ℕ} {u p q : Point} (o : Offer narrowActive (narrowGraph (2*a+1)) u p q)
    (z : ht q = 3*(a:ℤ)+5) : p = southwest q := by
  have b := narrow_bound _ _ _ o.touch
  have e := (narrow_phase (2*a+1) _ _ _ o).1
  have g := turn_step e o.2.2.1
  simp only [Adj,ht,southwest,Prod.ext_iff] at *
  omega

end ForkCorner
