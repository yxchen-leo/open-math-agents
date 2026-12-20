import CornerTransfer

/-!
The finite length of the initialized staircase. For any m ≥ 1 and
3 n ≤ 4 m + 10 the prescribed corner and the m-stair corner have
the same entire n-th layer, possibly well after tick m.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def Covered (m : ℕ) (D : Net) : Prop :=
  ∀ p u, Near D p u → ht p ≤ 0 → inward p ≤ 2*(m:ℤ)

variable {t m l : ℕ} {D : Net} {u p q : Point}

lemma low_end (pos : 0 < ht p) (adj : Adj p q) (top : ht q ≤ 0)
    (a : inward p ≤ 2*(m:ℤ)) : inward q ≤ 2*(m:ℤ) := by
  unfold ht at pos top
  unfold inward at a ⊢
  unfold Adj at adj
  omega

lemma controlled (sz : t < l) (pcs : Pieces t D) (v : Speed t D) (w : 3*t ≤ 4*m + 4)
    (o : Offer (cornerActive l) (cornerBoundary l ∪ D) u p q) :
    (ht p ≤ 0 → inward p ≤ 2*(m:ℤ)) ∧ (ht q ≤ 0 → inward q ≤ 2*(m:ℤ)) := by
  have r := local_source sz pcs o
  rcases r.2.1 with z|z
  · subst p
    have a := r.2.2.1
    have n : Near (cornerBoundary l) (0,0) (-1,0) :=
      (near_single.mp (wall_tip (by omega)) _).mpr rfl
    have eq := (near_single.mp o.2.1 _).mp (near_union.mpr (.inl n))
    have b := o.2.2.1
    rw [← eq] at b
    have c := (root_cost b).1
    have d : 0 ≤ charge q (0,0) := by unfold charge; split <;> omega
    simp only [inward] at c ⊢
    omega
  · have nd : Near D p u := (near_union.mp o.touch).resolve_left
      (fun h => (not_lt_of_ge (wall_low h).1) z)
    have pc := v p u nd
    have b : inward p ≤ 2*(m:ℤ) := by
      unfold charge at pc
      split at pc <;> omega
    exact ⟨fun _ => b,fun a => low_end z r.2.2.1 a b⟩

lemma Covered.next (cv : Covered m D) (sz : t < l) (pcs : Pieces t D)
    (v : Speed t D) (w : 3*t ≤ 4*m + 4) :
    Covered m (D ∪ addedEdges (cornerActive l) (cornerBoundary l ∪ D)) := by
  intro p q h
  rcases near_union.mp h with n|n
  · exact cv p q n
  obtain ⟨u,a|a⟩ := near_free (near_mono (next_subset _ _) n)
  · exact (controlled sz pcs v w a).1
  · exact (controlled sz pcs v w a).2

lemma short_reach (pcs : Pieces t D) (cv : Covered m D)
    (o : Offer (cornerActive m) (cornerBoundary m ∪ D) u p q) : Reach p := by
  by_cases hit : ∃ w, Near (cornerBoundary m) p w
  · exact .inl (wall_only o hit.choose_spec)
  right
  have n := (near_union.mp o.touch).resolve_left (fun e => hit ⟨_,e⟩)
  have lo' := (pcs.near n).2.1
  by_contra z
  have h := cv p u n (le_of_not_gt z)
  have side : p ≠ hi m ∧ p.1 ≤ 2*p.2 := of_decide_eq_true o.1
  let i := p.2.toNat
  simp only [ne_eq,Prod.ext_iff,hi] at side
  unfold ht at lo' z
  unfold inward at h
  have a : i < m := by dsimp [i]; omega
  have pos : p = hi i ∨ p = lo i := by
    simp only [Prod.ext_iff,hi,lo,i]
    omega
  rcases pos with e|e
  · exact hit ⟨_,e.symm ▸ wall_left a⟩
  · exact hit ⟨_,e.symm ▸ wall_up a⟩

lemma at_stair (lm : 0 < l) (mm : 0 < m) (a : Reach p) :
    Near (cornerBoundary l) p u ↔ Near (cornerBoundary m) p u := by
  rcases a with z|z
  · rw [z,near_single.mp (wall_tip lm),near_single.mp (wall_tip mm)]
  · exact ⟨fun h => False.elim ((not_lt_of_ge (wall_low h).1) z),
           fun h => False.elim ((not_lt_of_ge (wall_low h).1) z)⟩

lemma adapt_offer (lm : 0 < l) (mm : 0 < m) (a : Reach p)
    (o : Offer (cornerActive l) (cornerBoundary l ∪ D) u p q) :
    Offer (cornerActive m) (cornerBoundary m ∪ D) u p q := by
  have old (v : Point) := at_stair (u:=v) lm mm a
  have compatible : neighbors (cornerBoundary m ∪ D) p = {u} := by
    apply near_single.mpr
    intro v
    rw [near_union,← old,← near_union]
    exact near_single.mp o.2.1 v
  have active : p ≠ hi m := by
    rcases a with z|z
    · simp [z,hi,mm.ne']
    · rintro rfl
      simp [ht,hi] at z
  refine ⟨decide_eq_true ⟨active,(of_decide_eq_true o.1 :
    p ≠ hi l ∧ p.1 ≤ 2*p.2).2⟩,compatible,o.2.2.1,?_,?_⟩
  · intro he
    rcases mem_union.mp he with h|h
    · have ll := (old q).mpr (edge_near h)
      have el : mkEdge p q ∈ cornerBoundary l := by
        obtain ⟨i,d,A⟩ := wall_side ll
        apply wall_iff.mpr
        refine ⟨i,d,?_⟩
        rcases A with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inl rfl
        · exact .inl (edge_comm _ _)
        · exact .inr rfl
        · exact .inr (edge_comm _ _)
      exact o.2.2.2.1 (mem_union_left _ el)
    · exact o.2.2.2.1 (mem_union_right _ h)
  · rintro ⟨d,he⟩
    rcases mem_union.mp he with h|h
    · apply wall_no_diag h
      rw [edge_cross,edge_diag]
      rw [edge_diag] at d
      exact ⟨d.1,Ne.symm d.2⟩
    · exact o.2.2.2.2 ⟨d,mem_union_right _ h⟩

lemma shorter_step (mm : 0 < m) (sz : t < l) (pcs : Pieces t D) (cv : Covered m D) :
    addedEdges (cornerActive m) (cornerBoundary m ∪ D) =
      addedEdges (cornerActive l) (cornerBoundary l ∪ D) := by
  have eq : Free (cornerActive m) (cornerBoundary m ∪ D) =
      Free (cornerActive l) (cornerBoundary l ∪ D) := by
    ext e
    rw [free_iff,free_iff]
    constructor
    · rintro ⟨u,p,q,o,rfl⟩
      exact ⟨_,_,_,adapt_offer mm (by omega) (short_reach pcs cv o) o,rfl⟩
    · rintro ⟨u,p,q,o,rfl⟩
      exact ⟨_,_,_,adapt_offer (by omega) mm (local_source sz pcs o).2.1 o,rfl⟩
  exact congrArg uncrossed eq

theorem common_growth (mm : 0 < m) (sz : t ≤ l) (w : 3*t ≤ 4*m + 7) :
    ∃ D, Pieces t D ∧ Speed t D ∧ Covered m D ∧
      (step (cornerActive m))^[t] (cornerBoundary m) = cornerBoundary m ∪ D ∧
      (step (cornerActive l))^[t] (cornerBoundary l) = cornerBoundary l ∪ D := by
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
    · simp
  | succ t ih =>
    have a : t < l := by omega
    obtain ⟨D,pcs,v,cv,r,h⟩ := ih (by omega) (by omega)
    have b := advance a pcs v
    refine ⟨_,b.1,b.2,cv.next a pcs v (by omega),?_,?_⟩
    · rw [Function.iterate_succ_apply',r,step,shorter_step mm a pcs cv,union_assoc]
    · rw [Function.iterate_succ_apply',h,step,union_assoc]

theorem stair_layer (mm : 0 < m) (sz : t < l) (w : 3*t ≤ 4*m + 7) :
    addedEdges (cornerActive m) ((step (cornerActive m))^[t] (cornerBoundary m)) =
    addedEdges (cornerActive l) ((step (cornerActive l))^[t] (cornerBoundary l)) := by
  obtain ⟨D,pcs,_,cv,r,h⟩ := common_growth mm sz.le w
  rw [r,h]
  exact shorter_step mm sz pcs cv

theorem shorter_staircase (m n : ℕ) (mm : 0 < m) (w : 3*n ≤ 4*m + 10) :
    cornerCountWith m n = cornerCount n := by
  cases n with
  | zero => rfl
  | succ t =>
    exact congrArg Finset.card (stair_layer (l:=t+1+1) (t:=t) mm (by omega) (by omega))

end ForkCorner
