import NarrowTop

/-!
Identify the two successive extremal rows exactly. The two arrivals
at an axial site cancel for purposes of the next northeast step, since
a site with two distinct neighbors cannot make any proposal.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def OddRow (a : ℕ) : Prop := ∀ j u,
  Near (narrowGraph (2*a)) (tip a j) u ↔ lamp a j ∧ u = southwest (tip a j)

def AxRow (a : ℕ) : Prop := ∀ j u,
  Near (narrowGraph (2*a+1)) (land a j) u ↔
    (lamp a j ∧ u = tip a j) ∨ (lamp a (j-1) ∧ u = tip a (j-1))

variable {a : ℕ}

lemma OddRow.offer (row : OddRow a) {j : ℤ} (h : lamp a j) {q : Point}
    (dir : q = tip a j+(1,0) ∨ q = tip a j+(0,1)) :
    Offer narrowActive (narrowGraph (2*a)) (southwest (tip a j)) (tip a j) q := by
  refine ⟨tip_active h, near_single.mpr (fun w => by simp only [row j w, h, true_and]), ?_, ?_⟩
  · rcases dir with rfl|rfl <;> simp [Turn,southwest,branchDirs]
  · apply above_allowed
    · simp only [ht,tip]; omega
    all_goals rcases dir with rfl|rfl <;> simp [ne_eq]

lemma OddRow.axis (row : OddRow a) : AxRow a := by
  intro j u
  have top : ht (land a j) = 3*(a:ℤ)+3 := by simp only [land,ht]; omega
  rw [new_high (by omega)]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨z,dir⟩ := high_axis h top
    have touched := h.touch
    rcases dir with d|d
    · have e : u = tip a j := by
        simp only [Prod.ext_iff,land,tip,Prod.fst_add,Prod.snd_add] at d ⊢
        omega
      subst u
      exact .inl ⟨((row _ _).mp touched).1,rfl⟩
    · have e : u = tip a (j-1) := by
        simp only [Prod.ext_iff,land,tip,Prod.fst_add,Prod.snd_add] at d ⊢
        omega
      subst u
      exact .inr ⟨((row _ _).mp touched).1,rfl⟩
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact ⟨_,row.offer h (.inr (by simp [land,tip]; omega))⟩
    · exact ⟨_,row.offer h (.inl (by simp [land,tip]; omega))⟩

lemma AxRow.single (row : AxRow a) (j : ℤ) (u : Point) :
    neighbors (narrowGraph (2*a+1)) (land a j) = {u} ↔
    lamp (a+1) j ∧ ((lamp a j ∧ u = tip a j) ∨ (lamp a (j-1) ∧ u = tip a (j-1))) := by
  have different : tip a j ≠ tip a (j-1) := by
    simp only [ne_eq,tip,Prod.mk.injEq]; omega
  rw [near_single,lamp]
  constructor
  · intro h
    have part := (row j u).mp ((h u).mpr rfl)
    refine ⟨?_,part⟩
    intro same
    have both : lamp a j ∧ lamp a (j-1) := by tauto
    have e := (h _).mp ((row j _).mpr (.inl ⟨both.1,rfl⟩))
    have f := (h _).mp ((row j _).mpr (.inr ⟨both.2,rfl⟩))
    exact different (e.trans f.symm)
  · rintro ⟨one,⟨v,rfl⟩|⟨v,rfl⟩⟩ w
    · rw [row j w]
      have z : ¬lamp a (j-1) := by tauto
      simp only [v,z,true_and,false_and,or_false]
    · rw [row j w]
      have z : ¬lamp a j := by tauto
      simp only [v,z,true_and,false_and,false_or]

lemma AxRow.next (row : AxRow a) : OddRow (a+1) := by
  intro j u
  rw [show 2*(a+1)=2*a+1+1 by omega]
  have top : ht (tip (a+1) j) = 3*(a:ℤ)+5 := by
    simp only [ht,tip]; omega
  have back : southwest (tip (a+1) j) = land a j := by
    simp only [southwest,tip,land,Prod.mk.injEq]; omega
  rw [new_high (by omega),back]
  constructor
  · rintro ⟨w,h⟩
    have e := (high_diag h top).trans back
    subst u
    exact ⟨((row.single _ _).mp h.2.1).1,rfl⟩
  · rintro ⟨h,rfl⟩
    have one : lamp a j ∨ lamp a (j-1) := by rw [lamp] at h; tauto
    have act := land_active one
    have g : Allowed (narrowGraph (2*a+1)) (mkEdge (land a j) (tip (a+1) j)) := by
      apply above_allowed <;> simp only [ht,land,tip,ne_eq,Prod.mk.injEq] <;> omega
    rcases one with o|o
    · refine ⟨tip a j,act,(row.single _ _).mpr ⟨h,.inl ⟨o,rfl⟩⟩,?_,g⟩
      have p : ((land a j).1-(tip a j).1,(land a j).2-(tip a j).2) = ((0,1) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      have q : ((tip (a+1) j).1-(land a j).1,(tip (a+1) j).2-(land a j).2) = ((1,1) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      rw [Turn,p,q]; decide
    · refine ⟨tip a (j-1),act,(row.single _ _).mpr ⟨h,.inr ⟨o,rfl⟩⟩,?_,g⟩
      have p : ((land a j).1-(tip a (j-1)).1,(land a j).2-(tip a (j-1)).2) = ((1,0) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      have q : ((tip (a+1) j).1-(land a j).1,(tip (a+1) j).2-(land a j).2) = ((1,1) : Point) := by
        simp only [land,tip,Prod.mk.injEq]; omega
      rw [Turn,p,q]; decide

theorem odd_row (a : ℕ) : OddRow a := by
  induction a with
  | zero =>
    intro j u
    change Near narrowSeed (tip 0 j) u ↔ _
    rw [near_iff]
    simp only [tip,narrowSeed,mkEdge,mem_singleton,lamp,southwest]
    split_ifs <;> simp only [Prod.ext_iff] <;> omega
  | succ a ih => exact ih.axis.next

theorem axial_row (a : ℕ) : AxRow a := (odd_row a).axis

end ForkCorner
