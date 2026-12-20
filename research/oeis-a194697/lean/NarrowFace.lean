import CornerParity

/-!
This is the entire gluing argument in the original A194697 vocabulary.
A reset means exactly the two axial edges from each point of one
slant row. No assumptions about individual earlier generations enter.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def narrowGraph (t : ℕ) : Net := (step narrowActive)^[t] narrowSeed

lemma narrow_succ (t : ℕ) : narrowGraph (t+1) = step narrowActive (narrowGraph t) :=
  Function.iterate_succ_apply' _ _ _

lemma narrow_bound (t : ℕ) (p u : Point) (hit : Near (narrowGraph t) p u) :
    ht p ≤ (3*((t:ℤ)+1)+1)/2 := by
  induction t generalizing p u with
  | zero =>
    have a := near_iff.mp hit
    simp [narrowGraph,narrowSeed,mkEdge] at a
    rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  | succ t ih =>
    rw [narrow_succ] at hit
    rcases near_union.mp hit with h|h
    · have b := ih _ _ h
      omega
    obtain ⟨w,a|a⟩ := near_free (near_mono (next_subset _ _) h)
    · have b := ih _ _ a.touch
      omega
    have old := ih _ _ a.touch
    obtain ⟨s,type,_⟩ := narrow_phase t _ _ _ a
    have d := turn_step s a.2.2.1
    have turn := flip_axis s a.2.2.1
    unfold Axial at type turn
    unfold ht at *
    unfold Adj at d
    omega

/-- The last axial row at a dyadic reset. -/
def foot (H i : ℕ) : Point := ((H:ℤ)+i,2*(H:ℤ)-1-i)

def face (H : ℕ) : Net :=
  (range H).image (fun i => (foot H i,foot H i+(1,0))) ∪
  (range H).image (fun i => (foot H i,foot H i+(0,1)))

lemma face_clear {H : ℕ} {e : Edge} (h : e ∈ face H) : isDiag e ≠ true := by
  rcases mem_union.mp h with h|h <;> obtain ⟨i,_,rfl⟩ := mem_image.mp h <;>
    simp [isDiag]

lemma face_touch (H : ℕ) (b : Bool) (i : ℕ) (s : i < H) :
    Near (face H) (pl H b (hi i)) (pl H b (lo i)) := by
  apply near_iff.mpr
  right
  cases b
  · apply mem_union_left
    refine mem_image.mpr ⟨H-1-i,mem_range.mpr (by omega),?_⟩
    simp [pl,foot,lo,hi]
    omega
  · apply mem_union_right
    refine mem_image.mpr ⟨i,mem_range.mpr s,?_⟩
    simp [pl,foot,lo,hi]
    omega


lemma face_near {H : ℕ} {p u : Point} (a : Near (face H) p u) :
    ∃ i : ℕ, i < H ∧
      ((p = foot H i ∧ (u = p+(0,1) ∨ u = p+(1,0))) ∨
       (u = foot H i ∧ (p = u+(0,1) ∨ p = u+(1,0)))) := by
  rcases near_iff.mp a with a|a <;> rcases mem_union.mp a with g|g <;>
    obtain ⟨i,hi,e⟩ := mem_image.mp g <;> simp only [Prod.mk.injEq] at e <;>
    obtain ⟨rfl,rfl⟩ := e <;> exact ⟨i,mem_range.mp hi,by tauto⟩

lemma face_level {H : ℕ} {p u : Point} (a : Near (face H) p u) :
    ht p ≤ 3*(H:ℤ) ∧ ht p+ht u = 6*(H:ℤ)-1 ∧
      (H:ℤ) ≤ p.1 ∧ p.1 ≤ 2*(H:ℤ) := by
  obtain ⟨i,h,(⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩)⟩ := face_near a <;>
    simp only [ht,foot,Prod.fst_add,Prod.snd_add] <;> omega

lemma face_tip {H : ℕ} (hp : 0 < H) (b : Bool) :
    neighbors (face H) (pl H b (0,0)) = {pl H b (-1,0)} := by
  apply near_single.mpr
  intro u
  constructor
  · intro hu
    obtain ⟨i,s,data⟩ := face_near hu
    cases b <;>
      simp only [pl,foot,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Bool.false_eq_true,if_false,if_true] at data ⊢ <;>
      omega
  · rintro rfl
    simpa [hi,lo] using face_touch H b 0 hp

lemma face_two {H : ℕ} {p q : Point} (x : (H:ℤ)<p.1) (y : p.1 < 2*(H:ℤ))
    (z : ht p = 3*(H:ℤ)) (d : q = (p.1-1,p.2) ∨ q = (p.1,p.2-1)) :
    Near (face H) p q := by
  unfold ht at z
  apply near_iff.mpr
  right
  rcases d with rfl|rfl
  · apply mem_union_left
    refine mem_image.mpr ⟨(p.1-H-1).toNat,mem_range.mpr (by omega),?_⟩
    simp only [Prod.ext_iff,foot,Prod.fst_add,Prod.snd_add]
    omega
  · apply mem_union_right
    refine mem_image.mpr ⟨(p.1-H).toNat,mem_range.mpr (by omega),?_⟩
    simp only [Prod.ext_iff,foot,Prod.fst_add,Prod.snd_add]
    omega

def Reset (H : ℕ) : Prop :=
  addedEdges narrowActive (narrowGraph (2*H-2)) = face H

theorem shell_of_reset {H : ℕ} (hp : 2 ≤ H) (h : Reset H) :
    Shell H (narrowGraph (2*H-1)) := by
  let A := narrowGraph (2*H-2)
  have phase : Phase narrowActive A (2*H-2+1) := narrow_phase _
  have old (p u) (a : Near A p u) : ht p < 3*(H:ℤ) := by
    have := narrow_bound _ _ _ a
    omega
  have eq : narrowGraph (2*H-1) = step narrowActive A := by
    rw [show 2*H-1 = 2*H-2+1 by omega,narrow_succ]
  have union : step narrowActive A = A ∪ face H := congrArg (A ∪ ·) h
  rw [eq]
  constructor
  · rw [union]
    intro p u a
    rcases near_union.mp a with g|g
    · exact (old p u g).le
    · exact (face_level g).1
  · rw [union]
    intro e he d
    have a := (mem_union.mp he).resolve_right fun g => face_clear g d
    exact ⟨old _ _ (near_iff.mpr (.inl a)),old _ _ (near_iff.mpr (.inr a))⟩
  · rw [union]
    intro b
    apply near_single.mpr
    intro u
    rw [near_union,near_single.mp (face_tip (by omega : 0 < H) b)]
    refine or_iff_right ?_
    intro a
    have r := old _ _ a
    rw [pl_ht] at r
    simp [ht] at r
  · rw [union]
    exact fun b i s => near_mono subset_union_right (face_touch H b i s)
  · intro u p q o
    obtain ⟨w,last⟩ := phase.incoming o
    have f := o.touch
    rw [union] at f
    have g := (near_union.mp f).resolve_left (phase.fresh o _)
    obtain ⟨le,sum,l,r⟩ := face_level g
    have a := old _ _ last.touch
    have z : ht p = 3*(H:ℤ) := by omega
    by_cases L : p.1 = (H:ℤ)
    · refine ⟨true,?_⟩
      simp only [ht] at z
      simp [pl,Prod.ext_iff]
      omega
    by_cases R : p.1 = 2*(H:ℤ)
    · refine ⟨false,?_⟩
      simp only [ht] at z
      simp [pl,Prod.ext_iff]
      omega
    have same {v} (hv : Near (face H) p v) : v = u := by
      apply (near_single.mp o.2.1 v).mp
      rw [union]
      exact near_union.mpr (.inr hv)
    have f₁ := same (face_two (by omega) (by omega) z (.inl rfl))
    have f₂ := same (face_two (by omega) (by omega) z (.inr rfl))
    have bad := f₁.trans f₂.symm
    simp at bad

end ForkCorner
