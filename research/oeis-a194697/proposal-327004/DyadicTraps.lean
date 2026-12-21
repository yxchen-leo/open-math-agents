import Resolution

/-!
# Trapped tips in the dyadic snapshot

H1 as proposed by Qwert-ly in pull request 327004, reduction blob
28a36572806e7d2760873eb09ecd3b44fbb7301c. This local corollary
uses the linked proof of ForkCorner.all_faces.
The large A194443 input is due to DoyeonKim3604, PR 263293.
The first three scales are checked here by kernel reduction.

See the accompanying verification instructions for the pinned inputs.
-/

namespace ForkCorner
open OMA.S_oeis_a194697 Finset

/-- H1 from the proposed reduction by Qwert-ly. -/
def GoalH1 : Prop :=
  ∀ k : ℕ,
    let h : ℤ := (2 ^ k : ℕ)
    let S := (step narrowActive)^[2 ^ (k+1) - 1] narrowSeed
    ∀ v u d : Point, narrowActive v = true → neighbors S v = {u} →
      d ∈ branchDirs (v.1-u.1, v.2-u.2) →
      v ≠ (2*h,h) → v ≠ (h,2*h) →
      let e := mkEdge v (v.1+d.1, v.2+d.2)
      isDiag e = true ∧ oppDiag e ∈ S

lemma shift_not_back {v u d : Point} (turn : d ∈ branchDirs (v.1-u.1,v.2-u.2)) :
    (v.1+d.1,v.2+d.2) ≠ u := by
  rintro rfl
  unfold branchDirs at turn
  split at turn
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at turn
    omega
  · split at turn <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff] at turn <;> omega

lemma one_only (u p q : Point) (o : Offer narrowActive (narrowGraph 1) u p q) :
    p = (2,1) ∨ p = (1,2) := by
  have g := o.touch
  rw [show (1:ℕ)=0+1 by rfl,narrow_succ] at g o
  have h := (near_union.mp g).resolve_left ((narrow_phase 0).fresh o _)
  have a : Reset 1 := by unfold Reset; decide +kernel
  change addedEdges narrowActive (narrowGraph 0) = face 1 at a
  rw [a] at h
  have j := face_near h
  obtain ⟨i,hi,hu⟩ := j
  obtain ⟨w,old⟩ := (narrow_phase 0).incoming o
  have r := narrow_bound _ _ _ old.touch
  simp only [Prod.ext_iff,foot,Prod.fst_add,Prod.snd_add,ht] at hu r ⊢
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma tips_only (res : DyadicFaces) (k : ℕ) (u p q : Point)
    (o : Offer narrowActive (narrowGraph (2^(k+1)-1)) u p q) :
    let h : ℤ := (2^k:ℕ)
    p = (2*h,h) ∨ p = (h,2*h) := by
  by_cases zero : k = 0
  · subst k
    simpa using one_only u p q o
  have h : Reset (2^k) := by
    by_cases large : 3 ≤ k
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
      rw [add_comm]
      exact res j
    have tiny : k = 1 ∨ k = 2 := by omega
    rcases tiny with rfl|rfl
    · unfold Reset; decide +kernel
    · unfold Reset; decide +kernel
  have hp : 2 ≤ 2^k := by
    cases k with
    | zero => contradiction
    | succ l =>
      rw [pow_succ]
      have : 0 < (2:ℕ)^l := Nat.pow_pos (by decide)
      omega
  rw [pow_succ'] at o
  obtain ⟨b,hb⟩ := (shell_of_reset hp h).only _ _ _ o
  cases b <;> simp only [pl,Bool.false_eq_true,if_true,if_false,add_zero] at hb <;> tauto

theorem dyadic_traps (res : DyadicFaces) : GoalH1 := by
  intro k
  dsimp only
  intro v u d act sing turn right left
  let q : Point := (v.1+d.1,v.2+d.2)
  let S := narrowGraph (2^(k+1)-1)
  by_contra bad
  have safe : Allowed S (mkEdge v q) := by
    refine ⟨?_,bad⟩
    intro h
    exact shift_not_back turn ((near_single.mp sing q).mp (edge_near h))
  have vq : Turn u v q := by
    simpa only [Turn,q,add_sub_cancel_left] using turn
  exact (tips_only res k u v q ⟨act,sing,vq,safe⟩).elim right left

/-- The hypothesis in the preceding reduction is discharged by the
verified global input. -/
theorem all_dyadic_traps : GoalH1 := dyadic_traps all_faces

end ForkCorner
