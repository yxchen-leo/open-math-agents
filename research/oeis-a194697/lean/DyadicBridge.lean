import DyadicWindow
import OMAReductions.R_oeis_a194443_R2

/-!
This bridge needs only the two top-level edge statements of the
A194443 reduction. They are discharged in Resolution by the linked
proof tree of DoyeonKim3604, PR 263293. All parity, height and
neighbor arguments are in the independent A194697 part.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

lemma same_edge : OMA.S_oeis_a194443.mkEdge = mkEdge := by
  funext p q
  simp [OMA.S_oeis_a194443.mkEdge,OMA.S_oeis_a194443.ptLe,mkEdge]

lemma same_cross : OMA.S_oeis_a194443.oppDiag = oppDiag := by
  funext e
  rw [OMA.S_oeis_a194443.oppDiag,same_edge]
  rfl

lemma same_raw (S : Net) : OMA.S_oeis_a194443.rawCandidates S = rawCandidates narrowActive S := by
  simp only [OMA.S_oeis_a194443.rawCandidates,OMA.S_oeis_a194443.vertices,rawCandidates,narrowActive,decide_eq_true_eq,same_edge]
  rfl

lemma same_free (S : Net) : OMA.S_oeis_a194443.freeCandidates S = Free narrowActive S := by
  simp only [OMA.S_oeis_a194443.freeCandidates,Free,same_raw,same_cross]
  rfl

lemma same_step (S : Net) : OMA.S_oeis_a194443.step S = step narrowActive S := by
  simp only [OMA.S_oeis_a194443.step,OMA.S_oeis_a194443.addedEdges,step,same_free,same_cross]
  rfl

lemma seed_iter (t : ℕ) :
    (step narrowActive)^[t] narrowSeed = OMA.S_oeis_a194443.structureAt (t+1) := by
  induction t with
  | zero =>
    change narrowSeed = OMA.S_oeis_a194443.seed
    rw [OMA.S_oeis_a194443.seed,same_edge]
    rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,← same_step]
    rfl

lemma face_step (front : OMA.R_oeis_a194443_R2.H1) (behind : OMA.R_oeis_a194443_R2.H2) (k : ℕ) :
    OMA.S_oeis_a194443.addedEdges (OMA.S_oeis_a194443.structureAt (2^(k+4)-1)) = face (2^(k+3)) := by
  have hit := front.2 k
  have off := behind k 0 (by decide)
  dsimp only at hit off
  rw [if_neg (by decide : (0:ℕ) ≠ 4)] at off
  let n : ℕ := 2^(k+4)
  let L : ℕ := n+n/2-1
  let B := OMA.S_oeis_a194443.addedEdges (OMA.S_oeis_a194443.structureAt (n-1))
  let keep := fun e : Edge => ht e.1 = L ∨ ht e.2 = L
  have rest : B.filter (fun e => ¬keep e) = ∅ := off
  have all : B.filter keep = B := by
    apply filter_true_of_mem
    intro e he
    by_contra bad
    have h : e ∈ B.filter (fun f => ¬keep f) := mem_filter.mpr ⟨he,bad⟩
    rw [rest] at h
    contradiction
  have eq := all.symm.trans hit
  refine eq.trans ?_
  have big : ((2^(k+4):ℕ):ℤ) = 2*((2^(k+3):ℕ):ℤ) := by
    rw [show (2:ℕ)^(k+4) = 2*2^(k+3) from pow_succ' _ _]
    simp
  dsimp only [face,foot]
  rw [big]


theorem of_rows (front : OMA.R_oeis_a194443_R2.H1) (behind : OMA.R_oeis_a194443_R2.H2) :
    DyadicFaces := by
  intro k
  have big := dyadic_size k
  have eq : 2*2^(k+3)-2+1 = (2:ℕ)^(k+4)-1 := by
    rw [pow_succ' 2 (k+3)]
    omega
  unfold Reset narrowGraph
  rw [seed_iter,eq]
  have add : ∀ S, OMA.S_oeis_a194443.addedEdges S = addedEdges narrowActive S := by
    intro S
    simp only [OMA.S_oeis_a194443.addedEdges,addedEdges,same_free,same_cross]
    rfl
  rw [← add]
  exact face_step front behind k

end ForkCorner
