import NarrowLimit
import DyadicBridge
import DyadicImport
import StairWitness

/-!
The final statements. All twelve A194443 proof leaves and six reduction
nodes have been linked in DyadicImport. No original solution theorem
from either statement file is used as a premise.
-/

open OMA.S_oeis_a194697
namespace ForkCorner

theorem all_faces : DyadicFaces := of_rows DyadicImport.H1 DyadicImport.H2

theorem exact_rows (k : ℕ) : narrowCount (2^(k+4)) = 2^(k+4) :=
  Nat.le_antisymm ((reset_iff_upper (k+3)).mp (all_faces k)) (dyadic_lower (k+3))

theorem dyadic_window (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (w : 3*n ≤ 2^k+4) :
    narrowCount (2^k+n) = 2 * cornerCount n :=
  window ForkCorner.all_faces k n hk hn w

theorem adaptive_window (k m n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (mm : 0 < m)
    (w : 3*n ≤ 2^k+4) (z : 3*n ≤ 4*m+10) :
    narrowCount (2^k+n) = 2 * cornerCountWith m n :=
  adaptive ForkCorner.all_faces k m n hk hn mm w z

theorem first_deficit (k : ℕ) (hk : 2 ≤ k) :
    narrowCount (2^k+(width k+1)) < 2*cornerCount (width k+1) :=
  strict_loss ForkCorner.all_faces k hk

theorem maximal_window (k n : ℕ) (hk : 2 ≤ k) :
    (∀ j : ℕ, 1 ≤ j → j ≤ n → narrowCount (2^k+j) = 2*cornerCount j) ↔
      n ≤ width k :=
  prefix_iff ForkCorner.all_faces k n hk

theorem always_clear (m : ℕ) : CornerClear m :=
  independent_clear m

theorem crest (m t : ℕ) (a : t < m) :
    neighbors ((step (cornerActive m))^[t] (cornerBoundary m)) (walk t) = {predPoint t} :=
  walk_exposed (always_clear m) a

theorem best_stair_constant (c : ℕ) :
    (∀ m n : ℕ, 0 < m → 3*n ≤ 4*m+c → cornerCountWith m n = cornerCount n) ↔ c ≤ 10 := by
  constructor
  · intro f
    by_contra h
    have e := f 4 9 (by decide) (by omega)
    rw [stair_witness.1,stair_witness.2] at e
    contradiction
  · exact fun h m n hm hz => shorter_staircase m n hm (by omega)

end ForkCorner

theorem OMA.solution : type_of% @OMA.S_oeis_a194697.main :=
  ForkCorner.stabilization ForkCorner.all_faces

#print axioms ForkCorner.corner_unobstructed
#print axioms ForkCorner.narrow_unobstructed
#print axioms ForkCorner.shell_of_reset
#print axioms ForkCorner.all_faces
#print axioms ForkCorner.lamp_full
#print axioms ForkCorner.odd_row
#print axioms ForkCorner.axial_row
#print axioms ForkCorner.dyadic_lower
#print axioms ForkCorner.reset_iff_upper
#print axioms ForkCorner.loss_from_row
#print axioms ForkCorner.from_row
#print axioms ForkCorner.from_counts
#print axioms ForkCorner.from_eventual
#print axioms ForkCorner.exact_rows
#print axioms ForkCorner.Shell.layers
#print axioms ForkCorner.stair_layer
#print axioms ForkCorner.shorter_staircase
#print axioms ForkCorner.stair_witness
#print axioms ForkCorner.small_four
#print axioms ForkCorner.small_eight
#print axioms ForkCorner.dyadic_window
#print axioms ForkCorner.adaptive_window
#print axioms ForkCorner.first_deficit
#print axioms ForkCorner.maximal_window
#print axioms ForkCorner.always_clear
#print axioms ForkCorner.crest
#print axioms ForkCorner.best_stair_constant
#print axioms OMA.solution
