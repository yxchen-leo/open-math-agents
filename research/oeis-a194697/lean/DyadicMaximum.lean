import CornerLoss
import DyadicWindow

/-!
The exact maximal prefix of the dyadic row. We prove strict loss
without needing the exact count of all contacts.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def width (k : ℕ) : ℕ := (2^k+4)/3

lemma two_residue (k : ℕ) : 2^k % 3 = 1 ∨ 2^k % 3 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

theorem width_formula (k : ℕ) (hk : 1 ≤ k) : width k = 2*((2^k+5)/6) := by
  cases k with
  | zero => omega
  | succ k =>
    have h := two_residue k
    rw [width,pow_succ]
    omega

variable (reset : DyadicFaces)
include reset

theorem large_loss (k : ℕ) :
    narrowCount (2^(k+4) + (width (k+4)+1)) < 2*cornerCount (width (k+4)+1) := by
  let H : ℕ := 2^(k+3)
  have big : 8 ≤ H := by
    exact dyadic_size k
  let j := (H-1)/3
  have r : H % 3 = 1 ∨ H % 3 = 2 := two_residue _
  have a : H = 3*j+1 ∨ H = 3*j+2 := by dsimp [j]; omega
  have l : width (k+4) = 2*j+2 := by
    rw [width,show (2:ℕ)^(k+4) = 2*H from pow_succ' _ _]
    omega
  have st : 2*j+2 < H := by omega
  rw [l,row_count _ _ (Nat.pow_pos (by decide : 0 < (2:ℕ)))]
  exact (dyadic_shell reset k).first_loss (by change 2 ≤ H; omega) st
    (m:=2*j+3+1) (by omega) a (independent_clear _)

theorem strict_loss (k : ℕ) (hk : 2 ≤ k) :
    narrowCount (2^k+(width k+1)) < 2*cornerCount (width k+1) := by
  by_cases a : 4 ≤ k
  · obtain ⟨j,rfl⟩ := (show ∃ j : ℕ, k = j+4 from ⟨k-4,by omega⟩)
    exact large_loss reset _
  rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
  · change narrowCount 7 < 2*cornerCount 3
    have p : cornerCount 3 = 4 := by decide +kernel
    rw [small_four.2.2,p]
    decide
  · change narrowCount 13 < 2*cornerCount 5
    have p : cornerCount 5 = 8 := by decide +kernel
    rw [small_eight.2.2.2.2,p]
    decide

theorem prefix_iff (k n : ℕ) (hk : 2 ≤ k) :
    (∀ j : ℕ, 1 ≤ j → j ≤ n → narrowCount (2^k+j) = 2*cornerCount j) ↔
      n ≤ width k := by
  constructor
  · intro h
    by_contra a
    have low := strict_loss reset _ hk
    exact (ne_of_lt low) (h _ (by omega) (by omega))
  · intro h j hj b
    unfold width at h
    exact window reset _ _ hk hj (by omega)

end ForkCorner
