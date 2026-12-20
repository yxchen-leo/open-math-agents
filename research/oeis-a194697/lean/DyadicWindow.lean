import NarrowFace
import SmallRows

/-!
Uniform dyadic intervals, including their two smallest rows.
-/

open OMA.S_oeis_a194697 Finset
namespace ForkCorner

def DyadicFaces : Prop := ∀ k : ℕ, Reset (2^(k+3))

lemma dyadic_size (k : ℕ) : 8 ≤ (2:ℕ)^(k+3) :=
  Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 3 ≤ k+3)

lemma row_count (N t : ℕ) (p : 0 < N) :
    narrowCount (N + (t+1)) =
      (addedEdges narrowActive ((step narrowActive)^[t] (narrowGraph (N-1)))).card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  unfold narrowGraph
  rw [show k.succ - 1 = k by omega,← Function.iterate_add_apply,show k.succ+(t+1) = t+k+2 by omega]
  rfl

variable (reset : DyadicFaces)
include reset

theorem dyadic_shell (k : ℕ) : Shell (2^(k+3)) (narrowGraph (2^(k+4)-1)) := by
  rw [pow_succ' 2 (k+3)]
  have hp := dyadic_size k
  exact shell_of_reset (by omega) (reset k)

theorem large_row (k t : ℕ) (w : 3*t ≤ 2^(k+4) + 1) :
    narrowCount (2^(k+4)+(t+1)) = 2 * cornerCount (t+1) := by
  have hp : 2 ≤ (2:ℕ)^(k+3) := by
    have b := dyadic_size k
    omega
  rw [row_count _ _ (Nat.pow_pos (by decide : 0 < (2:ℕ)))]
  rw [show (2:ℕ)^(k+4) = 2*2^(k+3) from pow_succ' _ _] at w
  exact (dyadic_shell reset k).count hp (m:=t+1+1) (by omega) w

theorem window (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (w : 3*n ≤ 2^k+4) :
    narrowCount (2^k+n) = 2 * cornerCount n := by
  by_cases s : 4 ≤ k
  · obtain ⟨j,rfl⟩ := (show ∃ j : ℕ, k = j+4 from ⟨k-4,by omega⟩)
    obtain ⟨t,rfl⟩ := (show ∃ t : ℕ, n = t+1 from ⟨n-1,by omega⟩)
    exact large_row reset j t (by omega)
  rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
  · change 3*n ≤ 8 at w
    rcases (show n = 1 ∨ n = 2 by omega) with rfl|rfl
    · exact small_four.1
    · exact small_four.2.1
  · change 3*n ≤ 12 at w
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 by omega) with rfl|rfl|rfl|rfl
    · exact small_eight.1
    · exact small_eight.2.1
    · exact small_eight.2.2.1
    · exact small_eight.2.2.2.1

theorem adaptive (k m n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) (mm : 0 < m)
    (w : 3*n ≤ 2^k+4) (z : 3*n ≤ 4*m+10) :
    narrowCount (2^k+n) = 2 * cornerCountWith m n := by
  rw [shorter_staircase m n mm z,window reset k n hk hn w]

theorem stabilization : type_of% @OMA.S_oeis_a194697.main := by
  intro n hn
  apply Filter.eventually_atTop.2
  refine ⟨3*n,fun k hk => window reset k n (by omega) hn ?_⟩
  have big : k < 2^k := Nat.lt_two_pow_self
  omega

end ForkCorner
