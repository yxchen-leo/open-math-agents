import ExactMin
import Quantitative137

/-!
# Endpoints of the informal conjecture

The theorem in Formal Conjectures uses the n terms strictly above m.
Erdős's displayed product in the comment starts *at* m. The next
equivalence is exact even for n = 0. The two optimal thresholds for
the parameter n eventually agree, despite different block lengths.
-/

namespace E137Proof.Sharp
open Finset Filter E137Proof.Elementary

def Inclusive (n k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m →
    let N := ∏ x ∈ Icc m (m+n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p^2 ∣ N

lemma inclusive_iff (n k : ℕ) : Inclusive n k ↔ AllOffsets (n+1) k := by
  constructor
  · intro h a
    have he : Icc (a+1) (a+1+n) = Ioc a (a+(n+1)) := by
      ext x
      simp only [mem_Icc,mem_Ioc]
      omega
    have hu := h (a+1) (by omega)
    rw [he] at hu
    exact hu
  · intro h a ha
    have he : Icc a (a+n) = Ioc (a-1) (a-1+(n+1)) := by
      ext x
      simp only [mem_Icc,mem_Ioc]
      omega
    rw [he]
    exact h (a-1)

theorem inclusive_solution (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
    let N := ∏ x ∈ Icc m (m+n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p^2 ∣ N := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (all_eventually OAI.NumberTheory.ABC.abc)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (ram k)] with n hn hk
  exact (inclusive_iff n k).mpr ((hN (n+1) (by omega) k).mpr (by omega))

theorem inclusive_threshold :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (Inclusive n k ↔ ram k ≤ n+1) ∧
      (Inclusive n k ↔ Covers n k) := by
  filter_upwards [threshold OAI.NumberTheory.ABC.abc] with k h
  intro n
  have e := (inclusive_iff n k).trans (h (n+1)).2
  exact ⟨e,e.trans (h n).1.symm⟩

/-- The prefix ending at R_k - 1 misses the target by exactly one. -/
lemma previous_value {k : ℕ} (hk : 0 < k) : halfCount (ram k - 1) = k - 1 := by
  have hlt := ram_prev hk
  have ha := k_le_ram k
  have h := (ram_value hk).2
  have h₂ := Nat.monotone_primeCounting (show (ram k-1)/2 ≤ ram k/2 by omega)
  have hπ : Nat.primeCounting (ram k) = Nat.primeCounting (ram k-1) + 1 := by
    have he := Nat.primesLE_succ (ram k-1)
    rw [Nat.sub_add_cancel (show 1 ≤ ram k by omega),if_pos (ram_value hk).1] at he
    rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting,he]
    exact card_insert_of_notMem (by
      intro hmem
      have := (Nat.mem_primesLE.mp hmem).1
      omega)
  unfold halfCount at *
  omega

/-- Both lower endpoint conventions have a canonical obstruction. -/
theorem sharp_obstruction {k : ℕ} (hk : 3 ≤ k) :
    count 1 (ram k - 2) = k - 1 ∧ count 0 (ram k - 1) = k - 1 := by
  have hr := k_le_ram k
  have hp := previous_value (show 0 < k by omega)
  rw [one_half (by omega),eq_half (by omega : 2*0 ≤ ram k-1),
    show 1 + (ram k-2) = ram k-1 by omega,zero_add]
  exact ⟨hp,hp⟩

end E137Proof.Sharp

#print axioms E137Proof.Sharp.inclusive_solution
#print axioms E137Proof.Sharp.inclusive_threshold
#print axioms E137Proof.Sharp.sharp_obstruction
