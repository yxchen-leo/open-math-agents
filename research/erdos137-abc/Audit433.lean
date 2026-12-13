import Platform433
import FormalR1
import FormalR3
import Short137
import Quantitative137
import Sharp137
import ExactMin

/-!
# Extra type checks in the exact Formal Conjectures environment

FormalR1 and FormalR3 are the complete, unmodified reduction files.
The modular proof in Platform433 and the quantitative elementary proof
here are independent applications of the same proved ABC theorem.
-/

namespace E137Audit
open Filter E137Proof E137Proof.Elementary
open E137Proof.Sharp

example : Short.HighShort =
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1.H2 := rfl

theorem route_one : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1.H2 :=
  Short.step OAI.NumberTheory.ABC.abc

theorem route_two : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.H2 :=
  E137Proof.R2Window.fixed OAI.NumberTheory.ABC.abc

theorem route_three : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3.H2 := by
  intro k
  filter_upwards [many_high,eventually_ge_atTop (5*k),eventually_ge_atTop 1] with n h hn hn'
  intro m _ T hT
  have hsmall : n^2 ≤ n^3 := Nat.pow_le_pow_right hn' (by decide)
  have hbig : n*(4*n)^2 < 16*(m+n) := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _)) hT
  have hw := h m (by linarith only [hsmall,hbig])
  exact from_witness_rows (by omega)

theorem second_solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors :=
  E137Proof.Elementary.solution

theorem precise_thresholds :
    ∀ᶠ k : ℕ in atTop,
      IsLeast {n : ℕ | ∀ t ≥ n, Covers t k} (ram k-1) ∧
      IsLeast {n : ℕ | ∀ t ≥ n, AllOffsets t k} (ram k) :=
  least_thresholds OAI.NumberTheory.ABC.abc

theorem minima :
    ∀ᶠ n : ℕ in atTop, worst n = ramCount (n+1) ∧ minimumAll n = ramCount n :=
  exact_minima OAI.NumberTheory.ABC.abc

end E137Audit

#print axioms OMA.solution
#print axioms E137Audit.route_one
#print axioms E137Audit.route_two
#print axioms E137Audit.route_three
#print axioms E137Audit.second_solution
#print axioms E137Proof.Sharp.expanded
#print axioms E137Audit.precise_thresholds
#print axioms E137Audit.minima
