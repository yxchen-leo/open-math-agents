import FormalConjectures.ErdosProblems.«137»
import Effective137

/-!
# Specialization to the original statement, using effective ABC

No non-effective ABC result or prior solution of this problem is imported.
-/

example : E137Proof.Goal =
    type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := rfl

theorem OMA.solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors :=
    E137Proof.Explicit.solution

#print axioms E137Proof.Explicit.root_bound
#print axioms E137Proof.Explicit.low_at
#print axioms E137Proof.Explicit.power_at
#print axioms E137Proof.Explicit.cutoff_value
#print axioms E137Proof.Explicit.explicit_control
#print axioms E137Proof.Explicit.at_high
#print axioms E137Proof.Explicit.sufficient
#print axioms E137Proof.Explicit.all_lengths
#print axioms E137Proof.Explicit.allow_zero
#print axioms E137Proof.Explicit.inclusive
#print axioms E137Proof.Explicit.solution
#print axioms OMA.solution
