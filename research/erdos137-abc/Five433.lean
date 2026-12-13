import FormalConjectures.ErdosProblems.«137»
import Five137

/-! The five-shift proof applied directly to the requested target. -/

example : E137Proof.Goal =
    type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := rfl

theorem OMA.solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors :=
  E137Proof.Quartic.solution

#print axioms E137Proof.Quartic.primorial_six
#print axioms E137Proof.Quartic.ratio_supply
#print axioms E137Proof.Quartic.ratio_low
#print axioms E137Proof.Quartic.high_rows
#print axioms E137Proof.Quartic.many
#print axioms E137Proof.Quartic.solution
#print axioms OMA.solution
