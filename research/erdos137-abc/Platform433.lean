import FormalConjectures.ErdosProblems.«137»
import FormalConjectures.Wikipedia.ABC
import Close137
import OAI.NumberTheory.ABC.Main

/-!
Exact statement check and unconditional local solution with the Lean 4.33.1 port.
The external imports mean that this is a local audit, outside the ordinary
single-file OMA submission pipeline.
-/

example : E137Proof.Goal =
    type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := rfl
example : E137Proof.FiniteABC = type_of% @OAI.NumberTheory.ABC.abc := rfl
example : (type_of% @ABC.abc) = type_of% @OAI.NumberTheory.ABC.abc := rfl

theorem OMA.solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := by
  exact E137Proof.ofABC OAI.NumberTheory.ABC.abc

#print axioms OAI.NumberTheory.ABC.abc
#print axioms H1Finish.polynomial
#print axioms E137Proof.ofABC
#print axioms OMA.solution
