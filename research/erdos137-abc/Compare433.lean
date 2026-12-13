import Close137
import FormalConjectures.ErdosProblems.«137»
import FormalConjectures.Wikipedia.ABC

/-!
This file runs under the exact platform toolchain. Neither conjecture
is used as a proof. These are definitional equality checks on their types.
-/

example : E137Proof.Goal =
    type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := rfl
example : E137Proof.FiniteABC = type_of% @ABC.abc := rfl

theorem E137Proof.platform_implication (h : type_of% @ABC.abc) :
    type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors :=
  E137Proof.ofABC h

#print axioms E137Proof.radical_window
#print axioms E137Proof.R2Window.fixed
#print axioms E137Proof.ofABC
#print axioms E137Proof.platform_implication
