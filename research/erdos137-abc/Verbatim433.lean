import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1
import FormalR2H1
import ThreeTerms
import OAI.NumberTheory.ABC.Main

/-!
# With the two reductions and the proof of R2.H1 exactly as merged

The other modules named OMA.solution are deliberately absent here.
In this environment OMA.solution is @Ciphore's proof of R2.H1.
Use @nathanrblum-lab's two parity hypotheses, then @FelixDou's reduction.
The imported Formal Conjectures declaration is used only to obtain its type.
-/

namespace Verbatim137

open E137Proof

example : Goal =
    type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := rfl
example : FiniteABC = type_of% @OAI.NumberTheory.ABC.abc := rfl

theorem both_centers :
    ∀ᶠ t : ℕ in Filter.atTop, t ^ 7 <
      UniqueFactorizationMonoid.radical ((t+1)*(t+2)*(t+3)) ^ 4 :=
  radical_window OAI.NumberTheory.ABC.abc

theorem even_center :
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1.H1 :=
  both_centers.mono fun _ ht _ => ht

theorem odd_center :
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1.H2 :=
  both_centers.mono fun _ ht _ => ht

theorem window : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.H2 :=
  OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1.main
    even_center odd_center

theorem solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors :=
  OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.main OMA.solution window

end Verbatim137

#print axioms OMA.solution
#print axioms Verbatim137.both_centers
#print axioms Verbatim137.even_center
#print axioms Verbatim137.odd_center
#print axioms Verbatim137.window
#print axioms Verbatim137.solution
