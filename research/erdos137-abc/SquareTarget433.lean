import SquareList137
import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1
import FormalR2H1

/-!
Use the square-family estimate for both parities, @nathanrblum-lab's
R2.H2.R1 and @FelixDou's R2, with @Ciphore's polynomial range R2.H1.
These three external files are the original versions without edits.
Here OMA.solution is R2.H1. The root is E137Proof.Squares.solution.
-/

namespace E137Proof.Squares

theorem even_center : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1.H1 :=
  window.mono fun _ h _ => h

theorem odd_center : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1.H2 :=
  window.mono fun _ h _ => h

theorem h2 : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.H2 :=
  OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1.main even_center odd_center

theorem solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors :=
  OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.main OMA.solution h2

end E137Proof.Squares

#print axioms E137Proof.Squares.square_list
#print axioms E137Proof.Squares.of_list
#print axioms E137Proof.Squares.strong
#print axioms E137Proof.Squares.window
#print axioms E137Proof.Squares.even_center
#print axioms E137Proof.Squares.odd_center
#print axioms E137Proof.Squares.h2
#print axioms E137Proof.Squares.solution
