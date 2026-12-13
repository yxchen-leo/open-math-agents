import ThreeTerms
import Fixed137

/-!
Use both parity cases of the fixed-window lemma. The unconditional
instantiation with the integer abc theorem is in Solution137.lean.
-/

namespace E137Proof
namespace R2Window

theorem both (habc : FiniteABC) :
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1.H1 ∧
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1.H2 := by
  have h := radical_window habc
  exact ⟨h.mono fun _ ht _ => ht, h.mono fun _ ht _ => ht⟩

theorem fixed (habc : FiniteABC) :
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.H2 :=
  OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1.main (both habc).1 (both habc).2

end R2Window
end E137Proof
