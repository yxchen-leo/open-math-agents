import Windows137
import Polynomial137

namespace E137Proof

/-- Full implication. The polynomial case and the fixed-window reduction
are the credited results listed in sources.py. -/
theorem ofABC (habc : FiniteABC) : Goal :=
  OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.main
    H1Finish.polynomial (R2Window.fixed habc)

end E137Proof
