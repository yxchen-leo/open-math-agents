import Close137
import OAI.NumberTheory.ABC.Main

/-!
# Erdős 137, the multiple powerful factors variant

This is an unconditional application of the integer abc theorem in
OpenAI's Lean project at 0a7d702ba75db81ba09de7600adeefcd637588c1.
The theorem below uses the exact n-factor convention of Formal Conjectures.
-/

namespace E137Proof

theorem abc_proved : FiniteABC := OAI.NumberTheory.ABC.abc

theorem fixed_proved : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2.H2 :=
  R2Window.fixed abc_proved

theorem solution : Goal := ofABC abc_proved

end E137Proof

namespace Erdos137

theorem erdos_137.variants.multiple_powerful_factors (k : ℕ) : ∀ᶠ n in Filter.atTop,
    ∀ (m : ℕ) (hm : 0 < m),
    letI N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
    p ∣ N ∧ ¬ p ^ 2 ∣ N := E137Proof.solution k

end Erdos137

#print axioms OAI.NumberTheory.ABC.abc
#print axioms H1Finish.polynomial
#print axioms E137Proof.radical_window
#print axioms E137Proof.fixed_proved
#print axioms E137Proof.solution
#print axioms Erdos137.erdos_137.variants.multiple_powerful_factors
