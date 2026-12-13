import Minimum
import OAI.NumberTheory.ABC.Main

/-!
# The asymptotic minimum, unconditionally

For each n, take the smallest number of prime divisors of multiplicity
one over all intervals of n consecutive integers starting strictly
above 1. The limit below determines its leading constant exactly.
-/

namespace E137Proof.Sharp
open Filter
open scoped Topology

theorem asymptotic :
    Tendsto (fun n : ℕ => (worst n:ℝ) * Real.log n / n) atTop (𝓝 (1/2:ℝ)) :=
  asymptotic_of_abc OAI.NumberTheory.ABC.abc

theorem expanded :
    Tendsto (fun n : ℕ =>
      ((sInf (Set.range fun t : ℕ =>
        let A := ∏ x ∈ Finset.Ioc (t+1) (t+1+n), x
        (A.primeFactors.filter (fun p => ¬ p^2 ∣ A)).card) : ℕ) : ℝ)
        * Real.log n / n) atTop (𝓝 (1/2:ℝ)) :=
  asymptotic

end E137Proof.Sharp

#print axioms E137Proof.Sharp.generous
#print axioms E137Proof.Sharp.band_lower
#print axioms E137Proof.Sharp.one_upper
#print axioms E137Proof.Sharp.asymptotic
#print axioms E137Proof.Sharp.expanded
