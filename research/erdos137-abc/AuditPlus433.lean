import Audit433
import FoldMain137

/-!
# Third solution and the exact Powerful predicate

This file is read only in the environment with the pinned original
Formal Conjectures statement. The final theorem proves finiteness.
The existence question in the parent problem remains separate.
-/

namespace E137Audit
open E137Proof E137Proof.Fold E137Proof.Sharp Filter

theorem third_solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors :=
  E137Proof.Fold.solution

theorem finite_all_lengths :
    {p : ℕ × ℕ | 3 ≤ p.2 ∧
      (∏ x ∈ Finset.Ioc p.1 (p.1+p.2), x).Powerful}.Finite :=
  powerful_finite

theorem separated_joint {k : ℕ} (hk : 0 < k) (a : ℕ) :
    {p : ℕ × ℕ | a ≤ p.2 ∧ ¬Separated p.1 p.2 k}.Finite ↔ k+2 ≤ a :=
  joint_iff hk a

end E137Audit

#print axioms OMA.solution
#print axioms E137Audit.route_one
#print axioms E137Audit.route_two
#print axioms E137Audit.route_three
#print axioms E137Audit.second_solution
#print axioms E137Proof.Sharp.expanded
#print axioms E137Audit.precise_thresholds
#print axioms E137Audit.minima
#print axioms E137Audit.third_solution
#print axioms E137Audit.finite_all_lengths
#print axioms E137Audit.separated_joint
#print axioms E137Proof.Fold.cluster
#print axioms E137Proof.Fold.fixed_mass
#print axioms E137Proof.Fold.mass_lower
#print axioms E137Proof.Fold.density
#print axioms E137Proof.Fold.ratio
#print axioms E137Proof.Fold.almost_all
#print axioms E137Proof.Fold.at_least_half
#print axioms E137Proof.Fold.uniform
#print axioms E137Proof.Fold.solution
#print axioms E137Proof.Fold.prescribed
#print axioms E137Proof.Fold.eventually_full
#print axioms E137Proof.Fold.exact_pair
#print axioms E137Proof.Fold.fixed_separated
#print axioms E137Proof.Fold.joint_finite
#print axioms E137Proof.Fold.joint_iff
#print axioms E137Proof.Fold.ordinary_finite
#print axioms E137Proof.Fold.powerful_finite
#print axioms E137Proof.Fold.sparse_scales
#print axioms E137Proof.Fold.proposed_step
