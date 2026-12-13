import FormalConjectures.ErdosProblems.«137»
import ExplicitRam137

/-! Recover the original target from the exact explicit threshold. -/

example : E137Proof.Goal =
    type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors := rfl

theorem OMA.solution : type_of% @Erdos137.erdos_137.variants.multiple_powerful_factors :=
    E137Proof.Explicit.short_solution

#print axioms E137Proof.Periodic.lower_comparison
#print axioms E137Proof.Periodic.coefficients
#print axioms E137Proof.Periodic.theta_limits
#print axioms E137Proof.Periodic.far_half
#print axioms E137Proof.Periodic.many_factors
#print axioms E137Proof.Periodic.rival
#print axioms E137Proof.Explicit.exact_necessity
#print axioms E137Proof.Explicit.exact_sufficiency
#print axioms E137Proof.Explicit.exact_all
#print axioms E137Proof.Explicit.moving_minimum
#print axioms E137Proof.Explicit.exact_minima
#print axioms E137Proof.Explicit.endpoint_minimum
#print axioms E137Proof.Explicit.moving_threshold
#print axioms E137Proof.Explicit.exact_thresholds
#print axioms E137Proof.Periodic.ram_log
#print axioms E137Proof.Periodic.ram_bound
#print axioms E137Proof.Explicit.weighted_rule
#print axioms E137Proof.Explicit.short_rule
#print axioms E137Proof.Explicit.short_solution
#print axioms E137Proof.Periodic.full_limits
#print axioms E137Proof.Periodic.outer_effective
#print axioms E137Proof.Explicit.outer_rows
#print axioms E137Proof.Explicit.last_failure_test
#print axioms E137Proof.Explicit.three_radius
#print axioms E137Proof.Explicit.shift_rule
#print axioms E137Proof.Explicit.first_change
#print axioms OMA.solution
