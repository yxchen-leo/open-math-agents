import Solution137
import Sharp137
import Quantitative137
import ExactMin
import Short137

/-!
# Conclusions, with no number-theoretic hypothesis

In addition to both proofs of the target and the quantitative bounds, this
module states the exact thresholds for the two offset conventions and a
uniform localization estimate for *all* offsets attaining the minimum.
-/

namespace E137Proof
open Filter Finset Elementary

theorem first_route_step : Short.HighShort :=
  Short.step OAI.NumberTheory.ABC.abc

-- The high-range hypothesis in route R3. Source via the LTS Wiki.
-- https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R3.lean
theorem third_route_step : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
    let T := max (4*n) (Nat.nth Nat.Prime (n/8) - 1)
    n*T^2 < 16*(m+n) →
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
      p ∣ ∏ x ∈ Ioc m (m + n), x ∧ ¬ p ^ 2 ∣ ∏ x ∈ Ioc m (m + n), x := by
  intro k
  filter_upwards [many_high,eventually_ge_atTop (5*k),eventually_ge_atTop 1] with n h hn hn'
  intro m _ T hT
  have hsmall : n^2 ≤ n^3 := Nat.pow_le_pow_right hn' (by decide)
  have hbig : n*(4*n)^2 < 16*(m+n) := lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _)) hT
  have hw := h m (by linarith only [hsmall,hbig])
  exact from_witness_rows (by omega)

namespace Sharp

theorem minimizing_offsets (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → count m n ≤ count 1 n →
      (m:ℝ) * (Real.log n)^B ≤ ε*n :=
  offsets OAI.NumberTheory.ABC.abc B hε

theorem loss_bound (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((count 1 n:ℝ)-worst n) * (Real.log n)^B ≤ ε*n :=
  close_to_first OAI.NumberTheory.ABC.abc B hε

theorem minima :
    ∀ᶠ n : ℕ in atTop, worst n = ramCount (n+1) ∧ minimumAll n = ramCount n :=
  exact_minima OAI.NumberTheory.ABC.abc

theorem every_length :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (Covers n k ↔ ram k ≤ n+1) ∧
      (AllOffsets n k ↔ ram k ≤ n) :=
  threshold OAI.NumberTheory.ABC.abc

theorem least_lengths :
    ∀ᶠ k : ℕ in atTop,
      IsLeast {n : ℕ | ∀ t ≥ n, Covers t k} (ram k-1) ∧
      IsLeast {n : ℕ | ∀ t ≥ n, AllOffsets t k} (ram k) :=
  least_thresholds OAI.NumberTheory.ABC.abc

end Sharp
end E137Proof

#print axioms OAI.NumberTheory.ABC.abc
#print axioms Erdos137.erdos_137.variants.multiple_powerful_factors
#print axioms E137Proof.Elementary.solution
#print axioms E137Proof.Elementary.many
#print axioms E137Proof.Elementary.many_high
#print axioms E137Proof.first_route_step
#print axioms E137Proof.third_route_step
#print axioms E137Proof.Sharp.expanded
#print axioms E137Proof.Sharp.minimizing_offsets
#print axioms E137Proof.Sharp.loss_bound
#print axioms E137Proof.Sharp.ram_value
#print axioms E137Proof.Sharp.ram_strict
#print axioms E137Proof.Sharp.minima
#print axioms E137Proof.Sharp.every_length
#print axioms E137Proof.Sharp.least_lengths
