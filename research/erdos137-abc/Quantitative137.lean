import Uniform
import OAI.NumberTheory.ABC.Main

/-!
# A second proof via a quantitative strengthening of Erdős 137

The bound below makes k variable, even as n grows. It uses no prime
number theorem and needs no hypothesis about the ABC conjecture.
-/

namespace E137Proof.Elementary
open Filter

theorem many : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
    ∀ k : ℕ, n^(64*k) ≤ 2^n →
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
      p ∣ (∏ x ∈ Finset.Ioc m (m+n), x) ∧ ¬ p^2 ∣ (∏ x ∈ Finset.Ioc m (m+n), x) :=
  uniform_of_abc OAI.NumberTheory.ABC.abc

theorem many_high : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
    n^2 < m+n → n ≤ 5 * (witnessRows m n).card :=
  high OAI.NumberTheory.ABC.abc

theorem solution : Goal := fixed_of_uniform many

end E137Proof.Elementary

#print axioms E137Proof.Elementary.low
#print axioms E137Proof.Elementary.many_high
#print axioms E137Proof.Elementary.many
#print axioms E137Proof.Elementary.solution
