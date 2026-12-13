import Mathlib

/-!
This definition records exactly the statement of the variant at the
Formal Conjectures pin 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
In particular the product has n terms.  Compare433.lean checks this by rfl.
The second definition is the finite-exception form of integer abc.
-/

namespace E137Proof

def Goal : Prop :=
  ∀ k : ℕ, ∀ᶠ n in Filter.atTop,
    ∀ (m : ℕ) (_hm : 0 < m),
    letI N := ∏ x ∈ Finset.Ioc m (m + n), x
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
    p ∣ N ∧ ¬ p ^ 2 ∣ N

def FiniteABC : Prop :=
  ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧ (((a*b*c).primeFactors.prod id : ℕ) : ℝ)^(1 + ε) < c}.Finite

end E137Proof
