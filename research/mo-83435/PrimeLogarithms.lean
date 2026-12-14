import OAI.NumberTheory.Transcendence.Proofs.EulerPi
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Positive powers of prime logarithms

MathOverflow 83435, https://mathoverflow.net/questions/83435
Left to Solve, https://lefttosolve.com/p/mo-83435
Statement by Sudharsan Rajendiran, git blob 923ce9d54ca6d2f9b98c8680bc9920790e882758.
Formal deduction by yxchen-leo with OpenAI Codex.

The transcendence theorem is due to OpenAI, openai/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. This proof uses the prime
logarithm coordinates of PiAndPrimeLogs.assembled. Distinct pure powers
are distinct basis monomials, and evaluation is injective. The argument
also allows different exponents to occur in the same linear relation.
-/

open MvPolynomial OAI.NumberTheory.Transcendence

noncomputable section
namespace MO83435

def lp (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)
def embedR : ℝ →ₗ[ℚ] ℂ := Complex.ofRealAm.toLinearMap.restrictScalars ℚ

theorem all_powers {R : Type*} [Field R] [Algebra R ℂ] {ι : Type*} {x : ι → ℂ}
    (h : AlgebraicIndependent R x) :
    LinearIndependent R (fun a : ι × ℕ => x a.1 ^ (a.2+1)) := by
  let j : ι × ℕ → (ι →₀ ℕ) := fun a => Finsupp.single a.1 (a.2+1)
  have inj : Function.Injective j := by
    rintro ⟨i,m⟩ ⟨k,n⟩ he
    rcases (Finsupp.single_eq_single_iff i k (m+1) (n+1)).mp he with ⟨e,t⟩ | ⟨e,_⟩
    · exact Prod.ext e (Nat.succ.inj t)
    · omega
  have li := ((basisMonomials ι R).linearIndependent.comp j inj).map'
    (aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp h))
  convert! li using 1
  funext a
  change x a.1 ^ (a.2+1) = aeval x (monomial (Finsupp.single a.1 (a.2+1)) 1)
  rw [← X_pow_eq_monomial, map_pow, aeval_X]

def primeAt (i : ℕ) : Nat.Primes := ⟨_,Nat.prime_nth_prime i⟩

theorem prime_independent : AlgebraicIndependent qbar (fun p => (lp p : ℂ)) := by
  have h := Exponential.PiAndPrimeLogs.assembled
  unfold Exponential.PiAndPrimeLogs at h
  exact h.comp (fun p => some p) (fun _ _ h => Option.some.inj h)

theorem mixed_powers :
    LinearIndependent qbar (fun a : Nat.Primes × ℕ => (lp a.1 : ℂ) ^ (a.2+1)) :=
  all_powers (R := qbar) (x := fun p => (lp p : ℂ)) prime_independent

end MO83435

open MO83435

theorem OMA.solution :
    ∀ q : ℕ, 1 ≤ q →
      LinearIndependent ℚ (fun k : ℕ => (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ q) := by
  rintro (_|q) hq
  · omega
  have h : AlgebraicIndependent ℚ (fun p => (lp p : ℂ)) :=
    AlgebraicIndependent.restrictScalars (algebraMap ℚ qbar).injective prime_independent
  apply LinearIndependent.of_comp embedR
  have r := (all_powers h).comp (fun k : ℕ => (primeAt k,q))
    (fun _ _ he => Nat.nth_injective Nat.infinite_setOfPred_prime
      (congrArg (fun p : Nat.Primes × ℕ => p.1.val) he))
  convert! r using 1
  funext k
  exact Complex.ofReal_pow _ _

end
