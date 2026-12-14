import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence
import OAI.NumberTheory.Transcendence.Shared.PrimeLogs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# A prime raised to a logarithm in a different prime base

Vincenzo Oliva, https://math.stackexchange.com/questions/1088563
Left to Solve, https://lefttosolve.com/p/mse-1088563
Statement by @Dugongue, git blob 813725c0d06cfe32e7aaa3829bc85f8faeb31426.
@PetrouilFan proposed the stronger target R1.H1 and its transfer to the root.
PRabahy listed this target as a consequence of Schanuel on issue 273786.
See also kimihiro64's projection argument there for Alaoglu-Erdos.
Formal deduction by yxchen-leo with OpenAI Codex.

We prove the needed instance from OpenAI's LogAI theorem in openai/math
at 0a7d702ba75db81ba09de7600adeefcd637588c1. On the rational space of
logarithms of algebraic numbers, a quadratic relation survives every
rational linear substitution. Projecting away one direction then
separates the two factors of a product.
-/

open OAI.NumberTheory.Transcendence MvPolynomial

namespace MSE1088563

/-- Every rational linear change of logarithms preserves a product equality. -/
theorem substitute (u v w z : logSpace) (h : (u : ℂ) * v = (w : ℂ) * z)
    (f : ℂ →ₗ[ℚ] ℂ) : f u * f v = f w * f z := by
  let ι := Module.Free.ChooseBasisIndex ℚ logSpace
  let b : Module.Basis ι ℚ logSpace := Module.Free.chooseBasis ℚ logSpace
  let x : ι → ℂ := logSpace.subtype ∘ b
  have ind : AlgebraicIndependent ℚ x :=
    AlgebraicIndependent.restrictScalars (algebraMap ℚ qbar).injective
      (Exponential.LogAI.assembled ι x (fun i => (b i).property)
        (b.linearIndependent.map' logSpace.subtype logSpace.ker_subtype))
  let P := b.constr ℚ (X : ι → MvPolynomial ι ℚ)
  have eval (g : ℂ →ₗ[ℚ] ℂ) (a : logSpace) : aeval (g ∘ x) (P a) = g a := by
    have e : (aeval (g ∘ x)).toLinearMap.comp P = g.comp logSpace.subtype := by
      apply b.ext
      intro i
      change aeval (g ∘ x) (P (b i)) = g (x i)
      rw [show P (b i) = X i from b.constr_basis ℚ _ i, aeval_X]
      rfl
    exact LinearMap.congr_fun e a
  have e : P u * P v = P w * P z := by
    apply algebraicIndependent_iff_injective_aeval.mp ind
    have ev (a : logSpace) : aeval x (P a) = (a : ℂ) := eval LinearMap.id a
    rwa [map_mul, map_mul, ev, ev, ev, ev]
  have d := congrArg (aeval (f ∘ x)) e
  rwa [map_mul, map_mul, eval, eval, eval, eval] at d

/-- For independent logarithms a,b and a nonrational t, if exp(b*t)
is algebraic then exp(a*t) is transcendental. -/
theorem separate {a b t : ℂ} (ha : a ∈ logSpace) (hb : b ∈ logSpace)
    (li : LinearIndependent ℚ ![a,b]) (ht : ∀ r : ℚ, (r : ℂ) ≠ t)
    (hbt : b * t ∈ logSpace) : Transcendental ℚ (Complex.exp (a*t)) := by
  intro alg
  have hat : a * t ∈ logSpace := (mem_logSpace _).mpr alg.isIntegral
  obtain ⟨hb0,hab⟩ : b ≠ 0 ∧ ∀ r : ℚ, r • b ≠ a := linearIndependent_fin2.mp li
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hb0
  let f : ℂ →ₗ[ℚ] ℂ := LinearMap.id - φ.smulRight b
  have fb : f b = 0 := by change b - φ b • b = 0; rw [hφ, one_smul, sub_self]
  have h := substitute ⟨a,ha⟩ ⟨b*t,hbt⟩ ⟨b,hb⟩ ⟨a*t,hat⟩ (mul_left_comm a b t) f
  change f a * f (b*t) = f b * f (a*t) at h
  rw [fb, zero_mul] at h
  rcases mul_eq_zero.mp h with h | h
  · exact hab (φ a) (sub_eq_zero.mp h).symm
  · have eq : b*t = φ (b*t) • b := sub_eq_zero.mp h
    rw [Rat.smul_def, mul_comm b t] at eq
    exact ht _ (mul_right_cancel₀ hb0 eq.symm)

open Real

theorem transcendence :
  ∀ p q n : ℕ, p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (logb q n) →
    Transcendental ℚ ((p : ℝ) ^ logb q n) := by
  intro p q n hp hq hpq hn ht
  let P : Nat.Primes := ⟨p,hp⟩
  let Q : Nat.Primes := ⟨q,hq⟩
  let v : Fin 2 → Nat.Primes := ![P,Q]
  have inj : Function.Injective v := by
    intro i j h
    have e := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | simp [v,P,Q,hpq,hpq.symm] at e
  have li : LinearIndependent ℚ ![primeLog P,primeLog Q] := by
    have h : LinearIndependent ℚ (primeLog ∘ v) :=
      linearIndependent_tatePeriod_primeLog.comp (some ∘ v) ((Option.some_injective _).comp inj)
    convert! h using 1
    funext i
    fin_cases i <;> rfl
  have hbt : primeLog Q * (logb q n : ℂ) ∈ logSpace := by
    change (Real.log (q : ℝ) : ℂ) * (logb q n : ℂ) ∈ logSpace
    have hq0 := (Real.log_pos (show 1 < (q : ℝ) by exact_mod_cast hq.one_lt)).ne'
    rw [← Complex.ofReal_mul, logb, mul_div_cancel₀ _ hq0, mem_logSpace,
      ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    simp
  apply (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mp
  change Transcendental ℚ (((p : ℝ) ^ logb q n : ℝ) : ℂ)
  rw [Real.rpow_def_of_pos (by exact_mod_cast hp.pos), Complex.ofReal_exp, Complex.ofReal_mul]
  apply separate (primeLog_mem_logSpace P) (primeLog_mem_logSpace Q) li _ hbt
  intro r h
  exact ht ⟨r, Complex.ofReal_injective (by simpa using h)⟩

end MSE1088563

open Real

theorem OMA.solution :
    ∀ p q n : ℕ, p.Prime → q.Prime → p ≠ q → 1 < n → Irrational (logb q n) →
      ¬ ∃ m : ℤ, (p : ℝ) ^ logb q n = m := by
  rintro p q n hp hq hpq hn ht ⟨m,hm⟩
  exact (MSE1088563.transcendence p q n hp hq hpq hn ht).irrational.ne_int m hm
