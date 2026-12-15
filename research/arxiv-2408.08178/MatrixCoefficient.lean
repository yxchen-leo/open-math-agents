import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import OAI.NumberTheory.Transcendence.Shared.Logs
import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Basic
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems

/-!
# The matrix coefficient conjecture for logarithms of algebraic numbers

Samit Dasgupta and Mahesh Kakde, arXiv:2408.08178, Conjecture 1.2.
Theorems 2.1 and 2.2 of the paper give the underlying reduction.
Here the singular-space step is proved by differentiating a polynomial
kernel vector and specializing at a point where it stays nonzero.

Left to Solve statement by AkiRA-COM-FP (#56299). The three definitions
are reproduced in namespace LogMatrix from the Apache-2.0 statement,
Git blob 0a5383b779b44061e80df4b5d427156133ae61ac.
Ciphore split the two branches in #115501. The proposed reduction in
#292191 by zxcipo753 separates rational specialization and the common
coefficient property for the complex branch. We use this approach for
both branches. No reduction file is imported.

The transcendence inputs are OpenAI's LogAI and p-adic Specialization,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Lean 4.34.1.
Formal deduction by yxchen-leo with OpenAI Codex.
-/

section
/-!
# A common vanishing coefficient for a singular matrix space

For any infinite field and any space of singular matrices. Differentiate
a polynomial kernel vector before evaluating at a point where it is nonzero.
No maximal-rank choice or rank hypothesis on a coefficient matrix is needed.
-/

open MvPolynomial Matrix
open scoped BigOperators

namespace SingularSpace

variable {K : Type*} [Field K] [Infinite K] {n : ℕ}

/-- For a singular polynomial matrix, the same pair of nonzero vectors
annihilates every constant matrix obtained by differentiating its entries. -/
theorem coefficient_of_derivatives {ι : Type*}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial ι K)) (h : A.det = 0) :
    ∃ w v : Fin n → K, w ≠ 0 ∧ v ≠ 0 ∧
      ∀ B : Matrix (Fin n) (Fin n) K,
        ∀ D : Derivation K (MvPolynomial ι K) (MvPolynomial ι K),
        (∀ i j, D (A i j) = C (B i j)) →
        (∑ i, ∑ j, w i * B i j * v j) = 0 := by
  classical
  obtain ⟨z,hz,hAz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  obtain ⟨u,hu⟩ : ∃ u : ι → K, (fun j => eval u (z j)) ≠ 0 := by
    by_contra! he
    apply hz
    funext j
    apply MvPolynomial.funext
    intro u
    simpa only [Pi.zero_apply,map_zero] using congrFun (he u) j
  let E := eval u
  have hE : (E.mapMatrix A).det = 0 := by rw [← E.map_det,h,map_zero]
  obtain ⟨w,hw,hwA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hE
  have left (j) : (∑ i, w i * E (A i j)) = 0 := congrFun hwA j
  refine ⟨w,fun j => E (z j),hw,hu,?_⟩
  intro B D hd
  have row (i) : (∑ j, (E (A i j) * E (D (z j)) + E (z j) * B i j)) = 0 := by
    have e : (∑ j, A i j * z j) = 0 := congrFun hAz i
    have r := congrArg E (congrArg D e)
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_mul, map_add, map_zero,
      hd, E, eval_C] at r
    exact r
  have row' (i) : (∑ j, w i * B i j * E (z j)) =
      -(∑ j, w i * E (A i j) * E (D (z j))) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Finset.sum_add_distrib]
    refine Eq.trans ?_ (show w i * (∑ j, (E (A i j) * E (D (z j)) +
      E (z j) * B i j)) = 0 by rw [row, mul_zero])
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [row']
  rw [Finset.sum_neg_distrib, Finset.sum_comm]
  simp [← Finset.sum_mul, left]

/-- A common coefficient of all matrices in a singular space. -/
theorem common (S : Submodule K (Matrix (Fin n) (Fin n) K))
    (hs : ∀ A ∈ S, A.det = 0) :
    ∃ w v : Fin n → K, w ≠ 0 ∧ v ≠ 0 ∧
      ∀ A ∈ S, (∑ i, ∑ j, w i * A i j * v j) = 0 := by
  classical
  let ι := Fin (Module.finrank K S)
  let b : Module.Basis ι K S := Module.finBasis K S
  let P : Matrix (Fin n) (Fin n) (MvPolynomial ι K) :=
    Matrix.of fun i j => ∑ k, X k * C ((b k).val i j)
  have hP : P.det = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_zero,RingHom.map_det]
    have ev : (eval u).mapMatrix P = (∑ k, u k • (b k).val) := by
      ext i j
      change eval u (∑ k, X k * C ((b k).val i j)) = _
      simp [Matrix.sum_apply]
    rw [ev]
    exact hs _ (S.sum_mem fun k _ => S.smul_mem _ (b k).property)
  obtain ⟨w,v,hw,hv,hcoeff⟩ := coefficient_of_derivatives P hP
  refine ⟨w,v,hw,hv,?_⟩
  intro A hA
  let a : S := ⟨A,hA⟩
  let f : ι → MvPolynomial ι K := fun k => C (b.repr a k)
  let D := mkDerivation K f
  apply hcoeff A D
  intro i j
  have e : ∑ k, b.repr a k * (b k).val i j = A i j := by
    have r := congrArg (fun s : S => s.val i j) (b.sum_repr a)
    change (∑ k, b.repr a k • b k : S).val i j = A i j at r
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] using r
  change D (∑ k, X k * C ((b k).val i j)) = C (A i j)
  rw [← e, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [D, Derivation.leibniz, f, mul_comm]

end SingularSpace

end

section
/-!
# Transfer from linear to algebraic independence

A singular matrix whose entries belong to a subspace with an algebraically
independent basis remains singular after applying any scalar-valued linear form.
-/

open MvPolynomial

namespace LogMatrix

variable {K E : Type} [Field K] [Infinite K] [Field E] [Algebra K E] {n : ℕ}

def FreeCoordinates (U : Submodule K E) : Prop :=
  ∀ (ι : Type) (x : ι → E), (∀ i, x i ∈ U) →
    LinearIndependent K x → AlgebraicIndependent K x

omit [Infinite K] in
theorem specialize (U : Submodule K E) (hu : FreeCoordinates U)
    (M : Matrix (Fin n) (Fin n) E) (hm : ∀ i j, M i j ∈ U) (h : M.det = 0)
    (f : Module.Dual K E) : (M.map f).det = 0 := by
  classical
  let ι := Module.Free.ChooseBasisIndex K U
  let b : Module.Basis ι K U := Module.Free.chooseBasis K U
  let x : ι → E := U.subtype ∘ b
  have hi : AlgebraicIndependent K x :=
    hu ι x (fun i => (b i).property) (b.linearIndependent.map' U.subtype U.ker_subtype)
  let p := b.constr K (X : ι → MvPolynomial ι K)
  let A : Matrix (Fin n) (Fin n) (MvPolynomial ι K) :=
    Matrix.of fun i j => p (⟨M i j,hm i j⟩ : U)
  have e : (aeval x).toLinearMap.comp p = U.subtype := by
    apply b.ext
    intro i
    change aeval x (p (b i)) = x i
    rw [show p (b i) = X i from b.constr_basis K _ i, aeval_X]
  have ex : (aeval x).mapMatrix A = M := by
    ext i j
    exact LinearMap.congr_fun e ⟨M i j,hm i j⟩
  have ha : A.det = 0 := by
    apply algebraicIndependent_iff_injective_aeval.mp hi
    rw [AlgHom.map_det, ex, h, map_zero]
  have g : (aeval (f ∘ x)).toLinearMap.comp p = f.comp U.subtype := by
    apply b.ext
    intro i
    change aeval (f ∘ x) (p (b i)) = f (x i)
    rw [show p (b i) = X i from b.constr_basis K _ i, aeval_X]
    rfl
  have eg : (aeval (f ∘ x)).mapMatrix A = M.map f := by
    ext i j
    exact LinearMap.congr_fun g ⟨M i j,hm i j⟩
  rw [← eg, ← AlgHom.map_det, ha, map_zero]

theorem common_coefficient (M : Matrix (Fin n) (Fin n) E)
    (h : ∀ f : Module.Dual K E, (M.map f).det = 0) :
    ∃ w v : Fin n → K, w ≠ 0 ∧ v ≠ 0 ∧
      (∑ i, ∑ j, algebraMap K E (w i) * M i j * algebraMap K E (v j)) = 0 := by
  let S : Submodule K (Matrix (Fin n) (Fin n) K) :=
    { carrier := {B | ∃ f : Module.Dual K E, B = M.map f}
      zero_mem' := ⟨0,rfl⟩
      add_mem' := by
        rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
        exact ⟨f + g,rfl⟩
      smul_mem' := by
        rintro c _ ⟨f,rfl⟩
        exact ⟨c • f,rfl⟩ }
  have hs : ∀ B ∈ S, B.det = 0 := by
    rintro _ ⟨f,rfl⟩
    exact h f
  obtain ⟨w,v,hw,hv,hall⟩ := SingularSpace.common S hs
  refine ⟨w,v,hw,hv,(Module.forall_dual_apply_eq_zero_iff K _).mp ?_⟩
  intro f
  have he (a b : K) (x : E) :
      f (algebraMap K E a * x * algebraMap K E b) = a * f x * b := by
    rw [mul_comm _ (algebraMap K E b), ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul,map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  simp only [map_sum, he]
  exact hall (M.map f) ⟨f,rfl⟩

theorem from_free_coordinates (U : Submodule K E) (hu : FreeCoordinates U)
    (M : Matrix (Fin n) (Fin n) E) (hm : ∀ i j, M i j ∈ U) (h : M.det = 0) :
    ∃ w v : Fin n → K, w ≠ 0 ∧ v ≠ 0 ∧
      (∑ i, ∑ j, algebraMap K E (w i) * M i j * algebraMap K E (v j)) = 0 :=
  common_coefficient M (specialize U hu M hm h)

end LogMatrix

end

section
open OAI.NumberTheory.Transcendence

namespace LogMatrix

def HasMatrixCoefficientProperty (K : Type) [Field K] [Algebra ℚ K]
    (logarithmValue : K → Prop) : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) K),
    (∀ i j, logarithmValue (M i j)) → M.det = 0 →
      ∃ w v : Fin n → ℚ, w ≠ 0 ∧ v ≠ 0 ∧
        (∑ i : Fin n, ∑ j : Fin n,
          algebraMap ℚ K (w i) * M i j * algebraMap ℚ K (v j)) = 0

noncomputable def principalUnitLog (p : ℕ) [Fact p.Prime] (u : ℂ_[p]) : ℂ_[p] :=
  ∑' j : ℕ, (-1 : ℂ_[p]) ^ j * (u - 1) ^ (j + 1) / ((j + 1 : ℕ) : ℂ_[p])

/-- Normalize a power of the algebraic input to a principal unit. -/
def IsPadicLogValue (p : ℕ) [Fact p.Prime] (y : ℂ_[p]) : Prop :=
  ∃ (x : ℂ_[p]) (m : ℕ) (a : ℤ), x ≠ 0 ∧ IsAlgebraic ℚ x ∧ 0 < m ∧
    let u := x ^ m / (p : ℂ_[p]) ^ a
    ‖u - 1‖ < 1 ∧ y = principalUnitLog p u / (m : ℂ_[p])

/-- The complex specialization for arbitrary branches. -/
theorem complex_specialization (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ i j, IsAlgebraic ℚ (Complex.exp (M i j))) (h : M.det = 0)
    (f : Module.Dual ℚ ℂ) : (M.map f).det = 0 := by
  have hu : FreeCoordinates logSpace := by
    intro ι x hx hi
    exact AlgebraicIndependent.restrictScalars (algebraMap ℚ qbar).injective
      (Exponential.LogAI.assembled ι x hx hi)
  exact specialize logSpace hu M (fun i j => (mem_logSpace _).mpr (hm i j).isIntegral) h f

theorem complex : HasMatrixCoefficientProperty ℂ
    (fun z => IsAlgebraic ℚ (Complex.exp z)) := by
  intro n M hm h
  exact common_coefficient M (complex_specialization n M hm h)

open PadicLogarithms

/-- The board's series on a principal unit equals the normalized logarithm. -/
theorem series {p : ℕ} [Fact p.Prime] {u : ℂ_[p]} (h : ‖u - 1‖ < 1) :
    principalUnitLog p u = PadicComplex.log u := by
  have e := (PadicComplex.hasSum_log h).tsum_eq
  rw [show 1 + (u - 1) = u by ring] at e
  simpa only [principalUnitLog, Nat.cast_add, Nat.cast_one] using e

theorem logValue {p : ℕ} [Fact p.Prime] {y : ℂ_[p]} (hy : IsPadicLogValue p y) :
    y ∈ logs p := by
  obtain ⟨x,m,a,hx,ha,hm,hunit,he⟩ := hy
  refine ⟨x,hx,ha,?_⟩
  rw [he,series hunit,div_eq_mul_inv (x ^ m),← zpow_neg,(PadicComplex.isLog p).balanced hx]
  have hn : (m : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact (mul_div_cancel_left₀ _ hn).symm

/-- The normalization by a power of p in the board statement loses no values. -/
theorem logValue_iff {p : ℕ} [Fact p.Prime] (y : ℂ_[p]) :
    IsPadicLogValue p y ↔ y ∈ logs p := by
  refine ⟨logValue,?_⟩
  rintro ⟨x,hx,ha,rfl⟩
  obtain ⟨m,hm,a,hunit⟩ :=
    PadicComplex.LogTheory.approximation_cp p 1 zero_lt_one x hx
  refine ⟨x,m,-a,hx,ha,hm,?_⟩
  dsimp only
  rw [div_eq_mul_inv (x ^ m),zpow_neg,inv_inv]
  refine ⟨hunit,?_⟩
  rw [series hunit,(PadicComplex.isLog p).balanced hx]
  have hn : (m : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact (mul_div_cancel_left₀ _ hn).symm

/-- The same matrix specialization in the completed algebraic closure of Q_p. -/
theorem padic_specialization (p : ℕ) [Fact p.Prime] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) ℂ_[p])
    (hm : ∀ i j, M i j ∈ logs p) (h : M.det = 0)
    (f : Module.Dual ℚ ℂ_[p]) : (M.map f).det = 0 := by
  let g := AddMonoidHom.id ℂ_[p]
  have hg : ∀ t, g t = 0 → f.toAddMonoidHom t = 0 := by
    intro t ht
    change t = 0 at ht
    rw [ht,map_zero]
  obtain ⟨φ,hφ⟩ := Specialization.assembled p ℚ
    (fun r => isAlgebraic_algebraMap r) g f.toAddMonoidHom hg
  let A : Matrix (Fin n) (Fin n) (logRing p ℚ) :=
    Matrix.of fun i j => ⟨M i j,Algebra.subset_adjoin (hm i j)⟩
  have hA : A.det = 0 := by
    apply (show Function.Injective (logRing p ℚ).val from Subtype.val_injective)
    rw [AlgHom.map_det,map_zero]
    exact h
  have e : φ.mapMatrix A = M.map f := by
    ext i j
    exact hφ (M i j) (hm i j)
  rw [← e,← AlgHom.map_det,hA,map_zero]

/-- The p-adic part of Dasgupta and Kakde, Conjecture 1.2, for all
normalized logarithms of nonzero algebraic numbers. -/
theorem padic_logs (p : ℕ) [Fact p.Prime] :
    HasMatrixCoefficientProperty ℂ_[p] (fun x => x ∈ logs p) := by
  intro n M hm h
  exact common_coefficient M (padic_specialization p n M hm h)

theorem padic (p : ℕ) [Fact p.Prime] :
    HasMatrixCoefficientProperty ℂ_[p] (IsPadicLogValue p) := by
  intro n M hm
  exact padic_logs p n M (fun i j => logValue (hm i j))

end LogMatrix

open LogMatrix

theorem OMA.solution :
    HasMatrixCoefficientProperty ℂ (fun z => IsAlgebraic ℚ (Complex.exp z)) ∧
    (∀ (p : ℕ) [Fact p.Prime], HasMatrixCoefficientProperty ℂ_[p] (IsPadicLogValue p)) :=
  ⟨LogMatrix.complex,LogMatrix.padic⟩

end
