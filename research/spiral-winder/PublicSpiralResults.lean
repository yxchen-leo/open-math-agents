module
/- Combined from the companion sources in lean/. See LICENSE-OMA,
   OPENAI-LICENSE and the attributions in the source files. -/
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.IntervalCases
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.ZMod.Basic

@[expose] public section



/- CurveTargets.lean -/
section CurveTargetsBlock

/- The three public OMA definitions are copied from lefttosolve2/open-math-agents
at 959c06cc11e496b091032f1420cd308f3d1f7dc7 (Apache-2.0, credit @deepqntm).
Only the unproved declarations have been changed into propositions named Target.
The question texts are attributed to Will Sawin, Taras Banakh and Hexirp on
MathOverflow, respectively, under CC BY-SA. See Sources.md. -/

-- https://mathoverflow.net/questions/116925
namespace OMA.S_mo_116925

/-- The line through the points `a` and `b`. -/
def lineThrough (a b : ℂ) : Set ℂ :=
  {z | ∃ t : ℝ, z = a + (t : ℂ) * (b - a)}

/-- The circle with center `c` passing through `r`. -/
def circleThrough (c r : ℂ) : Set ℂ :=
  {z | dist z c = dist r c}

/-- The Archimedean spiral `r = θ`, `θ ≥ 0`, in its standard position. -/
def spiral : Set ℂ :=
  {z | ∃ θ : ℝ, 0 ≤ θ ∧ z = (θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)}

/-- `S` is the line or the circle that straightedge or compass draws from `a` and `b`. -/
def IsDrawn (a b : ℂ) (S : Set ℂ) : Prop :=
  S = lineThrough a b ∨ S = circleThrough a b

/-- The points constructible from `0` and `1` with straightedge, compass and the spiral. -/
inductive Constructible : ℂ → Prop
  | zero : Constructible 0
  | one : Constructible 1
  | inter {a b c d z : ℂ} {S T : Set ℂ} :
      Constructible a → Constructible b → Constructible c → Constructible d →
      a ≠ b → c ≠ d → IsDrawn a b S → IsDrawn c d T → S ≠ T → z ∈ S → z ∈ T →
      Constructible z
  | spiral_inter {a b z : ℂ} {S : Set ℂ} :
      Constructible a → Constructible b → a ≠ b → IsDrawn a b S → z ∈ S → z ∈ spiral →
      Constructible z

/-- `F(i)` is algebraically closed: a polynomial of positive degree with constructible
coefficients has a constructible root. -/
def Target : Prop :=
    ∀ p : Polynomial ℂ, 0 < p.natDegree → (∀ n : ℕ, Constructible (p.coeff n)) →
      ∃ z : ℂ, Constructible z ∧ p.IsRoot z

end OMA.S_mo_116925

-- https://mathoverflow.net/questions/506172
namespace OMA.S_mo_506172

/-- The line through the points `a` and `b`. -/
def lineThrough (a b : ℂ) : Set ℂ :=
  {z | ∃ t : ℝ, z = a + (t : ℂ) * (b - a)}

/-- The circle with center `c` passing through `r`. -/
def circleThrough (c r : ℂ) : Set ℂ :=
  {z | dist z c = dist r c}

/-- The curve drawn by the winder with center `c` and rim point `r`:
`z(t) = c + (r - c) e^{it} - t i (r - c) e^{it}` for `t ∈ ℝ`. -/
def winderCurve (c r : ℂ) : Set ℂ :=
  {z | ∃ t : ℝ, z = c + (r - c) * Complex.exp ((t : ℂ) * Complex.I) -
    (t : ℂ) * Complex.I * (r - c) * Complex.exp ((t : ℂ) * Complex.I)}

/-- `S` is a curve that one of the three tools draws from the points `a` and `b`. -/
def IsDrawn (a b : ℂ) (S : Set ℂ) : Prop :=
  S = lineThrough a b ∨ S = circleThrough a b ∨ S = winderCurve a b

/-- The points constructible from `0` and `1` with straightedge, compass and winder. -/
inductive Constructible : ℂ → Prop
  | zero : Constructible 0
  | one : Constructible 1
  | inter {a b c d z : ℂ} {S T : Set ℂ} :
      Constructible a → Constructible b → Constructible c → Constructible d →
      a ≠ b → c ≠ d → IsDrawn a b S → IsDrawn c d T → S ≠ T → z ∈ S → z ∈ T →
      Constructible z

/-- Every algebraic number can be constructed with straightedge, compass and winder. -/
def Target : Prop := ∀ z : ℂ, IsAlgebraic ℚ z → Constructible z

end OMA.S_mo_506172

-- https://mathoverflow.net/questions/488066
namespace OMA.S_mo_488066

/-- The line through the points `a` and `b`. -/
def lineThrough (a b : ℂ) : Set ℂ :=
  {z | ∃ t : ℝ, z = a + (t : ℂ) * (b - a)}

/-- The circle with center `c` passing through `r`. -/
def circleThrough (c r : ℂ) : Set ℂ :=
  {z | dist z c = dist r c}

/-- The standard quadratrix: the points `θ cot θ + θ i` for `0 < |θ| < π`. -/
def quadratrix : Set ℂ :=
  {z | ∃ θ : ℝ, θ ≠ 0 ∧ |θ| < Real.pi ∧
    z = ((θ * Real.cot θ : ℝ) : ℂ) + (θ : ℂ) * Complex.I}

/-- `S` is the line or the circle that straightedge or compass draws from `a` and `b`. -/
def IsDrawn (a b : ℂ) (S : Set ℂ) : Prop :=
  S = lineThrough a b ∨ S = circleThrough a b

/-- The points constructible from `0` and `1` with straightedge, compass and the quadratrix. -/
inductive Constructible : ℂ → Prop
  | zero : Constructible 0
  | one : Constructible 1
  | inter {a b c d z : ℂ} {S T : Set ℂ} :
      Constructible a → Constructible b → Constructible c → Constructible d →
      a ≠ b → c ≠ d → IsDrawn a b S → IsDrawn c d T → S ≠ T → z ∈ S → z ∈ T →
      Constructible z
  | quadratrix_inter {a b z : ℂ} {S : Set ℂ} :
      Constructible a → Constructible b → a ≠ b → IsDrawn a b S → z ∈ S → z ∈ quadratrix →
      Constructible z

/-- The cube cannot be doubled with straightedge, compass and the quadratrix: no two
constructible points are at distance `∛2`. -/
def Target : Prop :=
    ∀ a b : ℂ, Constructible a → Constructible b → dist a b ^ 3 ≠ 2

end OMA.S_mo_488066
end CurveTargetsBlock

/- QuadratrixDescent.lean -/
section QuadratrixDescentBlock

/- Adapted from Ethant35, reductions/mo-488066.R2.lean (Apache-2.0).
Replaced the import and reference to the unproved declaration with its type. -/

-- Credit: @Ethant35
/-!
# A cubic obstruction for exceptional angles

Only two possible sources of a new pure cubic remain below. They are
field-theoretic questions, independent of the geometry. Neither assumes
that any particular number or point is constructible.

We keep independent angles s with their cotangents in a real field K.
The number of angles is an upper bound for the transcendence degree of K.
If a new angle is rationally dependent, Chebyshev polynomials and the field
trace handle angle division. If either coordinate is transcendental, rational
functions and a quadratic suffice. Thus only a simultaneous algebraicity
exception at an independent angle could matter.

Schanuel for purely imaginary arguments would exclude these exceptions:
apply it to twice i times the enlarged family. The corresponding exponentials
are rational in i and the cotangents, or one when the sine vanishes.
Here the hypotheses only ask for descent of pure cubics at such exceptions.
-/

-- Lean 4.34.1 sometimes needs longer instance search. The multiplicity
-- calculation in base_cubic is also made explicit.
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

namespace OMA.R_mo_488066_R2

open OMA.S_mo_488066

/-- Evaluation at an existing field element. At an independent argument,
an algebraic cotangent does not introduce a new real pure cubic. -/
def H1 : Prop :=
  ∀ (K : Subfield ℝ) (s : Set ℝ), s.Finite → LinearIndepOn ℚ id s →
    (∀ u ∈ s, u ∈ K ∧ Real.cot u ∈ K) → Algebra.trdeg ℚ K ≤ s.ncard →
    ∀ t : ℝ, t ∈ K → t ∉ Submodule.span ℚ s → t ≠ 0 → |t| < Real.pi →
      IsAlgebraic K (Real.cot t) →
      ∀ x : ℝ, x ∈ IntermediateField.adjoin K {Real.cot t} → x ^ 3 ∈ K → x ∈ K

/-- A new algebraic argument with algebraic cotangent. Here only the field
generated by the argument itself matters. The other coordinate will cost
at most a quadratic extension, even for an oblique line or a circle. -/
def H2 : Prop :=
  ∀ (K : Subfield ℝ) (s : Set ℝ), s.Finite → LinearIndepOn ℚ id s →
    (∀ u ∈ s, u ∈ K ∧ Real.cot u ∈ K) → Algebra.trdeg ℚ K ≤ s.ncard →
    ∀ t : ℝ, t ∉ K → t ≠ 0 → |t| < Real.pi →
      IsAlgebraic K t → IsAlgebraic K (Real.cot t) →
      ∀ x : ℝ, x ∈ IntermediateField.adjoin K {t} → x ^ 3 ∈ K → x ∈ K

open IntermediateField Polynomial in
theorem rational_function_rank (F : Type) [Field F] : Algebra.trdeg F (RatFunc F) = 1 := by
  let : FaithfulSMul (Polynomial F) (RatFunc F) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (IsFractionRing.injective ..)
  let : Algebra.IsAlgebraic (Polynomial F) (RatFunc F) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial F))
  rw [← trdeg_add_eq F (Polynomial F), Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]

/- The field of rational functions adds one parameter and no new algebraic constants. -/
open IntermediateField in
theorem free_step (K : Subfield ℝ) (t : ℝ) (ht : Transcendental K t) :
    ∃ L : Subfield ℝ, K ≤ L ∧ t ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K + 1 ∧ ∀ x : ℝ, x ∈ L → x ^ 3 ∈ K → x ∈ K := by
  let E := K⟮t⟯
  let e := RatFunc.algEquivOfTranscendental t ht
  refine ⟨E.toSubfield, fun x hx => E.algebraMap_mem ⟨x, hx⟩,
    mem_adjoin_simple_self K t, ?_, ?_⟩
  · have : FaithfulSMul K K⟮t⟯ :=
      (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap K K⟮t⟯).injective
    change Algebra.trdeg ℚ K⟮t⟯ ≤ _
    rw [← trdeg_add_eq ℚ K, ← e.trdeg_eq, rational_function_rank]
  intro x hx hx3
  let y : E := ⟨x, hx⟩
  let c : K := ⟨x ^ 3, hx3⟩
  have he : y ^ 3 = algebraMap K E c := by
    apply Subtype.ext
    rfl
  have halg : IsAlgebraic K (e.symm y) := by
    apply IsAlgebraic.of_pow (n := 3) (by decide)
    rw [← map_pow, he, e.symm.commutes]
    exact isAlgebraic_algebraMap c
  have hconst : ∃ a, e.symm y = RatFunc.C a := by
    by_contra hn
    exact RatFunc.transcendental_of_ne_C _ hn halg
  obtain ⟨a, ha⟩ := hconst
  rw [← RatFunc.algebraMap_eq_C] at ha
  have hy : y = algebraMap K E a := by
    rw [← e.apply_symm_apply y, ha, e.commutes]
  have hval : x = (a : ℝ) := congrArg (fun r : E => (r : ℝ)) hy
  exact hval.symm ▸ a.property

/- The norm of x has the same cube as x to the degree of the extension.
   Since both are real, x or x² belongs to the ground field. In the latter
   case dividing x³ by x² gives x whenever the denominator is nonzero. -/
open IntermediateField in
theorem norm_descent {K : Subfield ℝ} (E : IntermediateField K ℝ)
    [FiniteDimensional K E] (hd : Module.finrank K E ≤ 2)
    (x : ℝ) (hx : x ∈ E.toSubfield) (hx3 : x ^ 3 ∈ K) : x ∈ K := by
  let y : E := ⟨x, hx⟩
  let c : K := ⟨x ^ 3, hx3⟩
  have he : y ^ 3 = algebraMap K E c := by
    apply Subtype.ext
    rfl
  have hnorm : (Algebra.norm K y) ^ 3 = c ^ Module.finrank K E := by
    rw [← map_pow, he, Algebra.norm_algebraMap]
  have hval : ((Algebra.norm K y : K) : ℝ) ^ 3 = (x ^ 3) ^ Module.finrank K E := by
    exact congrArg (fun r : K => (r : ℝ)) hnorm
  rw [← pow_mul, mul_comm, pow_mul] at hval
  have hxpow : x ^ Module.finrank K E ∈ K := by
    rw [← (show Odd 3 by decide).pow_inj.mp hval]
    exact (Algebra.norm K y).property
  have hp : 0 < Module.finrank K E := Module.finrank_pos
  rcases (show Module.finrank K E = 1 ∨ Module.finrank K E = 2 by omega) with h | h
  · simpa only [h, pow_one] using hxpow
  · rw [h] at hxpow
    by_cases h0 : x = 0
    · rw [h0]; exact K.zero_mem
    have heq : x = x ^ 3 / x ^ 2 := by field_simp
    exact heq.symm ▸ K.div_mem hx3 hxpow

open IntermediateField Polynomial in
theorem quadratic_step (K : Subfield ℝ) (a b c t : ℝ) (ha : a ∈ K) (hb : b ∈ K)
    (hc : c ∈ K) (hn : a ≠ 0) (he : a * t ^ 2 + b * t + c = 0) :
    ∃ L : Subfield ℝ, K ≤ L ∧ t ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K ∧ ∀ x : ℝ, x ∈ L → x ^ 3 ∈ K → x ∈ K := by
  let A : K := ⟨a, ha⟩
  let B : K := ⟨b, hb⟩
  let D : K := ⟨c, hc⟩
  let f : Polynomial K := C A * X ^ 2 + C B * X + C D
  have hA : A ≠ 0 := fun h => hn (congrArg Subtype.val h)
  have hf : f.natDegree = 2 := natDegree_quadratic hA
  have hne : f ≠ 0 := fun h => by simp [h] at hf
  have hz : aeval t f = 0 := by
    simp only [f, map_add, map_mul, map_pow, aeval_C, aeval_X]
    exact he
  have hi : IsIntegral K t := (show IsAlgebraic K t from ⟨f, hne, hz⟩).isIntegral
  have := IntermediateField.adjoin.finiteDimensional hi
  have hd : Module.finrank K K⟮t⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hi, ← hf]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K t hz) hne
  refine ⟨(K⟮t⟯).toSubfield, fun x hx => (K⟮t⟯).algebraMap_mem ⟨x, hx⟩,
    mem_adjoin_simple_self K t, ?_, norm_descent _ hd⟩
  change Algebra.trdeg ℚ K⟮t⟯ ≤ _
  have hzdeg : Algebra.trdeg K K⟮t⟯ = 0 :=
    trdeg_eq_zero_iff.mpr (IntermediateField.isAlgebraic_adjoin_simple hi)
  rw [← trdeg_add_eq ℚ K, hzdeg, add_zero]

theorem base_degree : Algebra.trdeg ℚ (⊥ : Subfield ℝ) = 0 := by
  rw [Subfield.bot_eq_of_charZero]
  apply trdeg_eq_zero_iff.mpr
  constructor
  intro x
  obtain ⟨q, hq⟩ := RingHom.mem_fieldRange.mp x.property
  have he : algebraMap ℚ (algebraMap ℚ ℝ).fieldRange q = x := by
    apply Subtype.ext
    simpa using hq
  rw [← he]
  exact isAlgebraic_algebraMap q

theorem base_cubic (x : ℝ) (hx : x ∈ (⊥ : Subfield ℝ)) : x ^ 3 ≠ 2 := by
  intro h
  rw [Subfield.bot_eq_of_charZero] at hx
  obtain ⟨q, hq⟩ := RingHom.mem_fieldRange.mp hx
  have hirr : Irrational x := irrational_nrt_of_n_not_dvd_multiplicity 3
    (m := 2) (by decide) 2 (by norm_num; exact h) (by
      change multiplicity (2 : ℤ) 2 % 3 ≠ 0
      rw [show multiplicity (2 : ℤ) 2 = 1 from
        multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)]
      decide)
  exact hirr.ne_rat q (by simpa using hq.symm)

theorem two_mem (K : Subfield ℝ) : (2 : ℝ) ∈ K := by
  simpa only [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem

theorem cubic_down {K L : Subfield ℝ} (hK : ∀ x : ℝ, x ∈ K → x ^ 3 ≠ 2)
    (h : ∀ x : ℝ, x ∈ L → x ^ 3 ∈ K → x ∈ K) : ∀ x : ℝ, x ∈ L → x ^ 3 ≠ 2 := by
  intro x hx he
  exact hK x (h x hx (he.symm ▸ two_mem K)) he

theorem outside {K : Subfield ℝ} {t : ℝ} (h : Transcendental K t) : t ∉ K := by
  intro ht
  exact h (isAlgebraic_algebraMap (R := K) (A := ℝ) ⟨t, ht⟩)

theorem distance_square (a b : ℂ) :
    dist a b ^ 2 = (a.re - b.re) ^ 2 + (a.im - b.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- If every conjugate of the generator is real, the trace of a pure cubic
is the degree times that cubic. This descends it without a degree restriction. -/
theorem real_descent {K : Subfield ℝ} {u : ℝ} (hu : IsAlgebraic K u)
    (hreal : ∀ σ : ↥(IntermediateField.adjoin K {u}) →ₐ[K] ℂ,
      (σ (IntermediateField.AdjoinSimple.gen K u)).im = 0) :
    ∃ L : Subfield ℝ, K ≤ L ∧ u ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K ∧ ∀ x : ℝ, x ∈ L → x ^ 3 ∈ K → x ∈ K := by
  let E := IntermediateField.adjoin K {u}
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hu.isIntegral
  refine ⟨E.toSubfield, fun x hx => E.algebraMap_mem ⟨x, hx⟩,
    IntermediateField.mem_adjoin_simple_self K u, ?_, ?_⟩
  · have hzdeg : Algebra.trdeg K E = 0 :=
      trdeg_eq_zero_iff.mpr (IntermediateField.isAlgebraic_adjoin_simple hu.isIntegral)
    have : FaithfulSMul K E :=
      (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap K E).injective
    change Algebra.trdeg ℚ E ≤ _
    rw [← trdeg_add_eq ℚ K, hzdeg, add_zero]
  intro x hx hx3
  let y : E := ⟨x, hx⟩
  let c : K := ⟨x ^ 3, hx3⟩
  have he : y ^ 3 = algebraMap K E c := by apply Subtype.ext; rfl
  have hfix (σ : E →ₐ[K] ℂ) : σ y = (x : ℂ) := by
    let τ := (Complex.conjAe.restrictScalars K).toAlgHom.comp σ
    have hagree : τ = σ := by
      apply IntermediateField.adjoin_algHom_ext K
      intro v hv
      obtain rfl := Set.mem_singleton_iff.mp hv
      exact Complex.conj_eq_iff_im.mpr (hreal σ)
    have hr : starRingEnd ℂ (σ y) = σ y := DFunLike.congr_fun hagree y
    obtain ⟨r, hr'⟩ := Complex.conj_eq_iff_real.mp hr
    have hc : (σ y) ^ 3 = (↑(x ^ 3) : ℂ) := by
      rw [← map_pow, he, σ.commutes]; rfl
    rw [hr', ← Complex.ofReal_pow] at hc
    rw [hr', (show Odd 3 by decide).pow_inj.mp (Complex.ofReal_injective hc)]
  have htr := trace_eq_sum_embeddings ℂ (K := ↥K) (L := ↥E) (x := y)
  simp_rw [hfix] at htr
  rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul] at htr
  let d := Module.finrank K E
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ↥K) (M := ↥E)).ne'
  have ht : ((Algebra.trace K E y : K) : ℝ) = (d : ℝ) * x := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    exact htr
  have heq : x = ((Algebra.trace K E y : K) : ℝ) / d := by
    rw [ht, mul_div_cancel_left₀ _ hd]
  rw [heq]
  exact K.div_mem (Algebra.trace K E y).property (by simp)

open Polynomial Polynomial.Chebyshev in
theorem chebyshev_real {z : ℂ} (n : ℕ) (hn : 0 < n) (x : ℝ)
    (he : (T ℂ n).eval z = ↑(Real.cos x)) : z.im = 0 := by
  obtain ⟨θ, rfl⟩ := Complex.cos_surjective z
  rw [T_complex_cos, Complex.ofReal_cos, Int.cast_natCast] at he
  obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.mp he.symm
  · have ht : θ = ↑((2 * (k : ℝ) * Real.pi + x) / n) := by
      push_cast
      apply (eq_div_iff (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)).mpr
      rw [mul_comm]; exact hk
    rw [ht, ← Complex.ofReal_cos, Complex.ofReal_im]
  · have ht : θ = ↑((2 * (k : ℝ) * Real.pi - x) / n) := by
      push_cast
      apply (eq_div_iff (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)).mpr
      rw [mul_comm]; exact hk
    rw [ht, ← Complex.ofReal_cos, Complex.ofReal_im]

open Polynomial Polynomial.Chebyshev IntermediateField in
theorem divide_angle {K : Subfield ℝ} {t : ℝ} (n : ℕ) (hn : 0 < n)
    (h : Real.cos (n * t) ∈ K) :
    ∃ L : Subfield ℝ, K ≤ L ∧ Real.cos t ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K ∧ ∀ x : ℝ, x ∈ L → x ^ 3 ∈ K → x ∈ K := by
  let a : K := ⟨Real.cos (n * t), h⟩
  let f := T K n - Polynomial.C a
  have hf : f ≠ 0 := by
    have hd : f.natDegree = n := by unfold f; rw [natDegree_sub_C, natDegree_T]; rfl
    intro he
    rw [he, natDegree_zero] at hd
    exact hn.ne hd
  have hz : aeval (Real.cos t) f = 0 := by
    simp only [f, map_sub, aeval_T, Polynomial.aeval_C, T_real_cos, Int.cast_natCast]
    exact sub_self _
  apply real_descent (u := Real.cos t) (K := K) ⟨f, hf, hz⟩
  intro σ
  let y := AdjoinSimple.gen K (Real.cos t)
  have hroot : aeval y f = 0 := by
    let ι : ↥(K⟮Real.cos t⟯) →ₐ[K] ℝ := (K⟮Real.cos t⟯).val
    apply ι.injective
    change ι (aeval y f) = ι 0
    rw [← aeval_algHom_apply ι, map_zero]
    exact hz
  have hp : aeval (σ y) f = 0 := by rw [aeval_algHom_apply, hroot, map_zero]
  rw [show f = T K n - Polynomial.C a from rfl, map_sub, sub_eq_zero, aeval_T,
    Polynomial.aeval_C] at hp
  exact chebyshev_real n hn (n * t) hp

theorem double_angle {K : Subfield ℝ} {t : ℝ} (h : Real.cot t ∈ K) :
    Real.sin (2 * t) ∈ K ∧ Real.cos (2 * t) ∈ K := by
  rw [Real.sin_two_mul, Real.cos_two_mul']
  by_cases hz : Real.sin t = 0
  · have hc := Real.sin_sq_add_cos_sq t
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_add] at hc
    simp [hz, hc]
  have hden : Real.cot t ^ 2 + 1 = 1 / Real.sin t ^ 2 := by
    rw [Real.cot_eq_cos_div_sin, div_pow]
    field_simp
    linarith only [Real.sin_sq_add_cos_sq t]
  have hsq : Real.sin t ^ 2 ∈ K := by
    have hm := K.inv_mem (K.add_mem (K.pow_mem h 2) K.one_mem)
    rw [hden, one_div, inv_inv] at hm
    exact hm
  have hmul : Real.sin t * Real.cos t ∈ K := by
    have he : Real.sin t * Real.cos t = Real.cot t * Real.sin t ^ 2 := by
      rw [Real.cot_eq_cos_div_sin]
      field_simp
    rw [he]
    exact K.mul_mem h hsq
  rw [mul_assoc, show Real.cos t ^ 2 = 1 - Real.sin t ^ 2 by
    linarith only [Real.sin_sq_add_cos_sq t]]
  exact ⟨K.mul_mem (two_mem K) hmul, K.sub_mem (K.sub_mem K.one_mem hsq) hsq⟩

theorem angle_sum {K : Subfield ℝ} {x y : ℝ} (hx : Real.sin x ∈ K ∧ Real.cos x ∈ K)
    (hy : Real.sin y ∈ K ∧ Real.cos y ∈ K) :
    Real.sin (x + y) ∈ K ∧ Real.cos (x + y) ∈ K := by
  rw [Real.sin_add, Real.cos_add]
  exact ⟨K.add_mem (K.mul_mem hx.1 hy.2) (K.mul_mem hx.2 hy.1),
    K.sub_mem (K.mul_mem hx.2 hy.2) (K.mul_mem hx.1 hy.1)⟩

theorem angle_nat {K : Subfield ℝ} {x : ℝ} (hx : Real.sin x ∈ K ∧ Real.cos x ∈ K)
    (n : ℕ) : Real.sin (n * x) ∈ K ∧ Real.cos (n * x) ∈ K := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact angle_sum ih hx

theorem angle_int {K : Subfield ℝ} {x : ℝ} (hx : Real.sin x ∈ K ∧ Real.cos x ∈ K)
    (n : ℤ) : Real.sin (n * x) ∈ K ∧ Real.cos (n * x) ∈ K := by
  cases n with
  | ofNat n => simpa only [Int.cast_natCast, Int.ofNat_eq_natCast] using angle_nat hx n
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, Real.sin_neg, Real.cos_neg]
    have hh := angle_nat hx (n+1)
    exact ⟨K.neg_mem hh.1, hh.2⟩

/-- Clear the rational denominators before invoking angle division. Both
trigonometric coordinates are retained so that sums remain in the field. -/
theorem clear_angles {K : Subfield ℝ} {s : Set ℝ}
    (hs : ∀ u ∈ s, u ∈ K ∧ Real.cot u ∈ K) {t : ℝ} (ht : t ∈ Submodule.span ℚ s) :
    t ∈ K ∧ ∃ n : ℕ, 0 < n ∧ Real.sin (n * (2 * t)) ∈ K ∧ Real.cos (n * (2 * t)) ∈ K := by
  induction ht using Submodule.span_induction with
  | mem u hu => exact ⟨(hs u hu).1, 1, by decide, by simpa using double_angle (hs u hu).2⟩
  | zero => exact ⟨K.zero_mem, 1, by decide, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨h₁, n, hn, hnx⟩ := hx
    obtain ⟨h₂, m, hm, hmy⟩ := hy
    refine ⟨K.add_mem h₁ h₂, n * m, Nat.mul_pos hn hm, ?_⟩
    rw [show (↑(n * m) : ℝ) * (2 * (x + y)) =
      m * (n * (2 * x)) + n * (m * (2 * y)) by push_cast; ring]
    exact angle_sum (angle_nat hnx m) (angle_nat hmy n)
  | smul q x _ hx =>
    obtain ⟨h, n, hn, hnx⟩ := hx
    rw [Rat.smul_def]
    refine ⟨K.mul_mem (by simp) h, n * q.den, Nat.mul_pos hn q.den_pos, ?_⟩
    have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    rw [show (↑(n * q.den) : ℝ) * (2 * (↑q * x)) = q.num * (n * (2 * x)) by
      rw [Nat.cast_mul, Rat.cast_def]
      field_simp]
    exact angle_int hnx q.num

theorem sin_nonzero {t : ℝ} (ht : t ≠ 0) (hpi : |t| < Real.pi) : Real.sin t ≠ 0 := by
  rcases ht.lt_or_gt with h | h
  · have hh := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith only [(abs_lt.mp hpi).1])
    rw [Real.sin_neg] at hh
    exact (neg_pos.mp hh).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi h (abs_lt.mp hpi).2).ne'

theorem dependent_step {K : Subfield ℝ} {s : Set ℝ}
    (hs : ∀ u ∈ s, u ∈ K ∧ Real.cot u ∈ K) {t : ℝ} (hspan : t ∈ Submodule.span ℚ s)
    (ht : t ≠ 0) (hpi : |t| < Real.pi) :
    ∃ L : Subfield ℝ, K ≤ L ∧ t ∈ L ∧ Real.cot t ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K ∧ ∀ x : ℝ, x ∈ L → x ^ 3 ∈ K → x ∈ K := by
  obtain ⟨htK, n, hn, _, hcos⟩ := clear_angles hs hspan
  obtain ⟨L, hKL, hcL, hdL, hL⟩ := divide_angle n hn hcos
  have hs0 := sin_nonzero ht hpi
  have ha : 1 - Real.cos (2 * t) ≠ 0 := by
    rw [Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq t
    nlinarith [sq_pos_of_ne_zero hs0]
  have he : (1 - Real.cos (2 * t)) * Real.cot t ^ 2 + 0 * Real.cot t +
      -(1 + Real.cos (2 * t)) = 0 := by
    rw [Real.cos_two_mul', Real.cot_eq_cos_div_sin]
    have h := Real.sin_sq_add_cos_sq t
    rw [show 1 - (Real.cos t ^ 2 - Real.sin t ^ 2) = 2 * Real.sin t ^ 2 by linarith,
      show 1 + (Real.cos t ^ 2 - Real.sin t ^ 2) = 2 * Real.cos t ^ 2 by linarith]
    field_simp
    ring
  obtain ⟨M, hLM, hm, hdM, hM⟩ := quadratic_step L _ _ _ _
    (L.sub_mem L.one_mem hcL) L.zero_mem (L.neg_mem (L.add_mem L.one_mem hcL)) ha he
  exact ⟨M, hKL.trans hLM, hLM (hKL htK), hm, hdM.trans hdL,
    fun r hr hr3 => hL r (hM r hr (hKL hr3)) hr3⟩

theorem algebraic_step {K : Subfield ℝ} {t : ℝ} (ht : IsAlgebraic K t)
    (h : ∀ x : ℝ, x ∈ IntermediateField.adjoin K {t} → x ^ 3 ∈ K → x ∈ K) :
    ∃ L : Subfield ℝ, K ≤ L ∧ t ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K + 1 ∧ ∀ x : ℝ, x ∈ L → x ^ 3 ∈ K → x ∈ K := by
  let E := IntermediateField.adjoin K {t}
  refine ⟨E.toSubfield, fun x hx => E.algebraMap_mem ⟨x, hx⟩,
    IntermediateField.mem_adjoin_simple_self K t, ?_, h⟩
  have hz : Algebra.trdeg K E = 0 :=
    trdeg_eq_zero_iff.mpr (IntermediateField.isAlgebraic_adjoin_simple ht.isIntegral)
  have : FaithfulSMul K E :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap K E).injective
  change Algebra.trdeg ℚ E ≤ _
  rw [← trdeg_add_eq ℚ K, hz, add_zero]
  exact le_add_of_nonneg_right zero_le

/-- A comparison with Schanuel's conjecture, using the hypothesized statement
from FormalConjectures.Wikipedia.Schanuel. We apply it only on the imaginary axis. -/
theorem angular_bound
    (sc : ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
      n ≤ Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))))
    (K : Subfield ℝ) (s : Set ℝ) (hsf : s.Finite) (hsi : LinearIndepOn ℚ id s)
    (hsm : ∀ u ∈ s, u ∈ K ∧ Real.cot u ∈ K) : s.ncard ≤ Algebra.trdeg ℚ K := by
  let := hsf.fintype
  let e : Fin s.ncard ≃ s := (Fintype.equivFinOfCardEq
    (show Fintype.card s = s.ncard by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card])).symm
  let x : Fin s.ncard → ℝ := fun j => (e j).val
  have hx : LinearIndependent ℚ x := hsi.comp e e.injective
  let f := (LinearMap.mulLeft ℚ ((2 : ℂ) * Complex.I)).comp
    (Complex.ofRealAm.restrictScalars ℚ).toLinearMap
  have hf : Function.Injective f := by
    intro a b he
    exact Complex.ofReal_injective <| mul_left_cancel₀
      (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero) he
  have hbound := sc s.ncard (f ∘ x) (hx.map' f (LinearMap.ker_eq_bot.mpr hf))
  let L := algebraicClosure K ℂ
  have hI : Complex.I ∈ L := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    simpa only [map_neg, map_one] using isAlgebraic_algebraMap (A := ℂ) (-1 : K)
  have hmem {a : ℝ} (ha : a ∈ K) : (a : ℂ) ∈ L := L.algebraMap_mem ⟨a, ha⟩
  have hle : IntermediateField.adjoin ℚ (Set.range (f ∘ x) ∪ Set.range (Complex.exp ∘ f ∘ x))
      ≤ L.restrictScalars ℚ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact L.mul_mem (L.mul_mem (by simp) hI) (hmem (hsm _ (e j).property).1)
    · have hd := double_angle (hsm _ (e j).property).2
      change Complex.exp (2 * Complex.I * (x j : ℂ)) ∈ L
      rw [show 2 * Complex.I * (x j : ℂ) = ↑(2 * x j) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      exact L.add_mem (hmem hd.2) (L.mul_mem (hmem hd.1) hI)
  have htr := trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)
  have heq : Algebra.trdeg ℚ L = Algebra.trdeg ℚ K := by
    have : FaithfulSMul K L :=
      (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap K L).injective
    have hzero : Algebra.trdeg K L = 0 := trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic K ℂ)
    rw [← trdeg_add_eq ℚ K, hzero, add_zero]
  exact (hbound.trans htr).trans_eq heq

theorem schanuel_suffices
    (sc : ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
      n ≤ Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))) :
    H1 ∧ H2 := by
  have exclude (K : Subfield ℝ) (s : Set ℝ) (hsf : s.Finite) (hsi : LinearIndepOn ℚ id s)
      (hsm : ∀ u ∈ s, u ∈ K ∧ Real.cot u ∈ K) (hdeg : Algebra.trdeg ℚ K ≤ s.ncard)
      (t : ℝ) (hspan : t ∉ Submodule.span ℚ s) (ht : IsAlgebraic K t)
      (hc : IsAlgebraic K (Real.cot t)) : False := by
    let L := algebraicClosure K ℝ
    have : FaithfulSMul K L :=
      (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap K L).injective
    have hzero : Algebra.trdeg K L = 0 := trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic K ℝ)
    have hKL : K ≤ L.toSubfield := fun x hx => L.algebraMap_mem ⟨x, hx⟩
    have hm : ∀ u ∈ insert t s, u ∈ L.toSubfield ∧ Real.cot u ∈ L.toSubfield := by
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact ⟨mem_algebraicClosure_iff.mpr ht, mem_algebraicClosure_iff.mpr hc⟩
      · exact ⟨hKL (hsm _ hu).1, hKL (hsm _ hu).2⟩
    have hh := angular_bound sc _ _ (hsf.insert t) (hsi.id_insert hspan) hm
    change ↑(insert t s).ncard ≤ Algebra.trdeg ℚ L at hh
    have hnot : t ∉ s := fun h => hspan (Submodule.subset_span h)
    rw [Set.ncard_insert_of_notMem hnot hsf, ← trdeg_add_eq ℚ K, hzero, add_zero] at hh
    exact (Nat.not_succ_le_self s.ncard) (by exact_mod_cast hh.trans hdeg)
  constructor
  · intro K s hsf hsi hsm hdeg t ht hn _ _ hc
    exact (exclude K s hsf hsi hsm hdeg t hn
      (isAlgebraic_algebraMap (R := K) (A := ℝ) ⟨t, ht⟩) hc).elim
  · intro K s hsf hsi hsm hdeg t hn _ _ ht hc
    have hspan : t ∉ Submodule.span ℚ s := fun h => hn (clear_angles hsm h).1
    exact (exclude K s hsf hsi hsm hdeg t hspan ht hc).elim

/-- Equations over the ground field. Use a line normal, or normalize the
coefficient of x² + y² in the circle equation to one. -/
theorem equations (K : Subfield ℝ) {a b : ℂ} {S : Set ℂ}
    (ha : a.re ∈ K ∧ a.im ∈ K) (hb : b.re ∈ K ∧ b.im ∈ K)
    (hab : a ≠ b) (hs : IsDrawn a b S) :
    (∃ u v w : ℝ, u ∈ K ∧ v ∈ K ∧ w ∈ K ∧ (u ≠ 0 ∨ v ≠ 0) ∧
      ∀ z : ℂ, z ∈ S ↔ u * z.re + v * z.im = w) ∨
    (∃ u v w : ℝ, u ∈ K ∧ v ∈ K ∧ w ∈ K ∧
      ∀ z : ℂ, z ∈ S ↔ z.re ^ 2 + z.im ^ 2 = u * z.re + v * z.im + w) := by
  rcases hs with rfl | rfl
  · left
    let u := b.im - a.im
    let v := a.re - b.re
    have hu : u ∈ K := K.sub_mem hb.2 ha.2
    have hv : v ∈ K := K.sub_mem ha.1 hb.1
    have hn : u ≠ 0 ∨ v ≠ 0 := by
      by_contra! h
      exact hab (Complex.ext (sub_eq_zero.mp h.2) (sub_eq_zero.mp h.1).symm)
    refine ⟨u, v, u * a.re + v * a.im, hu, hv,
      K.add_mem (K.mul_mem hu ha.1) (K.mul_mem hv ha.2), hn, ?_⟩
    intro z
    constructor
    · rintro ⟨t, rfl⟩
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, add_zero, u, v]
      ring
    · intro h
      have he : u * (z.re - a.re) = -v * (z.im - a.im) := by linarith
      rcases hn with h₁ | h₂
      · refine ⟨(z.im - a.im) / u, Complex.ext ?_ ?_⟩
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_re, zero_mul, sub_zero]
          rw [show b.re - a.re = -v by unfold v; ring]
          field_simp
          linarith
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_im, zero_mul, add_zero]
          change z.im = a.im + (z.im - a.im) / u * u
          rw [div_mul_cancel₀ _ h₁]; ring
      · refine ⟨(a.re - z.re) / v, Complex.ext ?_ ?_⟩
        · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_re, zero_mul, sub_zero]
          rw [show b.re - a.re = -v by unfold v; ring, mul_neg, div_mul_cancel₀ _ h₂]
          ring
        · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.sub_im, zero_mul, add_zero]
          change z.im = a.im + (a.re - z.re) / v * u
          field_simp
          linarith
  · right
    refine ⟨2 * a.re, 2 * a.im, (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 -
        (a.re ^ 2 + a.im ^ 2), K.mul_mem (two_mem K) ha.1, K.mul_mem (two_mem K) ha.2,
        K.sub_mem (K.add_mem (K.pow_mem (K.sub_mem hb.1 ha.1) 2)
          (K.pow_mem (K.sub_mem hb.2 ha.2) 2))
          (K.add_mem (K.pow_mem ha.1 2) (K.pow_mem ha.2 2)), ?_⟩
    intro z
    change dist z a = dist b a ↔ _
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distance_square, distance_square]
    constructor <;> intro h <;> linarith only [h]

/-- Parallel lines sharing a point agree. -/
theorem parallel_imp {u v w a b c x y : ℝ}
    (h : u * x + v * y = w) (g : a * x + b * y = c)
    (hn : u ≠ 0 ∨ v ≠ 0) (hd : u * b - v * a = 0)
    {p q : ℝ} (hp : u * p + v * q = w) : a * p + b * q = c := by
  rcases hn with hu | hv
  · apply mul_left_cancel₀ hu
    linear_combination a * hp - a * h + u * g + (q - y) * hd
  · apply mul_left_cancel₀ hv
    linear_combination b * hp - b * h + v * g - (p - x) * hd

theorem meet_lines {K : Subfield ℝ} {S T : Set ℂ} {z : ℂ}
    (hne : S ≠ T) (hs : z ∈ S) (ht : z ∈ T)
    {u v w a b c : ℝ} (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K)
    (hn : u ≠ 0 ∨ v ≠ 0) (hS : ∀ p : ℂ, p ∈ S ↔ u * p.re + v * p.im = w)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hm : a ≠ 0 ∨ b ≠ 0) (hT : ∀ p : ℂ, p ∈ T ↔ a * p.re + b * p.im = c) :
    z.re ∈ K ∧ z.im ∈ K := by
  have h := (hS z).mp hs
  have g := (hT z).mp ht
  have hd : u * b - v * a ≠ 0 := by
    intro hzero
    apply hne
    ext p
    rw [hS, hT]
    exact ⟨parallel_imp h g hn hzero, parallel_imp g h hm (by linarith)⟩
  have hdK := K.sub_mem (K.mul_mem hu hb) (K.mul_mem hv ha)
  have hx : z.re = (w * b - v * c) / (u * b - v * a) := by
    apply (eq_div_iff hd).mpr
    linear_combination b * h - v * g
  have hy : z.im = (u * c - w * a) / (u * b - v * a) := by
    apply (eq_div_iff hd).mpr
    linear_combination u * g - a * h
  rw [hx, hy]
  exact ⟨K.div_mem (K.sub_mem (K.mul_mem hw hb) (K.mul_mem hv hc)) hdK,
    K.div_mem (K.sub_mem (K.mul_mem hu hc) (K.mul_mem hw ha)) hdK⟩

/-- Eliminate y from a line and a circle without dividing by v, so the
resulting quadratic has positive leading coefficient even for a vertical line. -/
theorem eliminate {K : Subfield ℝ} {u v w a b c x y : ℝ}
    (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) (hn : u ≠ 0 ∨ v ≠ 0)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hl : u * x + v * y = w) (hg : x ^ 2 + y ^ 2 = a * x + b * y + c) :
    ∃ A B C : ℝ, A ∈ K ∧ B ∈ K ∧ C ∈ K ∧ A ≠ 0 ∧ A * x ^ 2 + B * x + C = 0 := by
  refine ⟨u ^ 2 + v ^ 2, b * u * v - 2 * u * w - a * v ^ 2,
    w ^ 2 - b * w * v - c * v ^ 2, K.add_mem (K.pow_mem hu 2) (K.pow_mem hv 2),
    K.sub_mem (K.sub_mem (K.mul_mem (K.mul_mem hb hu) hv)
      (K.mul_mem (K.mul_mem (two_mem K) hu) hw)) (K.mul_mem ha (K.pow_mem hv 2)),
    K.sub_mem (K.sub_mem (K.pow_mem hw 2) (K.mul_mem (K.mul_mem hb hw) hv))
      (K.mul_mem hc (K.pow_mem hv 2)), ?_, ?_⟩
  · rcases hn with h | h
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)).ne'
  · linear_combination v ^ 2 * hg - (w - u * x + v * y - b * v) * hl

theorem line_and_circle {K : Subfield ℝ} {u v w a b c x y : ℝ}
    (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) (hn : u ≠ 0 ∨ v ≠ 0)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hl : u * x + v * y = w) (hg : x ^ 2 + y ^ 2 = a * x + b * y + c) :
    ∃ L : Subfield ℝ, K ≤ L ∧ x ∈ L ∧ y ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K ∧ ∀ r : ℝ, r ∈ L → r ^ 3 ∈ K → r ∈ K := by
  obtain ⟨A, B, C, hA, hB, hC, hnA, hx⟩ := eliminate hu hv hw hn ha hb hc hl hg
  obtain ⟨D, E, F, hD, hE, hF, hnD, hy⟩ := eliminate (x := y) (y := x) hv hu hw hn.symm
    hb ha hc (by linarith only [hl]) (by linarith only [hg])
  obtain ⟨L, hKL, hxL, hdL, hcL⟩ := quadratic_step K A B C x hA hB hC hnA hx
  obtain ⟨M, hLM, hyM, hdM, hcM⟩ := quadratic_step L D E F y (hKL hD) (hKL hE) (hKL hF) hnD hy
  exact ⟨M, hKL.trans hLM, hLM hxL, hyM, hdM.trans hdL,
    fun r hr hr3 => hcL r (hcM r hr (hKL hr3)) hr3⟩

/-- The ordinary incidence step. Subtract two normalized circle equations to
obtain the radical axis. Distinctness at a common point excludes a zero normal. -/
theorem ordinary {K : Subfield ℝ} {a b c d z : ℂ} {S T : Set ℂ}
    (ha : a.re ∈ K ∧ a.im ∈ K) (hb : b.re ∈ K ∧ b.im ∈ K)
    (hc : c.re ∈ K ∧ c.im ∈ K) (hd : d.re ∈ K ∧ d.im ∈ K)
    (hab : a ≠ b) (hcd : c ≠ d) (hs : IsDrawn a b S) (ht : IsDrawn c d T)
    (hne : S ≠ T) (hz : z ∈ S) (hz' : z ∈ T) :
    ∃ L : Subfield ℝ, K ≤ L ∧ z.re ∈ L ∧ z.im ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K ∧ ∀ r : ℝ, r ∈ L → r ^ 3 ∈ K → r ∈ K := by
  rcases equations K ha hb hab hs with
    ⟨u,v,w,hu,hv,hw,hn,hS⟩ | ⟨u,v,w,hu,hv,hw,hS⟩ <;>
    rcases equations K hc hd hcd ht with
      ⟨p,q,r,hp,hq,hr,hm,hT⟩ | ⟨p,q,r,hp,hq,hr,hT⟩
  · obtain ⟨hx, hy⟩ := meet_lines hne hz hz' hu hv hw hn hS hp hq hr hm hT
    exact ⟨K, le_rfl, hx, hy, le_rfl, fun _ h _ => h⟩
  · exact line_and_circle hu hv hw hn hp hq hr ((hS z).mp hz) ((hT z).mp hz')
  · exact line_and_circle hp hq hr hm hu hv hw ((hT z).mp hz') ((hS z).mp hz)
  · have h := (hS z).mp hz
    have g := (hT z).mp hz'
    have hn : u - p ≠ 0 ∨ v - q ≠ 0 := by
      by_contra! h0
      obtain rfl := sub_eq_zero.mp h0.1
      obtain rfl := sub_eq_zero.mp h0.2
      have hwr : w = r := by linarith only [h, g]
      apply hne
      ext t
      rw [hS, hT, hwr]
    exact line_and_circle (K.sub_mem hu hp) (K.sub_mem hv hq) (K.sub_mem hr hw) hn
      hu hv hw (by linarith only [h, g]) h

/-- After adjoining a first coordinate outside K, the second coordinate
lies in the resulting field or in a quadratic extension. -/
theorem project {K : Subfield ℝ} {x y : ℝ}
    (hx : x ∉ K)
    (hext : ∃ L : Subfield ℝ, K ≤ L ∧ x ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K + 1 ∧ ∀ r : ℝ, r ∈ L → r ^ 3 ∈ K → r ∈ K)
    (hg : (∃ u v w : ℝ, u ∈ K ∧ v ∈ K ∧ w ∈ K ∧ (u ≠ 0 ∨ v ≠ 0) ∧ u * x + v * y = w) ∨
          (∃ u v w : ℝ, u ∈ K ∧ v ∈ K ∧ w ∈ K ∧ x ^ 2 + y ^ 2 = u * x + v * y + w)) :
    ∃ L : Subfield ℝ, K ≤ L ∧ x ∈ L ∧ y ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K + 1 ∧ ∀ r : ℝ, r ∈ L → r ^ 3 ∈ K → r ∈ K := by
  obtain ⟨L, hKL, hxL, hdL, hcL⟩ := hext
  rcases hg with ⟨u,v,w,hu,hv,hw,hn,h⟩ | ⟨u,v,w,hu,hv,hw,h⟩
  · have hv0 : v ≠ 0 := by
      intro hv0
      have hu0 := hn.resolve_right (not_ne_iff.mpr hv0)
      have he : x = w / u := by
        apply (eq_div_iff hu0).mpr
        rw [hv0, zero_mul, add_zero] at h
        rw [mul_comm, h]
      exact hx (he.symm ▸ K.div_mem hw hu)
    have hy : y = (w - u * x) / v := by
      apply (eq_div_iff hv0).mpr
      linarith only [h]
    refine ⟨L, hKL, hxL, ?_, hdL, hcL⟩
    rw [hy]
    exact L.div_mem (L.sub_mem (hKL hw) (L.mul_mem (hKL hu) hxL)) (hKL hv)
  · obtain ⟨M, hLM, hyM, hdM, hcM⟩ := quadratic_step L 1 (-v) (x ^ 2 - u * x - w) y L.one_mem
      (L.neg_mem (hKL hv))
      (L.sub_mem (L.sub_mem (L.pow_mem hxL 2) (L.mul_mem (hKL hu) hxL)) (hKL hw))
      one_ne_zero (by linarith only [h])
    exact ⟨M, hKL.trans hLM, hLM hxL, hyM, hdM.trans hdL,
      fun r hr hr3 => hcL r (hcM r hr (hKL hr3)) hr3⟩

/-- Process a genuinely new angle. If the abscissa is transcendental
we project onto it. Otherwise only the ordinate needs to be adjoined
first, unless it is already in the ground field. -/
theorem independent_step (evalCase : H1) (argCase : H2)
    {K : Subfield ℝ} {s : Set ℝ} (hsf : s.Finite) (hsi : LinearIndepOn ℚ id s)
    (hsm : ∀ u ∈ s, u ∈ K ∧ Real.cot u ∈ K) (hdeg : Algebra.trdeg ℚ K ≤ s.ncard)
    {t : ℝ} (ht : t ≠ 0) (hpi : |t| < Real.pi) (hspan : t ∉ Submodule.span ℚ s)
    {a b z : ℂ} {S : Set ℂ} (ha : a.re ∈ K ∧ a.im ∈ K) (hb : b.re ∈ K ∧ b.im ∈ K)
    (hab : a ≠ b) (hs : IsDrawn a b S) (hz : z ∈ S)
    (hx : z.re = t * Real.cot t) (hy : z.im = t) :
    ∃ L : Subfield ℝ, K ≤ L ∧ z.re ∈ L ∧ z.im ∈ L ∧
      Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K + 1 ∧ ∀ r : ℝ, r ∈ L → r ^ 3 ∈ K → r ∈ K := by
  by_cases hr : IsAlgebraic K z.re
  · have hcot (halg : IsAlgebraic K t) : IsAlgebraic K (Real.cot t) := by
      have hprod := hr.mul halg.inv
      rwa [hx, ← div_eq_mul_inv, mul_div_cancel_left₀ _ ht] at hprod
    by_cases htK : t ∈ K
    · have hv := hcot (isAlgebraic_algebraMap (R := K) (A := ℝ) ⟨t, htK⟩)
      obtain ⟨L, hKL, hcL, hdL, hL⟩ :=
        algebraic_step hv (evalCase K s hsf hsi hsm hdeg t htK hspan ht hpi hv)
      rw [hx, hy]
      exact ⟨L, hKL, L.mul_mem (hKL htK) hcL, hKL htK, hdL, hL⟩
    · have hext : ∃ L : Subfield ℝ, K ≤ L ∧ t ∈ L ∧
          Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K + 1 ∧ ∀ r : ℝ, r ∈ L → r ^ 3 ∈ K → r ∈ K := by
        by_cases halg : IsAlgebraic K t
        · exact algebraic_step halg (argCase K s hsf hsi hsm hdeg t htK ht hpi halg (hcot halg))
        · exact free_step K t halg
      obtain ⟨L, hKL, hvL, hxL, hrest⟩ := project (y := z.re) htK hext (by
        rcases equations K ha hb hab hs with ⟨u,v,w,hu,hv,hw,hn,h⟩ | ⟨u,v,w,hu,hv,hw,h⟩
        · exact Or.inl ⟨v,u,w,hv,hu,hw,hn.symm, by rw [← hy]; linarith only [(h z).mp hz]⟩
        · exact Or.inr ⟨v,u,w,hv,hu,hw, by rw [← hy]; linarith only [(h z).mp hz]⟩)
      exact ⟨L, hKL, hxL, hy.symm ▸ hvL, hrest⟩
  · apply project (outside (K := K) (t := z.re) hr) (free_step K z.re hr)
    rcases equations K ha hb hab hs with ⟨u,v,w,hu,hv,hw,hn,h⟩ | ⟨u,v,w,hu,hv,hw,h⟩
    · exact Or.inl ⟨u,v,w,hu,hv,hw,hn,(h z).mp hz⟩
    · exact Or.inr ⟨u,v,w,hu,hv,hw,(h z).mp hz⟩

/-- Adding a new angle either keeps the old witnesses or inserts the angle
and increases the allowed transcendence degree by one. -/
theorem curve_step (evalCase : H1) (argCase : H2)
    {K : Subfield ℝ} {s : Set ℝ} (hsf : s.Finite) (hsi : LinearIndepOn ℚ id s)
    (hsm : ∀ u ∈ s, u ∈ K ∧ Real.cot u ∈ K) (hdeg : Algebra.trdeg ℚ K ≤ s.ncard)
    (hc : ∀ x : ℝ, x ∈ K → x ^ 3 ≠ 2)
    {a b z : ℂ} {S : Set ℂ} (ha : a.re ∈ K ∧ a.im ∈ K) (hb : b.re ∈ K ∧ b.im ∈ K)
    (hab : a ≠ b) (hs : IsDrawn a b S) (hz : z ∈ S) (hq : z ∈ quadratrix) :
    ∃ L : Subfield ℝ, K ≤ L ∧ z.re ∈ L ∧ z.im ∈ L ∧
      (∀ x : ℝ, x ∈ L → x ^ 3 ≠ 2) ∧
      ∃ w : Set ℝ, w.Finite ∧ LinearIndepOn ℚ id w ∧
        (∀ u ∈ w, u ∈ L ∧ Real.cot u ∈ L) ∧ Algebra.trdeg ℚ L ≤ w.ncard := by
  obtain ⟨t, ht, hpi, he⟩ := hq
  have hx : z.re = t * Real.cot t := by
    rw [he, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hy : z.im = t := by
    rw [he, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  by_cases hspan : t ∈ Submodule.span ℚ s
  · obtain ⟨L, hKL, htL, hctL, hdL, hcL⟩ :=
      dependent_step hsm hspan ht hpi
    refine ⟨L, hKL, hx.symm ▸ L.mul_mem htL hctL, hy.symm ▸ htL, cubic_down hc hcL,
      s, hsf, hsi, ?_, hdL.trans hdeg⟩
    exact fun u hu => ⟨hKL (hsm u hu).1, hKL (hsm u hu).2⟩
  · obtain ⟨L, hKL, hxL, hyL, hdL, hcL⟩ :=
      independent_step evalCase argCase hsf hsi hsm hdeg ht hpi hspan ha hb hab hs hz hx hy
    refine ⟨L, hKL, hxL, hyL, cubic_down hc hcL, insert t s, hsf.insert t, hsi.id_insert hspan,
      ?_, ?_⟩
    · intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · rw [hx] at hxL
        rw [hy] at hyL
        exact ⟨hyL, by simpa only [mul_div_cancel_left₀ _ ht] using L.div_mem hxL hyL⟩
      · exact ⟨hKL (hsm u hu).1, hKL (hsm u hu).2⟩
    · have hnot : t ∉ s := fun h => hspan (Submodule.subset_span h)
      rw [Set.ncard_insert_of_notMem hnot hsf, Nat.cast_add, Nat.cast_one]
      exact hdL.trans (add_le_add_left hdeg _)

/-- The induction hypothesis accepts any earlier field. This lets us concatenate
two unrelated finite construction histories without taking an uncontrolled
compositum of their fields. -/
theorem main : H1 → H2 → OMA.S_mo_488066.Target := by
  intro evalCase argCase
  let good := fun K : Subfield ℝ =>
    (∀ x : ℝ, x ∈ K → x ^ 3 ≠ 2) ∧
    ∃ s : Set ℝ, s.Finite ∧ LinearIndepOn ℚ id s ∧
      (∀ u ∈ s, u ∈ K ∧ Real.cot u ∈ K) ∧ Algebra.trdeg ℚ K ≤ s.ncard
  have h0 : good ⊥ := by
    exact ⟨base_cubic, ∅, Set.finite_empty, linearIndepOn_empty ℚ id,
      by simp, by simp [base_degree]⟩
  have liftCoords {K L : Subfield ℝ} {p : ℂ} (h : K ≤ L) (hp : p.re ∈ K ∧ p.im ∈ K) :
      p.re ∈ L ∧ p.im ∈ L := ⟨h hp.1, h hp.2⟩
  have construct {z : ℂ} (hz : Constructible z) :
      ∀ K : Subfield ℝ, good K → ∃ L : Subfield ℝ, K ≤ L ∧ good L ∧ z.re ∈ L ∧ z.im ∈ L := by
    induction hz with
    | zero => exact fun K hk => ⟨K, le_rfl, hk, by simp⟩
    | one => exact fun K hk => ⟨K, le_rfl, hk, by simp⟩
    | @inter a b c d z S T _ _ _ _ hab hcd hs ht hne hz hz' ia ib ic id' =>
      intro K hk
      obtain ⟨A, hKA, hA, ha⟩ := ia K hk
      obtain ⟨B, hAB, hB, hb⟩ := ib A hA
      obtain ⟨C, hBC, hC, hc⟩ := ic B hB
      obtain ⟨D, hCD, hD, hd⟩ := id' C hC
      have hBD := hBC.trans hCD
      have hAD := hAB.trans hBD
      obtain ⟨L, hDL, hxL, hyL, hdL, hcL⟩ :=
        ordinary (liftCoords hAD ha) (liftCoords hBD hb) (liftCoords hCD hc) hd
          hab hcd hs ht hne hz hz'
      obtain ⟨hn, s, hsf, hsi, hsm, hdeg⟩ := hD
      refine ⟨L, hKA.trans (hAD.trans hDL), ⟨cubic_down hn hcL, s, hsf, hsi,
        ?_, hdL.trans hdeg⟩, hxL, hyL⟩
      exact fun u hu => ⟨hDL (hsm u hu).1, hDL (hsm u hu).2⟩
    | @quadratrix_inter a b z S _ _ hab hs hz hq ia ib =>
      intro K hk
      obtain ⟨A, hKA, hA, ha⟩ := ia K hk
      obtain ⟨B, hAB, hB, hb⟩ := ib A hA
      obtain ⟨hn, s, hsf, hsi, hsm, hdeg⟩ := hB
      obtain ⟨L, hBL, hxL, hyL, hL⟩ :=
        curve_step evalCase argCase hsf hsi hsm hdeg hn (liftCoords hAB ha) hb hab hs hz hq
      exact ⟨L, hKA.trans (hAB.trans hBL), hL, hxL, hyL⟩
  intro a b ha hb
  obtain ⟨A, _, hA, haA⟩ := construct ha ⊥ h0
  obtain ⟨B, hAB, hB, hbB⟩ := construct hb A hA
  have haB := liftCoords hAB haA
  obtain ⟨L, _, hd, _, hc⟩ := quadratic_step B 1 0 (-((a.re - b.re) ^ 2 + (a.im - b.im) ^ 2))
    (dist a b) B.one_mem B.zero_mem
    (B.neg_mem (B.add_mem (B.pow_mem (B.sub_mem haB.1 hbB.1) 2)
      (B.pow_mem (B.sub_mem haB.2 hbB.2) 2))) one_ne_zero (by rw [distance_square]; ring)
  exact cubic_down hB.1 hc _ hd

end OMA.R_mo_488066_R2
end QuadratrixDescentBlock

/- Coordinates.lean -/
section CoordinatesBlock

/-! Complex arithmetic over real coordinate fields. -/
namespace Spiral
open Complex (I normSq)

abbrev FieldR := Subfield ℝ

def Pt (K : FieldR) (z : ℂ) : Prop := z.re ∈ K ∧ z.im ∈ K

variable {K L : FieldR} {a b c d z w : ℂ} {t : ℝ} {S T : Set ℂ}

theorem Pt.up (hz : Pt K z) (hle : K ≤ L) : Pt L z := ⟨hle hz.1,hle hz.2⟩
theorem Pt.zero (K : FieldR) : Pt K 0 := by simp [Pt]
theorem Pt.one (K : FieldR) : Pt K 1 := by simp [Pt]
theorem Pt.imag (K : FieldR) : Pt K I := by simp [Pt]
theorem Pt.real (ht : t ∈ K) : Pt K (t : ℂ) := by simp [Pt,ht]

theorem Pt.add (hz : Pt K z) (hw : Pt K w) : Pt K (z+w) := by
  simp only [Pt,Complex.add_re,Complex.add_im]
  exact ⟨K.add_mem hz.1 hw.1,K.add_mem hz.2 hw.2⟩

theorem Pt.sub (hz : Pt K z) (hw : Pt K w) : Pt K (z-w) := by
  simp only [Pt,Complex.sub_re,Complex.sub_im]
  exact ⟨K.sub_mem hz.1 hw.1,K.sub_mem hz.2 hw.2⟩

theorem Pt.mul (hz : Pt K z) (hw : Pt K w) : Pt K (z*w) := by
  simp only [Pt,Complex.mul_re,Complex.mul_im]
  exact ⟨K.sub_mem (K.mul_mem hz.1 hw.1) (K.mul_mem hz.2 hw.2),
    K.add_mem (K.mul_mem hz.1 hw.2) (K.mul_mem hz.2 hw.1)⟩

theorem Pt.sq (hz : Pt K z) : normSq z ∈ K := by
  rw [Complex.normSq_apply]
  exact K.add_mem (K.mul_mem hz.1 hz.1) (K.mul_mem hz.2 hz.2)

theorem Pt.inv (hz : Pt K z) : Pt K z⁻¹ := by
  simp only [Pt,Complex.inv_re,Complex.inv_im]
  exact ⟨K.div_mem hz.1 hz.sq,K.div_mem (K.neg_mem hz.2) hz.sq⟩

theorem Pt.div (hz : Pt K z) (hw : Pt K w) : Pt K (z/w) := by
  rw [div_eq_mul_inv]
  exact hz.mul hw.inv

noncomputable def unit (t : ℝ) : ℂ := Complex.exp (↑t * I)

theorem unit_ne (t : ℝ) : unit t ≠ 0 := Complex.exp_ne_zero _

theorem unit_sq (t : ℝ) : normSq (unit t) = 1 := by
  rw [unit, ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem unit_sub (t u : ℝ) : unit (t-u) = unit t / unit u := by
  simp only [unit, Complex.ofReal_sub, sub_mul, Complex.exp_sub]

theorem unit_iff : Pt K (unit t) ↔ Real.cos t ∈ K ∧ Real.sin t ∈ K := by
  simp [Pt,unit,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]

end Spiral
end CoordinatesBlock

/- RadicalTrace.lean -/
section RadicalTraceBlock

/-!
Trace components in a radical extension. The ground field can contain
transcendentals and need not contain the n-th roots of unity.
-/
namespace Spiral.Radical
open IntermediateField
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 900000

variable {F : Subfield ℂ} {v : ℂ} {n : ℕ}

/-- An embedding changes the generator by an algebraic phase. -/
theorem ratio (hv : v ≠ 0) (hp : v ^ n ∈ F) (σ : F⟮v⟯ →ₐ[F] ℂ) :
    (v / σ (AdjoinSimple.gen F v)) ^ n = 1 := by
  let u := AdjoinSimple.gen F v
  have he : u ^ n = algebraMap F F⟮v⟯ (⟨v^n,hp⟩ : F) := by
    apply Subtype.ext
    rfl
  change (v / σ u) ^ n = 1
  rw [div_pow,← map_pow,he,σ.commutes]
  exact div_self (pow_ne_zero n hv)

noncomputable def component (z : F⟮v⟯) (j : ℕ) : ℂ :=
  v ^ j * algebraMap F ℂ
    (Algebra.trace F F⟮v⟯ (z / (AdjoinSimple.gen F v) ^ j))

theorem expand [FiniteDimensional F F⟮v⟯] (z : F⟮v⟯) (j : ℕ) :
    component z j = ∑ σ : F⟮v⟯ →ₐ[F] ℂ, (v / σ (AdjoinSimple.gen F v))^j * σ z := by
  rw [component,trace_eq_sum_embeddings ℂ,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_div₀,map_pow,div_pow]
  ring

variable {A : FieldR} [Algebra A F] [IsScalarTower A F ℂ]

theorem alg [FiniteDimensional F F⟮v⟯] (hv : v ≠ 0) (hp : v^n ∈ F) (hn : 0 < n)
    (z : F⟮v⟯) (hz : IsAlgebraic A (z : ℂ)) (j : ℕ) : IsAlgebraic A (component z j) := by
  have : IsScalarTower A F⟮v⟯ ℂ := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A F ℂ,IsScalarTower.algebraMap_apply A F F⟮v⟯]
    rfl
  have hz' : IsAlgebraic A z :=
    (isAlgebraic_algebraMap_iff (algebraMap F⟮v⟯ ℂ).injective).mp hz
  rw [expand,← mem_algebraicClosure_iff]
  apply (algebraicClosure A ℂ).sum_mem
  intro σ _
  have hr : IsAlgebraic A (v / σ (AdjoinSimple.gen F v)) := by
    apply IsAlgebraic.of_pow hn
    rw [ratio hv hp σ]
    exact isAlgebraic_one
  exact mem_algebraicClosure_iff.mpr ((hr.pow j).mul (hz'.algHom (σ.restrictScalars A)))

/-- Finite Fourier inversion over the actual embeddings. The extension degree
can be a proper divisor of n, or even fail to divide n. -/
theorem reconstruct [FiniteDimensional F F⟮v⟯] (hv : v ≠ 0) (hp : v^n ∈ F)
    (z : F⟮v⟯) : (∑ j ∈ Finset.range n, component z j) = (n : ℂ) * (z : ℂ) := by
  classical
  simp_rw [expand]
  rw [Finset.sum_comm,Finset.sum_eq_single F⟮v⟯.val]
  · change (∑ j ∈ Finset.range n, (v / v)^j * (z : ℂ)) = _
    simp [div_self hv]
  · intro σ _ hne
    let u := AdjoinSimple.gen F v
    have hu : σ u ≠ 0 := by
      apply (map_ne_zero_iff σ σ.injective).mpr
      intro h
      exact hv (congrArg (fun r : F⟮v⟯ => (r : ℂ)) h)
    have hr : v / σ u ≠ 1 := by
      intro h
      apply hne
      apply adjoin_algHom_ext F
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ((div_eq_one_iff_eq hu).mp h).symm
    have hg := geom_sum_mul (v / σ u) n
    rw [show (v / σ u)^n = 1 from ratio hv hp σ,sub_self] at hg
    have h0 := (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hr)
    rw [← Finset.sum_mul,h0,zero_mul]
  · simp

/-- If a subfield B contains every algebraic homogeneous term, it contains
every algebraic element of the extension. -/
theorem descend {B : Subfield ℂ} (hv : v ≠ 0) (hp : v^n ∈ F) (hn : 0 < n)
    (h : ∀ (j : ℕ) (a : ℂ), a ∈ F → IsAlgebraic A (v ^ j * a) → v ^ j * a ∈ B)
    {x : ℂ} (hx : x ∈ F⟮v⟯) (ha : IsAlgebraic A x) : x ∈ B := by
  have hv' : IsAlgebraic F v := by
    apply IsAlgebraic.of_pow hn
    exact isAlgebraic_algebraMap (⟨v^n,hp⟩ : F)
  have : FiniteDimensional F F⟮v⟯ := adjoin.finiteDimensional hv'.isIntegral
  let z : F⟮v⟯ := ⟨x,hx⟩
  have hsum : (n : ℂ) * x ∈ B := by
    rw [← show (∑ j ∈ Finset.range n, component z j) = (n : ℂ) * x from reconstruct hv hp z]
    apply B.sum_mem
    intro j _
    exact h j _ (SetLike.coe_mem _) (alg hv hp hn z ha j)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [mul_div_cancel_left₀ _ hn'] using B.div_mem hsum (show (n : ℂ) ∈ B by simp)

end Spiral.Radical
end RadicalTraceBlock

/- Constants.lean -/
section ConstantsBlock

/-!
A real field closed under square roots and division of angles is a bound
on the algebraic constants of every allowable extension. This assertion is
separate from the obstruction by a real cube root.
-/
namespace Spiral
open Complex (I normSq)
open IntermediateField
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 190000

def complexField (K : FieldR) : Subfield ℂ where
  carrier := {z | Pt K z}
  zero_mem' := Pt.zero K
  one_mem' := Pt.one K
  add_mem' := fun hx hy => Pt.add hx hy
  mul_mem' := fun hx hy => Pt.mul hx hy
  neg_mem' := fun hx => by simpa using (Pt.zero K).sub hx
  inv_mem' := fun _ hx => Pt.inv hx

variable {B D K L : FieldR} {x t : ℝ} {z w v : ℂ} {n : ℕ}

theorem Pt.pow (h : Pt K z) (n : ℕ) : Pt K (z^n) :=
  (complexField K).pow_mem h n

section Algebraic
variable {A : Type} [Field A] [Algebra A ℝ] [Algebra A ℂ] [IsScalarTower A ℝ ℂ]

theorem algebraic_real_iff : IsAlgebraic A (x : ℂ) ↔ IsAlgebraic A x :=
  isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective

omit [Algebra A ℝ] [IsScalarTower A ℝ ℂ] in
theorem algebraic_I : IsAlgebraic A I := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  exact isAlgebraic_one.neg

theorem algebraic_parts : IsAlgebraic A z ↔ IsAlgebraic A z.re ∧ IsAlgebraic A z.im := by
  constructor
  · intro hz
    have hc : IsAlgebraic A (starRingEnd ℂ z) :=
      hz.algHom (Complex.conjAe.restrictScalars A).toAlgHom
    have h2 : IsAlgebraic A (2 : ℂ) := by simpa using (isAlgebraic_natCast (R := A) (A := ℂ) 2)
    rw [← algebraic_real_iff,← algebraic_real_iff (x := z.im),
      Complex.re_eq_add_conj,Complex.im_eq_sub_conj,div_eq_mul_inv,div_eq_mul_inv]
    exact ⟨(hz.add hc).mul h2.inv,(hz.sub hc).mul (h2.mul algebraic_I).inv⟩
  · rintro ⟨hr,hi⟩
    simpa only [Complex.re_add_im] using
      (algebraic_real_iff.mpr hr).add ((algebraic_real_iff.mpr hi).mul algebraic_I)

theorem algebraic_sq (h : IsAlgebraic A z) : IsAlgebraic A (normSq z) := by
  obtain ⟨hr,hi⟩ := algebraic_parts.mp h
  rw [Complex.normSq_apply]
  exact (hr.mul hr).add (hi.mul hi)

end Algebraic

structure RootClosed (D : FieldR) : Prop where
  sqrt : ∀ {r : ℝ}, r ∈ D → Real.sqrt r ∈ D
  phase : ∀ {v : ℂ} {n : ℕ}, 0 < n → normSq v = 1 → Pt D (v^n) → Pt D v

/-- Every real element algebraic over the fixed ground field B lies in D. -/
def Regular (B D K : FieldR) : Prop := ∀ x : ℝ, x ∈ K → IsAlgebraic B x → x ∈ D

def Keeps (K L : FieldR) : Prop :=
  ∀ B, B ≤ K → ∀ D, RootClosed D → Regular B D K → Regular B D L

theorem Regular.coords (h : Regular B D K) (hz : Pt K z) (ha : IsAlgebraic B z) : Pt D z :=
  ⟨h _ hz.1 (algebraic_parts.mp ha).1,h _ hz.2 (algebraic_parts.mp ha).2⟩

theorem RootClosed.recover (h : RootClosed D) (hn : 0 < n)
    (hp : Pt D (z ^ n)) (hs : normSq z ∈ D) : Pt D z := by
  by_cases he : z = 0
  · rw [he]
    exact Pt.zero D
  have hr : ‖z‖ ∈ D := by
    rw [Complex.normSq_eq_norm_sq] at hs
    simpa using h.sqrt hs
  have hc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr he)
  have hq : normSq (z / (‖z‖ : ℂ)) = 1 := by
    rw [Complex.normSq_div,Complex.normSq_ofReal,← pow_two,← Complex.normSq_eq_norm_sq]
    exact div_self (mt Complex.normSq_eq_zero.mp he)
  have hu : Pt D ((z / (‖z‖ : ℂ)) ^ n) := by
    rw [div_pow]
    exact hp.div ((Pt.real hr).pow n)
  simpa only [div_mul_cancel₀ _ hc] using (h.phase hn hq hu).mul (Pt.real hr)

/-- A radical with known squared modulus cannot introduce any new
algebraic constants beyond square roots and divisions of angles. -/
theorem radical_regular (hB : B ≤ K) (h : RootClosed D) (r : Regular B D K)
    (hn : 0 < n) (hv : v ≠ 0) (hp : Pt K (v ^ n)) (hs : normSq v ∈ K)
    (hz : z ∈ (complexField K)⟮v⟯) (ha : IsAlgebraic B z) : Pt D z := by
  let f : B →+* complexField K := (algebraMap B ℂ).codRestrict (complexField K)
    (fun a => Pt.real (hB a.property))
  let : Algebra B (complexField K) := f.toAlgebra
  have : IsScalarTower B (complexField K) ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply Radical.descend (A := B) (F := complexField K) (B := complexField D) hv hp hn _ hz ha
  intro j a hA halg
  have ha' : Pt K a := hA
  have hpow : Pt K ((v ^ j * a)^n) := by
    rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
    exact (hp.pow j).mul (ha'.pow n)
  have hsq : normSq (v ^ j * a) ∈ K := by
    rw [map_mul,map_pow]
    exact K.mul_mem (K.pow_mem hs j) ha'.sq
  exact h.recover hn (r.coords hpow (halg.pow n)) (r _ hsq (algebraic_sq halg))

theorem real_adjoin (h : x ∈ K⟮t⟯) {L : Subfield ℂ}
    (hK : complexField K ≤ L) (ht : (t : ℂ) ∈ L) : (x : ℂ) ∈ L := by
  induction h using IntermediateField.adjoin_induction with
  | mem u hu => obtain rfl := Set.mem_singleton_iff.mp hu; exact ht
  | algebraMap a => exact hK (Pt.real a.property)
  | add _ _ _ _ ha hb => rw [Complex.ofReal_add]; exact L.add_mem ha hb
  | inv _ _ ha => rw [Complex.ofReal_inv]; exact L.inv_mem ha
  | mul _ _ _ _ ha hb => rw [Complex.ofReal_mul]; exact L.mul_mem ha hb

theorem radical_keeps (hn : 0 < n) (hv : v ≠ 0) (hp : Pt K (v ^ n))
    (hs : normSq v ∈ K) (ht : (t : ℂ) ∈ (complexField K)⟮v⟯) :
    Keeps K K⟮t⟯.toSubfield := by
  intro B hB D h r x hx ha
  have hz : (x : ℂ) ∈ (complexField K)⟮v⟯ :=
    real_adjoin (L := ((complexField K)⟮v⟯).toSubfield) hx
      (fun z hz => ((complexField K)⟮v⟯).algebraMap_mem ⟨z,hz⟩) ht
  exact (radical_regular hB h r hn hv hp hs hz (algebraic_real_iff.mpr ha)).1

end Spiral
end ConstantsBlock

/- RootSteps.lean -/
section RootStepsBlock

/-! Extension steps preserving algebraic constants. -/
namespace Spiral
open IntermediateField
open OMA.R_mo_488066_R2
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 850000
variable {D K L : FieldR} {t : ℝ} {n : ℕ}

theorem simple_bound (h : K ≤ L) (ht : t ∈ L) : K⟮t⟯.toSubfield ≤ L := by
  let A : IntermediateField K ℝ := L.toIntermediateField (fun a => h a.property)
  exact (adjoin_simple_le_iff.mpr (show t ∈ A from ht) : K⟮t⟯ ≤ A)

theorem trdeg_bound (h : K ≤ L) : Algebra.trdeg ℚ K ≤ Algebra.trdeg ℚ L := by
  let f : K →ₐ[ℚ] L :=
    { Subfield.inclusion h with
      commutes' := fun r => by simp }
  exact trdeg_le_of_injective f f.injective

/-- The constants of a purely transcendental simple extension lie in its
ground field. The rational function argument adapts R2's free_step. -/
theorem free_keeps (ht : Transcendental K t) : Keeps K K⟮t⟯.toSubfield := by
  intro B hB D _ r x hx ha
  apply r _ _ ha
  let E := K⟮t⟯
  let e := RatFunc.algEquivOfTranscendental t ht
  let y : E := ⟨x,hx⟩
  let : Algebra B K := (Subfield.inclusion hB).toAlgebra
  have : IsScalarTower B K ℝ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower B E ℝ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hy : IsAlgebraic B y :=
    (isAlgebraic_algebraMap_iff (algebraMap E ℝ).injective).mp ha
  have halg : IsAlgebraic K (e.symm y) := (hy.tower_top K).algHom e.symm.toAlgHom
  have hconst : ∃ a, e.symm y = RatFunc.C a := by
    by_contra hn
    exact RatFunc.transcendental_of_ne_C _ hn halg
  obtain ⟨a, ha⟩ := hconst
  rw [← RatFunc.algebraMap_eq_C] at ha
  have he : y = algebraMap K E a := by
    rw [← e.apply_symm_apply y, ha, e.commutes]
  have hval : x = (a : ℝ) := congrArg (fun r : E => (r : ℝ)) he
  exact hval.symm ▸ a.property

theorem square_keeps (hs : t^2 ∈ K) : Keeps K K⟮t⟯.toSubfield := by
  by_cases ht : t = 0
  · intro B hB D _ r x hx ha
    exact r x (simple_bound le_rfl (ht.symm ▸ K.zero_mem : t ∈ K) hx) ha
  apply radical_keeps (n := 2) (v := (t : ℂ)) (by decide) (Complex.ofReal_ne_zero.mpr ht)
  · rw [← Complex.ofReal_pow]
    exact Pt.real hs
  · rw [Complex.normSq_ofReal,← pow_two]
    exact hs
  · exact mem_adjoin_simple_self _ _

theorem quadratic_keeps {a b c : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hn : a ≠ 0) (he : a * t ^ 2 + b * t + c = 0) : Keeps K K⟮t⟯.toSubfield := by
  let v := 2*a*t + b
  have hq : v^2 ∈ K := by
    have hv : v^2 = b^2 - 4*a*c := by
      unfold v
      linear_combination 4*a * he
    rw [hv]
    exact K.sub_mem (K.pow_mem hb 2)
      (K.mul_mem (K.mul_mem (show (4 : ℝ) ∈ K by simp) ha) hc)
  let A := K⟮v⟯.toSubfield
  have hA : K ≤ A := fun x hx => K⟮v⟯.algebraMap_mem ⟨x,hx⟩
  have ht : t ∈ A := by
    have he' : t = (v-b)/(2*a) := by
      apply (eq_div_iff (mul_ne_zero two_ne_zero hn)).mpr
      unfold v
      ring
    rw [he']
    exact A.div_mem (A.sub_mem (mem_adjoin_simple_self K v) (hA hb))
      (hA (K.mul_mem (two_mem K) ha))
  intro B hB D h r x hx hax
  exact square_keeps hq B hB D h r x (simple_bound hA ht hx) hax

theorem phase_pow (t : ℝ) (n : ℕ) : unit ((n : ℝ)*t) = unit t ^ n := by
  rw [unit,unit,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,Complex.exp_nat_mul]

theorem phase_keeps (hn : 0 < n) (hc : Real.cos (n*t) ∈ K)
    (hs : Real.sin (n*t) ∈ K) : Keeps K K⟮Real.cos t⟯.toSubfield := by
  have hu := unit_iff.mpr ⟨hc,hs⟩
  rw [phase_pow] at hu
  apply radical_keeps hn (unit_ne t) hu (by rw [unit_sq]; exact K.one_mem)
  let F := (complexField K)⟮unit t⟯
  have h : unit t ∈ F := mem_adjoin_simple_self _ _
  have hc' : ((Real.cos t) : ℂ) = (unit t + (unit t)⁻¹)/2 := by
    rw [Complex.inv_eq_conj (show ‖unit t‖ = 1 from Complex.norm_exp_ofReal_mul_I t),← Complex.re_eq_add_conj]
    rw [unit,Complex.exp_ofReal_mul_I_re]
  rw [hc']
  exact F.div_mem (F.add_mem h (F.inv_mem h)) (by simp)

end Spiral
end RootStepsBlock

/- AngleFields.lean -/
section AngleFieldsBlock

/-!
A finite extension argument for implicit constructions. A step of allowance n
can introduce at most n independent parameters. Its descent property is
needed only if every one of those parameters contributes to transcendence degree.
All Schanuel applications are visible as arguments until the last module.
-/

namespace Spiral
open OMA.R_mo_488066_R2

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

def Schanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

def NoCube (K : FieldR) : Prop := ∀ x : ℝ, x ∈ K → x ^ 3 ≠ 2

/-- A record of the independent real angles already used in a finite construction.
D denotes the ground field for the part of the construction being studied. -/
structure Frame (K : FieldR) (s : Set ℝ) (D : FieldR := ⊥) : Prop where
  cubic : NoCube K
  fin : s.Finite
  ind : LinearIndepOn ℚ id s
  mem : ∀ u ∈ s, u ∈ K ∧ Real.cot u ∈ K
  bound : Algebra.trdeg ℚ K ≤ s.ncard
  ground : D ≤ K
  regular : ∀ R, D ≤ R → RootClosed R → Regular D R K

def Good (K : FieldR) (D : FieldR := ⊥) : Prop := ∃ s, Frame K s D

theorem base : Good ⊥ :=
  ⟨∅, base_cubic, Set.finite_empty, linearIndepOn_empty ℚ id, by simp, by simp [base_degree],
    le_rfl,fun _ h _ _ hx _ => h hx⟩

/-- Start a new calculation treating all previous elements as constants. -/
theorem Good.restart {K D : FieldR} (g : Good K D) : Good K K := by
  obtain ⟨s,h⟩ := g
  exact ⟨s,h.cubic,h.fin,h.ind,h.mem,h.bound,le_rfl,fun _ hr _ _ hx _ => hr hx⟩

/-- The natural number k witnesses the number of potentially transcendental
adjunctions. If k is smaller than n, the descent conditions are vacuous. -/
structure Step (K L : FieldR) (n : ℕ) : Prop where
  le : K ≤ L
  cost : ∃ k : ℕ, k ≤ n ∧ Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K + k ∧
    (k = n → (NoCube K → NoCube L) ∧ Keeps K L)

variable {D K L M : FieldR} {s : Set ℝ} {n m : ℕ} {t u : ℝ}

theorem Step.algebraic (h : K ≤ L)
    (hd : Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K)
    (hc : ∀ x : ℝ, x ∈ L → x ^ 3 ∈ K → x ∈ K) (hr : Keeps K L) : Step K L 0 :=
  ⟨h, 0, le_rfl, by simpa using hd, fun _ => ⟨fun hn => cubic_down hn hc,hr⟩⟩

theorem Step.rfl (K : FieldR) : Step K K 0 :=
  Step.algebraic le_rfl le_rfl (fun _ hx _ => hx) (fun _ _ _ _ h => h)

theorem Step.trans (p : Step K L n) (q : Step L M m) : Step K M (n+m) := by
  obtain ⟨i, hi, di, ci⟩ := p.cost
  obtain ⟨j, hj, dj, cj⟩ := q.cost
  refine ⟨p.le.trans q.le, i+j, Nat.add_le_add hi hj, ?_, ?_⟩
  · rw [Nat.cast_add, ← add_assoc]
    exact dj.trans (add_le_add_left di _)
  · intro he
    obtain ⟨a,b⟩ := ci (by omega)
    obtain ⟨c,d⟩ := cj (by omega)
    exact ⟨c ∘ a,fun D hD R h r => d D (hD.trans p.le) R h (b D hD R h r)⟩

theorem Step.then_alg (p : Step K L n) (q : Step L M 0) : Step K M n :=
  p.trans q

theorem Step.after_alg (p : Step K L 0) (q : Step L M n) : Step K M n := by
  simpa only [zero_add] using p.trans q

theorem Step.none (p : Step K L 0) (h : Frame K s D) : Frame L s D := by
  obtain ⟨k,hk,hd,hc⟩ := p.cost
  have he : k = 0 := by omega
  refine ⟨(hc he).1 h.cubic, h.fin, h.ind, fun v hv =>
    ⟨p.le (h.mem v hv).1, p.le (h.mem v hv).2⟩, ?_,h.ground.trans p.le,
    fun R le hr => (hc he).2 D h.ground R hr (h.regular R le hr)⟩
  rw [he,Nat.cast_zero,add_zero] at hd
  exact hd.trans h.bound

theorem Step.finish (sc : Schanuel) (h : Frame K s D) (p : Step K L n)
    {w : Set ℝ} (hw : w.Finite) (hi : LinearIndepOn ℚ id w)
    (hm : ∀ v ∈ w, v ∈ L ∧ Real.cot v ∈ L)
    (hn : w.ncard = s.ncard + n) : Frame L w D := by
  obtain ⟨k,hk,hd,hc⟩ := p.cost
  have hu : Algebra.trdeg ℚ L ≤ ((s.ncard + k : ℕ) : Cardinal) := by
    rw [Nat.cast_add]
    exact hd.trans (add_le_add_left h.bound _)
  have hb := (angular_bound sc L w hw hi hm).trans hu
  have hh : w.ncard ≤ s.ncard + k := by exact_mod_cast hb
  have he : k = n := by omega
  exact ⟨(hc he).1 h.cubic, hw, hi, hm, by rw [hn,← he]; exact hu,h.ground.trans p.le,
    fun R le hr => (hc he).2 D h.ground R hr (h.regular R le hr)⟩

theorem more_mem (h : Frame K s D) (hle : K ≤ L) (ht : t ∈ L) (hc : Real.cot t ∈ L) :
    ∀ v ∈ insert t s, v ∈ L ∧ Real.cot v ∈ L := by
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · exact ⟨ht,hc⟩
  · exact ⟨hle (h.mem v hv).1, hle (h.mem v hv).2⟩

theorem Step.one (p : Step K L 1) (sc : Schanuel) (h : Frame K s D)
    (hi : t ∉ Submodule.span ℚ s) (ht : t ∈ L) (hc : Real.cot t ∈ L) :
    Frame L (insert t s) D := by
  have hn : t ∉ s := fun ht => hi (Submodule.subset_span ht)
  exact Step.finish sc h p (h.fin.insert t) (h.ind.id_insert hi)
    (more_mem h p.le ht hc) (Set.ncard_insert_of_notMem hn h.fin)

theorem Step.two (p : Step K L 2) (sc : Schanuel) (h : Frame K s D)
    (hi : t ∉ Submodule.span ℚ s) (hj : u ∉ Submodule.span ℚ (insert t s))
    (ht : t ∈ L) (hc : Real.cot t ∈ L) (hu : u ∈ L) (hd : Real.cot u ∈ L) :
    Frame L (insert u (insert t s)) D := by
  have hn : t ∉ s := fun h => hi (Submodule.subset_span h)
  have hn' : u ∉ insert t s := fun h => hj (Submodule.subset_span h)
  refine Step.finish sc h p ((h.fin.insert t).insert u) ((h.ind.id_insert hi).id_insert hj) ?_ ?_
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact ⟨hu,hd⟩
    · exact more_mem h p.le ht hc v hv
  · rw [Set.ncard_insert_of_notMem hn' (h.fin.insert t), Set.ncard_insert_of_notMem hn h.fin]

open IntermediateField in
/-- An arbitrary real adjunction. If algebraic, charge zero and leave the cubic
condition vacuous. At a saturated step this branch cannot have occurred. -/
theorem parameter (K : FieldR) (x : ℝ) : ∃ L : FieldR, Step K L 1 ∧ x ∈ L := by
  by_cases hx : IsAlgebraic K x
  · have hd : Algebra.trdeg K K⟮x⟯ = 0 :=
      trdeg_eq_zero_iff.mpr (isAlgebraic_adjoin_simple hx.isIntegral)
    refine ⟨K⟮x⟯.toSubfield, ⟨fun y hy => K⟮x⟯.algebraMap_mem ⟨y,hy⟩,
      0, Nat.zero_le _, ?_, fun he => (Nat.zero_ne_one he).elim⟩, mem_adjoin_simple_self K x⟩
    change Algebra.trdeg ℚ K⟮x⟯ ≤ _
    have : FaithfulSMul K K⟮x⟯ :=
      (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap K K⟮x⟯).injective
    rw [← trdeg_add_eq ℚ K, hd, Nat.cast_zero]
  · obtain ⟨L, le, hxL, hd, hc⟩ := free_step K x hx
    have hs := simple_bound le hxL
    exact ⟨K⟮x⟯.toSubfield, ⟨fun y hy => K⟮x⟯.algebraMap_mem ⟨y,hy⟩, 1, le_rfl,
      by simpa using (trdeg_bound hs).trans hd,
      fun _ => ⟨fun h y hy => cubic_down h hc y (hs hy),free_keeps hx⟩⟩,mem_adjoin_simple_self K x⟩

open IntermediateField in
theorem Step.shrink (h : K ≤ L) (ht : t ∈ L)
    (hd : Algebra.trdeg ℚ L ≤ Algebra.trdeg ℚ K)
    (hc : ∀ x : ℝ, x ∈ L → x ^ 3 ∈ K → x ∈ K)
    (hr : Keeps K K⟮t⟯.toSubfield) : ∃ A, Step K A 0 ∧ t ∈ A := by
  have hs := simple_bound h ht
  exact ⟨K⟮t⟯.toSubfield,Step.algebraic (fun y hy => K⟮t⟯.algebraMap_mem ⟨y,hy⟩)
    ((trdeg_bound hs).trans hd) (fun x hx => hc x (hs hx)) hr, mem_adjoin_simple_self K t⟩

theorem quadratic {a b c : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hn : a ≠ 0) (he : a * t ^ 2 + b * t + c = 0) :
    ∃ L : FieldR, Step K L 0 ∧ t ∈ L := by
  obtain ⟨L,hle,ht,hd,hc'⟩ := quadratic_step K a b c t ha hb hc hn he
  exact Step.shrink hle ht hd hc' (quadratic_keeps ha hb hc hn he)

theorem from_square (hs : t ^ 2 ∈ K) : ∃ L : FieldR, Step K L 0 ∧ t ∈ L :=
  quadratic K.one_mem K.zero_mem (K.neg_mem hs) one_ne_zero (by ring)

theorem from_cos (hc : Real.cos t ∈ K) : ∃ L : FieldR, Step K L 0 ∧ Real.sin t ∈ L := by
  apply from_square
  rw [show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by linarith [Real.sin_sq_add_cos_sq t]]
  exact K.sub_mem K.one_mem (K.pow_mem hc 2)

theorem dependent_angle (h : Frame K s D) (ht : t ∈ Submodule.span ℚ s) :
    ∃ L : FieldR, Step K L 0 ∧ t ∈ L ∧ Real.cos t ∈ L ∧ Real.sin t ∈ L := by
  obtain ⟨htK, n, hn, _, hc⟩ := clear_angles h.mem ht
  have hcos : Real.cos ((↑(n * 2) : ℝ) * t) ∈ K := by
    rwa [show ((↑(n*2) : ℝ)*t) = ↑n * (2*t) by push_cast; ring]
  obtain ⟨F,r,hsF⟩ := from_cos hcos
  have hp : 0 < n * 2 := by omega
  obtain ⟨B,hB,hcB,hdB,hB'⟩ := divide_angle (n * 2) hp (r.le hcos)
  obtain ⟨A,q,hcA⟩ := Step.shrink hB hcB hdB hB' (phase_keeps hp (r.le hcos) hsF)
  obtain ⟨L,p,hsL⟩ := from_cos hcA
  exact ⟨L,(r.then_alg q).then_alg p,p.le (q.le (r.le htK)),p.le hcA,hsL⟩

theorem cot_mem (hc : Real.cos t ∈ K) (hs : Real.sin t ∈ K) : Real.cot t ∈ K := by
  rw [Real.cot_eq_cos_div_sin]
  exact K.div_mem hc hs

/-- An angle whose argument lies in the field can be evaluated on the circle. -/
theorem evaluate (sc : Schanuel) (h : Good K D) (ht : t ∈ K) :
    ∃ L : FieldR, K ≤ L ∧ Good L D ∧ Real.cos t ∈ L ∧ Real.sin t ∈ L := by
  obtain ⟨s,hs⟩ := h
  by_cases hi : t ∈ Submodule.span ℚ s
  · obtain ⟨L,p,_,hc,hsin⟩ := dependent_angle hs hi
    exact ⟨L,p.le,⟨s,p.none hs⟩,hc,hsin⟩
  · obtain ⟨A,p,hc⟩ := parameter K (Real.cos t)
    obtain ⟨L,q,hsin⟩ := from_cos hc
    have r := p.then_alg q
    exact ⟨L,r.le,⟨_,r.one sc hs hi (r.le ht) (cot_mem (q.le hc) hsin)⟩,q.le hc,hsin⟩

theorem span_mem {a : Set ℝ} (ha : ∀ x ∈ a, x ∈ K) (hx : t ∈ Submodule.span ℚ a) : t ∈ K := by
  induction hx using Submodule.span_induction with
  | mem u hu => exact ha u hu
  | zero => exact K.zero_mem
  | add x y _ _ hx hy => exact K.add_mem hx hy
  | smul q x _ hx =>
    rw [Rat.smul_def]
    exact K.mul_mem (by simp) hx

end Spiral
end AngleFieldsBlock

/- IncidenceSteps.lean -/
section IncidenceStepsBlock

/-! Ordinary incidence steps. Adapted from @Ethant35's mo-488066.R2
(Apache-2.0). The witnesses now record preservation of algebraic constants. -/
namespace Spiral
open OMA.R_mo_488066_R2
open OMA.S_mo_488066 (IsDrawn)

theorem line_circle_step {K : Subfield ℝ} {u v w a b c x y : ℝ}
    (hu : u ∈ K) (hv : v ∈ K) (hw : w ∈ K) (hn : u ≠ 0 ∨ v ≠ 0)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hl : u * x + v * y = w) (hg : x ^ 2 + y ^ 2 = a * x + b * y + c) :
    ∃ L : Subfield ℝ, Step K L 0 ∧ x ∈ L ∧ y ∈ L := by
  obtain ⟨A, B, C, hA, hB, hC, hnA, hx⟩ := eliminate hu hv hw hn ha hb hc hl hg
  obtain ⟨D, E, F, hD, hE, hF, hnD, hy⟩ := eliminate (x := y) (y := x) hv hu hw hn.symm
    hb ha hc (by linarith only [hl]) (by linarith only [hg])
  obtain ⟨L,p,hxL⟩ := quadratic hA hB hC hnA hx
  obtain ⟨M,q,hyM⟩ := quadratic (p.le hD) (p.le hE) (p.le hF) hnD hy
  exact ⟨M,p.then_alg q,q.le hxL,hyM⟩

/-- The ordinary incidence step. Subtract two normalized circle equations to
obtain the radical axis. Distinctness at a common point excludes a zero normal. -/
theorem ordinary_step {K : Subfield ℝ} {a b c d z : ℂ} {S T : Set ℂ}
    (ha : a.re ∈ K ∧ a.im ∈ K) (hb : b.re ∈ K ∧ b.im ∈ K)
    (hc : c.re ∈ K ∧ c.im ∈ K) (hd : d.re ∈ K ∧ d.im ∈ K)
    (hab : a ≠ b) (hcd : c ≠ d) (hs : IsDrawn a b S) (ht : IsDrawn c d T)
    (hne : S ≠ T) (hz : z ∈ S) (hz' : z ∈ T) :
    ∃ L : Subfield ℝ, Step K L 0 ∧ Pt L z := by
  rcases equations K ha hb hab hs with
    ⟨u,v,w,hu,hv,hw,hn,hS⟩ | ⟨u,v,w,hu,hv,hw,hS⟩ <;>
    rcases equations K hc hd hcd ht with
      ⟨p,q,r,hp,hq,hr,hm,hT⟩ | ⟨p,q,r,hp,hq,hr,hT⟩
  · obtain ⟨hx, hy⟩ := meet_lines hne hz hz' hu hv hw hn hS hp hq hr hm hT
    exact ⟨K,Step.rfl K,hx,hy⟩
  · exact line_circle_step hu hv hw hn hp hq hr ((hS z).mp hz) ((hT z).mp hz')
  · exact line_circle_step hp hq hr hm hu hv hw ((hT z).mp hz') ((hS z).mp hz)
  · have h := (hS z).mp hz
    have g := (hT z).mp hz'
    have hn : u - p ≠ 0 ∨ v - q ≠ 0 := by
      by_contra! h0
      obtain rfl := sub_eq_zero.mp h0.1
      obtain rfl := sub_eq_zero.mp h0.2
      have hwr : w = r := by linarith only [h, g]
      apply hne
      ext t
      rw [hS, hT, hwr]
    exact line_circle_step (K.sub_mem hu hp) (K.sub_mem hv hq) (K.sub_mem hr hw) hn
      hu hv hw (by linarith only [h, g]) h

end Spiral
end IncidenceStepsBlock

/- PointFields.lean -/
section PointFieldsBlock

/-! Real fields of coordinates, incidences and adjoining parameters. -/
namespace Spiral
open OMA.R_mo_488066_R2
open OMA.S_mo_488066 (IsDrawn)
open Complex (I normSq)

variable {D K L : FieldR} {a b c d z w : ℂ} {t : ℝ} {S T : Set ℂ}

theorem cot_of_unit (h : Pt K (unit t)) : Real.cot t ∈ K :=
  cot_mem (unit_iff.mp h).1 (unit_iff.mp h).2

theorem any_point (K : FieldR) (z : ℂ) : ∃ L, Step K L 2 ∧ Pt L z := by
  obtain ⟨A,p,hx⟩ := parameter K z.re
  obtain ⟨L,q,hy⟩ := parameter A z.im
  exact ⟨L,p.trans q,q.le hx,hy⟩

theorem ordinary_point (h : Good K D) (ha : Pt K a) (hb : Pt K b) (hc : Pt K c) (hd : Pt K d)
    (hab : a ≠ b) (hcd : c ≠ d) (hs : IsDrawn a b S) (ht : IsDrawn c d T)
    (hne : S ≠ T) (hz : z ∈ S) (hz' : z ∈ T) :
    ∃ L, K ≤ L ∧ Good L D ∧ Pt L z := by
  obtain ⟨s,hf⟩ := h
  obtain ⟨L,p,hpt⟩ := ordinary_step ha hb hc hd hab hcd hs ht hne hz hz'
  exact ⟨L,p.le,⟨s,p.none hf⟩,hpt⟩

/-- One point on any known line or circle takes at most one free coordinate. -/
theorem on_curve (ha : Pt K a) (hb : Pt K b) (hab : a ≠ b)
    (hs : IsDrawn a b S) (hz : z ∈ S) : ∃ L, Step K L 1 ∧ Pt L z := by
  rcases equations K ha hb hab hs with
    ⟨u,v,w,hu,hv,hw,hn,hS⟩ | ⟨u,v,w,hu,hv,hw,hS⟩
  · have he := (hS z).mp hz
    by_cases hv0 : v = 0
    · have hu0 := hn.resolve_right (not_ne_iff.mpr hv0)
      have hx : z.re = w / u := by
        apply (eq_div_iff hu0).mpr
        rw [hv0,zero_mul,add_zero] at he
        rw [mul_comm,he]
      obtain ⟨L,p,hy⟩ := parameter K z.im
      exact ⟨L,p,hx.symm ▸ p.le (K.div_mem hw hu),hy⟩
    · have hy : z.im = (w-u*z.re)/v := by
        apply (eq_div_iff hv0).mpr
        linarith only [he]
      obtain ⟨L,p,hx⟩ := parameter K z.re
      refine ⟨L,p,hx,?_⟩
      rw [hy]
      exact L.div_mem (L.sub_mem (p.le hw) (L.mul_mem (p.le hu) hx)) (p.le hv)
  · have he := (hS z).mp hz
    obtain ⟨A,p,hx⟩ := parameter K z.re
    obtain ⟨L,q,hy⟩ := quadratic (t := z.im) A.one_mem (A.neg_mem (p.le hv))
      (A.sub_mem (A.sub_mem (A.pow_mem hx 2) (A.mul_mem (p.le hu) hx)) (p.le hw))
      one_ne_zero (by linarith only [he])
    exact ⟨L,p.then_alg q,q.le hx,hy⟩

theorem norm_eqn (z a : ℂ) :
    z.re ^ 2 + z.im ^ 2 =
      (2*a.re)*z.re + (2*a.im)*z.im + (normSq (z-a)-normSq a) := by
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

/-- With different centres, two known squared radii suffice. No prior
construction of points on the individual circles is needed. -/
theorem two_radii (ha : Pt K a) (hc : Pt K c) (hne : a ≠ c)
    (hr : normSq (z-a) ∈ K) (hs : normSq (z-c) ∈ K) :
    ∃ L, Step K L 0 ∧ Pt L z := by
  have hu := K.mul_mem (two_mem K) ha.1
  have hv := K.mul_mem (two_mem K) ha.2
  have hw := K.sub_mem hr ha.sq
  have hp := K.mul_mem (two_mem K) hc.1
  have hq := K.mul_mem (two_mem K) hc.2
  have hk := K.sub_mem hs hc.sq
  have hn : 2*a.re - 2*c.re ≠ 0 ∨ 2*a.im - 2*c.im ≠ 0 := by
    by_contra! h
    exact hne (Complex.ext (by linarith only [h.1]) (by linarith only [h.2]))
  obtain ⟨L,p,hx,hy⟩ := line_circle_step (K.sub_mem hu hp) (K.sub_mem hv hq)
    (K.sub_mem hk hw) hn hu hv hw (by linarith only [norm_eqn z a,norm_eqn z c]) (norm_eqn z a)
  exact ⟨L,p,hx,hy⟩

/-- Add an angle already known to be in the span. No range restriction is needed. -/
theorem old_unit {s : Set ℝ} (h : Frame K s D) (ht : t ∈ Submodule.span ℚ s) :
    ∃ L, K ≤ L ∧ Good L D ∧ t ∈ L ∧ Pt L (unit t) := by
  obtain ⟨L,p,hL,hc,hs⟩ := dependent_angle h ht
  exact ⟨L,p.le,⟨s,p.none h⟩,hL,unit_iff.mpr ⟨hc,hs⟩⟩

/-- Common recursion principle for the one-parameter curves. Knowing an
incident point must determine its parameter and phase by admissible steps. -/
theorem single_curve (sc : Schanuel) (h : Good K D) (ha : Pt K a) (hb : Pt K b)
    (hab : a ≠ b) (hs : IsDrawn a b S) (hz : z ∈ S) (t : ℝ)
    (forward : ∀ L, K ≤ L → t ∈ L → Pt L (unit t) → Pt L z)
    (back : ∀ A, K ≤ A → Pt A z → ∃ L, Step A L 0 ∧ t ∈ L ∧ Pt L (unit t)) :
    ∃ L, K ≤ L ∧ Good L D ∧ Pt L z := by
  obtain ⟨s,hf⟩ := h
  by_cases hi : t ∈ Submodule.span ℚ s
  · obtain ⟨L,hL,gL,ht,hu⟩ := old_unit hf hi
    exact ⟨L,hL,gL,forward L hL ht hu⟩
  · obtain ⟨A,p,hzA⟩ := on_curve ha hb hab hs hz
    obtain ⟨L,q,ht,hu⟩ := back A p.le hzA
    have r := p.then_alg q
    exact ⟨L,r.le,⟨_,r.one sc hf hi ht (cot_of_unit hu)⟩,hzA.up q.le⟩

end Spiral
end PointFieldsBlock

/- AffineCurves.lean -/
section AffineCurvesBlock

/-!
A simultaneous extension. Allow any family of curves
  t ↦ a + (b + ct) exp(it)    (t real, c nonzero)
with coefficients from earlier constructions. This includes translated
and rotated Archimedean spirals and winders of arbitrary radius.
-/

namespace Spiral
open Complex (normSq)
open OMA.R_mo_488066_R2 (two_mem clear_angles)

structure AffineCurve where
  a : ℂ
  b : ℂ
  c : ℂ
  slope : c ≠ 0

namespace AffineCurve

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

noncomputable def displacement (P : AffineCurve) (t : ℝ) : ℂ := P.b + P.c * (t : ℂ)
noncomputable def point (P : AffineCurve) (t : ℝ) : ℂ := P.a + P.displacement t * unit t
def trace (P : AffineCurve) : Set ℂ := Set.range P.point

/-- Coefficients available in an ambient real field. -/
structure InField (P : AffineCurve) (K : FieldR) : Prop where
  ha : Pt K P.a
  hb : Pt K P.b
  hc : Pt K P.c

variable {P Q : AffineCurve} {D K L : FieldR} {t u : ℝ} {z x y : ℂ} {S : Set ℂ}

theorem InField.up (h : P.InField K) (hle : K ≤ L) : P.InField L :=
  ⟨h.ha.up hle, h.hb.up hle, h.hc.up hle⟩

theorem InField.disp (h : P.InField K) (ht : t ∈ K) : Pt K (P.displacement t) :=
  h.hb.add (h.hc.mul (Pt.real ht))

theorem InField.value (h : P.InField K) (ht : t ∈ K) (hu : Pt K (unit t)) :
    Pt K (P.point t) :=
  h.ha.add ((h.disp ht).mul hu)

theorem InField.angle (sc : Schanuel) (g : Good K D) (h : P.InField K) (ht : t ∈ K) :
    ∃ L, K ≤ L ∧ Good L D ∧ Pt L (P.point t) := by
  obtain ⟨L,p,gL,hc,hs⟩ := evaluate sc g ht
  exact ⟨L,p,gL,(h.up p).value (p ht) (unit_iff.mpr ⟨hc,hs⟩)⟩

theorem displacement_ne (hz : z = P.point t) (hne : z ≠ P.a) : P.displacement t ≠ 0 := by
  intro he
  apply hne
  rw [hz,point,he,zero_mul,add_zero]

theorem radius (P : AffineCurve) (t : ℝ) :
    normSq (P.point t - P.a) = normSq (P.displacement t) := by
  rw [point,add_sub_cancel_left,Complex.normSq_mul,unit_sq,mul_one]

theorem InField.phase (h : P.InField K) (ht : t ∈ K)
    (hz : z = P.point t) (hne : z ≠ P.a) (hp : Pt K z) : Pt K (unit t) := by
  have eq : unit t = (z-P.a)/P.displacement t := by
    apply (eq_div_iff (displacement_ne hz hne)).mpr
    rw [hz,point,add_sub_cancel_left,mul_comm]
  rw [eq]
  exact (hp.sub h.ha).div (h.disp ht)

noncomputable def linCoeff (P : AffineCurve) : ℝ :=
  2 * (P.b.re * P.c.re + P.b.im * P.c.im)

theorem InField.lin (h : P.InField K) : P.linCoeff ∈ K :=
  K.mul_mem (two_mem K) (K.add_mem (K.mul_mem h.hb.1 h.hc.1) (K.mul_mem h.hb.2 h.hc.2))

theorem norm_slope (P : AffineCurve) : normSq P.c ≠ 0 :=
  (Complex.normSq_pos.mpr P.slope).ne'

theorem radius_poly (P : AffineCurve) (t : ℝ) :
    normSq (P.displacement t) =
      normSq P.c * t^2 + P.linCoeff * t + normSq P.b := by
  simp only [Complex.normSq_apply,displacement,linCoeff,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem InField.recover (h : P.InField K) (hz : z = P.point t)
    (hne : z ≠ P.a) (hp : Pt K z) :
    ∃ L, Step K L 0 ∧ t ∈ L ∧ Pt L (unit t) := by
  have he : normSq P.c * t^2 + P.linCoeff * t + (normSq P.b - normSq (z-P.a)) = 0 := by
    rw [hz,radius,radius_poly]
    ring
  obtain ⟨L,p,ht⟩ := quadratic h.hc.sq h.lin (K.sub_mem h.hb.sq (hp.sub h.ha).sq)
    P.norm_slope he
  exact ⟨L,p,ht,(h.up p.le).phase ht hz hne (hp.up p.le)⟩

/-- A line or circle meeting an arbitrary curve in the family. -/
theorem ordinary (sc : Schanuel) (g : Good K D) (h : P.InField K)
    (hx : Pt K x) (hy : Pt K y) (hxy : x ≠ y)
    (hs : OMA.S_mo_488066.IsDrawn x y S) (hz : z ∈ S) (hp : z ∈ P.trace) :
    ∃ L, K ≤ L ∧ Good L D ∧ Pt L z := by
  by_cases he : z = P.a
  · exact ⟨K,le_rfl,g,he.symm ▸ h.ha⟩
  obtain ⟨t,ht⟩ := hp
  refine single_curve sc g hx hy hxy hs hz t ?_ ?_
  · intro L hL hv hu
    rw [← ht]
    exact (h.up hL).value hv hu
  · intro A hA hpA
    exact (h.up hA).recover ht.symm he hpA

theorem different (sc : Schanuel) (g : Good K D)
    (p : P.InField K) (q : Q.InField K) (hd : P.a ≠ Q.a)
    (hz : z = P.point t) (hz' : z = Q.point u)
    (hp : z ≠ P.a) (hq : z ≠ Q.a) :
    ∃ L, K ≤ L ∧ Good L D ∧ Pt L z := by
  obtain ⟨s,hf⟩ := g
  by_cases hi : t ∈ Submodule.span ℚ s
  · obtain ⟨L,f,gL,ht,hu⟩ := old_unit hf hi
    rw [hz]
    exact ⟨L,f,gL,(p.up f).value ht hu⟩
  by_cases hj : u ∈ Submodule.span ℚ (insert t s)
  · obtain ⟨A,r,ht⟩ := parameter K t
    have hu : u ∈ A := by
      apply span_mem _ hj
      rintro v (hv | hv)
      · exact hv.symm ▸ ht
      · exact r.le (hf.mem v hv).1
    have hr : normSq (z-P.a) ∈ A := by
      rw [hz,radius]
      exact ((p.up r.le).disp ht).sq
    have hs : normSq (z-Q.a) ∈ A := by
      rw [hz',radius]
      exact ((q.up r.le).disp hu).sq
    obtain ⟨L,w,hL⟩ := two_radii (p.ha.up r.le) (q.ha.up r.le) hd hr hs
    have f := r.then_alg w
    have phase := (p.up f.le).phase (w.le ht) hz hp hL
    exact ⟨L,f.le,⟨_,f.one sc hf hi (w.le ht) (cot_of_unit phase)⟩,hL⟩
  · obtain ⟨A,w,hA⟩ := any_point K z
    obtain ⟨B,r,ht,hT⟩ := (p.up w.le).recover hz hp hA
    have wr := w.then_alg r
    obtain ⟨L,v,hu,hU⟩ := (q.up wr.le).recover hz' hq (hA.up r.le)
    have f := wr.then_alg v
    have gL := f.two sc hf hi hj (v.le ht) (cot_of_unit (hT.up v.le)) hu (cot_of_unit hU)
    exact ⟨L,f.le,⟨_,gL⟩,hA.up (r.le.trans v.le)⟩

end AffineCurve
end Spiral
end AffineCurvesBlock

/- RelativeAngles.lean -/
section RelativeAnglesBlock

/-!
Common centres for curves with arbitrary complex affine coefficients.
If the difference of angles is already in the real field, the original
complex equation becomes linear. Otherwise, equality of the squared radii
has a nonzero linear coefficient and hence gives a genuine equation.
-/

namespace Spiral.AffineCurve
open Complex (normSq)
open OMA.R_mo_488066_R2 (two_mem clear_angles)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {P Q : AffineCurve} {D K L : FieldR} {t u v : ℝ} {z : ℂ}

theorem shift_iff (ha : P.a = Q.a) :
    P.point t = Q.point (t-v) ↔
    P.displacement t * unit v = Q.displacement (t-v) := by
  rw [point,point,ha,add_right_inj,unit_sub]
  have ht := unit_ne t
  have hv := unit_ne v
  constructor
  · intro he
    apply mul_right_cancel₀ ht
    rw [mul_right_comm,he,mul_assoc,div_mul_cancel₀ _ hv]
  · intro he
    rw [← he,mul_assoc,mul_div_cancel₀ _ hv]

/-- If the linear coefficient vanishes at a solution, then the two whole
traces agree by the parameter shift x ↦ x-v. -/
theorem slope_ne (ha : P.a = Q.a) (hne : P.trace ≠ Q.trace)
    (he : P.displacement t * unit v = Q.displacement (t-v)) :
    P.c * unit v - Q.c ≠ 0 := by
  intro h
  have hc := sub_eq_zero.mp h
  have all (x : ℝ) : P.point x = Q.point (x-v) := by
    apply (shift_iff ha).mpr
    unfold displacement at he ⊢
    rw [Complex.ofReal_sub] at he ⊢
    linear_combination he + ((x : ℂ) - t) * hc
  apply hne
  apply Set.ext
  rintro w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x-v,(all x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x+v, by rw [all,add_sub_cancel_right]⟩

theorem known_difference (p : P.InField K) (q : Q.InField K)
    (ha : P.a = Q.a) (hne : P.trace ≠ Q.trace)
    (he : P.displacement t * unit v = Q.displacement (t-v))
    (hv : v ∈ K) (hw : Pt K (unit v)) : t ∈ K := by
  have ht : (t : ℂ) = (Q.b - Q.c * v - P.b * unit v) / (P.c * unit v - Q.c) := by
    apply (eq_div_iff (slope_ne ha hne he)).mpr
    unfold displacement at he
    rw [Complex.ofReal_sub] at he
    linear_combination he
  have hpt : Pt K (t : ℂ) := by
    rw [ht]
    exact ((q.hb.sub (q.hc.mul (Pt.real hv))).sub (p.hb.mul hw)).div ((p.hc.mul hw).sub q.hc)
  exact hpt.1

theorem nonzero_linear (p : P.InField K) (q : Q.InField K) (hv : v ∉ K) :
    P.linCoeff - Q.linCoeff + 2 * normSq Q.c * v ≠ 0 := by
  intro h
  have eq : v = (Q.linCoeff - P.linCoeff) / (2 * normSq Q.c) := by
    apply (eq_div_iff (mul_ne_zero two_ne_zero Q.norm_slope)).mpr
    linarith only [h]
  apply hv
  rw [eq]
  exact K.div_mem (K.sub_mem q.lin p.lin) (K.mul_mem (two_mem K) q.hc.sq)

theorem solve_radius (p : P.InField K) (q : Q.InField K) (hv : v ∈ K)
    (hl : P.linCoeff - Q.linCoeff + 2 * normSq Q.c * v ≠ 0)
    (he : P.displacement t * unit v = Q.displacement (t-v)) :
    ∃ L, Step K L 0 ∧ t ∈ L := by
  let a := normSq P.c - normSq Q.c
  let b := P.linCoeff - Q.linCoeff + 2 * normSq Q.c * v
  let c := normSq P.b - normSq Q.b - normSq Q.c * v^2 + Q.linCoeff * v
  have ha : a ∈ K := K.sub_mem p.hc.sq q.hc.sq
  have hb : b ∈ K :=
    K.add_mem (K.sub_mem p.lin q.lin) (K.mul_mem (K.mul_mem (two_mem K) q.hc.sq) hv)
  have hc : c ∈ K := K.add_mem (K.sub_mem (K.sub_mem p.hb.sq q.hb.sq)
    (K.mul_mem q.hc.sq (K.pow_mem hv 2))) (K.mul_mem q.lin hv)
  have hn := congrArg normSq he
  rw [Complex.normSq_mul,unit_sq,mul_one,radius_poly,radius_poly] at hn
  have eq : a * t^2 + b * t + c = 0 := by
    unfold a b c
    linarith only [hn]
  by_cases hz : a = 0
  · have ht : t = -c / b := by
      apply (eq_div_iff hl).mpr
      rw [hz] at eq
      linarith only [eq]
    exact ⟨K,Step.rfl K,by rw [ht]; exact K.div_mem (K.neg_mem hc) hb⟩
  exact quadratic ha hb hc hz eq

theorem same (sc : Schanuel) (g : Good K D) (p : P.InField K) (q : Q.InField K)
    (ha : P.a = Q.a) (hne : P.trace ≠ Q.trace)
    (hz : z = P.point t) (hz' : z = Q.point u) (hp : z ≠ P.a) :
    ∃ L, K ≤ L ∧ Good L D ∧ Pt L z := by
  let v := t-u
  have he : P.displacement t * unit v = Q.displacement (t-v) := by
    apply (shift_iff ha).mp
    unfold v
    rw [sub_sub_cancel,← hz,← hz']
  rw [hz]
  by_cases hv : v ∈ K
  · obtain ⟨L,f,gL,hc,hs⟩ := evaluate sc g hv
    have ht := known_difference (p.up f) (q.up f) ha hne he (f hv) (unit_iff.mpr ⟨hc,hs⟩)
    obtain ⟨M,w,gM,hzM⟩ := (p.up f).angle sc gL ht
    exact ⟨M,f.trans w,gM,hzM⟩
  obtain ⟨s,hf⟩ := g
  have hi : v ∉ Submodule.span ℚ s := fun h => hv (clear_angles hf.mem h).1
  obtain ⟨A,r,hvA⟩ := parameter K v
  obtain ⟨L,w,ht⟩ := solve_radius (p.up r.le) (q.up r.le) hvA (nonzero_linear p q hv) he
  have f := r.then_alg w
  have hphase : Pt L (unit v) := by
    have eq : unit v = Q.displacement (t-v) / P.displacement t := by
      apply (eq_div_iff (displacement_ne hz hp)).mpr
      rw [mul_comm,he]
    rw [eq]
    exact ((q.up f.le).disp (L.sub_mem ht (w.le hvA))).div ((p.up f.le).disp ht)
  have gL : Good L D := ⟨_,f.one sc hf hi (w.le hvA) (cot_of_unit hphase)⟩
  obtain ⟨M,j,gM,hzM⟩ := (p.up f.le).angle sc gL ht
  exact ⟨M,f.le.trans j,gM,hzM⟩

/-- No restriction on the relative positions, the signs of the parameters,
tangency, or the number of intersections. -/
theorem intersection (sc : Schanuel) (g : Good K D) (p : P.InField K) (q : Q.InField K)
    (hne : P.trace ≠ Q.trace) (hz : z ∈ P.trace) (hz' : z ∈ Q.trace) :
    ∃ L, K ≤ L ∧ Good L D ∧ Pt L z := by
  by_cases hp : z = P.a
  · exact ⟨K,le_rfl,g,hp.symm ▸ p.ha⟩
  by_cases hq : z = Q.a
  · exact ⟨K,le_rfl,g,hq.symm ▸ q.ha⟩
  obtain ⟨t,ht⟩ := hz
  obtain ⟨u,hu⟩ := hz'
  by_cases ha : P.a = Q.a
  · exact same sc g p q ha hne ht.symm hu.symm hp
  · exact different sc g p q ha ht.symm hu.symm hp hq

#print axioms intersection
end Spiral.AffineCurve
end RelativeAnglesBlock

/- ArchimedeanSpiral.lean -/
section ArchimedeanSpiralBlock

namespace Spiral
open Complex (I normSq)
open OMA.R_mo_488066_R2
open OMA.S_mo_116925

variable {K : FieldR} {a b z : ℂ} {S : Set ℂ}

/-- The length of any vector known over a good field cannot double the cube. -/
theorem no_length (h : Good K) (hz : Pt K z) : ‖z‖ ^ 3 ≠ 2 := by
  obtain ⟨s,hf⟩ := h
  have h2 : ‖z‖ ^ 2 ∈ K := by rw [Complex.sq_norm]; exact hz.sq
  obtain ⟨L,p,hr⟩ := from_square h2
  exact (p.none hf).cubic _ hr

theorem no_root (h : Good K) (hz : Pt K z) : z ^ 3 ≠ 2 := by
  intro he
  apply no_length h hz
  rw [← norm_pow,he,Complex.norm_two]

theorem spiral_point (sc : Schanuel) (h : Good K) (ha : Pt K a) (hb : Pt K b)
    (hab : a ≠ b) (hs : IsDrawn a b S) (hz : z ∈ S) (he : z ∈ spiral) :
    ∃ L, K ≤ L ∧ Good L ∧ Pt L z := by
  obtain ⟨t,_,hzt⟩ := he
  change z = (t : ℂ) * unit t at hzt
  by_cases ht : t = 0
  · rw [hzt,ht,Complex.ofReal_zero,zero_mul]
    exact ⟨K,le_rfl,h,Pt.zero _⟩
  refine single_curve sc h ha hb hab hs hz t ?_ ?_
  · intro L _ htL hu
    rw [hzt]
    exact (Pt.real htL).mul hu
  intro A _ hzA
  have hsq : t ^ 2 ∈ A := by
    have hh := hzA.sq
    rw [hzt,Complex.normSq_mul,unit_sq,mul_one,Complex.normSq_ofReal,← sq] at hh
    exact hh
  obtain ⟨L,p,htL⟩ := from_square hsq
  refine ⟨L,p,htL,?_⟩
  have hunit : unit t = z / (t : ℂ) := by
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr ht)).mpr
    rw [hzt,mul_comm]
  rw [hunit]
  exact (hzA.up p.le).div (Pt.real htL)

/-- The recursion extends *any* earlier good field. This quantifier avoids
a compositum of two fields for unrelated construction histories. -/
theorem spiral_field (sc : Schanuel) (hz : Constructible z) :
    ∀ K, Good K → ∃ L, K ≤ L ∧ Good L ∧ Pt L z := by
  induction hz with
  | zero => exact fun K h => ⟨K,le_rfl,h,Pt.zero _⟩
  | one => exact fun K h => ⟨K,le_rfl,h,Pt.one _⟩
  | @inter a b c d z S T _ _ _ _ hab hcd hs ht hne hz hz' ia ib ic id' =>
    intro K h
    obtain ⟨A,p,gA,ha⟩ := ia K h
    obtain ⟨B,q,gB,hb⟩ := ib A gA
    obtain ⟨C,r,gC,hc⟩ := ic B gB
    obtain ⟨D,s,gD,hd⟩ := id' C gC
    obtain ⟨L,t,gL,hzL⟩ := ordinary_point gD (ha.up (q.trans (r.trans s))) (hb.up (r.trans s))
      (hc.up s) hd hab hcd hs ht hne hz hz'
    exact ⟨L,p.trans (q.trans (r.trans (s.trans t))),gL,hzL⟩
  | @spiral_inter a b z S _ _ hab hs hz he ia ib =>
    intro K h
    obtain ⟨A,p,gA,ha⟩ := ia K h
    obtain ⟨B,q,gB,hb⟩ := ib A gA
    obtain ⟨L,r,gL,hzL⟩ := spiral_point sc gB (ha.up q) hb hab hs hz he
    exact ⟨L,p.trans (q.trans r),gL,hzL⟩

theorem spiral_distance (sc : Schanuel) (ha : Constructible a) (hb : Constructible b) :
    dist a b ^ 3 ≠ 2 := by
  obtain ⟨A,_,gA,haA⟩ := spiral_field sc ha ⊥ base
  obtain ⟨B,p,gB,hbB⟩ := spiral_field sc hb A gA
  rw [Complex.dist_eq]
  exact no_length gB ((haA.up p).sub hbB)

private theorem neg_one : Constructible (-1) := by
  refine Constructible.inter (S := lineThrough 0 1) (T := circleThrough 0 1)
    .zero .one .zero .one zero_ne_one zero_ne_one (Or.inl rfl) (Or.inr rfl) ?_ ?_ ?_
  · intro h
    have h0 : (0 : ℂ) ∈ lineThrough 0 1 := ⟨0,by simp⟩
    rw [h] at h0
    simp [circleThrough] at h0
  · exact ⟨-1,by simp⟩
  · simp [circleThrough]

theorem neg_two : Constructible (-2) := by
  refine Constructible.inter (S := lineThrough 0 1) (T := circleThrough (-1) 0)
    .zero .one neg_one .zero zero_ne_one (by norm_num) (Or.inl rfl) (Or.inr rfl) ?_ ?_ ?_
  · intro h
    have h1 : (-1 : ℂ) ∈ lineThrough 0 1 := ⟨-1,by simp⟩
    rw [h] at h1
    simp [circleThrough] at h1
  · exact ⟨-2,by norm_num⟩
  · change dist (-2 : ℂ) (-1) = dist 0 (-1)
    rw [Complex.dist_eq,Complex.dist_eq, show (-2 : ℂ) - -1 = -1 by norm_num]
    simp

open Polynomial in
/-- The explicit obstruction for MO 116925 is X³ - 2. Every one of its
three complex roots has forbidden modulus. -/
theorem archimedean_disproof (sc : Schanuel) : ¬ OMA.S_mo_116925.Target := by
  intro h
  let p : Polynomial ℂ := X ^ 3 - C 2
  have hp : 0 < p.natDegree := by rw [show p = X ^ 3 - C 2 from rfl,natDegree_X_pow_sub_C]; decide
  have hc : ∀ n, Constructible (p.coeff n) := by
    intro n
    by_cases h0 : n = 0
    · simpa [p,h0] using neg_two
    by_cases h3 : n = 3
    · simpa [p,h3] using Constructible.one
    · simpa [p,coeff_X_pow,coeff_C,h0,h3,Ne.symm h0] using Constructible.zero
  obtain ⟨z,hz,he⟩ := h p hp hc
  obtain ⟨K,_,gK,hK⟩ := spiral_field sc hz ⊥ base
  apply no_root gK hK
  simpa [Polynomial.IsRoot,p,sub_eq_zero] using he

end Spiral
end ArchimedeanSpiralBlock

/- WinderParameter.lean -/
section WinderParameterBlock

/-!
The phase of a winder can be recovered from its parameter and an incident point.
For two winders with a common centre, first recover the difference of the angles.
-/
namespace Spiral
open Complex (I normSq)
open OMA.S_mo_506172 (winderCurve)

noncomputable def arm (t : ℝ) : ℂ := 1 - ↑t * I
noncomputable def wind (a b : ℂ) (t : ℝ) : ℂ := a + (b-a) * arm t * unit t

variable {a b c d z : ℂ} {K L : FieldR} {t u : ℝ} {S : Set ℂ}

theorem wind_iff : z ∈ winderCurve a b ↔ ∃ t : ℝ, z = wind a b t := by
  unfold winderCurve wind arm unit
  apply exists_congr
  intro v
  ring_nf

theorem arm_sq (t : ℝ) : normSq (arm t) = 1 + t ^ 2 := by
  simp [arm,Complex.normSq_apply,pow_two]

theorem arm_ne (t : ℝ) : arm t ≠ 0 := by
  rw [← Complex.normSq_pos,arm_sq]
  positivity

theorem arm_mem (ht : t ∈ K) : Pt K (arm t) :=
  (Pt.one K).sub ((Pt.real ht).mul (Pt.imag K))

theorem wind_mem (ha : Pt K a) (hb : Pt K b) (ht : t ∈ K) (hu : Pt K (unit t)) :
    Pt K (wind a b t) :=
  ha.add (((hb.sub ha).mul (arm_mem ht)).mul hu)

theorem wind_sq (a b : ℂ) (t : ℝ) :
    normSq (wind a b t - a) = normSq (b-a) * (1+t^2) := by
  rw [wind,add_sub_cancel_left,Complex.normSq_mul,Complex.normSq_mul,arm_sq,unit_sq,mul_one]

theorem wind_radius (ha : Pt K a) (hb : Pt K b) (ht : t ∈ K) (hz : z = wind a b t) :
    normSq (z-a) ∈ K := by
  rw [hz,wind_sq]
  exact K.mul_mem (hb.sub ha).sq (K.add_mem K.one_mem (K.pow_mem ht 2))

theorem wind_unit (ha : Pt K a) (hb : Pt K b) (hab : a ≠ b)
    (ht : t ∈ K) (hz : z = wind a b t) (hp : Pt K z) : Pt K (unit t) := by
  have hne := mul_ne_zero (sub_ne_zero.mpr hab.symm) (arm_ne t)
  have he : unit t = (z-a)/((b-a)*arm t) := by
    apply (eq_div_iff hne).mpr
    rw [hz,wind,add_sub_cancel_left,mul_comm]
  rw [he]
  exact (hp.sub ha).div ((hb.sub ha).mul (arm_mem ht))

theorem wind_back (ha : Pt K a) (hb : Pt K b) (hab : a ≠ b)
    (hz : z = wind a b t) (hp : Pt K z) :
    ∃ L, Step K L 0 ∧ t ∈ L ∧ Pt L (unit t) := by
  have hn : normSq (b-a) ≠ 0 :=
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr hab.symm)).ne'
  have hs : t ^ 2 ∈ K := by
    have he : t ^ 2 = normSq (z-a) / normSq (b-a) - 1 := by
      rw [hz,wind_sq,mul_div_cancel_left₀ _ hn]
      ring
    rw [he]
    exact K.sub_mem (K.div_mem (hp.sub ha).sq (hb.sub ha).sq) K.one_mem
  obtain ⟨L,p,ht⟩ := from_square hs
  exact ⟨L,p,ht,wind_unit (ha.up p.le) (hb.up p.le) hab ht hz (hp.up p.le)⟩

theorem wind_ordinary (sc : Schanuel) (h : Good K) (ha : Pt K a) (hb : Pt K b)
    (hc : Pt K c) (hd : Pt K d) (hab : a ≠ b) (hcd : c ≠ d)
    (hs : OMA.S_mo_488066.IsDrawn a b S) (hz : z ∈ S) (hw : z ∈ winderCurve c d) :
    ∃ L, K ≤ L ∧ Good L ∧ Pt L z := by
  obtain ⟨t,he⟩ := wind_iff.mp hw
  refine single_curve sc h ha hb hab hs hz t ?_ ?_
  · intro L hL ht hu
    rw [he]
    exact wind_mem (hc.up hL) (hd.up hL) ht hu
  · intro A hA hzA
    exact wind_back (hc.up hA) (hd.up hA) hcd he hzA

/-- If two different winders with the same centre meet, the parameters differ. -/
theorem different_angles (hne : winderCurve a b ≠ winderCurve a d)
    (he : wind a b t = wind a d u) : t - u ≠ 0 := by
  intro h
  obtain rfl := sub_eq_zero.mp h
  unfold wind at he
  have h1 := mul_right_cancel₀ (unit_ne t) (add_left_cancel he)
  have h2 := mul_right_cancel₀ (arm_ne t) h1
  have hbd : b = d := by linear_combination h2
  exact hne (by rw [hbd])

/-- The direction at their shared point cancels from the ratio. -/
theorem relative_unit (ha : Pt K a) (hb : Pt K b) (hd : Pt K d) (hab : a ≠ b)
    (ht : t ∈ K) (hu : u ∈ K) (he : wind a b t = wind a d u) : Pt K (unit (t-u)) := by
  have hn := mul_ne_zero (sub_ne_zero.mpr hab.symm) (arm_ne t)
  have heq : unit (t-u) = (d-a)*arm u / ((b-a)*arm t) := by
    rw [unit_sub]
    apply (eq_div_iff hn).mpr
    apply mul_right_cancel₀ (unit_ne u)
    rw [mul_right_comm, div_mul_cancel₀ _ (unit_ne u),mul_comm]
    exact add_left_cancel (show a + (b-a)*arm t*unit t = a + (d-a)*arm u*unit u from he)
  rw [heq]
  exact ((hd.sub ha).mul (arm_mem hu)).div ((hb.sub ha).mul (arm_mem ht))

/-- Fixing v = t-u turns equality of radii into a quadratic. At equal
initial radii the equation is linear, giving t = v/2. -/
theorem relative_quadratic {r q v : ℝ} (hr : r ∈ K) (hq : q ∈ K) (hn : q ≠ 0)
    (hv : v ∈ K) (hv0 : v ≠ 0) (he : r * (1+t^2) = q * (1+(t-v)^2)) :
    ∃ L, Step K L 0 ∧ t ∈ L := by
  by_cases heq : r = q
  · rw [heq] at he
    have ht := mul_left_cancel₀ hn he
    have hprod : v*(2*t-v) = 0 := by linarith only [ht]
    have hsol : t = v/2 := by linarith only [(mul_eq_zero.mp hprod).resolve_left hv0]
    exact ⟨K,Step.rfl K,by rw [hsol]; exact K.div_mem hv (OMA.R_mo_488066_R2.two_mem K)⟩
  · exact quadratic (K.sub_mem hr hq) (K.mul_mem (K.mul_mem (OMA.R_mo_488066_R2.two_mem K) hq) hv)
      (K.sub_mem hr (K.mul_mem hq (K.add_mem K.one_mem (K.pow_mem hv 2))))
      (sub_ne_zero.mpr heq) (by linarith only [he])

theorem relative_recovery (ha : Pt K a) (hb : Pt K b) (hd : Pt K d)
    (hab : a ≠ b) (had : a ≠ d) (he : wind a b t = wind a d u)
    (hv : t-u ∈ K) (hv0 : t-u ≠ 0) :
    ∃ L, Step K L 0 ∧ t ∈ L ∧ Pt L (unit (t-u)) := by
  have hn : normSq (d-a) ≠ 0 :=
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr had.symm)).ne'
  have heq : normSq (b-a) * (1+t^2) = normSq (d-a) * (1+(t-(t-u))^2) := by
    rw [sub_sub_cancel,← wind_sq,← wind_sq,he]
  obtain ⟨L,p,ht⟩ := relative_quadratic (hb.sub ha).sq (hd.sub ha).sq hn hv hv0 heq
  have hu : u ∈ L := by simpa only [sub_sub_cancel] using L.sub_mem ht (p.le hv)
  exact ⟨L,p,ht,relative_unit (ha.up p.le) (hb.up p.le) (hd.up p.le) hab ht hu he⟩

end Spiral
end WinderParameterBlock

/- WinderIntersections.lean -/
section WinderIntersectionsBlock

/-!
# Intersecting two arbitrary circle involutes

For different centres there are zero, one or two new independent directions.
One new direction determines the radii after one adjunction. Two new directions
permit both coordinates as parameters. For a common centre we use the difference
of the two parameters before processing their common direction.
-/

namespace Spiral
open OMA.S_mo_506172

variable {K : FieldR} {a b c d z : ℂ} {t u : ℝ} {S T : Set ℂ}

/-- First extend by the relative angle. In the dependent branch only its
value is needed, and that value is already in the old field. -/
theorem same_centre_parameter (sc : Schanuel) (h : Good K) (ha : Pt K a) (hb : Pt K b)
    (hd : Pt K d) (hab : a ≠ b) (had : a ≠ d) (hne : winderCurve a b ≠ winderCurve a d)
    (he : wind a b t = wind a d u) : ∃ L, K ≤ L ∧ Good L ∧ t ∈ L := by
  have hn := different_angles hne he
  obtain ⟨s,hf⟩ := h
  by_cases hi : t-u ∈ Submodule.span ℚ s
  · have hv := (OMA.R_mo_488066_R2.clear_angles hf.mem hi).1
    obtain ⟨L,p,ht,_⟩ := relative_recovery ha hb hd hab had he hv hn
    exact ⟨L,p.le,⟨s,p.none hf⟩,ht⟩
  · obtain ⟨A,p,hv⟩ := parameter K (t-u)
    obtain ⟨L,q,ht,hu⟩ := relative_recovery (ha.up p.le) (hb.up p.le) (hd.up p.le)
      hab had he hv hn
    have r := p.then_alg q
    exact ⟨L,r.le,⟨_,r.one sc hf hi (q.le hv) (cot_of_unit hu)⟩,ht⟩

theorem same_centre (sc : Schanuel) (h : Good K) (ha : Pt K a) (hb : Pt K b)
    (hd : Pt K d) (hab : a ≠ b) (had : a ≠ d) (hne : winderCurve a b ≠ winderCurve a d)
    (hz : z = wind a b t) (hz' : z = wind a d u) :
    ∃ L, K ≤ L ∧ Good L ∧ Pt L z := by
  obtain ⟨A,p,gA,ht⟩ := same_centre_parameter sc h ha hb hd hab had hne (hz.symm.trans hz')
  obtain ⟨L,q,gL,hc,hs⟩ := evaluate sc gA ht
  have r := p.trans q
  rw [hz]
  exact ⟨L,r,gL,wind_mem (ha.up r) (hb.up r) (q ht) (unit_iff.mpr ⟨hc,hs⟩)⟩

theorem different_centres (sc : Schanuel) (h : Good K) (ha : Pt K a) (hb : Pt K b)
    (hc : Pt K c) (hd : Pt K d) (hab : a ≠ b) (hcd : c ≠ d) (hne : a ≠ c)
    (hz : z = wind a b t) (hz' : z = wind c d u) :
    ∃ L, K ≤ L ∧ Good L ∧ Pt L z := by
  obtain ⟨s,hf⟩ := h
  by_cases hi : t ∈ Submodule.span ℚ s
  · obtain ⟨L,p,gL,ht,hu⟩ := old_unit hf hi
    rw [hz]
    exact ⟨L,p,gL,wind_mem (ha.up p) (hb.up p) ht hu⟩
  by_cases hj : u ∈ Submodule.span ℚ (insert t s)
  · obtain ⟨A,p,ht⟩ := parameter K t
    have hu : u ∈ A := by
      apply span_mem _ hj
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact ht
      · exact p.le (hf.mem v hv).1
    have hr := wind_radius (ha.up p.le) (hb.up p.le) ht hz
    have hs := wind_radius (hc.up p.le) (hd.up p.le) hu hz'
    obtain ⟨L,q,hzL⟩ := two_radii (ha.up p.le) (hc.up p.le) hne hr hs
    have r := p.then_alg q
    have hunit := wind_unit (ha.up r.le) (hb.up r.le) hab (q.le ht) hz hzL
    exact ⟨L,r.le,⟨_,r.one sc hf hi (q.le ht) (cot_of_unit hunit)⟩,hzL⟩
  · obtain ⟨A,p,hzA⟩ := any_point K z
    obtain ⟨B,q,ht,ht'⟩ := wind_back (ha.up p.le) (hb.up p.le) hab hz hzA
    have pq := p.then_alg q
    obtain ⟨L,r,hu,hu'⟩ := wind_back (hc.up pq.le) (hd.up pq.le) hcd hz' (hzA.up q.le)
    have f := pq.then_alg r
    have hfL := f.two sc hf hi hj (r.le ht) (cot_of_unit (ht'.up r.le)) hu (cot_of_unit hu')
    exact ⟨L,f.le,⟨_,hfL⟩,hzA.up (q.le.trans r.le)⟩

theorem two_winders (sc : Schanuel) (h : Good K)
    (ha : Pt K a) (hb : Pt K b) (hc : Pt K c) (hd : Pt K d)
    (hab : a ≠ b) (hcd : c ≠ d) (hne : winderCurve a b ≠ winderCurve c d)
    (hz : z ∈ winderCurve a b) (hz' : z ∈ winderCurve c d) :
    ∃ L, K ≤ L ∧ Good L ∧ Pt L z := by
  obtain ⟨t,ht⟩ := wind_iff.mp hz
  obtain ⟨u,hu⟩ := wind_iff.mp hz'
  by_cases he : a = c
  · subst c
    exact same_centre sc h ha hb hd hab hcd hne ht hu
  · exact different_centres sc h ha hb hc hd hab hcd he ht hu

private theorem split_curve (hs : IsDrawn a b S) :
    OMA.S_mo_488066.IsDrawn a b S ∨ S = winderCurve a b := by
  rcases hs with hl | hc | hw
  · exact Or.inl (Or.inl hl)
  · exact Or.inl (Or.inr hc)
  · exact Or.inr hw

theorem meet (sc : Schanuel) (h : Good K)
    (ha : Pt K a) (hb : Pt K b) (hc : Pt K c) (hd : Pt K d)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hs : IsDrawn a b S) (ht : IsDrawn c d T)
    (hne : S ≠ T) (hz : z ∈ S) (hz' : z ∈ T) :
    ∃ L, K ≤ L ∧ Good L ∧ Pt L z := by
  rcases split_curve hs with hS | rfl <;> rcases split_curve ht with hT | rfl
  · exact ordinary_point h ha hb hc hd hab hcd hS hT hne hz hz'
  · exact wind_ordinary sc h ha hb hc hd hab hcd hS hz hz'
  · exact wind_ordinary sc h hc hd ha hb hcd hab hT hz' hz
  · exact two_winders sc h ha hb hc hd hab hcd hne hz hz'

theorem winder_field (sc : Schanuel) (hz : Constructible z) :
    ∀ K, Good K → ∃ L, K ≤ L ∧ Good L ∧ Pt L z := by
  induction hz with
  | zero => exact fun K h => ⟨K,le_rfl,h,Pt.zero _⟩
  | one => exact fun K h => ⟨K,le_rfl,h,Pt.one _⟩
  | @inter a b c d z S T _ _ _ _ hab hcd hs ht hne hz hz' ia ib ic id' =>
    intro K h
    obtain ⟨A,p,gA,ha⟩ := ia K h
    obtain ⟨B,q,gB,hb⟩ := ib A gA
    obtain ⟨C,r,gC,hc⟩ := ic B gB
    obtain ⟨D,s,gD,hd⟩ := id' C gC
    obtain ⟨L,t,gL,hzL⟩ := meet sc gD (ha.up (q.trans (r.trans s))) (hb.up (r.trans s))
      (hc.up s) hd hab hcd hs ht hne hz hz'
    exact ⟨L,p.trans (q.trans (r.trans (s.trans t))),gL,hzL⟩

end Spiral
end WinderIntersectionsBlock

/- CurveResults.lean -/
section CurveResultsBlock

namespace Spiral

/-- Even allowing arbitrary pairs of winders, no distance is the real cube root of two. -/
theorem winder_distance (sc : Schanuel) {a b : ℂ}
    (ha : OMA.S_mo_506172.Constructible a) (hb : OMA.S_mo_506172.Constructible b) :
    dist a b ^ 3 ≠ 2 := by
  obtain ⟨A,_,gA,haA⟩ := winder_field sc ha ⊥ base
  obtain ⟨B,p,gB,hbB⟩ := winder_field sc hb A gA
  rw [Complex.dist_eq]
  exact no_length gB ((haA.up p).sub hbB)

theorem winder_no_root (sc : Schanuel) {z : ℂ} (hz : z^3 = 2) :
    ¬ OMA.S_mo_506172.Constructible z := by
  intro hc
  obtain ⟨K,_,gK,hK⟩ := winder_field sc hc ⊥ base
  exact no_root gK hK hz

theorem winder_disproof (sc : Schanuel) : ¬ OMA.S_mo_506172.Target := by
  intro h
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (n := 3) (by decide)
  have ha : IsAlgebraic ℚ z := by
    apply IsAlgebraic.of_pow (n := 3) (by decide)
    rw [hz]
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (2 : ℚ)
  exact winder_no_root sc hz (h z ha)

/-- This third implication is Ethant35's existing reduction, instantiated verbatim. -/
theorem quadratrix (sc : Schanuel) : OMA.S_mo_488066.Target := by
  obtain ⟨h₁,h₂⟩ := OMA.R_mo_488066_R2.schanuel_suffices sc
  exact OMA.R_mo_488066_R2.main h₁ h₂

theorem triple (sc : Schanuel) :
    (¬ OMA.S_mo_116925.Target) ∧ (¬ OMA.S_mo_506172.Target) ∧ OMA.S_mo_488066.Target :=
  ⟨archimedean_disproof sc, winder_disproof sc, quadratrix sc⟩

#print axioms triple
end Spiral
end CurveResultsBlock

/- ExponentialGraph.lean -/
section ExponentialGraphBlock

/-! The exact domain on which the exponential graph lies in the algebraic
closure of a finite construction field. The extra real direction in Schanuel
also answers the question about e. -/

namespace Spiral
open Complex (I)
open OMA.R_mo_488066_R2

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

variable {K : FieldR} {s : Set ℝ} {z : ℂ} {t : ℝ}

noncomputable def axis : ℝ →ₗ[ℚ] ℂ :=
  (LinearMap.mulLeft ℚ ((2 : ℂ) * I)).comp
    (Complex.ofRealAm.restrictScalars ℚ).toLinearMap

theorem axis_eq (t : ℝ) : axis t = 2 * I * (t : ℂ) := rfl

theorem axis_inj : Function.Injective axis := by
  intro a b he
  exact Complex.ofReal_injective <| mul_left_cancel₀
    (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero) he

theorem I_alg (K : FieldR) : I ∈ algebraicClosure K ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [Complex.I_sq]
  simpa only [map_neg,map_one] using isAlgebraic_algebraMap (A := ℂ) (-1 : K)

theorem of_mem (ht : t ∈ K) : (t : ℂ) ∈ algebraicClosure K ℂ :=
  (algebraicClosure K ℂ).algebraMap_mem ⟨t,ht⟩

theorem Pt.alg (hz : Pt K z) : z ∈ algebraicClosure K ℂ := by
  let L := algebraicClosure K ℂ
  have h := L.add_mem (of_mem hz.1) (L.mul_mem (of_mem hz.2) (I_alg K))
  rwa [Complex.re_add_im] at h

theorem span_graph (hf : Frame K s) (ht : t ∈ Submodule.span ℚ s) :
    axis t ∈ algebraicClosure K ℂ ∧ Complex.exp (axis t) ∈ algebraicClosure K ℂ := by
  let L := algebraicClosure K ℂ
  obtain ⟨htK,n,hn,hs,hc⟩ := clear_angles hf.mem ht
  refine ⟨L.mul_mem (L.mul_mem (by simp) (I_alg K)) (of_mem htK),?_⟩
  have hpow : Complex.exp (axis t) ^ n ∈ L := by
    rw [← Complex.exp_nat_mul]
    rw [show (n : ℂ) * axis t = ↑((n : ℝ) * (2*t)) * I by rw [axis_eq]; push_cast; ring]
    exact Pt.alg (unit_iff.mpr ⟨hc,hs⟩)
  exact mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow hn (mem_algebraicClosure_iff.mp hpow))

/-- No linearly independent list of graph pairs in this algebraic closure
is longer than the list of independent angles. -/
theorem Frame.length (sc : Schanuel) (hf : Frame K s)
    {n : ℕ} (v : Fin n → ℂ) (hi : LinearIndependent ℚ v)
    (hm : ∀ j, v j ∈ algebraicClosure K ℂ ∧ Complex.exp (v j) ∈ algebraicClosure K ℂ) :
    n ≤ s.ncard := by
  let L := algebraicClosure K ℂ
  have hle : IntermediateField.adjoin ℚ (Set.range v ∪ Set.range (Complex.exp ∘ v))
      ≤ L.restrictScalars ℚ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact (hm j).1
    · exact (hm j).2
  have htr := trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion_injective hle)
  have heq : Algebra.trdeg ℚ L = Algebra.trdeg ℚ K := by
    have : FaithfulSMul K L :=
      (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap K L).injective
    have hzero : Algebra.trdeg K L = 0 := trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic K ℂ)
    rw [← trdeg_add_eq ℚ K,hzero,add_zero]
  have h : (n : Cardinal) ≤ Algebra.trdeg ℚ L := (sc n v hi).trans htr
  rw [heq] at h
  exact_mod_cast h.trans hf.bound

/-- An exact characterization, not just a count of independent directions. -/
theorem Frame.graph (sc : Schanuel) (hf : Frame K s) (z : ℂ) :
    (z ∈ algebraicClosure K ℂ ∧ Complex.exp z ∈ algebraicClosure K ℂ) ↔
    ∃ t ∈ Submodule.span ℚ s, axis t = z := by
  constructor
  · intro hz
    let := hf.fin.fintype
    let e : Fin s.ncard ≃ s := (Fintype.equivFinOfCardEq
      (show Fintype.card s = s.ncard by rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card])).symm
    let x : Fin s.ncard → ℝ := fun j => (e j).val
    have hx : LinearIndependent ℚ x := hf.ind.comp e e.injective
    let v := axis ∘ x
    have hi : LinearIndependent ℚ v := hx.map' axis (LinearMap.ker_eq_bot.mpr axis_inj)
    have hsp : z ∈ Submodule.span ℚ (Set.range v) := by
      by_contra hn
      apply Nat.not_succ_le_self s.ncard
      apply Frame.length sc hf _ (hi.finCons hn)
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hz
      · simpa [v] using span_graph hf (Submodule.subset_span (e i).property)
    have hsub : Set.range v ⊆ axis '' s := by
      rintro _ ⟨j,rfl⟩
      exact ⟨x j,(e j).property,rfl⟩
    have hm := Submodule.span_mono (R := ℚ) hsub hsp
    rw [← Submodule.map_span] at hm
    exact hm
  · rintro ⟨t,ht,rfl⟩
    exact span_graph hf ht

theorem exp_outside (sc : Schanuel) (h : Good K) (hz : z ∈ algebraicClosure K ℂ)
    (hr : z.re ≠ 0) : Transcendental K (Complex.exp z) := by
  obtain ⟨s,hf⟩ := h
  intro he
  obtain ⟨t,_,ht⟩ := (Frame.graph sc hf z).mp ⟨hz,mem_algebraicClosure_iff.mpr he⟩
  apply hr
  rw [← ht,axis_eq]
  simp

theorem e_outside (sc : Schanuel) (h : Good K) : Transcendental K (Complex.exp 1) :=
  exp_outside sc h (by simp) (by simp)

theorem e_winder (sc : Schanuel) : ¬ OMA.S_mo_506172.Constructible (Complex.exp 1) := by
  intro hz
  obtain ⟨K,_,gK,hK⟩ := winder_field sc hz ⊥ base
  exact e_outside sc gK (mem_algebraicClosure_iff.mp hK.alg)

theorem e_spiral (sc : Schanuel) : ¬ OMA.S_mo_116925.Constructible (Complex.exp 1) := by
  intro hz
  obtain ⟨K,_,gK,hK⟩ := spiral_field sc hz ⊥ base
  exact e_outside sc gK (mem_algebraicClosure_iff.mp hK.alg)

end Spiral
end ExponentialGraphBlock

/- RelativeExponentials.lean -/
section RelativeExponentialsBlock

/-!
A relative exponential independence statement. The numerical estimate in
Schanuel can be applied after adjoining finitely many independent angles.
The base field in the conclusion may include their whole algebraic closure.
-/

namespace Spiral

open IntermediateField Cardinal
open scoped Classical

set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 900000

/-- The finite generation argument of OpenAI, GroupGround.lean, lemma
'independent', adapted to the present notation (Apache 2.0, see Sources.md). -/
theorem independent_of_size {ι F E : Type} [Field F] [Field E] [Algebra F E] [Finite ι]
    (x : ι → E) (h : #ι ≤ Algebra.trdeg F (adjoin F (Set.range x))) :
    AlgebraicIndependent F x := by
  let L := adjoin F (Set.range x)
  let y (j : ι) : L := ⟨x j, subset_adjoin F _ (Set.mem_range_self j)⟩
  let T := adjoin F (Set.range y)
  have hall : T = ⊤ := by
    have sub : L ≤ T.map L.val := by
      refine adjoin_le_iff.mpr ?_
      rintro _ ⟨j,rfl⟩
      exact ⟨y j, subset_adjoin F _ (Set.mem_range_self j), rfl⟩
    apply top_unique
    intro z _
    obtain ⟨w,hw,e⟩ := sub z.property
    exact (show w = z from Subtype.ext e) ▸ hw
  have : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range y)) L := by
    apply isAlgebraic_adjoin_iff_top.mp
    unfold T at hall
    rw [hall]
    exact ⟨fun z => isAlgebraic_algebraMap (A := L)
      (⟨z,trivial⟩ : (⊤ : IntermediateField F L))⟩
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite
    F y h).1.map' (f := L.val) L.val.injective

variable {ι : Type} {K : FieldR} {s : Set ℝ}

noncomputable def realProjection : ℂ →ₗ[ℚ] ℝ := Complex.reCLM.toLinearMap.restrictScalars ℚ

theorem projection_axis (t : ℝ) : realProjection (axis t) = 0 := by
  change (axis t).re = 0
  simp [axis_eq]

theorem trdeg_bound_ac (hf : Frame K s) :
    Algebra.trdeg ℚ (algebraicClosure K ℂ) ≤ (s.ncard : Cardinal) := by
  let L := algebraicClosure K ℂ
  have : FaithfulSMul K L :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (algebraMap K L).injective
  have hzero : Algebra.trdeg K L = 0 :=
    trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic K ℂ)
  change Algebra.trdeg ℚ L ≤ _
  rw [← trdeg_add_eq ℚ K,hzero,add_zero]
  exact hf.bound

/-- A relative form allowing any tuple independent modulo the old angle span. -/
theorem Frame.relative_finite (sc : Schanuel) (hf : Frame K s) [Fintype ι] (z : ι → ℂ)
    (halg : ∀ j, z j ∈ algebraicClosure K ℂ)
    (hi : LinearIndependent ℚ z)
    (hd : Disjoint (Submodule.span ℚ (Set.range z)) (Submodule.span ℚ (axis '' s))) :
    AlgebraicIndependent (algebraicClosure K ℂ) (Complex.exp ∘ z) := by
  let := hf.fin.fintype
  let w : s → ℂ := fun j => axis j
  have hw : LinearIndependent ℚ w := hf.ind.map' axis (LinearMap.ker_eq_bot.mpr axis_inj)
  have hdis : Disjoint (Submodule.span ℚ (Set.range z)) (Submodule.span ℚ (Set.range w)) :=
    hd.mono_right (Submodule.span_mono (by
      rintro _ ⟨j,rfl⟩
      exact ⟨j,j.property,rfl⟩))
  let n := s.ncard + Fintype.card ι
  let e : Fin n ≃ (s ⊕ ι) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card (α := s), Nat.card_coe_set_eq])).symm
  let v := (Sum.elim w z) ∘ e
  have hv : LinearIndependent ℚ v := (hw.sum_type hi hdis.symm).comp e e.injective
  let L := algebraicClosure K ℂ
  let M := adjoin L (Set.range (Complex.exp ∘ z))
  have inside (x : ℂ) (hx : x ∈ L) : x ∈ M :=
    M.algebraMap_mem ⟨x,hx⟩
  have members (j : s ⊕ ι) : Sum.elim w z j ∈ M ∧ Complex.exp (Sum.elim w z j) ∈ M := by
    cases j with
    | inl k =>
      have h := span_graph hf (Submodule.subset_span k.property)
      exact ⟨inside _ h.1,inside _ h.2⟩
    | inr k =>
      exact ⟨inside _ (halg k), subset_adjoin L _ (Set.mem_range_self k)⟩
  have lower : (n : Cardinal) ≤ Algebra.trdeg ℚ M := by
    have hle : adjoin ℚ (Set.range v ∪ Set.range (Complex.exp ∘ v)) ≤ M.restrictScalars ℚ := by
      apply adjoin_le_iff.mpr
      rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
      · exact (members (e j)).1
      · exact (members (e j)).2
    exact (sc n v hv).trans (trdeg_le_of_injective (inclusion hle) (inclusion_injective hle))
  have hb : Algebra.trdeg ℚ L ≤ (s.ncard : Cardinal) := trdeg_bound_ac hf
  rw [← trdeg_add_eq ℚ L] at lower
  have total : (s.ncard : Cardinal) + (Fintype.card ι : Cardinal) ≤
      (s.ncard : Cardinal) + Algebra.trdeg L M := by
    rw [← Nat.cast_add]
    exact lower.trans (add_le_add_left hb _)
  apply independent_of_size
  rw [Cardinal.mk_fintype]
  rw [add_comm (s.ncard : Cardinal), add_comm (s.ncard : Cardinal),
    Cardinal.add_nat_le_add_nat_iff] at total
  exact total

/-- In particular, linearly independent real parts are sufficient, even
for a possibly infinite family. -/
theorem relative_exponentials (sc : Schanuel) (h : Good K) (z : ι → ℂ)
    (halg : ∀ j, z j ∈ algebraicClosure K ℂ)
    (hi : LinearIndependent ℚ (fun j => (z j).re)) :
    AlgebraicIndependent (algebraicClosure K ℂ) (Complex.exp ∘ z) := by
  obtain ⟨s,hf⟩ := h
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  let u := fun j : t => z j
  have hp : LinearIndependent ℚ (realProjection ∘ u) :=
    hi.comp (fun j : t => j.val) Subtype.val_injective
  apply Frame.relative_finite sc hf u (fun j => halg j) (LinearIndependent.of_comp realProjection hp)
  exact (Submodule.range_ker_disjoint hp).mono_right (Submodule.span_le.mpr (by
    rintro _ ⟨x,_,rfl⟩
    exact projection_axis x))

#print axioms relative_exponentials

end Spiral
end RelativeExponentialsBlock

/- JointConstructions.lean -/
section JointConstructionsBlock

/-!
The field generated by straightedge, compass, and any number of
translated affine rotations with coefficients from preceding steps.
Both kinds of instrument in the two questions can be used together,
including intersections between their curves.
-/

namespace Spiral

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000

variable {D K L : FieldR} {a b c d x y z : ℂ} {S T : Set ℂ}
variable {P Q : AffineCurve}

/-- A point can be added to any construction field by extending it to
another such field. This quantifier permits composition of finite histories. -/
def Accessible (z : ℂ) (D : FieldR := ⊥) : Prop := ∀ K, Good K D → ∃ L, K ≤ L ∧ Good L D ∧ Pt L z

theorem Accessible.combine (hx : Accessible x D) (hy : Accessible y D)
    (f : ∀ K, Pt K x → Pt K y → Pt K z) : Accessible z D := by
  intro K g
  obtain ⟨A,p,gA,ha⟩ := hx K g
  obtain ⟨B,q,gB,hb⟩ := hy A gA
  exact ⟨B,p.trans q,gB,f B (ha.up q) hb⟩

theorem Accessible.single (hx : Accessible x D) (f : ∀ K, Pt K x → Pt K z) : Accessible z D := by
  intro K g
  obtain ⟨A,p,gA,ha⟩ := hx K g
  exact ⟨A,p,gA,f A ha⟩

/-- Simultaneous access to every point in a finite family. -/
theorem accessible_finite {s : Set ℂ} (hs : s.Finite) (ha : ∀ z ∈ s, Accessible z D)
    (K : FieldR) (g : Good K D) : ∃ L, K ≤ L ∧ Good L D ∧ ∀ z ∈ s, Pt L z := by
  induction s, hs using Set.Finite.induction_on generalizing K with
  | empty => exact ⟨K,le_rfl,g,by simp⟩
  | @insert z t _ _ ih =>
    obtain ⟨A,p,gA,hA⟩ := ih (fun x hx => ha x (Set.mem_insert_of_mem z hx)) K g
    obtain ⟨B,q,gB,hB⟩ := ha z (Set.mem_insert ..) A gA
    refine ⟨B,p.trans q,gB,?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hB
    · exact (hA _ hw).up q

noncomputable def ambientOver (D : FieldR) : Subfield ℂ where
  carrier := {z | Accessible z D}
  zero_mem' := fun K g => ⟨K,le_rfl,g,Pt.zero K⟩
  one_mem' := fun K g => ⟨K,le_rfl,g,Pt.one K⟩
  add_mem' := fun hx hy => Accessible.combine hx hy (fun _ a b => a.add b)
  mul_mem' := fun hx hy => Accessible.combine hx hy (fun _ a b => a.mul b)
  neg_mem' := fun hx => Accessible.single hx (fun K h => by simpa using (Pt.zero K).sub h)
  inv_mem' := fun _ hx => Accessible.single hx (fun _ h => h.inv)

theorem mem_ambientOver : z ∈ ambientOver D ↔ Accessible z D := Iff.rfl

def OrdinaryOver (F : Subfield ℂ) (S : Set ℂ) : Prop :=
  ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ OMA.S_mo_488066.IsDrawn a b S

def CoeffOver (F : Subfield ℂ) (P : AffineCurve) : Prop :=
  P.a ∈ F ∧ P.b ∈ F ∧ P.c ∈ F

/-- All pairwise intersections are allowed, including ordinary curves,
one curve of each kind, and two different traces in the rotating family. -/
structure ToolClosed (F : Subfield ℂ) : Prop where
  ordinary : ∀ {S T z}, OrdinaryOver F S → OrdinaryOver F T → S ≠ T → z ∈ S → z ∈ T → z ∈ F
  single : ∀ {S P z}, OrdinaryOver F S → CoeffOver F P → z ∈ S → z ∈ P.trace → z ∈ F
  pair : ∀ {P Q z}, CoeffOver F P → CoeffOver F Q → P.trace ≠ Q.trace →
    z ∈ P.trace → z ∈ Q.trace → z ∈ F

/-- The least subfield closed under the stated operations. -/
noncomputable def joint : Subfield ℂ := sInf {F : Subfield ℂ | ToolClosed F}

theorem OrdinaryOver.up {F G : Subfield ℂ} (h : OrdinaryOver F S) (p : F ≤ G) :
    OrdinaryOver G S := by
  obtain ⟨x,hx,y,hy,n,s⟩ := h
  exact ⟨x,p hx,y,p hy,n,s⟩

theorem CoeffOver.up {F G : Subfield ℂ} (h : CoeffOver F P) (p : F ≤ G) :
    CoeffOver G P := ⟨p h.1,p h.2.1,p h.2.2⟩

theorem joint_le {F : Subfield ℂ} (h : ToolClosed F) : joint ≤ F := sInf_le h

theorem joint_closed : ToolClosed joint := by
  constructor
  · intro S T z hs ht hne hz hw
    apply Subfield.mem_sInf.mpr
    intro F h
    have hc : ToolClosed F := h
    exact hc.ordinary (hs.up (joint_le hc)) (ht.up (joint_le hc)) hne hz hw
  · intro S P z hs hp hz hw
    apply Subfield.mem_sInf.mpr
    intro F h
    have hc : ToolClosed F := h
    exact hc.single (hs.up (joint_le hc)) (hp.up (joint_le hc)) hz hw
  · intro P Q z hp hq hne hz hw
    apply Subfield.mem_sInf.mpr
    intro F h
    have hc : ToolClosed F := h
    exact hc.pair (hp.up (joint_le hc)) (hq.up (joint_le hc)) hne hz hw

theorem CoeffOver.get (h : CoeffOver (ambientOver D) P) (g : Good K D) :
    ∃ L, K ≤ L ∧ Good L D ∧ P.InField L := by
  obtain ⟨A,p,gA,ha⟩ := mem_ambientOver.mp h.1 K g
  obtain ⟨B,q,gB,hb⟩ := mem_ambientOver.mp h.2.1 A gA
  obtain ⟨C,r,gC,hc⟩ := mem_ambientOver.mp h.2.2 B gB
  exact ⟨C,p.trans (q.trans r),gC,ha.up (q.trans r),hb.up r,hc⟩

theorem OrdinaryOver.get (h : OrdinaryOver (ambientOver D) S) (g : Good K D) :
    ∃ L, K ≤ L ∧ Good L D ∧ ∃ a b, Pt L a ∧ Pt L b ∧ a ≠ b ∧ OMA.S_mo_488066.IsDrawn a b S := by
  obtain ⟨a,ha,b,hb,n,s⟩ := h
  obtain ⟨A,p,gA,ha⟩ := mem_ambientOver.mp ha K g
  obtain ⟨B,q,gB,hb⟩ := mem_ambientOver.mp hb A gA
  exact ⟨B,p.trans q,gB,a,b,ha.up q,hb,n,s⟩

theorem ambient_closed (sc : Schanuel) : ToolClosed (ambientOver D) := by
  constructor
  · intro S T z hs ht hne hz hw
    apply mem_ambientOver.mpr
    intro K g
    obtain ⟨A,p,gA,a,b,ha,hb,n,s⟩ := hs.get g
    obtain ⟨B,q,gB,c,d,hc,hd,m,t⟩ := ht.get gA
    obtain ⟨L,r,gL,hL⟩ := ordinary_point gB (ha.up q) (hb.up q) hc hd n m s t hne hz hw
    exact ⟨L,p.trans (q.trans r),gL,hL⟩
  · intro S P z hs hp hz hw
    apply mem_ambientOver.mpr
    intro K g
    obtain ⟨A,p,gA,a,b,ha,hb,n,s⟩ := hs.get g
    obtain ⟨B,q,gB,hP⟩ := hp.get gA
    obtain ⟨L,r,gL,hL⟩ := AffineCurve.ordinary sc gB hP (ha.up q) (hb.up q) n s hz hw
    exact ⟨L,p.trans (q.trans r),gL,hL⟩
  · intro P Q z hp hq hne hz hw
    apply mem_ambientOver.mpr
    intro K g
    obtain ⟨A,p,gA,hP⟩ := hp.get g
    obtain ⟨B,q,gB,hQ⟩ := hq.get gA
    obtain ⟨L,r,gL,hL⟩ := AffineCurve.intersection sc gB (hP.up q) hQ hne hz hw
    exact ⟨L,p.trans (q.trans r),gL,hL⟩

noncomputable abbrev ambient := ambientOver ⊥

theorem mem_ambient : z ∈ ambient ↔ Accessible z := Iff.rfl

theorem joint_subset_over (sc : Schanuel) (D : FieldR) : joint ≤ ambientOver D :=
  joint_le (ambient_closed sc)

/-- Relative form, with a finite construction field K as the ground field. -/
theorem joint_relative (sc : Schanuel) (g : Good K) (h : RootClosed D) (le : K ≤ D)
    (hz : z ∈ joint) (ha : IsAlgebraic K z) : Pt D z := by
  obtain ⟨L,_,⟨_,f⟩,p⟩ := mem_ambientOver.mp (joint_subset_over sc K hz) K g.restart
  exact (f.regular D le h).coords p ha

theorem joint_regular (sc : Schanuel) (h : RootClosed D) (hz : z ∈ joint)
    (ha : IsAlgebraic ℚ z) : Pt D z :=
  joint_relative sc base h bot_le hz (ha.tower_top _)

theorem joint_subset (sc : Schanuel) : joint ≤ ambient := joint_le (ambient_closed sc)

theorem joint_distance (sc : Schanuel) (hx : x ∈ joint) (hy : y ∈ joint) :
    dist x y ^ 3 ≠ 2 := by
  obtain ⟨K,_,g,h⟩ := mem_ambient.mp (joint_subset sc (joint.sub_mem hx hy)) ⊥ base
  rw [Complex.dist_eq]
  exact no_length g h

theorem joint_no_root (sc : Schanuel) (hz : z ∈ joint) : z ^ 3 ≠ 2 := by
  obtain ⟨K,_,g,h⟩ := mem_ambient.mp (joint_subset sc hz) ⊥ base
  exact no_root g h

theorem joint_no_e (sc : Schanuel) : Complex.exp 1 ∉ joint := by
  intro hz
  obtain ⟨K,_,g,h⟩ := mem_ambient.mp (joint_subset sc hz) ⊥ base
  exact e_outside sc g (mem_algebraicClosure_iff.mp h.alg)

#print axioms joint_distance
#print axioms joint_no_e
end Spiral
end JointConstructionsBlock

/- ToolEmbeddings.lean -/
section ToolEmbeddingsBlock

namespace Spiral
open Complex (I)
open OMA.S_mo_488066 (lineThrough circleThrough)

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 160000

variable {a b c d z : ℂ} {S T : Set ℂ}

/-- Construct the imaginary unit by two circles about ±1, their
perpendicular bisector, and the unit circle. -/
theorem joint_I : I ∈ joint := by
  let v := (Real.sqrt 3 : ℂ) * I
  have hr : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hn : (0 : ℂ) ≠ v := (mul_ne_zero hr Complex.I_ne_zero).symm
  have hm : (-1 : ℂ) ∈ joint := joint.neg_mem joint.one_mem
  have hv : v ∈ joint := by
    apply joint_closed.ordinary (S := circleThrough 1 (-1)) (T := circleThrough (-1) 1)
      ⟨1,joint.one_mem,-1,hm,by norm_num,Or.inr rfl⟩
      ⟨-1,hm,1,joint.one_mem,by norm_num,Or.inr rfl⟩
    · intro he
      have h : (1 : ℂ) ∈ circleThrough (-1) 1 := rfl
      rw [← he] at h
      norm_num [circleThrough] at h
    all_goals
      change dist v _ = dist _ _
      rw [Complex.dist_eq,Complex.dist_eq,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        Complex.sq_norm,Complex.sq_norm]
      norm_num [v,Complex.normSq_apply,← pow_two,Real.sq_sqrt]
  apply joint_closed.ordinary (S := lineThrough 0 v) (T := circleThrough 0 1)
    ⟨0,joint.zero_mem,v,hv,hn,Or.inl rfl⟩
    ⟨0,joint.zero_mem,1,joint.one_mem,zero_ne_one,Or.inr rfl⟩
  · intro he
    have h : (0 : ℂ) ∈ lineThrough 0 v := ⟨0,by simp⟩
    rw [he] at h
    simp [circleThrough] at h
  · refine ⟨(Real.sqrt 3)⁻¹,?_⟩
    rw [zero_add,sub_zero,Complex.ofReal_inv]
    unfold v
    rw [← mul_assoc,inv_mul_cancel₀ hr,one_mul]
  · simp [circleThrough]

noncomputable def standardSpiral : AffineCurve := ⟨0,0,1,one_ne_zero⟩

theorem spiral_trace (hz : z ∈ OMA.S_mo_116925.spiral) :
    z ∈ standardSpiral.trace := by
  obtain ⟨t,_,rfl⟩ := hz
  exact ⟨t,by simp [standardSpiral,AffineCurve.point,AffineCurve.displacement,unit]⟩

theorem spiral_in_joint (hz : OMA.S_mo_116925.Constructible z) : z ∈ joint := by
  induction hz with
  | zero => exact joint.zero_mem
  | one => exact joint.one_mem
  | @inter a b c d z S T _ _ _ _ hab hcd hs ht hne hz hw ia ib ic id' =>
    exact joint_closed.ordinary (S := S) (T := T) ⟨a,ia,b,ib,hab,hs⟩ ⟨c,ic,d,id',hcd,ht⟩ hne hz hw
  | @spiral_inter a b z S _ _ hab hs hz he ia ib =>
    exact joint_closed.single (S := S) (P := standardSpiral) ⟨a,ia,b,ib,hab,hs⟩
      ⟨joint.zero_mem,joint.zero_mem,joint.one_mem⟩ hz (spiral_trace he)

noncomputable def involute (a b : ℂ) (hn : a ≠ b) : AffineCurve :=
  ⟨a,b-a,-((b-a)*I),neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hn.symm) Complex.I_ne_zero)⟩

theorem winder_trace (hn : a ≠ b) :
    OMA.S_mo_506172.winderCurve a b = (involute a b hn).trace := by
  ext z
  rw [wind_iff]
  change (∃ t, z = wind a b t) ↔ ∃ t, (involute a b hn).point t = z
  apply exists_congr
  intro t
  rw [eq_comm]
  have eq : wind a b t = (involute a b hn).point t := by
    simp only [AffineCurve.point,AffineCurve.displacement,involute,wind,arm]
    ring
  rw [eq]

theorem winder_over (ha : a ∈ joint) (hb : b ∈ joint)
    (hn : a ≠ b) (hs : OMA.S_mo_506172.IsDrawn a b S) :
    OrdinaryOver joint S ∨ ∃ P, CoeffOver joint P ∧ S = P.trace := by
  rcases hs with h | h | h
  · exact Or.inl ⟨a,ha,b,hb,hn,Or.inl h⟩
  · exact Or.inl ⟨a,ha,b,hb,hn,Or.inr h⟩
  · have hm := joint.sub_mem hb ha
    exact Or.inr ⟨involute a b hn,⟨ha,hm,joint.neg_mem (joint.mul_mem hm joint_I)⟩,
      h.trans (winder_trace hn)⟩

theorem winder_in_joint (hz : OMA.S_mo_506172.Constructible z) : z ∈ joint := by
  induction hz with
  | zero => exact joint.zero_mem
  | one => exact joint.one_mem
  | @inter a b c d z S T _ _ _ _ hab hcd hs ht hne hz hw ia ib ic id' =>
    rcases winder_over ia ib hab hs with hS | ⟨P,hP,rfl⟩ <;>
      rcases winder_over ic id' hcd ht with hT | ⟨Q,hQ,rfl⟩
    · exact joint_closed.ordinary hS hT hne hz hw
    · exact joint_closed.single hS hQ hz hw
    · exact joint_closed.single hT hP hw hz
    · exact joint_closed.pair hP hQ hne hz hw

/-- In particular the distance between a point constructed using one
instrument and a point constructed using the other is never the desired length. -/
theorem cross_distance (sc : Schanuel) (ha : OMA.S_mo_116925.Constructible a)
    (hb : OMA.S_mo_506172.Constructible b) : dist a b ^ 3 ≠ 2 :=
  joint_distance sc (spiral_in_joint ha) (winder_in_joint hb)

#print axioms cross_distance
end Spiral
end ToolEmbeddingsBlock

/- FieldIndependence.lean -/
section FieldIndependenceBlock

/-!
Independence over the entire field of constructions, including infinite
families of exponents. We record the finite sets of coefficients needed
by algebraic equations and a proposed polynomial relation simultaneously.
-/

namespace Spiral

open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {F : Subfield ℂ} {z : ℂ} {ι : Type}

theorem coefficient_support (h : IsAlgebraic F z) :
    ∃ s : Finset ℂ, (∀ x ∈ s, x ∈ F) ∧
      ∀ K : FieldR, (∀ x ∈ s, Pt K x) → z ∈ algebraicClosure K ℂ := by
  obtain ⟨p,hp,hz⟩ := h
  let q := p.map (algebraMap F ℂ)
  have hn : q ≠ 0 := Polynomial.map_ne_zero hp
  have he : q.eval z = 0 := by
    rw [Polynomial.eval_map_algebraMap]
    exact hz
  refine ⟨q.coeffs,?_,?_⟩
  · intro x hx
    obtain ⟨n,_,eq⟩ := Polynomial.mem_coeffs_iff.mp hx
    rw [eq, Polynomial.coeff_map]
    exact (p.coeff n).property
  intro K hs
  let L := algebraicClosure K ℂ
  have hl : q ∈ Polynomial.lifts (algebraMap L ℂ) := by
    apply (Polynomial.lifts_iff_coeffs_subset_range _).mpr
    intro x hx
    exact ⟨⟨x,(hs x hx).alg⟩,rfl⟩
  obtain ⟨r,hr⟩ := (Polynomial.mem_lifts _).mp hl
  by_contra hz
  have htr : Transcendental K z := fun h => hz (mem_algebraicClosure_iff.mpr h)
  apply htr.algebraicClosure
  refine ⟨r,?_,?_⟩
  · rintro rfl
    exact hn (by rw [← hr,Polynomial.map_zero])
  · rw [← Polynomial.eval_map_algebraMap,hr]
    exact he

theorem algebraic_support (hF : F ≤ ambient) (h : IsAlgebraic F z) :
    ∃ s : Finset ℂ, (∀ x ∈ s, Accessible x) ∧
      ∀ K : FieldR, (∀ x ∈ s, Pt K x) → z ∈ algebraicClosure K ℂ := by
  obtain ⟨s,hs,he⟩ := coefficient_support h
  exact ⟨s,fun x hx => mem_ambient.mp (hF (hs x hx)),he⟩

/-- One finite construction field accommodates the algebraic data of a
finite tuple and any requested finite list of additional coefficients. -/
theorem joint_support (hF : F ≤ ambient) [Finite ι] (x : ι → ℂ)
    (ha : ∀ i, IsAlgebraic F (x i)) (u : Set ℂ) (hu : u.Finite) (hh : ∀ z ∈ u, z ∈ F) :
    ∃ K : FieldR, Good K ∧ (∀ i, x i ∈ algebraicClosure K ℂ) ∧
      ∀ z ∈ u, z ∈ algebraicClosure K ℂ := by
  choose s hs he using fun i => algebraic_support hF (ha i)
  let w := ⋃ i, (s i : Set ℂ)
  have hw : w.Finite := Set.finite_iUnion (fun i => (s i).finite_toSet)
  have hw' : ∀ z ∈ w ∪ u, Accessible z := by
    rintro z (hz | hz)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
      exact hs i z hi
    · exact mem_ambient.mp (hF (hh z hz))
  obtain ⟨K,_,g,h⟩ := accessible_finite (hw.union hu) hw' ⊥ base
  exact ⟨K,g,fun i => he i K (fun z hz => h z (Or.inl (Set.mem_iUnion.mpr ⟨i,hz⟩))),
    fun z hz => (h z (Or.inr hz)).alg⟩

theorem field_exp_finite (sc : Schanuel) (hF : F ≤ ambient) [Finite ι]
    (x : ι → ℂ) (ha : ∀ i, IsAlgebraic F (x i))
    (hi : LinearIndependent ℚ (fun i => (x i).re)) :
    AlgebraicIndependent F (Complex.exp ∘ x) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  let q := MvPolynomial.map (algebraMap F ℂ) p
  have hq : ∀ z ∈ (q.coeffs : Set ℂ), z ∈ F := by
    intro z hz
    obtain ⟨y,_,rfl⟩ := MvPolynomial.coe_coeffs_map (algebraMap F ℂ) p hz
    exact y.property
  obtain ⟨K,g,hx,hc⟩ := joint_support hF x ha _ q.coeffs.finite_toSet hq
  let L := algebraicClosure K ℂ
  have hl : q ∈ Set.range (MvPolynomial.map (σ := ι) (algebraMap L ℂ)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    exact ⟨⟨a,hc a ha⟩,rfl⟩
  obtain ⟨r,hr⟩ := hl
  have he : MvPolynomial.aeval (Complex.exp ∘ x) r = 0 := by
    rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq_eval_map,hr]
    rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq_eval_map] at hp
    exact hp
  have hz := algebraicIndependent_iff.mp (relative_exponentials sc g x hx hi) r he
  have hn : q = 0 := by rw [← hr,hz,map_zero]
  apply MvPolynomial.map_injective (algebraMap F ℂ) (algebraMap F ℂ).injective
  rw [map_zero]
  exact hn

theorem field_exponentials (sc : Schanuel) (hF : F ≤ ambient)
    (x : ι → ℂ) (ha : ∀ i, IsAlgebraic F (x i))
    (hi : LinearIndependent ℚ (fun i => (x i).re)) :
    AlgebraicIndependent F (Complex.exp ∘ x) := by
  apply algebraicIndependent_of_finite_type
  intro s hs
  let := hs.fintype
  exact field_exp_finite sc hF (fun j : s => x j) (fun j => ha j)
    (hi.comp (fun j : s => j.val) Subtype.val_injective)

theorem joint_exponentials (sc : Schanuel) (x : ι → ℂ)
    (ha : ∀ i, IsAlgebraic joint (x i))
    (hi : LinearIndependent ℚ (fun i => (x i).re)) :
    AlgebraicIndependent joint (Complex.exp ∘ x) :=
  field_exponentials sc (joint_subset sc) x ha hi

theorem field_exp (sc : Schanuel) (hF : F ≤ ambient)
    (ha : IsAlgebraic F z) (hr : z.re ≠ 0) :
    Transcendental F (Complex.exp z) := by
  intro h
  obtain ⟨s,hs,he⟩ := algebraic_support hF h
  obtain ⟨t,ht,ht'⟩ := algebraic_support hF ha
  have hh : ∀ x ∈ (s : Set ℂ) ∪ (t : Set ℂ), Accessible x := by
    rintro x (hx | hx)
    · exact hs x hx
    · exact ht x hx
  obtain ⟨K,_,g,hK⟩ := accessible_finite (s.finite_toSet.union t.finite_toSet) hh ⊥ base
  have hz := ht' K (fun x hx => hK x (Or.inr hx))
  apply exp_outside sc g hz hr
  exact mem_algebraicClosure_iff.mp (he K (fun x hx => hK x (Or.inl hx)))

theorem joint_exp (sc : Schanuel) (ha : IsAlgebraic joint z) (hr : z.re ≠ 0) :
    Transcendental joint (Complex.exp z) :=
  field_exp sc (joint_subset sc) ha hr

theorem e_transcendental (sc : Schanuel) : Transcendental joint (Complex.exp 1) :=
  joint_exp sc (by simpa using isAlgebraic_algebraMap (A := ℂ) (1 : joint)) (by simp)

#print axioms joint_exponentials
#print axioms e_transcendental
end Spiral
end FieldIndependenceBlock

/- CompassGeometry.lean -/
section CompassGeometryBlock

/-!
Straightedge and compass closure from the actual intersection rules.
An equilateral triangle realizes an affine operation whose two coefficients
are mutual inverses. Composing it three times gives addition.
-/

namespace Spiral
open Complex (I normSq)
open OMA.S_mo_488066 (lineThrough circleThrough IsDrawn)

structure Compass where
  made : ℂ → Prop
  zero : made 0
  one : made 1
  inter : ∀ {a b c d z : ℂ} {S T : Set ℂ},
    made a → made b → made c → made d →
    a ≠ b → c ≠ d → IsDrawn a b S → IsDrawn c d T → S ≠ T → z ∈ S → z ∈ T → made z

namespace Compass

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 170000

variable (E : Compass) {a b c d z : ℂ}

theorem circle_iff : z ∈ circleThrough a b ↔ normSq (z-a) = normSq (b-a) := by
  change dist z a = dist b a ↔ _
  rw [Complex.dist_eq,Complex.dist_eq,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm,Complex.sq_norm]

theorem line_circle_ne (h : a ≠ b) : lineThrough a b ≠ circleThrough c d := by
  intro eq
  have mem (t : ℝ) : normSq (a + (t : ℂ)*(b-a)-c) = normSq (d-c) :=
    circle_iff.mp (eq ▸ (show a + (t : ℂ)*(b-a) ∈ lineThrough a b from ⟨t,rfl⟩))
  have h0 := mem 0
  have hp := mem 1
  have hm := mem (-1)
  have he : 2 * normSq (b-a) = 0 := by
    rw [Complex.ofReal_zero,zero_mul,add_zero] at h0
    rw [Complex.ofReal_one,one_mul] at hp
    rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] at hm
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.neg_re,Complex.neg_im] at *
    linear_combination hp + hm - 2*h0
  exact (mul_ne_zero two_ne_zero (Complex.normSq_pos.mpr (sub_ne_zero.mpr h.symm)).ne') he

theorem circle_pair_ne (h : a ≠ b) : circleThrough a b ≠ circleThrough b a := by
  intro he
  have hz : a ∈ circleThrough b a := rfl
  rw [← he] at hz
  simp [circleThrough] at hz
  exact h hz.symm

noncomputable def omega60 : ℂ := (1 + (Real.sqrt 3 : ℂ) * I) / 2

theorem omega_right : normSq omega60 = 1 := by
  have he : omega60 = (1 + (Real.sqrt 3 : ℂ) * I) * (2⁻¹ : ℝ) := by
    simp [omega60,div_eq_mul_inv]
  rw [he]
  norm_num [Complex.normSq_apply]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem omega_left : normSq (1 - omega60) = 1 := by
  have he : 1-omega60 = (1 - (Real.sqrt 3 : ℂ) * I) * (2⁻¹ : ℝ) := by
    push_cast
    unfold omega60
    ring
  rw [he]
  norm_num [Complex.normSq_apply]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem omega_inverse : (1-omega60)*omega60 = 1 := by
  have he : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold omega60
  linear_combination -I^2/4 * he - 3/4 * Complex.I_sq

theorem equilateral (ha : E.made a) (hb : E.made b) :
    E.made ((1-omega60)*a + omega60*b) := by
  by_cases h : a = b
  · subst b
    rwa [show (1-omega60)*a + omega60*a = a from by ring]
  refine E.inter (S := circleThrough a b) (T := circleThrough b a)
    ha hb hb ha h (Ne.symm h) (Or.inr rfl) (Or.inr rfl) (circle_pair_ne h) ?_ ?_
  · apply circle_iff.mpr
    rw [show (1-omega60)*a + omega60*b - a = omega60*(b-a) from by ring,
      Complex.normSq_mul,omega_right,one_mul]
  · apply circle_iff.mpr
    rw [show (1-omega60)*a + omega60*b - b = (1-omega60)*(a-b) from by ring,
      Complex.normSq_mul,omega_left,one_mul]

theorem add (ha : E.made a) (hb : E.made b) : E.made (a+b) := by
  have h := E.equilateral (E.equilateral E.zero ha) (E.equilateral hb E.zero)
  simp only [mul_zero,zero_add,add_zero,← mul_assoc,omega_inverse,
    show omega60*(1-omega60) = 1 by rw [mul_comm,omega_inverse],one_mul] at h
  exact h

theorem neg (ha : E.made a) : E.made (-a) := by
  by_cases h : 0 = a
  · rw [← h,neg_zero]
    exact E.zero
  refine E.inter (S := lineThrough 0 a) (T := circleThrough 0 a) E.zero ha E.zero ha h h
    (Or.inl rfl) (Or.inr rfl) (line_circle_ne h) ⟨-1,by simp⟩ ?_
  simp [circleThrough]

theorem sub (ha : E.made a) (hb : E.made b) : E.made (a-b) := by
  rw [sub_eq_add_neg]
  exact E.add ha (E.neg hb)

theorem imag : E.made I := by
  have hw : E.made omega60 := by simpa using E.equilateral E.zero E.one
  have hv : E.made ((Real.sqrt 3 : ℂ)*I) := by
    have he := E.sub (E.add hw hw) E.one
    rwa [show omega60 + omega60 - 1 = (Real.sqrt 3 : ℂ)*I by unfold omega60; ring] at he
  have hr : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hn := (mul_ne_zero hr Complex.I_ne_zero).symm
  refine E.inter (S := lineThrough 0 ((Real.sqrt 3 : ℂ)*I)) (T := circleThrough 0 1)
    E.zero hv E.zero E.one hn zero_ne_one (Or.inl rfl) (Or.inr rfl) (line_circle_ne hn)
    ⟨(Real.sqrt 3)⁻¹,?_⟩ ?_
  · rw [zero_add,sub_zero,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ hr,one_mul]
  · simp [circleThrough]

end Compass
end Spiral
end CompassGeometryBlock

/- CompassArithmetic.lean -/
section CompassArithmeticBlock

namespace Spiral.Compass
open Complex (I normSq)
open OMA.S_mo_488066 (lineThrough circleThrough)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000

variable (E : Compass) {a b z : ℂ} {x y : ℝ}

def realPoint (x : ℝ) := E.made x

theorem vertical_iff : z ∈ lineThrough a (a+I) ↔ z.re = a.re := by
  constructor
  · rintro ⟨t,rfl⟩
    simp
  · intro h
    refine ⟨z.im-a.im,Complex.ext ?_ ?_⟩
    · simpa using h
    · simp

theorem horizontal_iff : z ∈ lineThrough a (a+1) ↔ z.im = a.im := by
  constructor
  · rintro ⟨t,rfl⟩
    simp
  · intro h
    refine ⟨z.re-a.re,Complex.ext ?_ ?_⟩
    · simp
    · simpa using h

theorem vertical (ha : E.made a) (hb : E.made b) (h : b.re ≠ 0)
    (hz : z.re = a.re) (ht : z ∈ lineThrough 0 b) : E.made z := by
  have h0 : (0 : ℂ) ≠ b := fun he => h (by rw [← he]; simp)
  refine E.inter (S := lineThrough a (a+I)) (T := lineThrough 0 b)
    ha (E.add ha E.imag) E.zero hb (by simp) h0 (Or.inl rfl) (Or.inl rfl)
    ?_ (vertical_iff.mpr hz) ht
  intro he
  have hm : (0 : ℂ) ∈ lineThrough 0 b := ⟨0,by simp⟩
  have hn : b ∈ lineThrough 0 b := ⟨1,by simp⟩
  rw [← he,vertical_iff] at hm hn
  exact h (hn.trans hm.symm)

theorem horizontal (ha : E.made a) (hb : E.made b) (h : b.im ≠ 0)
    (hz : z.im = a.im) (ht : z ∈ lineThrough 0 b) : E.made z := by
  have h0 : (0 : ℂ) ≠ b := fun he => h (by rw [← he]; simp)
  refine E.inter (S := lineThrough a (a+1)) (T := lineThrough 0 b)
    ha (E.add ha E.one) E.zero hb (by simp) h0 (Or.inl rfl) (Or.inl rfl)
    ?_ (horizontal_iff.mpr hz) ht
  intro he
  have hm : (0 : ℂ) ∈ lineThrough 0 b := ⟨0,by simp⟩
  have hn : b ∈ lineThrough 0 b := ⟨1,by simp⟩
  rw [← he,horizontal_iff] at hm hn
  exact h (hn.trans hm.symm)

theorem project_re (hz : E.made z) : E.realPoint z.re :=
  E.vertical hz E.one (by simp) (by simp) ⟨z.re,by simp⟩

theorem project_im (hz : E.made z) : E.realPoint z.im := by
  have hw : E.made ((z.im : ℂ)*(1+I)) :=
    E.horizontal hz (E.add E.one E.imag) (by simp) (by simp) ⟨z.im,by simp⟩
  simpa using E.project_re hw

theorem times_I (hx : E.realPoint x) : E.made ((x : ℂ)*I) := by
  have hw : E.made ((x : ℂ)*(1+I)) :=
    E.vertical (a := x) hx (E.add E.one E.imag) (by simp) (by simp) ⟨x,by simp⟩
  have ht := E.sub hw (show E.made (x : ℂ) from hx)
  rwa [show (x : ℂ)*(1+I) - x = x*I by ring] at ht

theorem coords (hr : E.realPoint z.re) (hi : E.realPoint z.im) : E.made z := by
  have h := E.add (show E.made (z.re : ℂ) from hr) (E.times_I hi)
  rwa [Complex.re_add_im] at h

theorem real_mul (hx : E.realPoint x) (hy : E.realPoint y) : E.realPoint (x*y) := by
  have hm : E.made ((x : ℂ)*(1+(y : ℂ)*I)) :=
    E.vertical (a := x) hx (E.add E.one (E.times_I hy)) (by simp) (by simp) ⟨x,by simp⟩
  simpa using E.project_im hm

theorem real_inv (hx : E.realPoint x) : E.realPoint x⁻¹ := by
  by_cases he : x = 0
  · simpa [he] using hx
  have hm : E.made (((x⁻¹ : ℝ) : ℂ)*((x : ℂ)+I)) :=
    E.vertical E.one (E.add (show E.made (x : ℂ) from hx) E.imag) (by simpa)
      (by simp [he]) ⟨x⁻¹,by simp⟩
  simpa using E.project_im hm

noncomputable def reals : Subfield ℝ where
  carrier := {t | E.realPoint t}
  zero_mem' := by change E.made ((0 : ℝ) : ℂ); simpa using E.zero
  one_mem' := by change E.made ((1 : ℝ) : ℂ); simpa using E.one
  add_mem' := by
    intro x y hx hy
    change E.made (((x+y : ℝ) : ℂ))
    rw [Complex.ofReal_add]
    exact E.add hx hy
  mul_mem' := fun hx hy => E.real_mul hx hy
  neg_mem' := by
    intro x hx
    change E.made (((-x : ℝ) : ℂ))
    rw [Complex.ofReal_neg]
    exact E.neg hx
  inv_mem' := fun _ hx => E.real_inv hx

theorem real_mem : x ∈ E.reals ↔ E.made (x : ℂ) := Iff.rfl

theorem mul (ha : E.made a) (hb : E.made b) : E.made (a*b) := by
  have ar : a.re ∈ E.reals := E.project_re ha
  have ai : a.im ∈ E.reals := E.project_im ha
  have br : b.re ∈ E.reals := E.project_re hb
  have bi : b.im ∈ E.reals := E.project_im hb
  apply E.coords
  · rw [Complex.mul_re]
    exact E.reals.sub_mem (E.reals.mul_mem ar br) (E.reals.mul_mem ai bi)
  · rw [Complex.mul_im]
    exact E.reals.add_mem (E.reals.mul_mem ar bi) (E.reals.mul_mem ai br)

theorem inv (ha : E.made a) : E.made a⁻¹ := by
  have ar : a.re ∈ E.reals := E.project_re ha
  have ai : a.im ∈ E.reals := E.project_im ha
  have hm : normSq a ∈ E.reals := by
    rw [Complex.normSq_apply]
    exact E.reals.add_mem (E.reals.mul_mem ar ar) (E.reals.mul_mem ai ai)
  apply E.coords
  · rw [Complex.inv_re]
    exact E.reals.div_mem ar hm
  · rw [Complex.inv_im]
    exact E.reals.div_mem (E.reals.neg_mem ai) hm

theorem div (ha : E.made a) (hb : E.made b) : E.made (a/b) := by
  rw [div_eq_mul_inv]
  exact E.mul ha (E.inv hb)

noncomputable def points : Subfield ℂ where
  carrier := {z | E.made z}
  zero_mem' := E.zero
  one_mem' := E.one
  add_mem' := fun hx hy => E.add hx hy
  mul_mem' := fun hx hy => E.mul hx hy
  neg_mem' := fun hx => E.neg hx
  inv_mem' := fun _ hx => E.inv hx

theorem sqrt (hx : x ∈ E.reals) : Real.sqrt x ∈ E.reals := by
  by_cases hn : 0 ≤ x
  · let u := (x-1)/2
    let v := (x+1)/2
    let w : ℂ := (u : ℂ) + (Real.sqrt x : ℂ)*I
    have ht : (2 : ℝ) ∈ E.reals := by simp
    have hu : E.made u := E.reals.div_mem (E.reals.sub_mem hx E.reals.one_mem) ht
    have hv : E.made v := E.reals.div_mem (E.reals.add_mem hx E.reals.one_mem) ht
    have hp : 0 < v := by unfold v; positivity
    have h0 : (0 : ℂ) ≠ v := (Complex.ofReal_ne_zero.mpr hp.ne').symm
    have hne : (u : ℂ) ≠ u+I := by simp
    have hw : E.made w := by
      refine E.inter (S := lineThrough u (u+I)) (T := circleThrough 0 v)
        hu (E.add hu E.imag) E.zero hv hne h0 (Or.inl rfl) (Or.inr rfl)
        (line_circle_ne hne) (vertical_iff.mpr ?_) (circle_iff.mpr ?_)
      · simp [w]
      · simp [w,Complex.normSq_apply]
        unfold u v
        nlinarith only [Real.sq_sqrt hn]
    have hw' : w.im ∈ E.reals := E.project_im hw
    simpa [w] using hw'
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hn)]
    exact E.reals.zero_mem

#print axioms sqrt
end Spiral.Compass
end CompassArithmeticBlock

/- WinderAngles.lean -/
section WinderAnglesBlock

namespace Spiral
open Complex (I normSq)
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000

/-- The ordinary straightedge and compass rules in the winder problem. -/
def winderCompass : Compass where
  made := OMA.S_mo_506172.Constructible
  zero := .zero
  one := .one
  inter := by
    intro a b c d z S T ha hb hc hd hab hcd hs ht hne hz hw
    apply OMA.S_mo_506172.Constructible.inter ha hb hc hd hab hcd _ _ hne hz hw
    · rcases hs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases ht with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

theorem Compass.unit_mem (E : Compass) (t : ℝ) :
    E.made (unit t) ↔ Real.cos t ∈ E.reals ∧ Real.sin t ∈ E.reals := by
  rw [← unit_iff]
  exact ⟨fun h => ⟨E.project_re h,E.project_im h⟩,fun h => E.coords h.1 h.2⟩

/- The unit winder only needs to meet circles about zero and tangent lines. -/
namespace WindAngles
open OMA.S_mo_506172

theorem unit_point (t : ℝ) : arm t * unit t ∈ winderCurve 0 1 :=
  wind_iff.mpr ⟨t,by simp [wind]⟩

theorem one_on : (1 : ℂ) ∈ winderCurve 0 1 := by
  simpa [arm,unit] using unit_point 0

theorem pi_on : arm Real.pi * unit Real.pi ∈ winderCurve 0 1 := unit_point Real.pi

theorem on_tangent {h z : ℂ} :
    z ∈ lineThrough h (h-h*I) ↔ ∃ t : ℝ, z = h * arm t := by
  apply exists_congr
  intro t
  rw [show h + (t : ℂ)*(h-h*I-h) = h*arm t by unfold arm; ring]

theorem line_ne (h : ℂ) (hs : normSq h = 1) :
    lineThrough h (h-h*I) ≠ winderCurve 0 1 := by
  intro he
  have ho := one_on
  rw [← he,on_tangent] at ho
  obtain ⟨t,ht⟩ := ho
  have hm := congrArg normSq ht
  rw [Complex.normSq_mul,hs,arm_sq,map_one,one_mul] at hm
  have ht0 : t = 0 := by nlinarith only [hm]
  have he1 : 1 = h := by simpa [ht0,arm] using ht
  have hp := pi_on
  rw [← he,on_tangent,← he1] at hp
  obtain ⟨u,hu⟩ := hp
  have hr := congrArg Complex.re hu
  norm_num [unit,Complex.exp_pi_mul_I,arm] at hr

theorem circle_ne (a : ℂ) : circleThrough 0 a ≠ winderCurve 0 1 := by
  intro he
  have ho := one_on
  have hp := pi_on
  rw [← he] at ho hp
  have hn := Compass.circle_iff.mp ho
  have hm := Compass.circle_iff.mp hp
  rw [sub_zero,sub_zero,map_one] at hn
  rw [sub_zero,sub_zero,Complex.normSq_mul,arm_sq,unit_sq,mul_one,← hn] at hm
  nlinarith only [Real.pi_pos,hm]

theorem angle {t : ℝ} (h : Constructible (unit t)) : t ∈ winderCompass.reals := by
  have hh : winderCompass.made (unit t) := h
  have hd := winderCompass.sub hh (winderCompass.mul hh winderCompass.imag)
  have hn : unit t ≠ unit t - unit t * I := by
    intro he
    have hp : unit t * I = 0 := by linear_combination he
    exact mul_ne_zero (unit_ne t) Complex.I_ne_zero hp
  have hpoint : winderCompass.made (unit t * arm t) :=
    Constructible.inter (S := lineThrough (unit t) (unit t-unit t*I))
      (T := winderCurve 0 1) h hd .zero .one hn zero_ne_one (Or.inl rfl)
      (Or.inr (Or.inr rfl)) (line_ne _ (unit_sq t)) (on_tangent.mpr ⟨t,rfl⟩)
      (by rw [mul_comm]; exact unit_point t)
  have hv := winderCompass.div hpoint hh
  rw [mul_div_cancel_left₀ _ (unit_ne t)] at hv
  have hi : (arm t).im ∈ winderCompass.reals := winderCompass.project_im hv
  simpa [arm] using winderCompass.reals.neg_mem hi

theorem phase {t : ℝ} (h : t ∈ winderCompass.reals) : Constructible (unit t) := by
  have hc : winderCompass.made (arm t) := winderCompass.sub winderCompass.one
    (winderCompass.times_I h)
  have hpoint : winderCompass.made (arm t * unit t) := by
    refine Constructible.inter (S := circleThrough 0 (arm t)) (T := winderCurve 0 1)
      .zero hc .zero .one (arm_ne t).symm zero_ne_one (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr rfl)) (circle_ne _) (Compass.circle_iff.mpr ?_) (unit_point t)
    rw [sub_zero,sub_zero,Complex.normSq_mul,unit_sq,mul_one]
  have hu := winderCompass.div hpoint hc
  rw [mul_div_cancel_left₀ _ (arm_ne t)] at hu
  exact hu

end WindAngles

structure AngleClosed (F : Subfield ℝ) : Prop where
  sqrt : ∀ {x : ℝ}, x ∈ F → Real.sqrt x ∈ F
  phase : ∀ t : ℝ, t ∈ F ↔ Real.cos t ∈ F ∧ Real.sin t ∈ F

theorem winder_angles : AngleClosed winderCompass.reals where
  sqrt := fun h => winderCompass.sqrt h
  phase t := by
    rw [← winderCompass.unit_mem]
    exact ⟨fun h => WindAngles.phase h,fun h => WindAngles.angle h⟩

#print axioms winder_angles
end Spiral
end WinderAnglesBlock

/- CommonAngles.lean -/
section CommonAnglesBlock

namespace Spiral
open Complex (I)
open OMA.S_mo_116925
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000

def spiralCompass : Compass where
  made := Constructible
  zero := .zero
  one := .one
  inter := by
    intro a b c d z S T ha hb hc hd hab hcd hs ht hne hz hw
    exact Constructible.inter ha hb hc hd hab hcd hs ht hne hz hw

namespace SpiralAngles
variable {t : ℝ}

theorem point (ht : 0 ≤ t) : (t : ℂ)*unit t ∈ spiral := ⟨t,ht,rfl⟩

theorem angle (ht : 0 ≤ t) (h : Constructible (unit t)) : t ∈ spiralCompass.reals := by
  have hp : spiralCompass.made ((t : ℂ)*unit t) :=
    Constructible.spiral_inter (S := lineThrough 0 (unit t)) .zero h (unit_ne t).symm
      (Or.inl rfl) ⟨t,by simp⟩ (point ht)
  have hc := spiralCompass.div hp (show spiralCompass.made (unit t) from h)
  rw [mul_div_cancel_right₀ _ (unit_ne t)] at hc
  exact hc

theorem phase (ht : 0 ≤ t) (h : t ∈ spiralCompass.reals) :
    Constructible (unit t) := by
  by_cases he : t = 0
  · simp [unit,he]
    exact .one
  have hne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  have hp : spiralCompass.made ((t : ℂ)*unit t) := by
    refine Constructible.spiral_inter (S := circleThrough 0 t) .zero (spiralCompass.real_mem.mp h)
      hne.symm (Or.inr rfl) (Compass.circle_iff.mpr ?_) (point ht)
    rw [sub_zero,sub_zero,Complex.normSq_mul,unit_sq,mul_one]
  have hc := spiralCompass.div hp (spiralCompass.real_mem.mp h)
  rw [mul_div_cancel_left₀ _ hne] at hc
  exact hc

theorem positive (ht : 0 ≤ t) :
    t ∈ spiralCompass.reals ↔ Real.cos t ∈ spiralCompass.reals ∧ Real.sin t ∈ spiralCompass.reals := by
  rw [← spiralCompass.unit_mem]
  exact ⟨fun h => phase ht h,fun h => angle ht h⟩

end SpiralAngles

theorem spiral_angles : AngleClosed spiralCompass.reals where
  sqrt := fun h => spiralCompass.sqrt h
  phase t := by
    by_cases ht : 0 ≤ t
    · exact SpiralAngles.positive ht
    · simpa using SpiralAngles.positive (neg_nonneg.mpr (le_of_not_ge ht))

/-- This field is independent of the choice of the instrument. -/
noncomputable def elementaryAngles : Subfield ℝ :=
  sInf {F : Subfield ℝ | AngleClosed F}

theorem elementary_closed : AngleClosed elementaryAngles where
  sqrt := by
    intro x hx
    apply Subfield.mem_sInf.mpr
    intro F h
    exact (show AngleClosed F from h).sqrt (Subfield.mem_sInf.mp hx F h)
  phase t := by
    constructor
    · intro ht
      have both (F : Subfield ℝ) (h : AngleClosed F) :=
        (h.phase t).mp (Subfield.mem_sInf.mp ht F h)
      exact ⟨Subfield.mem_sInf.mpr (fun F h => (both F h).1),
        Subfield.mem_sInf.mpr (fun F h => (both F h).2)⟩
    · rintro ⟨hc,hs⟩
      apply Subfield.mem_sInf.mpr
      intro F h
      exact ((show AngleClosed F from h).phase t).mpr
        ⟨Subfield.mem_sInf.mp hc F h,Subfield.mem_sInf.mp hs F h⟩

theorem elementary_common {z : ℂ} (hz : Pt elementaryAngles z) :
    Constructible z ∧ OMA.S_mo_506172.Constructible z := by
  have hs : elementaryAngles ≤ spiralCompass.reals := sInf_le spiral_angles
  have hw : elementaryAngles ≤ winderCompass.reals := sInf_le winder_angles
  exact ⟨spiralCompass.coords (hs hz.1) (hs hz.2),winderCompass.coords (hw hz.1) (hw hz.2)⟩

theorem elementary_real {x : ℝ} (hx : x ∈ elementaryAngles) :
    Constructible (x : ℂ) ∧ OMA.S_mo_506172.Constructible (x : ℂ) :=
  elementary_common (Pt.real hx)

theorem elementary_arccos {x : ℝ} (hx : x ∈ elementaryAngles) (hm : -1 ≤ x) (hp : x ≤ 1) :
    Real.arccos x ∈ elementaryAngles := by
  apply (elementary_closed.phase _).mpr
  rw [Real.cos_arccos hm hp,Real.sin_arccos]
  exact ⟨hx,elementary_closed.sqrt
    (elementaryAngles.sub_mem elementaryAngles.one_mem (elementaryAngles.pow_mem hx 2))⟩

theorem pi_mem : Real.pi ∈ elementaryAngles := by
  apply (elementary_closed.phase _).mpr
  simp

theorem both_pi :
    Constructible (Real.pi : ℂ) ∧ OMA.S_mo_506172.Constructible (Real.pi : ℂ) :=
  elementary_real pi_mem

#print axioms elementary_common
#print axioms both_pi
end Spiral
end CommonAnglesBlock

/- ConjugatePolynomial.lean -/
section ConjugatePolynomialBlock

/-! A shifted sextic. Over one embedding of Q(√3) the cubic has three
real roots, while over the other it has just one. -/
namespace Spiral.Conjugates
open Polynomial

set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000

noncomputable def integerPoly : ℤ[X] :=
  X^6 + C 6*X^5 + C 9*X^4 - C 6*X^3 - C 18*X^2 + C 6

noncomputable def poly : ℚ[X] := integerPoly.map (Int.castRingHom ℚ)

theorem monic_int : integerPoly.Monic := by unfold integerPoly; monicity!

theorem degree_int : integerPoly.natDegree = 6 := by unfold integerPoly; compute_degree!

theorem irreducible_int : Irreducible integerPoly := by
  have hP : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr (by norm_num; decide)
  apply irreducible_of_eisenstein_criterion hP _ _ _ _ monic_int.isPrimitive
  · rw [monic_int.leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [degree_eq_natDegree monic_int.ne_zero,degree_int] at hn
    have h6 : n < 6 := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> norm_num [integerPoly,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]
  · rw [degree_eq_natDegree monic_int.ne_zero,degree_int]
    norm_num
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [integerPoly,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C]

theorem irreducible : Irreducible poly :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic_int.isPrimitive).mp irreducible_int

theorem monic : poly.Monic := monic_int.map _

theorem degree : poly.natDegree = 6 := by
  rw [poly,monic_int.natDegree_map,degree_int]

noncomputable def cubic (x : ℝ) := x^3 - 3*x
noncomputable def angle : ℝ := Real.arccos ((1-Real.sqrt 3)/2)/3
noncomputable def small : ℝ := 2 * Real.cos angle

theorem root_eq (x : ℝ) : aeval (x-1) poly = (cubic x - 1)^2 - 3 := by
  norm_num [poly,integerPoly,cubic,map_ofNat]
  ring

theorem sqrt_bounds : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sqrt_nonneg 3]

theorem cos_bounds : -1 < (1 - Real.sqrt 3)/2 ∧ (1 - Real.sqrt 3)/2 < 1 := by
  constructor <;> linarith [sqrt_bounds.1,sqrt_bounds.2]

theorem small_cubic : cubic small = 1 - Real.sqrt 3 := by
  have h := Real.cos_three_mul angle
  rw [show 3 * angle = Real.arccos ((1-Real.sqrt 3)/2) from by unfold angle; ring,
    Real.cos_arccos cos_bounds.1.le cos_bounds.2.le] at h
  unfold cubic small
  linarith only [h]

theorem small_root : aeval (small-1) poly = 0 := by
  rw [root_eq,small_cubic]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem small_pos : 0 < small - 1 := by
  have ht : 0 ≤ angle := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have hlt : angle < Real.pi / 3 :=
    div_lt_div_of_pos_right (Real.arccos_lt_pi.mpr cos_bounds.1) (by norm_num)
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi ht (by linarith [Real.pi_pos]) hlt
  rw [Real.cos_pi_div_three] at h
  unfold small
  linarith only [h]

theorem small_known : small - 1 ∈ elementaryAngles := by
  have hc : (1-Real.sqrt 3)/2 ∈ elementaryAngles :=
    elementaryAngles.div_mem (elementaryAngles.sub_mem elementaryAngles.one_mem
      (elementary_closed.sqrt (by simp))) (by simp)
  have ha : angle ∈ elementaryAngles := elementaryAngles.div_mem
    (elementary_arccos hc cos_bounds.1.le cos_bounds.2.le) (by simp)
  exact elementaryAngles.sub_mem
    (elementaryAngles.mul_mem (by simp) (((elementary_closed.phase _).mp ha).1))
    elementaryAngles.one_mem

theorem large_exists : ∃ y : ℝ, 2 < y ∧ y < 3 ∧ cubic y = 1 + Real.sqrt 3 := by
  have h2 : cubic 2 < 1 + Real.sqrt 3 := by
    unfold cubic
    linarith [sqrt_bounds.1]
  have h3 : 1 + Real.sqrt 3 < cubic 3 := by
    unfold cubic
    linarith [sqrt_bounds.2]
  have hc : Continuous cubic := (continuous_id.pow 3).sub (continuous_const.mul continuous_id)
  obtain ⟨y,⟨hl,hu⟩,he⟩ := intermediate_value_Icc (by norm_num : (2:ℝ) ≤ 3)
    hc.continuousOn (show 1 + Real.sqrt 3 ∈ Set.Icc (cubic 2) (cubic 3) from ⟨h2.le,h3.le⟩)
  refine ⟨y,lt_of_le_of_ne hl ?_,lt_of_le_of_ne hu ?_,he⟩
  · rintro rfl
    exact h2.ne he
  · rintro rfl
    exact h3.ne he.symm

theorem large_root {y : ℝ} (hy : cubic y = 1 + Real.sqrt 3) : aeval (y-1) poly = 0 := by
  rw [root_eq,hy]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

#print axioms irreducible
#print axioms small_known
end Spiral.Conjugates
end ConjugatePolynomialBlock

/- ConjugateField.lean -/
section ConjugateFieldBlock

/-!
An auxiliary algebraic starting field of degree at most twelve.
A sextic generated by any root of poly embeds into elementaryAngles,
so it lacks a real cube root of two. We only use the *smaller*
root to make this embedding. The proposed larger root is not assumed
to be constructible.
-/

namespace Spiral.Conjugates

open Polynomial IntermediateField
open OMA.R_mo_488066_R2 (norm_descent two_mem)

set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000

variable {y t w α : ℝ}

theorem elementary_no_cube (sc : Schanuel) : NoCube elementaryAngles := by
  intro x hx he
  apply joint_no_root sc (spiral_in_joint (elementary_real hx).1)
  exact_mod_cast he

theorem root_degree (hy : aeval y poly = 0) :
    Module.finrank ℚ ℚ⟮y⟯ = 6 := by
  have hi : IsIntegral ℚ y := ⟨poly,monic,hy⟩
  rw [adjoin.finrank hi,← minpoly.eq_of_irreducible_of_monic irreducible hy monic,degree]

theorem root_no_cube (sc : Schanuel) (hy : aeval y poly = 0) : NoCube (ℚ⟮y⟯).toSubfield := by
  have hi : IsIntegral ℚ y := ⟨poly,monic,hy⟩
  let x : elementaryAngles := ⟨small-1,small_known⟩
  have he : aeval x poly = 0 := by
    let f := IsScalarTower.toAlgHom ℚ elementaryAngles ℝ
    apply f.injective
    exact (aeval_algHom_apply f x poly).symm.trans (small_root.trans (map_zero f).symm)
  have hm : x ∈ (minpoly ℚ y).aroots elementaryAngles := by
    rw [← minpoly.eq_of_irreducible_of_monic irreducible hy monic]
    exact mem_aroots.mpr ⟨monic.ne_zero,he⟩
  let e : ℚ⟮y⟯ →ₐ[ℚ] elementaryAngles :=
    (algHomAdjoinIntegralEquiv ℚ hi).symm ⟨x,hm⟩
  intro a ha h
  let b : ℚ⟮y⟯ := ⟨a,ha⟩
  have hb : b^3 = 2 := by
    apply (algebraMap ℚ⟮y⟯ ℝ).injective
    rw [map_pow,map_ofNat]
    exact h
  have hh : (e b)^3 = 2 := by rw [← map_pow,hb,map_ofNat]
  apply elementary_no_cube sc _ (e b).property
  have heq := congrArg (algebraMap elementaryAngles ℝ) hh
  rw [map_pow,map_ofNat] at heq
  exact heq

/-- The norm calculation is used over the sextic subfield of the proposed
auxiliary field. -/
theorem small_extension_no_cube (sc : Schanuel) (hy : aeval y poly = 0)
    (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (hk : Module.finrank ℚ K ≤ 12)
    (hmem : y ∈ K) : NoCube K.toSubfield := by
  let F := (ℚ⟮y⟯).toSubfield
  have hle : F ≤ K.toSubfield :=
    show ℚ⟮y⟯ ≤ K from adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)
  let L := Subfield.extendScalars hle
  have hfin : FiniteDimensional ℚ L := inferInstanceAs (FiniteDimensional ℚ K)
  have hrel : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hd : Module.finrank F L ≤ 2 := by
    have hh : Module.finrank ℚ F * Module.finrank F L ≤ 12 :=
      (Module.finrank_mul_finrank ℚ F L).trans_le (show Module.finrank ℚ L ≤ 12 from hk)
    have h6 : Module.finrank ℚ F = 6 := root_degree hy
    rw [h6] at hh
    omega
  intro a ha he
  have hm : a ^ 3 ∈ F := by rw [he]; exact two_mem _
  exact root_no_cube sc hy a (norm_descent L hd a ha hm) he

noncomputable def auxPoly : ℚ[X] :=
  X^12 - X^9 - C (1/4)*X^3 + C (1/16)

theorem monic_aux : auxPoly.Monic := by unfold auxPoly; monicity!

theorem degree_aux : auxPoly.natDegree = 12 := by unfold auxPoly; compute_degree!

theorem aux_degree (ht : aeval t auxPoly = 0) : Module.finrank ℚ ℚ⟮t⟯ ≤ 12 := by
  have hi : IsIntegral ℚ t := ⟨auxPoly,monic_aux,ht⟩
  rw [adjoin.finrank hi]
  apply natDegree_le_of_degree_le
  have h := minpoly.min ℚ t monic_aux ht
  rwa [degree_eq_natDegree monic_aux.ne_zero,degree_aux] at h

theorem aux_root (h : cubic y = 1 + Real.sqrt 3) (hw : w^2-y*w+1=0) (ht : 2*t^3=w^3) :
    aeval t auxPoly = 0 := by
  have ha : w^3 * cubic y = w^6+1 := by
    have h0 : y*w = w^2+1 := by linarith only [hw]
    rw [show w^3*cubic y = (y*w)^3 - 3*(y*w)*w^2 by unfold cubic; ring,h0]
    ring
  rw [h] at ha
  have hb : w^6 - w^3 + 1 = w^3*Real.sqrt 3 := by linarith only [ha]
  have hc : (w^6-w^3+1)^2 = 3*(w^3)^2 := by
    rw [hb,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),mul_comm]
  rw [show w^6=(w^3)^2 by ring,← ht] at hc
  norm_num [auxPoly]
  linarith only [hc]

theorem aux_good (sc : Schanuel) (h : cubic y = 1 + Real.sqrt 3)
    (hw : w^2-y*w+1=0) (ha : α^3 = 2) (ht : w=α*t) :
    Good (ℚ⟮t⟯).toSubfield (ℚ⟮t⟯).toSubfield := by
  have he : 2*t^3=w^3 := by rw [ht,mul_pow,ha]
  have hroot := aux_root h hw he
  have hint : IsIntegral ℚ t := ⟨auxPoly,monic_aux,hroot⟩
  let K := ℚ⟮t⟯
  have hdim : FiniteDimensional ℚ K := adjoin.finiteDimensional hint
  have hnc : NoCube K.toSubfield := by
    intro a hm hpow
    have eq : a = α := (show Odd 3 by decide).pow_inj.mp (hpow.trans ha.symm)
    subst a
    have hwK : w ∈ K := by rw [ht]; exact K.mul_mem hm (mem_adjoin_simple_self ℚ t)
    have hw0 : w ≠ 0 := by rintro rfl; norm_num at hw
    have hy : y = (w^2+1)/w := (eq_div_iff hw0).mpr (by linarith only [hw])
    have hyK : y ∈ K := by
      rw [hy]
      exact K.div_mem (K.add_mem (K.pow_mem hwK 2) K.one_mem) hwK
    exact small_extension_no_cube sc (large_root h) K (aux_degree hroot)
      (K.sub_mem hyK K.one_mem) α hm ha
  have hd : Algebra.trdeg ℚ K.toSubfield = 0 := by
    have : FiniteDimensional ℚ K.toSubfield := hdim
    exact trdeg_eq_zero_iff.mpr (by infer_instance)
  exact ⟨∅,hnc,Set.finite_empty,linearIndepOn_empty ℚ id,by simp,hd.le.trans (by simp),
    le_rfl,fun _ hr _ _ hx _ => hr hx⟩

#print axioms aux_good
end Spiral.Conjugates
end ConjugateFieldBlock

/- ConjugateDisproof.lean -/
section ConjugateDisproofBlock

/- H1 and H2 below are the propositions of para1lel's proposed MO 506172
   reduction in PR #255102, Git blob 0eea4c9c9ce44ad5a08c63cb6bb0d50359763a62.
   The implication in that proposal is valid independently of either premise.
   Both premises are false under the same Schanuel input. -/

namespace OMA.R_mo_506172_R1
open OMA.S_mo_506172 Polynomial

/-- An irreducible rational polynomial with a positive real root has a
constructible positive real root. -/
def H1 : Prop :=
  ∀ p : ℚ[X], Irreducible p → (∃ x : ℝ, 0 < x ∧ aeval x p = 0) →
    ∃ y : ℝ, 0 < y ∧ aeval y p = 0 ∧ Constructible (y : ℂ)

/-- Constructibility transfers between positive real conjugates. -/
def H2 : Prop :=
  ∀ (p : ℚ[X]) (x y : ℝ), Irreducible p → 0 < x → 0 < y →
    aeval x p = 0 → aeval y p = 0 → Constructible (x : ℂ) → Constructible (y : ℂ)

end OMA.R_mo_506172_R1

namespace Spiral.Conjugates
open Polynomial IntermediateField
open OMA.R_mo_506172_R1 (H1 H2)

set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 180000

theorem real_cube : ∃ α : ℝ, 0 < α ∧ α^3=2 := by
  refine ⟨(2:ℝ)^((↑(3:ℕ):ℝ)⁻¹),by positivity,?_⟩
  exact Real.rpow_inv_natCast_pow (by norm_num) (by decide)

theorem large_impossible (sc : Schanuel) {y : ℝ} (hy : 2 < y)
    (he : cubic y = 1 + Real.sqrt 3) : ((y-1 : ℝ) : ℂ) ∉ joint := by
  obtain ⟨α,ha,hα⟩ := real_cube
  let w := (y+Real.sqrt (y^2-4))/2
  let t := w / α
  have hw : w^2-y*w+1=0 := by
    have hq : 0 ≤ y^2 - 4 := by nlinarith only [hy]
    unfold w
    linarith only [Real.sq_sqrt hq]
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hw
    norm_num at hw
  have ht : w = α*t := (mul_div_cancel₀ w ha.ne').symm
  have ht0 : t ≠ 0 := div_ne_zero hw0 ha.ne'
  have g := aux_good sc he hw hα ht
  intro hz
  obtain ⟨L,p,gL,hL⟩ := mem_ambientOver.mp (joint_subset_over sc _ hz) _ g
  have hyL : y ∈ L := by
    have h1 : y-1 ∈ L := hL.1
    simpa using L.add_mem h1 L.one_mem
  obtain ⟨M,q,hwM⟩ := quadratic L.one_mem (L.neg_mem hyL) L.one_mem (t := w) one_ne_zero
    (by linarith only [hw])
  have htM : t ∈ M := q.le (p (mem_adjoin_simple_self ℚ t))
  have haM : α ∈ M := by
    rw [show α = w/t from (eq_div_iff ht0).mpr ht.symm]
    exact M.div_mem hwM htM
  obtain ⟨s,hf⟩ := gL
  exact (q.none hf).cubic α haM hα

/-- A common irreducible sextic with two positive real roots of distinct
construction status for both instruments, even jointly. -/
theorem witness (sc : Schanuel) :
    ∃ x y : ℝ, Irreducible poly ∧ 0 < x ∧ 0 < y ∧
      aeval x poly = 0 ∧ aeval y poly = 0 ∧
      OMA.S_mo_116925.Constructible (x : ℂ) ∧ OMA.S_mo_506172.Constructible (x : ℂ) ∧
      (y : ℂ) ∉ joint := by
  obtain ⟨y,hy,_,h⟩ := large_exists
  exact ⟨small-1,y-1,irreducible,small_pos,by linarith,small_root,large_root h,
    (elementary_real small_known).1,(elementary_real small_known).2,large_impossible sc hy h⟩

theorem refute_H2 (sc : Schanuel) : ¬ H2 := by
  intro h
  obtain ⟨x,y,hp,hx,hy,h₁,h₂,_,hxw,hny⟩ := witness sc
  exact hny (winder_in_joint (h poly x y hp hx hy h₁ h₂ hxw))

theorem refute_H1 (sc : Schanuel) : ¬ H1 := by
  intro h
  obtain ⟨a,ha,he⟩ := real_cube
  let p : ℚ[X] := X^3-C 2
  have hm : p.Monic := monic_X_pow_sub_C _ (by decide)
  have hp : aeval a p = 0 := by norm_num [p,he]
  have hi : IsIntegral ℚ a := ⟨p,hm,hp⟩
  obtain ⟨y,_,hy,hyw⟩ := h (minpoly ℚ a) (minpoly.irreducible hi)
    ⟨a,ha,minpoly.aeval ℚ a⟩
  obtain ⟨q,hq⟩ := minpoly.dvd ℚ a hp
  have hy' : aeval y p = 0 := by rw [hq,map_mul,hy,zero_mul]
  have hy3 : y^3=2 := by simpa [p,sub_eq_zero] using hy'
  exact joint_no_root sc (winder_in_joint hyw) (by exact_mod_cast hy3)

#print axioms refute_H1
#print axioms refute_H2
end Spiral.Conjugates
end ConjugateDisproofBlock

/- AlgebraicClassification.lean -/
section AlgebraicClassificationBlock

/-!
Exact classification of the algebraic numbers in each of the two OMA
constructions, in the elementary angle field, and even in the common
enlargement allowing all affine rotations and arbitrary mutual incidences.
-/
namespace Spiral
open Complex (normSq)
open IntermediateField
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

variable {z : ℂ} {t : ℝ} {D : FieldR}

/-- The least real field closed under nonnegative square roots and arbitrary
integer subdivisions of angles. All choices of the subdivided angle are allowed. -/
noncomputable def polygonal : FieldR := sInf {D | RootClosed D}

theorem polygonal_closed : RootClosed polygonal where
  sqrt := by
    intro t h
    apply Subfield.mem_sInf.mpr
    intro F hf
    exact (show RootClosed F from hf).sqrt (Subfield.mem_sInf.mp h F hf)
  phase := by
    intro v n hn hv hp
    have h (F : FieldR) (hf : RootClosed F) : Pt F v :=
      hf.phase hn hv (hp.up (show polygonal ≤ F from sInf_le hf))
    exact ⟨Subfield.mem_sInf.mpr (fun F hf => (h F hf).1),
      Subfield.mem_sInf.mpr (fun F hf => (h F hf).2)⟩

theorem AngleClosed.root (h : AngleClosed D) : RootClosed D where
  sqrt := fun hx => h.sqrt hx
  phase := by
    intro v n hn hv hp
    have hr : ‖v‖ = 1 := by
      rw [Complex.normSq_eq_norm_sq] at hv
      nlinarith [norm_nonneg v]
    have he : unit v.arg = v := by
      simpa only [hr,Complex.ofReal_one,one_mul,unit] using Complex.norm_mul_exp_arg_mul_I v
    have hp' : Pt D (unit (n*v.arg)) := by rw [phase_pow,he]; exact hp
    have harg : (n : ℝ) * v.arg ∈ D := (h.phase _).mpr (unit_iff.mp hp')
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have ha : v.arg ∈ D := by
      simpa only [mul_div_cancel_left₀ _ hne] using
        D.div_mem harg (show (n : ℝ) ∈ D by simp)
    exact he ▸ unit_iff.mpr ((h.phase v.arg).mp ha)

theorem polygonal_le : polygonal ≤ elementaryAngles := sInf_le elementary_closed.root

theorem algebraic_root_closed : RootClosed (algebraicClosure ℚ ℝ).toSubfield where
  sqrt := by
    intro x hx
    by_cases hp : 0 ≤ x
    · apply mem_algebraicClosure_iff.mpr
      apply IsAlgebraic.of_pow (n := 2) (by decide)
      rw [Real.sq_sqrt hp]
      exact mem_algebraicClosure_iff.mp hx
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hp)]
      exact (algebraicClosure ℚ ℝ).zero_mem
  phase := by
    intro v n hn _ hp
    have h : IsAlgebraic ℚ v := IsAlgebraic.of_pow hn (algebraic_parts.mpr
      ⟨mem_algebraicClosure_iff.mp hp.1,mem_algebraicClosure_iff.mp hp.2⟩)
    exact ⟨mem_algebraicClosure_iff.mpr (algebraic_parts.mp h).1,
      mem_algebraicClosure_iff.mpr (algebraic_parts.mp h).2⟩

theorem polygonal_alg (h : Pt polygonal z) : IsAlgebraic ℚ z := by
  have p := h.up (show polygonal ≤ (algebraicClosure ℚ ℝ).toSubfield from
    sInf_le algebraic_root_closed)
  exact algebraic_parts.mpr ⟨mem_algebraicClosure_iff.mp p.1,mem_algebraicClosure_iff.mp p.2⟩

theorem polygonal_both (h : Pt polygonal z) :
    OMA.S_mo_116925.Constructible z ∧ OMA.S_mo_506172.Constructible z :=
  elementary_common (h.up polygonal_le)

/-- A single membership criterion for algebraic numbers, with identical
answers for the two different instruments. -/
theorem classify_joint (sc : Schanuel) : z ∈ joint ∧ IsAlgebraic ℚ z ↔ Pt polygonal z :=
  ⟨fun h => joint_regular sc polygonal_closed h.1 h.2,
    fun h => ⟨spiral_in_joint (polygonal_both h).1,polygonal_alg h⟩⟩

theorem classify_spiral (sc : Schanuel) :
    OMA.S_mo_116925.Constructible z ∧ IsAlgebraic ℚ z ↔ Pt polygonal z :=
  ⟨fun h => (classify_joint sc).mp ⟨spiral_in_joint h.1,h.2⟩,
    fun h => ⟨(polygonal_both h).1,polygonal_alg h⟩⟩

theorem classify_winder (sc : Schanuel) :
    OMA.S_mo_506172.Constructible z ∧ IsAlgebraic ℚ z ↔ Pt polygonal z :=
  ⟨fun h => (classify_joint sc).mp ⟨winder_in_joint h.1,h.2⟩,
    fun h => ⟨(polygonal_both h).2,polygonal_alg h⟩⟩

theorem classify_elementary (sc : Schanuel) :
    Pt elementaryAngles z ∧ IsAlgebraic ℚ z ↔ Pt polygonal z :=
  ⟨fun h => (classify_spiral sc).mp ⟨(elementary_common h.1).1,h.2⟩,
    fun h => ⟨h.up polygonal_le,polygonal_alg h⟩⟩

theorem same_algebraic (sc : Schanuel) (h : IsAlgebraic ℚ z) :
    OMA.S_mo_116925.Constructible z ↔ OMA.S_mo_506172.Constructible z := by
  simpa only [h,and_true] using (classify_spiral (z := z) sc).trans (classify_winder sc).symm

#print axioms polygonal_both
#print axioms classify_joint
#print axioms classify_spiral
#print axioms classify_winder
#print axioms same_algebraic
end Spiral
end AlgebraicClassificationBlock

/- ElementaryFinite.lean -/
section ElementaryFiniteBlock

/-!
A finite part of the elementary angle field can be put into a construction
field lying entirely inside it. Starting the trace argument over that field
gives a relative closure statement for the full joint construction.
-/
namespace Spiral
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 200000
variable {K L : FieldR} {s : Set ℝ} {t x y : ℝ} {z : ℂ}

namespace Elementary
/-- A field for a finite stage of an elementary construction. -/
def Stage (K : FieldR) : Prop := Good K ∧ K ≤ elementaryAngles

theorem restrict_stage (h : Frame K s) (hs : s ⊆ elementaryAngles) :
    Stage (K ⊓ elementaryAngles) := by
  refine ⟨⟨s,fun u hu => h.cubic u hu.1,h.fin,h.ind,?_,
    (trdeg_bound (inf_le_left : K ⊓ elementaryAngles ≤ K)).trans h.bound,
    bot_le,?_⟩,inf_le_right⟩
  · intro u hu
    obtain ⟨hc,hi⟩ := (elementary_closed.phase _).mp (hs hu)
    exact ⟨⟨(h.mem u hu).1,hs hu⟩,⟨(h.mem u hu).2,cot_mem hc hi⟩⟩
  · intro R hR hr u hu ha
    exact h.regular R hR hr u hu.1 ha

theorem subset (h : Frame K s) (hle : K ≤ elementaryAngles) : s ⊆ elementaryAngles :=
  fun t ht => hle (h.mem t ht).1

/-- The field of numbers which can be added to every stage within the given bound. -/
def Reach (t : ℝ) : Prop := ∀ K, Stage K → ∃ L, K ≤ L ∧ Stage L ∧ t ∈ L

theorem pair (hx : Reach x) (hy : Reach y) (g : Stage K) :
    ∃ L, K ≤ L ∧ Stage L ∧ x ∈ L ∧ y ∈ L := by
  obtain ⟨A,p,hA,ha⟩ := hx K g
  obtain ⟨L,q,hL,hb⟩ := hy A hA
  exact ⟨L,p.trans q,hL,q ha,hb⟩

theorem binary (hx : Reach x) (hy : Reach y) (f : ∀ K : FieldR, x ∈ K → y ∈ K → t ∈ K) :
    Reach t := by
  intro K g
  obtain ⟨L,p,hL,ha,hb⟩ := pair hx hy g
  exact ⟨L,p,hL,f L ha hb⟩

theorem unary (hx : Reach x) (f : ∀ K : FieldR, x ∈ K → t ∈ K) : Reach t := by
  intro K g
  obtain ⟨L,p,hL,ha⟩ := hx K g
  exact ⟨L,p,hL,f L ha⟩

noncomputable def reachable : FieldR where
  carrier := {x | Reach x}
  zero_mem' := fun K g => ⟨K,le_rfl,g,K.zero_mem⟩
  one_mem' := fun K g => ⟨K,le_rfl,g,K.one_mem⟩
  add_mem' := fun hx hy => binary hx hy (fun K => K.add_mem)
  mul_mem' := fun hx hy => binary hx hy (fun K => K.mul_mem)
  neg_mem' := fun hx => unary hx (fun K => K.neg_mem)
  inv_mem' := fun _ hx => unary hx (fun K => K.inv_mem)

theorem sqrt (hx : Reach x) : Reach (Real.sqrt x) := by
  intro K g
  obtain ⟨A,p,⟨⟨s,h⟩,hle⟩,ha⟩ := hx K g
  have he : Real.sqrt x ^ 2 ∈ A := by
    by_cases hp : 0 ≤ x
    · rwa [Real.sq_sqrt hp]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hp),zero_pow (by decide : 2 ≠ 0)]
      exact A.zero_mem
  obtain ⟨L,q,hl⟩ := from_square he
  exact ⟨L ⊓ elementaryAngles,p.trans (le_inf q.le hle),
    restrict_stage (q.none h) (subset h hle),hl,elementary_closed.sqrt (hle ha)⟩

theorem phase (sc : Schanuel) (ht : t ∈ K) (g : Stage K) :
    ∃ L, K ≤ L ∧ Stage L ∧ Real.cos t ∈ L ∧ Real.sin t ∈ L := by
  obtain ⟨⟨s,h⟩,hle⟩ := g
  obtain ⟨hc,hs⟩ := (elementary_closed.phase t).mp (hle ht)
  by_cases hi : t ∈ Submodule.span ℚ s
  · obtain ⟨L,p,_,hcos,hsin⟩ := dependent_angle h hi
    exact ⟨L ⊓ elementaryAngles, le_inf p.le hle, restrict_stage (p.none h) (subset h hle),
      ⟨hcos,hc⟩,hsin,hs⟩
  · obtain ⟨A,p,hcos⟩ := parameter K (Real.cos t)
    obtain ⟨L,q,hsin⟩ := from_cos hcos
    have r := p.then_alg q
    have f := r.one sc h hi (r.le ht) (cot_mem (q.le hcos) hsin)
    exact ⟨L ⊓ elementaryAngles,le_inf r.le hle,
      restrict_stage f (Set.insert_subset (hle ht) (subset h hle)),⟨q.le hcos,hc⟩,hsin,hs⟩

theorem angle (sc : Schanuel) (hc : Real.cos t ∈ K) (hi : Real.sin t ∈ K)
    (g : Stage K) : ∃ L, K ≤ L ∧ Stage L ∧ t ∈ L := by
  obtain ⟨⟨s,h⟩,hle⟩ := g
  have ht := (elementary_closed.phase t).mpr ⟨hle hc,hle hi⟩
  by_cases ho : t ∈ Submodule.span ℚ s
  · exact ⟨K,le_rfl,⟨⟨s,h⟩,hle⟩,span_mem (fun u hu => (h.mem u hu).1) ho⟩
  · obtain ⟨L,p,hL⟩ := parameter K t
    have f := p.one sc h ho hL (p.le (cot_mem hc hi))
    exact ⟨L ⊓ elementaryAngles,le_inf p.le hle,
      restrict_stage f (Set.insert_subset ht (subset h hle)),hL,ht⟩

theorem closed (sc : Schanuel) : AngleClosed reachable where
  sqrt hx := sqrt hx
  phase t := by
    constructor
    · intro ht
      have step (K) (g : Stage K) :
          ∃ L, K ≤ L ∧ Stage L ∧ Real.cos t ∈ L ∧ Real.sin t ∈ L := by
        obtain ⟨A,p,ga,ha⟩ := (show Reach t from ht) K g
        obtain ⟨L,q,gl,hc,hs⟩ := phase sc ha ga
        exact ⟨L,p.trans q,gl,hc,hs⟩
      constructor
      · intro K g
        obtain ⟨L,p,gl,hc,_⟩ := step K g
        exact ⟨L,p,gl,hc⟩
      · intro K g
        obtain ⟨L,p,gl,_,hs⟩ := step K g
        exact ⟨L,p,gl,hs⟩
    · rintro ⟨hc,hs⟩ K g
      obtain ⟨A,p,ga,ha,hb⟩ := pair (x := Real.cos t) (y := Real.sin t) hc hs g
      obtain ⟨L,q,gl,h⟩ := angle sc ha hb ga
      exact ⟨L,p.trans q,gl,h⟩

theorem point (sc : Schanuel) (hz : Pt elementaryAngles z) (g : Stage K) :
    ∃ L, K ≤ L ∧ Stage L ∧ Pt L z := by
  have h : elementaryAngles ≤ reachable := sInf_le (closed sc)
  exact pair (x := z.re) (y := z.im) (h hz.1) (h hz.2) g

theorem finite (sc : Schanuel) {u : Set ℂ} (hu : u.Finite)
    (ha : ∀ z ∈ u, Pt elementaryAngles z) : ∃ K, Stage K ∧ ∀ z ∈ u, Pt K z := by
  induction u, hu using Set.Finite.induction_on with
  | empty => exact ⟨⊥,⟨base,bot_le⟩,by simp⟩
  | @insert z u _ _ ih =>
    obtain ⟨K,g,h⟩ := ih (fun x hx => ha x (Set.mem_insert_of_mem z hx))
    obtain ⟨L,p,gl,hz⟩ := point sc (ha z (Set.mem_insert ..)) g
    refine ⟨L,gl,?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact hz
    · exact (h x hx).up p
theorem support (sc : Schanuel) (ha : IsAlgebraic (complexField elementaryAngles) z) :
    ∃ K, Stage K ∧ IsAlgebraic K z := by
  obtain ⟨u,hu,hs⟩ := coefficient_support ha
  obtain ⟨K,g,hK⟩ := finite sc u.finite_toSet (fun w hw => hu w hw)
  exact ⟨K,g,mem_algebraicClosure_iff.mp (hs K (fun w hw => hK w hw))⟩

end Elementary

/-- The elementary angle field is relatively algebraically closed in the
field allowing every one of the affine rotation tools. -/
theorem elementary_relative (sc : Schanuel) (hz : z ∈ joint)
    (ha : IsAlgebraic (complexField elementaryAngles) z) : Pt elementaryAngles z := by
  obtain ⟨K,⟨g,hle⟩,h⟩ := Elementary.support sc ha
  exact joint_relative sc g elementary_closed.root hle hz h

theorem elementary_cut (sc : Schanuel) :
    joint ⊓ (algebraicClosure (complexField elementaryAngles) ℂ).toSubfield =
    complexField elementaryAngles := by
  apply le_antisymm
  · intro z hz
    exact elementary_relative sc hz.1 (mem_algebraicClosure_iff.mp hz.2)
  · intro z hz
    exact ⟨spiral_in_joint (elementary_common hz).1,
      (algebraicClosure (complexField elementaryAngles) ℂ).algebraMap_mem ⟨z,hz⟩⟩

#print axioms elementary_cut

end Spiral
end ElementaryFiniteBlock

/- ConjugationSeries.lean -/
section ConjugationSeriesBlock

/-!
Descending subgroups associated to an element c, used below with c equal
to complex conjugation. Each step removes the abelian quotients killing c.
-/
namespace Spiral.Series
open Subgroup
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000

variable {G G' : Type} [Group G] [Group G'] {c : G} {m n : ℕ}

def step (c : G) (H : Subgroup G) : Subgroup G := zpowers c ⊔ ⁅H,H⁆

def level (c : G) : ℕ → Subgroup G
  | 0 => ⊤
  | n+1 => step c (level c n)

theorem contains (c : G) (n : ℕ) : c ∈ level c n := by
  cases n with
  | zero => exact mem_top _
  | succ n => exact (le_sup_left : zpowers c ≤ step c (level c n)) (mem_zpowers c)

theorem down (c : G) (n : ℕ) : level c (n+1) ≤ level c n :=
  sup_le (zpowers_le.mpr (contains c n)) (commutator_le_self _)

theorem mono (h : m ≤ n) : level c n ≤ level c m :=
  antitone_nat_of_succ_le (down c) h

theorem derived (c : G) (n : ℕ) : ⁅level c n,level c n⁆ ≤ level c (n+1) :=
  le_sup_right

theorem project (f : G →* G') (hf : Function.Surjective f) (c : G) (n : ℕ) :
    (level c n).map f = level (f c) n := by
  induction n with
  | zero =>
    rw [level,level,eq_top_iff]
    intro x _
    obtain ⟨g,rfl⟩ := hf x
    exact ⟨g,mem_top _,rfl⟩
  | succ n ih =>
    rw [level,level,step,step,Subgroup.map_sup,MonoidHom.map_zpowers,Subgroup.map_commutator,ih]

theorem constant_after (h : level c (n+1) = level c n) (hm : n ≤ m) :
    level c m = level c n := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [level,ih]; exact h

theorem bound [Finite G] (c : G) (n : ℕ) : level c (Nat.card G) ≤ level c n := by
  by_cases h : ∃ k < Nat.card G, level c (k+1) = level c k
  · obtain ⟨k,hk,he⟩ := h
    rw [constant_after he hk.le]
    rcases le_total n k with hn | hn
    · exact mono hn
    · exact (constant_after he hn).ge
  · push Not at h
    have hu (k : ℕ) (hk : k ≤ Nat.card G) :
        Nat.card (level c k) + k ≤ Nat.card G := by
      induction k with
      | zero =>
        rw [level,add_zero]
        exact Subgroup.card_le_card_group _
      | succ k ih =>
        have hlt : Nat.card (level c (k+1)) < Nat.card (level c k) :=
          (Set.toFinite (level c k : Set G)).card_lt_card
            (show level c (k+1) < level c k from lt_of_le_of_ne (down c k) (h k hk))
        specialize ih (Nat.le_of_succ_le hk)
        omega
    have h1 := hu (Nat.card G) le_rfl
    have h2 : 0 < Nat.card (level c (Nat.card G)) := Nat.card_pos
    omega

/-- A finite subgroup containing c whose complex characters are determined
by c belongs to every level of the descending series. -/
theorem stable {H : Subgroup G} [Finite H] (hc : c ∈ H)
    (hχ : ∀ χ : H →* ℂˣ, χ ⟨c,hc⟩ = 1 → ∀ g, χ g = 1) :
    H ≤ step c H := by
  let a : H := ⟨c,hc⟩
  let q : H →* Abelianization H := Abelianization.of
  let S := zpowers (q a)
  let π := (QuotientGroup.mk' S).comp q
  have : Finite (Abelianization H) := inferInstanceAs (Finite (H ⧸ _root_.commutator H))
  have hπ (b : H) : π b = 1 := by
    by_contra hne
    obtain ⟨φ,hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ hne
    have h1 : π a = 1 := QuotientGroup.eq_one_iff _ |>.mpr (mem_zpowers (q a))
    exact hφ (hχ (φ.comp π) (by change φ (π a) = 1; rw [h1,map_one]) b)
  intro g hg
  let b : H := ⟨g,hg⟩
  have hb : q b ∈ S := (QuotientGroup.eq_one_iff _).mp (hπ b)
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hb
  have he : b * (a^k)⁻¹ ∈ _root_.commutator H := by
    rw [← Abelianization.ker_of,MonoidHom.mem_ker]
    change q (b * (a^k)⁻¹) = 1
    rw [map_mul,map_inv,map_zpow,hk,mul_inv_cancel]
  have hd : g * (c^k)⁻¹ ∈ ⁅H,H⁆ := by
    rw [← H.map_subtype_commutator]
    exact ⟨_,he,rfl⟩
  have hd' : g * (c^k)⁻¹ ∈ step c H := (le_sup_right : ⁅H,H⁆ ≤ step c H) hd
  have hk' : c ^ k ∈ step c H :=
    (le_sup_left : zpowers c ≤ step c H) (mem_zpowers_iff.mpr ⟨k,rfl⟩)
  simpa using (step c H).mul_mem hd' hk'

theorem le_level {H : Subgroup G} (h : H ≤ step c H) (n : ℕ) : H ≤ level c n := by
  induction n with
  | zero => exact le_top
  | succ n ih => exact h.trans (sup_le_sup le_rfl (commutator_mono ih ih))

end Spiral.Series
end ConjugationSeriesBlock

/- ComplexAutos.lean -/
section ComplexAutosBlock

/-! Extending field automorphisms, and the fixed algebraic elements. -/
namespace Spiral.Automorphisms
open IntermediateField
set_option synthInstance.maxHeartbeats 210000
set_option maxHeartbeats 900000
abbrev Aut := Gal(ℂ/ℚ)

/-- Extend an automorphism of any subfield by keeping a transcendence basis
fixed and extending the induced isomorphism of polynomial rings. -/
theorem extend (K : Subfield ℂ) (e : K ≃+* K) :
    ∃ σ : Aut, ∀ x : K, σ (x : ℂ) = (e x : ℂ) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℂ
  let v : s → ℂ := (↑)
  let R := Algebra.adjoin K (Set.range v)
  have : IsAlgClosure R ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let j : MvPolynomial s K ≃ₐ[K] R := hs.1.aevalEquiv
  let f : R ≃+* R :=
    j.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s e).trans j.toRingEquiv)
  have hf (x : K) : f (algebraMap K R x) = algebraMap K R (e x) := by
    change j (MvPolynomial.mapEquiv s e (j.symm (algebraMap K R x))) = _
    rw [j.symm.commutes,MvPolynomial.mapEquiv_apply,MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C,← MvPolynomial.algebraMap_eq,j.commutes]
    rfl
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ f
  refine ⟨σ.toRatAlgEquiv,fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ f (algebraMap K R x)
  rw [hf] at h
  exact h

noncomputable def restrict (N : IntermediateField ℚ ℂ) [Normal ℚ N] : Aut →* Gal(N/ℚ) :=
  AlgEquiv.restrictNormalHom N

theorem restrict_apply (N : IntermediateField ℚ ℂ) [Normal ℚ N] (σ : Aut) (x : N) :
    (restrict N σ x : ℂ) = σ (x : ℂ) := AlgEquiv.restrictNormal_commutes σ N x

theorem surjective (N : IntermediateField ℚ ℂ) [Normal ℚ N] :
    Function.Surjective (restrict N) := by
  intro τ
  obtain ⟨σ,hσ⟩ := extend N.toSubfield τ.toRingEquiv
  refine ⟨σ,?_⟩
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact (restrict_apply N σ x).trans (hσ x)

def Fixes (K : Subfield ℂ) (σ : Aut) : Prop := ∀ z ∈ K, σ z = z

theorem descend (K : Subfield ℂ) {z : ℂ} (h : IsAlgebraic ℚ z)
    (hf : ∀ σ, Fixes K σ → σ z = z) : z ∈ K := by
  let A := algebraicClosure K ℂ
  let a : A := ⟨z,mem_algebraicClosure_iff.mpr (h.tower_top K)⟩
  have ha : a ∈ Set.range (algebraMap K A) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr
    intro τ
    obtain ⟨σ,hσ⟩ := extend A.toSubfield τ.toRingEquiv
    have hK : Fixes K σ := by
      intro x hx
      let b : K := ⟨x,hx⟩
      have he : σ x = (τ (algebraMap K A b) : ℂ) := hσ (algebraMap K A b)
      rw [τ.commutes] at he
      exact he
    apply Subtype.ext
    exact (hσ a).symm.trans (hf σ hK)
  obtain ⟨x,hx⟩ := ha
  have he : (x : ℂ) = z := congrArg (fun y : A => (y : ℂ)) hx
  exact he ▸ x.property

end Spiral.Automorphisms
end ComplexAutosBlock

/- RootActions.lean -/
section RootActionsBlock

/-!
The marked derived series of the full group of field automorphisms of ℂ.
No continuity is assumed. Its first commutator fixes all roots of unity.
-/
namespace Spiral.Automorphisms
open Subgroup
open Complex (I normSq)
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 170000

noncomputable def cc : Aut := Complex.conjAe.restrictScalars ℚ
theorem cc_apply (z : ℂ) : cc z = starRingEnd ℂ z := rfl
theorem cc_real (x : ℝ) : cc x = (x : ℂ) := Complex.conj_ofReal x
theorem cc_cc (z : ℂ) : cc (cc z) = z := Complex.conj_conj z
theorem cc_I : cc I = -I := Complex.conj_I
theorem cc_mul : cc * cc = 1 := AlgEquiv.ext cc_cc

variable {σ τ : Aut} {z v : ℂ} {x y : ℝ} {m n : ℕ} {H : Subgroup Aut}

def stabilizes (z : ℂ) : Subgroup Aut where
  carrier := {σ | σ z = z}
  one_mem' := rfl
  mul_mem' := by
    intro σ τ hσ hτ
    change σ (τ z) = z
    rw [show τ z = z from hτ]
    exact hσ
  inv_mem' := by
    intro σ hσ
    change σ.symm z = z
    exact σ.symm_apply_eq.mpr (show σ z = z from hσ).symm

theorem commutator_fix (h : ∀ σ ∈ H, ∀ τ ∈ H, σ (τ z) = τ (σ z)) :
    ⁅H,H⁆ ≤ stabilizes z := by
  apply commutator_le.mpr
  intro σ hσ τ hτ
  rw [commutatorElement_def]
  change σ (τ (σ⁻¹ (τ⁻¹ z))) = z
  rw [h _ (H.inv_mem hσ) _ (H.inv_mem hτ)]
  exact (congrArg σ (τ.apply_symm_apply (σ.symm z))).trans (σ.apply_symm_apply z)

theorem torsion_norm (h : IsOfFinOrder z) : ‖z‖ = 1 := by
  obtain ⟨_,hn,hz⟩ := h.exists_pow_eq_one
  exact Complex.norm_eq_one_of_pow_eq_one hz hn.ne'

theorem torsion_I : IsOfFinOrder I :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨4,by decide,Complex.I_pow_four⟩

theorem torsion_conj (h : IsOfFinOrder z) : cc z = z⁻¹ :=
  (Complex.inv_eq_conj (torsion_norm h)).symm

theorem torsion_power (h : IsOfFinOrder z) (σ : Aut) : ∃ k : ℕ, σ z = z^k := by
  have : NeZero (orderOf z) := ⟨h.orderOf_pos.ne'⟩
  obtain ⟨k,_,hk⟩ := (IsPrimitiveRoot.orderOf z).eq_pow_of_pow_eq_one (ξ := σ z)
    (by rw [← map_pow,pow_orderOf_eq_one,map_one])
  exact ⟨k,hk.symm⟩

theorem torsion_fix (H : Subgroup Aut) (hz : IsOfFinOrder z) : ⁅H,H⁆ ≤ stabilizes z := by
  apply commutator_fix
  intro σ _ τ _
  obtain ⟨m,hm⟩ := torsion_power hz σ
  obtain ⟨n,hn⟩ := torsion_power hz τ
  rw [hn,hm,map_pow,map_pow,hm,hn,← pow_mul,← pow_mul,Nat.mul_comm]

def Positive (σ : Aut) : Prop := ∀ z : ℂ, IsOfFinOrder z → σ z = z
def Negative (σ : Aut) : Prop := ∀ z : ℂ, IsOfFinOrder z → σ z = z⁻¹

/-- The same choice of sign works on every finite order element. -/
def signs : Subgroup Aut where
  carrier := {σ | Positive σ ∨ Negative σ}
  one_mem' := Or.inl (fun _ _ => rfl)
  mul_mem' := by
    intro σ τ hσ hτ
    rcases hσ with hσ|hσ <;> rcases hτ with hτ|hτ
    · exact Or.inl (fun z hz => by rw [AlgEquiv.mul_apply,hτ z hz,hσ z hz])
    · exact Or.inr (fun z hz => by rw [AlgEquiv.mul_apply,hτ z hz,map_inv₀,hσ z hz])
    · exact Or.inr (fun z hz => by rw [AlgEquiv.mul_apply,hτ z hz,hσ z hz])
    · exact Or.inl (fun z hz => by rw [AlgEquiv.mul_apply,hτ z hz,map_inv₀,hσ z hz,inv_inv])
  inv_mem' := by
    intro σ hσ
    rcases hσ with hσ|hσ
    · exact Or.inl (fun z hz => σ.symm_apply_eq.mpr (hσ z hz).symm)
    · exact Or.inr (fun z hz => σ.symm_apply_eq.mpr (by rw [map_inv₀,hσ z hz,inv_inv]))

theorem has_sign (hσ : σ ∈ Series.level cc (n+1)) : Positive σ ∨ Negative σ := by
  have hs : Series.level cc (n+1) ≤ signs := by
    refine sup_le (zpowers_le.mpr (Or.inr (fun _ => torsion_conj))) ?_
    exact fun _ h => Or.inl (fun _ hz => torsion_fix _ hz h)
  exact hs hσ

/-- Rewrite a phase using real coordinates fixed by σ. -/
theorem parts (h₁ : σ (z.re : ℂ) = z.re) (h₂ : σ (z.im : ℂ) = z.im) :
    σ z = (z.re : ℂ) + (z.im : ℂ)*σ I := by
  calc σ z = σ ((z.re : ℂ) + (z.im : ℂ)*I) := congrArg σ (Complex.re_add_im z).symm
       _ = _ := by rw [map_add,map_mul,h₁,h₂]

theorem parts_pos (h₁ : σ (z.re : ℂ) = z.re) (h₂ : σ (z.im : ℂ) = z.im) (h : σ I = I) :
    σ z = z := by rw [parts h₁ h₂,h,Complex.re_add_im]

theorem parts_neg (h₁ : σ (z.re : ℂ) = z.re) (h₂ : σ (z.im : ℂ) = z.im) (h : σ I = -I) :
    σ z = cc z := by
  rw [parts h₁ h₂,parts (cc_real z.re) (cc_real z.im),h,cc_I]

theorem ratio_torsion {u w : ℂ} (h : u^m = w^m) (hm : 0 < m) (hw : w ≠ 0) :
    ∃ r : ℂ, IsOfFinOrder r ∧ u = r*w := by
  refine ⟨u/w,isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,?_⟩,(div_mul_cancel₀ u hw).symm⟩
  rw [div_pow,h,div_self (pow_ne_zero m hw)]

theorem phase_action (hσ : σ ∈ Series.level cc (n+1)) (hv : ‖v‖ = 1) (hm : 0 < m)
    (hr : σ (((v^m).re) : ℂ) = (v^m).re) (hi : σ (((v^m).im) : ℂ) = (v^m).im) :
    ∃ r, IsOfFinOrder r ∧
      ((Positive σ ∧ σ v = r*v) ∨ (Negative σ ∧ σ v = r*v⁻¹)) := by
  have hn : v ≠ 0 := fun he => by simp [he] at hv
  rcases has_sign hσ with h|h
  · have he : (σ v)^m = v^m := by rw [← map_pow,parts_pos hr hi (h I torsion_I)]
    obtain ⟨r,ht,he'⟩ := ratio_torsion he hm hn
    exact ⟨r,ht,Or.inl ⟨h,he'⟩⟩
  · have hI : σ I = -I := (h I torsion_I).trans ((torsion_conj torsion_I).symm.trans cc_I)
    have he : (σ v)^m = (v⁻¹)^m := by
      rw [← map_pow,parts_neg hr hi hI,map_pow,show cc v = v⁻¹ from (Complex.inv_eq_conj hv).symm]
    obtain ⟨r,ht,he'⟩ := ratio_torsion he hm (inv_ne_zero hn)
    exact ⟨r,ht,Or.inr ⟨h,he'⟩⟩

theorem commute_phase (hv : ‖v‖ = 1) (hm : 0 < m)
    (hr : Series.level cc n ≤ stabilizes ((v^m).re : ℂ))
    (hi : Series.level cc n ≤ stabilizes ((v^m).im : ℂ)) :
    ⁅Series.level cc (n+1),Series.level cc (n+1)⁆ ≤ stabilizes v := by
  apply commutator_fix
  intro σ hσ τ hτ
  have hp := Series.down cc n
  obtain ⟨r,hrt,hp₁⟩ := phase_action hσ hv hm (hr (hp hσ)) (hi (hp hσ))
  obtain ⟨s,hst,hp₂⟩ := phase_action hτ hv hm (hr (hp hτ)) (hi (hp hτ))
  rcases hp₁ with ⟨p,e⟩|⟨p,e⟩ <;> rcases hp₂ with ⟨q,f⟩|⟨q,f⟩ <;>
    simp only [e,f,map_mul,map_inv₀,p s hst,q r hrt,mul_inv,inv_inv] <;> ring

end Spiral.Automorphisms
end RootActionsBlock

/- PolygonalDescent.lean -/
section PolygonalDescentBlock

/-! All polygonal real numbers are fixed at a finite level. -/
namespace Spiral.Automorphisms
open Complex (I normSq)
open Subgroup
set_option maxHeartbeats 750000

variable {σ : Aut} {n m : ℕ} {x y : ℝ} {z : ℂ}

def Reached (x : ℝ) : Prop := ∃ n : ℕ, Series.level cc n ≤ stabilizes (x : ℂ)

theorem both (hx : Reached x) (hy : Reached y) :
    ∃ n, Series.level cc n ≤ stabilizes (x : ℂ) ∧ Series.level cc n ≤ stabilizes (y : ℂ) := by
  obtain ⟨m,p⟩ := hx
  obtain ⟨n,q⟩ := hy
  exact ⟨max m n,(Series.mono (le_max_left _ _)).trans p,(Series.mono (le_max_right _ _)).trans q⟩

def marked : FieldR where
  carrier := {x | Reached x}
  zero_mem' := by
    refine ⟨0, fun σ _ => ?_⟩
    change σ ((0 : ℝ) : ℂ) = _
    simp
  one_mem' := by
    refine ⟨0,fun σ _ => ?_⟩
    change σ ((1 : ℝ) : ℂ) = _
    simp
  add_mem' := by
    intro x y hx hy
    obtain ⟨n,p,q⟩ := both hx hy
    refine ⟨n,fun σ h => ?_⟩
    change σ ((x+y : ℝ) : ℂ) = _
    rw [Complex.ofReal_add,map_add,show σ x = (x : ℂ) from p h,show σ y = (y : ℂ) from q h]
  mul_mem' := by
    intro x y hx hy
    obtain ⟨n,p,q⟩ := both hx hy
    refine ⟨n,fun σ h => ?_⟩
    change σ ((x*y : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul,map_mul,show σ x = (x : ℂ) from p h,show σ y = (y : ℂ) from q h]
  neg_mem' := by
    intro x hx
    obtain ⟨n,p⟩ := hx
    refine ⟨n,fun σ h => ?_⟩
    change σ ((-x : ℝ) : ℂ) = _
    rw [Complex.ofReal_neg,map_neg,show σ x = (x : ℂ) from p h]
  inv_mem' := by
    intro x hx
    obtain ⟨n,p⟩ := hx
    refine ⟨n,fun σ h => ?_⟩
    change σ ((x⁻¹ : ℝ) : ℂ) = _
    rw [Complex.ofReal_inv,map_inv₀,show σ x = (x : ℂ) from p h]

theorem marked_square (hx : x^2 ∈ marked) : x ∈ marked := by
  obtain ⟨n,p⟩ := hx
  have hs (σ : Aut) (hσ : σ ∈ Series.level cc n) :
      σ x = (x : ℂ) ∨ σ x = -(x : ℂ) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,← Complex.ofReal_pow]
    exact p hσ
  refine ⟨n+1,sup_le (zpowers_le.mpr (cc_real x)) (commutator_fix ?_)⟩
  intro σ hσ τ hτ
  rcases hs σ hσ with h|h <;> rcases hs τ hτ with k|k <;> simp only [h,k,map_neg]

theorem fixed_parts (hσ : σ z = z) (hi : σ I = I) (h : normSq z = 1) :
    σ (z.re : ℂ) = z.re ∧ σ (z.im : ℂ) = z.im := by
  have hn : ‖z‖ = 1 := by rw [Complex.normSq_eq_norm_sq] at h; nlinarith [norm_nonneg z]
  rw [Complex.re_eq_add_conj,Complex.im_eq_sub_conj,← Complex.inv_eq_conj hn]
  simp only [map_div₀,map_add,map_inv₀,map_mul,map_sub,map_ofNat,hσ,hi,and_self]

theorem marked_phase (hm : 0 < m) (hz : normSq z = 1) (hp : Pt marked (z^m)) :
    Pt marked z := by
  obtain ⟨n,hr,hi⟩ := both hp.1 hp.2
  have hn : ‖z‖ = 1 := by rw [Complex.normSq_eq_norm_sq] at hz; nlinarith [norm_nonneg z]
  have h := commute_phase hn hm hr hi
  let H := Series.level cc (n+1)
  have hf (σ : Aut) (hσ : σ ∈ ⁅H,H⁆) := fixed_parts (σ := σ) (h hσ) (torsion_fix H torsion_I hσ) hz
  exact ⟨⟨n+2,sup_le (zpowers_le.mpr (cc_real _)) (fun σ h => (hf σ h).1)⟩,
    ⟨n+2,sup_le (zpowers_le.mpr (cc_real _)) (fun σ h => (hf σ h).2)⟩⟩

theorem marked_closed : RootClosed marked where
  sqrt := by
    intro x hx
    apply marked_square
    by_cases h : 0 ≤ x
    · rwa [Real.sq_sqrt h]
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
      exact marked.pow_mem marked.zero_mem _
  phase := fun hm hz hp => marked_phase hm hz hp

theorem polygonal_reached (hx : x ∈ polygonal) : Reached x :=
  (show polygonal ≤ marked from sInf_le marked_closed) hx

/-- The necessary criterion can be checked in any finite normal extension
containing the given real number. -/
theorem necessary (N : IntermediateField ℚ ℂ) [Normal ℚ N] [FiniteDimensional ℚ N]
    (a : N) (ha : (a : ℂ) = (x : ℂ)) (hx : x ∈ polygonal) :
    ∀ g ∈ Series.level (restrict N cc) (Nat.card Gal(N/ℚ)), g a = a := by
  obtain ⟨n,h⟩ := polygonal_reached hx
  intro g hg
  have h' := Series.bound (restrict N cc) n hg
  rw [← Series.project (restrict N) (surjective N) cc n] at h'
  obtain ⟨σ,hσ,rfl⟩ := h'
  apply Subtype.ext
  rw [restrict_apply,ha]
  exact h hσ

#print axioms necessary
end Spiral.Automorphisms
end PolygonalDescentBlock

/- Resolvents.lean -/
section ResolventsBlock

/-!
A finite character sum in a normal extension. Every value χ(g) lies in
the polygonal complex field. Artin independence supplies a nonzero sum.
-/
namespace Spiral.Automorphisms
open Complex (I)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 220000

noncomputable abbrev polygonalC := complexField polygonal

def fixesReal : Subgroup Aut where
  carrier := {σ | ∀ x ∈ polygonal, σ (x : ℂ) = (x : ℂ)}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ x hx
    change σ (τ (x : ℂ)) = _
    rw [hτ x hx,hσ x hx]
  inv_mem' := fun h x hx => AlgEquiv.symm_apply_eq _ |>.mpr (h x hx).symm

theorem cc_real_mem : cc ∈ fixesReal := fun x _ => cc_real x

variable {σ : Aut} {z : ℂ}

theorem Fixes.real (h : Fixes polygonalC σ) : σ ∈ fixesReal :=
  fun _ hx => h _ (Pt.real hx)

theorem Fixes.under_cc (h : Fixes polygonalC σ) : Fixes polygonalC (cc*σ*cc) := by
  intro z hz
  have hz' : Pt polygonal z := hz
  have hc : cc z ∈ polygonalC := by
    change Pt polygonal (cc z)
    rw [cc_apply]
    exact ⟨hz'.1,polygonal.neg_mem hz'.2⟩
  change cc (σ (cc z)) = z
  rw [h _ hc,cc_cc]

theorem choice (h : σ ∈ fixesReal) : Fixes polygonalC σ ∨ Fixes polygonalC (cc*σ) := by
  have he : σ I = I ∨ σ I = -I := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,Complex.I_sq,map_neg,map_one]
  rcases he with he|he
  · left
    intro z hz
    have hp : Pt polygonal z := hz
    exact parts_pos (h _ hp.1) (h _ hp.2) he
  · right
    intro z hz
    have hp : Pt polygonal z := hz
    change cc (σ z) = z
    rw [parts_neg (h _ hp.1) (h _ hp.2) he,cc_cc]

theorem torsion_constructible (h : IsOfFinOrder z) : z ∈ polygonalC := by
  obtain ⟨n,hn,hz⟩ := h.exists_pow_eq_one
  apply polygonal_closed.phase hn
  · rw [Complex.normSq_eq_norm_sq,torsion_norm h,one_pow]
  · rw [hz]
    exact Pt.one _

theorem character_order {G : Type} [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    IsOfFinOrder (χ g : ℂ) := by
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨Nat.card G,Nat.card_pos,?_⟩
  rw [← Units.val_pow_eq_pow_val,← map_pow,pow_card_eq_one',map_one,Units.val_one]

variable (N : IntermediateField ℚ ℂ) [Normal ℚ N]
noncomputable def imageReal := fixesReal.map (restrict N)
noncomputable def projectReal (σ : Aut) (h : σ ∈ fixesReal) : imageReal N :=
  ⟨restrict N σ,⟨σ,h,rfl⟩⟩

theorem cc_image : restrict N cc ∈ imageReal N := ⟨cc,cc_real_mem,rfl⟩

theorem project_mul {σ τ : Aut} (p : σ ∈ fixesReal) (q : τ ∈ fixesReal) :
    projectReal N (σ*τ) (fixesReal.mul_mem p q) = projectReal N σ p * projectReal N τ q :=
  Subtype.ext (map_mul (restrict N) σ τ)

theorem project_apply (h : σ ∈ fixesReal) (a : N) :
    ((projectReal N σ h).val a : ℂ) = σ (a : ℂ) := restrict_apply N σ a

variable [FiniteDimensional ℚ N]
noncomputable def sumChar (χ : imageReal N →* ℂˣ) (a : N) : ℂ :=
  ∑ g : imageReal N, (χ g : ℂ) * (g.val a : ℂ)

theorem nonzero (χ : imageReal N →* ℂˣ) : ∃ a, sumChar N χ a ≠ 0 := by
  let j : imageReal N → (N →* ℂ) := fun g =>
    (algebraMap N ℂ).toMonoidHom.comp g.val.toMonoidHom
  have hinj : Function.Injective j := by
    intro g h he
    apply Subtype.ext
    apply AlgEquiv.ext
    intro a
    apply Subtype.ext
    exact DFunLike.congr_fun he a
  have hli := (linearIndependent_monoidHom N ℂ).comp j hinj
  by_contra! h
  have he : ∑ g : imageReal N, (χ g : ℂ) • (⇑(j g) : N → ℂ) = 0 := by
    funext a
    rw [Finset.sum_apply]
    exact h a
  exact (χ 1).ne_zero (Fintype.linearIndependent_iff.mp hli (fun g => (χ g : ℂ)) he 1)

theorem sum_alg (χ : imageReal N →* ℂˣ) (a : N) : IsAlgebraic ℚ (sumChar N χ a) := by
  apply mem_algebraicClosure_iff.mp
  apply (algebraicClosure ℚ ℂ).sum_mem
  intro g _
  have hc := polygonal_alg (z := (χ g : ℂ)) (torsion_constructible (character_order χ g))
  have ha : IsAlgebraic ℚ (g.val a) := Algebra.IsAlgebraic.isAlgebraic _
  exact mem_algebraicClosure_iff.mpr (hc.mul (ha.algHom N.val))

/-- The character sum is an eigenvector for the subgroup fixing P(i). -/
theorem transform (χ : imageReal N →* ℂˣ) (a : N) (h : Fixes polygonalC σ) :
    (χ (projectReal N σ h.real) : ℂ) * σ (sumChar N χ a) = sumChar N χ a := by
  let b := projectReal N σ h.real
  rw [sumChar,map_sum,Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft b) _ _ (fun g => ?_)
  change (χ b : ℂ) * σ ((χ g : ℂ) * (g.val a : ℂ)) =
    (χ (b*g) : ℂ) * ((b*g).val a : ℂ)
  have he : ((b*g).val a : ℂ) = σ (g.val a : ℂ) := project_apply N h.real _
  rw [map_mul σ,h _ (torsion_constructible (character_order χ g)),
    map_mul χ,Units.val_mul,he,mul_assoc]

end Spiral.Automorphisms
end ResolventsBlock

/- GaloisCriterion.lean -/
section GaloisCriterionBlock

/-!
A finite Galois decision criterion for a specified real algebraic number.
The group input consists of the normal extension, the action on the chosen
root and the distinguished element given by complex conjugation.
-/
namespace Spiral.Automorphisms
open Complex (normSq)
open scoped Classical
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1300000

variable (N : IntermediateField ℚ ℂ) [Normal ℚ N] [FiniteDimensional ℚ N]
variable (χ : imageReal N →* ℂˣ) (hχ : χ (projectReal N cc cc_real_mem) = 1)

omit [FiniteDimensional ℚ N] in
include hχ in
theorem conjugate_value (σ : Aut) (h : Fixes polygonalC σ) :
    χ (projectReal N (cc*σ*cc) h.under_cc.real) = χ (projectReal N σ h.real) := by
  rw [project_mul N (fixesReal.mul_mem cc_real_mem h.real) cc_real_mem,
    project_mul N cc_real_mem h.real,map_mul,map_mul,hχ,one_mul,mul_one]

include hχ in
/-- The power and the squared modulus of a character sum lie in P(i).
The conjugation identity is what gives control of the squared modulus. -/
theorem resolved (a : N) : Pt polygonal (sumChar N χ a) := by
  let w := sumChar N χ a
  let m := Nat.card (imageReal N)
  have hm : 0 < m := Nat.card_pos
  have ha : IsAlgebraic ℚ w := sum_alg N χ a
  apply polygonal_closed.recover hm
  · apply descend polygonalC (ha.pow m)
    intro σ h
    let b := projectReal N σ h.real
    have hu : (χ b : ℂ)^m = 1 := by
      rw [← Units.val_pow_eq_pow_val,← map_pow,
        show b^m = 1 from pow_card_eq_one',map_one,Units.val_one]
    have he : (χ b : ℂ)*σ w = w := transform N χ a h
    have hpow := congrArg (fun u : ℂ => u^m) he
    change ((χ b : ℂ)*σ w)^m = w^m at hpow
    rw [mul_pow,hu,one_mul,← map_pow] at hpow
    exact hpow
  · have hsq : (normSq w : ℂ) ∈ polygonalC := by
      apply descend polygonalC (algebraic_real_iff.mpr (algebraic_sq ha))
      intro σ h
      let b := projectReal N σ h.real
      let r : ℂ := χ b
      have hr : r ≠ 0 := (χ b).ne_zero
      have he : r * σ w = w := transform N χ a h
      have ht := transform N χ a h.under_cc
      rw [conjugate_value N χ hχ σ h] at ht
      have hc := congrArg (fun u : ℂ => cc u) ht
      change cc (r * cc (σ (cc w))) = cc w at hc
      rw [map_mul,cc_cc,show cc r = r⁻¹ from torsion_conj (character_order χ b)] at hc
      rw [← Complex.mul_conj,map_mul]
      change σ w * σ (cc w) = w * cc w
      calc σ w * σ (cc w)
          = (r*r⁻¹) * (σ w * σ (cc w)) := by rw [mul_inv_cancel₀ hr,one_mul]
        _ = (r * σ w) * (r⁻¹ * σ (cc w)) := by ring
        _ = _ := by rw [he,hc]
    exact (show Pt polygonal (normSq w : ℂ) from hsq).1

include hχ in
theorem trivial_on_complex (σ : Aut) (h : Fixes polygonalC σ) :
    χ (projectReal N σ h.real) = 1 := by
  obtain ⟨a,ha⟩ := nonzero N χ
  have he := transform N χ a h
  rw [h _ (resolved N χ hχ a)] at he
  apply Units.ext
  exact mul_right_cancel₀ ha (he.trans (one_mul _).symm)

include hχ in
theorem trivial_on_real (g : imageReal N) : χ g = 1 := by
  rcases g with ⟨τ,⟨σ,h,rfl⟩⟩
  change χ (projectReal N σ h) = 1
  rcases choice h with p|p
  · exact trivial_on_complex N χ hχ σ p
  · have he := trivial_on_complex N χ hχ _ p
    rw [project_mul N cc_real_mem h,map_mul,hχ,one_mul] at he
    exact he

/-- The image of the group fixing P lies in every level of the marked series. -/
theorem image_le (n : ℕ) : imageReal N ≤ Series.level (restrict N cc) n :=
  Series.le_level (Series.stable (cc_image N) (fun χ h => trivial_on_real N χ h)) n

/-- Conversely, any element fixed by a level lies in the real polygonal field. -/
theorem sufficient (a : N) (n : ℕ)
    (h : ∀ g ∈ Series.level (restrict N cc) n, g a = a) :
    Pt polygonal (a : ℂ) := by
  have ha : IsAlgebraic ℚ a := Algebra.IsAlgebraic.isAlgebraic _
  apply descend polygonalC (ha.algHom N.val)
  intro σ hσ
  change σ (a : ℂ) = (a : ℂ)
  rw [← restrict_apply N σ a]
  exact congrArg (fun b : N => (b : ℂ)) (h _ (image_le N n ⟨σ,hσ.real,rfl⟩))

/-- Test the given real root, without testing all its conjugates. -/
theorem galois_iff {x : ℝ} (a : N) (ha : (a : ℂ) = (x : ℂ)) :
    x ∈ polygonal ↔ ∀ g ∈ Series.level (restrict N cc) (Nat.card Gal(N/ℚ)), g a = a := by
  refine ⟨necessary N a ha,fun h => ?_⟩
  have hp := sufficient N a _ h
  rw [ha] at hp
  exact hp.1

theorem instruments (sc : Schanuel) {x : ℝ} (a : N) (ha : (a : ℂ) = (x : ℂ)) :
    (OMA.S_mo_116925.Constructible (x : ℂ) ↔
      ∀ g ∈ Series.level (restrict N cc) (Nat.card Gal(N/ℚ)), g a = a) ∧
    (OMA.S_mo_506172.Constructible (x : ℂ) ↔
      ∀ g ∈ Series.level (restrict N cc) (Nat.card Gal(N/ℚ)), g a = a) ∧
    ((x : ℂ) ∈ joint ↔
      ∀ g ∈ Series.level (restrict N cc) (Nat.card Gal(N/ℚ)), g a = a) := by
  have halg : IsAlgebraic ℚ (x : ℂ) := by
    rw [← ha]
    exact (Algebra.IsAlgebraic.isAlgebraic a).algHom N.val
  have he : Pt polygonal (x : ℂ) ↔ x ∈ polygonal := by simp [Pt]
  have hf := he.trans (galois_iff N a ha)
  exact ⟨by simpa only [halg,and_true] using (classify_spiral sc).trans hf,
    by simpa only [halg,and_true] using (classify_winder sc).trans hf,
    by simpa only [halg,and_true] using (classify_joint sc).trans hf⟩

/-- In fact, the stable subgroup is exactly the image of the automorphisms
fixing the real polygonal field. -/
theorem exact_image :
    Series.level (restrict N cc) (Nat.card Gal(N/ℚ)) = imageReal N := by
  apply le_antisymm _ (image_le N _)
  intro g hg
  rw [← IntermediateField.fixingSubgroup_fixedField (imageReal N),
      IntermediateField.mem_fixingSubgroup_iff]
  intro a ha
  rw [IntermediateField.mem_fixedField_iff] at ha
  have hc : cc (a : ℂ) = (a : ℂ) := by
    rw [← restrict_apply N cc a,ha _ (cc_image N)]
  obtain ⟨x,hx⟩ := Complex.conj_eq_iff_real.mp hc
  have hp : (a : ℂ) ∈ polygonalC := by
    have halg : IsAlgebraic ℚ a := Algebra.IsAlgebraic.isAlgebraic _
    apply descend polygonalC (halg.algHom N.val)
    intro σ hσ
    change σ (a : ℂ) = (a : ℂ)
    rw [← restrict_apply N σ a,ha _ (show restrict N σ ∈ imageReal N from ⟨σ,hσ.real,rfl⟩)]
  rw [hx] at hp
  exact necessary N a hx (show Pt polygonal (x : ℂ) from hp).1 _ hg

#print axioms exact_image
#print axioms galois_iff
#print axioms instruments
end Spiral.Automorphisms
end GaloisCriterionBlock

/- UniqueReal.lean -/
section UniqueRealBlock

/-!
A polynomial over any real subfield K which has a unique real root
cannot acquire that root through the polygonal operations unless K
already contains it. This also works if K is transcendental.
-/
namespace Spiral.Automorphisms
open Polynomial Complex
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

variable {x : ℝ} {K : FieldR} {m : ℕ}

def fixesBase (K : FieldR) : Subgroup Aut where
  carrier := {σ | ∀ x ∈ K, σ (x : ℂ) = (x : ℂ)}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ x hx
    change σ (τ (x : ℂ)) = _
    rw [hτ x hx,hσ x hx]
  inv_mem' := fun h x hx => AlgEquiv.symm_apply_eq _ |>.mpr (h x hx).symm

theorem of_real_orbit (hx : x ∈ polygonal)
    (hu : ∀ σ ∈ fixesBase K, ∀ y : ℝ, σ x = (y : ℂ) → y = x) : x ∈ K := by
  have hc : cc ∈ fixesBase K := fun t _ => cc_real t
  have fix (n : ℕ) (hn : Series.level cc n ≤ stabilizes (x : ℂ)) :
      ∀ σ ∈ fixesBase K, σ x = (x : ℂ) := by
    have hfall (j : ℕ) (hj : ∀ σ ∈ Series.level cc (j+1), σ ∈ fixesBase K → σ x = (x : ℂ)) :
        ∀ σ ∈ Series.level cc j, σ ∈ fixesBase K → σ x = (x : ℂ) := by
      intro σ hσ hf
      have hd := Subgroup.commutator_mem_commutator
        ((Series.level cc j).inv_mem hσ) (Series.contains cc j)
      have hb := Subgroup.commutator_mem_commutator ((fixesBase K).inv_mem hf) hc
      have he := hj _ (Series.derived cc j hd) ((fixesBase K).commutator_le_self hb)
      have hcc : cc⁻¹ = cc := inv_eq_of_mul_eq_one_right cc_mul
      rw [commutatorElement_def,inv_inv,hcc,AlgEquiv.mul_apply,cc_real,
        AlgEquiv.mul_apply,AlgEquiv.mul_apply] at he
      have hr : cc (σ x) = σ x := σ.symm_apply_eq.mp he
      obtain ⟨y,hy⟩ := Complex.conj_eq_iff_real.mp hr
      rw [hu σ hf y hy] at hy
      exact hy
    have hall (j : ℕ) (h : j ≤ n) : ∀ σ ∈ Series.level cc j, σ ∈ fixesBase K → σ x = (x : ℂ) := by
      induction h using Nat.decreasingInduction with
      | self => exact fun _ hs _ => hn hs
      | of_succ k _ ih => exact hfall k ih
    exact fun σ h => hall 0 (Nat.zero_le _) σ (Subgroup.mem_top _) h
  obtain ⟨n,h⟩ := polygonal_reached hx
  have ha := polygonal_alg (Pt.real hx)
  have hk : (x : ℂ) ∈ K.map Complex.ofRealHom := by
    apply descend _ ha
    exact fun σ hσ => fix n h σ (fun t ht => hσ _ ⟨t,ht,rfl⟩)
  obtain ⟨y,hy,he⟩ := hk
  exact (Complex.ofReal_injective he) ▸ hy

theorem odd_power (hx : x ∈ polygonal) (hm : Odd m) (hp : x^m ∈ K) : x ∈ K := by
  apply of_real_orbit hx
  intro σ hσ y he
  apply hm.pow_injective
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← he,← map_pow,← Complex.ofReal_pow]
  exact hσ _ hp

theorem unique_real (hx : x ∈ polygonal) (f : K[X]) (hf : aeval x f = 0)
    (hu : ∀ y : ℝ, aeval y f = 0 → y = x) : x ∈ K := by
  apply of_real_orbit hx
  intro σ hσ y he
  let e : ℝ →ₐ[K] ℂ := IsScalarTower.toAlgHom K ℝ ℂ
  let g : ℝ →ₐ[K] ℂ :=
    { σ.toRingEquiv.toRingHom.comp Complex.ofRealHom with
      commutes' := fun a => hσ a a.property }
  apply hu
  apply e.injective
  have hg : g x = e y := he
  change e (aeval y f) = e 0
  rw [← aeval_algHom_apply e,← hg,aeval_algHom_apply g,hf,map_zero,map_zero]

theorem no_new_odd (sc : Schanuel) (hx : (x : ℂ) ∈ joint)
    (ha : IsAlgebraic ℚ x) (hm : Odd m) (hp : x^m ∈ K) : x ∈ K :=
  odd_power (x := x) ((classify_joint sc).mp ⟨hx,algebraic_real_iff.mpr ha⟩).1 hm hp

open IntermediateField in
theorem same_field (hx : x ∈ polygonal) (hm : Odd m) :
    ℚ⟮x⟯ = ℚ⟮x^m⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr
      (odd_power (K := ℚ⟮x^m⟯.toSubfield) hx hm (mem_adjoin_simple_self ℚ _))
  · exact adjoin_simple_le_iff.mpr (ℚ⟮x⟯.pow_mem (mem_adjoin_simple_self ℚ x) m)

#print axioms same_field
#print axioms odd_power
#print axioms unique_real
#print axioms no_new_odd
end Spiral.Automorphisms
end UniqueRealBlock

/- IteratedCubic.lean -/
section IteratedCubicBlock

/-! An infinite family in which two positive roots of a single irreducible
polynomial have different construction behaviour. -/
namespace Spiral.IteratedCubic
open Polynomial IntermediateField
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 210000

noncomputable def step : ℤ[X] := X^3 + C 3*X^2 - C 3
noncomputable def P : ℕ → ℤ[X]
  | 0 => X^2 - C 3
  | n+1 => (P n).comp step

noncomputable def Q (n : ℕ) : ℚ[X] := (P n).map (Int.castRingHom ℚ)
noncomputable def T (x : ℝ) := x^3 + 3*x^2 - 3

theorem step_degree : step.natDegree = 3 := by unfold step; compute_degree!
theorem step_monic : step.Monic := by unfold step; monicity!

theorem monic (n : ℕ) : (P n).Monic := by
  induction n with
  | zero => exact monic_X_pow_sub_C _ (by decide)
  | succ n h => exact h.comp step_monic (by rw [step_degree]; decide)

theorem degree (n : ℕ) : (P n).natDegree = 2*3^n := by
  induction n with
  | zero => rw [P,natDegree_X_pow_sub_C]; norm_num
  | succ n h => rw [P,natDegree_comp,h,step_degree,pow_succ,mul_assoc]

theorem fixed (n : ℕ) : (P n).eval (-3) = 6 := by
  induction n with
  | zero => norm_num [P]
  | succ n h => rw [P,eval_comp,show step.eval (-3) = -3 by norm_num [step]]; exact h

theorem low (n : ℕ) : ¬(3:ℤ)^2 ∣ (P n).coeff 0 := by
  rw [coeff_zero_eq_eval_zero]
  cases n with
  | zero => norm_num [P]
  | succ n =>
    rw [P,eval_comp,show step.eval 0 = -3 by norm_num [step],fixed]
    decide

theorem mod_three (n : ℕ) :
    (P n).map (Int.castRingHom (ZMod 3)) = X^(2*3^n) := by
  have h3 : Int.castRingHom (ZMod 3) 3 = 0 := by decide
  induction n with
  | zero =>
    rw [P,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,h3]
    simp
  | succ n h =>
    have he : step.map (Int.castRingHom (ZMod 3)) = X^3 := by
      rw [step,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
        map_C,h3,map_zero,zero_mul,add_zero,sub_zero,Polynomial.map_pow,map_X]
    rw [P,map_comp,h,he,X_pow_comp,← pow_mul,pow_succ]
    congr 1
    ring

theorem irreducible_int (n : ℕ) : Irreducible (P n) := by
  have hP : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (3 : ℤ) ≠ 0)).mpr (by norm_num; decide)
  apply irreducible_of_eisenstein_criterion hP _ _ _ _ (monic n).isPrimitive
  · rw [(monic n).leadingCoeff,Ideal.mem_span_singleton]
    decide
  · intro k hk
    rw [degree_eq_natDegree (monic n).ne_zero,degree] at hk
    have ht : k < 2*3^n := by exact_mod_cast hk
    rw [Ideal.mem_span_singleton]
    have he := congrArg (fun f : (ZMod 3)[X] => f.coeff k) (mod_three n)
    change ((P n).map _).coeff k = _ at he
    rw [coeff_map,coeff_X_pow] at he
    have hne : k ≠ 2*3^n := ht.ne
    simp only [hne,↓reduceIte] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp he
  · rw [degree_eq_natDegree (monic n).ne_zero,degree]
    exact_mod_cast (by positivity : 0 < 2*3^n)
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact low n

theorem irreducible (n : ℕ) : Irreducible (Q n) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic n).isPrimitive).mp (irreducible_int n)

theorem q_monic (n : ℕ) : (Q n).Monic := (monic n).map _

theorem q_degree (n : ℕ) : (Q n).natDegree = 2*3^n := by
  rw [Q,(monic n).natDegree_map,degree]

theorem eval_zero (x : ℝ) : aeval x (Q 0) = x^2 - 3 := by norm_num [Q,P,map_ofNat]
theorem eval_succ (n : ℕ) (x : ℝ) : aeval x (Q (n+1)) = aeval (T x) (Q n) := by
  rw [Q,P,Polynomial.map_comp,aeval_comp]
  have h : aeval x (step.map (Int.castRingHom ℚ)) = T x := by norm_num [step,T,map_ofNat]
  rw [h,Q]

theorem root_degree {x : ℝ} {n : ℕ} (hx : aeval x (Q n) = 0) :
    Module.finrank ℚ ℚ⟮x⟯ = 2*3^n := by
  have hi : IsIntegral ℚ x := ⟨Q n,q_monic n,hx⟩
  rw [adjoin.finrank hi,← minpoly.eq_of_irreducible_of_monic (irreducible n) hx (q_monic n),
    q_degree]

theorem T_unique {x y : ℝ} (hx : 1 < x) (he : T y = T x) : y = x := by
  have hp : 0 < y^2 + y*x + x^2 + 3*y + 3*x := by
    nlinarith [sq_nonneg (2*y+x+3),mul_pos (sub_pos.mpr hx) (by linarith : 0 < x+3)]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (y-x)*(y^2+y*x+x^2+3*y+3*x) = 0 by
    unfold T at he
    linear_combination he)).resolve_right hp.ne'

theorem no_large {n : ℕ} {x : ℝ} (hx : 1 < x) (h : aeval x (Q (n+1)) = 0) :
    x ∉ polygonal := by
  intro hp
  let F := ℚ⟮T x⟯
  let K := F.toSubfield
  let b : K := ⟨T x,mem_adjoin_simple_self ℚ _⟩
  let f : K[X] := X^3 + C 3*X^2 - C 3 - C b
  have he (y : ℝ) : aeval y f = T y - T x := by
    simp only [f,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,map_ofNat]
    rfl
  have hk := Automorphisms.unique_real hp f (by rw [he,sub_self])
    (fun y hy => T_unique hx (sub_eq_zero.mp ((he y).symm.trans hy)))
  have ht : T x ∈ ℚ⟮x⟯ := by
    have ha := mem_adjoin_simple_self ℚ x
    exact ℚ⟮x⟯.sub_mem (ℚ⟮x⟯.add_mem (ℚ⟮x⟯.pow_mem ha 3)
      (ℚ⟮x⟯.mul_mem (by simp) (ℚ⟮x⟯.pow_mem ha 2))) (by simp)
  have hf : ℚ⟮x⟯ = ℚ⟮T x⟯ := le_antisymm (adjoin_simple_le_iff.mpr hk)
    (adjoin_simple_le_iff.mpr ht)
  have hd := root_degree h
  rw [eval_succ] at h
  rw [hf, root_degree h,pow_succ] at hd
  have hu : 0 < 3^n := by positivity
  omega

end Spiral.IteratedCubic
end IteratedCubicBlock

/- InfiniteExamples.lean -/
section InfiniteExamplesBlock

/-! For every n ≥ 1 there is a degree 2·3^n example. Its smaller positive
root uses only unit divisions and square roots. Its larger positive root is
excluded by the real descent theorem, even without the Schanuel input for P. -/
namespace Spiral.IteratedCubic
open Polynomial
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
variable {x y : ℝ}

theorem square (h : x^2 ∈ polygonal) : x ∈ polygonal := by
  have ha := polygonal_closed.sqrt h
  rw [Real.sqrt_sq_eq_abs] at ha
  by_cases hx : 0 ≤ x
  · rwa [abs_of_nonneg hx] at ha
  · rw [abs_of_neg (lt_of_not_ge hx)] at ha
    simpa using polygonal.neg_mem ha

theorem small_preimage (hx : 0 < x) (hu : x < 1) (h : T x ∈ polygonal) : x ∈ polygonal := by
  let t := Real.arccos ((x+1)/2)
  have ht : Real.cos t = (x+1)/2 := Real.cos_arccos (by linarith) (by linarith)
  have h3 : Real.cos ((↑(3:ℕ) : ℝ)*t) = (T x+1)/2 := by
    push_cast
    rw [Real.cos_three_mul,ht,T]
    ring
  have hc : Real.cos ((↑(3:ℕ) : ℝ)*t) ∈ polygonal := by
    rw [h3]
    exact polygonal.div_mem (polygonal.add_mem h polygonal.one_mem) (by simp)
  have hs : Real.sin ((↑(3:ℕ) : ℝ)*t) ∈ polygonal := by
    apply square
    rw [show Real.sin ((↑(3:ℕ) : ℝ)*t)^2 = 1 - Real.cos ((↑(3:ℕ) : ℝ)*t)^2 by
      linarith only [Real.sin_sq_add_cos_sq ((↑(3:ℕ) : ℝ)*t)]]
    exact polygonal.sub_mem polygonal.one_mem (polygonal.pow_mem hc 2)
  have hp := unit_iff.mpr ⟨hc,hs⟩
  rw [phase_pow] at hp
  have hc' := (unit_iff.mp (polygonal_closed.phase (by decide) (unit_sq t) hp)).1
  rw [show x = 2*Real.cos t - 1 by linarith only [ht]]
  exact polygonal.sub_mem (polygonal.mul_mem (by simp) hc') polygonal.one_mem

theorem preimage {a b : ℝ} (hab : a ≤ b) (ha : T a < y) (hb : y < T b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ T x = y := by
  have ht : Continuous T := ((continuous_id.pow 3).add
    (continuous_const.mul (continuous_id.pow 2))).sub continuous_const
  obtain ⟨t,⟨hl,hu⟩,he⟩ := intermediate_value_Icc hab ht.continuousOn
    (show y ∈ Set.Icc (T a) (T b) from ⟨ha.le,hb.le⟩)
  refine ⟨t,lt_of_le_of_ne hl ?_,lt_of_le_of_ne hu ?_,he⟩
  · rintro rfl
    exact ha.ne he
  · rintro rfl
    exact hb.ne he.symm

theorem small_step {n : ℕ} (hl : -3 < y) (hu : y < 1)
    (hy : aeval y (Q n) = 0) (hp : y ∈ polygonal) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ aeval x (Q (n+1)) = 0 ∧ x ∈ polygonal := by
  have ha : T 0 < y := by norm_num [T]; exact hl
  have hb : y < T 1 := by norm_num [T]; exact hu
  obtain ⟨x,hx,hx',he⟩ := preimage (by norm_num) ha hb
  exact ⟨x,hx,hx',by rw [eval_succ,he,hy],small_preimage hx hx' (he.symm ▸ hp)⟩

theorem small (n : ℕ) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ aeval x (Q (n+1)) = 0 ∧ x ∈ polygonal := by
  induction n with
  | zero =>
    apply small_step (y := -Real.sqrt 3) (by linarith [Conjugates.sqrt_bounds.2])
      (by linarith [Conjugates.sqrt_bounds.1])
    · rw [eval_zero,neg_sq,Real.sq_sqrt (by norm_num),sub_self]
    · exact polygonal.neg_mem (polygonal_closed.sqrt (by simp))
  | succ n ih =>
    obtain ⟨x,hx,hx',he,hp⟩ := ih
    exact small_step (by linarith) hx' he hp

theorem large (n : ℕ) : ∃ y : ℝ, 1 < y ∧ y < 2 ∧ aeval y (Q n) = 0 := by
  induction n with
  | zero =>
    exact ⟨_,Conjugates.sqrt_bounds.1,Conjugates.sqrt_bounds.2,
      by rw [eval_zero,Real.sq_sqrt (by norm_num),sub_self]⟩
  | succ n ih =>
    obtain ⟨y,hy,hy',he⟩ := ih
    have ha : T 1 < y := by norm_num [T]; exact hy
    have hb : y < T 2 := by norm_num [T]; linarith
    obtain ⟨x,hx,hx',he'⟩ := preimage (by norm_num) ha hb
    exact ⟨x,hx,hx',by rw [eval_succ,he',he]⟩

theorem opposite_roots (n : ℕ) :
    Irreducible (Q (n+1)) ∧ (Q (n+1)).natDegree = 2*3^(n+1) ∧
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 1 < y ∧ y < 2 ∧
      aeval x (Q (n+1)) = 0 ∧ aeval y (Q (n+1)) = 0 ∧ x ∈ polygonal ∧ y ∉ polygonal := by
  obtain ⟨x,hx,hx',he,hp⟩ := small n
  obtain ⟨y,hy,hy',hf⟩ := large (n+1)
  exact ⟨irreducible _,q_degree _,x,y,hx,hx',hy,hy',he,hf,hp,no_large hy hf⟩

theorem family (sc : Schanuel) (n : ℕ) :
    ∃ p : ℚ[X], Irreducible p ∧ p.natDegree = 2*3^(n+1) ∧
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 1 < y ∧ y < 2 ∧ aeval x p = 0 ∧ aeval y p = 0 ∧
      OMA.S_mo_116925.Constructible (x : ℂ) ∧ OMA.S_mo_506172.Constructible (x : ℂ) ∧
      (y : ℂ) ∉ joint := by
  obtain ⟨hi,hd,x,y,hx,hx',hy,hy',he,hf,hp,hq⟩ := opposite_roots n
  have ha : IsAlgebraic ℚ y := ⟨_,(q_monic _).ne_zero,hf⟩
  have h := polygonal_both (Pt.real hp)
  exact ⟨Q (n+1),hi,hd,x,y,hx,hx',hy,hy',he,hf,h.1,h.2,
    fun hc => hq ((classify_joint sc).mp ⟨hc,algebraic_real_iff.mpr ha⟩).1⟩

#print axioms opposite_roots
#print axioms family
end Spiral.IteratedCubic
end InfiniteExamplesBlock
