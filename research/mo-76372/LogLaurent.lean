import OAI.NumberTheory.Transcendence.Proofs.EulerPi
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Order.Preorder.Finsupp
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# All Laurent monomials in logarithms of primes

MathOverflow 76372 by Woett, https://mathoverflow.net/questions/76372
Left to Solve, https://lefttosolve.com/p/mo-76372
Statement by Sudharsan Rajendiran, git blob 60403724b7d5cc6ef80896b2de8842b13032abb9.
Formal deduction by yxchen-leo with OpenAI Codex.

A comment on MathOverflow points out the connection to Schanuel's conjecture.
See also William7743's conditional argument in board note 2594262 and
bigdegenenergy's proposed reduction in open-math-agents PR 292725.

Here we use OpenAI's joint independence of pi and all logarithms of primes,
from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Translating the finite set of exponent vectors turns any proposed Laurent
relation into a relation on distinct ordinary monomials. This works over
the field obtained by adjoining pi to the algebraic numbers.
-/

noncomputable section
open MvPolynomial

namespace PrimeLaurent

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {ι : Type*}

/-- The value of a Laurent monomial at x. -/
def val (x : ι → E) (m : ι →₀ ℤ) : E :=
  m.prod fun i k => x i ^ k

theorem val_add {x : ι → E} (hx : ∀ i, x i ≠ 0) (m n : ι →₀ ℤ) :
    val x (m+n) = val x m * val x n :=
  Finsupp.prod_add_index' (fun i => zpow_zero (x i)) (fun i => zpow_add₀ (hx i))

theorem val_single (x : ι → E) (i : ι) (k : ℤ) :
    val x (Finsupp.single i k) = x i ^ k :=
  Finsupp.prod_single_index (zpow_zero (x i))

/-- Clear all denominators in a finite relation with one common monomial.
Translation preserves distinct exponent vectors. -/
theorem independent {x : ι → E} (hx : AlgebraicIndependent K x) :
    LinearIndependent K (val x) := by
  classical
  refine linearIndependent_iff_finset_linearIndependent.mpr fun s => ?_
  let t := insert (0 : ι →₀ ℤ) s
  let b := t.inf' (show t.Nonempty from Finset.insert_nonempty _ _) id
  have hb (m : s) (i : ι) : b i ≤ (m.val i) := by
    have hm : b ≤ m.val := Finset.inf'_le id (show m.val ∈ t from Finset.mem_insert_of_mem m.property)
    exact hm i
  let d : s → (ι →₀ ℕ) := fun m => (m.val + -b).mapRange Int.toNat rfl
  have hd (m : s) (i : ι) : (d m i : ℤ) = (m.val + -b) i := by
    change ((Int.toNat ((m.val + -b) i) : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg]
    simpa [sub_eq_add_neg] using sub_nonneg.mpr (hb m i)
  have inj : Function.Injective d := by
    intro m n h
    apply Subtype.ext
    apply add_right_cancel (b := -b)
    ext i
    rw [← hd, ← hd, h]
  have li := ((basisMonomials ι K).linearIndependent.comp d inj).map'
    (aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp hx))
  apply LinearIndependent.of_comp (LinearMap.mulRight K (val x (-b)))
  convert! li using 1
  funext m
  change val x m.val * val x (-b) = aeval x (monomial (d m) (1 : K))
  rw [← val_add hx.ne_zero, aeval_monomial, map_one, one_mul]
  unfold val d
  rw [Finsupp.prod_mapRange_index (fun _ => pow_zero _)]
  apply Finset.prod_congr rfl
  intro i _
  exact (congrArg (fun z : ℤ => x i ^ z) (hd m i).symm).trans (zpow_natCast _ _)

end PrimeLaurent

open OAI.NumberTheory.Transcendence
namespace MO76372
open PrimeLaurent

abbrev F := IntermediateField.adjoin qbar ({(Real.pi : ℂ)} : Set ℂ)
def lp (p : Nat.Primes) : ℂ := Real.log (p.val : ℝ)

theorem logs : AlgebraicIndependent F lp := by
  let e : Nat.Primes ⊕ Unit → Option Nat.Primes := Sum.elim some (fun _ => none)
  have hi : Function.Injective e := by
    rintro (a|⟨⟩) (b|⟨⟩) <;> simp [e]
  have h := Exponential.PiAndPrimeLogs.assembled
  unfold Exponential.PiAndPrimeLogs at h
  have q := h.comp e hi
  let y : Unit → ℂ := fun _ => Real.pi
  have eq : (fun i : Option Nat.Primes =>
      i.elim (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ)))) ∘ e = Sum.elim lp y := by
    funext i
    cases i <;> rfl
  rw [eq, AlgebraicIndependent.sumElim_iff] at q
  have a := IntermediateField.algebraicIndependent_adjoin_iff.mpr q.2
  have hy : Set.range y = {(Real.pi : ℂ)} := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩
      exact Set.mem_singleton _
    · intro hz
      exact ⟨(), (Set.mem_singleton_iff.mp hz).symm⟩
  rw [hy] at a
  exact a

theorem all_laurent : LinearIndependent F (val lp) := independent logs

def difference (p q : Nat.Primes) : Nat.Primes →₀ ℤ :=
  Finsupp.single p 1 + Finsupp.single q (-1)

theorem quotient (p q : Nat.Primes) : val lp (difference p q) = lp p / lp q := by
  rw [difference, val_add logs.ne_zero, val_single, val_single, zpow_one, zpow_neg_one, div_eq_mul_inv]

theorem fixed_numerator (p : Nat.Primes) :
    LinearIndependent F (fun q => lp p / lp q) := by
  have inj : Function.Injective (difference p) := by
    intro a b h
    have t := add_left_cancel (show Finsupp.single p (1 : ℤ) + Finsupp.single a (-1) =
      Finsupp.single p 1 + Finsupp.single b (-1) from h)
    exact ((Finsupp.single_eq_single_iff a b (-1 : ℤ) (-1)).mp t).elim
      (fun r => r.1) (fun r => by have := r.1; omega)
  convert! all_laurent.comp (difference p) inj using 1
  exact funext fun q => (quotient p q).symm

abbrev Pair := {r : Nat.Primes × Nat.Primes // r.1 ≠ r.2}

def code : Option Pair → (Nat.Primes →₀ ℤ)
  | none => 0
  | some r => difference r.val.1 r.val.2

private theorem recover {p q i : Nat.Primes} (h : difference p q i = 1) : p = i := by
  by_contra he
  simp [difference, Finsupp.single_apply, he] at h
  split at h <;> contradiction

private theorem code_injective : Function.Injective code := by
  have test (r : Pair) : code (some r) r.val.1 = 1 := by
    simp [code, difference, Ne.symm r.property]
  rintro (_|r) (_|s) h
  · rfl
  · have t := test s
    rw [← h] at t
    simp [code] at t
  · have t := test r
    rw [h] at t
    simp [code] at t
  · have t := test s
    rw [← h] at t
    have eq : r.val.1 = s.val.1 := recover t
    have eq' : r.val.2 = s.val.2 := by
      simp only [code, difference, eq, add_right_inj] at h
      exact ((Finsupp.single_eq_single_iff _ _ _ _).mp h).elim
        (fun u => u.1) (fun u => by have := u.1; omega)
    exact congrArg some (Subtype.ext (Prod.ext eq eq'))

/-- All off-diagonal ordered ratios together, with a single copy of 1. -/
theorem all_ratios :
    LinearIndependent F (fun i : Option Pair => i.elim (1 : ℂ)
      (fun r => lp r.val.1 / lp r.val.2)) := by
  convert! all_laurent.comp code code_injective using 1
  funext i
  cases i with
  | none => simp [code, val]
  | some r => exact (quotient _ _).symm

def embedR : ℝ →ₗ[ℚ] ℂ := Complex.ofRealAm.toLinearMap.restrictScalars ℚ

theorem ratios (m : ℕ) (p : Fin (m + 1) → ℕ) (hi : Function.Injective p)
    (hp : ∀ j, (p j).Prime) :
    LinearIndependent ℚ (fun j : Fin (m + 1) => Real.log (p 0) / Real.log (p j)) := by
  let primes : Fin (m+1) → Nat.Primes := fun j => ⟨p j,hp j⟩
  have hinj : Function.Injective primes := fun _ _ e => hi (congrArg Subtype.val e)
  have q := ((fixed_numerator (primes 0)).comp primes hinj).restrict_scalars' ℚ
  apply LinearIndependent.of_comp embedR
  convert! q using 1
  funext j
  exact Complex.ofReal_div _ _

/-- The cleared numerator in the proposed H2 of PR 292725 is nonzero.
The same calculation works with any nonempty support. -/
theorem cleared (m : ℕ) (p : Fin (m+1) → ℕ) (hi : Function.Injective p)
    (hp : ∀ j, (p j).Prime) (s : Finset (Fin (m+1))) (c : Fin (m+1) → ℚ)
    (hs : s.Nonempty) (hc : ∀ j ∈ s, c j ≠ 0) :
    (∑ j ∈ s, (c j : ℝ) * ∏ k ∈ s.erase j, Real.log (p k)) ≠ 0 := by
  intro he
  obtain ⟨j, hj⟩ := hs
  refine hc j hj (linearIndependent_iff'.mp (ratios m p hi hp) s c ?_ j hj)
  have pos (i) : Real.log (p i) ≠ 0 := (hp i).log_pos.ne'
  have hn : ∏ i ∈ s, Real.log (p i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pos i
  apply mul_right_cancel₀ hn
  rw [Finset.sum_mul, zero_mul]
  calc
    _ = Real.log (p 0) * ∑ i ∈ s, (c i : ℝ) * ∏ k ∈ s.erase i, Real.log (p k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i h => ?_
      rw [Rat.smul_def, ← Finset.mul_prod_erase s (fun k => Real.log (p k)) h]
      have d := div_mul_cancel₀ (Real.log (p 0)) (pos i)
      rw [← mul_assoc, mul_assoc (c i : ℝ), d]
      ring
    _ = 0 := by rw [he, mul_zero]

end MO76372

theorem OMA.solution :
    ∀ (m : ℕ) (p : Fin (m + 1) → ℕ), Function.Injective p → (∀ j, (p j).Prime) →
      LinearIndependent ℚ (fun j : Fin (m + 1) => Real.log (p 0) / Real.log (p j)) := MO76372.ratios

end
