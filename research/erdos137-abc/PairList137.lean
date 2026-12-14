import PairLow137
import PairHigh137
import Mathlib
import OAI.NumberTheory.ABC.FiniteObstruction
import OAI.NumberTheory.ABC.Rational.ListAux
import OAI.NumberTheory.ABC.Rational.Assembly
import OAI.NumberTheory.ABC.Rational.Transfer
import OAI.NumberTheory.ABC.Vanishing.Stability
import OAI.NumberTheory.ABC.Vanishing.Target
import OAI.NumberTheory.ABC.Count.Main
import OAI.NumberTheory.ABC.Zero.Main
import OAI.NumberTheory.ABC.Rational.ProbesMain
import OAI.NumberTheory.ABC.Rational.Residual
import OAI.NumberTheory.ABC.Rational.Split

/-!
# Only the family 1 + (u² - 1) = u² at a single defect

This proof omits the three final modules and the effective proof.
It uses the finite obstruction and
the ingredients of the finite-list lemma, specialized to this family.

Adapted from OpenAI, openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/ABC/Rational/{Deduction,Reduction}.lean (Apache-2.0).
The greedy sequence below is indexed by the natural parameter of a square.
The conclusion is slightly stronger than the radical threshold in
@nathanrblum-lab's R2.H2.R1 on Left to Solve.
-/

namespace E137Proof.Square64

open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational

def sqTriple (t : ℕ) : Triple where
  a := 1
  b := (t+1)*(t+3)
  c := (t+2)^2
  apos := by decide
  ab := Nat.succ_le_of_lt (by positivity)
  add := by ring
  cop := Nat.coprime_one_left _

noncomputable def radius (t : ℕ) := UniqueFactorizationMonoid.radical ((t+1)*(t+2)*(t+3))

lemma same_radius (t : ℕ) :
    radical ((sqTriple t).a * (sqTriple t).b * (sqTriple t).c) = radius t := by
  change radical (1*((t+1)*(t+3))*(t+2)^2) = _
  unfold radical radius
  rw [Nat.radical_eq_prod_primeFactors,one_mul]
  have h : 0 < (t+1)*(t+3) := by positivity
  rw [Nat.primeFactors_mul h.ne' (by positivity),
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
      show (t+1)*(t+2)*(t+3) = (t+1)*(t+3)*(t+2) by ring,
      Nat.primeFactors_mul h.ne' (by positivity)]
  rfl

lemma small_log {t : ℕ} (h : radius t ^ 32 ≤ (t+2)^63) :
    (sqTriple t).R ≤ (1-1/64) * (sqTriple t).H := by
  have hp : 0 < radius t := Nat.radical_pos _
  have hle := (Nat.cast_le (α:=ℝ)).mpr h
  simp only [Nat.cast_pow] at hle
  have hreal : (0:ℝ) < (radius t : ℝ) := Nat.cast_pos.mpr hp
  have hh := Real.log_le_log (pow_pos hreal 32) hle
  rw [Real.log_pow,Real.log_pow] at hh
  unfold Triple.R Triple.H
  rw [same_radius,show (sqTriple t).c = (t+2)^2 from rfl,Nat.cast_pow,Real.log_pow]
  push_cast at hh ⊢
  linarith only [hh]

/-- There is one scale at defect 1/64 at which no separated list of
exceptional square triples of the specified length can occur. -/
def SquareList : Prop :=
  ∃ P : Param, 100 * P.eps = 1/64 ∧
    ∀ t : Fin P.length → ℕ,
      (∀ i, P.Bad (sqTriple (t i))) → ¬ P.Spaced (fun i => sqTriple (t i))

theorem square_list : SquareList := by
  obtain ⟨P,hP,he,_⟩ := Param.choose (η := 1/64) (by norm_num) (by norm_num)
  refine ⟨P,he,?_⟩
  intro t
  exact Rational.assemble (integerObstruction_of_finiteObstruction finite_obstruction)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma
    P hP (fun i => sqTriple (t i))

theorem of_list (hs : SquareList) :
    ∀ᶠ t : ℕ in atTop, (t+2)^63 < radius t ^ 32 := by
  obtain ⟨P,he,hno⟩ := hs
  rw [eventually_atTop]
  by_contra! hu
  have step : ∀ s : Finset ℕ, (∀ t ∈ s, P.Bad (sqTriple t)) →
      ∃ y : ℕ, P.Bad (sqTriple y) ∧
        ∀ t ∈ s, P.scale.separation * (sqTriple t).H ≤ (sqTriple y).H := by
    intro s _
    obtain ⟨B,hB⟩ := (s.finite_toSet.image
      (fun t => P.scale.separation * (sqTriple t).H)).bddAbove
    let U := max ((P.k : ℝ)^3) B
    obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp U)
    obtain ⟨y,hy,hfail⟩ := hu L
    have hheight : U < (sqTriple y).H := by
      have hLy : L ≤ (sqTriple y).c :=
        hy.trans ((show y ≤ y+2 by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))
      exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (sqTriple y).cpos)).2
        (hL.trans_le (by exact_mod_cast hLy))
    refine ⟨y,⟨le_trans (le_max_left ..) hheight.le, ?_⟩,?_⟩
    · rw [he]
      exact small_log hfail
    · intro t ht
      exact le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hheight.le)
  obtain ⟨t,hbad,hspace⟩ := exists_seq_of_forall_finset_exists
    (fun y => P.Bad (sqTriple y))
    (fun x y => P.scale.separation * (sqTriple x).H ≤ (sqTriple y).H) step
  exact hno (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)

theorem strong : ∀ᶠ t : ℕ in atTop, (t+2)^63 < radius t ^ 32 :=
  of_list square_list

end E137Proof.Square64

namespace E137Proof.Pairs
open Filter E137Proof.Elementary

theorem many_of_input (hi : Input) : Uniform := by
  filter_upwards [Pairs.low,Pairs.high hi,eventually_ge_atTop (2^5)] with n hlo hhi hn
  intro m hm k hk
  by_cases h : m^4 < n^13
  · exact hlo m hm h k hk
  have hmn : n ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    exact (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 13)).trans (le_of_not_gt h)
  have hkn : 5*(64*k) ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hn _).trans hk
  have hw := hhi m hmn (le_of_not_gt h)
  exact from_witness_rows (by omega)

theorem many : Uniform := many_of_input Square64.strong

theorem solution : Goal := fixed_of_uniform many

end E137Proof.Pairs

#print axioms E137Proof.Square64.square_list
#print axioms E137Proof.Square64.of_list
#print axioms E137Proof.Square64.strong
#print axioms E137Proof.Pairs.many_of_input
#print axioms E137Proof.Pairs.many
#print axioms E137Proof.Pairs.solution
