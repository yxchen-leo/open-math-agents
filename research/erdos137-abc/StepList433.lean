import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2
import Mathlib.RingTheory.Radical.NatInt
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
# The one remaining estimate at defect 2/5

The external input for the reduction in PR #280161 can be restricted to
one scale of lists of primitive triples with a^5 ≤ c. This application
imports neither ABC.Main nor Rational.Reduction nor Rational.Deduction.

The choice of ingredients and separated list argument adapt the Apache-2.0
proof in OpenAI openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/ABC/Rational/{Deduction,Reduction}.lean.
-/

namespace E137Proof.TripleStep
open Filter OAI.NumberTheory.ABC.Rational

def SmallList : Prop :=
  ∃ P : Param, 100 * P.eps = 2/5 ∧
    ∀ t : Fin P.length → Triple, (∀ i, (t i).a^5 ≤ (t i).c) →
      (∀ i, P.Bad (t i)) → ¬ P.Spaced t

open OAI.NumberTheory.ABC in
theorem small_list : SmallList := by
  obtain ⟨P,hP,he,_⟩ := Param.choose (η := 2/5) (by norm_num) (by norm_num)
  refine ⟨P,he,?_⟩
  intro t _
  exact Rational.assemble (integerObstruction_of_finiteObstruction finite_obstruction)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma P hP t

theorem bounded (hs : SmallList) :
    ∃ B : ℝ, ∀ t : Triple, t.a^5 ≤ t.c → t.R ≤ (1-2/5) * t.H → t.H ≤ B := by
  obtain ⟨P,he,hno⟩ := hs
  by_contra! hu
  let bad := fun t : Triple => t.a^5 ≤ t.c ∧ P.Bad t
  have step : ∀ s : Finset Triple, (∀ t ∈ s, bad t) →
      ∃ y : Triple, bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B,hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y,ha,hy,hy'⟩ := hu (max ((P.k : ℝ)^3) B)
    refine ⟨y,⟨ha,le_trans (le_max_left ..) hy'.le, ?_⟩,?_⟩
    · rw [he]
      exact hy
    · intro t ht
      exact le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hy'.le)
  obtain ⟨t,hbad,hspace⟩ := exists_seq_of_forall_finset_exists bad
    (fun x y => P.scale.separation * x.H ≤ y.H) step
  exact hno (fun i => t i.val) (fun i => (hbad i.val).1)
    (fun i => (hbad i.val).2) (fun i j => hspace i.val j.val)

theorem of_list (hlist : SmallList) :
    OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.H1 := by
  obtain ⟨B,hB⟩ := bounded hlist
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp B)
  unfold OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.H1
  filter_upwards [eventually_ge_atTop L] with c hc
  intro a b ha hb hcop he hs
  have hab : a ≤ b := by
    by_contra! hx
    have h2 : 2 ≤ a := by omega
    have hk : 2*a ≤ c := calc
      _ ≤ a*a := Nat.mul_le_mul_right _ h2
      _ = a^2 := (pow_two _).symm
      _ ≤ a^5 := Nat.pow_le_pow_right ha (by decide)
      _ ≤ _ := hs
    omega
  let t : Triple := ⟨a,b,c,ha,hab,he,hcop⟩
  have hc0 : 0 < c := by omega
  have htB : B < t.H :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast hc0 : (0:ℝ) < c)).2
      (hL.trans_le (by exact_mod_cast hc))
  have hh : (1-2/5) * t.H < t.R :=
    lt_of_not_ge (fun h => htB.not_ge (hB t hs h))
  unfold Triple.H Triple.R at hh
  have hr : 0 < UniqueFactorizationMonoid.radical (a*b*c) := Nat.radical_pos _
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Nat.radical_eq_prod_primeFactors]
  change (1-2/5:ℝ) * Real.log c < Real.log ((((a*b*c).primeFactors.prod id : ℕ) : ℝ)) at hh
  change (3:ℝ) * Real.log c ≤ 5 * Real.log ((((a*b*c).primeFactors.prod id : ℕ) : ℝ))
  linarith only [hh]

theorem bound : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.H1 :=
  of_list small_list

end E137Proof.TripleStep

#print axioms E137Proof.TripleStep.small_list
#print axioms E137Proof.TripleStep.of_list
#print axioms E137Proof.TripleStep.bound
