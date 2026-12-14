import CubicLow137
import CubicHigh137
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
# Only consecutive values from one cubic identity

The proof uses a single defect (1/30) and the family indexed by t.
The reduction to a separated list adapts the argument in OpenAI,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/ABC/Rational/{Deduction,Reduction}.lean (Apache-2.0).
-/

namespace E137Proof.Cubic
open Filter OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational
open E137Proof.Elementary

def tri (t : ℕ) : Triple where
  a := 1
  b := B t
  c := C t
  apos := by decide
  ab := by unfold B; exact Nat.succ_le_of_lt (by positivity)
  add := identity t
  cop := Nat.coprime_one_left _

lemma small_log {t : ℕ}
    (h : UniqueFactorizationMonoid.radical (B t * C t) ^ 30 ≤ C t ^ 29) :
    (tri t).R ≤ (1-1/30) * (tri t).H := by
  have hr : 0 < UniqueFactorizationMonoid.radical (B t * C t) := Nat.radical_pos _
  have hh := Real.log_le_log
    (by positivity : (0:ℝ) < ((UniqueFactorizationMonoid.radical (B t * C t) : ℕ) : ℝ)^30)
    (by exact_mod_cast h :
      ((UniqueFactorizationMonoid.radical (B t * C t) : ℕ) : ℝ)^30 ≤ (C t : ℝ)^29)
  rw [Real.log_pow,Real.log_pow,Nat.radical_eq_prod_primeFactors] at hh
  unfold Triple.R Triple.H radical
  change Real.log (((1 * B t * C t).primeFactors.prod id : ℕ) : ℝ) ≤
    (1-1/30) * Real.log (C t : ℝ)
  rw [one_mul]
  push_cast at hh ⊢
  change Real.log (∏ i ∈ (B t * C t).primeFactors, (i : ℝ)) ≤
    (1-1/30) * Real.log (C t : ℝ)
  linarith only [hh]

def CubicList : Prop :=
  ∃ P : Param, 100 * P.eps = 1/30 ∧
    ∀ t : Fin P.length → ℕ,
      (∀ i, P.Bad (tri (t i))) → ¬ P.Spaced (fun i => tri (t i))

theorem cubic_list : CubicList := by
  obtain ⟨P,hP,he,_⟩ := Param.choose (η := 1/30) (by norm_num) (by norm_num)
  refine ⟨P,he,?_⟩
  intro t
  exact Rational.assemble (integerObstruction_of_finiteObstruction finite_obstruction)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma P hP (fun i => tri (t i))

theorem of_list (hs : CubicList) : Input := by
  obtain ⟨P,he,hno⟩ := hs
  unfold Input
  rw [eventually_atTop]
  by_contra! hu
  have step : ∀ s : Finset ℕ, (∀ t ∈ s, P.Bad (tri t)) →
      ∃ y : ℕ, P.Bad (tri y) ∧
        ∀ t ∈ s, P.scale.separation * (tri t).H ≤ (tri y).H := by
    intro s _
    obtain ⟨B,hB⟩ := (s.finite_toSet.image
      (fun t => P.scale.separation * (tri t).H)).bddAbove
    let U := max ((P.k : ℝ)^3) B
    obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp U)
    obtain ⟨y,hy,hfail⟩ := hu L
    have hheight : U < (tri y).H := by
      have hLy : L ≤ (tri y).c :=
        hy.trans ((show y ≤ y+1 by omega).trans
          ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
            (Nat.le_mul_of_pos_right _ (show 0 < 2*y+5 by omega))))
      exact (Real.lt_log_iff_exp_lt (by exact_mod_cast (tri y).cpos)).2
        (hL.trans_le (by exact_mod_cast hLy))
    refine ⟨y,⟨le_trans (le_max_left ..) hheight.le, ?_⟩,?_⟩
    · rw [he]
      exact small_log hfail.le
    · intro t ht
      exact le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hheight.le)
  obtain ⟨t,hbad,hspace⟩ := exists_seq_of_forall_finset_exists
    (fun y => P.Bad (tri y))
    (fun x y => P.scale.separation * (tri x).H ≤ (tri y).H) step
  exact hno (fun i => t i.val) (fun i => hbad i.val)
    (fun i j => hspace i.val j.val)

theorem many_of_input (hi : Input) : Uniform := by
  filter_upwards [Cubic.low,Cubic.high hi,eventually_ge_atTop 2] with n hlo hhi hn
  intro m hm k hk
  by_cases h : m^2 < n^5
  · exact hlo m hm h k hk
  have hmn : n ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5)).trans (le_of_not_gt h)
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hn (64*k)).trans hk)
  have hw := hhi m hmn (le_of_not_gt h)
  exact from_witness_rows (by omega)

theorem many : Uniform := many_of_input (of_list cubic_list)

theorem solution : Goal := fixed_of_uniform many

end E137Proof.Cubic

#print axioms E137Proof.Cubic.cubic_list
#print axioms E137Proof.Cubic.of_list
#print axioms E137Proof.Cubic.many
#print axioms E137Proof.Cubic.solution
