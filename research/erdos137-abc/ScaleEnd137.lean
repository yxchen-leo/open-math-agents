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
import ExplicitHigh137
import Uniform

/-!
# One defect at one scale, sufficient for the seven-shift proof

Only defect 1/9 occurs here. The argument uses the finite-list ingredients
directly. The final theorem needs neither a prime number theorem nor the
general integer ABC theorem as an intermediate declaration.

The list selection, triple ordering and choice of inputs to assemble adapt
OpenAI's Rational/{Deduction,Reduction}.lean in openai/math
at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
-/

namespace E137Proof.OneScale

open Filter OAI.NumberTheory.ABC.Rational
open E137Proof.Elementary E137Proof.Explicit

def AtOneScale : Prop :=
  ∃ P : Param, 100 * P.eps = 1/9 ∧
    ∀ t : Fin P.length → Triple, (∀ i, P.Bad (t i)) → ¬ P.Spaced t

open OAI.NumberTheory.ABC in
theorem one_scale : AtOneScale := by
  obtain ⟨P,hP,he,_⟩ := Param.choose (η := 1/9) (by norm_num) (by norm_num)
  exact ⟨P,he,Rational.assemble (integerObstruction_of_finiteObstruction finite_obstruction)
    (Vanishing.target_of_aux_bad Count.auxBound Zero.badBound) probeLemma
    (residual_of_stability Vanishing.stability) splitLemma P hP⟩

theorem bounded (hs : AtOneScale) :
    ∃ B : ℝ, ∀ t : Triple, t.R ≤ (1-1/9) * t.H → t.H ≤ B := by
  obtain ⟨P,he,hno⟩ := hs
  by_contra! hu
  have step : ∀ s : Finset Triple, (∀ t ∈ s, P.Bad t) →
      ∃ y : Triple, P.Bad y ∧ ∀ t ∈ s, P.scale.separation * t.H ≤ y.H := by
    intro s _
    obtain ⟨B,hB⟩ := (s.finite_toSet.image (fun t => P.scale.separation * t.H)).bddAbove
    obtain ⟨y,hy,hy'⟩ := hu (max ((P.k : ℝ)^3) B)
    refine ⟨y,⟨le_trans (le_max_left ..) hy'.le, ?_⟩,?_⟩
    · rw [he]
      exact hy
    · intro t ht
      exact le_trans (hB (Set.mem_image_of_mem _ ht)) ((le_max_right ..).trans hy'.le)
  obtain ⟨t,hbad,hspace⟩ := exists_seq_of_forall_finset_exists P.Bad
    (fun x y => P.scale.separation * x.H ≤ y.H) step
  exact hno (fun i => t i.val) (fun i => hbad i.val) (fun i j => hspace i.val j.val)

theorem one_power : ∃ L, Control L := by
  obtain ⟨B,hB⟩ := bounded one_scale
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp B)
  refine ⟨L,?_⟩
  intro a b c hp hc
  rcases hp with ⟨ha,hb,hc0,hcop,hadd⟩
  obtain ⟨t,ht,hs⟩ : ∃ t : Triple, t.c = c ∧ t.a * t.b = a*b := by
    rcases le_total a b with h | h
    · exact ⟨⟨a,b,c,ha,h,hadd,hcop⟩,rfl,rfl⟩
    · exact ⟨⟨b,a,c,hb,h,(add_comm ..).trans hadd,hcop.symm⟩,rfl,mul_comm ..⟩
  have htB : B < t.H := by
    rw [Triple.H,ht]
    exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hc0)).2
      (hL.trans_le (by exact_mod_cast hc))
  have hh : (1-1/9) * t.H < t.R := lt_of_not_ge (fun h => htB.not_ge (hB t h))
  unfold Triple.H Triple.R at hh
  rw [ht,hs] at hh
  have hr : 0 < UniqueFactorizationMonoid.radical (a*b*c) := Nat.radical_pos _
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Nat.radical_eq_prod_primeFactors]
  change (1-1/9:ℝ) * Real.log c < Real.log ((((a*b*c).primeFactors.prod id : ℕ) : ℝ)) at hh
  change (64:ℝ) * Real.log c ≤ 72 * Real.log ((((a*b*c).primeFactors.prod id : ℕ) : ℝ))
  linarith only [hh]

theorem many : Uniform := by
  obtain ⟨L,hL⟩ := one_power
  filter_upwards [low,eventually_ge_atTop L,eventually_ge_atTop (2^2048),
    eventually_ge_atTop 2] with n hlo hl hbig hn
  intro m hm k hk
  by_cases h : m+n ≤ n^2
  · exact hlo m hm h k hk
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hn (64*k)).trans hk)
  have hw := rows_at hL hl hbig (lt_of_not_ge h)
  exact from_witness_rows (by omega)

theorem solution : Goal := fixed_of_uniform many

end E137Proof.OneScale
