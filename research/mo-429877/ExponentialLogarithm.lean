import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence
import OAI.NumberTheory.Transcendence.Fields.Pair

/-!
# A reciprocal logarithm is transcendental over an exponential field

MathOverflow 429877, https://mathoverflow.net/questions/429877
Left to Solve, https://lefttosolve.com/p/mo-429877
Statement by @JeremyDevs, git blob da58bff21908c613cbc1cfe601b3f470dbc1106b.
Formal proof by yxchen-leo with OpenAI Codex.

The question and PRabahy's comment on lefttosolve2/open-math-agents
issue 273786 point out the implication from Schanuel. We use two more
specific results from OpenAI's openai/math at
0a7d702ba75db81ba09de7600adeefcd637588c1, LogAI and ExpOverLog.
-/

open OAI.NumberTheory.Transcendence IntermediateField

namespace MO429877

/-- For any nonzero algebraic beta and nonzero logarithm w of an
algebraic number, 1/w is transcendental over Qbar(exp(beta)). -/
theorem reciprocal (β : qbar) (hβ : β ≠ 0) (w : ℂ)
    (hw : w ≠ 0) (ha : Complex.exp w ∈ qbar) :
    Transcendental (adjoin qbar {Complex.exp β}) w⁻¹ := by
  have li : LinearIndependent ℚ (fun _ : Unit => w) :=
    linearIndependent_unique_iff.mpr hw
  have h := Exponential.LogAI.assembled Unit (fun _ => w) (fun _ => ha) li
  have hβw : AlgebraicIndependent qbar ![Complex.exp β, w] := by
    refine ai_pair_iff.mpr ⟨h.transcendental (), fun e => ?_⟩
    exact Exponential.ExpOverLog.assembled β hβ (e.mono_base
      (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem_logField ha))))
  exact fun e => (ai_pair_iff'.mp hβw).2 (IsAlgebraic.inv_iff.mp e)

end MO429877

theorem OMA.solution : ¬ ∃ a b : ℚ, (a : ℝ) + (b : ℝ) * Real.exp 1 = 1 / Real.log 2 := by
  rintro ⟨a,b,h⟩
  have hw : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'
  have ha : Complex.exp (Real.log 2) ∈ qbar := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    simp
  have ht := MO429877.reciprocal 1 one_ne_zero _ hw ha
  let F : IntermediateField qbar ℂ := adjoin qbar {Complex.exp 1}
  have he : Complex.exp 1 ∈ F := subset_adjoin qbar _ (Set.mem_singleton _)
  have eq : (a : ℂ) + b * Complex.exp 1 = (Real.log 2 : ℂ)⁻¹ := by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ratCast,
      Complex.ofReal_exp, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_inv, one_div]
      using congrArg Complex.ofReal h
  have hm : (Real.log 2 : ℂ)⁻¹ ∈ F := by
    rw [← eq]
    exact F.add_mem (SubfieldClass.ratCast_mem F a)
      (F.mul_mem (SubfieldClass.ratCast_mem F b) he)
  exact ht (isAlgebraic_algebraMap (A := ℂ) (⟨_,hm⟩ : F))
