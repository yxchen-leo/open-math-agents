import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A logarithmic lower bound for every positive integral exponent
Source: https://mathoverflow.net/questions/94143
Proposed general statement by @yxchen-leo with Codex (GPT-6).
-/
namespace OMA.S_mo_94143

theorem main : ∀ s : ℕ, 1 ≤ s →
    Summable (fun k : ℕ => ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2:ℝ)⁻¹ ^ l)^s)) ∧
    Real.log s / Real.log 2 + 1/2 ≤
      ∑' k : ℕ, ∏ l ∈ Finset.Icc 1 k, (1 - (1 - (2:ℝ)⁻¹ ^ l)^s) := by sorry

end OMA.S_mo_94143
