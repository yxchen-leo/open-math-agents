import ThreeTerms
import Loss137
import OAI.NumberTheory.ABC.Main

/-!
# The square identity with the center as base

This proves H2 in @bennybuoy's proposed R2.H2.R2 with h = 1.
https://github.com/lefttosolve2/open-math-agents/pull/277120
A separate module lets us check the original imports of that proposal.
-/

namespace E137Proof.Consequences
open Filter Finset UniqueFactorizationMonoid
open E137Proof.Elementary E137Proof.Fold

theorem every_center : ∀ᶠ t : ℕ in atTop,
    (t+2)^7 < (∏ p ∈ ((t+1)*(t+2)*(t+3)).primeFactors, p)^4 := by
  obtain ⟨L,hL⟩ := abc_power OAI.NumberTheory.ABC.abc (by decide : 0 < 8)
  filter_upwards [eventually_gt_atTop L] with t ht
  have h : Primitive ((t+1)*(t+3)) 1 ((t+2)^2) :=
    ⟨by positivity,by decide,by positivity,Nat.coprime_one_right _,by ring⟩
  have ha := hL _ _ _ h (by nlinarith)
  have ef : radical ((t+1)*(t+3)*1*(t+2)^2) =
      radical ((t+1)*(t+2)*(t+3)) := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact E137Proof.factors t
  rw [ef,Nat.radical_eq_prod_primeFactors] at ha
  let R := ∏ p ∈ ((t+1)*(t+2)*(t+3)).primeFactors, p
  change (t+2)^7 < R^4
  by_contra! hb
  have hh : (t+2)^64 ≤ (t+2)^63 := calc
    _ = (((t+2)^2)^8)^4 := by rw [←pow_mul,←pow_mul]
    _ ≤ (R^9)^4 := Nat.pow_le_pow_left ha 4
    _ = (R^4)^9 := by rw [←pow_mul,←pow_mul]
    _ ≤ ((t+2)^7)^9 := Nat.pow_le_pow_left hb 9
    _ = _ := by rw [←pow_mul]
  exact (Nat.pow_lt_pow_right (by omega : 1 < t+2) (by decide : 63 < 64)).not_ge hh

theorem no_run : ∃ h : ℕ, ∀ᶠ t : ℕ in Filter.atTop, ∃ n ∈ Finset.Ioc t (t + h),
    (n + 1) ^ 7 < (∏ p ∈ (n * (n + 1) * (n + 2)).primeFactors, p) ^ 4 := by
  refine ⟨1,?_⟩
  filter_upwards [every_center] with t h
  exact ⟨t+1,mem_Ioc.mpr ⟨by omega,le_rfl⟩,h⟩

end E137Proof.Consequences
