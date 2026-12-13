import Conclusions137
import Positions137

/-!
# Combined audit

The statements with matched terms strengthen the original conclusion.
For SeparatedFrom a n k both the k primes and the k terms on which
they occur are distinct. Taking a = 1 gives the exact offset convention
of the target, a = 0 includes products starting with 1.
-/

namespace E137Proof.Sharp
open Filter Real E137Proof.Elementary
open scoped Topology

theorem zero_asymptotic :
    Tendsto (fun n : ℕ => (minimumAll n : ℝ) * log n / n) atTop (𝓝 (1/2:ℝ)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    filter_upwards [band_lower ha,(tendsto_order.mp asymptotic).1 a ha,eventually_ge_atTop 1]
      with n hl hw hn
    have hnr : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    change a < (minimumAll n:ℝ)*log n/n
    rcases le_total (count 0 n) (worst n) with h|h
    · rw [minimumAll,min_eq_left h,lt_div_iff₀ hnr]
      exact hl 0 (by omega)
    rw [minimumAll,min_eq_right h]
    exact hw
  · intro a ha
    filter_upwards [(tendsto_order.mp asymptotic).2 a ha,eventually_ge_atTop 1] with n hw hn
    refine lt_of_le_of_lt ?_ hw
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
    change (minimumAll n:ℝ)*log n/n ≤ (worst n:ℝ)*log n/n
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (log_nonneg hnR))
      (Nat.cast_nonneg _)

theorem separated_every_length :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ,
      (SeparatedFrom 1 n k ↔ ram k ≤ n+1) ∧ (SeparatedFrom 0 n k ↔ ram k ≤ n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp separated_from
  filter_upwards [every_length,eventually_ge_atTop (N+3)] with k h hk
  intro n
  have hR := k_le_ram k
  constructor
  · refine ⟨fun hs => (h n).1.mp (fun m hm => separated_implies (hs m hm)),?_⟩
    intro hr
    exact (hN n (by omega) 1 (by omega) k).mpr (fun m hm => (h n).1.mpr hr m hm)
  · refine ⟨fun hs => (h n).2.mp (fun m => separated_implies (hs m (by omega))),?_⟩
    intro hr
    exact (hN n (by omega) 0 (by omega) k).mpr (fun m _ => (h n).2.mpr hr m)

theorem positioned (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, Separated m n k := by
  filter_upwards [all_eventually OAI.NumberTheory.ABC.abc,separated_from,
    eventually_ge_atTop (ram k)] with n h hs hn
  exact fun m => (hs 0 (by omega) k).mpr (fun a _ => (h k).mpr hn a) m (by omega)

end E137Proof.Sharp

#print axioms OAI.NumberTheory.ABC.abc
#print axioms Erdos137.erdos_137.variants.multiple_powerful_factors
#print axioms E137Proof.Elementary.solution
#print axioms E137Proof.Elementary.many
#print axioms E137Proof.Elementary.many_high
#print axioms E137Proof.first_route_step
#print axioms E137Proof.third_route_step
#print axioms E137Proof.Sharp.expanded
#print axioms E137Proof.Sharp.minimizing_offsets
#print axioms E137Proof.Sharp.loss_bound
#print axioms E137Proof.Sharp.ram_value
#print axioms E137Proof.Sharp.ram_strict
#print axioms E137Proof.Sharp.minima
#print axioms E137Proof.Sharp.every_length
#print axioms E137Proof.Sharp.least_lengths
#print axioms E137Proof.Sharp.inclusive_solution
#print axioms E137Proof.Sharp.inclusive_threshold
#print axioms E137Proof.Sharp.sharp_obstruction
#print axioms E137Proof.Sharp.from_lower
#print axioms E137Proof.Sharp.all_cutoffs
#print axioms E137Proof.Sharp.all_local
#print axioms E137Proof.Sharp.exact_from
#print axioms E137Proof.Sharp.all_minima
#print axioms E137Proof.Sharp.separated_iff
#print axioms E137Proof.Sharp.separated_many
#print axioms E137Proof.Sharp.separated_from
#print axioms E137Proof.Sharp.separated_thresholds
#print axioms E137Proof.Sharp.zero_asymptotic
#print axioms E137Proof.Sharp.separated_every_length
#print axioms E137Proof.Sharp.positioned
