import ShiftBound137
import Inclusive137

/-!
# Exact thresholds when the admissible starting offset also varies

For all sufficiently large k, *simultaneously* for 0 ≤ 3a < R_k, the
smallest N which works at every length n ≥ N and every offset m ≥ a
is R_k - a. At n = N - 1 the first allowed offset already misses by
exactly one. For the minimum at a fixed length, the uniform formula
below allows a to approach n/2 up to a logarithmically shrinking margin.

See also S. Venkat, Corollary 4.2 (fixed proportional cutoffs),
https://hexagonmath.org/pdf/2611.00598v1.
-/

namespace E137Proof.Sharp
open Finset Filter Real E137Proof.Elementary

def From (a n k : ℕ) := ∀ m : ℕ, a ≤ m → HasPrimes m n k

noncomputable def worstFrom (a n : ℕ) :=
  sInf (Set.range (fun t : ℕ => count (a+t) n))

lemma from_iff {a n k : ℕ} : From a n k ↔ k ≤ worstFrom a n := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Nat.sInf_mem (Set.range_nonempty (fun t : ℕ => count (a+t) n))
    exact (count_lb (h (a+t) (by omega))).trans ht.le
  · intro h m hm
    apply count_iff.mpr
    exact h.trans (Nat.sInf_le ⟨m-a,by
      change count (a+(m-a)) n = _
      rw [show a+(m-a)=m by omega]⟩)

/-- A lower bound throughout the full range up to half of the length. -/
theorem from_lower :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 2*a ≤ n → ∀ k : ℕ, ram k ≤ a+n → From a n k := by
  filter_upwards [all_far] with n h
  intro a ha k hk m hm
  apply count_iff.mpr
  rcases le_total m n with h'|h'
  · exact ((ram_spec k).2 (m+n) (by omega)).trans (half_lower h')
  exact ((ram_spec k).2 (a+n) hk).trans (h a ha m h').le

/-- Lowering the asserted safe length by one gives an explicit counterexample. -/
theorem all_cutoffs :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ, 3*a < ram k →
      IsLeast {n : ℕ | ∀ t ≥ n, From a t k} (ram k - a) ∧
      count a (ram k - a - 1) = k - 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp from_lower
  filter_upwards [eventually_ge_atTop (2*N+3)] with k hk
  intro a ha
  have hr := k_le_ram k
  have hw : count a (ram k-a-1) = k-1 := by
    rw [eq_half (by omega),show a+(ram k-a-1)=ram k-1 by omega]
    exact previous_value (by omega)
  refine ⟨⟨?_,?_⟩,hw⟩
  · intro n hn
    exact hN n (by omega) a (by omega) k (by omega)
  · intro n hn
    by_contra! h
    have hh := count_lb (hn (ram k-a-1) (by omega) a le_rfl)
    omega

/-- Quantitative localization relative to each of the allowed starting offsets. -/
theorem all_local (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a m : ℕ, 2*a ≤ n → a ≤ m → count m n ≤ count a n →
      ((m:ℝ)-a)*(log n)^B ≤ ε*n := by
  filter_upwards [half_dips B hε,all_far] with n hd hf
  intro a m ha ham hc
  rw [eq_half ha] at hc
  have hm : m ≤ n := (lt_of_not_ge fun h => (hf a ha m h).not_ge hc).le
  have h := hd (a+n) (m+n) (by omega) (by omega) (by omega) ((half_lower hm).trans hc)
  push_cast at h
  rwa [add_sub_add_right_eq_sub] at h

theorem exact_from (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 2*a ≤ n →
      ε*n ≤ ((n:ℝ)-2*a)*(log n)^B →
      ∀ k : ℕ, From a n k ↔ ram k ≤ a+n := by
  filter_upwards [from_lower,half_dips B (by positivity : 0 < ε/2),eventually_ge_atTop 2]
    with n hl hd hn
  intro a ha hg k
  refine ⟨?_,hl a ha k⟩
  intro h
  apply (ram_le (by omega)).mpr
  intro u hu
  have hc := count_lb (h a le_rfl)
  rw [eq_half ha] at hc
  rcases le_total (halfCount (a+n)) (halfCount u) with he|he
  · exact hc.trans he
  have hs := hd (a+n) u (by omega) (by omega) hu he
  have hsmall : 2*(u-n) ≤ n := by
    have hnr : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hL : 0 < (log n)^B := pow_pos (log_pos (by linarith)) _
    apply le_of_not_gt
    intro hbad
    have hbad' : (3:ℝ)*n < 2*u := by exact_mod_cast (show 3*n < 2*u by omega)
    have hpos := mul_pos (sub_pos.mpr hbad') hL
    push_cast at hs
    linarith only [hs,hpos,hg]
  have hh := count_lb (h (u-n) (by omega))
  rwa [eq_half hsmall,Nat.sub_add_cancel (by omega : n ≤ u)] at hh

theorem all_minima (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, 2*a ≤ n →
      ε*n ≤ ((n:ℝ)-2*a)*(log n)^B → worstFrom a n = ramCount (a+n) := by
  filter_upwards [exact_from B hε] with n h
  intro a ha hg
  exact (ramCount_eq fun k => from_iff.symm.trans (h a ha hg k)).symm

end E137Proof.Sharp

#print axioms E137Proof.Sharp.inclusive_solution
#print axioms E137Proof.Sharp.inclusive_threshold
#print axioms E137Proof.Sharp.sharp_obstruction
#print axioms E137Proof.Sharp.from_lower
#print axioms E137Proof.Sharp.all_cutoffs
#print axioms E137Proof.Sharp.all_local
#print axioms E137Proof.Sharp.exact_from
#print axioms E137Proof.Sharp.all_minima
