import Uniform

/-!
# A proof of the single missing step on route R1

The quantitative bound above the square threshold also works on a
subinterval. Removing all primes up to b costs at most π(b) witnesses.
-/

namespace E137Proof.Short
open Finset Filter
open E137Proof.Elementary

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H1.lean#L8890-L8904 (via LTS Wiki)
lemma sparse_primes (M : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, M * Nat.primeCounting n ≤ n := by
  have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hpc := hcast.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop ((M : ℝ)*(Real.log 4+1))
  filter_upwards [hpc,hlog,Filter.eventually_ge_atTop 2] with n hp hl hn
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  change (M : ℝ)*(Real.log 4+1) ≤ Real.log (n : ℝ) at hl
  change (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) ≤ (Real.log 4+1) * n / Real.log n at hp
  rw [Nat.floor_natCast] at hp
  have hp' := (le_div_iff₀ hlogpos).mp hp
  have hlt := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (Nat.primeCounting n) : (0:ℝ) ≤ _)
  have hpos : 0 < Real.log 4+1 := by positivity
  exact_mod_cast (le_of_mul_le_mul_right (a := Real.log 4+1) (b := (M : ℝ)*Nat.primeCounting n)
    (c := (n : ℝ)) (by nlinarith only [hp',hlt]) hpos)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R1.lean (via LTS Wiki)
-- @FelixDou, hypothesis H2.
def HighShort : Prop :=
  ∀ a : ℕ, 0 < a → ∀ᶠ b in Filter.atTop, ∀ t : ℕ, b ≤ t → b ^ 2 < t + b / a →
    ∃ x p : ℕ, t < x ∧ x ≤ t + b / a ∧ b < p ∧ p.Prime ∧ p ∣ x ∧ ¬ p ^ 2 ∣ x

lemma beyond (habc : FiniteABC) : ∀ᶠ n : ℕ in atTop, ∀ m b : ℕ,
    n^2 < m+n → 5 * Nat.primeCounting b < n →
      ∃ x p : ℕ, m < x ∧ x ≤ m+n ∧ b < p ∧ p.Prime ∧ p ∣ x ∧ ¬p^2 ∣ x := by
  filter_upwards [high habc] with n hn
  intro m b hm hb
  have hW := hn m hm
  obtain ⟨P,hP,hp⟩ := from_witness_rows
    (le_rfl : (witnessRows m n).card ≤ (witnessRows m n).card)
  have hsub : ¬ P ⊆ Nat.primesLE b := by
    intro h
    have hc := card_le_card h
    rw [Nat.primesLE_card_eq_primeCounting] at hc
    omega
  obtain ⟨p,hi,ho⟩ := not_subset.mp hsub
  obtain ⟨hp,hd,h2⟩ := hp p hi
  have hl : b < p := lt_of_not_ge fun h => ho (Nat.mem_primesLE.mpr ⟨h,hp⟩)
  obtain ⟨x,hx,hpx⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp hd
  exact ⟨x,p,(mem_Ioc.mp hx).1,(mem_Ioc.mp hx).2,hl,hp,hpx,fun h =>
    h2 (dvd_trans h (dvd_prod_of_mem (fun i : ℕ => i) hx))⟩

theorem step (habc : FiniteABC) : HighShort := by
  intro a ha
  obtain ⟨L,hL⟩ := eventually_atTop.mp (beyond habc)
  filter_upwards [sparse_primes (a*6),eventually_ge_atTop ((L+1)*a)] with b hb hn
  intro t _ ht
  have hn' : L+1 ≤ b/a := (Nat.le_div_iff_mul_le ha).mpr hn
  have hp : 6*Nat.primeCounting b ≤ b/a := by
    rw [Nat.le_div_iff_mul_le ha]
    rwa [mul_comm _ a,←mul_assoc]
  exact hL (b/a) (by omega) t b
    ((Nat.pow_le_pow_left (Nat.div_le_self b a) _).trans_lt ht) (by omega)

end E137Proof.Short
