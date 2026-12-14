import PairBound137
import Uniform

/-!
# The elementary part of the three-shift proof
-/

namespace E137Proof.Pairs
open Finset Filter E137Proof.Elementary
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

lemma slack : ∀ᶠ n : ℕ in atTop, n^(64*(8*T n^7)) ≤ 2^n := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventually_bound 16384)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (B^8)] with n hn hb
  obtain ⟨hl,hh⟩ := bounds_T hn
  have ht := (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp (hb.trans hl)
  apply (Nat.pow_le_pow_iff_left (by decide : 256 ≠ 0)).mp
  calc
    _ ≤ ((T n^8)^(64*(8*T n^7)))^256 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hl _) _
    _ = ((T n)^(64*16384))^(T n^7) := by
      simp only [←pow_mul]
      refine congrArg (fun e : ℕ => (T n)^e) ?_
      ring
    _ ≤ (2^(T n))^(T n^7) := Nat.pow_le_pow_left (hB _ ht) _
    _ = 2^(T n^8) := by rw [←pow_mul,show T n*T n^7=T n^8 by ring]
    _ ≤ 2^(256*n) := Nat.pow_le_pow_right (by decide) hh
    _ = _ := by rw [←pow_mul, mul_comm (256:ℕ) n]

theorem low : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m^4 < n^13 →
    ∀ k : ℕ, n^(64*k) ≤ 2^n → HasPrimes m n k := by
  classical
  filter_upwards [Quartic.ratio_low,Quartic.ratio_supply,slack,eventually_ge_atTop 2]
    with n hsmall hlarge hne hn
  intro m hm hu k hk
  by_cases hl : n ≤ m
  case neg => exact hsmall m hm (by nlinarith) k hk
  let d := 8*T n^7
  have hk' : n^(32*(k+d)) ≤ 2^n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = n^(64*k)*n^(64*d) := by
        rw [←pow_add,←pow_mul]
        refine congrArg (fun e : ℕ => n^e) ?_
        ring
      _ ≤ 2^n * 2^n := Nat.mul_le_mul hk
        hne
      _ = _ := (sq _).symm
  let s := tailFactors (m+n) n
  let bad := s.filter (fun p => ∃ x ∈ Ioc m (m+n), p^2 ∣ x)
  have hbad : bad.card ≤ d := by
    apply count (by omega) hl hu
    intro p hp
    obtain ⟨hs,hx⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hs).2,hx⟩
  have hsize : k+d ≤ s.card := hlarge (m+n) (by omega) _ hk'
  have hc : k ≤ (s \ bad).card := by
    rw [card_sdiff_of_subset (show bad ⊆ s from filter_subset _ _)]
    omega
  obtain ⟨W,hW,hw⟩ := exists_subset_card_eq hc
  refine ⟨W,hw,?_⟩
  intro p hp
  obtain ⟨hs,hb⟩ := mem_sdiff.mp (hW hp)
  have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1
  have hnp : n < p := (mem_filter.mp hs).2
  obtain ⟨x,hx,hpx⟩ := member_term hs
  exact ⟨hpr,transfer_factor (Or.inl hnp.le) hx hpr hpx
    (fun he => hb (mem_filter.mpr ⟨hs,x,hx,he⟩))⟩

end E137Proof.Pairs

#print axioms E137Proof.Pairs.slack
#print axioms E137Proof.Pairs.low
