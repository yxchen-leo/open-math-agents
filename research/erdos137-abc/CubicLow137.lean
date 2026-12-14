import SixRatio137

/-!
# Large prime squares up to height n^(5/2)

If p > n and p²d lies in the interval, d identifies p. The quotient
is small enough to be covered by the slack in the binomial argument.
This part is independent of any radical estimate or prime number theorem.
-/

namespace E137Proof.Cubic
open Finset Filter E137Proof.Elementary
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

lemma gap {p q n d : ℕ} (hp : n < p) (hpq : p < q) (hd : 0 < d) :
    p^2*d+n < q^2*d := by
  calc
    _ < (p^2+n+1)*d := by
      rw [add_mul,add_mul,one_mul]
      have : n ≤ n*d := Nat.le_mul_of_pos_right _ hd
      omega
    _ ≤ q^2*d := Nat.mul_le_mul_right d (by nlinarith)

lemma quotient_count {m n : ℕ} (hn : 0 < n) (s : Finset ℕ)
    (hall : ∀ p ∈ s, n < p ∧ ∃ x ∈ Ioc m (m+n), p^2 ∣ x) :
    s.card ≤ (m+n)/n^2 := by
  have ex : ∀ p ∈ s, ∃ d, p^2*d ∈ Ioc m (m+n) := by
    intro p hp
    obtain ⟨x,hx,d,rfl⟩ := (hall p hp).2
    exact ⟨d,hx⟩
  choose! f hf using ex
  have lo : ∀ p ∈ s, 0 < f p := by
    intro p hp
    have h := (mem_Ioc.mp (hf p hp)).1
    exact Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at h; omega)
  have ne : ∀ p ∈ s, ∀ q ∈ s, p < q → f p ≠ f q := by
    intro p hp q hq hlt e
    have a := gap (hall p hp).1 hlt (lo p hp)
    have b := (mem_Ioc.mp (hf p hp)).1
    have c := (mem_Ioc.mp (hf q hq)).2
    rw [←e] at c
    omega
  calc
    s.card ≤ (Ioc 0 ((m+n)/n^2)).card := by
      apply card_le_card_of_injOn f
      · intro p hp
        refine mem_Ioc.mpr ⟨lo p hp,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
        rw [mul_comm]
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hall p hp).1.le _)).trans
          (mem_Ioc.mp (hf p hp)).2
      · intro p hp q hq he
        exact le_antisymm (le_of_not_gt fun h => ne _ hq _ hp h he.symm)
          (le_of_not_gt fun h => ne _ hp _ hq h he)
    _ = _ := by rw [Nat.card_Ioc,Nat.sub_zero]

lemma quotient_small {m n : ℕ} (hn : 0 < n) (hl : n ≤ m) (hu : m^2 < n^5) :
    2*((m+n)/n^2) ≤ small n := by
  let d := (m+n)/n^2
  have h : d*n^2 ≤ m+n := Nat.div_mul_le_self _ _
  have he : d^2*n^4 ≤ (4*n)*n^4 := calc
    _ = (d*n^2)^2 := by ring
    _ ≤ (2*m)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 4*m^2 := by ring
    _ ≤ 4*n^5 := Nat.mul_le_mul_left _ hu.le
    _ = _ := by ring
  have hd : d^2 ≤ 4*n := Nat.le_of_mul_le_mul_right he (by positivity)
  apply Nat.le_sqrt'.mpr
  change (2*d)^2 ≤ 1024*n
  rw [mul_pow]
  norm_num
  omega

theorem low : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m^2 < n^5 →
    ∀ k : ℕ, n^(64*k) ≤ 2^n → HasPrimes m n k := by
  classical
  filter_upwards [Quartic.ratio_low,Quartic.ratio_supply,negligible,eventually_ge_atTop 2]
    with n hsmall hlarge hne hn
  intro m hm hu k hk
  by_cases hl : n ≤ m
  case neg => exact hsmall m hm (by nlinarith) k hk
  let d := (m+n)/n^2
  have hd : 2*d ≤ small n := quotient_small (by omega) hl hu
  have hk' : n^(32*(k+d)) ≤ 2^n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = n^(64*k)*n^(64*d) := by rw [←pow_add,←pow_mul]; congr 1; ring
      _ ≤ 2^n * 2^n := Nat.mul_le_mul hk
        ((Nat.pow_le_pow_right (by omega) (show 64*d ≤ 32*(small n+1) by omega)).trans hne.le)
      _ = _ := (sq _).symm
  let s := tailFactors (m+n) n
  let bad := s.filter (fun p => ∃ x ∈ Ioc m (m+n), p^2 ∣ x)
  have hbad : bad.card ≤ d := by
    apply quotient_count (by omega)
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

end E137Proof.Cubic

#print axioms E137Proof.Cubic.quotient_count
#print axioms E137Proof.Cubic.quotient_small
#print axioms E137Proof.Cubic.low
