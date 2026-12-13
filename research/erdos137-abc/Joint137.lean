import RowContent137
import Pell137

/-!
# Fixed width, arbitrary prescribed exceptions, and a sharp joint finiteness theorem

Here the length n is fixed first. For large m, at most two terms in
(m,m+n] lack a simple prime > n. Any prescribed pair can be exactly the
two exceptions for arbitrarily large m, even when the exceptions may use
every prime occurring once in the entire product.

For k positive the exceptional set of pairs (m,n) with n ≥ a for
separated witnesses is finite exactly when a ≥ k+2.
-/

namespace E137Proof.Fold

open Finset Filter E137Proof.Elementary E137Proof.Sharp

theorem fixed_mass (n r : ℕ) (hr : 2 < r) :
    ∀ᶠ m : ℕ in atTop, ∀ B H : ℕ, (4^B*H)^(3*r) < m^(r-2) →
      ((Ioc m (m+n)).filter fun x => mass B x ≤ H).card ≤ 2 :=
  two_exceptions OAI.NumberTheory.ABC.abc n r hr

theorem eventually_full (n : ℕ) :
    ∀ᶠ m : ℕ in atTop, n-2 ≤ (witnessRows m n).card ∧
      n-2 ≤ (occupied m n).card ∧ Separated m n (n-2) := by
  filter_upwards [fixed_width OAI.NumberTheory.ABC.abc n] with m h
  have hw : n-2 ≤ (witnessRows m n).card := by omega
  exact ⟨hw,hw.trans (card_le_card occupy),separated_rows hw⟩

theorem exact_pair {i j n : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ n) (T : ℕ) :
    ∃ m : ℕ, T ≤ m ∧ m+i ∉ occupied m n ∧ m+j ∉ occupied m n ∧
      (occupied m n).card = n-2 ∧ witnessRows m n = occupied m n ∧
      ∀ k : ℕ, Separated m n k ↔ k+2 ≤ n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_full n)
  obtain ⟨m,hm,hx,hy⟩ := prescribed hi hij hj (max N T)
  obtain ⟨hl,hr,_⟩ := hN m (by omega)
  have hc := le_antisymm (miss_two hi hij hj hx hy) hr
  have hs : witnessRows m n = occupied m n := eq_of_subset_of_card_le
    occupy (hc.le.trans hl)
  refine ⟨m,by omega,hx,hy,hc,hs,?_⟩
  intro k
  constructor
  · intro h
    have := separated_card h
    omega
  · intro hk
    exact separated_rows ((show k ≤ n-2 by omega).trans hl)

theorem fixed_separated {n k : ℕ} (hn : 2 ≤ n) :
    (∀ᶠ m : ℕ in atTop, Separated m n k) ↔ k+2 ≤ n := by
  constructor
  · intro h
    obtain ⟨T,hT⟩ := eventually_atTop.mp h
    obtain ⟨m,hm,_,_,_,_,he⟩ := exact_pair (by decide : 0<1) (by decide : 1<2) hn T
    exact (he k).mp (hT m hm)
  · intro h
    filter_upwards [eventually_full n] with m hm
    exact separated_rows ((show k ≤ n-2 by omega).trans hm.1)

lemma beyond_width (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, Separated m n k := by
  filter_upwards [separated_iff,all_eventually OAI.NumberTheory.ABC.abc,
    eventually_ge_atTop (5*k),eventually_ge_atTop (ram k)] with n hs h hn hr
  exact fun m => (hs m k hn).mpr ((h k).mpr hr m)

theorem joint_finite (k : ℕ) :
    {p : ℕ × ℕ | k+2 ≤ p.2 ∧ ¬Separated p.1 p.2 k}.Finite := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (beyond_width k)
  have hu : ∀ᶠ m : ℕ in atTop, ∀ n ∈ Set.Iio N, k+2 ≤ n → Separated m n k := by
    refine (eventually_all_finite (Set.finite_Iio N)).mpr ?_
    intro n _
    filter_upwards [eventually_full n] with m hm
    intro hn
    exact separated_rows ((show k ≤ n-2 by omega).trans hm.1)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hu
  refine ((Set.finite_Iio M).prod (Set.finite_Iio N)).subset ?_
  rintro ⟨m,n⟩ ⟨hn,he⟩
  change k+2 ≤ n at hn
  change ¬Separated m n k at he
  have ht : n < N := lt_of_not_ge fun hn' => he (hN n hn' m)
  exact ⟨lt_of_not_ge fun hm => he (hM m hm n ht hn),ht⟩

theorem joint_iff {k : ℕ} (hk : 0 < k) (a : ℕ) :
    {p : ℕ × ℕ | a ≤ p.2 ∧ ¬Separated p.1 p.2 k}.Finite ↔ k+2 ≤ a := by
  constructor
  · intro hf
    by_contra! ha
    obtain ⟨B,hB⟩ := (hf.image Prod.fst).bddAbove
    obtain ⟨m,hm,_,_,_,_,he⟩ := exact_pair (by decide : 0<1) (by decide : 1<2)
      (by omega : 2 ≤ k+1) (B+1)
    have hn : ¬Separated m (k+1) k := fun h => (by have := (he k).mp h;omega)
    have hb : m ≤ B := hB ⟨(m,k+1),⟨show a ≤ k+1 by omega,hn⟩,rfl⟩
    omega
  · intro ha
    exact (joint_finite k).subset (fun _ hp => ⟨ha.trans hp.1,hp.2⟩)

theorem ordinary_finite (k : ℕ) :
    {p : ℕ × ℕ | k+2 ≤ p.2 ∧ count p.1 p.2 < k}.Finite := by
  refine (joint_finite k).subset ?_
  intro p h
  exact ⟨h.1,fun he => h.2.not_ge (count_lb (separated_implies he))⟩

theorem powerful_finite :
    {p : ℕ × ℕ | 3 ≤ p.2 ∧
      ∀ q ∈ (block p.1 p.2).primeFactors, q^2 ∣ block p.1 p.2}.Finite := by
  refine (ordinary_finite 1).subset ?_
  rintro ⟨m,n⟩ ⟨hn,hh⟩
  refine ⟨hn,?_⟩
  change (simples m n).card < 1
  by_contra! hc
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (simples m n).card by omega)
  exact (mem_filter.mp hp).2 (hh p (mem_filter.mp hp).1)

end E137Proof.Fold

#print axioms E137Proof.Fold.fixed_mass
#print axioms E137Proof.Fold.eventually_full
#print axioms E137Proof.Fold.exact_pair
#print axioms E137Proof.Fold.fixed_separated
#print axioms E137Proof.Fold.joint_finite
#print axioms E137Proof.Fold.joint_iff
#print axioms E137Proof.Fold.ordinary_finite
#print axioms E137Proof.Fold.powerful_finite
