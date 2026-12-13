import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3
import Mathlib.NumberTheory.Pell
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-
# Large offsets in Erdős 137 and simultaneous Pell divisibilities

For z(z+1) = D h² with D squarefree, the point (2z+1, 2h) comes from
a positive power of the fundamental integral solution of X² - D Y² = 1.
The divisibilities below concern the ordinate of the fundamental solution
itself. Primes dividing the exponent of the power could otherwise account
for divisibility of the ordinate of the point. In addition to p and q
dividing the fundamental ordinate, its greatest common divisor with D
must be at least D / z^(1/J). This is expressed without real powers
using the multiplier r.

The first step counts pairs (x,d) using a finite, possibly very large,
set of scales d. The second asks for sparsity when one prime serves
several different scales of the same x. The pigeonhole argument only
needs sparsity for one choice of the number of scales and the exponent.
An estimate averaged over the starting point would not suffice.

The third step covers the complementary polynomial range. It asks for
a quantitative lower bound in a short band above n, using the method
of the merged R2.H1 proof. Separating this range makes the incidence
bound independent of any form of the prime number theorem.
-/

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3_H2_R1

open Finset Filter Pell Pell.Solution₁

/-- At high offsets either linearly many primes have multiplicity one, or
the mean number of suitable scales per row exceeds any prescribed K.
The scale set may depend on the row, while its bound M is uniform in
both the starting point and the length. -/
def H1 : Prop :=
  ∀ K J : ℕ, 0 < J → ∃ M E L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n^E ≤ m →
    (∃ P : Finset ℕ, n ≤ L*P.card ∧ ∀ p ∈ P, p.Prime ∧
      p ∣ ∏ x ∈ Ioc m (m+n), x ∧ ¬ p^2 ∣ ∏ x ∈ Ioc m (m+n), x) ∨
    (n ≤ m ∧ ∃ F : ℕ → Finset ℕ, (K+1)*n < ∑ x ∈ Ioc m (m+n), (F x).card ∧
      ∀ x ∈ Ioc m (m+n), F x ⊆ Icc 1 M ∧ ∃ p : ℕ, ∀ d ∈ F x,
        let z := x/d
        d ∣ x ∧ x+d ≤ m+n ∧ n < p ∧ p.Prime ∧ p^3 ∣ z ∧
        ∃ q D h : ℕ, n < q ∧ q.Prime ∧ p ≠ q ∧ q^3 ∣ z+1 ∧
          Squarefree D ∧ z*(z+1) = D*h^2 ∧ D^(3*J) ≤ z^(2*J+1) ∧ p*q ∣ D ∧
          ∃ f : Solution₁ (D:ℤ), IsFundamental f ∧ ((p*q:ℕ):ℤ) ∣ f.y ∧
            (∃ r : ℕ, 0 < r ∧ r^J ≤ z ∧ (D:ℤ) ∣ (r:ℤ)*f.y) ∧
            ∃ i : ℕ, 0 < i ∧ (f^i).x = 2*(z:ℤ)+1 ∧ (f^i).y = 2*(h:ℤ))

/-- The arithmetic question. For some fixed K and J, any K prescribed
positive scales should have density zero in long intervals above a
fixed polynomial height. The prime p can vary from row to row but
must be the same at every scale of a given row. -/
def H2 : Prop :=
  ∃ K J : ℕ, 0 < K ∧ 0 < J ∧ ∀ M C : ℕ, ∃ E : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, n^E ≤ m → ∀ S : Finset ℕ, S ⊆ Icc 1 M → S.card = K →
    ∀ W : Finset ℕ, W ⊆ Ioc m (m+n) →
      (∀ x ∈ W, ∃ p : ℕ, ∀ d ∈ S,
        let z := x/d
        d ∣ x ∧ x+d ≤ m+n ∧ n < p ∧ p.Prime ∧ p^3 ∣ z ∧
        ∃ q D h : ℕ, n < q ∧ q.Prime ∧ p ≠ q ∧ q^3 ∣ z+1 ∧
          Squarefree D ∧ z*(z+1) = D*h^2 ∧ D^(3*J) ≤ z^(2*J+1) ∧ p*q ∣ D ∧
          ∃ f : Solution₁ (D:ℤ), IsFundamental f ∧ ((p*q:ℕ):ℤ) ∣ f.y ∧
            (∃ r : ℕ, 0 < r ∧ r^J ≤ z ∧ (D:ℤ) ∣ (r:ℤ)*f.y) ∧
            ∃ i : ℕ, 0 < i ∧ (f^i).x = 2*(z:ℤ)+1 ∧ (f^i).y = 2*(h:ℤ)) →
      C*W.card ≤ n

/-- A logarithmically short band contains many primes of multiplicity one
in every interval whose right endpoint lies in this polynomial range. -/
def H3 : Prop :=
  ∀ D : ℕ, ∃ B : ℕ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n^3 ≤ m+n → m+n ≤ n^D →
    ∃ P : Finset ℕ, (n:ℝ) ≤ 5*(P.card:ℝ)*(Real.log n)^(B+1) ∧
      ∀ p ∈ P, n < p ∧ (p:ℝ) ≤ n + (n:ℝ)/(Real.log n)^B ∧ p.Prime ∧
        p ∣ ∏ x ∈ Ioc m (m+n), x ∧ ¬ p^2 ∣ ∏ x ∈ Ioc m (m+n), x

open Real in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4dd8ddf8b48e44ef01dc2e628e28e84c4287d852/proofs/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H1.lean#L9301-L9311 (via LTS Wiki)
lemma log_power_small (A : ℕ) (C : ℝ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (log (n:ℝ))^A ≤ n := by
  have h := (isLittleO_log_rpow_rpow_atTop (A:ℝ) (by norm_num : (0:ℝ)<1)).bound (inv_pos.mpr hC)
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hc.eventually h,eventually_ge_atTop 1] with n hn hn1
  change ‖(log (n:ℝ))^(A:ℝ)‖ ≤ C⁻¹*‖(n:ℝ)^(1:ℝ)‖ at hn
  have hl : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn1)
  rw [rpow_natCast,rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hn
  have hh := mul_le_mul_of_nonneg_left hn hC.le
  rwa [←mul_assoc,mul_inv_cancel₀ hC.ne',one_mul] at hh

lemma select_primes {m n k : ℕ} {P : Finset ℕ} (h : k ≤ P.card)
    (hp : ∀ p ∈ P, p.Prime ∧ p ∣ ∏ x ∈ Ioc m (m+n), x ∧ ¬ p^2 ∣ ∏ x ∈ Ioc m (m+n), x) :
    ∃ Q : Finset ℕ, Q.card = k ∧ ∀ p ∈ Q, p.Prime ∧
      p ∣ ∏ x ∈ Ioc m (m+n), x ∧ ¬ p^2 ∣ ∏ x ∈ Ioc m (m+n), x := by
  obtain ⟨Q,hQ,hk⟩ := exists_subset_card_eq h
  exact ⟨Q,hk,fun p h => hp p (hQ h)⟩

/-- A fixed subset of K scales occurs on a positive proportion of rows. -/
lemma common_scales {U D : Finset ℕ} {K : ℕ} (F : ℕ → Finset ℕ)
    (hs : ∀ x ∈ U, F x ⊆ D) (ht : (K+1)*U.card < ∑ x ∈ U, (F x).card) :
    ∃ S ⊆ D, S.card = K ∧ ∃ W ⊆ U, U.card < D.card*D.powerset.card*W.card ∧
      ∀ x ∈ W, S ⊆ F x := by
  classical
  let B := U.filter (fun x => K ≤ (F x).card)
  let L := D.powerset.filter (fun S => S.card = K)
  let rows := fun S : Finset ℕ => U.filter (fun x => S ⊆ F x)
  have hc : B ⊆ L.biUnion rows := by
    intro x h
    obtain ⟨hx,hk⟩ := mem_filter.mp h
    obtain ⟨S,hS,he⟩ := exists_subset_card_eq hk
    have hl : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (hS.trans (hs x hx)),he⟩
    exact mem_biUnion.mpr ⟨S,hl,mem_filter.mpr ⟨hx,hS⟩⟩
  have hb : U.card < D.card*B.card := by
    have hsum : (∑ x ∈ U, (F x).card) ≤
        ∑ x ∈ U, (K + if K ≤ (F x).card then D.card else 0) := by
      apply sum_le_sum
      intro x hx
      have hh := card_le_card (hs x hx)
      split <;> omega
    rw [sum_add_distrib,sum_const,← sum_filter,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      mul_comm _ K,mul_comm _ D.card] at hsum
    rw [add_mul,one_mul] at ht
    change _ ≤ K*U.card+D.card*B.card at hsum
    omega
  have hcard := (card_le_card hc).trans card_biUnion_le
  have h1 := hb.trans_le (Nat.mul_le_mul_left _ hcard)
  rw [mul_sum] at h1
  by_contra hb'
  have hu : ∀ S ∈ L, D.card*D.powerset.card*(rows S).card ≤ U.card := by
    intro S h
    obtain ⟨hS,hk⟩ := mem_filter.mp h
    exact le_of_not_gt fun hh => hb' ⟨S,mem_powerset.mp hS,hk,rows S,filter_subset _ _,hh,
      fun x hx => (mem_filter.mp hx).2⟩
  have hv : D.powerset.card * (∑ S ∈ L, D.card*(rows S).card) ≤
      D.powerset.card*U.card := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _S ∈ L, U.card := by
        apply sum_le_sum
        intro S h
        rw [mul_left_comm,← mul_assoc]
        exact hu S h
      _ = L.card*U.card := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_filter_le _ _)
  have hp : 0 < D.powerset.card := by rw [card_powerset]; positivity
  exact h1.not_ge (Nat.le_of_mul_le_mul_left hv hp)

theorem main : H1 → H2 → H3 → OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3.H2 := by
  rintro h1 ⟨K,J,_,hJ,h2⟩ h3 k
  obtain ⟨M,E,L,hM⟩ := h1 K J hJ
  let D := Icc 1 M
  obtain ⟨G,hG⟩ := h2 M (D.card*D.powerset.card)
  let F := E+G+1
  obtain ⟨B,_,hB⟩ := h3 (F+1)
  have hc : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hM,hG,hB,log_power_small (B+1) (5*((k:ℝ)+1)) (by positivity),
    (Real.tendsto_log_atTop.comp hc).eventually_ge_atTop 1,
    eventually_ge_atTop (L*k+2)] with n h hn hb hlog hl hn0
  intro m _hm T ht
  have hn2 : 2 ≤ n := by omega
  by_cases hm : m ≤ n^F
  · have hlo : n^3 ≤ m+n := by
      have hT : 4*n ≤ T := le_max_left _ _
      have hh := Nat.mul_le_mul_left n (Nat.pow_le_pow_left hT 2)
      nlinarith only [hh,ht]
    have hhi : m+n ≤ n^(F+1) := by
      have hle : n ≤ n^F := Nat.le_self_pow (by unfold F; omega) n
      rw [pow_succ]
      nlinarith only [hm,hle,Nat.mul_le_mul_left (n^F) hn2]
    obtain ⟨P,hP,hp⟩ := hb m hlo hhi
    have hk : k ≤ P.card := by
      change 1 ≤ Real.log (n:ℝ) at hl
      have hpw : 0 < (Real.log n)^(B+1) := by positivity
      have ha := le_of_mul_le_mul_right (hlog.trans hP) hpw
      exact_mod_cast (show (k:ℝ) ≤ P.card by linarith)
    exact select_primes hk (fun p h => (hp p h).2.2)
  have he : n^E ≤ m := (Nat.pow_le_pow_right (by omega : 0 < n)
    (show E ≤ F by unfold F; omega)).trans (le_of_not_ge hm)
  have hg : n^G ≤ m := (Nat.pow_le_pow_right (by omega : 0 < n)
    (show G ≤ F by unfold F; omega)).trans (le_of_not_ge hm)
  rcases h m he with ⟨P,hP,hp⟩ | ⟨_,R,hR,hx⟩
  · apply select_primes (P := P) _ hp
    by_contra! hlt
    have := Nat.mul_le_mul_left L hlt.le
    omega
  have hcard : (Ioc m (m+n)).card = n := by simp
  obtain ⟨S,hS,hk,W,hW,hb',hw⟩ := common_scales (K := K) R
    (U := Ioc m (m+n)) (D := D) (fun x h => (hx x h).1) (by rwa [hcard])
  rw [hcard] at hb'
  apply False.elim
  apply hb'.not_ge
  apply hn m hg S hS hk W hW
  intro x h
  obtain ⟨p,hp⟩ := (hx x (hW h)).2
  exact ⟨p,fun d hd => hp d (hw x h hd)⟩

end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R3_H2_R1
