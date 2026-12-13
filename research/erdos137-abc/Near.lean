import Minimum

/-!
# Where can the minimum occur?

The band of primes (max(m, floor((m+n)/2)), m+n] alone is enough
to localize all offsets doing as poorly as m = 1. Comparing the
differences of the two bands avoids losing a fixed log power.
-/

namespace E137Proof.Sharp
open Finset Filter Real Chebyshev

def strip (a b : ℕ) := Nat.primesLE b \ Nat.primesLE a

lemma strip_card {a b : ℕ} (h : a ≤ b) :
    (strip a b).card + (Nat.primesLE a).card = (Nat.primesLE b).card := by
  have hs : Nat.primesLE a ⊆ Nat.primesLE b := fun _ hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩
  exact (card_sdiff_add_card_eq_card hs)

lemma strip_mass {a b : ℕ} (h : a ≤ b) :
    theta b - theta a = ∑ p ∈ strip a b, log (p:ℝ) := by
  have hs : Nat.primesLE a ⊆ Nat.primesLE b := fun _ hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans h,(Nat.mem_primesLE.mp hp).2⟩
  rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log]
  exact sub_eq_of_eq_add (sum_sdiff hs).symm

lemma strip_aux {a b p : ℕ} (hp : p ∈ strip a b) : a < p ∧ p ≤ b ∧ p.Prime := by
  obtain ⟨hi,ho⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp hi
  exact ⟨lt_of_not_ge (fun h => ho (Nat.mem_primesLE.mpr ⟨h,hp⟩)),hu,hp⟩

lemma compare {a b c d n : ℕ} (hn : 2 ≤ n) (hn' : 3*log 2+2*log 65536 ≤ log n)
    (ha : a ≤ b) (hb : b ≤ 65536*n) (hc : c ≤ d) (hd : n ≤ 2*c)
    (hcard : (strip a b).card ≤ (strip c d).card) :
    2*(theta b - theta a) ≤ 3*(theta d - theta c) := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  rw [strip_mass ha,strip_mass hc,Finset.mul_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _p ∈ strip a b, 3*(log n-log 2) := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨_,hu,hp⟩ := strip_aux hp
      have hp' := log_le_log (by exact_mod_cast hp.pos : 0 < (p:ℝ))
        (by exact_mod_cast hu.trans hb : (p:ℝ) ≤ 65536*n)
      rw [log_mul (by norm_num) hn0.ne'] at hp'
      linarith
    _ ≤ ∑ _p ∈ strip c d, 3*(log n-log 2) := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      have h2 := sub_nonneg.mpr (log_le_log (by norm_num) hnR)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ ≤ _ := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨hl,_,hp⟩ := strip_aux hp
      have hpn : (n:ℝ) ≤ 2*p := by exact_mod_cast (show n ≤ 2*p by omega)
      have he := log_le_log hn0 hpn
      rw [log_mul (by norm_num) (by exact_mod_cast hp.ne_zero : (p:ℝ) ≠ 0)] at he
      linarith

lemma near (habc : FiniteABC) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → count m n ≤ count 1 n →
      m < n ∧ 2 * (theta (m+n:ℕ) - theta (1+n:ℕ)) ≤
        3 * (theta (cutAt m n) - theta (cutAt 1 n)) := by
  filter_upwards [generous habc,one_upper (by norm_num : (1:ℝ)/2 < 1),
    mass_error 0 (by norm_num : (0:ℝ)<1/100),eventually_ge_atTop 100,
    log_diverges.eventually_ge_atTop (3*log 2+2*log 65536)] with n hf h₁ he hn hl
  intro m hm hc
  have hnR : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hLn := log_nonneg (by linarith : (1:ℝ) ≤ n)
  have hcn : count m n * log n < (n:ℝ) := by
    rw [one_mul] at h₁
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hLn).trans_lt h₁
  have hmn : m+n ≤ 65536*n := (lt_of_not_ge fun h => hcn.not_ge (hf m h)).le
  have hband : (strip (cutAt m n) (m+n)).card ≤ (strip (cutAt 1 n) (1+n)).card := by
    change (band m n).card ≤ (band 1 n).card
    rw [←band_one]
    exact (card_le_card (band_sub _ _)).trans hc
  have hnm : m < n := by
    by_contra! hh
    have hcmp : 2*mass m n ≤ 3*mass 1 n := compare (by omega) hl
      (by unfold cutAt;omega) hmn (by unfold cutAt;omega) (by unfold cutAt;omega) hband
    have hL := he m hmn
    have hU := he 1 (by omega)
    rw [pow_zero,mul_one,abs_le] at hL hU
    have hlo : (n:ℝ) ≤ 2*(cutAt 1 n:ℝ) := by
      exact_mod_cast (show n ≤ 2*cutAt 1 n by unfold cutAt;omega)
    have ha : cutAt m n = m := by unfold cutAt;omega
    rw [ha] at hL
    push_cast at hU
    linarith
  refine ⟨hnm,compare (by omega) hl (by omega) hmn
    (by unfold cutAt;omega) (by unfold cutAt;omega) ?_⟩
  have h1 := strip_card (show 1+n ≤ m+n by omega)
  have h2 := strip_card (show cutAt 1 n ≤ cutAt m n by unfold cutAt;omega)
  have h3 := strip_card (show cutAt 1 n ≤ 1+n by unfold cutAt;omega)
  have h4 := strip_card (show cutAt m n ≤ m+n by unfold cutAt;omega)
  omega

end E137Proof.Sharp
