import ExplicitLow137
import ExplicitHigh137
import Uniform
import OAI.NumberTheory.ABC.Effective.Main

/-!
# An explicit sufficient length

The effective theorem is invoked at η = 1/9. Its constants are kept
symbolic. No evaluation of a tower is needed. The non-effective integer
ABC module and the prime number theorem are not imported in this route.
-/

namespace E137Proof.Explicit
open Filter Finset UniqueFactorizationMonoid E137Proof.Elementary
open OAI.NumberTheory.ABC.Effective (heightThreshold log_radical_bound)

def tower (s : ℕ) : ℕ := 3 ^ (2 ^ ((2 ^ ((2 ^ s : ℕ) ^ 50) : ℕ) ^ 3) : ℕ)

noncomputable def cutoffBase : ℕ := 3 ^ heightThreshold (1/9)

noncomputable def cutoff (k : ℕ) : ℕ := max cutoffBase (lengthPart k)

lemma ceiling_value : ⌈(64000:ℝ) / (1/9)⌉₊ = 576000 := by
  have he : (64000:ℝ) / (1/9) = ((576000:ℕ):ℝ) := by norm_num
  rw [he,Nat.ceil_natCast]

theorem cutoff_value : cutoffBase = tower 576000 :=
  congrArg tower ceiling_value

lemma two_bound (n : ℕ) : n < 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ];omega

lemma tower_bound {s : ℕ} (hs : 11 ≤ s) : 2^2048 ≤ tower s := by
  have hu : 2048 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hv : 2048 ≤ (2^s)^50 := hu.trans (Nat.le_self_pow (by decide : 50 ≠ 0) _)
  have hw := hv.trans (two_bound _).le
  have hl := hw.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  unfold tower
  exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) 2048).trans
    (Nat.pow_le_pow_right (by decide) (hl.trans (two_bound _).le))

lemma base_bound : 2^2048 ≤ cutoffBase :=
  cutoff_value.symm ▸ tower_bound (by decide : 11 ≤ 576000)

lemma tower_large {d s : ℕ} (hd : d ≤ 2^40) (hs : 40 ≤ s) : 2^d ≤ tower s := by
  have hu := hd.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  have hv := hu.trans (Nat.le_self_pow (by decide : 50 ≠ 0) _)
  have hw := hv.trans (two_bound _).le
  have hl := hw.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  unfold tower
  exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d).trans
    (Nat.pow_le_pow_right (by decide) (hl.trans (two_bound _).le))

lemma base_large {d : ℕ} (hd : d ≤ 2^40) : 2^d ≤ cutoffBase :=
  (tower_large hd (by decide : 40 ≤ 576000)).trans_eq cutoff_value.symm

lemma half_base {d m : ℕ} (hd : d < 2^40) (hm : cutoffBase ≤ 2*m) : 2^d ≤ m := by
  have h := (base_large (d:=d+1) hd).trans hm
  rw [pow_succ'] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

lemma height_le_log {c : ℕ} (hc : cutoffBase ≤ c) :
    (heightThreshold (1/9) : ℝ) ≤ Real.log c := by
  have h3 : (1:ℝ) ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr
    (Real.exp_one_lt_d9.le.trans (by norm_num))
  have ht : 0 < (cutoffBase:ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity : 0 < 2^2048) base_bound)
  calc
    _ ≤ (heightThreshold (1/9) : ℝ) * Real.log 3 :=
      le_mul_of_one_le_right (by positivity) h3
    _ = Real.log (cutoffBase:ℝ) := by
      unfold cutoffBase
      rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    _ ≤ _ := Real.log_le_log ht (Nat.cast_le.mpr hc)

theorem explicit_control : Control cutoffBase := by
  intro a b c h hc
  have hs := log_radical_bound (1/9) (by norm_num) (by norm_num)
    a b c h.1 h.2.1 h.2.2.2.2 h.2.2.2.1 (height_le_log hc)
  have hr : 0 < radical (a*b*c) := Nat.radical_pos _
  have hp : 0 < c := h.2.2.1
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow,Nat.radical_eq_prod_primeFactors]
  change (1-1/9:ℝ) * Real.log c < Real.log ((((a*b*c).primeFactors.prod id : ℕ) : ℝ)) at hs
  change (64:ℝ) * Real.log c ≤ 72 * Real.log ((((a*b*c).primeFactors.prod id : ℕ) : ℝ))
  linarith only [hs]

theorem at_high {n : ℕ} (hn : cutoffBase ≤ n) (m : ℕ) (hm : n^2 < m+n) :
    n ≤ 64 * (witnessRows m n).card :=
  rows_at explicit_control hn (base_bound.trans hn) hm

theorem sufficient {n : ℕ} (hn : cutoffBase ≤ n) (m : ℕ) (hm : 0 < m)
    (k : ℕ) (hk : n^(64*k) ≤ 2^n) : HasPrimes m n k := by
  have hb : 2^35 ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide) (by decide : 35 ≤ 2048)) (base_bound.trans hn)
  by_cases he : m+n ≤ n^2
  · exact low_at hb m hm he k hk
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (by omega : 2 ≤ n) (64*k)).trans hk)
  have hw := at_high hn m (lt_of_not_ge he)
  exact from_witness_rows (by omega)

theorem all_lengths {n k : ℕ} (hn : cutoff k ≤ n) (m : ℕ) (hm : 0 < m) :
    HasPrimes m n k :=
  sufficient (le_trans (le_max_left _ _) hn) m hm k (power_at (le_trans (le_max_right _ _) hn))

theorem allow_zero {n k : ℕ} (hn : cutoff k ≤ n) (m : ℕ) : HasPrimes m (n+1) k := by
  by_cases hm : 0 < m
  · exact all_lengths (hn.trans (Nat.le_succ n)) m hm
  have e : m = 0 := by omega
  subst m
  have hi : Ioc 0 (0+(n+1)) = insert 1 (Ioc 1 (1+n)) := by
    ext x
    simp only [mem_Ioc,mem_insert]
    omega
  unfold HasPrimes
  rw [hi,prod_insert (by simp : 1 ∉ Ioc 1 (1+n)),one_mul]
  exact all_lengths hn 1 (by decide)

theorem inclusive {n k : ℕ} (hn : cutoff k ≤ n) (m : ℕ) (hm : 0 < m) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
      p ∣ (∏ x ∈ Finset.Icc m (m+n), x) ∧ ¬p^2 ∣ (∏ x ∈ Finset.Icc m (m+n), x) := by
  have he : Icc m (m+n) = Ioc (m-1) ((m-1)+(n+1)) := by
    ext x
    simp only [mem_Icc,mem_Ioc]
    omega
  rw [he]
  exact allow_zero hn (m-1)

theorem solution : Goal := by
  intro k
  filter_upwards [eventually_ge_atTop (cutoff k)] with n hn
  exact all_lengths hn

end E137Proof.Explicit

#print axioms E137Proof.Explicit.root_bound
#print axioms E137Proof.Explicit.low_at
#print axioms E137Proof.Explicit.power_at
#print axioms E137Proof.Explicit.cutoff_value
#print axioms E137Proof.Explicit.explicit_control
#print axioms E137Proof.Explicit.at_high
#print axioms E137Proof.Explicit.sufficient
#print axioms E137Proof.Explicit.all_lengths
#print axioms E137Proof.Explicit.allow_zero
#print axioms E137Proof.Explicit.inclusive
#print axioms E137Proof.Explicit.solution
