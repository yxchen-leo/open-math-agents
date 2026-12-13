import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Factorization.Basic

/-!
# A factorial estimate adapted to signed floor sums

This module uses the elementary supporting lines of x log x - x.
The remainder works for every positive integral dilation up to the argument.
-/

namespace E137Proof.Periodic
open Real

noncomputable def F (x : ℝ) := x * log x - x

lemma supports {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    F x + (y-x)*log x ≤ F y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have he := mul_le_mul_of_nonneg_right h hy.le
  rw [sub_mul (x/y) 1,div_mul_cancel₀ _ hy.ne'] at he
  unfold F
  linarith only [he]

lemma factorial_sandwich (n : ℕ) (hn : 1 ≤ n) :
    F n + 1 ≤ log (n.factorial:ℝ) ∧
    log (n.factorial:ℝ) ≤ F n + 1 + log n := by
  induction n,hn using Nat.le_induction with
  | base => simp [F]
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hq : (0:ℝ) < n + 1 := by positivity
    have a := supports hp hq
    have b := supports hq hp
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul hq.ne'
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')]
    constructor
    · linarith only [b,ih.1]
    · linarith only [a,ih.2]

lemma quotient_error (n d : ℕ) (hd : 1 ≤ d) (hn : d ≤ n) :
    |log ((n/d).factorial:ℝ) -
      (F n / d - (n:ℝ) * (log d / d))| ≤ 1 + log n := by
  let q := n/d
  let y : ℝ := (n:ℝ)/d
  have hq : 1 ≤ q := Nat.div_pos hn hd
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have h0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : (q:ℝ) ≤ y := (le_div_iff₀ h0).mpr (by exact_mod_cast Nat.div_mul_le_self n d)
  have hu : y < (q:ℝ)+1 := by
    apply (div_lt_iff₀ h0).mpr
    have hv : n < (q+1)*d := by
      rw [Nat.add_mul,one_mul,Nat.mul_comm q]
      have h := Nat.mod_add_div n d
      have h' := Nat.mod_lt n (by omega : 0 < d)
      unfold q
      omega
    exact_mod_cast hv
  have hy : y ≤ n := div_le_self h2.le h1
  have hqy : (0:ℝ) < q := by linarith only [hq']
  have hy' := hqy.trans_le hl
  have e : F n / d - (n:ℝ)*(log d/d) = F y := by
    unfold F y
    rw [Real.log_div h2.ne' h0.ne']
    ring
  have he : F q ≤ F y := le_trans
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl) (Real.log_nonneg hq')))
    (supports hqy hy')
  have hy1 := hq'.trans hl
  have hm := Real.log_le_log hy' hy
  have hb : (y-q)*log y ≤ 1*log n :=
    mul_le_mul (by linarith only [hu]) hm (Real.log_nonneg hy1) (by norm_num)
  obtain ⟨ha,hb'⟩ := factorial_sandwich q hq
  rw [e,abs_le]
  change -(1 + log n) ≤ log (q.factorial:ℝ)-F y ∧ _
  constructor
  · linarith only [ha,hb,supports hy' hqy]
  · change log (q.factorial:ℝ)-F y ≤ _
    linarith only [hb',he,Real.log_le_log hqy hl,hm]

end E137Proof.Periodic
