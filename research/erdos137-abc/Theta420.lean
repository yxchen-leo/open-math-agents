import Burn420

/-!
# Explicit bounds on the full Chebyshev theta function

The new majorant uses the same period 420 as the dyadic calculation.
-/

namespace E137Proof.Periodic
open Real Finset Chebyshev
open ArithmeticFunction hiding log id

def V : Table := [(1,1), (2,-1), (3,-1), (5,-1), (6,1), (7,-1), (10,1), (12,-1), (14,1), (20,-1), (30,-1), (35,1), (42,-1), (60,1), (70,-1), (84,1), (105,-1), (210,1), (420,-4)]

lemma specV : good V ∧ weight V 420 = 0 ∧ cost V ≤ 32 := by
  unfold good
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
lemma full_residues : ∀ i : Fin 420, weight G i ≤ 1 ∧
    (if 0 < (i:ℕ) then 1 else 0) ≤ weight V i := by
  decide +kernel

lemma minorG (n : ℕ) : value G n ≤ psi n := by
  rw [value_sum G specG.1,whole]
  apply sum_le_sum
  intro a _
  rw [periodic G specG.1 specG.2.1]
  have h : weight G (n/a%420) ≤ 1 := (full_residues ⟨_,Nat.mod_lt _ (by decide)⟩).1
  exact mul_le_of_le_one_right vonMangoldt_nonneg (by exact_mod_cast h)

lemma majorV (n : ℕ) : psi n - psi (↑(n/420):ℝ) ≤ value V n := by
  apply majorant V specV.1 420 (by decide)
  intro k hk
  rw [periodic V specV.1 specV.2.1]
  have h := (full_residues ⟨k%420,Nat.mod_lt _ (by decide)⟩).2
  change (if 0 < k%420 then 1 else 0) ≤ weight V (k%420) at h
  split_ifs at * <;> omega

set_option maxHeartbeats 1500000 in
lemma full_constants : 0.9211 ≤ coeff G ∧ coeff V ≤ 1.070 := by
  have l6 : log 6 = log 2 + log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l10 : log 10 = log 2 + log 5 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l12 : log 12 = log 2 + log 6 := by
    rw [show (12:ℝ) = 2*6 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l14 : log 14 = log 2 + log 7 := by
    rw [show (14:ℝ) = 2*7 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l20 : log 20 = log 2 + log 10 := by
    rw [show (20:ℝ) = 2*10 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l30 : log 30 = log 5 + log 6 := by
    rw [show (30:ℝ) = 5*6 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l35 : log 35 = log 5 + log 7 := by
    rw [show (35:ℝ) = 5*7 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l42 : log 42 = log 6 + log 7 := by
    rw [show (42:ℝ) = 6*7 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l60 : log 60 = log 6 + log 10 := by
    rw [show (60:ℝ) = 6*10 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l70 : log 70 = log 7 + log 10 := by
    rw [show (70:ℝ) = 7*10 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l84 : log 84 = log 7 + log 12 := by
    rw [show (84:ℝ) = 7*12 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l105 : log 105 = log 3 + log 35 := by
    rw [show (105:ℝ) = 3*35 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l210 : log 210 = log 7 + log 30 := by
    rw [show (210:ℝ) = 7*30 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l420 : log 420 = log 14 + log 30 := by
    rw [show (420:ℝ) = 14*30 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have hG : 420 * coeff G = 196*log 2 + 126*log 3 + 70*log 5 := by
    norm_num [G,coeff,l6,l10,l12,l14,l20,l30,l35,l42,l60,l70,l84,l105,l210,l420]
    ring
  have hV : 420 * coeff V = 192*log 2 + 123*log 3 + 70*log 5 + 35*log 7 := by
    norm_num [V,coeff,l6,l10,l12,l14,l20,l30,l35,l42,l60,l70,l84,l105,l210,l420]
    ring
  constructor
  · linarith only [hG,log_two_gt_d9,log_three_gt_d9,log_five_gt_d9]
  · linarith only [hV,log_two_lt_d9,log_three_lt_d9,log_five_lt_d9,seven]

theorem full_limits {x : ℕ} (hx : mature x) :
    0.921*x ≤ theta x ∧ theta x ≤ 1.075*x := by
  have hb := hx.floor
  have hp := Nat.cast_nonneg (α:=ℝ) x
  have hL := mul_le_mul_of_nonneg_right full_constants.1 hp
  have hU := mul_le_mul_of_nonneg_right full_constants.2 hp
  constructor
  · have he := error_term hx (by omega : 1 ≤ x) (le_refl _)
    linarith only [hp,hL,he,minorG x,(abs_le.mp (value_error hx G specG)).1]
  · have ht := tail_estimate hx (by decide : 0 < 420) (by omega)
    rw [Nat.cast_ofNat] at ht
    linarith only [hp,hU,ht,majorV x,(abs_le.mp (value_error hx V specV)).2,theta_le_psi x]

end E137Proof.Periodic
