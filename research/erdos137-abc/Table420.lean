import Weights137

/-!
# Three periodic coefficient tables

The rows were selected by a finite linear optimization and simplified.
Every needed comparison is reproved here from integers in the Lean kernel.
Table G is the classical Chebyshev combination.
-/

namespace E137Proof.Periodic
open Real

def L : Table := [(1,2), (2,-4), (3,-2), (4,2), (5,-2), (6,2), (10,2), (12,-2), (14,1), (15,1), (35,1), (60,1), (84,1), (420,2)]
lemma specL : good L ∧ weight L 420 = 0 ∧ cost L ≤ 32 := by
  unfold good
  decide +kernel

def U : Table := [(1,1), (2,-2), (3,-1), (4,1), (6,1), (7,-1), (10,1), (12,-1), (14,1), (20,-1), (21,1), (42,-1), (420,-1)]
lemma specU : good U ∧ weight U 420 = 0 ∧ cost U ≤ 32 := by
  unfold good
  decide +kernel

def G : Table := [(1,1), (2,-1), (3,-1), (5,-1), (30,1)]
lemma specG : good G ∧ weight G 420 = 0 ∧ cost G ≤ 32 := by
  unfold good
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
lemma residues : ∀ i : Fin 420, (weight L i ≤ (if (i:ℕ) = 1 then 2 else 0)) ∧
    (if (i:ℕ) = 1 then 1 else 0) ≤ weight U i ∧
    (if 0 < (i:ℕ) ∧ (i:ℕ) < 6 then 1 else 0) ≤ weight G i := by
  decide +kernel

lemma lower_weight (k : ℕ) :
    weight L k ≤ (if k = 1 then 2 else 0) + (if 420 < k then 2 else 0) := by
  rw [periodic L specL.1 specL.2.1]
  have h := (residues ⟨k%420, Nat.mod_lt k (by decide)⟩).1
  change weight L (k%420) ≤ (if k%420=1 then 2 else 0) at h
  split_ifs at * <;> omega

lemma upper_weight (k : ℕ) : (if k = 1 then 1 else 0) ≤ weight U k := by
  rw [periodic U specU.1 specU.2.1]
  have h := (residues ⟨k%420, Nat.mod_lt k (by decide)⟩).2.1
  change (if k%420=1 then 1 else 0) ≤ weight U (k%420) at h
  split_ifs at * <;> omega

lemma full_weight (k : ℕ) :
    (if 0 < k ∧ k < 6 then 1 else 0) ≤ weight G k := by
  rw [periodic G specG.1 specG.2.1]
  have h := (residues ⟨k%420, Nat.mod_lt k (by decide)⟩).2.2
  change (if 0 < k%420 ∧ k%420<6 then 1 else 0) ≤ weight G (k%420) at h
  split_ifs at * <;> omega

lemma seven : log 7 ≤ 1.95 := by
  have h : (7:ℝ)^16 ≤ 2^45 := by norm_num
  have ht := log_le_log (by positivity) h
  rw [log_pow, log_pow] at ht
  norm_num at ht
  linarith only [ht,Real.log_two_lt_d9]

set_option maxHeartbeats 1500000 in
lemma coefficients :
    0.804 ≤ coeff L ∧ coeff U ≤ 0.589 ∧ coeff G ≤ 0.922 := by
  have l4 : log 4 = log 2 + log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l6 : log 6 = log 2 + log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l10 : log 10 = log 2 + log 5 := by
    rw [show (10:ℝ) = 2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l12 : log 12 = log 3 + log 4 := by
    rw [show (12:ℝ) = 3*4 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l14 : log 14 = log 2 + log 7 := by
    rw [show (14:ℝ) = 2*7 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l15 : log 15 = log 3 + log 5 := by
    rw [show (15:ℝ) = 3*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l20 : log 20 = log 4 + log 5 := by
    rw [show (20:ℝ) = 4*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l21 : log 21 = log 3 + log 7 := by
    rw [show (21:ℝ) = 3*7 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l30 : log 30 = log 5 + log 6 := by
    rw [show (30:ℝ) = 5*6 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l35 : log 35 = log 5 + log 7 := by
    rw [show (35:ℝ) = 5*7 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l42 : log 42 = log 6 + log 7 := by
    rw [show (42:ℝ) = 6*7 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l60 : log 60 = log 6 + log 10 := by
    rw [show (60:ℝ) = 6*10 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l84 : log 84 = log 7 + log 12 := by
    rw [show (84:ℝ) = 7*12 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have l420 : log 420 = log 20 + log 21 := by
    rw [show (420:ℝ) = 20*21 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  have hL : 420 * coeff L = 278*log 2 + 168*log 3 + 35*log 5 - 49*log 7 := by
    norm_num [L,coeff,l4,l6,l10,l12,l14,l15,l20,l21,l30,l35,l42,l60,l84,l420]
    ring
  have hU : 420 * coeff U = 192*log 2 + 96*log 3 - 20*log 5 + 21*log 7 := by
    norm_num [U,coeff,l4,l6,l10,l12,l14,l15,l20,l21,l30,l35,l42,l60,l84,l420]
    ring
  have hG : 420 * coeff G = 196*log 2 + 126*log 3 + 70*log 5 := by
    norm_num [G,coeff,l30,l6,l15,l10]
    ring
  refine ⟨?_,?_,?_⟩
  · linarith only [hL,Real.log_two_gt_d9,Real.log_three_gt_d9,Real.log_five_gt_d9,seven]
  · linarith only [hU,Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_gt_d9,seven]
  · linarith only [hG,Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]

end E137Proof.Periodic
