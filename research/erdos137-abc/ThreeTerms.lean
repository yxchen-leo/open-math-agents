import Statement137

/-!
# Three consecutive integers

Apply the integer abc theorem to (t+1)(t+3) + 1 = (t+2)².
The exponent 1/7 is chosen so all comparisons reduce to natural
powers.  This proves both parity branches of R2.H2.R1 at once.
The three-term reduction and its choice of the threshold t^7 are
from lefttosolve2/open-math-agents, R2.H2.R1.
-/

namespace E137Proof
open Filter UniqueFactorizationMonoid

lemma pairwise_one {a c : ℕ} (he : a+1=c) :
    ({a,1,c} : Set ℕ).Pairwise Nat.Coprime := by
  have h : Nat.Coprime a c := he ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | contradiction | exact h | exact h.symm | exact Nat.coprime_one_left _ |
            exact Nat.coprime_one_right _

lemma factors (t : ℕ) :
    (((t+1)*(t+3))*1*(t+2)^2).primeFactors.prod id =
        radical ((t+1)*(t+2)*(t+3)) := by
  rw [Nat.radical_eq_prod_primeFactors,mul_one]
  have h : 0 < (t+1)*(t+3) := by positivity
  rw [Nat.primeFactors_mul h.ne' (by positivity),
      Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
      show (t+1)*(t+2)*(t+3) = (t+1)*(t+3)*(t+2) by ring,
      Nat.primeFactors_mul h.ne' (by positivity)]
  rfl

lemma violates {t : ℕ}
    (h : radical ((t+1)*(t+2)*(t+3))^4 ≤ t^7) :
    (((((t+1)*(t+3))*1*(t+2)^2).primeFactors.prod id : ℕ) : ℝ)^(1+1/7:ℝ) <
      ((t+2)^2 : ℕ) := by
  rw [factors]
  let R := radical ((t+1)*(t+2)*(t+3))
  have ha : R^8 < ((t+2)^2)^7 := calc
    _ = (R^4)^2 := by rw [←pow_mul]
    _ ≤ (t^7)^2 := Nat.pow_le_pow_left h 2
    _ < ((t+2)^7)^2 := Nat.pow_lt_pow_left
      (Nat.pow_lt_pow_left (by omega) (by decide)) (by decide)
    _ = _ := by rw [←pow_mul,←pow_mul]
  by_contra! hbad
  have hb := pow_le_pow_left₀ (by positivity) hbad 7
  rw [←Real.rpow_mul_natCast (by positivity),
    show (1+1/7:ℝ)*((7:ℕ):ℝ) = ((8:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hb
  exact ha.not_ge (by exact_mod_cast hb)

theorem radical_window (habc : FiniteABC) :
    ∀ᶠ t : ℕ in atTop, t^7 < radical ((t+1)*(t+2)*(t+3))^4 := by
  have hfin := habc (1/7) (by norm_num)
  obtain ⟨B,hB⟩ := (hfin.image (fun q : ℕ × ℕ × ℕ => q.2.2)).bddAbove
  filter_upwards [eventually_gt_atTop B] with t ht
  by_contra! h
  have he : (t+1)*(t+3)+1 = (t+2)^2 := by ring
  have hle : (t+2)^2 ≤ B := hB
    ⟨((t+1)*(t+3),1,(t+2)^2),
      ⟨by positivity,by decide,by positivity,pairwise_one he,he,violates h⟩,rfl⟩
  exact ht.not_ge ((show t ≤ (t+2)^2 by nlinarith).trans hle)

end E137Proof
