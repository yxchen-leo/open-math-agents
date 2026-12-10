import OMAReductions.R_oeis_a006512_R3_H1_R2
import Mathlib

-- Credit: @yxchen-leo, specialization to the fifth-power window and assembly.
-- Sieve: https://github.com/lixiang90/chen_theorem/tree/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve
-- The named sections below follow the corresponding files in this directory.
-- The finite sum interchange in Basic.lean is adapted from Mathlib/NumberTheory/SelbergSieve.lean,
-- Copyright (c) 2024 Arend Mellendijk. Apache License, Version 2.0.

abbrev PrimeEstimates := OMA.R_oeis_a006512_R3_H1_R2.H4



-- Basic
section
open Finset Nat
open scoped Classical
namespace Chen.LinearSieve
def IsLowerMoebius (P : ℕ) (mu : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P → (∑ d ∈ n.divisors, mu d) ≤ if n = 1 then 1 else 0
variable {s : BoundingSieve}
theorem sum_divisors_multSum (mu : ℕ → ℝ) :
    (∑ d ∈ s.prodPrimes.divisors, mu d * s.multSum d) =
      ∑ n ∈ s.support,
        s.weights n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, mu d := by
  symm
  calc
    _ = ∑ n ∈ s.support, ∑ d ∈ s.prodPrimes.divisors,
        if d ∣ n then s.weights n * mu d else 0 := by
      simp_rw [mul_sum, ← sum_filter]
      congr with n
      congr
      rw [← Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero
        (Nat.gcd_dvd_left _ _)]
      ext d
      simp +contextual [dvd_gcd_iff]
    _ = _ := by
      rw [sum_comm]
      simp_rw [BoundingSieve.multSum, ← sum_filter, mul_sum, mul_comm]
theorem sum_le_siftedSum_of_lowerMoebius
    (mu : ℕ → ℝ) (hmu : IsLowerMoebius s.prodPrimes mu) :
    (∑ d ∈ s.prodPrimes.divisors, mu d * s.multSum d) ≤ s.siftedSum := by
  rw [sum_divisors_multSum, s.siftedSum_eq_sum_support_mul_ite]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (hmu (Nat.gcd s.prodPrimes n) (Nat.gcd_dvd_left _ _)) (s.weights_nonneg n)
theorem mainSum_sub_errSum_le_siftedSum
    (mu : ℕ → ℝ) (hmu : IsLowerMoebius s.prodPrimes mu) :
    s.totalMass * s.mainSum mu - s.errSum mu ≤ s.siftedSum := by
  calc
    _ ≤ s.totalMass * s.mainSum mu +
        ∑ d ∈ s.prodPrimes.divisors, mu d * s.rem d := by
      rw [sub_eq_add_neg, BoundingSieve.errSum, ← sum_neg_distrib]
      apply _root_.add_le_add le_rfl
      apply sum_le_sum
      intro d _
      rw [← abs_mul]
      exact neg_abs_le _
    _ = ∑ d ∈ s.prodPrimes.divisors, mu d * s.multSum d := by
      rw [BoundingSieve.mainSum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      rw [s.multSum_eq_main_err]
      ring
    _ ≤ s.siftedSum := sum_le_siftedSum_of_lowerMoebius mu hmu
end Chen.LinearSieve
end

-- Rosser
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
noncomputable def sieveProduct (P : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∏ p ∈ range z, (1 - if p ∈ P then w p else 0)
theorem sieveProduct_buchstab (P : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) :
    sieveProduct P w z = 1 - ∑ p : Fin z,
      if (p : ℕ) ∈ P then w p * sieveProduct P w p else 0 := by
  unfold sieveProduct
  rw [prod_one_sub_ordered, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro p hp
  have hpz := p.isLt
  have hfilter : (range z).filter (· < (p : ℕ)) = range (p : ℕ) := by
    ext q
    simp only [mem_filter, mem_range]
    omega
  rw [hfilter]
  split_ifs <;> simp
theorem sieveProduct_nonneg (P : Finset ℕ) (w : ℕ → ℝ) (z : ℕ)
    (hw : ∀ p ∈ P, w p ≤ 1) : 0 ≤ sieveProduct P w z := by
  apply prod_nonneg
  intro p _
  split_ifs with hp
  · exact sub_nonneg.mpr (hw p hp)
  · norm_num
noncomputable def rosserEval (P : Finset ℕ) (w : ℕ → ℝ)
    (z : ℕ) (upper : Bool) (D : ℝ) : ℝ :=
  if upper = false ∧ D ≤ (z : ℝ) ^ 2 then 0
  else 1 - ∑ p : Fin z, if (p : ℕ) ∈ P then
    w p * rosserEval P w p (!upper) (D / p) else 0
termination_by z
theorem rosserEval_upper (P : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) (D : ℝ) :
    rosserEval P w z true D = 1 - ∑ p : Fin z,
      if (p : ℕ) ∈ P then w p * rosserEval P w p false (D / p) else 0 := by
  rw [rosserEval]
  simp
theorem rosserEval_lower (P : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) (D : ℝ) :
    rosserEval P w z false D = if D ≤ (z : ℝ) ^ 2 then 0 else
      1 - ∑ p : Fin z,
        if (p : ℕ) ∈ P then w p * rosserEval P w p true (D / p) else 0 := by
  rw [rosserEval]
  simp
theorem rosserEval_bounds (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) (z : ℕ) (D : ℝ) :
    rosserEval P w z false D ≤ sieveProduct P w z ∧
      sieveProduct P w z ≤ rosserEval P w z true D := by
  induction z using Nat.strong_induction_on generalizing D with
  | h z ih =>
    constructor
    · rw [rosserEval_lower]
      split_ifs with hstop
      · exact sieveProduct_nonneg P w z (fun p hp => (hw p hp).2)
      · rw [sieveProduct_buchstab]
        apply sub_le_sub_left
        apply sum_le_sum
        intro p _
        split_ifs with hp
        · exact mul_le_mul_of_nonneg_left (ih p p.isLt (D / p)).2 (hw p hp).1
        · exact le_rfl
    · rw [rosserEval_upper, sieveProduct_buchstab]
      apply sub_le_sub_left
      apply sum_le_sum
      intro p _
      split_ifs with hp
      · exact mul_le_mul_of_nonneg_left (ih p p.isLt (D / p)).1 (hw p hp).1
      · exact le_rfl
noncomputable def rosserTerms (P : Finset ℕ) (z : ℕ)
    (upper : Bool) (D : ℝ) : List (List ℕ) :=
  if upper = false ∧ D ≤ (z : ℝ) ^ 2 then []
  else [] :: (List.finRange z).flatMap fun (p : Fin z) =>
    if (p : ℕ) ∈ P then
      (rosserTerms P p (!upper) (D / p)).map (fun ps => (p : ℕ) :: ps)
    else []
termination_by z
noncomputable def rosserTermValue (w : ℕ → ℝ) (ps : List ℕ) : ℝ :=
  (-1 : ℝ) ^ ps.length * (ps.map w).prod
@[simp] theorem rosserTermValue_nil (w : ℕ → ℝ) : rosserTermValue w [] = 1 := by
  simp [rosserTermValue]
@[simp] theorem rosserTermValue_cons (w : ℕ → ℝ) (p : ℕ) (ps : List ℕ) :
    rosserTermValue w (p :: ps) = -w p * rosserTermValue w ps := by
  simp only [rosserTermValue, List.length_cons, List.map_cons, List.prod_cons, pow_succ]
  ring
theorem rosserTerms_sum (P : Finset ℕ) (w : ℕ → ℝ)
    (z : ℕ) (upper : Bool) (D : ℝ) :
    ((rosserTerms P z upper D).map (rosserTermValue w)).sum =
      rosserEval P w z upper D := by
  induction z using Nat.strong_induction_on generalizing upper D with
  | h z ih =>
    rw [rosserTerms, rosserEval]
    split_ifs with hstop
    · simp
    · simp only [List.map_cons, List.sum_cons, rosserTermValue_nil,
        List.flatMap, List.map_flatten, List.sum_flatten, List.map_map,
        Function.comp_def]
      have hbranch (p : Fin z) :
          ((if (p : ℕ) ∈ P then
            (rosserTerms P p (!upper) (D / p)).map (fun ps => (p : ℕ) :: ps)
            else []).map (rosserTermValue w)).sum =
          -(if (p : ℕ) ∈ P then w p * rosserEval P w p (!upper) (D / p) else 0) := by
        split_ifs with hp
        · simp only [List.map_map, Function.comp_def, rosserTermValue_cons,
            List.sum_map_mul_left, ih p p.isLt]
          ring
        · simp
      simp_rw [hbranch]
      rw [← Fin.sum_univ_def, Finset.sum_neg_distrib]
      ring
theorem mem_rosserTerms_factors (P : Finset ℕ) (z : ℕ)
    (upper : Bool) (D : ℝ) {ps : List ℕ} (hps : ps ∈ rosserTerms P z upper D) :
    ∀ p ∈ ps, p ∈ P ∧ p < z := by
  induction z using Nat.strong_induction_on generalizing upper D ps with
  | h z ih =>
    rw [rosserTerms] at hps
    split_ifs at hps with hstop
    · simp at hps
    · rcases List.mem_cons.mp hps with rfl | hps
      · simp
      · rcases List.mem_flatMap.mp hps with ⟨q, _, hq⟩
        split_ifs at hq with hqP
        · rcases List.mem_map.mp hq with ⟨qs, hqs, rfl⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hqP, q.isLt⟩
          · obtain ⟨hpP, hpq⟩ := ih q q.isLt (!upper) (D / q) hqs p hp
            exact ⟨hpP, hpq.trans q.isLt⟩
        · simp at hq
theorem mem_rosserTerms_pairwise (P : Finset ℕ) (z : ℕ)
    (upper : Bool) (D : ℝ) {ps : List ℕ} (hps : ps ∈ rosserTerms P z upper D) :
    ps.Pairwise (· > ·) := by
  induction z using Nat.strong_induction_on generalizing upper D ps with
  | h z ih =>
    rw [rosserTerms] at hps
    split_ifs at hps with hstop
    · simp at hps
    · rcases List.mem_cons.mp hps with rfl | hps
      · simp
      · rcases List.mem_flatMap.mp hps with ⟨p, _, hp⟩
        split_ifs at hp with hpP
        · rcases List.mem_map.mp hp with ⟨qs, hqs, rfl⟩
          exact List.pairwise_cons.mpr ⟨
            fun q hq => (mem_rosserTerms_factors P p (!upper) (D / p) hqs q hq).2,
            ih p p.isLt (!upper) (D / p) hqs⟩
        · simp at hp
theorem rosserTerms_lower_level {P : Finset ℕ} {z : ℕ} {D : ℝ}
    {ps : List ℕ} (hps : ps ∈ rosserTerms P z false D) : (z : ℝ) ^ 2 < D := by
  rw [rosserTerms] at hps
  by_contra h
  simp [not_lt.mp h] at hps
theorem mem_rosserTerms_prod_lt (P : Finset ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p) (z : ℕ) (upper : Bool) (D : ℝ)
    (hD : 1 < D) {ps : List ℕ} (hps : ps ∈ rosserTerms P z upper D) :
    (ps.prod : ℝ) < D := by
  induction z using Nat.strong_induction_on generalizing upper D ps with
  | h z ih =>
    rw [rosserTerms] at hps
    split_ifs at hps with hstop
    · simp at hps
    · rcases List.mem_cons.mp hps with rfl | hps
      · simpa using hD
      · rcases List.mem_flatMap.mp hps with ⟨p, _, hp⟩
        split_ifs at hp with hpP
        · rcases List.mem_map.mp hp with ⟨qs, hqs, rfl⟩
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hpP
          have hp0 : (0 : ℝ) < p := by linarith
          have hbudget : 1 < D / p := by
            cases upper
            · have hz : (z : ℝ) ^ 2 < D := by simpa using hstop
              have hpz : (p : ℝ) < z := by exact_mod_cast p.isLt
              apply (lt_div_iff₀ hp0).mpr
              nlinarith
            · have hchild : (p : ℝ) ^ 2 < D / p :=
                rosserTerms_lower_level (by simpa using hqs)
              nlinarith
          have hchild := ih p p.isLt (!upper) (D / p) hbudget hqs
          rw [List.prod_cons, Nat.cast_mul]
          have hmul := mul_lt_mul_of_pos_left hchild hp0
          simpa [mul_div_cancel₀ _ hp0.ne'] using hmul
        · simp at hp
theorem rosserTerms_nodup (P : Finset ℕ) (z : ℕ) (upper : Bool) (D : ℝ) :
    (rosserTerms P z upper D).Nodup := by
  induction z using Nat.strong_induction_on generalizing upper D with
  | h z ih =>
    rw [rosserTerms]
    split_ifs with hstop
    · simp
    · refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · intro hempty
        rcases List.mem_flatMap.mp hempty with ⟨p, _, hp⟩
        split_ifs at hp <;> simp at hp
      · apply List.nodup_flatMap.mpr
        constructor
        · intro p _
          split_ifs
          · exact (ih p p.isLt (!upper) (D / p)).map
              (fun _ _ h => List.cons.inj h |>.2)
          · simp
        · apply (List.nodup_finRange z).imp
          intro p q hpq ps hp hq
          dsimp only at hp hq
          split_ifs at hp hq <;> try simp at hp hq
          rcases hp with ⟨ps', _, hps'⟩
          rcases hq with ⟨qs', _, hqs'⟩
          exact hpq (Fin.ext (List.cons.inj (hps'.trans hqs'.symm)).1)
theorem rosserTerms_prod_injective (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) (upper : Bool) (D : ℝ)
    {ps qs : List ℕ} (hps : ps ∈ rosserTerms P z upper D)
    (hqs : qs ∈ rosserTerms P z upper D) (heq : ps.prod = qs.prod) : ps = qs := by
  have hp : ∀ p ∈ ps, Nat.Prime p := fun p hp =>
    hP p (mem_rosserTerms_factors P z upper D hps p hp).1
  have hq : ∀ q ∈ qs, Nat.Prime q := fun q hq =>
    hP q (mem_rosserTerms_factors P z upper D hqs q hq).1
  have hperm : ps.Perm qs :=
    (Nat.primeFactorsList_unique heq hp).trans
      (Nat.primeFactorsList_unique rfl hq).symm
  exact List.Perm.eq_of_pairwise'
    ((mem_rosserTerms_pairwise P z upper D hps).imp (fun h => Nat.le_of_lt h))
    ((mem_rosserTerms_pairwise P z upper D hqs).imp (fun h => Nat.le_of_lt h)) hperm
noncomputable def rosserCoefficient (P : Finset ℕ) (z : ℕ)
    (upper : Bool) (D : ℝ) (d : ℕ) : ℝ :=
  if h : ∃ ps ∈ rosserTerms P z upper D, ps.prod = d then
    (-1 : ℝ) ^ (Classical.choose h).length
  else 0
theorem abs_rosserCoefficient_le_one (P : Finset ℕ) (z : ℕ)
    (upper : Bool) (D : ℝ) (d : ℕ) :
    |rosserCoefficient P z upper D d| ≤ 1 := by
  unfold rosserCoefficient
  split_ifs <;> simp [abs_pow]
theorem rosserCoefficient_eq_zero_of_level (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) (upper : Bool) (D : ℝ)
    (hD : 1 < D) (d : ℕ) (hd : D ≤ d) :
    rosserCoefficient P z upper D d = 0 := by
  unfold rosserCoefficient
  rw [dif_neg]
  rintro ⟨ps, hps, rfl⟩
  exact (mem_rosserTerms_prod_lt P (fun p hp => (hP p hp).two_le)
    z upper D hD hps).not_ge hd
theorem rosserCoefficient_eq_term (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) (upper : Bool) (D : ℝ)
    {ps : List ℕ} (hps : ps ∈ rosserTerms P z upper D) :
    rosserCoefficient P z upper D ps.prod = (-1 : ℝ) ^ ps.length := by
  have hex : ∃ qs ∈ rosserTerms P z upper D, qs.prod = ps.prod := ⟨ps, hps, rfl⟩
  rw [rosserCoefficient, dif_pos hex]
  have hchoose := Classical.choose_spec hex
  rw [rosserTerms_prod_injective P hP z upper D hchoose.1 hps hchoose.2]
end Chen.LinearSieve
end

-- RosserWeights
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
theorem rosserCoefficient_eq_sum (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) (upper : Bool) (D : ℝ) (d : ℕ) :
    rosserCoefficient P z upper D d =
      ∑ ps ∈ (rosserTerms P z upper D).toFinset,
        if ps.prod = d then (-1 : ℝ) ^ ps.length else 0 := by
  by_cases hex : ∃ ps ∈ rosserTerms P z upper D, ps.prod = d
  · obtain ⟨ps, hps, rfl⟩ := hex
    rw [rosserCoefficient_eq_term P hP z upper D hps]
    symm
    rw [sum_eq_single ps]
    · simp
    · intro qs hqs hne
      have hprod : qs.prod ≠ ps.prod := fun h =>
        hne (rosserTerms_prod_injective P hP z upper D (List.mem_toFinset.mp hqs) hps h)
      simp [hprod]
    · intro hnot
      exact (hnot (List.mem_toFinset.mpr hps)).elim
  · rw [rosserCoefficient, dif_neg hex]
    symm
    apply sum_eq_zero
    intro ps hps
    have hprod : ps.prod ≠ d := fun h => hex ⟨ps, List.mem_toFinset.mp hps, h⟩
    simp [hprod]
theorem sum_rosserCoefficient (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) (upper : Bool) (D : ℝ)
    (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ S, rosserCoefficient P z upper D d * f d) =
      ∑ ps ∈ (rosserTerms P z upper D).toFinset,
        if ps.prod ∈ S then (-1 : ℝ) ^ ps.length * f ps.prod else 0 := by
  simp_rw [rosserCoefficient_eq_sum P hP, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro ps _
  simp only [ite_mul, zero_mul]
  simp
theorem descending_primes_prod_dvd {ps : List ℕ}
    (hprime : ∀ p ∈ ps, Nat.Prime p) (hsorted : ps.Pairwise (· > ·)) (n : ℕ) :
    ps.prod ∣ n ↔ ∀ p ∈ ps, p ∣ n := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : Nat.Prime p := hprime p (by simp)
    have hprime' : ∀ q ∈ ps, Nat.Prime q := fun q hq => hprime q (by simp [hq])
    obtain ⟨hless, hsorted'⟩ := List.pairwise_cons.mp hsorted
    have hcop : p.Coprime ps.prod := Nat.coprime_list_prod_right_iff.mpr
      (fun q hq => (Nat.coprime_primes hp (hprime' q hq)).mpr (hless q hq).ne')
    constructor
    · intro h q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (dvd_mul_right _ _).trans h
      · exact (ih hprime' hsorted').mp ((dvd_mul_left ps.prod p).trans h) q hq
    · intro h
      exact hcop.mul_dvd_of_dvd_of_dvd (h p (by simp))
        ((ih hprime' hsorted').mpr (fun q hq => h q (by simp [hq])))
theorem rosserTermValue_divisibility (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) (upper : Bool) (D : ℝ)
    {ps : List ℕ} (hps : ps ∈ rosserTerms P z upper D) (n : ℕ) :
    rosserTermValue (fun p => if p ∣ n then 1 else 0) ps =
      if ps.prod ∣ n then (-1 : ℝ) ^ ps.length else 0 := by
  have hsort := mem_rosserTerms_pairwise P z upper D hps
  have hprime : ∀ p ∈ ps, Nat.Prime p := fun p hp =>
    hP p (mem_rosserTerms_factors P z upper D hps p hp).1
  have hn : ps.Nodup := hsort.imp (fun h => ne_of_gt h)
  have hprod : (ps.map (fun p => if p ∣ n then (1 : ℝ) else 0)).prod =
      if ps.prod ∣ n then 1 else 0 := by
    rw [← List.prod_toFinset _ hn, Finset.prod_boole]
    simp only [List.mem_toFinset]
    simp only [← descending_primes_prod_dvd hprime hsort n]
  rw [rosserTermValue, hprod]
  split_ifs <;> simp
theorem sum_divisors_rosserCoefficient (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) (upper : Bool) (D : ℝ)
    (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, rosserCoefficient P z upper D d) =
      rosserEval P (fun p => if p ∣ n then 1 else 0) z upper D := by
  have hsum := sum_rosserCoefficient P hP z upper D n.divisors (fun _ => 1)
  simp only [mul_one] at hsum
  rw [hsum, ← rosserTerms_sum]
  rw [← List.sum_toFinset _ (rosserTerms_nodup P z upper D)]
  apply sum_congr rfl
  intro ps hps
  simpa [Nat.mem_divisors, hn] using
    (rosserTermValue_divisibility P hP z upper D (List.mem_toFinset.mp hps) n).symm
theorem sieveProduct_divisibility_one (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) :
    sieveProduct P (fun p => if p ∣ 1 then 1 else 0) z = 1 := by
  apply prod_eq_one
  intro p _
  by_cases hp : p ∈ P
  · simp [hp, (hP p hp).not_dvd_one]
  · simp [hp]
theorem sieveProduct_divisibility_of_dvd (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) (hz : ∀ p ∈ P, p < z)
    (n : ℕ) (hn : n ∣ ∏ p ∈ P, p) :
    sieveProduct P (fun p => if p ∣ n then 1 else 0) z =
      if n = 1 then 1 else 0 := by
  by_cases hn1 : n = 1
  · subst n
    simpa using sieveProduct_divisibility_one P hP z
  · rw [if_neg hn1]
    obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp (hqn.trans hn)
    have hqP : q ∈ P := by
      rcases (Nat.dvd_prime (hP p hp)).mp hqp with hq1 | rfl
      · exact (hq.ne_one hq1).elim
      · exact hp
    exact Finset.prod_eq_zero (mem_range.mpr (hz q hqP)) (by simp [hqP, hqn])
theorem rosserCoefficient_isLowerMoebius (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) (hz : ∀ p ∈ P, p < z) (D : ℝ) :
    IsLowerMoebius (∏ p ∈ P, p) (rosserCoefficient P z false D) := by
  intro n hndiv
  by_cases hn : n = 0
  · simp [hn]
  · rw [sum_divisors_rosserCoefficient P hP z false D n hn]
    calc
      _ ≤ sieveProduct P (fun p => if p ∣ n then 1 else 0) z :=
        (rosserEval_bounds P _ (by intro p hp; split_ifs <;> norm_num) z D).1
      _ = _ := sieveProduct_divisibility_of_dvd P hP z hz n hndiv
theorem rosserCoefficient_isUpperMoebius (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (z : ℕ) (D : ℝ) :
    BoundingSieve.IsUpperMoebius (rosserCoefficient P z true D) := by
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · rw [sum_divisors_rosserCoefficient P hP z true D n hn]
    have hprod : (if n = 1 then (1 : ℝ) else 0) ≤
        sieveProduct P (fun p => if p ∣ n then 1 else 0) z := by
      by_cases hn1 : n = 1
      · subst n
        rw [if_pos rfl, sieveProduct_divisibility_one P hP z]
      · simp only [if_neg hn1]
        exact sieveProduct_nonneg P _ z (by intro p hp; split_ifs <;> norm_num)
    exact hprod.trans
      (rosserEval_bounds P _ (by intro p hp; split_ifs <;> norm_num) z D).2
end Chen.LinearSieve
end

-- RosserSieve
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
theorem rosserTerms_prod_dvd (P : Finset ℕ) (z : ℕ) (upper : Bool) (D : ℝ)
    {ps : List ℕ} (hps : ps ∈ rosserTerms P z upper D) :
    ps.prod ∣ ∏ p ∈ P, p := by
  have hsort := mem_rosserTerms_pairwise P z upper D hps
  have hnodup : ps.Nodup := hsort.imp (fun h => ne_of_gt h)
  have heq : ∏ p ∈ ps.toFinset, p = ps.prod := by
    simpa using List.prod_toFinset id hnodup
  rw [← heq]
  exact prod_dvd_prod_of_subset _ P id (fun p hp =>
    (mem_rosserTerms_factors P z upper D hps p (List.mem_toFinset.mp hp)).1)
theorem rosser_main_sum (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (z : ℕ) (upper : Bool) (D : ℝ)
    (g : ArithmeticFunction ℝ) (hg : g.IsMultiplicative) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, rosserCoefficient P z upper D d * g d) =
      rosserEval P g z upper D := by
  rw [sum_rosserCoefficient P hP, ← rosserTerms_sum]
  rw [← List.sum_toFinset _ (rosserTerms_nodup P z upper D)]
  apply sum_congr rfl
  intro ps hps
  have hmem := List.mem_toFinset.mp hps
  have hprod0 : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  rw [if_pos (Nat.mem_divisors.mpr ⟨rosserTerms_prod_dvd P z upper D hmem, hprod0⟩)]
  unfold rosserTermValue
  congr 1
  have hsort := mem_rosserTerms_pairwise P z upper D hmem
  have hn : ps.Nodup := hsort.imp (fun h => ne_of_gt h)
  have heq : ∏ p ∈ ps.toFinset, p = ps.prod := by
    simpa using List.prod_toFinset id hn
  rw [← heq, hg.map_prod_of_prime _ (fun p hp =>
    hP p (mem_rosserTerms_factors P z upper D hmem p (List.mem_toFinset.mp hp)).1)]
  exact List.prod_toFinset g hn
theorem rosser_sieve_bounds (s : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hprod : s.prodPrimes = ∏ p ∈ P, p)
    (z : ℕ) (hz : ∀ p ∈ P, p < z) (D : ℝ) :
    s.totalMass * rosserEval P s.nu z false D -
        s.errSum (rosserCoefficient P z false D) ≤ s.siftedSum ∧
      s.siftedSum ≤ s.totalMass * rosserEval P s.nu z true D +
        s.errSum (rosserCoefficient P z true D) := by
  have hmain (upper : Bool) : s.mainSum (rosserCoefficient P z upper D) =
      rosserEval P s.nu z upper D := by
    unfold BoundingSieve.mainSum
    rw [hprod]
    exact rosser_main_sum P hP z upper D s.nu s.nu_mult
  have hlower : IsLowerMoebius s.prodPrimes (rosserCoefficient P z false D) := by
    simpa only [hprod] using rosserCoefficient_isLowerMoebius P hP z hz D
  constructor
  · simpa only [hmain] using
      mainSum_sub_errSum_le_siftedSum (s := s) _ hlower
  · simpa only [hmain] using
      s.siftedSum_le_mainSum_errSum_of_upperMoebius _
        (rosserCoefficient_isUpperMoebius P hP z D)
theorem rosser_sieve_bounds_of_divisor_remainders (s : BoundingSieve) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (hprod : s.prodPrimes = ∏ p ∈ P, p)
    (z : ℕ) (hz : ∀ p ∈ P, p < z) (D : ℝ) (hD : 1 < D)
    (Q : ℕ) (hDQ : D ≤ Q) (E : ℕ → ℝ)
    (hrem : ∀ d ∈ s.prodPrimes.divisors, d ≤ Q → |s.rem d| ≤ E d) :
    s.totalMass * rosserEval P s.nu z false D -
        (∑ d ∈ s.prodPrimes.divisors with d ≤ Q, E d) ≤ s.siftedSum ∧
      s.siftedSum ≤ s.totalMass * rosserEval P s.nu z true D +
        (∑ d ∈ s.prodPrimes.divisors with d ≤ Q, E d) := by
  have herr (upper : Bool) : s.errSum (rosserCoefficient P z upper D) ≤
      ∑ d ∈ s.prodPrimes.divisors with d ≤ Q, E d := by
    rw [Finset.sum_filter]
    apply sum_le_sum
    intro d hd
    by_cases hdQ : d ≤ Q
    · rw [if_pos hdQ]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_rosserCoefficient_le_one P z upper D d)).trans
        (hrem d hd hdQ)
    · rw [if_neg hdQ]
      have hzero := rosserCoefficient_eq_zero_of_level P hP z upper D hD d
        (hDQ.trans (by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hdQ))))
      rw [hzero, abs_zero, zero_mul]
  obtain ⟨hlower, hupper⟩ := rosser_sieve_bounds s P hP hprod z hz D
  exact ⟨(sub_le_sub_left (herr false) _).trans hlower,
    hupper.trans (_root_.add_le_add le_rfl (herr true))⟩
end Chen.LinearSieve
end

-- PrimeSequence
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
noncomputable def primeDensity : ArithmeticFunction ℝ :=
  ⟨fun d => (Nat.totient d : ℝ)⁻¹, by simp⟩
@[simp] theorem primeDensity_apply (d : ℕ) :
    primeDensity d = (Nat.totient d : ℝ)⁻¹ := rfl
end Chen.LinearSieve
end

-- DensityInterval
section
open Finset Filter
open scoped Classical
namespace Chen.LinearSieve
theorem primeDensity_bounds {p : ℕ} (hp : p.Prime) (hodd : 2 < p) :
    0 ≤ primeDensity p ∧ primeDensity p < 1 := by
  simp only [primeDensity_apply, Nat.totient_prime hp]
  constructor
  · positivity
  · apply inv_lt_one_of_one_lt₀
    exact_mod_cast (show 1 < p - 1 by omega)
end Chen.LinearSieve
end

-- DensityRatio
section
open Finset Filter
open scoped Classical
namespace Chen.LinearSieve
theorem sieveProduct_eq_filtered_prod (P : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) :
    sieveProduct P g z = ∏ p ∈ P with p < z, (1 - g p) := by
  have hs : (range z).filter (fun p => p ∈ P) = P.filter (fun p => p < z) := by
    apply Finset.ext
    intro p
    simp only [mem_filter, mem_range, and_comm]
  unfold sieveProduct
  calc
    _ = ∏ p ∈ range z, (if p ∈ P then 1 - g p else 1) := by
      apply prod_congr rfl
      intro p _
      split_ifs <;> simp
    _ = ∏ p ∈ range z with p ∈ P, (1 - g p) := (prod_filter _ _).symm
    _ = _ := by rw [hs]
theorem primeDensity_sieveProduct_pos (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z : ℕ) :
    0 < sieveProduct P primeDensity z := by
  rw [sieveProduct_eq_filtered_prod]
  apply prod_pos
  intro p hp
  exact sub_pos.mpr (primeDensity_bounds (hP p (mem_filter.mp hp).1)
    (hodd p (mem_filter.mp hp).1)).2
end Chen.LinearSieve
end

-- DensityQuantitative
section
open Finset Filter
open scoped Classical
namespace Chen.LinearSieve
theorem primeDensity_sieveProduct_dimension_one [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        sieveProduct P primeDensity (w + 1) / sieveProduct P primeDensity (z + 1) ≤
          (1 + K / Real.log w) * (Real.log z / Real.log w) := (Fact.out : PrimeEstimates).1
end Chen.LinearSieve
end

-- RosserDefect
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
noncomputable def rosserDefect (P : Finset ℕ) (g : ℕ → ℝ)
    (z : ℕ) (upper : Bool) (D : ℝ) : ℝ :=
  if upper then rosserEval P g z upper D - sieveProduct P g z
  else sieveProduct P g z - rosserEval P g z upper D
theorem rosserDefect_nonneg (P : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) (z : ℕ) (upper : Bool) (D : ℝ) :
    0 ≤ rosserDefect P g z upper D := by
  have hb := rosserEval_bounds P g hg z D
  cases upper
  · exact sub_nonneg.mpr hb.1
  · exact sub_nonneg.mpr hb.2
theorem rosserDefect_recursion (P : Finset ℕ) (g : ℕ → ℝ)
    (z : ℕ) (upper : Bool) (D : ℝ) :
    rosserDefect P g z upper D =
      if upper = false ∧ D ≤ (z : ℝ) ^ 2 then sieveProduct P g z else
        ∑ p : Fin z, if (p : ℕ) ∈ P then
          g p * rosserDefect P g p (!upper) (D / p) else 0 := by
  cases upper
  · have hs : (∑ p : Fin z, if (p : ℕ) ∈ P then
        g p * rosserDefect P g p true (D / p) else 0) =
        (∑ p : Fin z, if (p : ℕ) ∈ P then g p * rosserEval P g p true (D / p) else 0) -
        (∑ p : Fin z, if (p : ℕ) ∈ P then g p * sieveProduct P g p else 0) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      simp only [rosserDefect, ↓reduceIte]
      split_ifs <;> ring
    simp only [Bool.not_false, true_and]
    change sieveProduct P g z - rosserEval P g z false D =
      if D ≤ (z : ℝ) ^ 2 then sieveProduct P g z else _
    rw [rosserEval_lower]
    by_cases hstop : D ≤ (z : ℝ) ^ 2
    · simp [hstop]
    · rw [if_neg hstop, if_neg hstop, hs, sieveProduct_buchstab]
      ring
  · have hs : (∑ p : Fin z, if (p : ℕ) ∈ P then
        g p * rosserDefect P g p false (D / p) else 0) =
        (∑ p : Fin z, if (p : ℕ) ∈ P then g p * sieveProduct P g p else 0) -
        (∑ p : Fin z, if (p : ℕ) ∈ P then g p * rosserEval P g p false (D / p) else 0) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro p _
      simp only [rosserDefect, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> ring
    change rosserEval P g z true D - sieveProduct P g z = _
    simp only [Bool.true_eq_false, false_and, ↓reduceIte, Bool.not_true]
    rw [hs, rosserEval_upper, sieveProduct_buchstab]
    ring
noncomputable def rosserRelativeDefect (P : Finset ℕ) (z : ℕ) (upper : Bool) (D : ℝ) : ℝ :=
  rosserDefect P primeDensity z upper D / sieveProduct P primeDensity z
theorem rosserRelativeDefect_nonneg (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (z : ℕ) (upper : Bool) (D : ℝ) : 0 ≤ rosserRelativeDefect P z upper D := by
  apply div_nonneg
  · exact rosserDefect_nonneg P primeDensity
      (fun p hp => ⟨(primeDensity_bounds (hP p hp) (hodd p hp)).1,
        (primeDensity_bounds (hP p hp) (hodd p hp)).2.le⟩) z upper D
  · exact (primeDensity_sieveProduct_pos P hP hodd z).le
theorem rosserRelativeDefect_recursion (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (z : ℕ) (upper : Bool) (D : ℝ) :
    rosserRelativeDefect P z upper D =
      if upper = false ∧ D ≤ (z : ℝ) ^ 2 then 1 else
        ∑ p : Fin z, if (p : ℕ) ∈ P then
          primeDensity p * (sieveProduct P primeDensity p / sieveProduct P primeDensity z) *
            rosserRelativeDefect P p (!upper) (D / p) else 0 := by
  unfold rosserRelativeDefect
  rw [rosserDefect_recursion]
  have hz0 := ne_of_gt (primeDensity_sieveProduct_pos P hP hodd z)
  split_ifs with hstop
  · exact div_self hz0
  · rw [sum_div]
    apply sum_congr rfl
    intro p _
    have hp0 := ne_of_gt (primeDensity_sieveProduct_pos P hP hodd p)
    split_ifs
    · field_simp
    · simp
theorem rosserEval_eq_product_mul_relativeDefect (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z : ℕ) (D : ℝ) :
    rosserEval P primeDensity z false D =
        sieveProduct P primeDensity z * (1 - rosserRelativeDefect P z false D) ∧
      rosserEval P primeDensity z true D =
        sieveProduct P primeDensity z * (1 + rosserRelativeDefect P z true D) := by
  have hz0 := ne_of_gt (primeDensity_sieveProduct_pos P hP hodd z)
  unfold rosserRelativeDefect rosserDefect
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor <;> field_simp <;> ring
end Chen.LinearSieve
end

-- BuchstabMeasure
section
open Finset Filter
open scoped Classical
namespace Chen.LinearSieve
theorem sieveProduct_succ (P : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) :
    sieveProduct P g (z + 1) = sieveProduct P g z * (1 - if z ∈ P then g z else 0) := by
  simp only [sieveProduct, prod_range_succ]
theorem sieveProduct_sub_succ (P : Finset ℕ) (g : ℕ → ℝ) (p : ℕ) :
    sieveProduct P g p - sieveProduct P g (p + 1) =
      if p ∈ P then g p * sieveProduct P g p else 0 := by
  rw [sieveProduct_succ]
  split_ifs <;> ring
theorem sum_buchstab_mass_Ico (P : Finset ℕ) (g : ℕ → ℝ)
    (w z : ℕ) (hwz : w ≤ z) :
    (∑ p ∈ Ico w z, if p ∈ P then g p * sieveProduct P g p else 0) =
      sieveProduct P g w - sieveProduct P g z := by
  induction z, hwz using Nat.le_induction with
  | base => simp
  | succ z hwz ih =>
    rw [sum_Ico_succ_top hwz, ih, ← sieveProduct_sub_succ]
    ring
theorem sum_normalized_buchstab_mass (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (w z : ℕ) (hwz : w ≤ z) :
    (∑ p ∈ Ioc w z, if p ∈ P then
      primeDensity p * (sieveProduct P primeDensity p / sieveProduct P primeDensity (z + 1)) else 0) =
      sieveProduct P primeDensity (w + 1) / sieveProduct P primeDensity (z + 1) - 1 := by
  have hset : Ioc w z = Ico (w + 1) (z + 1) := by
    apply Finset.ext
    intro p
    simp only [mem_Ioc, mem_Ico]
    omega
  have hz0 := ne_of_gt (primeDensity_sieveProduct_pos P hP hodd (z + 1))
  calc
    _ = (∑ p ∈ Ioc w z, if p ∈ P then primeDensity p * sieveProduct P primeDensity p else 0) /
        sieveProduct P primeDensity (z + 1) := by
      rw [sum_div]
      apply sum_congr rfl
      intro p _
      split_ifs <;> ring
    _ = (sieveProduct P primeDensity (w + 1) - sieveProduct P primeDensity (z + 1)) /
        sieveProduct P primeDensity (z + 1) := by
      rw [hset, sum_buchstab_mass_Ico P primeDensity _ _ (by omega)]
    _ = _ := by rw [sub_div, div_self hz0]
theorem normalized_buchstab_mass_nonneg (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z p : ℕ) :
    0 ≤ if p ∈ P then
      primeDensity p * (sieveProduct P primeDensity p / sieveProduct P primeDensity z) else 0 := by
  split_ifs with hp
  · exact mul_nonneg (primeDensity_bounds (hP p hp) (hodd p hp)).1
      (div_pos (primeDensity_sieveProduct_pos P hP hodd p)
        (primeDensity_sieveProduct_pos P hP hodd z)).le
  · exact le_rfl
end Chen.LinearSieve
end

-- WeightedBuchstab
section
open Finset MeasureTheory
open scoped Classical
namespace Chen.LinearSieve
noncomputable def buchstabCoefficient (P : Finset ℕ) (z p : ℕ) : ℝ :=
  if p ∈ P then primeDensity p *
    (sieveProduct P primeDensity p / sieveProduct P primeDensity (z + 1)) else 0
end Chen.LinearSieve
end

-- BuchstabError
section
open Finset MeasureTheory
namespace Chen.LinearSieve
noncomputable def logSieveKernel (t : ℝ) : ℝ := 1 / (t * Real.log t ^ 2)
theorem continuousOn_logSieveKernel (w z : ℝ) (hw : 2 ≤ w) :
    ContinuousOn logSieveKernel (Set.Icc w z) := by
  have ht0 : ∀ t ∈ Set.Icc w z, t ≠ 0 := fun t ht => ne_of_gt (by linarith [ht.1])
  have hlog := continuousOn_id.log ht0
  have hlog0 : ∀ t ∈ Set.Icc w z, Real.log t ≠ 0 :=
    fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
  exact continuousOn_const.div (continuousOn_id.mul (hlog.pow 2))
    (fun t ht => mul_ne_zero (ht0 t ht) (pow_ne_zero _ (hlog0 t ht)))
end Chen.LinearSieve
end

-- SieveParameter
section
open Finset MeasureTheory
namespace Chen.LinearSieve
noncomputable def sieveParameter (D t : ℝ) : ℝ := Real.log D / Real.log t
theorem sieveParameter_pos {D t : ℝ} (hD : 1 < D) (ht : 1 < t) :
    0 < sieveParameter D t := div_pos (Real.log_pos hD) (Real.log_pos ht)
theorem sieveParameter_div_self (D t : ℝ) (hD : 0 < D) (ht : 1 < t) :
    sieveParameter (D / t) t = sieveParameter D t - 1 := by
  have ht0 : t ≠ 0 := by linarith
  rw [sieveParameter, Real.log_div hD.ne' ht0, sub_div,
    div_self (Real.log_pos ht).ne']
  rfl
theorem sieveParameter_antitone {D : ℝ} (hD : 1 < D) :
    AntitoneOn (sieveParameter D) (Set.Ioi 1) := by
  intro x hx y hy hxy
  exact div_le_div_of_nonneg_left (Real.log_pos hD).le (Real.log_pos hx)
    (Real.log_le_log (lt_trans zero_lt_one hx) hxy)
theorem sieveParameter_mem_Icc {D w z t : ℝ} (hD : 1 < D) (hw : 2 ≤ w)
    (ht : t ∈ Set.Icc w z) :
    sieveParameter D t ∈ Set.Icc (sieveParameter D z) (sieveParameter D w) := by
  have ha := sieveParameter_antitone hD
  have hw1 : w ∈ Set.Ioi 1 := by change 1 < w; linarith
  have ht1 : t ∈ Set.Ioi 1 := by change 1 < t; linarith [ht.1]
  have hz1 : z ∈ Set.Ioi 1 := by change 1 < z; linarith [ht.1, ht.2]
  exact ⟨ha ht1 hz1 ht.2, ha hw1 ht1 ht.1⟩
theorem hasDerivAt_sieveParameter (D t : ℝ) (ht : 1 < t) :
    HasDerivAt (sieveParameter D) (-Real.log D * logSieveKernel t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl0 := (Real.log_pos ht).ne'
  convert! (hasDerivAt_const t (Real.log D)).fun_div (Real.hasDerivAt_log ht0) hl0 using 1
  dsimp [logSieveKernel]
  field_simp
  ring
theorem continuousOn_sieveParameter (D w z : ℝ) (hw : 2 ≤ w) :
    ContinuousOn (sieveParameter D) (Set.Icc w z) := by
  intro t ht
  exact (hasDerivAt_sieveParameter D t (by linarith [ht.1])).continuousAt.continuousWithinAt
theorem integral_sieveParameter_substitution (D w z : ℝ)
    (hD : 1 < D) (hw : 2 ≤ w) (hwz : w ≤ z) (H : ℝ → ℝ)
    (hH : ContinuousOn H (Set.Icc (sieveParameter D z) (sieveParameter D w))) :
    Real.log z * (∫ t in Set.Ioc w z, H (sieveParameter D t) * logSieveKernel t) =
      (1 / sieveParameter D z) *
        ∫ s in Set.Ioc (sieveParameter D z) (sieveParameter D w), H s := by
  have hlimits : sieveParameter D z ≤ sieveParameter D w :=
    (sieveParameter_mem_Icc hD hw (show z ∈ Set.Icc w z from ⟨hwz, le_rfl⟩)).2
  have hmaps : sieveParameter D '' Set.uIcc w z ⊆
      Set.Icc (sieveParameter D z) (sieveParameter D w) := by
    rintro s ⟨t, ht, rfl⟩
    apply sieveParameter_mem_Icc hD hw
    simpa only [Set.uIcc_of_le hwz] using ht
  have hderiv : ∀ t ∈ Set.uIcc w z,
      HasDerivAt (sieveParameter D) (-Real.log D * logSieveKernel t) t := by
    intro t ht
    rw [Set.uIcc_of_le hwz] at ht
    exact hasDerivAt_sieveParameter D t (by linarith [ht.1])
  have hc : ContinuousOn (fun t => -Real.log D * logSieveKernel t) (Set.uIcc w z) := by
    rw [Set.uIcc_of_le hwz]
    exact continuousOn_const.mul (continuousOn_logSieveKernel w z hw)
  have hsub := intervalIntegral.integral_comp_mul_deriv' hderiv hc (hH.mono hmaps)
  rw [intervalIntegral.integral_of_le hwz,
    intervalIntegral.integral_symm (sieveParameter D z) (sieveParameter D w),
    intervalIntegral.integral_of_le hlimits] at hsub
  have he : (∫ t in Set.Ioc w z, (H ∘ sieveParameter D) t *
      (-Real.log D * logSieveKernel t)) =
        -Real.log D * ∫ t in Set.Ioc w z, H (sieveParameter D t) * logSieveKernel t := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t _
    dsimp only [Function.comp_def]
    ring
  rw [he] at hsub
  have hL : Real.log D ≠ 0 := (Real.log_pos hD).ne'
  have hlz : Real.log z ≠ 0 := (Real.log_pos (by linarith)).ne'
  unfold sieveParameter at hsub ⊢
  field_simp
  nlinarith [hsub]
end Chen.LinearSieve
end

-- BuchstabParameter
section
open Finset MeasureTheory
namespace Chen.LinearSieve
theorem sieveParameter_weight_log_growth (D w z : ℝ)
    (hD : 1 < D) (hw : 2 ≤ w) (hwz : w ≤ z) (H : ℝ → ℝ)
    (hH : AntitoneOn (fun s => s * H s)
      (Set.Icc (sieveParameter D z) (sieveParameter D w))) :
    ∀ t ∈ Set.Icc w z, H (sieveParameter D t) * Real.log z ≤
      H (sieveParameter D z) * Real.log t := by
  intro t ht
  have hst := sieveParameter_mem_Icc hD hw ht
  have hsz := sieveParameter_mem_Icc hD hw (show z ∈ Set.Icc w z from ⟨hwz, le_rfl⟩)
  have hs := hH hsz hst hst.1
  have hL : 0 < Real.log D := Real.log_pos hD
  have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hs' : Real.log D * (H (sieveParameter D t) / Real.log t) ≤
      Real.log D * (H (sieveParameter D z) / Real.log z) := by
    simpa only [sieveParameter, div_mul_eq_mul_div, mul_div_assoc] using hs
  exact (div_le_div_iff₀ hlt hlz).mp ((mul_le_mul_iff_right₀ hL).mp hs')
end Chen.LinearSieve
end

-- RosserIntegralStep
section
open Finset MeasureTheory
open scoped Classical
namespace Chen.LinearSieve
noncomputable def rosserDefectPrefix (P : Finset ℕ) (z : ℕ) (upper : Bool)
    (D : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ range (m + 1), buchstabCoefficient P z p *
    rosserRelativeDefect P p (!upper) (D / p)
theorem rosserRelativeDefect_split (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (z m : ℕ) (hmz : m ≤ z) (upper : Bool) (D : ℝ)
    (hactive : ¬(upper = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2)) :
    rosserRelativeDefect P (z + 1) upper D = rosserDefectPrefix P z upper D m +
      ∑ p ∈ Ioc m z, buchstabCoefficient P z p *
        rosserRelativeDefect P p (!upper) (D / p) := by
  rw [rosserRelativeDefect_recursion P hP hodd, if_neg hactive]
  have hsum : (∑ p : Fin (z + 1), if (p : ℕ) ∈ P then
      primeDensity p * (sieveProduct P primeDensity p / sieveProduct P primeDensity (z + 1)) *
        rosserRelativeDefect P p (!upper) (D / p) else 0) =
      ∑ p ∈ range (z + 1), buchstabCoefficient P z p *
        rosserRelativeDefect P p (!upper) (D / p) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro p _
    unfold buchstabCoefficient
    split_ifs <;> simp
  rw [hsum]
  have hset : Ioc m z = Ico (m + 1) (z + 1) := by
    ext p
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hset, rosserDefectPrefix]
  exact (sum_range_add_sum_Ico _ (show m + 1 ≤ z + 1 by omega)).symm
end Chen.LinearSieve
end

-- ContinuousTail
section
open MeasureTheory Set
namespace Chen.LinearSieve
noncomputable def tailCutoff (c B s : ℝ) : ℝ := min (max s c) B
theorem tailCutoff_mem (c B s : ℝ) (hcB : c ≤ B) : tailCutoff c B s ∈ Icc c B := by
  exact ⟨le_min (le_max_right _ _) hcB, min_le_right _ _⟩
theorem tailCutoff_monotone (c B : ℝ) : Monotone (tailCutoff c B) := by
  intro s t hst
  exact min_le_min (max_le_max hst le_rfl) le_rfl
theorem continuous_tailCutoff (c B : ℝ) : Continuous (tailCutoff c B) :=
  (continuous_id.max continuous_const).min continuous_const
noncomputable def continuousTail (c B : ℝ) (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ t in tailCutoff c B s..B, h t) / s
theorem continuousTail_eq_zero (c B : ℝ) (h : ℝ → ℝ) (s : ℝ) (hs : B ≤ s) :
    continuousTail c B h s = 0 := by
  have hm : B ≤ max s c := hs.trans (le_max_left _ _)
  simp [continuousTail, tailCutoff, min_eq_right hm]
theorem mul_continuousTail (c B : ℝ) (h : ℝ → ℝ) (s : ℝ) (hs : s ≠ 0) :
    s * continuousTail c B h s = ∫ t in tailCutoff c B s..B, h t := by
  unfold continuousTail
  field_simp
theorem continuousTail_nonneg (c B : ℝ) (hcB : c ≤ B) (h : ℝ → ℝ)
    (hh : ∀ t ∈ Icc c B, 0 ≤ h t) (s : ℝ) (hs : 0 < s) :
    0 ≤ continuousTail c B h s := by
  apply div_nonneg _ hs.le
  apply intervalIntegral.integral_nonneg (tailCutoff_mem c B s hcB).2
  intro t ht
  exact hh t ⟨(tailCutoff_mem c B s hcB).1.trans ht.1, ht.2⟩
theorem continuousOn_continuousTail (c B : ℝ) (hcB : c ≤ B) (h : ℝ → ℝ)
    (hh : ContinuousOn h (Icc c B)) : ContinuousOn (continuousTail c B h) (Ioi 0) := by
  have hi : IntegrableOn h (uIcc c B) := by
    rw [uIcc_of_le hcB]
    exact hh.integrableOn_Icc
  have hp := intervalIntegral.continuousOn_primitive_interval_left hi
  rw [uIcc_of_le hcB] at hp
  have hcomp : ContinuousOn (fun s => ∫ t in tailCutoff c B s..B, h t) (Ioi 0) :=
    hp.comp (continuous_tailCutoff c B).continuousOn (fun s _ => tailCutoff_mem c B s hcB)
  exact hcomp.div continuousOn_id (fun s hs => ne_of_gt hs)
theorem antitoneOn_mul_continuousTail (c B : ℝ) (hcB : c ≤ B) (h : ℝ → ℝ)
    (hhc : ContinuousOn h (Icc c B)) (hh : ∀ t ∈ Icc c B, 0 ≤ h t) :
    AntitoneOn (fun s => s * continuousTail c B h s) (Ioi 0) := by
  intro s hs t ht hst
  dsimp only
  rw [mul_continuousTail c B h s (ne_of_gt hs), mul_continuousTail c B h t (ne_of_gt ht)]
  have hsi := tailCutoff_mem c B s hcB
  have hti := tailCutoff_mem c B t hcB
  have hic : ContinuousOn h (Icc (tailCutoff c B s) B) :=
    hhc.mono (Icc_subset_Icc hsi.1 le_rfl)
  have hi : IntervalIntegrable h volume (tailCutoff c B s) B := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hsi.2] using hic
  apply intervalIntegral.integral_mono_interval (tailCutoff_monotone c B hst) hti.2 le_rfl _ hi
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro x hx
  exact hh x ⟨hsi.1.trans hx.1.le, hx.2⟩
theorem antitoneOn_continuousTail (c B : ℝ) (hcB : c ≤ B) (h : ℝ → ℝ)
    (hhc : ContinuousOn h (Icc c B)) (hh : ∀ t ∈ Icc c B, 0 ≤ h t) :
    AntitoneOn (continuousTail c B h) (Ioi 0) := by
  intro s hs t ht hst
  have hmul := antitoneOn_mul_continuousTail c B hcB h hhc hh hs ht hst
  have hn := continuousTail_nonneg c B hcB h hh s hs
  have hsn : 0 < s := hs
  nlinarith
end Chen.LinearSieve
end

-- ContinuousTerms
section
open MeasureTheory Set
namespace Chen.LinearSieve
noncomputable def rosserContinuousCutoff (n : ℕ) : ℝ := if Even n then 2 else 3
theorem rosserContinuousCutoff_bounds (n : ℕ) :
    2 ≤ rosserContinuousCutoff n ∧ rosserContinuousCutoff n ≤ 3 := by
  unfold rosserContinuousCutoff
  split_ifs <;> norm_num
noncomputable def rosserContinuousTerm : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => continuousTail 0 3 (fun _ => 1)
  | n + 2 => continuousTail (rosserContinuousCutoff (n + 2)) ((n : ℝ) + 4)
      (fun t => rosserContinuousTerm (n + 1) (t - 1))
theorem rosserContinuousTerm_one (s : ℝ) (hs : 0 < s) :
    rosserContinuousTerm 1 s = max (3 - s) 0 / s := by
  simp only [rosserContinuousTerm, continuousTail, tailCutoff, max_eq_left hs.le,
    intervalIntegral.integral_const, smul_eq_mul, mul_one]
  congr 1
  by_cases hs3 : s ≤ 3
  · rw [min_eq_left hs3, max_eq_left (by linarith)]
  · rw [min_eq_right (le_of_not_ge hs3), max_eq_right (by linarith)]
    ring
theorem rosserContinuousTerm_properties (n : ℕ) :
    ContinuousOn (rosserContinuousTerm n) (Ioi 0) ∧
      (∀ s ∈ Ioi 0, 0 ≤ rosserContinuousTerm n s) ∧
      AntitoneOn (rosserContinuousTerm n) (Ioi 0) ∧
      AntitoneOn (fun s => s * rosserContinuousTerm n s) (Ioi 0) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    exact ⟨continuousOn_const, fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
      fun _ _ _ _ _ => by simp [rosserContinuousTerm]⟩
  | one =>
    exact ⟨continuousOn_continuousTail 0 3 (by norm_num) _ continuousOn_const,
      fun s hs => continuousTail_nonneg 0 3 (by norm_num) _ (by intro; norm_num) s hs,
      antitoneOn_continuousTail 0 3 (by norm_num) _ continuousOn_const (by intro; norm_num),
      antitoneOn_mul_continuousTail 0 3 (by norm_num) _ continuousOn_const (by intro; norm_num)⟩
  | more n _ ih =>
    have hc := rosserContinuousCutoff_bounds (n + 2)
    have hcB : rosserContinuousCutoff (n + 2) ≤ (n : ℝ) + 4 := by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith
    have hm : MapsTo (fun t : ℝ => t - 1)
        (Icc (rosserContinuousCutoff (n + 2)) ((n : ℝ) + 4)) (Ioi 0) := by
      intro t ht
      change 0 < t - 1
      linarith [ht.1]
    have hcont : ContinuousOn (fun t => rosserContinuousTerm (n + 1) (t - 1))
        (Icc (rosserContinuousCutoff (n + 2)) ((n : ℝ) + 4)) :=
      ih.1.comp (continuousOn_id.sub continuousOn_const) hm
    have hnonneg : ∀ t ∈ Icc (rosserContinuousCutoff (n + 2)) ((n : ℝ) + 4),
        0 ≤ rosserContinuousTerm (n + 1) (t - 1) := fun t ht => ih.2.1 _ (hm ht)
    exact ⟨continuousOn_continuousTail _ _ hcB _ hcont,
      fun s hs => continuousTail_nonneg _ _ hcB _ hnonneg s hs,
      antitoneOn_continuousTail _ _ hcB _ hcont hnonneg,
      antitoneOn_mul_continuousTail _ _ hcB _ hcont hnonneg⟩
theorem continuousOn_rosserContinuousTerm (n : ℕ) :
    ContinuousOn (rosserContinuousTerm n) (Ioi 0) := (rosserContinuousTerm_properties n).1
theorem rosserContinuousTerm_nonneg (n : ℕ) (s : ℝ) (hs : 0 < s) :
    0 ≤ rosserContinuousTerm n s := (rosserContinuousTerm_properties n).2.1 s hs
theorem antitoneOn_rosserContinuousTerm (n : ℕ) :
    AntitoneOn (rosserContinuousTerm n) (Ioi 0) := (rosserContinuousTerm_properties n).2.2.1
theorem antitoneOn_mul_rosserContinuousTerm (n : ℕ) :
    AntitoneOn (fun s => s * rosserContinuousTerm n s) (Ioi 0) :=
  (rosserContinuousTerm_properties n).2.2.2
theorem rosserContinuousTerm_eq_zero (n : ℕ) (s : ℝ) (hs : (n : ℝ) + 2 ≤ s) :
    rosserContinuousTerm n s = 0 := by
  rcases n with _ | (_ | n)
  · rfl
  · exact continuousTail_eq_zero 0 3 _ s (by norm_num at hs ⊢; exact hs)
  · exact continuousTail_eq_zero _ _ _ s (by push_cast at hs; linarith)
end Chen.LinearSieve
end

-- ContinuousTailDerivative
section
open MeasureTheory Set Filter
open scoped Topology
namespace Chen.LinearSieve
theorem continuousTail_eq_integral_of_zero (c B : ℝ) (h : ℝ → ℝ)
    (hzero : ∀ t, B ≤ t → h t = 0) (s : ℝ) (hs : c ≤ s) :
    continuousTail c B h s = (∫ t in s..B, h t) / s := by
  by_cases hsB : s ≤ B
  · simp [continuousTail, tailCutoff, max_eq_left hs, min_eq_left hsB]
  · rw [continuousTail_eq_zero c B h s (le_of_not_ge hsB)]
    have hI : (∫ t in B..s, h t) = 0 := by
      calc
        _ = ∫ _ in B..s, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le (le_of_not_ge hsB)] at ht
          exact hzero t ht.1
        _ = 0 := by simp
    rw [intervalIntegral.integral_symm B s, hI]
    simp
theorem hasDerivAt_continuousTail (c B : ℝ) (hc : 0 ≤ c) (hcB : c ≤ B)
    (h : ℝ → ℝ) (hh : ContinuousOn h (Ici c)) (hzero : ∀ t, B ≤ t → h t = 0)
    (s : ℝ) (hs : c < s) :
    HasDerivAt (continuousTail c B h) (-(h s + continuousTail c B h s) / s) s := by
  have hs0 : 0 < s := hc.trans_lt hs
  have hi : IntervalIntegrable h volume s B := by
    apply ContinuousOn.intervalIntegrable
    apply hh.mono
    intro t ht
    exact (le_min hs.le hcB).trans ht.1
  have hcont : ContinuousAt h s := (hh s hs.le).continuousAt (Ici_mem_nhds hs)
  have hm : StronglyMeasurableAtFilter h (𝓝 s) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hh.mono Ioi_subset_Ici_self) s hs
  have hI := intervalIntegral.integral_hasDerivAt_left hi hm hcont
  have hquot : HasDerivAt (fun x => (∫ t in x..B, h t) / x)
      (-(h s + continuousTail c B h s) / s) s := by
    convert! hI.fun_div (hasDerivAt_id s) hs0.ne' using 1
    dsimp only [id_eq]
    rw [continuousTail_eq_integral_of_zero c B h hzero s hs.le]
    field_simp
    ring
  apply hquot.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with t ht
  exact continuousTail_eq_integral_of_zero c B h hzero t ht.le
end Chen.LinearSieve
end

-- ContinuousTermDerivative
section
open MeasureTheory Set
namespace Chen.LinearSieve
theorem continuousOn_shift_rosserContinuousTerm (n : ℕ) :
    ContinuousOn (fun s => rosserContinuousTerm n (s - 1)) (Ioi 1) := by
  apply (continuousOn_rosserContinuousTerm n).comp (continuousOn_id.sub continuousOn_const)
  intro s hs
  change 0 < s - 1
  exact sub_pos.mpr hs
theorem hasDerivAt_rosserContinuousTerm (n : ℕ) (s : ℝ)
    (hs : rosserContinuousCutoff (n + 2) < s) :
    HasDerivAt (rosserContinuousTerm (n + 2))
      (-(rosserContinuousTerm (n + 1) (s - 1) + rosserContinuousTerm (n + 2) s) / s) s := by
  have hc := rosserContinuousCutoff_bounds (n + 2)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcont : ContinuousOn (fun t => rosserContinuousTerm (n + 1) (t - 1))
      (Ici (rosserContinuousCutoff (n + 2))) := by
    apply (continuousOn_shift_rosserContinuousTerm (n + 1)).mono
    intro t ht
    change 1 < t
    linarith [show rosserContinuousCutoff (n + 2) ≤ t from ht]
  exact hasDerivAt_continuousTail _ _ (by linarith) (by linarith) _ hcont
    (fun t ht => rosserContinuousTerm_eq_zero (n + 1) (t - 1) (by push_cast; linarith)) s hs
theorem hasDerivAt_mul_rosserContinuousTerm (n : ℕ) (s : ℝ)
    (hs : rosserContinuousCutoff (n + 2) < s) :
    HasDerivAt (fun s => s * rosserContinuousTerm (n + 2) s)
      (-rosserContinuousTerm (n + 1) (s - 1)) s := by
  have hc := (rosserContinuousCutoff_bounds (n + 2)).1
  have hs0 : s ≠ 0 := by linarith
  convert! (hasDerivAt_id s).mul (hasDerivAt_rosserContinuousTerm n s hs) using 1
  dsimp only [id_eq]
  field_simp
  ring
theorem mul_rosserContinuousTerm_constant_below (n : ℕ) (s : ℝ)
    (hs0 : 0 < s) (hs : s ≤ rosserContinuousCutoff (n + 2)) :
    s * rosserContinuousTerm (n + 2) s = rosserContinuousCutoff (n + 2) *
      rosserContinuousTerm (n + 2) (rosserContinuousCutoff (n + 2)) := by
  have hc := rosserContinuousCutoff_bounds (n + 2)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  change s * continuousTail _ _ _ s = rosserContinuousCutoff (n + 2) * continuousTail _ _ _ _
  rw [mul_continuousTail _ _ _ _ hs0.ne', mul_continuousTail _ _ _ _ (by linarith)]
  simp only [tailCutoff, max_eq_right hs, max_self]
theorem antitoneOn_mul_shift_rosserContinuousTerm (n : ℕ) :
    AntitoneOn (fun s => s * rosserContinuousTerm n (s - 1)) (Ioi 1) := by
  intro s hs t ht hst
  have hs0 : 0 < s - 1 := sub_pos.mpr hs
  have ht0 : 0 < t - 1 := sub_pos.mpr ht
  have hst' : s - 1 ≤ t - 1 := sub_le_sub_right hst 1
  have hw := antitoneOn_mul_rosserContinuousTerm n hs0 ht0 hst'
  have hf := antitoneOn_rosserContinuousTerm n hs0 ht0 hst'
  dsimp only at hw hf ⊢
  nlinarith
end Chen.LinearSieve
end

-- ContinuousPartials
section
open Finset MeasureTheory Set Filter
namespace Chen.LinearSieve
noncomputable def upperContinuousPartial (N : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ range (N + 1), rosserContinuousTerm (2 * k + 1) s
noncomputable def lowerContinuousPartial (N : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ range N, rosserContinuousTerm (2 * k + 2) s
theorem lowerContinuousPartial_succ (N : ℕ) (s : ℝ) :
    lowerContinuousPartial (N + 1) s = lowerContinuousPartial N s +
      rosserContinuousTerm (2 * N + 2) s := sum_range_succ _ _
end Chen.LinearSieve
end

-- ContinuousTailMass
section
open MeasureTheory Set
open scoped Topology
namespace Chen.LinearSieve
theorem integral_tail_primitive (c B : ℝ) (hcB : c ≤ B) (h : ℝ → ℝ)
    (hh : ContinuousOn h (Icc c B)) :
    (∫ s in c..B, ∫ t in s..B, h t) = ∫ t in c..B, (t - c) * h t := by
  have hi : IntegrableOn h (uIcc c B) := by
    rw [uIcc_of_le hcB]
    exact hh.integrableOn_Icc
  have hp := intervalIntegral.continuousOn_primitive_interval_left hi
  have hderiv : ∀ s ∈ Ioo (min c B) (max c B),
      HasDerivAt (fun s => ∫ t in s..B, h t) (-h s) s := by
    intro s hs
    rw [min_eq_left hcB, max_eq_right hcB] at hs
    have hsi : IntervalIntegrable h volume s B := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs.2.le]
      exact hh.mono (Icc_subset_Icc hs.1.le le_rfl)
    exact intervalIntegral.integral_hasDerivAt_left hsi
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hh.mono Ioo_subset_Icc_self) s hs)
      ((hh s ⟨hs.1.le, hs.2.le⟩).continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ => t - c) (u' := fun _ => 1)
    (v := fun s => ∫ t in s..B, h t) (v' := fun t => -h t)
    (continuousOn_id.sub continuousOn_const) hp
    (fun t _ => (hasDerivAt_id t).sub_const c) hderiv
    (intervalIntegrable_const) hi.intervalIntegrable.neg
  have he : (∫ t in c..B, (t - c) * -h t) = -(∫ t in c..B, (t - c) * h t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [he] at hparts
  simp only [intervalIntegral.integral_same, mul_zero, sub_self, zero_mul, zero_sub,
    one_mul] at hparts
  linarith
theorem integral_mul_continuousTail (a c B : ℝ) (ha : 0 < a) (hac : a ≤ c)
    (hcB : c ≤ B) (h : ℝ → ℝ) (hh : ContinuousOn h (Icc c B)) :
    (∫ s in a..B, s * continuousTail c B h s) = ∫ t in c..B, (t - a) * h t := by
  have hc : ContinuousOn (fun s => s * continuousTail c B h s) (Icc a B) :=
    continuousOn_id.mul ((continuousOn_continuousTail c B hcB h hh).mono
      (fun s hs => ha.trans_le hs.1))
  have hia : IntervalIntegrable (fun s => s * continuousTail c B h s) volume a c := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hac]
    exact hc.mono (Icc_subset_Icc le_rfl hcB)
  have hic : IntervalIntegrable (fun s => s * continuousTail c B h s) volume c B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcB]
    exact hc.mono (Icc_subset_Icc hac le_rfl)
  have hleft : (∫ s in a..c, s * continuousTail c B h s) =
      (c - a) * ∫ t in c..B, h t := by
    calc
      _ = ∫ _ in a..c, (∫ t in c..B, h t) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hac] at hs
        dsimp only
        rw [mul_continuousTail c B h s (ha.trans_le hs.1).ne']
        simp only [tailCutoff, max_eq_right hs.2, min_eq_left hcB]
      _ = _ := by simp
  have hright : (∫ s in c..B, s * continuousTail c B h s) =
      ∫ t in c..B, (t - c) * h t := by
    rw [← integral_tail_primitive c B hcB h hh]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hcB] at hs
    dsimp only
    rw [mul_continuousTail c B h s (ha.trans_le (hac.trans hs.1)).ne']
    simp only [tailCutoff, max_eq_left hs.1, min_eq_left hs.2]
  have hih : IntervalIntegrable h volume c B := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hcB] using hh
  have hiw : IntervalIntegrable (fun t => (t - c) * h t) volume c B := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcB]
    exact (continuousOn_id.sub continuousOn_const).mul hh
  rw [← intervalIntegral.integral_add_adjacent_intervals hia hic, hleft, hright,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hih.const_mul _) hiw]
  apply intervalIntegral.integral_congr
  intro t _
  ring
end Chen.LinearSieve
end

-- ContinuousMass
section
open MeasureTheory Set
namespace Chen.LinearSieve
noncomputable def oddContinuousMass (N : ℕ) : ℝ :=
  ∫ s in (1 : ℝ)..(2 * N : ℕ) + 3, s * rosserContinuousTerm (2 * N + 1) s
noncomputable def evenContinuousMass (N : ℕ) : ℝ :=
  ∫ s in (2 : ℝ)..(2 * N : ℕ) + 4, s * rosserContinuousTerm (2 * N + 2) s
theorem oddContinuousMass_nonneg (N : ℕ) : 0 ≤ oddContinuousMass N := by
  unfold oddContinuousMass
  apply intervalIntegral.integral_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)])
  intro s hs
  have hs0 : 0 < s := by linarith [hs.1]
  exact mul_nonneg hs0.le (rosserContinuousTerm_nonneg _ s hs0)
private theorem continuousOn_shift_term_interval (n : ℕ) (c B : ℝ) (hc : 2 ≤ c) :
    ContinuousOn (fun t => rosserContinuousTerm n (t - 1)) (Icc c B) := by
  apply (continuousOn_shift_rosserContinuousTerm n).mono
  intro t ht
  change 1 < t
  linarith [ht.1]
theorem evenContinuousMass_eq_integral (N : ℕ) :
    evenContinuousMass N =
      ∫ t in (1 : ℝ)..(2 * N : ℕ) + 3, (t - 1) * rosserContinuousTerm (2 * N + 1) t := by
  have hc : rosserContinuousCutoff (2 * N + 2) = 2 := by
    simp [rosserContinuousCutoff, Nat.even_add]
  unfold evenContinuousMass
  simp only [rosserContinuousTerm, hc]
  rw [integral_mul_continuousTail 2 2 _ (by norm_num) le_rfl
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)]) _
    (continuousOn_shift_term_interval _ _ _ le_rfl)]
  have he : (fun t : ℝ => (t - 2) * rosserContinuousTerm (2 * N + 1) (t - 1)) =
      (fun t => ((t - 1) - 1) * rosserContinuousTerm (2 * N + 1) (t - 1)) := by
    funext t
    congr 1
    ring
  rw [he, intervalIntegral.integral_comp_sub_right (fun t =>
    (t - 1) * rosserContinuousTerm (2 * N + 1) t) 1]
  norm_num
  congr 1
  ring
theorem evenContinuousTerm_two_eq_integral (N : ℕ) :
    2 * rosserContinuousTerm (2 * N + 2) 2 =
      ∫ t in (1 : ℝ)..(2 * N : ℕ) + 3, rosserContinuousTerm (2 * N + 1) t := by
  have hc : rosserContinuousCutoff (2 * N + 2) = 2 := by
    simp [rosserContinuousCutoff, Nat.even_add]
  change 2 * continuousTail _ _ _ 2 = _
  rw [hc, mul_continuousTail _ _ _ _ (by norm_num)]
  have hB : (2 : ℝ) ≤ (2 * N : ℕ) + 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)]
  simp only [tailCutoff, max_self, min_eq_left hB]
  rw [intervalIntegral.integral_comp_sub_right (rosserContinuousTerm (2 * N + 1)) 1]
  norm_num
  congr 1
  ring
theorem evenContinuousMass_balance (N : ℕ) :
    evenContinuousMass N + 2 * rosserContinuousTerm (2 * N + 2) 2 = oddContinuousMass N := by
  rw [evenContinuousMass_eq_integral, evenContinuousTerm_two_eq_integral]
  have hh : ContinuousOn (rosserContinuousTerm (2 * N + 1))
      (Icc (1 : ℝ) ((2 * N : ℕ) + 3)) :=
    (continuousOn_rosserContinuousTerm _).mono (fun t ht => by change 0 < t; linarith [ht.1])
  have hB : (1 : ℝ) ≤ (2 * N : ℕ) + 3 := by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)]
  have hi : IntervalIntegrable (rosserContinuousTerm (2 * N + 1)) volume 1 ((2 * N : ℕ) + 3) := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hB] using hh
  have hiw : IntervalIntegrable (fun t => (t - 1) * rosserContinuousTerm (2 * N + 1) t)
      volume 1 ((2 * N : ℕ) + 3) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hB]
    exact (continuousOn_id.sub continuousOn_const).mul hh
  rw [← intervalIntegral.integral_add hiw hi]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  ring
theorem oddContinuousMass_succ (N : ℕ) : oddContinuousMass (N + 1) = evenContinuousMass N := by
  have hn : 2 * (N + 1) + 1 = (2 * N + 1) + 2 := by omega
  have hc : rosserContinuousCutoff ((2 * N + 1) + 2) = 3 := by
    simp [rosserContinuousCutoff, Nat.even_add]
  have hB : ((2 * (N + 1) : ℕ) : ℝ) + 3 = ((2 * N + 1 : ℕ) : ℝ) + 4 := by push_cast; ring
  unfold oddContinuousMass
  rw [hn, hB]
  rw [rosserContinuousTerm, hc]
  rw [integral_mul_continuousTail 1 3 _ (by norm_num) (by norm_num)
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N + 1)]) _
    (continuousOn_shift_term_interval _ _ _ (by norm_num))]
  rw [intervalIntegral.integral_comp_sub_right (fun t => t * rosserContinuousTerm ((2 * N + 1) + 1) t) 1]
  have hn' : (2 * N + 1) + 1 = 2 * N + 2 := by omega
  rw [hn']
  unfold evenContinuousMass
  congr 1 <;> push_cast <;> ring
theorem oddContinuousMass_zero : oddContinuousMass 0 = 2 := by
  unfold oddContinuousMass
  norm_num only [Nat.mul_zero, Nat.cast_zero, zero_add]
  calc
    _ = ∫ s in (1 : ℝ)..3, (3 - s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      dsimp only
      rw [rosserContinuousTerm_one s hs0, max_eq_left (sub_nonneg.mpr hs.2)]
      field_simp
    _ = 2 := by
      change (∫ s in (1 : ℝ)..3, 3 - id s) = 2
      rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable _ _)]
      norm_num [integral_id]
end Chen.LinearSieve
end

-- ContinuousConvergence
section
open Finset MeasureTheory Set
namespace Chen.LinearSieve
theorem continuous_mass_partial_identity (N : ℕ) :
    oddContinuousMass N + 2 * lowerContinuousPartial N 2 = 2 := by
  induction N with
  | zero => simp [oddContinuousMass_zero, lowerContinuousPartial]
  | succ N ih =>
    rw [oddContinuousMass_succ, lowerContinuousPartial_succ]
    linarith [evenContinuousMass_balance N]
theorem lowerContinuousPartial_le_one (N : ℕ) (s : ℝ) (hs : 2 ≤ s) :
    lowerContinuousPartial N s ≤ 1 := by
  have h2 : lowerContinuousPartial N 2 ≤ 1 := by
    linarith [continuous_mass_partial_identity N, oddContinuousMass_nonneg N]
  apply le_trans _ h2
  apply sum_le_sum
  intro k _
  exact antitoneOn_rosserContinuousTerm (2 * k + 2) (by norm_num) (by change 0 < s; linarith) hs
theorem summable_even_rosserContinuousTerm (s : ℝ) (hs : 2 ≤ s) :
    Summable (fun N => rosserContinuousTerm (2 * N + 2) s) := by
  apply summable_of_sum_range_le (c := 1)
    (fun N => rosserContinuousTerm_nonneg _ s (by linarith))
  intro N
  exact lowerContinuousPartial_le_one N s hs
theorem oddContinuousTerm_pointwise_bound (N : ℕ) (s : ℝ) (hs : 1 < s) :
    (min s 2 - 1) * rosserContinuousTerm (2 * N + 1) s ≤
      2 * rosserContinuousTerm (2 * N + 2) 2 := by
  let a : ℝ := min s 2
  have ha : 1 < a := lt_min hs (by norm_num)
  have ha2 : a ≤ 2 := min_le_right _ _
  have has : a ≤ s := min_le_left _ _
  have hB : a ≤ (2 * N : ℕ) + 3 := by nlinarith [Nat.cast_nonneg (α := ℝ) (2 * N)]
  have hh : ContinuousOn (rosserContinuousTerm (2 * N + 1))
      (Icc (1 : ℝ) ((2 * N : ℕ) + 3)) :=
    (continuousOn_rosserContinuousTerm _).mono (fun t ht => by change 0 < t; linarith [ht.1])
  have hia : IntervalIntegrable (rosserContinuousTerm (2 * N + 1)) volume 1 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha.le]
    exact hh.mono (Icc_subset_Icc le_rfl hB)
  have hiB : IntervalIntegrable (rosserContinuousTerm (2 * N + 1)) volume 1 ((2 * N : ℕ) + 3) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (ha.le.trans hB)]
    exact hh
  rw [evenContinuousTerm_two_eq_integral]
  calc
    _ = ∫ _ in (1 : ℝ)..a, rosserContinuousTerm (2 * N + 1) s := by simp [a]
    _ ≤ ∫ t in (1 : ℝ)..a, rosserContinuousTerm (2 * N + 1) t := by
      apply intervalIntegral.integral_mono_on ha.le intervalIntegrable_const hia
      intro t ht
      exact antitoneOn_rosserContinuousTerm _ (by change 0 < t; linarith [ht.1])
        (by change 0 < s; linarith) (ht.2.trans has)
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval le_rfl ha.le hB _ hiB
      apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro t ht
      exact rosserContinuousTerm_nonneg _ t (by linarith [ht.1])
theorem upperContinuousPartial_le (N : ℕ) (s : ℝ) (hs : 1 < s) :
    upperContinuousPartial N s ≤ 2 / (min s 2 - 1) := by
  have hsum : (min s 2 - 1) * upperContinuousPartial N s ≤
      2 * lowerContinuousPartial (N + 1) 2 := by
    unfold upperContinuousPartial lowerContinuousPartial
    rw [mul_sum, mul_sum]
    exact sum_le_sum (fun k _ => oddContinuousTerm_pointwise_bound k s hs)
  apply (le_div_iff₀ (sub_pos.mpr (lt_min hs (by norm_num)))).mpr
  rw [mul_comm]
  linarith [lowerContinuousPartial_le_one (N + 1) 2 le_rfl]
theorem summable_odd_rosserContinuousTerm (s : ℝ) (hs : 1 < s) :
    Summable (fun N => rosserContinuousTerm (2 * N + 1) s) := by
  apply summable_of_sum_range_le (c := 2 / (min s 2 - 1))
    (fun N => rosserContinuousTerm_nonneg _ s (by linarith))
  intro N
  cases N with
  | zero =>
    simp only [range_zero, sum_empty]
    exact div_nonneg (by norm_num) (sub_pos.mpr (lt_min hs (by norm_num))).le
  | succ N => exact upperContinuousPartial_le N s hs
theorem tsum_even_rosserContinuousTerm_le_one (s : ℝ) (hs : 2 ≤ s) :
    (∑' N, rosserContinuousTerm (2 * N + 2) s) ≤ 1 :=
  (summable_even_rosserContinuousTerm s hs).tsum_le_of_sum_range_le
    (fun N => lowerContinuousPartial_le_one N s hs)
theorem tsum_odd_rosserContinuousTerm_le (s : ℝ) (hs : 1 < s) :
    (∑' N, rosserContinuousTerm (2 * N + 1) s) ≤ 2 / (min s 2 - 1) := by
  apply (summable_odd_rosserContinuousTerm s hs).tsum_le_of_sum_range_le
  intro N
  cases N with
  | zero =>
    simp only [range_zero, sum_empty]
    exact div_nonneg (by norm_num) (sub_pos.mpr (lt_min hs (by norm_num))).le
  | succ N => exact upperContinuousPartial_le N s hs
end Chen.LinearSieve
end

-- ContinuousErrors
section
open Finset Set Filter
namespace Chen.LinearSieve
noncomputable def upperContinuousError (s : ℝ) : ℝ :=
  ∑' N, rosserContinuousTerm (2 * N + 1) s
noncomputable def lowerContinuousError (s : ℝ) : ℝ :=
  ∑' N, rosserContinuousTerm (2 * N + 2) s
theorem upperContinuousError_bounds (s : ℝ) (hs : 1 < s) :
    0 ≤ upperContinuousError s ∧ upperContinuousError s ≤ 2 / (min s 2 - 1) :=
  ⟨tsum_nonneg (fun N => rosserContinuousTerm_nonneg _ s (by linarith)),
    tsum_odd_rosserContinuousTerm_le s hs⟩
theorem lowerContinuousError_bounds (s : ℝ) (hs : 2 ≤ s) :
    0 ≤ lowerContinuousError s ∧ lowerContinuousError s ≤ 1 :=
  ⟨tsum_nonneg (fun N => rosserContinuousTerm_nonneg _ s (by linarith)),
    tsum_even_rosserContinuousTerm_le_one s hs⟩
theorem norm_rosserContinuousTerm_le (n : ℕ) (a s : ℝ) (ha : 0 < a) (has : a ≤ s) :
    ‖rosserContinuousTerm n s‖ ≤ rosserContinuousTerm n a := by
  rw [Real.norm_eq_abs, abs_of_nonneg (rosserContinuousTerm_nonneg n s (ha.trans_le has))]
  exact antitoneOn_rosserContinuousTerm n ha (ha.trans_le has) has
theorem continuousOn_upperContinuousError_Ici (a : ℝ) (ha : 1 < a) :
    ContinuousOn upperContinuousError (Ici a) := by
  exact continuousOn_tsum
    (fun N => (continuousOn_rosserContinuousTerm (2 * N + 1)).mono
      (fun s hs => by change 0 < s; linarith [show a ≤ s from hs]))
    (summable_odd_rosserContinuousTerm a ha)
    (fun N s hs => norm_rosserContinuousTerm_le _ a s (by linarith) hs)
theorem continuousOn_upperContinuousError : ContinuousOn upperContinuousError (Ioi 1) := by
  intro s hs
  have ha : 1 < (s + 1) / 2 := by linarith [show 1 < s from hs]
  have has : (s + 1) / 2 < s := by linarith [show 1 < s from hs]
  exact ((continuousOn_upperContinuousError_Ici _ ha s has.le).continuousAt
    (Ici_mem_nhds has)).continuousWithinAt
theorem continuousOn_lowerContinuousError : ContinuousOn lowerContinuousError (Ici 2) := by
  exact continuousOn_tsum
    (fun N => (continuousOn_rosserContinuousTerm (2 * N + 2)).mono
      (fun s hs => by change 0 < s; linarith [show 2 ≤ s from hs]))
    (summable_even_rosserContinuousTerm 2 le_rfl)
    (fun N s hs => norm_rosserContinuousTerm_le _ 2 s (by norm_num) hs)
theorem antitoneOn_mul_upperContinuousError :
    AntitoneOn (fun s => s * upperContinuousError s) (Ioi 1) := by
  intro s hs t ht hst
  dsimp only [upperContinuousError]
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ((summable_odd_rosserContinuousTerm t ht).mul_left t).tsum_le_tsum
    (fun N => antitoneOn_mul_rosserContinuousTerm (2 * N + 1)
      (by change 0 < s; linarith [show 1 < s from hs])
      (by change 0 < t; linarith [show 1 < t from ht]) hst)
    ((summable_odd_rosserContinuousTerm s hs).mul_left s)
theorem antitoneOn_mul_lowerContinuousError :
    AntitoneOn (fun s => s * lowerContinuousError s) (Ici 2) := by
  intro s hs t ht hst
  dsimp only [lowerContinuousError]
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact ((summable_even_rosserContinuousTerm t ht).mul_left t).tsum_le_tsum
    (fun N => antitoneOn_mul_rosserContinuousTerm (2 * N + 2)
      (by change 0 < s; linarith [show 2 ≤ s from hs])
      (by change 0 < t; linarith [show 2 ≤ t from ht]) hst)
    ((summable_even_rosserContinuousTerm s hs).mul_left s)
end Chen.LinearSieve
end

-- ContinuousErrorDerivative
section
open Finset Set Filter
namespace Chen.LinearSieve
theorem summable_odd_rosserContinuousTerm_tail (s : ℝ) (hs : 1 < s) :
    Summable (fun N => rosserContinuousTerm (2 * N + 3) s) := by
  have h := (summable_odd_rosserContinuousTerm s hs).comp_injective Nat.succ_injective
  convert! h using 1
theorem upperContinuousError_eq_tsum_tail (s : ℝ) (hs : 3 < s) :
    upperContinuousError s = ∑' N, rosserContinuousTerm (2 * N + 3) s := by
  unfold upperContinuousError
  rw [(summable_odd_rosserContinuousTerm s (by linarith)).tsum_eq_zero_add]
  simp only [Nat.mul_zero, zero_add]
  rw [rosserContinuousTerm_eq_zero 1 s (by norm_num; linarith), zero_add]
  apply tsum_congr
  intro N
  congr 1
theorem hasDerivAt_mul_lowerContinuousError (s : ℝ) (hs : 2 < s) :
    HasDerivAt (fun s => s * lowerContinuousError s) (-upperContinuousError (s - 1)) s := by
  let a : ℝ := (s + 2) / 2
  have ha : 2 < a := by dsimp [a]; linarith
  have has : a < s := by dsimp [a]; linarith
  have hu := summable_odd_rosserContinuousTerm (a - 1) (by linarith)
  have hg : ∀ N y, y ∈ Ioi a →
      HasDerivAt (fun y => y * rosserContinuousTerm (2 * N + 2) y)
        (-rosserContinuousTerm (2 * N + 1) (y - 1)) y := by
    intro N y hy
    apply hasDerivAt_mul_rosserContinuousTerm (2 * N) y
    have hc : rosserContinuousCutoff (2 * N + 2) = 2 := by
      simp [rosserContinuousCutoff, Nat.even_add]
    rw [hc]
    exact ha.trans hy
  have hbound : ∀ N y, y ∈ Ioi a →
      ‖-rosserContinuousTerm (2 * N + 1) (y - 1)‖ ≤
        rosserContinuousTerm (2 * N + 1) (a - 1) := by
    intro N y hy
    rw [norm_neg]
    exact norm_rosserContinuousTerm_le _ _ _ (by linarith) (sub_le_sub_right hy.le 1)
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi a).isPreconnected
    hg hbound (show s ∈ Ioi a from has)
    ((summable_even_rosserContinuousTerm s hs.le).mul_left s) (show s ∈ Ioi a from has)
  simpa only [tsum_mul_left, tsum_neg, upperContinuousError, lowerContinuousError] using h
theorem hasDerivAt_mul_upperContinuousError (s : ℝ) (hs : 3 < s) :
    HasDerivAt (fun s => s * upperContinuousError s) (-lowerContinuousError (s - 1)) s := by
  let a : ℝ := (s + 3) / 2
  have ha : 3 < a := by dsimp [a]; linarith
  have has : a < s := by dsimp [a]; linarith
  have hu := summable_even_rosserContinuousTerm (a - 1) (by linarith)
  have hg : ∀ N y, y ∈ Ioi a →
      HasDerivAt (fun y => y * rosserContinuousTerm (2 * N + 3) y)
        (-rosserContinuousTerm (2 * N + 2) (y - 1)) y := by
    intro N y hy
    have hc : rosserContinuousCutoff (2 * N + 1 + 2) < y := by
      simp only [rosserContinuousCutoff]
      have he : ¬Even (2 * N + 1 + 2) := by simp [Nat.even_add]
      rw [if_neg he]
      exact ha.trans hy
    convert! hasDerivAt_mul_rosserContinuousTerm (2 * N + 1) y hc using 1
  have hbound : ∀ N y, y ∈ Ioi a →
      ‖-rosserContinuousTerm (2 * N + 2) (y - 1)‖ ≤
        rosserContinuousTerm (2 * N + 2) (a - 1) := by
    intro N y hy
    rw [norm_neg]
    exact norm_rosserContinuousTerm_le _ _ _ (by linarith) (sub_le_sub_right hy.le 1)
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi a).isPreconnected
    hg hbound (show s ∈ Ioi a from has)
    ((summable_odd_rosserContinuousTerm_tail s (by linarith)).mul_left s)
    (show s ∈ Ioi a from has)
  have h' : HasDerivAt (fun y => y * ∑' N, rosserContinuousTerm (2 * N + 3) y)
      (-lowerContinuousError (s - 1)) s := by
    simpa only [tsum_mul_left, tsum_neg, lowerContinuousError] using h
  apply h'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with y hy
  rw [upperContinuousError_eq_tsum_tail y hy]
end Chen.LinearSieve
end

-- ContinuousErrorDecay
section
open Set Filter
open scoped Topology
namespace Chen.LinearSieve
theorem tendsto_mul_rosserContinuousTerm_zero (n : ℕ) :
    Tendsto (fun s : ℝ => s * rosserContinuousTerm n s) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ((n : ℝ) + 2)] with s hs
  rw [rosserContinuousTerm_eq_zero n s hs, mul_zero]
theorem norm_mul_rosserContinuousTerm_le (n : ℕ) (s : ℝ) (hs : 2 ≤ s) :
    ‖s * rosserContinuousTerm n s‖ ≤ 2 * rosserContinuousTerm n 2 := by
  have hs0 : 0 < s := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs0.le (rosserContinuousTerm_nonneg n s hs0))]
  exact antitoneOn_mul_rosserContinuousTerm n (by norm_num) hs0 hs
theorem tendsto_mul_upperContinuousError_zero :
    Tendsto (fun s : ℝ => s * upperContinuousError s) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    ((summable_odd_rosserContinuousTerm 2 (by norm_num)).mul_left 2)
    (fun N => tendsto_mul_rosserContinuousTerm_zero (2 * N + 1)) (by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
      intro N
      exact norm_mul_rosserContinuousTerm_le _ s hs)
  simpa only [tsum_mul_left, tsum_zero, upperContinuousError] using h
theorem tendsto_mul_lowerContinuousError_zero :
    Tendsto (fun s : ℝ => s * lowerContinuousError s) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence
    ((summable_even_rosserContinuousTerm 2 le_rfl).mul_left 2)
    (fun N => tendsto_mul_rosserContinuousTerm_zero (2 * N + 2)) (by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
      intro N
      exact norm_mul_rosserContinuousTerm_le _ s hs)
  simpa only [tsum_mul_left, tsum_zero, lowerContinuousError] using h
end Chen.LinearSieve
end

-- ContinuousInitial
section
open Set MeasureTheory
namespace Chen.LinearSieve
noncomputable def linearSieveInitialConstant : ℝ := 3 * (1 + upperContinuousError 3)
theorem linearSieveInitialConstant_ge_three : 3 ≤ linearSieveInitialConstant := by
  have h := (upperContinuousError_bounds 3 (by norm_num)).1
  unfold linearSieveInitialConstant
  linarith
theorem upperContinuousError_eq_first_add_tail (s : ℝ) (hs : 1 < s) :
    upperContinuousError s = rosserContinuousTerm 1 s +
      ∑' N, rosserContinuousTerm (2 * N + 3) s := by
  unfold upperContinuousError
  rw [(summable_odd_rosserContinuousTerm s hs).tsum_eq_zero_add]
  simp only [Nat.mul_zero, zero_add]
  congr 1
theorem mul_upperContinuousError_initial (s : ℝ) (hs : 1 < s) (hs3 : s ≤ 3) :
    s * upperContinuousError s = linearSieveInitialConstant - s := by
  have hs0 : 0 < s := by linarith
  have hterm : ∀ N : ℕ, s * rosserContinuousTerm (2 * N + 3) s =
      3 * rosserContinuousTerm (2 * N + 3) 3 := by
    intro N
    have hc : rosserContinuousCutoff (2 * N + 1 + 2) = 3 := by
      simp [rosserContinuousCutoff, Nat.even_add]
    have h := mul_rosserContinuousTerm_constant_below (2 * N + 1) s hs0 (by rwa [hc])
    simpa only [hc] using h
  have htail : s * (∑' N, rosserContinuousTerm (2 * N + 3) s) =
      3 * ∑' N, rosserContinuousTerm (2 * N + 3) 3 := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr hterm
  have h3 := upperContinuousError_eq_first_add_tail 3 (by norm_num)
  rw [rosserContinuousTerm_eq_zero 1 3 (by norm_num), zero_add] at h3
  have hfirst : s * rosserContinuousTerm 1 s = 3 - s := by
    rw [rosserContinuousTerm_one s hs0, max_eq_left (sub_nonneg.mpr hs3)]
    field_simp
  rw [upperContinuousError_eq_first_add_tail s hs, mul_add, hfirst, htail, ← h3]
  unfold linearSieveInitialConstant
  ring
theorem upperContinuousError_initial (s : ℝ) (hs : 1 < s) (hs3 : s ≤ 3) :
    upperContinuousError s = linearSieveInitialConstant / s - 1 := by
  have h := mul_upperContinuousError_initial s hs hs3
  have hs0 : s ≠ 0 := by linarith
  field_simp
  nlinarith
theorem mul_lowerContinuousError_initial (s : ℝ) (hs : 2 ≤ s) (hs4 : s ≤ 4) :
    s * lowerContinuousError s = 2 * lowerContinuousError 2 + s - 2 -
      linearSieveInitialConstant * Real.log (s - 1) := by
  let g : ℝ → ℝ := fun t => 1 - linearSieveInitialConstant / (t - 1)
  have hgcont : ContinuousOn g (Icc 2 s) :=
    continuousOn_const.sub (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun t ht => by dsimp; linarith [ht.1]))
  have hgi : IntervalIntegrable g volume 2 s := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hs] using hgcont
  have hprod : ContinuousOn (fun t => t * lowerContinuousError t) (Icc 2 s) :=
    continuousOn_id.mul (continuousOn_lowerContinuousError.mono (fun _ ht => ht.1))
  have hdprod : ∀ t ∈ Ioo 2 s,
      HasDerivAt (fun t => t * lowerContinuousError t) (g t) t := by
    intro t ht
    have hu := upperContinuousError_initial (t - 1) (by linarith [ht.1]) (by linarith [ht.2])
    have h := hasDerivAt_mul_lowerContinuousError t ht.1
    rw [hu] at h
    convert! h using 1
    dsimp [g]
    ring
  have hprodI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hprod hdprod hgi
  have hprimitive : ∀ t ∈ uIcc 2 s,
      HasDerivAt (fun t => t - linearSieveInitialConstant * Real.log (t - 1)) (g t) t := by
    intro t ht
    rw [uIcc_of_le hs] at ht
    have ht0 : t - 1 ≠ 0 := by linarith [ht.1]
    have hlog := (Real.hasDerivAt_log ht0).comp t ((hasDerivAt_id t).sub_const 1)
    convert! (hasDerivAt_id t).sub (hlog.const_mul linearSieveInitialConstant) using 1
    dsimp [g]
    ring
  have hprimI := intervalIntegral.integral_eq_sub_of_hasDerivAt hprimitive hgi
  norm_num only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero, sub_zero] at hprimI
  linarith
end Chen.LinearSieve
end

-- ContinuousPairing
section
open Set MeasureTheory Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def continuousErrorMass (s : ℝ) : ℝ :=
  s * upperContinuousError s + s * lowerContinuousError s
theorem continuousOn_continuousErrorMass : ContinuousOn continuousErrorMass (Ici 2) :=
  (continuousOn_id.mul (continuousOn_upperContinuousError_Ici 2 (by norm_num))).add
    (continuousOn_id.mul continuousOn_lowerContinuousError)
theorem continuousErrorMass_nonneg (s : ℝ) (hs : 2 ≤ s) : 0 ≤ continuousErrorMass s := by
  exact add_nonneg
    (mul_nonneg (by linarith) (upperContinuousError_bounds s (by linarith)).1)
    (mul_nonneg (by linarith) (lowerContinuousError_bounds s hs).1)
theorem antitoneOn_continuousErrorMass : AntitoneOn continuousErrorMass (Ici 2) := by
  intro s hs t ht hst
  exact add_le_add
    (antitoneOn_mul_upperContinuousError (by change 1 < s; linarith [show 2 ≤ s from hs])
      (by change 1 < t; linarith [show 2 ≤ t from ht]) hst)
    (antitoneOn_mul_lowerContinuousError hs ht hst)
theorem tendsto_continuousErrorMass_zero : Tendsto continuousErrorMass atTop (𝓝 0) := by
  unfold continuousErrorMass
  simpa only [add_zero] using
    tendsto_mul_upperContinuousError_zero.add tendsto_mul_lowerContinuousError_zero
theorem intervalIntegrable_continuousErrorMass (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable continuousErrorMass volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact continuousOn_continuousErrorMass.mono (fun _ ht => ha.trans ht.1)
theorem hasDerivAt_continuousErrorMass (s : ℝ) (hs : 3 < s) :
    HasDerivAt continuousErrorMass
      (-(upperContinuousError (s - 1) + lowerContinuousError (s - 1))) s := by
  convert! (hasDerivAt_mul_upperContinuousError s hs).add
    (hasDerivAt_mul_lowerContinuousError s (by linarith)) using 1
  ring
theorem hasDerivAt_mul_continuousErrorMass (s : ℝ) (hs : 3 < s) :
    HasDerivAt (fun t => (t - 1) * continuousErrorMass t)
      (continuousErrorMass s - continuousErrorMass (s - 1)) s := by
  convert! ((hasDerivAt_id s).sub_const 1).mul
    (hasDerivAt_continuousErrorMass s hs) using 1
  dsimp [continuousErrorMass]
  ring
theorem continuousErrorMass_pairing (s : ℝ) (hs : 3 ≤ s) :
    (s - 1) * continuousErrorMass s - (∫ t in (s - 1)..s, continuousErrorMass t) =
      2 * continuousErrorMass 3 - (∫ t in (2 : ℝ)..3, continuousErrorMass t) := by
  have hi23 := intervalIntegrable_continuousErrorMass 2 3 le_rfl (by norm_num)
  have hi3s := intervalIntegrable_continuousErrorMass 3 s (by norm_num) hs
  have hi2m := intervalIntegrable_continuousErrorMass 2 (s - 1) le_rfl (by linarith)
  have hims := intervalIntegrable_continuousErrorMass (s - 1) s (by linarith) (by linarith)
  have hshift : IntervalIntegrable (fun t => continuousErrorMass (t - 1)) volume 3 s := by
    convert! hi2m.comp_sub_right 1 using 1 <;> ring
  have hc : ContinuousOn (fun t => (t - 1) * continuousErrorMass t) (Icc 3 s) :=
    (continuousOn_id.sub continuousOn_const).mul
      (continuousOn_continuousErrorMass.mono (fun t ht => by change 2 ≤ t; linarith [ht.1]))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc
    (fun t ht => hasDerivAt_mul_continuousErrorMass t ht.1) (hi3s.sub hshift)
  rw [intervalIntegral.integral_sub hi3s hshift,
    intervalIntegral.integral_comp_sub_right] at hftc
  norm_num only [show (3 : ℝ) - 1 = 2 by norm_num] at hftc
  have h1 := intervalIntegral.integral_add_adjacent_intervals hi23 hi3s
  have h2 := intervalIntegral.integral_add_adjacent_intervals hi2m hims
  linarith
theorem continuousErrorMass_pairing_nonneg :
    0 ≤ 2 * continuousErrorMass 3 - (∫ t in (2 : ℝ)..3, continuousErrorMass t) := by
  have hlim : Tendsto (fun s : ℝ => -continuousErrorMass (s - 1)) atTop (𝓝 0) := by
    simpa only [sub_eq_add_neg, neg_zero, Function.comp_apply, id_eq] using (tendsto_continuousErrorMass_zero.comp (tendsto_atTop_add_const_right _ (-1)
      tendsto_id)).neg
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
  rw [← continuousErrorMass_pairing s hs]
  have hi := intervalIntegrable_continuousErrorMass (s - 1) s (by linarith) (by linarith)
  have hbound := intervalIntegral.integral_mono_on (show s - 1 ≤ s by linarith) hi
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => continuousErrorMass (s - 1)) volume (s - 1) s)
    (fun t ht => antitoneOn_continuousErrorMass (by change 2 ≤ s - 1; linarith)
      (by change 2 ≤ t; linarith [ht.1]) ht.1)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hbound
  have hn := mul_nonneg (show 0 ≤ s - 1 by linarith) (continuousErrorMass_nonneg s (by linarith))
  nlinarith
end Chen.LinearSieve
end

-- ContinuousEndpoint
section
open Set MeasureTheory
namespace Chen.LinearSieve
theorem continuousErrorMass_initial (s : ℝ) (hs : 2 ≤ s) (hs3 : s ≤ 3) :
    continuousErrorMass s = linearSieveInitialConstant + 2 * lowerContinuousError 2 - 2 -
      linearSieveInitialConstant * Real.log (s - 1) := by
  unfold continuousErrorMass
  rw [mul_upperContinuousError_initial s (by linarith) hs3,
    mul_lowerContinuousError_initial s hs (by linarith)]
  ring
theorem continuousErrorMass_pairing_initial :
    2 * continuousErrorMass 3 - (∫ t in (2 : ℝ)..3, continuousErrorMass t) =
      2 * lowerContinuousError 2 - 2 := by
  let A := linearSieveInitialConstant
  let B := 2 * lowerContinuousError 2 - 2
  let f : ℝ → ℝ := fun t => (A + B) * t - A * ((t - 1) * Real.log (t - 1) - (t - 1))
  have hd : ∀ t ∈ uIcc (2 : ℝ) 3, HasDerivAt f (continuousErrorMass t) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
    have ht0 : t - 1 ≠ 0 := by linarith [ht.1]
    have hsub := (hasDerivAt_id t).sub_const 1
    have hlog := (Real.hasDerivAt_log ht0).comp t hsub
    have h := ((hasDerivAt_id t).const_mul (A + B)).sub
      (((hsub.mul hlog).sub hsub).const_mul A)
    convert! h using 1
    rw [continuousErrorMass_initial t ht.1 ht.2]
    dsimp [A, B]
    field_simp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_continuousErrorMass 2 3 le_rfl (by norm_num))
  rw [hi, continuousErrorMass_initial 3 (by norm_num) le_rfl]
  norm_num [f, A, B]
  ring
theorem lowerContinuousError_two : lowerContinuousError 2 = 1 := by
  have h := continuousErrorMass_pairing_nonneg
  rw [continuousErrorMass_pairing_initial] at h
  have hle := (lowerContinuousError_bounds 2 le_rfl).2
  linarith
theorem continuousErrorMass_pairing_zero (s : ℝ) (hs : 3 ≤ s) :
    (s - 1) * continuousErrorMass s = ∫ t in (s - 1)..s, continuousErrorMass t := by
  have h := continuousErrorMass_pairing s hs
  rw [continuousErrorMass_pairing_initial, lowerContinuousError_two] at h
  linarith
theorem lowerContinuousError_initial (s : ℝ) (hs : 2 ≤ s) (hs4 : s ≤ 4) :
    lowerContinuousError s = 1 - linearSieveInitialConstant * Real.log (s - 1) / s := by
  have h := mul_lowerContinuousError_initial s hs hs4
  rw [lowerContinuousError_two] at h
  have hs0 : s ≠ 0 := by linarith
  field_simp
  nlinarith
end Chen.LinearSieve
end

-- ContinuousFunctions
section
open Set Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def upperLinearSieveFunction (s : ℝ) : ℝ := 1 + upperContinuousError s
noncomputable def lowerLinearSieveFunction (s : ℝ) : ℝ := 1 - lowerContinuousError s
theorem lowerLinearSieveFunction_initial (s : ℝ) (hs : 2 ≤ s) (hs4 : s ≤ 4) :
    lowerLinearSieveFunction s = linearSieveInitialConstant * Real.log (s - 1) / s := by
  unfold lowerLinearSieveFunction
  rw [lowerContinuousError_initial s hs hs4]
  ring
end Chen.LinearSieve
end

-- ContinuousErrorRegularity
section
open Set
namespace Chen.LinearSieve
theorem hasDerivAt_upperContinuousError (s : ℝ) (hs : 3 < s) :
    HasDerivAt upperContinuousError
      (-(lowerContinuousError (s - 1) + upperContinuousError s) / s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h := (hasDerivAt_mul_upperContinuousError s hs).div (hasDerivAt_id s) hs0
  have heq : (fun t => t * upperContinuousError t / t) =ᶠ[nhds s] upperContinuousError := by
    filter_upwards [eventually_ne_nhds hs0] with t ht
    exact mul_div_cancel_left₀ _ ht
  apply (h.congr_of_eventuallyEq heq.symm).congr_deriv
  dsimp only [id_eq]
  field_simp
  ring
theorem hasDerivAt_lowerContinuousError (s : ℝ) (hs : 2 < s) :
    HasDerivAt lowerContinuousError
      (-(upperContinuousError (s - 1) + lowerContinuousError s) / s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h := (hasDerivAt_mul_lowerContinuousError s hs).div (hasDerivAt_id s) hs0
  have heq : (fun t => t * lowerContinuousError t / t) =ᶠ[nhds s] lowerContinuousError := by
    filter_upwards [eventually_ne_nhds hs0] with t ht
    exact mul_div_cancel_left₀ _ ht
  apply (h.congr_of_eventuallyEq heq.symm).congr_deriv
  dsimp only [id_eq]
  field_simp
  ring
theorem antitoneOn_upperContinuousError : AntitoneOn upperContinuousError (Ioi 1) := by
  intro s hs t ht hst
  have hw := antitoneOn_mul_upperContinuousError hs ht hst
  have ht0 := (upperContinuousError_bounds t ht).1
  have hspos : 0 < s := by linarith [show 1 < s from hs]
  dsimp only at hw
  nlinarith
theorem antitoneOn_lowerContinuousError : AntitoneOn lowerContinuousError (Ici 2) := by
  intro s hs t ht hst
  have hw := antitoneOn_mul_lowerContinuousError hs ht hst
  have ht0 := (lowerContinuousError_bounds t ht).1
  have hspos : 0 < s := by linarith [show 2 ≤ s from hs]
  dsimp only at hw
  nlinarith
theorem continuousOn_deriv_lowerContinuousError :
    ContinuousOn (deriv lowerContinuousError) (Ioi 2) := by
  have hu : ContinuousOn (fun s => upperContinuousError (s - 1)) (Ioi 2) :=
    continuousOn_upperContinuousError.comp (continuousOn_id.sub continuousOn_const)
      (fun s hs => by change 1 < s - 1; linarith [show 2 < s from hs])
  have hl := continuousOn_lowerContinuousError.mono (Ioi_subset_Ici_self)
  apply ((hu.add hl).neg.div continuousOn_id
    (fun s hs => by change s ≠ 0; linarith [show 2 < s from hs])).congr
  intro s hs
  exact (hasDerivAt_lowerContinuousError s hs).deriv
theorem deriv_lowerContinuousError_nonpos (s : ℝ) (hs : 2 < s) :
    deriv lowerContinuousError s ≤ 0 := by
  rw [(hasDerivAt_lowerContinuousError s hs).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg
    (upperContinuousError_bounds (s - 1) (by linarith)).1
    (lowerContinuousError_bounds s hs.le).1)) (by linarith)
end Chen.LinearSieve
end

-- ContinuousUpperSmooth
section
open Set MeasureTheory Filter
open scoped Topology
namespace Chen.LinearSieve
theorem continuous_clamped_lowerContinuousError :
    Continuous (fun s : ℝ => lowerContinuousError (max (s - 1) 2)) :=
  continuousOn_lowerContinuousError.comp_continuous
    ((continuous_id.sub continuous_const).max continuous_const)
    (fun s => le_max_right (s - 1) 2)
theorem hasDerivAt_mul_upperContinuousError_three :
    HasDerivAt (fun s => s * upperContinuousError s) (-1) 3 := by
  let H : ℝ → ℝ := fun s => lowerContinuousError (max (s - 1) 2)
  have hH : Continuous H := continuous_clamped_lowerContinuousError
  have hi : HasDerivAt (fun s => ∫ t in (3 : ℝ)..s, H t) (H 3) 3 :=
    intervalIntegral.integral_hasDerivAt_right (hH.intervalIntegrable 3 3)
      hH.stronglyMeasurable.stronglyMeasurableAtFilter hH.continuousAt
  have hright0 : HasDerivAt (fun s => 3 * upperContinuousError 3 - ∫ t in (3 : ℝ)..s, H t) (-1) 3 := by
    convert! hi.const_sub (3 * upperContinuousError 3) using 1
    norm_num [H, lowerContinuousError_two]
  have heqright : ∀ s ∈ Ici (3 : ℝ),
      s * upperContinuousError s = 3 * upperContinuousError 3 - ∫ t in (3 : ℝ)..s, H t := by
    intro s hs
    have hc : ContinuousOn (fun t => t * upperContinuousError t) (Icc 3 s) :=
      continuousOn_id.mul (continuousOn_upperContinuousError.mono
        (fun t ht => by change 1 < t; linarith [ht.1]))
    have hd : ∀ t ∈ Ioo (3 : ℝ) s,
        HasDerivAt (fun t => t * upperContinuousError t) (-H t) t := by
      intro t ht
      dsimp [H]
      rw [max_eq_left (by linarith [ht.1])]
      exact hasDerivAt_mul_upperContinuousError t ht.1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hc hd
      (hH.intervalIntegrable 3 s).neg
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hright : HasDerivWithinAt (fun s => s * upperContinuousError s) (-1) (Ici 3) 3 :=
    hright0.hasDerivWithinAt.congr heqright (heqright 3 (by norm_num))
  have hleft0 : HasDerivAt (fun s : ℝ => linearSieveInitialConstant - s) (-1) 3 := by
    convert! (hasDerivAt_id (3 : ℝ)).const_sub linearSieveInitialConstant using 1
  have heqleft : ∀ s ∈ Icc (2 : ℝ) 3, s * upperContinuousError s = linearSieveInitialConstant - s :=
    fun s hs => mul_upperContinuousError_initial s (by linarith [hs.1]) hs.2
  have hleft : HasDerivWithinAt (fun s => s * upperContinuousError s) (-1) (Icc 2 3) 3 :=
    hleft0.hasDerivWithinAt.congr heqleft (heqleft 3 (by norm_num))
  have hunion : Icc (2 : ℝ) 3 ∪ Ici 3 = Ici 2 := by
    ext s
    simp only [mem_union, mem_Icc, mem_Ici]
    constructor
    · rintro (h | h) <;> linarith
    · intro h
      by_cases hs : s ≤ 3
      · exact Or.inl ⟨h, hs⟩
      · exact Or.inr (by linarith)
  have h := hleft.union hright
  rw [hunion] at h
  exact h.hasDerivAt (Ici_mem_nhds (by norm_num : (2 : ℝ) < 3))
theorem hasDerivAt_mul_upperContinuousError_all (s : ℝ) (hs : 1 < s) :
    HasDerivAt (fun t => t * upperContinuousError t)
      (-lowerContinuousError (max (s - 1) 2)) s := by
  rcases lt_trichotomy s 3 with hlt | rfl | hgt
  · have heq : (fun t => t * upperContinuousError t) =ᶠ[𝓝 s]
        (fun t => linearSieveInitialConstant - t) := by
      filter_upwards [Ioo_mem_nhds hs hlt] with t ht
      exact mul_upperContinuousError_initial t ht.1 ht.2.le
    have h := (hasDerivAt_id s).const_sub linearSieveInitialConstant
    have hd := h.congr_of_eventuallyEq heq
    simpa only [max_eq_right (show s - 1 ≤ 2 by linarith), lowerContinuousError_two] using hd
  · convert! hasDerivAt_mul_upperContinuousError_three using 1
    norm_num [lowerContinuousError_two]
  · rw [max_eq_left (by linarith)]
    exact hasDerivAt_mul_upperContinuousError s hgt
theorem hasDerivAt_upperContinuousError_all (s : ℝ) (hs : 1 < s) :
    HasDerivAt upperContinuousError
      (-(lowerContinuousError (max (s - 1) 2) + upperContinuousError s) / s) s := by
  have hs0 : s ≠ 0 := by linarith
  have h := (hasDerivAt_mul_upperContinuousError_all s hs).div (hasDerivAt_id s) hs0
  have heq : (fun t => t * upperContinuousError t / t) =ᶠ[𝓝 s] upperContinuousError := by
    filter_upwards [eventually_ne_nhds hs0] with t ht
    exact mul_div_cancel_left₀ _ ht
  apply (h.congr_of_eventuallyEq heq.symm).congr_deriv
  dsimp only [id_eq]
  field_simp
  ring
theorem continuousOn_deriv_upperContinuousError_all :
    ContinuousOn (deriv upperContinuousError) (Ioi 1) := by
  apply ((continuous_clamped_lowerContinuousError.continuousOn.add continuousOn_upperContinuousError).neg.div
    continuousOn_id (fun s hs => by change s ≠ 0; linarith [show 1 < s from hs])).congr
  intro s hs
  exact (hasDerivAt_upperContinuousError_all s hs).deriv
theorem deriv_upperContinuousError_nonpos_all (s : ℝ) (hs : 1 < s) :
    deriv upperContinuousError s ≤ 0 := by
  rw [(hasDerivAt_upperContinuousError_all s hs).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg
    (lowerContinuousError_bounds _ (le_max_right _ _)).1
    (upperContinuousError_bounds s hs).1)) (by linarith)
end Chen.LinearSieve
end

-- ContinuousAuxiliary
section
open Set Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def upperAuxiliaryError (s : ℝ) : ℝ :=
  (lowerContinuousError (max (s - 1) 2) + upperContinuousError s) / s
noncomputable def lowerAuxiliaryError (s : ℝ) : ℝ :=
  if s ≤ 2 then 2 * linearSieveInitialConstant / s ^ 2
  else (upperContinuousError (s - 1) + lowerContinuousError s) / s
theorem upperAuxiliaryError_eq_neg_deriv (s : ℝ) (hs : 1 < s) :
    upperAuxiliaryError s = -deriv upperContinuousError s := by
  rw [(hasDerivAt_upperContinuousError_all s hs).deriv]
  simp only [upperAuxiliaryError]
  ring
theorem lowerAuxiliaryError_eq_neg_deriv (s : ℝ) (hs : 2 < s) :
    lowerAuxiliaryError s = -deriv lowerContinuousError s := by
  rw [(hasDerivAt_lowerContinuousError s hs).deriv]
  simp only [lowerAuxiliaryError, if_neg (not_le.mpr hs)]
  ring
theorem upperAuxiliaryError_nonneg (s : ℝ) (hs : 1 < s) :
    0 ≤ upperAuxiliaryError s := by
  rw [upperAuxiliaryError_eq_neg_deriv s hs]
  exact neg_nonneg.mpr (deriv_upperContinuousError_nonpos_all s hs)
theorem lowerAuxiliaryError_nonneg (s : ℝ) (_hs : 0 < s) :
    0 ≤ lowerAuxiliaryError s := by
  by_cases hs2 : s ≤ 2
  · simp only [lowerAuxiliaryError, if_pos hs2]
    apply div_nonneg _ (sq_nonneg s)
    have h := linearSieveInitialConstant_ge_three
    positivity
  · rw [lowerAuxiliaryError_eq_neg_deriv s (lt_of_not_ge hs2)]
    exact neg_nonneg.mpr (deriv_lowerContinuousError_nonpos s (lt_of_not_ge hs2))
theorem upperAuxiliaryError_initial (s : ℝ) (hs : 1 < s) (hs3 : s ≤ 3) :
    upperAuxiliaryError s = linearSieveInitialConstant / s ^ 2 := by
  rw [upperAuxiliaryError, max_eq_right (by linarith), lowerContinuousError_two,
    upperContinuousError_initial s hs hs3]
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring
theorem lowerAuxiliaryError_initial (s : ℝ) (hs : s ≤ 2) :
    lowerAuxiliaryError s = 2 * linearSieveInitialConstant / s ^ 2 := by
  simp [lowerAuxiliaryError, hs]
theorem continuousOn_upperAuxiliaryError :
    ContinuousOn upperAuxiliaryError (Ioi 1) := by
  apply continuousOn_deriv_upperContinuousError_all.neg.congr
  intro s hs
  exact upperAuxiliaryError_eq_neg_deriv s hs
theorem continuousOn_lowerAuxiliaryError_above_two :
    ContinuousOn lowerAuxiliaryError (Ioi 2) := by
  apply continuousOn_deriv_lowerContinuousError.neg.congr
  intro s hs
  exact lowerAuxiliaryError_eq_neg_deriv s hs
theorem hasDerivAt_sq_mul_upperAuxiliaryError (s : ℝ) (hs : 3 < s) :
    HasDerivAt (fun t => t ^ 2 * upperAuxiliaryError t)
      (-s * lowerAuxiliaryError (s - 1)) s := by
  have hs0 : s ≠ 0 := by linarith
  have hshift := (hasDerivAt_lowerContinuousError (s - 1) (by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hd := (hasDerivAt_id s).mul
    (hshift.add (hasDerivAt_upperContinuousError s hs))
  have heq : (fun t => t ^ 2 * upperAuxiliaryError t) =ᶠ[𝓝 s]
      (fun t => t * (lowerContinuousError (t - 1) + upperContinuousError t)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    change 3 < t at ht
    dsimp [upperAuxiliaryError]
    rw [max_eq_left (by linarith : 2 ≤ t - 1)]
    have ht0 : t ≠ 0 := by linarith [show 3 < t from ht]
    field_simp
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  dsimp only [Function.comp_def, id_eq, Pi.add_apply]
  rw [lowerAuxiliaryError, if_neg (by linarith : ¬s - 1 ≤ 2)]
  field_simp
  ring
theorem hasDerivAt_sq_mul_lowerAuxiliaryError (s : ℝ) (hs : 2 < s) :
    HasDerivAt (fun t => t ^ 2 * lowerAuxiliaryError t)
      (-s * upperAuxiliaryError (s - 1)) s := by
  have hs0 : s ≠ 0 := by linarith
  have hshift := (hasDerivAt_upperContinuousError_all (s - 1) (by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have hd := (hasDerivAt_id s).mul
    (hshift.add (hasDerivAt_lowerContinuousError s hs))
  have heq : (fun t => t ^ 2 * lowerAuxiliaryError t) =ᶠ[𝓝 s]
      (fun t => t * (upperContinuousError (t - 1) + lowerContinuousError t)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    change 2 < t at ht
    dsimp [lowerAuxiliaryError]
    rw [if_neg (by linarith : ¬t ≤ 2)]
    have ht0 : t ≠ 0 := by linarith [show 2 < t from ht]
    field_simp
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  dsimp only [Function.comp_def, id_eq, Pi.add_apply, upperAuxiliaryError]
  field_simp
  ring
theorem lowerAuxiliaryError_first_interval (s : ℝ) (hs : 2 ≤ s) (hs4 : s ≤ 4) :
    lowerAuxiliaryError s = linearSieveInitialConstant *
      (s / (s - 1) - Real.log (s - 1)) / s ^ 2 := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · norm_num [lowerAuxiliaryError]
    ring
  · rw [lowerAuxiliaryError, if_neg (not_le.mpr hs2),
      upperContinuousError_initial (s - 1) (by linarith) (by linarith),
      lowerContinuousError_initial s hs hs4]
    have hs0 : s ≠ 0 := by linarith
    have hs1 : s - 1 ≠ 0 := by linarith
    field_simp
    ring
theorem continuousAt_lowerAuxiliaryError_two : ContinuousAt lowerAuxiliaryError 2 := by
  let f : ℝ → ℝ := fun s => 2 * linearSieveInitialConstant / s ^ 2
  let g : ℝ → ℝ := fun s => linearSieveInitialConstant *
    (s / (s - 1) - Real.log (s - 1)) / s ^ 2
  have hf : ContinuousAt f 2 := by dsimp [f]; fun_prop (disch := norm_num)
  have hg : ContinuousAt g 2 := by dsimp [g]; fun_prop (disch := norm_num)
  have hl : ContinuousWithinAt lowerAuxiliaryError (Icc 1 2) 2 :=
    hf.continuousWithinAt.congr
      (fun s hs => lowerAuxiliaryError_initial s hs.2)
      (lowerAuxiliaryError_initial 2 le_rfl)
  have hr : ContinuousWithinAt lowerAuxiliaryError (Icc 2 3) 2 :=
    hg.continuousWithinAt.congr
      (fun s hs => lowerAuxiliaryError_first_interval s hs.1 (by linarith [hs.2]))
      (lowerAuxiliaryError_first_interval 2 le_rfl (by norm_num))
  have h := hl.union hr
  have hu : Icc (1 : ℝ) 2 ∪ Icc 2 3 = Icc 1 3 := by
    ext s
    simp only [mem_union, mem_Icc]
    constructor
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
    · intro h
      by_cases hs : s ≤ 2
      · exact Or.inl ⟨h.1, hs⟩
      · exact Or.inr ⟨by linarith, h.2⟩
  rw [hu] at h
  exact h.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
theorem continuousOn_lowerAuxiliaryError : ContinuousOn lowerAuxiliaryError (Ioi 0) := by
  intro s hs
  rcases lt_trichotomy s 2 with hlt | rfl | hgt
  · have hs0 : s ≠ 0 := ne_of_gt hs
    have hc : ContinuousAt (fun t : ℝ => 2 * linearSieveInitialConstant / t ^ 2) s := by
      fun_prop (disch := simp [hs0])
    have heq : lowerAuxiliaryError =ᶠ[𝓝 s]
        (fun t : ℝ => 2 * linearSieveInitialConstant / t ^ 2) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact lowerAuxiliaryError_initial t (le_of_lt ht)
    exact (hc.congr_of_eventuallyEq heq).continuousWithinAt
  · exact continuousAt_lowerAuxiliaryError_two.continuousWithinAt
  · exact ((continuousOn_lowerAuxiliaryError_above_two s hgt).continuousAt
      (Ioi_mem_nhds hgt)).continuousWithinAt
theorem antitoneOn_sq_mul_upperAuxiliaryError_above_three :
    AntitoneOn (fun s => s ^ 2 * upperAuxiliaryError s) (Ici 3) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 3)
    (continuousOn_id.pow 2 |>.mul (continuousOn_upperAuxiliaryError.mono
      (fun s hs => by change 1 < s; linarith [show 3 ≤ s from hs])))
    (f' := fun s => -s * lowerAuxiliaryError (s - 1))
  · intro s hs
    rw [interior_Ici] at hs
    exact (hasDerivAt_sq_mul_upperAuxiliaryError s hs).hasDerivWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [show 3 < s from hs])
      (lowerAuxiliaryError_nonneg (s - 1) (by linarith [show 3 < s from hs]))
theorem antitoneOn_sq_mul_lowerAuxiliaryError_above_two :
    AntitoneOn (fun s => s ^ 2 * lowerAuxiliaryError s) (Ici 2) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 2)
    (continuousOn_id.pow 2 |>.mul (continuousOn_lowerAuxiliaryError.mono
      (fun s hs => by change 0 < s; linarith [show 2 ≤ s from hs])))
    (f' := fun s => -s * upperAuxiliaryError (s - 1))
  · intro s hs
    rw [interior_Ici] at hs
    exact (hasDerivAt_sq_mul_lowerAuxiliaryError s hs).hasDerivWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [show 2 < s from hs])
      (upperAuxiliaryError_nonneg (s - 1) (by linarith [show 2 < s from hs]))
theorem sq_mul_upperAuxiliaryError_initial (s : ℝ) (hs : 1 < s) (hs3 : s ≤ 3) :
    s ^ 2 * upperAuxiliaryError s = linearSieveInitialConstant := by
  rw [upperAuxiliaryError_initial s hs hs3]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 (by linarith))
theorem sq_mul_lowerAuxiliaryError_initial (s : ℝ) (hs : 0 < s) (hs2 : s ≤ 2) :
    s ^ 2 * lowerAuxiliaryError s = 2 * linearSieveInitialConstant := by
  rw [lowerAuxiliaryError_initial s hs2]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hs))
theorem antitoneOn_sq_mul_upperAuxiliaryError :
    AntitoneOn (fun s => s ^ 2 * upperAuxiliaryError s) (Ioi 1) := by
  intro s hs t ht hst
  dsimp only
  by_cases hs3 : 3 ≤ s
  · exact antitoneOn_sq_mul_upperAuxiliaryError_above_three hs3 (hs3.trans hst) hst
  · by_cases ht3 : t ≤ 3
    · rw [sq_mul_upperAuxiliaryError_initial s hs (le_of_not_ge hs3),
        sq_mul_upperAuxiliaryError_initial t ht ht3]
    · have h := antitoneOn_sq_mul_upperAuxiliaryError_above_three
        (show (3 : ℝ) ∈ Ici 3 by simp) (le_of_not_ge ht3) (le_of_not_ge ht3)
      dsimp only at h ⊢
      rw [sq_mul_upperAuxiliaryError_initial 3 (by norm_num) le_rfl] at h
      rwa [sq_mul_upperAuxiliaryError_initial s hs (le_of_not_ge hs3)]
theorem antitoneOn_sq_mul_lowerAuxiliaryError :
    AntitoneOn (fun s => s ^ 2 * lowerAuxiliaryError s) (Ioi 0) := by
  intro s hs t ht hst
  dsimp only
  by_cases hs2 : 2 ≤ s
  · exact antitoneOn_sq_mul_lowerAuxiliaryError_above_two hs2 (hs2.trans hst) hst
  · by_cases ht2 : t ≤ 2
    · rw [sq_mul_lowerAuxiliaryError_initial s hs (le_of_not_ge hs2),
        sq_mul_lowerAuxiliaryError_initial t ht ht2]
    · have h := antitoneOn_sq_mul_lowerAuxiliaryError_above_two
        (show (2 : ℝ) ∈ Ici 2 by simp) (le_of_not_ge ht2) (le_of_not_ge ht2)
      dsimp only at h ⊢
      rw [sq_mul_lowerAuxiliaryError_initial 2 (by norm_num) le_rfl] at h
      rwa [sq_mul_lowerAuxiliaryError_initial s hs (le_of_not_ge hs2)]
end Chen.LinearSieve
end

-- ContinuousPositivity
section
open Set
namespace Chen.LinearSieve
theorem rosserContinuousTerm_pos (n : ℕ) (s : ℝ) (hs : 0 < s)
    (hstop : s < (n : ℝ) + 3) :
    0 < rosserContinuousTerm (n + 1) s := by
  induction n generalizing s with
  | zero =>
    rw [rosserContinuousTerm_one s hs, max_eq_left (by norm_num at hstop; linarith)]
    exact div_pos (by norm_num at hstop; linarith) hs
  | succ n ih =>
    have hc := rosserContinuousCutoff_bounds (n + 2)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsB : s < (n : ℝ) + 4 := by push_cast at hstop; linarith
    have haB : max s (rosserContinuousCutoff (n + 2)) < (n : ℝ) + 4 :=
      max_lt hsB (by linarith)
    have ha2 : 2 ≤ max s (rosserContinuousCutoff (n + 2)) :=
      hc.1.trans (le_max_right _ _)
    change 0 < continuousTail (rosserContinuousCutoff (n + 2)) ((n : ℝ) + 4)
      (fun t => rosserContinuousTerm (n + 1) (t - 1)) s
    rw [continuousTail, tailCutoff, min_eq_left haB.le]
    apply div_pos _ hs
    apply intervalIntegral.integral_pos haB
    · exact (continuousOn_rosserContinuousTerm (n + 1)).comp
        (continuousOn_id.sub continuousOn_const)
        (fun t ht => by change 0 < t - 1; linarith [ht.1])
    · intro t ht
      exact rosserContinuousTerm_nonneg _ _ (by linarith [ht.1])
    · refine ⟨max s (rosserContinuousCutoff (n + 2)), ⟨le_rfl, haB.le⟩, ?_⟩
      exact ih _ (by linarith) (by linarith)
theorem upperContinuousError_pos (s : ℝ) (hs : 1 < s) :
    0 < upperContinuousError s := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  have hp := rosserContinuousTerm_pos (2 * n) s (by linarith)
    (by push_cast; have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hsum := (summable_odd_rosserContinuousTerm s hs).sum_le_tsum {n}
    (fun k _ => rosserContinuousTerm_nonneg _ s (by linarith))
  simp only [Finset.sum_singleton] at hsum
  exact hp.trans_le hsum
theorem upperAuxiliaryError_pos (s : ℝ) (hs : 1 < s) :
    0 < upperAuxiliaryError s := by
  apply div_pos _ (by linarith : 0 < s)
  exact add_pos_of_nonneg_of_pos
    (lowerContinuousError_bounds _ (le_max_right _ _)).1 (upperContinuousError_pos s hs)
theorem lowerAuxiliaryError_pos (s : ℝ) (hs : 0 < s) :
    0 < lowerAuxiliaryError s := by
  rw [lowerAuxiliaryError]
  split_ifs with hs2
  · have hA : 0 < linearSieveInitialConstant := by
      linarith [linearSieveInitialConstant_ge_three]
    positivity
  · apply div_pos _ hs
    exact add_pos_of_pos_of_nonneg (upperContinuousError_pos _ (by linarith))
      (lowerContinuousError_bounds s (by linarith)).1
end Chen.LinearSieve
end

-- ContinuousAuxiliaryIntegrals
section
open Set Filter MeasureTheory
open scoped Topology
namespace Chen.LinearSieve
theorem integral_mul_shift_lowerAuxiliaryError (s b : ℝ) (hs : 3 ≤ s) (hsb : s ≤ b) :
    (∫ t in s..b, t * lowerAuxiliaryError (t - 1)) =
      s ^ 2 * upperAuxiliaryError s - b ^ 2 * upperAuxiliaryError b := by
  have hc : ContinuousOn (fun t => t * lowerAuxiliaryError (t - 1)) (Icc s b) :=
    continuousOn_id.mul (continuousOn_lowerAuxiliaryError.comp
      (continuousOn_id.sub continuousOn_const)
      (fun t ht => by change 0 < t - 1; linarith [ht.1]))
  have hi : IntervalIntegrable (fun t => t * lowerAuxiliaryError (t - 1)) volume s b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hsb] using hc
  have hf : ContinuousOn (fun t => t ^ 2 * upperAuxiliaryError t) (Icc s b) :=
    (continuousOn_id.pow 2).mul (continuousOn_upperAuxiliaryError.mono
      (fun t ht => by change 1 < t; linarith [ht.1]))
  have hd : ∀ t ∈ Ioo s b, HasDerivAt (fun t => t ^ 2 * upperAuxiliaryError t)
      (-(t * lowerAuxiliaryError (t - 1))) t := by
    intro t ht
    simpa only [neg_mul] using hasDerivAt_sq_mul_upperAuxiliaryError t (by linarith [ht.1])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsb hf hd hi.neg
  rw [intervalIntegral.integral_neg] at h
  linarith
theorem integral_mul_shift_upperAuxiliaryError (s b : ℝ) (hs : 2 ≤ s) (hsb : s ≤ b) :
    (∫ t in s..b, t * upperAuxiliaryError (t - 1)) =
      s ^ 2 * lowerAuxiliaryError s - b ^ 2 * lowerAuxiliaryError b := by
  let H : ℝ → ℝ := fun t => if t ≤ 3 then
    linearSieveInitialConstant / (t - 1) ^ 2 else upperAuxiliaryError (t - 1)
  have hH : ∀ t ∈ Ioc s b, H t = upperAuxiliaryError (t - 1) := by
    intro t ht
    dsimp [H]
    split_ifs with ht3
    · exact (upperAuxiliaryError_initial (t - 1) (by linarith [ht.1]) (by linarith)).symm
    · rfl
  have hcH : ContinuousOn H (Icc s b) := by
    apply ContinuousOn.if
    · intro t ht
      have heq : t = 3 := by
        have hm := ht.2
        change t ∈ frontier (Iic (3 : ℝ)) at hm
        simpa only [frontier_Iic, mem_singleton_iff] using hm
      subst t
      simpa only [show (3 : ℝ) - 1 = 2 by norm_num] using
        (upperAuxiliaryError_initial 2 (by norm_num) (by norm_num)).symm
    · apply continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2)
      intro t ht
      apply pow_ne_zero 2
      change t - 1 ≠ 0
      linarith [ht.1.1]
    · apply continuousOn_upperAuxiliaryError.comp (continuousOn_id.sub continuousOn_const)
      intro t ht
      have ht3 : 3 ≤ t := by
        have hm := ht.2
        simp only [not_le] at hm
        change t ∈ closure (Ioi (3 : ℝ)) at hm
        simpa only [closure_Ioi, mem_Ici] using hm
      change 1 < t - 1
      linarith
  have hi : IntervalIntegrable (fun t => t * H t) volume s b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hsb, Pi.mul_def, id_eq] using continuousOn_id.mul hcH
  have hf : ContinuousOn (fun t => t ^ 2 * lowerAuxiliaryError t) (Icc s b) :=
    (continuousOn_id.pow 2).mul (continuousOn_lowerAuxiliaryError.mono
      (fun t ht => by change 0 < t; linarith [ht.1]))
  have hd : ∀ t ∈ Ioo s b, HasDerivAt (fun t => t ^ 2 * lowerAuxiliaryError t)
      (-(t * H t)) t := by
    intro t ht
    rw [hH t ⟨ht.1, ht.2.le⟩]
    simpa only [neg_mul] using hasDerivAt_sq_mul_lowerAuxiliaryError t (by linarith [ht.1])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsb hf hd hi.neg
  rw [intervalIntegral.integral_neg] at h
  have heq : (∫ t in s..b, t * H t) = ∫ t in s..b, t * upperAuxiliaryError (t - 1) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hsb]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hH t ht]
  rw [heq] at h
  linarith
end Chen.LinearSieve
end

-- AuxiliaryLowerStep
section
open Set MeasureTheory
namespace Chen.LinearSieve
theorem antitoneOn_of_sq_mul_nonneg (a : ℝ) (H : ℝ → ℝ) (ha : 0 ≤ a)
    (hH : ∀ s ∈ Ioi a, 0 ≤ H s)
    (hanti : AntitoneOn (fun s => s ^ 2 * H s) (Ioi a)) :
    AntitoneOn H (Ioi a) := by
  intro s hs t ht hst
  have hs0 : 0 < s := lt_of_le_of_lt ha hs
  have ht0 : 0 < t := hs0.trans_le hst
  have hw := hanti hs ht hst
  have hp : s ^ 2 ≤ t ^ 2 := by nlinarith
  have hn := mul_nonneg (sub_nonneg.mpr hp) (hH t ht)
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs0)).mp
  dsimp only at hw
  nlinarith
theorem antitoneOn_upperAuxiliaryError : AntitoneOn upperAuxiliaryError (Ioi 1) :=
  antitoneOn_of_sq_mul_nonneg 1 _ (by norm_num)
    (fun s hs => upperAuxiliaryError_nonneg s hs) antitoneOn_sq_mul_upperAuxiliaryError
theorem antitoneOn_lowerAuxiliaryError : AntitoneOn lowerAuxiliaryError (Ioi 0) :=
  antitoneOn_of_sq_mul_nonneg 0 _ le_rfl
    (fun s hs => lowerAuxiliaryError_nonneg s hs) antitoneOn_sq_mul_lowerAuxiliaryError
theorem mul_shift_integral_lower_bound (a s ε : ℝ) (H : ℝ → ℝ)
    (hs0 : 0 ≤ s) (hs : a + 1 < s) (hε : 0 ≤ ε)
    (hcont : ContinuousOn H (Ioi a)) (hH : ∀ t ∈ Ioi a, 0 ≤ H t)
    (hanti : AntitoneOn H (Ioi a)) :
    ε * s * H (s + ε - 1) ≤ ∫ t in s..s + ε, t * H (t - 1) := by
  have hsb : s ≤ s + ε := by linarith
  have hHc : ContinuousOn (fun t => H (t - 1)) (Icc s (s + ε)) :=
    hcont.comp (continuousOn_id.sub continuousOn_const)
      (fun t ht => by change a < t - 1; linarith [ht.1])
  have hi : IntervalIntegrable (fun t => t * H (t - 1)) volume s (s + ε) :=
    (continuousOn_id.mul hHc).intervalIntegrable_of_Icc hsb
  have hm := intervalIntegral.integral_mono_on hsb
    (intervalIntegrable_const (c := s * H (s + ε - 1))) hi
    (show ∀ t ∈ Icc s (s + ε), s * H (s + ε - 1) ≤ t * H (t - 1) from by
      intro t ht
      have hp := hanti (show t - 1 ∈ Ioi a by change a < t - 1; linarith [ht.1])
        (show s + ε - 1 ∈ Ioi a by change a < s + ε - 1; linarith)
        (sub_le_sub_right ht.2 1)
      exact _root_.mul_le_mul ht.1 hp
        (hH _ (by change a < s + ε - 1; linarith)) (hs0.trans ht.1))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_assoc]
    using hm
theorem upperAuxiliaryError_lower_step (s ε : ℝ) (hs : 3 ≤ s) (hε : 0 ≤ ε) :
    (ε / s) * lowerAuxiliaryError (s + ε - 1) ≤ upperAuxiliaryError s := by
  have hs0 : 0 < s := by linarith
  have hi := mul_shift_integral_lower_bound 0 s ε lowerAuxiliaryError hs0.le
    (by linarith) hε continuousOn_lowerAuxiliaryError
    (fun t ht => lowerAuxiliaryError_nonneg t ht) antitoneOn_lowerAuxiliaryError
  rw [integral_mul_shift_lowerAuxiliaryError s (s + ε) hs (by linarith)] at hi
  have hn := mul_nonneg (sq_nonneg (s + ε))
    (upperAuxiliaryError_nonneg (s + ε) (by linarith))
  rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
  apply (mul_le_mul_iff_right₀ hs0).mp
  nlinarith
theorem lowerAuxiliaryError_lower_step (s ε : ℝ) (hs : 2 < s) (hε : 0 ≤ ε) :
    (ε / s) * upperAuxiliaryError (s + ε - 1) ≤ lowerAuxiliaryError s := by
  have hs0 : 0 < s := by linarith
  have hi := mul_shift_integral_lower_bound 1 s ε upperAuxiliaryError hs0.le
    (by linarith) hε continuousOn_upperAuxiliaryError
    (fun t ht => upperAuxiliaryError_nonneg t ht) antitoneOn_upperAuxiliaryError
  rw [integral_mul_shift_upperAuxiliaryError s (s + ε) hs.le (by linarith)] at hi
  have hn := mul_nonneg (sq_nonneg (s + ε))
    (lowerAuxiliaryError_nonneg (s + ε) (by linarith))
  rw [div_mul_eq_mul_div, div_le_iff₀ hs0]
  apply (mul_le_mul_iff_right₀ hs0).mp
  nlinarith
end Chen.LinearSieve
end

-- AuxiliarySumPairing
section
open Set MeasureTheory Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def auxiliaryErrorSum (s : ℝ) : ℝ :=
  upperAuxiliaryError s + lowerAuxiliaryError s
noncomputable def auxiliaryAdjoint (s : ℝ) : ℝ := s ^ 2 - 2 * s + 1 / 2
theorem auxiliaryErrorSum_pos (s : ℝ) (hs : 1 < s) :
    0 < auxiliaryErrorSum s :=
  add_pos (upperAuxiliaryError_pos s hs) (lowerAuxiliaryError_pos s (by linarith))
theorem continuousOn_auxiliaryErrorSum : ContinuousOn auxiliaryErrorSum (Ioi 1) :=
  continuousOn_upperAuxiliaryError.add
    (continuousOn_lowerAuxiliaryError.mono (by intro s hs; change 0 < s; linarith [show 1 < s from hs]))
theorem antitoneOn_auxiliaryErrorSum : AntitoneOn auxiliaryErrorSum (Ioi 1) := by
  intro s hs t ht hst
  exact _root_.add_le_add (antitoneOn_upperAuxiliaryError hs ht hst)
    (antitoneOn_lowerAuxiliaryError (by change 0 < s; linarith [show 1 < s from hs])
      (by change 0 < t; linarith [show 1 < t from ht]) hst)
theorem hasDerivAt_continuousErrorSum (s : ℝ) (hs : 2 < s) :
    HasDerivAt (fun t => upperContinuousError t + lowerContinuousError t)
      (-auxiliaryErrorSum s) s := by
  have hu := hasDerivAt_upperContinuousError_all s (by linarith)
  have hl := hasDerivAt_lowerContinuousError s hs
  have h := hu.add hl
  rw [← hu.deriv, ← hl.deriv] at h
  rw [← neg_neg (deriv upperContinuousError s),
    ← upperAuxiliaryError_eq_neg_deriv s (by linarith),
    ← neg_neg (deriv lowerContinuousError s),
    ← lowerAuxiliaryError_eq_neg_deriv s hs] at h
  exact h.congr_deriv (by dsimp [auxiliaryErrorSum]; ring)
theorem mul_auxiliaryErrorSum (s : ℝ) (hs : 3 < s) :
    s * auxiliaryErrorSum s =
      upperContinuousError s + lowerContinuousError s +
        (upperContinuousError (s - 1) + lowerContinuousError (s - 1)) := by
  unfold auxiliaryErrorSum upperAuxiliaryError lowerAuxiliaryError
  rw [max_eq_left (by linarith), if_neg (by linarith : ¬s ≤ 2)]
  field_simp
  ring
theorem hasDerivAt_sq_mul_auxiliaryErrorSum (s : ℝ) (hs : 3 < s) :
    HasDerivAt (fun t => t ^ 2 * auxiliaryErrorSum t)
      (-s * auxiliaryErrorSum (s - 1)) s := by
  convert! (hasDerivAt_sq_mul_upperAuxiliaryError s hs).add
    (hasDerivAt_sq_mul_lowerAuxiliaryError s (by linarith)) using 1 <;>
    simp only [auxiliaryErrorSum, Pi.add_def, ← mul_add]
  ring
theorem hasDerivAt_auxiliaryErrorSum (s : ℝ) (hs : 3 < s) :
    HasDerivAt auxiliaryErrorSum
      (-(2 * auxiliaryErrorSum s + auxiliaryErrorSum (s - 1)) / s) s := by
  have hs0 : s ≠ 0 := by linarith
  have hd := (hasDerivAt_sq_mul_auxiliaryErrorSum s hs).div
    ((hasDerivAt_id s).pow 2) (pow_ne_zero 2 hs0)
  have he : (fun t => t ^ 2 * auxiliaryErrorSum t / t ^ 2) =ᶠ[𝓝 s]
      auxiliaryErrorSum := by
    filter_upwards [eventually_ne_nhds hs0] with t ht
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)
  apply (hd.congr_of_eventuallyEq he.symm).congr_deriv
  dsimp
  field_simp
  ring
theorem hasDerivAt_auxiliaryAdjoint (s : ℝ) :
    HasDerivAt auxiliaryAdjoint (2 * s - 2) s := by
  apply ((((hasDerivAt_id s).pow 2).sub
    ((hasDerivAt_id s).const_mul 2)).add_const (1 / 2)).congr_deriv
  simp
theorem auxiliaryAdjoint_delay_identity (s : ℝ) :
    s * (2 * s - 2) = auxiliaryAdjoint s + auxiliaryAdjoint (s + 1) := by
  unfold auxiliaryAdjoint
  ring
theorem auxiliaryAdjoint_pos (s : ℝ) (hs : 2 ≤ s) : 0 < auxiliaryAdjoint s := by
  unfold auxiliaryAdjoint
  nlinarith
theorem auxiliaryErrorSum_pairing_zero (s : ℝ) (hs : 3 < s) :
    s * auxiliaryAdjoint s * auxiliaryErrorSum s =
      ∫ t in (s - 1)..s, auxiliaryAdjoint (t + 1) * auxiliaryErrorSum t := by
  let R : ℝ → ℝ := fun t => upperContinuousError t + lowerContinuousError t
  have hab : s - 1 ≤ s := by linarith
  have hR : ContinuousOn R (Icc (s - 1) s) :=
    (continuousOn_upperContinuousError.mono
      (by intro t ht; change 1 < t; linarith [ht.1])).add
    (continuousOn_lowerContinuousError.mono
      (by intro t ht; change 2 ≤ t; linarith [ht.1]))
  have hQ : ContinuousOn auxiliaryErrorSum (Icc (s - 1) s) :=
    continuousOn_auxiliaryErrorSum.mono
      (by intro t ht; change 1 < t; linarith [ht.1])
  have hq : Continuous (fun t : ℝ => auxiliaryAdjoint (t + 1)) := by
    unfold auxiliaryAdjoint
    fun_prop
  have hq' : ∀ t : ℝ, HasDerivAt (fun x => auxiliaryAdjoint (x + 1)) (2 * t) t := by
    intro t
    apply ((hasDerivAt_auxiliaryAdjoint (t + 1)).comp t
      ((hasDerivAt_id t).add_const 1)).congr_deriv
    ring
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := s - 1) (b := s) hq.continuousOn
    (by rwa [uIcc_of_le hab])
    (fun t _ => hq' t)
    (show ∀ t ∈ Ioo (min (s - 1) s) (max (s - 1) s),
      HasDerivAt R (-auxiliaryErrorSum t) t from by
      intro t ht
      rw [min_eq_left hab, max_eq_right hab] at ht
      exact hasDerivAt_continuousErrorSum t (by linarith [ht.1]))
    ((continuous_const.mul continuous_id).intervalIntegrable (a := s - 1) (b := s))
    (hQ.neg.intervalIntegrable_of_Icc hab)
  have hp := continuousErrorMass_pairing_zero s hs.le
  have he : (fun t => 2 * t * R t) = fun t => 2 * continuousErrorMass t := by
    funext t
    dsimp [R, continuousErrorMass]
    ring
  change (∫ t in (s - 1)..s, auxiliaryAdjoint (t + 1) * -auxiliaryErrorSum t) =
    auxiliaryAdjoint (s + 1) * R s - auxiliaryAdjoint (s - 1 + 1) * R (s - 1) -
      ∫ t in (s - 1)..s, 2 * t * R t at hi
  simp only [mul_neg, intervalIntegral.integral_neg, sub_add_cancel] at hi
  rw [he, intervalIntegral.integral_const_mul, ← hp] at hi
  have hm := mul_auxiliaryErrorSum s hs
  change s * auxiliaryErrorSum s = R s + R (s - 1) at hm
  have hmass : continuousErrorMass s = s * R s := by
    dsimp [continuousErrorMass, R]
    ring
  rw [hmass] at hi
  have ha := auxiliaryAdjoint_delay_identity s
  nlinarith [congrArg (fun x => auxiliaryAdjoint s * x) hm,
    congrArg (fun x => R s * x) ha]
end Chen.LinearSieve
end

-- AuxiliarySumDecay
section
open Set MeasureTheory
namespace Chen.LinearSieve
theorem monotoneOn_auxiliaryAdjoint : MonotoneOn auxiliaryAdjoint (Ici 2) := by
  intro s hs t ht hst
  change 2 ≤ s at hs
  change 2 ≤ t at ht
  dsimp [auxiliaryAdjoint]
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ t + s - 2 by linarith)]
theorem auxiliaryErrorSum_shift_pairing_bound (s : ℝ) (hs : 3 < s) :
    s * auxiliaryAdjoint s * auxiliaryErrorSum s ≤
      auxiliaryAdjoint (s + 1) * auxiliaryErrorSum (s - 1) := by
  rw [auxiliaryErrorSum_pairing_zero s hs]
  have hab : s - 1 ≤ s := by linarith
  have hc : ContinuousOn (fun t => auxiliaryAdjoint (t + 1) * auxiliaryErrorSum t)
      (Icc (s - 1) s) := by
    apply ContinuousOn.mul _ (continuousOn_auxiliaryErrorSum.mono
      (by intro t ht; change 1 < t; linarith [ht.1]))
    unfold auxiliaryAdjoint
    fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab (hc.intervalIntegrable_of_Icc hab)
    (intervalIntegrable_const (c := auxiliaryAdjoint (s + 1) * auxiliaryErrorSum (s - 1)))
    (show ∀ t ∈ Icc (s - 1) s,
      auxiliaryAdjoint (t + 1) * auxiliaryErrorSum t ≤
        auxiliaryAdjoint (s + 1) * auxiliaryErrorSum (s - 1) from by
      intro t ht
      exact _root_.mul_le_mul
        (monotoneOn_auxiliaryAdjoint (by change 2 ≤ t + 1; linarith [ht.1])
          (by change 2 ≤ s + 1; linarith) (by linarith [ht.2]))
        (antitoneOn_auxiliaryErrorSum (by change 1 < s - 1; linarith)
          (by change 1 < t; linarith [ht.1]) ht.1)
        (auxiliaryErrorSum_pos t (by linarith [ht.1])).le
        (auxiliaryAdjoint_pos (s + 1) (by linarith)).le)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul]
    using hi
theorem auxiliaryErrorSum_shift_lower (s : ℝ) (hs : 3 < s) :
    s * auxiliaryErrorSum s ≤ 3 * auxiliaryErrorSum (s - 1) := by
  have h := auxiliaryErrorSum_shift_pairing_bound s hs
  have hq : auxiliaryAdjoint (s + 1) ≤ 3 * auxiliaryAdjoint s := by
    dsimp [auxiliaryAdjoint]
    nlinarith
  have hp := auxiliaryAdjoint_pos s (by linarith)
  have hn := (auxiliaryErrorSum_pos (s - 1) (by linarith)).le
  have hm := mul_le_mul_of_nonneg_right hq hn
  nlinarith
end Chen.LinearSieve
end

-- AuxiliaryDifferencePairing
section
open Set MeasureTheory
namespace Chen.LinearSieve
noncomputable def auxiliaryErrorDifference (s : ℝ) : ℝ :=
  upperAuxiliaryError s - lowerAuxiliaryError s
theorem continuousOn_auxiliaryErrorDifference :
    ContinuousOn auxiliaryErrorDifference (Ioi 1) :=
  continuousOn_upperAuxiliaryError.sub (continuousOn_lowerAuxiliaryError.mono
    (by intro s hs; change 0 < s; linarith [show 1 < s from hs]))
theorem hasDerivAt_continuousErrorDifference (s : ℝ) (hs : 2 < s) :
    HasDerivAt (fun t => upperContinuousError t - lowerContinuousError t)
      (-auxiliaryErrorDifference s) s := by
  have hu := hasDerivAt_upperContinuousError_all s (by linarith)
  have hl := hasDerivAt_lowerContinuousError s hs
  have h := hu.sub hl
  rw [← hu.deriv, ← hl.deriv] at h
  rw [← neg_neg (deriv upperContinuousError s),
    ← upperAuxiliaryError_eq_neg_deriv s (by linarith),
    ← neg_neg (deriv lowerContinuousError s),
    ← lowerAuxiliaryError_eq_neg_deriv s hs] at h
  exact h.congr_deriv (by dsimp [auxiliaryErrorDifference]; ring)
theorem mul_auxiliaryErrorDifference (s : ℝ) (hs : 3 < s) :
    s * auxiliaryErrorDifference s =
      (upperContinuousError s - lowerContinuousError s) -
        (upperContinuousError (s - 1) - lowerContinuousError (s - 1)) := by
  unfold auxiliaryErrorDifference upperAuxiliaryError lowerAuxiliaryError
  rw [max_eq_left (by linarith), if_neg (by linarith : ¬s ≤ 2)]
  field_simp
  ring
theorem auxiliaryErrorDifference_pairing_zero (s : ℝ) (hs : 3 < s) :
    (∫ t in (s - 1)..s, auxiliaryErrorDifference t) =
      -(s * auxiliaryErrorDifference s) := by
  have hab : s - 1 ≤ s := by linarith
  have hd : ∀ t ∈ uIcc (s - 1) s,
      HasDerivAt (fun t => upperContinuousError t - lowerContinuousError t)
        (-auxiliaryErrorDifference t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact hasDerivAt_continuousErrorDifference t (by linarith [ht.1])
  have hc := continuousOn_auxiliaryErrorDifference.mono
    (show Icc (s - 1) s ⊆ Ioi 1 from by
      intro t ht; change 1 < t; linarith [ht.1])
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.neg.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_neg, ← mul_auxiliaryErrorDifference s hs] at hi
  linarith
theorem integral_auxiliaryErrorSum_lt_mass (s : ℝ) (hs : 3 < s) :
    (∫ t in (s - 1)..s, auxiliaryErrorSum t) < s * auxiliaryErrorSum s := by
  have hc := continuousOn_auxiliaryErrorSum.mono
    (show Icc (s - 1) s ⊆ Ioi 1 from by
      intro t ht; change 1 < t; linarith [ht.1])
  have hq : Continuous (fun t : ℝ => auxiliaryAdjoint (t + 1)) := by
    unfold auxiliaryAdjoint
    fun_prop
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show s - 1 < s by linarith) (hc.const_mul (auxiliaryAdjoint s))
    (hq.continuousOn.mul hc)
    (show ∀ t ∈ Ioc (s - 1) s,
      auxiliaryAdjoint s * auxiliaryErrorSum t ≤
        auxiliaryAdjoint (t + 1) * auxiliaryErrorSum t from by
      intro t ht
      exact mul_le_mul_of_nonneg_right
        (monotoneOn_auxiliaryAdjoint (by change 2 ≤ s; linarith)
          (by change 2 ≤ t + 1; linarith [ht.1]) (by linarith [ht.1]))
        (auxiliaryErrorSum_pos t (by linarith [ht.1])).le)
    (show ∃ t ∈ Icc (s - 1) s,
      auxiliaryAdjoint s * auxiliaryErrorSum t <
        auxiliaryAdjoint (t + 1) * auxiliaryErrorSum t from by
      refine ⟨s, ⟨by linarith, le_rfl⟩, ?_⟩
      apply mul_lt_mul_of_pos_right _ (auxiliaryErrorSum_pos s (by linarith))
      dsimp [auxiliaryAdjoint]
      nlinarith)
  simp only [Pi.mul_apply] at hi
  rw [intervalIntegral.integral_const_mul, ← auxiliaryErrorSum_pairing_zero s hs] at hi
  have hp := auxiliaryAdjoint_pos s (by linarith)
  nlinarith
end Chen.LinearSieve
end

-- AuxiliaryComparability
section
open Set MeasureTheory
namespace Chen.LinearSieve
noncomputable def auxiliaryRelativeDifference (s : ℝ) : ℝ :=
  |auxiliaryErrorDifference s| / auxiliaryErrorSum s
theorem continuousOn_auxiliaryRelativeDifference :
    ContinuousOn auxiliaryRelativeDifference (Ioi 1) :=
  continuousOn_auxiliaryErrorDifference.abs.div continuousOn_auxiliaryErrorSum
    (fun s hs => (auxiliaryErrorSum_pos s hs).ne')
theorem auxiliaryRelativeDifference_nonneg (s : ℝ) (hs : 1 < s) :
    0 ≤ auxiliaryRelativeDifference s :=
  div_nonneg (abs_nonneg _) (auxiliaryErrorSum_pos s hs).le
theorem auxiliaryRelativeDifference_lt_one (s : ℝ) (hs : 1 < s) :
    auxiliaryRelativeDifference s < 1 := by
  rw [auxiliaryRelativeDifference, div_lt_one (auxiliaryErrorSum_pos s hs)]
  have hu := upperAuxiliaryError_pos s hs
  have hl := lowerAuxiliaryError_pos s (by linarith)
  dsimp [auxiliaryErrorDifference, auxiliaryErrorSum]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩
theorem auxiliaryRelativeDifference_bound_of_initial (η : ℝ) (hη : 0 ≤ η)
    (hinit : ∀ s ∈ Icc (2 : ℝ) 3, auxiliaryRelativeDifference s ≤ η) :
    ∀ s : ℝ, 2 ≤ s → auxiliaryRelativeDifference s ≤ η := by
  intro s hs
  have hc := continuousOn_auxiliaryRelativeDifference.mono
    (show Icc (2 : ℝ) s ⊆ Ioi 1 from by
      intro t ht; change 1 < t; linarith [ht.1])
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs) hc
  have hm' : auxiliaryRelativeDifference m ≤ η := by
    by_contra hn
    have hn' : η < auxiliaryRelativeDifference m := lt_of_not_ge hn
    have hMpos : 0 < auxiliaryRelativeDifference m := hη.trans_lt hn'
    have hm3 : 3 < m := by
      by_contra hm3
      exact hn (hinit m ⟨hm.1, le_of_not_gt hm3⟩)
    have hab : m - 1 ≤ m := by linarith
    have hP := continuousOn_auxiliaryErrorDifference.mono
      (show Icc (m - 1) m ⊆ Ioi 1 from by
        intro t ht; change 1 < t; linarith [ht.1])
    have hQ := continuousOn_auxiliaryErrorSum.mono
      (show Icc (m - 1) m ⊆ Ioi 1 from by
        intro t ht; change 1 < t; linarith [ht.1])
    have hi := intervalIntegral.integral_mono_on (μ := volume) hab
      (hP.abs.intervalIntegrable_of_Icc hab)
      ((hQ.const_mul (auxiliaryRelativeDifference m)).intervalIntegrable_of_Icc hab)
      (show ∀ t ∈ Icc (m - 1) m, |auxiliaryErrorDifference t| ≤
        auxiliaryRelativeDifference m * auxiliaryErrorSum t from by
        intro t ht
        have htmax := hmax ⟨by linarith [ht.1], ht.2.trans hm.2⟩
        exact (div_le_iff₀ (auxiliaryErrorSum_pos t (by linarith [ht.1]))).mp htmax)
    have hnorm := intervalIntegral.abs_integral_le_integral_abs
      (f := auxiliaryErrorDifference) (μ := volume) hab
    rw [auxiliaryErrorDifference_pairing_zero m hm3, abs_neg, abs_mul,
      abs_of_pos (show 0 < m by linarith)] at hnorm
    rw [intervalIntegral.integral_const_mul] at hi
    have hstrict := mul_lt_mul_of_pos_left (integral_auxiliaryErrorSum_lt_mass m hm3) hMpos
    have he : auxiliaryRelativeDifference m * auxiliaryErrorSum m =
        |auxiliaryErrorDifference m| :=
      div_mul_cancel₀ _ (auxiliaryErrorSum_pos m (by linarith)).ne'
    nlinarith [congrArg (fun x => m * x) he]
  exact (hmax ⟨hs, le_rfl⟩).trans hm'
theorem auxiliaryRelativeDifference_uniform_bound :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
      ∀ s : ℝ, 2 ≤ s → auxiliaryRelativeDifference s ≤ η := by
  have hc := continuousOn_auxiliaryRelativeDifference.mono
    (show Icc (2 : ℝ) 3 ⊆ Ioi 1 from by
      intro t ht; change 1 < t; linarith [ht.1])
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (by norm_num : (Icc (2 : ℝ) 3).Nonempty) hc
  have hm1 : 1 < m := by linarith [hm.1]
  refine ⟨auxiliaryRelativeDifference m, auxiliaryRelativeDifference_nonneg m hm1,
    auxiliaryRelativeDifference_lt_one m hm1, ?_⟩
  exact auxiliaryRelativeDifference_bound_of_initial _
    (auxiliaryRelativeDifference_nonneg m hm1) hmax
theorem auxiliaryErrors_comparable_to_sum :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ s : ℝ, 2 ≤ s →
      (c * auxiliaryErrorSum s ≤ upperAuxiliaryError s ∧
        upperAuxiliaryError s ≤ auxiliaryErrorSum s) ∧
      (c * auxiliaryErrorSum s ≤ lowerAuxiliaryError s ∧
        lowerAuxiliaryError s ≤ auxiliaryErrorSum s) := by
  obtain ⟨η, hη0, hη1, hη⟩ := auxiliaryRelativeDifference_uniform_bound
  refine ⟨(1 - η) / 2, by linarith, by linarith, ?_⟩
  intro s hs
  have h := (div_le_iff₀ (auxiliaryErrorSum_pos s (by linarith))).mp (hη s hs)
  have ha := abs_le.mp h
  have hu := (upperAuxiliaryError_pos s (by linarith)).le
  have hl := (lowerAuxiliaryError_pos s (by linarith)).le
  dsimp [auxiliaryErrorDifference, auxiliaryErrorSum] at ha ⊢
  constructor <;> constructor <;> nlinarith [ha.1, ha.2]
end Chen.LinearSieve
end

-- AuxiliaryShiftComparison
section
namespace Chen.LinearSieve
noncomputable def auxiliaryShiftRatio (s : ℝ) : ℝ :=
  auxiliaryErrorSum (s - 1) / (s * auxiliaryErrorSum s)
theorem auxiliaryShiftRatio_pos (s : ℝ) (hs : 2 < s) :
    0 < auxiliaryShiftRatio s :=
  div_pos (auxiliaryErrorSum_pos _ (by linarith))
    (mul_pos (by linarith) (auxiliaryErrorSum_pos _ (by linarith)))
theorem normalized_shift_ratio_bounds (c s Q R H J : ℝ)
    (hc : 0 < c) (hs : 0 < s) (hQ : 0 < Q) (hR : 0 < R)
    (hH : c * Q ≤ H ∧ H ≤ Q) (hJ : c * R ≤ J ∧ J ≤ R) :
    c * (R / (s * Q)) ≤ J / (s * H) ∧
      J / (s * H) ≤ (R / (s * Q)) / c := by
  have hHp := (mul_pos hc hQ).trans_le hH.1
  have hJp := (mul_pos hc hR).trans_le hJ.1
  constructor
  · calc
      c * (R / (s * Q)) = (c * R) / (s * Q) := by ring
      _ ≤ J / (s * Q) := div_le_div_of_nonneg_right hJ.1 (mul_pos hs hQ).le
      _ ≤ J / (s * H) := div_le_div_of_nonneg_left hJp.le
        (mul_pos hs hHp) (mul_le_mul_of_nonneg_left hH.2 hs.le)
  · calc
      J / (s * H) ≤ R / (s * H) :=
        div_le_div_of_nonneg_right hJ.2 (mul_pos hs hHp).le
      _ ≤ R / (s * (c * Q)) := div_le_div_of_nonneg_left hR.le
        (mul_pos hs (mul_pos hc hQ)) (mul_le_mul_of_nonneg_left hH.1 hs.le)
      _ = (R / (s * Q)) / c := by ring
theorem auxiliaryCrossShift_ratios_comparable :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ s : ℝ, 3 ≤ s →
      (c * auxiliaryShiftRatio s ≤
          lowerAuxiliaryError (s - 1) / (s * upperAuxiliaryError s) ∧
        lowerAuxiliaryError (s - 1) / (s * upperAuxiliaryError s) ≤
          auxiliaryShiftRatio s / c) ∧
      (c * auxiliaryShiftRatio s ≤
          upperAuxiliaryError (s - 1) / (s * lowerAuxiliaryError s) ∧
        upperAuxiliaryError (s - 1) / (s * lowerAuxiliaryError s) ≤
          auxiliaryShiftRatio s / c) := by
  obtain ⟨c, hc, hc2, h⟩ := auxiliaryErrors_comparable_to_sum
  refine ⟨c, hc, hc2, ?_⟩
  intro s hs
  have hp := h s (by linarith)
  have ht := h (s - 1) (by linarith)
  constructor
  · exact normalized_shift_ratio_bounds c s _ _ _ _ hc (by linarith)
      (auxiliaryErrorSum_pos s (by linarith))
      (auxiliaryErrorSum_pos (s - 1) (by linarith)) hp.1 ht.2
  · exact normalized_shift_ratio_bounds c s _ _ _ _ hc (by linarith)
      (auxiliaryErrorSum_pos s (by linarith))
      (auxiliaryErrorSum_pos (s - 1) (by linarith)) hp.2 ht.1
theorem auxiliaryShiftRatio_lower (s : ℝ) (hs : 3 < s) :
    (1 / 3 : ℝ) ≤ auxiliaryShiftRatio s := by
  rw [auxiliaryShiftRatio, le_div_iff₀
    (mul_pos (show 0 < s by linarith) (auxiliaryErrorSum_pos s (by linarith)))]
  linarith [auxiliaryErrorSum_shift_lower s hs]
end Chen.LinearSieve
end

-- AuxiliaryBarrierPhase
section
open Set
namespace Chen.LinearSieve
noncomputable def auxiliaryBarrierPhase (a C s : ℝ) : ℝ :=
  a * s * Real.log s + C * s
noncomputable def auxiliaryBarrierSlope (a C s : ℝ) : ℝ :=
  a * (Real.log s + 1) + C
noncomputable def auxiliaryBarrierWeight (a C s : ℝ) : ℝ :=
  auxiliaryErrorSum s * Real.exp (auxiliaryBarrierPhase a C s)
theorem hasDerivAt_auxiliaryBarrierPhase (a C s : ℝ) (hs : 0 < s) :
    HasDerivAt (auxiliaryBarrierPhase a C) (auxiliaryBarrierSlope a C s) s := by
  apply ((((hasDerivAt_id s).const_mul a).mul (Real.hasDerivAt_log hs.ne')).add
    ((hasDerivAt_id s).const_mul C)).congr_deriv
  dsimp [auxiliaryBarrierSlope]
  field_simp
theorem continuousOn_auxiliaryBarrierPhase (a C : ℝ) :
    ContinuousOn (auxiliaryBarrierPhase a C) (Ioi 0) := by
  intro s hs
  exact (hasDerivAt_auxiliaryBarrierPhase a C s hs).continuousAt.continuousWithinAt
theorem monotoneOn_auxiliaryBarrierSlope (a C : ℝ) (ha : 0 ≤ a) :
    MonotoneOn (auxiliaryBarrierSlope a C) (Ioi 0) := by
  intro s hs t ht hst
  have h := Real.log_le_log hs hst
  dsimp [auxiliaryBarrierSlope]
  nlinarith
theorem auxiliaryBarrierPhase_increment_bounds (a C u t : ℝ)
    (ha : 0 ≤ a) (hu : 0 < u) (hut : u ≤ t) :
    auxiliaryBarrierSlope a C u * (t - u) ≤
        auxiliaryBarrierPhase a C t - auxiliaryBarrierPhase a C u ∧
      auxiliaryBarrierPhase a C t - auxiliaryBarrierPhase a C u ≤
        auxiliaryBarrierSlope a C t * (t - u) := by
  rcases eq_or_lt_of_le hut with h | h
  · subst t
    simp
  obtain ⟨v, hv, hd⟩ := exists_hasDerivAt_eq_slope
    (auxiliaryBarrierPhase a C) (auxiliaryBarrierSlope a C) h
    ((continuousOn_auxiliaryBarrierPhase a C).mono
      (by intro x hx; change 0 < x; linarith [hx.1]))
    (fun x hx => hasDerivAt_auxiliaryBarrierPhase a C x (by linarith [hx.1]))
  have hlo := monotoneOn_auxiliaryBarrierSlope a C ha hu
    (show v ∈ Ioi 0 by change 0 < v; linarith [hv.1]) hv.1.le
  have hhi := monotoneOn_auxiliaryBarrierSlope a C ha
    (show v ∈ Ioi 0 by change 0 < v; linarith [hv.1])
    (show t ∈ Ioi 0 by change 0 < t; linarith) hv.2.le
  rw [hd] at hlo hhi
  exact ⟨(le_div_iff₀ (sub_pos.mpr h)).mp hlo,
    (div_le_iff₀ (sub_pos.mpr h)).mp hhi⟩
theorem hasDerivAt_auxiliaryBarrierWeight (a C s : ℝ) (hs : 3 < s) :
    HasDerivAt (auxiliaryBarrierWeight a C)
      (auxiliaryBarrierWeight a C s *
        (auxiliaryBarrierSlope a C s - 2 / s - auxiliaryShiftRatio s)) s := by
  apply ((hasDerivAt_auxiliaryErrorSum s hs).mul
    ((hasDerivAt_auxiliaryBarrierPhase a C s (by linarith)).exp)).congr_deriv
  dsimp [auxiliaryBarrierWeight, auxiliaryShiftRatio]
  have hQ := (auxiliaryErrorSum_pos s (by linarith)).ne'
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring
theorem auxiliaryBarrierWeight_pos (a C s : ℝ) (hs : 1 < s) :
    0 < auxiliaryBarrierWeight a C s :=
  mul_pos (auxiliaryErrorSum_pos s hs) (Real.exp_pos _)
theorem auxiliaryBarrierWeight_stationary_iff (a C s : ℝ) (hs : 3 < s) :
    deriv (auxiliaryBarrierWeight a C) s = 0 ↔
      auxiliaryShiftRatio s = auxiliaryBarrierSlope a C s - 2 / s := by
  rw [(hasDerivAt_auxiliaryBarrierWeight a C s hs).deriv,
    mul_eq_zero, or_iff_right (auxiliaryBarrierWeight_pos a C s (by linarith)).ne']
  constructor <;> intro h <;> linarith
end Chen.LinearSieve
end

-- AuxiliaryBarrierKernel
section
namespace Chen.LinearSieve
theorem log_unit_difference_le (s : ℝ) (hs : 2 ≤ s) :
    Real.log s - Real.log (s - 1) ≤ 2 / s := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < s - 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hs0 ht0)
  rw [Real.log_div hs0.ne' ht0.ne'] at h
  have he : s / (s - 1) - 1 = 1 / (s - 1) := by field_simp; ring
  rw [he] at h
  exact h.trans ((div_le_div_iff₀ ht0 hs0).mpr (by linarith))
theorem auxiliaryAdjoint_unit_upper (s u : ℝ)
    (hs : 4 ≤ s) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    auxiliaryAdjoint (s + u) ≤ auxiliaryAdjoint s * Real.exp (4 * u / s) := by
  have hs0 : 0 < s := by linarith
  have hq : 0 < auxiliaryAdjoint s := auxiliaryAdjoint_pos s (by linarith)
  have hqlo : s ^ 2 ≤ 2 * auxiliaryAdjoint s := by
    dsimp [auxiliaryAdjoint]
    nlinarith
  have hd : auxiliaryAdjoint (s + u) ≤ auxiliaryAdjoint s + 2 * s * u := by
    dsimp [auxiliaryAdjoint]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hu1)]
  have hm : 2 * s * u ≤ auxiliaryAdjoint s * (4 * u / s) := by
    rw [← mul_div_assoc, le_div_iff₀ hs0]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hqlo)]
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4 * u / s)) hq.le
  nlinarith
theorem auxiliaryBarrierPhase_unit_lower (a C s u : ℝ)
    (ha : 0 ≤ a) (hs : 4 ≤ s) (hu : 0 ≤ u) :
    (auxiliaryBarrierSlope a C s - 2 * a / s) * u ≤
      auxiliaryBarrierPhase a C (s - 1 + u) - auxiliaryBarrierPhase a C (s - 1) := by
  have hi := (auxiliaryBarrierPhase_increment_bounds a C (s - 1) (s - 1 + u)
    ha (by linarith) (by linarith)).1
  simp only [add_sub_cancel_left] at hi
  have hlog := mul_le_mul_of_nonneg_left (log_unit_difference_le s (by linarith)) ha
  have he : a * (2 / s) = 2 * a / s := by ring
  rw [he] at hlog
  have hsl : auxiliaryBarrierSlope a C s - 2 * a / s ≤ auxiliaryBarrierSlope a C (s - 1) := by
    dsimp [auxiliaryBarrierSlope]
    nlinarith
  exact (mul_le_mul_of_nonneg_right hsl hu).trans hi
theorem auxiliaryBarrier_kernel_upper (a C s u : ℝ)
    (ha : 0 ≤ a) (hs : 4 ≤ s) (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    auxiliaryAdjoint (s + u) *
        Real.exp (auxiliaryBarrierPhase a C (s - 1) - auxiliaryBarrierPhase a C (s - 1 + u)) ≤
      auxiliaryAdjoint s *
        Real.exp (-(auxiliaryBarrierSlope a C s - (2 * a + 4) / s) * u) := by
  have hq := auxiliaryAdjoint_unit_upper s u hs hu hu1
  have hp := auxiliaryBarrierPhase_unit_lower a C s u ha hs hu
  have he := Real.exp_le_exp.mpr (show
      auxiliaryBarrierPhase a C (s - 1) - auxiliaryBarrierPhase a C (s - 1 + u) ≤
        -(auxiliaryBarrierSlope a C s - 2 * a / s) * u by linarith)
  have hm := _root_.mul_le_mul hq he (Real.exp_pos _).le
    (mul_nonneg (auxiliaryAdjoint_pos s (by linarith)).le (Real.exp_pos _).le)
  calc
    _ ≤ (auxiliaryAdjoint s * Real.exp (4 * u / s)) *
        Real.exp (-(auxiliaryBarrierSlope a C s - 2 * a / s) * u) := hm
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
end Chen.LinearSieve
end

-- AuxiliaryBarrierIntegral
section
open Set MeasureTheory
namespace Chen.LinearSieve
noncomputable def auxiliaryBarrierIntegral (a C s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, auxiliaryAdjoint (s + u) *
    Real.exp (auxiliaryBarrierPhase a C (s - 1) - auxiliaryBarrierPhase a C (s - 1 + u))
theorem continuousOn_auxiliaryBarrierKernel (a C s : ℝ) (hs : 4 ≤ s) :
    ContinuousOn (fun u => auxiliaryAdjoint (s + u) *
      Real.exp (auxiliaryBarrierPhase a C (s - 1) - auxiliaryBarrierPhase a C (s - 1 + u)))
        (Icc (0 : ℝ) 1) := by
  apply ContinuousOn.mul (by unfold auxiliaryAdjoint; fun_prop)
  apply Real.continuous_exp.comp_continuousOn
  apply ContinuousOn.sub continuousOn_const
  exact (continuousOn_auxiliaryBarrierPhase a C).comp
    (continuousOn_const.add continuousOn_id)
    (by intro u hu; change 0 < s - 1 + u; linarith [hu.1])
theorem integral_exp_neg_mul_unit (v : ℝ) (hv : v ≠ 0) :
    (∫ u in (0 : ℝ)..1, Real.exp (-v * u)) = (1 - Real.exp (-v)) / v := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hv), integral_exp]
  simp only [mul_one, mul_zero, Real.exp_zero, smul_eq_mul]
  field_simp
  ring
theorem auxiliaryBarrierIntegral_upper (a C s : ℝ)
    (ha : 0 ≤ a) (hs : 4 ≤ s)
    (hv : auxiliaryBarrierSlope a C s - (2 * a + 4) / s ≠ 0) :
    auxiliaryBarrierIntegral a C s ≤ auxiliaryAdjoint s *
      ((1 - Real.exp (-(auxiliaryBarrierSlope a C s - (2 * a + 4) / s))) /
        (auxiliaryBarrierSlope a C s - (2 * a + 4) / s)) := by
  have hc : Continuous (fun u : ℝ => auxiliaryAdjoint s *
      Real.exp (-(auxiliaryBarrierSlope a C s - (2 * a + 4) / s) * u)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((continuousOn_auxiliaryBarrierKernel a C s hs).intervalIntegrable_of_Icc (by norm_num))
    (hc.intervalIntegrable _ _)
    (fun u hu => auxiliaryBarrier_kernel_upper a C s u ha hs hu.1 hu.2)
  rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_unit _ hv] at hi
  exact hi
theorem auxiliaryErrorSum_le_barrier_of_weight_le (a C u t : ℝ)
    (h : auxiliaryBarrierWeight a C t ≤ auxiliaryBarrierWeight a C u) :
    auxiliaryErrorSum t ≤ auxiliaryErrorSum u *
      Real.exp (auxiliaryBarrierPhase a C u - auxiliaryBarrierPhase a C t) := by
  rw [auxiliaryBarrierWeight, auxiliaryBarrierWeight,
    ← le_div_iff₀ (Real.exp_pos (auxiliaryBarrierPhase a C t))] at h
  simpa only [Real.exp_sub, mul_div_assoc] using h
theorem auxiliaryBarrier_pairing_bound_of_antitone (a C s : ℝ) (hs : 4 ≤ s)
    (hanti : AntitoneOn (auxiliaryBarrierWeight a C) (Icc (s - 1) s)) :
    s * auxiliaryAdjoint s * auxiliaryErrorSum s ≤
      auxiliaryErrorSum (s - 1) * auxiliaryBarrierIntegral a C s := by
  have hQ := continuousOn_auxiliaryErrorSum.comp
    (continuousOn_const.add continuousOn_id)
    (show MapsTo (fun u => s - 1 + u) (Icc (0 : ℝ) 1) (Ioi 1) from by
      intro u hu; change 1 < s - 1 + u; linarith [hu.1])
  have hq : Continuous (fun u : ℝ => auxiliaryAdjoint (s + u)) := by
    unfold auxiliaryAdjoint
    fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    ((hq.continuousOn.mul hQ).intervalIntegrable_of_Icc (by norm_num))
    (((continuousOn_auxiliaryBarrierKernel a C s hs).const_mul
      (auxiliaryErrorSum (s - 1))).intervalIntegrable_of_Icc (by norm_num))
    (show ∀ u ∈ Icc (0 : ℝ) 1,
      auxiliaryAdjoint (s + u) * auxiliaryErrorSum (s - 1 + u) ≤
        auxiliaryErrorSum (s - 1) * (auxiliaryAdjoint (s + u) *
          Real.exp (auxiliaryBarrierPhase a C (s - 1) - auxiliaryBarrierPhase a C (s - 1 + u))) from by
      intro u hu
      have hw := hanti (show s - 1 ∈ Icc (s - 1) s by constructor <;> linarith)
        (show s - 1 + u ∈ Icc (s - 1) s by constructor <;> linarith [hu.1, hu.2])
        (by linarith [hu.1])
      have he := mul_le_mul_of_nonneg_left
        (auxiliaryErrorSum_le_barrier_of_weight_le a C (s - 1) (s - 1 + u) hw)
        (auxiliaryAdjoint_pos (s + u) (by linarith [hu.1])).le
      convert! he using 1
      ring)
  simp only [Pi.mul_apply, Function.comp_def, Pi.add_apply, id_eq] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have ht := intervalIntegral.integral_comp_add_left
    (fun t => auxiliaryAdjoint (t + 1) * auxiliaryErrorSum t)
    (a := 0) (b := 1) (s - 1)
  simp only [add_zero, sub_add_cancel] at ht
  have he : (fun u => auxiliaryAdjoint (s - 1 + u + 1) * auxiliaryErrorSum (s - 1 + u)) =
      (fun u => auxiliaryAdjoint (s + u) * auxiliaryErrorSum (s - 1 + u)) := by
    funext u
    congr 2
    ring
  rw [he, ← auxiliaryErrorSum_pairing_zero s (by linarith)] at ht
  rw [ht] at hi
  exact hi
theorem auxiliaryBarrier_stationary_constraint (a C s : ℝ)
    (ha : 0 ≤ a) (hs : 4 ≤ s)
    (hv : auxiliaryBarrierSlope a C s - (2 * a + 4) / s ≠ 0)
    (hanti : AntitoneOn (auxiliaryBarrierWeight a C) (Icc (s - 1) s))
    (hstat : deriv (auxiliaryBarrierWeight a C) s = 0) :
    1 ≤ (auxiliaryBarrierSlope a C s - 2 / s) *
      ((1 - Real.exp (-(auxiliaryBarrierSlope a C s - (2 * a + 4) / s))) /
        (auxiliaryBarrierSlope a C s - (2 * a + 4) / s)) := by
  have h := auxiliaryBarrier_pairing_bound_of_antitone a C s hs hanti
  have hb := mul_le_mul_of_nonneg_left (auxiliaryBarrierIntegral_upper a C s ha hs hv)
    (auxiliaryErrorSum_pos (s - 1) (by linarith)).le
  have hr := (auxiliaryBarrierWeight_stationary_iff a C s (by linarith)).mp hstat
  have he : auxiliaryErrorSum (s - 1) =
      (auxiliaryBarrierSlope a C s - 2 / s) * (s * auxiliaryErrorSum s) := by
    exact (div_eq_iff (mul_pos (show 0 < s by linarith)
      (auxiliaryErrorSum_pos s (by linarith))).ne').mp hr
  have hp := mul_pos (mul_pos (show 0 < s by linarith)
    (auxiliaryAdjoint_pos s (by linarith))) (auxiliaryErrorSum_pos s (by linarith))
  rw [he] at h hb
  nlinarith
end Chen.LinearSieve
end

-- AuxiliaryBarrierCritical
section
namespace Chen.LinearSieve
theorem auxiliaryBarrier_stationary_factor_lt_one (ℓ s : ℝ)
    (hs : 0 < s) (hlog : 20 ≤ Real.log s)
    (hℓ : ℓ ≤ (Real.log s + 1) / 2) (hr : (1 / 3 : ℝ) ≤ ℓ - 2 / s) :
    0 < ℓ - 5 / s ∧
      (ℓ - 2 / s) * ((1 - Real.exp (-(ℓ - 5 / s))) / (ℓ - 5 / s)) < 1 := by
  have hsb : 21 ≤ s := by linarith [Real.log_le_sub_one_of_pos hs]
  have hinv : 3 / s < (1 / 3 : ℝ) := (div_lt_iff₀ hs).mpr (by linarith)
  have heq : 5 / s = 2 / s + 3 / s := by ring
  have hv : 0 < ℓ - 5 / s := by linarith
  refine ⟨hv, ?_⟩
  have hE : Real.exp (-(Real.log s + 1) / 2) ≤ Real.exp (-(ℓ - 5 / s)) := by
    apply Real.exp_le_exp.mpr
    have := div_pos (by norm_num : (0 : ℝ) < 5) hs
    linarith
  have hbase : 9 < s * Real.exp (-(Real.log s + 1) / 2) := by
    have he : s * Real.exp (-(Real.log s + 1) / 2) =
        Real.exp ((Real.log s - 1) / 2) := by
      conv_lhs => arg 1; rw [← Real.exp_log hs]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    have h := Real.add_one_le_exp ((Real.log s - 1) / 2)
    linarith
  have hlarge := hbase.trans_le (mul_le_mul_of_nonneg_left hE hs.le)
  have hm := mul_le_mul_of_nonneg_right hr
    (mul_nonneg hs.le (Real.exp_pos (-(ℓ - 5 / s))).le)
  have hsmall : 3 / s < (ℓ - 2 / s) * Real.exp (-(ℓ - 5 / s)) := by
    apply (div_lt_iff₀ hs).mpr
    nlinarith
  rw [← mul_div_assoc, div_lt_iff₀ hv, one_mul]
  nlinarith [heq]
theorem lowerAuxiliaryBarrier_no_stationary (C s : ℝ)
    (hC : 0 ≤ C) (hs : 4 ≤ s) (hlog : 20 ≤ Real.log s)
    (hanti : AntitoneOn (auxiliaryBarrierWeight (1 / 2) (-C)) (Set.Icc (s - 1) s)) :
    deriv (auxiliaryBarrierWeight (1 / 2) (-C)) s ≠ 0 := by
  intro hstat
  have hr := (auxiliaryBarrierWeight_stationary_iff (1 / 2) (-C) s (by linarith)).mp hstat
  have hlo := auxiliaryShiftRatio_lower s (by linarith)
  rw [hr] at hlo
  have hℓ : auxiliaryBarrierSlope (1 / 2) (-C) s ≤ (Real.log s + 1) / 2 := by
    dsimp [auxiliaryBarrierSlope]
    linarith
  obtain ⟨hv, hlt⟩ := auxiliaryBarrier_stationary_factor_lt_one
    (auxiliaryBarrierSlope (1 / 2) (-C) s) s (by linarith) hlog hℓ hlo
  have he : (2 * (1 / 2 : ℝ) + 4) = 5 := by norm_num
  have h := auxiliaryBarrier_stationary_constraint (1 / 2) (-C) s
    (by norm_num) hs (by simpa only [he] using hv.ne') hanti hstat
  rw [he] at h
  linarith
end Chen.LinearSieve
end

-- AuxiliaryBarrierKernelLower
section
namespace Chen.LinearSieve
theorem auxiliaryAdjoint_half_lower (s u : ℝ)
    (hs : 4 ≤ s) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    auxiliaryAdjoint s * Real.exp (u / s) ≤ auxiliaryAdjoint (s + u) := by
  have hs0 : 0 < s := by linarith
  have hp := auxiliaryAdjoint_pos s (by linarith)
  have hpu := auxiliaryAdjoint_pos (s + u) (by linarith)
  have hupper : auxiliaryAdjoint (s + u) ≤ s ^ 2 := by
    dsimp [auxiliaryAdjoint]
    nlinarith [mul_nonneg hs0.le (show 0 ≤ 1 - 2 * u by linarith),
      mul_nonneg hu (sub_nonneg.mpr hu1)]
  have hlower : s * u ≤ auxiliaryAdjoint (s + u) - auxiliaryAdjoint s := by
    dsimp [auxiliaryAdjoint]
    nlinarith [mul_nonneg hu (show 0 ≤ s - 2 by linarith)]
  have hfrac : u / s ≤ (auxiliaryAdjoint (s + u) - auxiliaryAdjoint s) /
      auxiliaryAdjoint (s + u) := by
    apply (div_le_div_iff₀ hs0 hpu).mpr
    nlinarith [mul_le_mul_of_nonneg_left hupper hu,
      mul_le_mul_of_nonneg_left hlower hs0.le]
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hpu hp)
  have he : 1 - (auxiliaryAdjoint (s + u) / auxiliaryAdjoint s)⁻¹ =
      (auxiliaryAdjoint (s + u) - auxiliaryAdjoint s) / auxiliaryAdjoint (s + u) := by
    field_simp
  rw [he] at hlog
  have hexp := Real.exp_le_exp.mpr (hfrac.trans hlog)
  rw [Real.exp_log (div_pos hpu hp)] at hexp
  have h := (le_div_iff₀ hp).mp hexp
  simpa only [mul_comm] using h
theorem auxiliaryBarrierPhase_half_upper (a C s u : ℝ)
    (ha : 0 ≤ a) (hs : 4 ≤ s) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    auxiliaryBarrierPhase a C (s - 1 + u) - auxiliaryBarrierPhase a C (s - 1) ≤
      (auxiliaryBarrierSlope a C s - a / (2 * s)) * u := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < s - 1 + u := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht0 hs0)
  rw [Real.log_div ht0.ne' hs0.ne'] at hlog
  have he : (s - 1 + u) / s - 1 = (u - 1) / s := by field_simp; ring
  rw [he] at hlog
  have hfrac := div_le_div_of_nonneg_right (show u - 1 ≤ -(1 / 2 : ℝ) by linarith) hs0.le
  have h := mul_le_mul_of_nonneg_left (hlog.trans hfrac) ha
  have hsl : auxiliaryBarrierSlope a C (s - 1 + u) ≤
      auxiliaryBarrierSlope a C s - a / (2 * s) := by
    have heq : a * (-(1 / 2 : ℝ) / s) = -a / (2 * s) := by ring
    rw [heq] at h
    rw [neg_div] at h
    dsimp [auxiliaryBarrierSlope]
    nlinarith
  have hi := (auxiliaryBarrierPhase_increment_bounds a C (s - 1) (s - 1 + u)
    ha (by linarith) (by linarith)).2
  simp only [add_sub_cancel_left] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hsl hu)
theorem auxiliaryBarrier_kernel_lower (a C s u : ℝ)
    (ha : 0 ≤ a) (hs : 4 ≤ s) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    auxiliaryAdjoint s *
        Real.exp (-(auxiliaryBarrierSlope a C s - (1 + a / 2) / s) * u) ≤
      auxiliaryAdjoint (s + u) *
        Real.exp (auxiliaryBarrierPhase a C (s - 1) - auxiliaryBarrierPhase a C (s - 1 + u)) := by
  have hq := auxiliaryAdjoint_half_lower s u hs hu hu1
  have hp := auxiliaryBarrierPhase_half_upper a C s u ha hs hu hu1
  have he := Real.exp_le_exp.mpr (show
      -(auxiliaryBarrierSlope a C s - a / (2 * s)) * u ≤
        auxiliaryBarrierPhase a C (s - 1) - auxiliaryBarrierPhase a C (s - 1 + u) by linarith)
  have hm := _root_.mul_le_mul hq he (Real.exp_pos _).le
    (auxiliaryAdjoint_pos (s + u) (by linarith)).le
  calc
    _ = (auxiliaryAdjoint s * Real.exp (u / s)) *
        Real.exp (-(auxiliaryBarrierSlope a C s - a / (2 * s)) * u) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := hm
end Chen.LinearSieve
end

-- AuxiliaryBarrierIntegralLower
section
open Set MeasureTheory
namespace Chen.LinearSieve
theorem integral_exp_neg_mul_half (v : ℝ) (hv : v ≠ 0) :
    (∫ u in (0 : ℝ)..(1 / 2), Real.exp (-v * u)) = (1 - Real.exp (-v / 2)) / v := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hv), integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul, mul_one_div]
  field_simp
  ring
theorem auxiliaryBarrierIntegral_lower (a C s : ℝ)
    (ha : 0 ≤ a) (hs : 4 ≤ s)
    (hv : auxiliaryBarrierSlope a C s - (1 + a / 2) / s ≠ 0) :
    auxiliaryAdjoint s *
      ((1 - Real.exp (-(auxiliaryBarrierSlope a C s - (1 + a / 2) / s) / 2)) /
        (auxiliaryBarrierSlope a C s - (1 + a / 2) / s)) ≤
      auxiliaryBarrierIntegral a C s := by
  have hc := continuousOn_auxiliaryBarrierKernel a C s hs
  have hh := hc.mono (show Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 from
    fun u hu => ⟨hu.1, by linarith [hu.2]⟩)
  have he : Continuous (fun u : ℝ => auxiliaryAdjoint s *
      Real.exp (-(auxiliaryBarrierSlope a C s - (1 + a / 2) / s) * u)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (he.intervalIntegrable _ _) (hh.intervalIntegrable_of_Icc (by norm_num))
    (fun u hu => auxiliaryBarrier_kernel_lower a C s u ha hs hu.1 hu.2)
  rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul_half _ hv] at hi
  apply hi.trans
  apply intervalIntegral.integral_mono_interval le_rfl (by norm_num) (by norm_num)
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      mul_nonneg (auxiliaryAdjoint_pos (s + u) (by linarith [hu.1])).le (Real.exp_pos _).le
  · exact hc.intervalIntegrable_of_Icc (by norm_num)
theorem barrier_le_auxiliaryErrorSum_of_weight_le (a C u t : ℝ)
    (h : auxiliaryBarrierWeight a C u ≤ auxiliaryBarrierWeight a C t) :
    auxiliaryErrorSum u * Real.exp (auxiliaryBarrierPhase a C u - auxiliaryBarrierPhase a C t) ≤
      auxiliaryErrorSum t := by
  rw [auxiliaryBarrierWeight, auxiliaryBarrierWeight,
    ← div_le_iff₀ (Real.exp_pos (auxiliaryBarrierPhase a C t))] at h
  simpa only [Real.exp_sub, mul_div_assoc] using h
theorem auxiliaryBarrier_pairing_bound_of_monotone (a C s : ℝ) (hs : 4 ≤ s)
    (hmono : MonotoneOn (auxiliaryBarrierWeight a C) (Icc (s - 1) s)) :
    auxiliaryErrorSum (s - 1) * auxiliaryBarrierIntegral a C s ≤
      s * auxiliaryAdjoint s * auxiliaryErrorSum s := by
  have hQ := continuousOn_auxiliaryErrorSum.comp
    (continuousOn_const.add continuousOn_id)
    (show MapsTo (fun u => s - 1 + u) (Icc (0 : ℝ) 1) (Ioi 1) from by
      intro u hu; change 1 < s - 1 + u; linarith [hu.1])
  have hq : Continuous (fun u : ℝ => auxiliaryAdjoint (s + u)) := by
    unfold auxiliaryAdjoint
    fun_prop
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    (((continuousOn_auxiliaryBarrierKernel a C s hs).const_mul
      (auxiliaryErrorSum (s - 1))).intervalIntegrable_of_Icc (by norm_num))
    ((hq.continuousOn.mul hQ).intervalIntegrable_of_Icc (by norm_num))
    (show ∀ u ∈ Icc (0 : ℝ) 1,
      auxiliaryErrorSum (s - 1) * (auxiliaryAdjoint (s + u) *
          Real.exp (auxiliaryBarrierPhase a C (s - 1) - auxiliaryBarrierPhase a C (s - 1 + u))) ≤
        auxiliaryAdjoint (s + u) * auxiliaryErrorSum (s - 1 + u) from by
      intro u hu
      have hw := hmono (show s - 1 ∈ Icc (s - 1) s by constructor <;> linarith)
        (show s - 1 + u ∈ Icc (s - 1) s by constructor <;> linarith [hu.1, hu.2])
        (by linarith [hu.1])
      have he := mul_le_mul_of_nonneg_left
        (barrier_le_auxiliaryErrorSum_of_weight_le a C (s - 1) (s - 1 + u) hw)
        (auxiliaryAdjoint_pos (s + u) (by linarith [hu.1])).le
      convert! he using 1
      ring)
  simp only [Pi.mul_apply, Function.comp_def, Pi.add_apply, id_eq] at hi
  rw [intervalIntegral.integral_const_mul] at hi
  have ht := intervalIntegral.integral_comp_add_left
    (fun t => auxiliaryAdjoint (t + 1) * auxiliaryErrorSum t)
    (a := 0) (b := 1) (s - 1)
  simp only [add_zero, sub_add_cancel] at ht
  have he : (fun u => auxiliaryAdjoint (s - 1 + u + 1) * auxiliaryErrorSum (s - 1 + u)) =
      (fun u => auxiliaryAdjoint (s + u) * auxiliaryErrorSum (s - 1 + u)) := by
    funext u
    congr 2
    ring
  rw [he, ← auxiliaryErrorSum_pairing_zero s (by linarith)] at ht
  rw [ht] at hi
  exact hi
theorem auxiliaryBarrier_stationary_upper_constraint (a C s : ℝ)
    (ha : 0 ≤ a) (hs : 4 ≤ s)
    (hv : auxiliaryBarrierSlope a C s - (1 + a / 2) / s ≠ 0)
    (hmono : MonotoneOn (auxiliaryBarrierWeight a C) (Icc (s - 1) s))
    (hstat : deriv (auxiliaryBarrierWeight a C) s = 0) :
    (auxiliaryBarrierSlope a C s - 2 / s) *
      ((1 - Real.exp (-(auxiliaryBarrierSlope a C s - (1 + a / 2) / s) / 2)) /
        (auxiliaryBarrierSlope a C s - (1 + a / 2) / s)) ≤ 1 := by
  have h := auxiliaryBarrier_pairing_bound_of_monotone a C s hs hmono
  have hb := mul_le_mul_of_nonneg_left (auxiliaryBarrierIntegral_lower a C s ha hs hv)
    (auxiliaryErrorSum_pos (s - 1) (by linarith)).le
  have hr := (auxiliaryBarrierWeight_stationary_iff a C s (by linarith)).mp hstat
  have he : auxiliaryErrorSum (s - 1) =
      (auxiliaryBarrierSlope a C s - 2 / s) * (s * auxiliaryErrorSum s) := by
    exact (div_eq_iff (mul_pos (show 0 < s by linarith)
      (auxiliaryErrorSum_pos s (by linarith))).ne').mp hr
  have hp := mul_pos (mul_pos (show 0 < s by linarith)
    (auxiliaryAdjoint_pos s (by linarith))) (auxiliaryErrorSum_pos s (by linarith))
  rw [he] at h hb
  nlinarith
end Chen.LinearSieve
end

-- AuxiliaryBarrierUpperCritical
section
namespace Chen.LinearSieve
theorem mul_exp_neg_half_le (v : ℝ) :
    v * Real.exp (-v / 2) ≤ 4 * Real.exp (-v / 4) := by
  have h := Real.add_one_le_exp (v / 4)
  have hm := mul_le_mul_of_nonneg_right
    (show v ≤ 4 * Real.exp (v / 4) by linarith) (Real.exp_pos (-v / 2)).le
  calc
    _ ≤ 4 * Real.exp (v / 4) * Real.exp (-v / 2) := hm
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 1
      congr 1
      ring
theorem exp_neg_quarter_le_inv_sq (s v : ℝ) (hs : 0 < s)
    (hv : 8 * Real.log s ≤ v) : Real.exp (-v / 4) ≤ 1 / s ^ 2 := by
  have h := Real.exp_le_exp.mpr (show -v / 4 ≤ -2 * Real.log s by linarith)
  have he : Real.exp (-2 * Real.log s) = 1 / s ^ 2 := by
    rw [show -2 * Real.log s = -Real.log (s ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_neg, Real.exp_log (sq_pos_of_pos hs), one_div]
  exact he ▸ h
theorem auxiliaryBarrier_upper_factor_gt_one (ℓ s : ℝ)
    (hs : 4 ≤ s) (hℓ : 8 * (Real.log s + 1) ≤ ℓ) :
    0 < ℓ - 5 / s ∧
      1 < (ℓ - 2 / s) * ((1 - Real.exp (-(ℓ - 5 / s) / 2)) / (ℓ - 5 / s)) := by
  have hs0 : 0 < s := by linarith
  have hlog := Real.log_pos (show 1 < s by linarith)
  have hfrac : 5 / s ≤ 5 / 4 := (div_le_div_iff₀ hs0 (by norm_num)).mpr (by linarith)
  have hvlo : 8 * Real.log s ≤ ℓ - 5 / s := by linarith
  have hv : 0 < ℓ - 5 / s := by linarith
  refine ⟨hv, ?_⟩
  have he := exp_neg_quarter_le_inv_sq s (ℓ - 5 / s) hs0 hvlo
  have hfirst := (mul_exp_neg_half_le (ℓ - 5 / s)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 4))
  have hexp := (Real.exp_le_exp.mpr (show -(ℓ - 5 / s) / 2 ≤ -(ℓ - 5 / s) / 4 by linarith)).trans he
  have hthree : 3 / s ≤ (3 : ℝ) := (div_le_iff₀ hs0).mpr (by linarith)
  have hsecond := _root_.mul_le_mul hthree hexp (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 3)
  have heq : 5 / s = 2 / s + 3 / s := by ring
  have hsum : (ℓ - 2 / s) * Real.exp (-(ℓ - 5 / s) / 2) ≤ 7 / s ^ 2 := by
    calc
      _ = (ℓ - 5 / s) * Real.exp (-(ℓ - 5 / s) / 2) +
          (3 / s) * Real.exp (-(ℓ - 5 / s) / 2) := by rw [heq]; ring
      _ ≤ 4 * (1 / s ^ 2) + 3 * (1 / s ^ 2) := _root_.add_le_add hfirst hsecond
      _ = _ := by ring
  have hsmall : 7 / s ^ 2 < 3 / s := by
    apply (div_lt_div_iff₀ (sq_pos_of_pos hs0) hs0).mpr
    nlinarith
  have hstrict := hsum.trans_lt hsmall
  rw [← mul_div_assoc, lt_div_iff₀ hv, one_mul]
  nlinarith [heq]
theorem upperAuxiliaryBarrier_no_stationary (C s : ℝ)
    (hC : 0 ≤ C) (hs : 4 ≤ s)
    (hmono : MonotoneOn (auxiliaryBarrierWeight 8 C) (Set.Icc (s - 1) s)) :
    deriv (auxiliaryBarrierWeight 8 C) s ≠ 0 := by
  intro hstat
  have hℓ : 8 * (Real.log s + 1) ≤ auxiliaryBarrierSlope 8 C s := by
    dsimp [auxiliaryBarrierSlope]
    linarith
  obtain ⟨hv, hgt⟩ := auxiliaryBarrier_upper_factor_gt_one (auxiliaryBarrierSlope 8 C s) s hs hℓ
  have he : (1 + (8 : ℝ) / 2) = 5 := by norm_num
  have h := auxiliaryBarrier_stationary_upper_constraint 8 C s
    (by norm_num) hs (by simpa only [he] using hv.ne') hmono hstat
  rw [he] at h
  linarith
end Chen.LinearSieve
end

-- AuxiliaryLowerBound
section
open Set
namespace Chen.LinearSieve
noncomputable def auxiliaryLowerConstant : ℝ :=
  min (upperAuxiliaryError 3) (lowerAuxiliaryError 3)
theorem auxiliaryLowerConstant_pos : 0 < auxiliaryLowerConstant :=
  lt_min (upperAuxiliaryError_pos 3 (by norm_num)) (lowerAuxiliaryError_pos 3 (by norm_num))
theorem auxiliaryLowerConstant_le_initial (s : ℝ) (hs : 2 < s) (hs3 : s ≤ 3) :
    auxiliaryLowerConstant ≤ upperAuxiliaryError s ∧
      auxiliaryLowerConstant ≤ lowerAuxiliaryError s := by
  constructor
  · exact (min_le_left _ _).trans
      (antitoneOn_upperAuxiliaryError (by change 1 < s; linarith) (by norm_num) hs3)
  · exact (min_le_right _ _).trans
      (antitoneOn_lowerAuxiliaryError (by change 0 < s; linarith) (by norm_num) hs3)
theorem auxiliaryError_lower_bound_induction (S ε : ℝ) (hS : 3 ≤ S)
    (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    ∀ s, 2 < s → s ≤ S → s ≤ 3 + (n : ℝ) * (1 - ε) →
      auxiliaryLowerConstant * (ε / S) ^ n ≤ upperAuxiliaryError s ∧
        auxiliaryLowerConstant * (ε / S) ^ n ≤ lowerAuxiliaryError s := by
  have hS0 : 0 < S := by linarith
  have hq0 : 0 ≤ ε / S := (div_pos hε0 hS0).le
  have hq1 : ε / S ≤ 1 := (div_le_one hS0).2 (by linarith)
  induction n with
  | zero =>
    intro s hs hsS hsn
    simpa using auxiliaryLowerConstant_le_initial s hs (by simpa using hsn)
  | succ n ih =>
    intro s hs hsS hsn
    have hpow : (ε / S) ^ (n + 1) ≤ (ε / S) ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hq0 n) hq1
    by_cases hs3 : s ≤ 3
    · have hi := ih s hs hsS (by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith)
      have hm := mul_le_mul_of_nonneg_left hpow auxiliaryLowerConstant_pos.le
      exact ⟨hm.trans hi.1, hm.trans hi.2⟩
    · have hs3' : 3 < s := lt_of_not_ge hs3
      have hu2 : 2 < s + ε - 1 := by linarith
      have huS : s + ε - 1 ≤ S := by linarith
      have hun : s + ε - 1 ≤ 3 + (n : ℝ) * (1 - ε) := by
        push_cast at hsn
        nlinarith
      have hi := ih (s + ε - 1) hu2 huS hun
      have hq : ε / S ≤ ε / s :=
        div_le_div_of_nonneg_left hε0.le (by linarith) hsS
      have hscale : ∀ H : ℝ, auxiliaryLowerConstant * (ε / S) ^ n ≤ H →
          auxiliaryLowerConstant * (ε / S) ^ (n + 1) ≤ (ε / s) * H := by
        intro H hH
        calc
          auxiliaryLowerConstant * (ε / S) ^ (n + 1) =
              (ε / S) * (auxiliaryLowerConstant * (ε / S) ^ n) := by rw [pow_succ]; ring
          _ ≤ (ε / S) * H := mul_le_mul_of_nonneg_left hH hq0
          _ ≤ (ε / s) * H := mul_le_mul_of_nonneg_right hq
            ((mul_nonneg auxiliaryLowerConstant_pos.le (pow_nonneg hq0 n)).trans hH)
      exact ⟨(hscale _ hi.2).trans (upperAuxiliaryError_lower_step s ε hs3'.le hε0.le),
        (hscale _ hi.1).trans (lowerAuxiliaryError_lower_step s ε hs hε0.le)⟩
theorem auxiliaryError_lower_bound (s ε : ℝ) (hs : 3 ≤ s)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    auxiliaryLowerConstant * (ε / s) ^ ⌈s / (1 - ε)⌉₊ ≤ upperAuxiliaryError s ∧
      auxiliaryLowerConstant * (ε / s) ^ ⌈s / (1 - ε)⌉₊ ≤ lowerAuxiliaryError s := by
  have hh : 0 < 1 - ε := by linarith
  have hn := Nat.le_ceil (s / (1 - ε))
  have hsn : s ≤ 3 + (⌈s / (1 - ε)⌉₊ : ℝ) * (1 - ε) := by
    have hm := (div_le_iff₀ hh).mp hn
    linarith
  exact auxiliaryError_lower_bound_induction s ε hs hε0 hε1 _ s (by linarith) le_rfl hsn
end Chen.LinearSieve
end

-- AuxiliaryExponentialLowerBound
section
namespace Chen.LinearSieve
theorem auxiliaryError_exponential_lower_bound (s ε : ℝ) (hs : 3 ≤ s)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    auxiliaryLowerConstant * Real.exp (-(s / (1 - ε) + 1) * Real.log (s / ε)) ≤
        upperAuxiliaryError s ∧
      auxiliaryLowerConstant * Real.exp (-(s / (1 - ε) + 1) * Real.log (s / ε)) ≤
        lowerAuxiliaryError s := by
  have hs0 : 0 < s := by linarith
  have hh : 0 < 1 - ε := by linarith
  have hq : 0 < ε / s := div_pos hε0 hs0
  have hq1 : ε / s ≤ 1 := (div_le_one hs0).2 (by linarith)
  have hn := (Nat.ceil_lt_add_one (div_nonneg hs0.le hh.le)).le
  have hp := Real.rpow_le_rpow_of_exponent_ge hq hq1 hn
  rw [Real.rpow_natCast, Real.rpow_def_of_pos hq] at hp
  have hl : Real.log (ε / s) = -Real.log (s / ε) := by
    rw [Real.log_div hε0.ne' hs0.ne', Real.log_div hs0.ne' hε0.ne']
    ring
  rw [hl] at hp
  have he : -Real.log (s / ε) * (s / (1 - ε) + 1) =
      -(s / (1 - ε) + 1) * Real.log (s / ε) := by ring
  rw [he] at hp
  have hm := mul_le_mul_of_nonneg_left hp auxiliaryLowerConstant_pos.le
  have hb := auxiliaryError_lower_bound s ε hs hε0 hε1
  exact ⟨hm.trans hb.1, hm.trans hb.2⟩
theorem auxiliaryError_logarithmic_lower_bound (s : ℝ) (hs : 3 ≤ s)
    (hlog : 2 ≤ Real.log s) :
    auxiliaryLowerConstant * Real.exp
        (-s * Real.log s - s * Real.log (Real.log s) - 6 * s) ≤ upperAuxiliaryError s ∧
      auxiliaryLowerConstant * Real.exp
        (-s * Real.log s - s * Real.log (Real.log s) - 6 * s) ≤ lowerAuxiliaryError s := by
  have hs0 : 0 < s := by linarith
  have hl0 : 0 < Real.log s := by linarith
  have hl1 : 0 < Real.log s - 1 := by linarith
  have hε0 : 0 < 1 / Real.log s := one_div_pos.mpr hl0
  have hε1 : 1 / Real.log s < 1 := (div_lt_one hl0).2 (by linarith)
  have hb := auxiliaryError_exponential_lower_bound s (1 / Real.log s) hs hε0 hε1
  have hloglog := Real.log_le_sub_one_of_pos hl0
  have hlogs := Real.log_le_sub_one_of_pos hs0
  have hsum : Real.log s + Real.log (Real.log s) ≤ 2 * Real.log s := by linarith
  have hterm : (s / (Real.log s - 1)) * (Real.log s + Real.log (Real.log s)) ≤
      4 * s := by
    calc
      _ ≤ (s / (Real.log s - 1)) * (2 * Real.log s) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hs0.le hl1.le)
      _ ≤ 4 * s := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hl1]
        nlinarith
  have hfactor : s / (1 - 1 / Real.log s) + 1 = s + s / (Real.log s - 1) + 1 := by
    have hd : 1 - 1 / Real.log s ≠ 0 := by linarith
    field_simp
    ring
  have hratio : s / (1 / Real.log s) = s * Real.log s := by field_simp
  rw [hratio, Real.log_mul hs0.ne' hl0.ne', hfactor] at hb
  have hexp : -s * Real.log s - s * Real.log (Real.log s) - 6 * s ≤
      -(s + s / (Real.log s - 1) + 1) * (Real.log s + Real.log (Real.log s)) := by
    nlinarith
  have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
    auxiliaryLowerConstant_pos.le
  exact ⟨hm.trans hb.1, hm.trans hb.2⟩
end Chen.LinearSieve
end

-- ContinuousAuxiliaryWeights
section
open Set MeasureTheory
namespace Chen.LinearSieve
noncomputable def childAuxiliaryWeight (δ t : ℝ) : ℝ :=
  (t / (t - 1)) ^ δ * (t - 1)
theorem childAuxiliaryWeight_nonneg (δ t : ℝ) (ht : 1 < t) :
    0 ≤ childAuxiliaryWeight δ t := by
  exact mul_nonneg (Real.rpow_nonneg (by positivity) δ) (by linarith)
theorem childAuxiliaryWeight_le (δ t : ℝ) (hδ : δ ≤ 1) (ht : 1 < t) :
    childAuxiliaryWeight δ t ≤ t := by
  have ht1 : 0 < t - 1 := by linarith
  have hb : 1 ≤ t / (t - 1) := (le_div_iff₀ ht1).2 (by linarith)
  have hp := Real.rpow_le_rpow_of_exponent_le hb hδ
  rw [Real.rpow_one] at hp
  calc
    childAuxiliaryWeight δ t ≤ (t / (t - 1)) * (t - 1) :=
      mul_le_mul_of_nonneg_right hp ht1.le
    _ = t := div_mul_cancel₀ t ht1.ne'
theorem continuousOn_childAuxiliaryWeight (δ : ℝ) :
    ContinuousOn (childAuxiliaryWeight δ) (Ioi 1) := by
  intro t ht
  change 1 < t at ht
  have ht1 : t - 1 ≠ 0 := by linarith
  have hratio : t / (t - 1) ≠ 0 := div_ne_zero (by linarith) ht1
  have hc : ContinuousAt (childAuxiliaryWeight δ) t := by
    unfold childAuxiliaryWeight
    exact (((continuousAt_id.div (continuousAt_id.sub continuousAt_const) ht1).rpow_const
      (Or.inl hratio)).mul (continuousAt_id.sub continuousAt_const))
  exact hc.continuousWithinAt
theorem childAuxiliaryWeight_eq_complement_power (δ t : ℝ) (ht : 1 < t) :
    childAuxiliaryWeight δ t = ((t - 1) / t) ^ (1 - δ) * t := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have hr : 0 < (t - 1) / t := div_pos ht1 ht0
  rw [Real.rpow_sub hr, Real.rpow_one]
  have hinv : t / (t - 1) = ((t - 1) / t)⁻¹ := by field_simp
  rw [childAuxiliaryWeight, hinv, Real.inv_rpow hr.le]
  field_simp
end Chen.LinearSieve
end

-- AuxiliaryLevelError
section
open Set MeasureTheory Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def auxiliaryErrorScale (δ D s : ℝ) (H : ℝ → ℝ) : ℝ :=
  (Real.log D) ^ (-δ) * s * H s
theorem log_child_level_eq (D p : ℝ) (hD : 1 < D) (hp : 1 < p) :
    Real.log (D / p) = Real.log D *
      ((sieveParameter D p - 1) / sieveParameter D p) := by
  have hD0 : D ≠ 0 := by linarith
  have hp0 : p ≠ 0 := by linarith
  have hlD : Real.log D ≠ 0 := (Real.log_pos hD).ne'
  have hlp : Real.log p ≠ 0 := (Real.log_pos hp).ne'
  rw [Real.log_div hD0 hp0, sieveParameter]
  field_simp
theorem log_child_level_rpow (δ D p : ℝ) (hD : 1 < D) (hp : 1 < p)
    (hs : 1 < sieveParameter D p) :
    (Real.log (D / p)) ^ (-δ) = (Real.log D) ^ (-δ) *
      (sieveParameter D p / (sieveParameter D p - 1)) ^ δ := by
  have hs0 : 0 < sieveParameter D p := by linarith
  have hs1 : 0 < sieveParameter D p - 1 := by linarith
  rw [log_child_level_eq D p hD hp,
    Real.mul_rpow (Real.log_pos hD).le (div_pos hs1 hs0).le]
  congr 1
  rw [Real.rpow_neg_eq_inv_rpow]
  congr 1
  field_simp
theorem auxiliaryErrorScale_child (δ D p : ℝ) (H : ℝ → ℝ)
    (hD : 1 < D) (hp : 1 < p) (hs : 1 < sieveParameter D p) :
    auxiliaryErrorScale δ (D / p) (sieveParameter (D / p) p) H =
      (Real.log D) ^ (-δ) * childAuxiliaryWeight δ (sieveParameter D p) *
        H (sieveParameter D p - 1) := by
  rw [auxiliaryErrorScale, sieveParameter_div_self D p (by linarith) hp,
    log_child_level_rpow δ D p hD hp hs]
  unfold childAuxiliaryWeight
  ring
theorem tendsto_auxiliaryErrorScale_zero (δ s : ℝ) (H : ℝ → ℝ) (hδ : 0 < δ) :
    Tendsto (fun D => auxiliaryErrorScale δ D s H) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop hδ).comp Real.tendsto_log_atTop).mul_const s
  simpa only [auxiliaryErrorScale, zero_mul, Function.comp_def] using h.mul_const (H s)
theorem auxiliaryErrorScale_nonneg (δ D s : ℝ) (H : ℝ → ℝ)
    (hD : 1 < D) (hs : 0 ≤ s) (hH : 0 ≤ H s) :
    0 ≤ auxiliaryErrorScale δ D s H :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.log_pos hD).le (-δ)) hs) hH
end Chen.LinearSieve
end

-- AuxiliaryInflation
section
open Set Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def auxiliaryInflation (d D s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ s
noncomputable def auxiliaryChildInflation (d D s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ (s - 1)
theorem auxiliaryInflation_pos (d D s : ℝ) (hD : 1 < D) (hs : 0 ≤ s) :
    0 < auxiliaryInflation d D s := by
  apply Real.rpow_pos_of_pos
  have hn := div_nonneg (Real.rpow_nonneg hs d) (Real.log_pos hD).le
  linarith
theorem one_le_auxiliaryInflation (d D s : ℝ) (hD : 1 < D) (hs : 0 ≤ s) :
    1 ≤ auxiliaryInflation d D s := by
  exact Real.one_le_rpow (by
    have := div_nonneg (Real.rpow_nonneg hs d) (Real.log_pos hD).le
    linarith) hs
theorem monotoneOn_auxiliaryInflation (d D : ℝ) (hd : 0 ≤ d) (hD : 1 < D) :
    MonotoneOn (auxiliaryInflation d D) (Ici 0) := by
  intro s hs t ht hst
  have hbase : 1 + s ^ d / Real.log D ≤ 1 + t ^ d / Real.log D :=
    _root_.add_le_add le_rfl (div_le_div_of_nonneg_right (Real.rpow_le_rpow hs hst hd)
      (Real.log_pos hD).le)
  have hb : 1 ≤ 1 + t ^ d / Real.log D := by
    have := div_nonneg (Real.rpow_nonneg ht d) (Real.log_pos hD).le
    linarith
  exact (Real.rpow_le_rpow (by
    have := div_nonneg (Real.rpow_nonneg hs d) (Real.log_pos hD).le
    linarith) hbase hs).trans (Real.rpow_le_rpow_of_exponent_le hb hst)
theorem auxiliaryInflation_child_base_le (d L t : ℝ)
    (hd : 1 ≤ d) (hL : 0 < L) (ht : 1 < t) :
    (t - 1) ^ d / (L * ((t - 1) / t)) ≤ t ^ d / L := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  calc
    _ = (t / L) * (t - 1) ^ (d - 1) := by
      rw [Real.rpow_sub ht1, Real.rpow_one]
      field_simp
    _ ≤ (t / L) * t ^ (d - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht1.le (by linarith) (by linarith)) (div_nonneg ht0.le hL.le)
    _ = t ^ d / L := by
      rw [Real.rpow_sub ht0, Real.rpow_one]
      field_simp
theorem auxiliaryInflation_child_le (d D p : ℝ) (hd : 1 ≤ d)
    (hD : 1 < D) (hp : 1 < p) (hs : 1 < sieveParameter D p) :
    auxiliaryInflation d (D / p) (sieveParameter (D / p) p) ≤
      auxiliaryChildInflation d D (sieveParameter D p) := by
  rw [auxiliaryInflation, sieveParameter_div_self D p (by linarith) hp,
    log_child_level_eq D p hD hp]
  have hbase := auxiliaryInflation_child_base_le d (Real.log D) (sieveParameter D p)
    hd (Real.log_pos hD) hs
  apply Real.rpow_le_rpow _ (_root_.add_le_add le_rfl hbase) (by linarith)
  have ht0 : 0 < sieveParameter D p := by linarith
  have ht1 : 0 < sieveParameter D p - 1 := by linarith
  have hn := div_nonneg (Real.rpow_nonneg ht1.le d)
    (mul_nonneg (Real.log_pos hD).le (div_nonneg ht1.le ht0.le))
  linarith
theorem auxiliaryChildInflation_le (d D s : ℝ) (hD : 1 < D) (hs : 0 ≤ s) :
    auxiliaryChildInflation d D s ≤ auxiliaryInflation d D s := by
  apply Real.rpow_le_rpow_of_exponent_le _ (by linarith : s - 1 ≤ s)
  have := div_nonneg (Real.rpow_nonneg hs d) (Real.log_pos hD).le
  linarith
theorem tendsto_auxiliaryInflation_one (d s : ℝ) :
    Tendsto (fun D => auxiliaryInflation d D s) atTop (𝓝 1) := by
  have hq : Tendsto (fun D => s ^ d / Real.log D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hb := (tendsto_const_nhds (x := (1 : ℝ))).add hq
  have hr := hb.rpow_const (p := s) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))
  simpa only [auxiliaryInflation, add_zero, Real.one_rpow] using hr
end Chen.LinearSieve
end

-- AuxiliaryInflationDerivative
section
namespace Chen.LinearSieve
noncomputable def shiftedAuxiliaryInflation (d D a s : ℝ) : ℝ :=
  (1 + (s + a) ^ d / Real.log D) ^ s
noncomputable def auxiliaryInflationSlope (d D a s : ℝ) : ℝ :=
  Real.log (1 + (s + a) ^ d / Real.log D) +
    d * s * (s + a) ^ (d - 1) / (Real.log D + (s + a) ^ d)
theorem hasDerivAt_shiftedAuxiliaryInflation (d D a s : ℝ)
    (hD : 1 < D) (hs : 0 < s + a) :
    HasDerivAt (shiftedAuxiliaryInflation d D a)
      (shiftedAuxiliaryInflation d D a s * auxiliaryInflationSlope d D a s) s := by
  have hL := Real.log_pos hD
  have hp := Real.rpow_pos_of_pos hs d
  have hb : 0 < 1 + (s + a) ^ d / Real.log D := by positivity
  have hd := (((((hasDerivAt_id s).add_const a).rpow_const
    (p := d) (Or.inl hs.ne')).div_const (Real.log D)).const_add 1).rpow
      (hasDerivAt_id s) hb
  apply hd.congr_deriv
  dsimp only [id_eq, shiftedAuxiliaryInflation, auxiliaryInflationSlope]
  rw [Real.rpow_sub hb, Real.rpow_one]
  field_simp
  ring
theorem auxiliaryInflationSlope_le (d D a s : ℝ)
    (hd : 0 ≤ d) (hD : 1 < D) (ha : 0 ≤ a) (hs : 0 < s) :
    auxiliaryInflationSlope d D a s ≤
      (d + 1) * Real.log (1 + (s + a) ^ d / Real.log D) := by
  have hsa : 0 < s + a := by linarith
  have hL := Real.log_pos hD
  have hp := Real.rpow_pos_of_pos hsa d
  have hden : 0 < Real.log D + (s + a) ^ d := by positivity
  have hb : 0 < 1 + (s + a) ^ d / Real.log D := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hb
  have heq : 1 - (1 + (s + a) ^ d / Real.log D)⁻¹ =
      (s + a) ^ d / (Real.log D + (s + a) ^ d) := by
    field_simp
    ring
  rw [heq] at hlog
  have hmul : s * (s + a) ^ (d - 1) ≤ (s + a) ^ d := by
    rw [Real.rpow_sub hsa, Real.rpow_one, ← mul_div_assoc, div_le_iff₀ hsa]
    nlinarith [mul_nonneg hp.le ha]
  have hnum := mul_le_mul_of_nonneg_left hmul hd
  have hfrac := div_le_div_of_nonneg_right hnum hden.le
  have hlast := mul_le_mul_of_nonneg_left hlog hd
  dsimp only [auxiliaryInflationSlope]
  have heq' : d * ((s + a) ^ d / (Real.log D + (s + a) ^ d)) =
      (d * (s + a) ^ d) / (Real.log D + (s + a) ^ d) := by ring
  rw [heq'] at hlast
  have heq'' : (d * (s * (s + a) ^ (d - 1))) / (Real.log D + (s + a) ^ d) =
      d * s * (s + a) ^ (d - 1) / (Real.log D + (s + a) ^ d) := by ring
  rw [heq''] at hfrac
  nlinarith
end Chen.LinearSieve
end

-- AuxiliaryJunction
section
open Set Filter MeasureTheory
open scoped Topology
namespace Chen.LinearSieve
noncomputable def upperAuxiliaryLeftSource (s : ℝ) : ℝ :=
  if 3 < s then lowerAuxiliaryError (s - 1) else 0
noncomputable def lowerAuxiliaryLeftSource (s : ℝ) : ℝ :=
  if 2 < s then upperAuxiliaryError (s - 1) else 0
theorem hasDerivWithinAt_sq_mul_upperAuxiliaryError_left (s : ℝ) (hs : 1 < s) :
    HasDerivWithinAt (fun t => t ^ 2 * upperAuxiliaryError t)
      (-s * upperAuxiliaryLeftSource s) (Iio s) s := by
  by_cases hc : 3 < s
  · simpa only [upperAuxiliaryLeftSource, if_pos hc] using
      (hasDerivAt_sq_mul_upperAuxiliaryError s hc).hasDerivWithinAt (s := Iio s)
  · simp only [upperAuxiliaryLeftSource, if_neg hc, mul_zero]
    apply (hasDerivWithinAt_const s (Iio s) linearSieveInitialConstant).congr_of_eventuallyEq
    · filter_upwards [(eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht hts
      exact sq_mul_upperAuxiliaryError_initial t ht (hts.le.trans (le_of_not_gt hc))
    · exact sq_mul_upperAuxiliaryError_initial s hs (le_of_not_gt hc)
theorem hasDerivWithinAt_sq_mul_lowerAuxiliaryError_left (s : ℝ) (hs : 0 < s) :
    HasDerivWithinAt (fun t => t ^ 2 * lowerAuxiliaryError t)
      (-s * lowerAuxiliaryLeftSource s) (Iio s) s := by
  by_cases hc : 2 < s
  · simpa only [lowerAuxiliaryLeftSource, if_pos hc] using
      (hasDerivAt_sq_mul_lowerAuxiliaryError s hc).hasDerivWithinAt (s := Iio s)
  · simp only [lowerAuxiliaryLeftSource, if_neg hc, mul_zero]
    apply (hasDerivWithinAt_const s (Iio s) (2 * linearSieveInitialConstant)).congr_of_eventuallyEq
    · filter_upwards [(eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht hts
      exact sq_mul_lowerAuxiliaryError_initial t ht (hts.le.trans (le_of_not_gt hc))
    · exact sq_mul_lowerAuxiliaryError_initial s hs (le_of_not_gt hc)
theorem hasDerivWithinAt_of_sq_mul_left (H : ℝ → ℝ) (s S : ℝ) (hs : 0 < s)
    (h : HasDerivWithinAt (fun t => t ^ 2 * H t) (-s * S) (Iio s) s) :
    HasDerivWithinAt H (-(S + 2 * H s) / s) (Iio s) s := by
  have hquot := h.div ((hasDerivAt_id s).pow 2).hasDerivWithinAt (pow_ne_zero 2 hs.ne')
  have heq : (fun t => t ^ 2 * H t / t ^ 2) =ᶠ[𝓝[Iio s] s] H := by
    filter_upwards [(eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds] with t ht
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 ht.ne')
  have heqs : s ^ 2 * H s / s ^ 2 = H s := mul_div_cancel_left₀ _ (pow_ne_zero 2 hs.ne')
  apply (hquot.congr_of_eventuallyEq heq.symm heqs.symm).congr_deriv
  dsimp only [id_eq, Pi.pow_apply]
  field_simp
  ring
theorem hasDerivWithinAt_upperAuxiliaryError_left (s : ℝ) (hs : 1 < s) :
    HasDerivWithinAt upperAuxiliaryError
      (-(upperAuxiliaryLeftSource s + 2 * upperAuxiliaryError s) / s) (Iio s) s :=
  hasDerivWithinAt_of_sq_mul_left _ s _ (by linarith)
    (hasDerivWithinAt_sq_mul_upperAuxiliaryError_left s hs)
theorem hasDerivWithinAt_lowerAuxiliaryError_left (s : ℝ) (hs : 0 < s) :
    HasDerivWithinAt lowerAuxiliaryError
      (-(lowerAuxiliaryLeftSource s + 2 * lowerAuxiliaryError s) / s) (Iio s) s :=
  hasDerivWithinAt_of_sq_mul_left _ s _ hs
    (hasDerivWithinAt_sq_mul_lowerAuxiliaryError_left s hs)
noncomputable def upperAuxiliaryExtension (s : ℝ) : ℝ :=
  if s ≤ 2 then linearSieveInitialConstant / s ^ 2 else upperAuxiliaryError s
theorem upperAuxiliaryExtension_eq (s : ℝ) (hs : 1 < s) :
    upperAuxiliaryExtension s = upperAuxiliaryError s := by
  unfold upperAuxiliaryExtension
  split_ifs with hs2
  · exact (upperAuxiliaryError_initial s hs (by linarith)).symm
  · rfl
theorem continuousOn_upperAuxiliaryExtension : ContinuousOn upperAuxiliaryExtension (Ioi 0) := by
  apply ContinuousOn.if
  · intro s hs
    have heq : s = 2 := by
      have hm := hs.2
      change s ∈ frontier (Iic (2 : ℝ)) at hm
      simpa only [frontier_Iic, mem_singleton_iff] using hm
    subst s
    exact (upperAuxiliaryError_initial 2 (by norm_num) (by norm_num)).symm
  · apply continuousOn_const.div (continuousOn_id.pow 2)
    intro s hs
    exact pow_ne_zero 2 (ne_of_gt hs.1)
  · apply continuousOn_upperAuxiliaryError.mono
    intro s hs
    have hs2 : 2 ≤ s := by
      have hm := hs.2
      simp only [not_le] at hm
      change s ∈ closure (Ioi (2 : ℝ)) at hm
      simpa only [closure_Ioi, mem_Ici] using hm
    change 1 < s
    linarith
theorem integrableOn_upperAuxiliaryLeftSource_comp (a b : ℝ) (u : ℝ → ℝ)
    (huc : ContinuousOn u (Icc a b)) (hum : Measurable u) :
    IntegrableOn (fun t => upperAuxiliaryLeftSource (u t)) (Icc a b) := by
  have hc : ContinuousOn (fun t => lowerAuxiliaryError (max (u t) 3 - 1)) (Icc a b) :=
    continuousOn_lowerAuxiliaryError.comp ((huc.sup continuousOn_const).sub continuousOn_const)
      (fun t _ => by change 0 < max (u t) 3 - 1; linarith [le_max_right (u t) 3])
  have hi : IntegrableOn ({t | 3 < u t}.indicator
      (fun t => lowerAuxiliaryError (max (u t) 3 - 1))) (Icc a b) :=
    hc.integrableOn_Icc.indicator (measurableSet_lt measurable_const hum)
  apply hi.congr_fun _ measurableSet_Icc
  intro t _
  by_cases ht : 3 < u t
  · simp only [indicator_of_mem (show t ∈ {t | 3 < u t} from ht), max_eq_left ht.le,
      upperAuxiliaryLeftSource, if_pos ht]
  · simp only [indicator_of_notMem (show t ∉ {t | 3 < u t} from ht),
      upperAuxiliaryLeftSource, if_neg ht]
theorem integrableOn_lowerAuxiliaryLeftSource_comp (a b : ℝ) (u : ℝ → ℝ)
    (huc : ContinuousOn u (Icc a b)) (hum : Measurable u) :
    IntegrableOn (fun t => lowerAuxiliaryLeftSource (u t)) (Icc a b) := by
  have hc : ContinuousOn (fun t => upperAuxiliaryExtension (max (u t) 2 - 1)) (Icc a b) :=
    continuousOn_upperAuxiliaryExtension.comp ((huc.sup continuousOn_const).sub continuousOn_const)
      (fun t _ => by change 0 < max (u t) 2 - 1; linarith [le_max_right (u t) 2])
  have hi : IntegrableOn ({t | 2 < u t}.indicator
      (fun t => upperAuxiliaryExtension (max (u t) 2 - 1))) (Icc a b) :=
    hc.integrableOn_Icc.indicator (measurableSet_lt measurable_const hum)
  apply hi.congr_fun _ measurableSet_Icc
  intro t _
  by_cases ht : 2 < u t
  · simp only [indicator_of_mem (show t ∈ {t | 2 < u t} from ht), max_eq_left ht.le,
      lowerAuxiliaryLeftSource, if_pos ht,
      upperAuxiliaryExtension_eq (u t - 1) (by linarith)]
  · simp only [indicator_of_notMem (show t ∉ {t | 2 < u t} from ht),
      lowerAuxiliaryLeftSource, if_neg ht]
end Chen.LinearSieve
end

-- ContinuousFirstZero
section
open Set
namespace Chen.LinearSieve
theorem exists_first_zero_of_nonneg (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b)) (ha : g a < 0) (hb : 0 ≤ g b) :
    ∃ m ∈ Ioc a b, g m = 0 ∧ ∀ t ∈ Ico a m, g t < 0 := by
  obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc hab hc ⟨ha.le, hb⟩
  let K := Icc a b ∩ g ⁻¹' {0}
  have hKc : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    (fun _ h => h.1)
  have hKn : K.Nonempty := ⟨z, hz, hgz⟩
  obtain ⟨m, hm, hmin⟩ := hKc.exists_isMinOn hKn (continuousOn_id (s := K))
  have hgm : g m = 0 := hm.2
  have ham : a < m := by
    have := hm.1.1
    by_contra hn
    have he : m = a := le_antisymm (le_of_not_gt hn) this
    rw [he] at hgm
    linarith
  refine ⟨m, ⟨ham, hm.1.2⟩, hgm, ?_⟩
  intro t ht
  by_contra hn
  have hc' := hc.mono (show Icc a t ⊆ Icc a b from
    fun x hx => ⟨hx.1, hx.2.trans (ht.2.le.trans hm.1.2)⟩)
  obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc ht.1 hc' ⟨ha.le, le_of_not_gt hn⟩
  have hzK : z ∈ K := ⟨⟨hz.1, hz.2.trans (ht.2.le.trans hm.1.2)⟩, hgz⟩
  have hmz : m ≤ z := hmin hzK
  linarith [hz.2, ht.2]
end Chen.LinearSieve
end

-- AuxiliaryLogarithmicLower
section
open Set Filter
namespace Chen.LinearSieve
theorem continuousOn_auxiliaryShiftRatio : ContinuousOn auxiliaryShiftRatio (Ioi 2) := by
  apply ContinuousOn.div
  · exact continuousOn_auxiliaryErrorSum.comp (continuousOn_id.sub continuousOn_const)
      (by intro s hs; change 1 < s - 1; linarith [show 2 < s from hs])
  · exact continuousOn_id.mul (continuousOn_auxiliaryErrorSum.mono
      (by intro s hs; change 1 < s; linarith [show 2 < s from hs]))
  · intro s hs
    exact (mul_pos (show 0 < s by linarith [show 2 < s from hs])
      (auxiliaryErrorSum_pos s (by linarith [show 2 < s from hs]))).ne'
theorem continuousOn_deriv_auxiliaryBarrierWeight (a C : ℝ) :
    ContinuousOn (deriv (auxiliaryBarrierWeight a C)) (Ioi 3) := by
  have hW : ContinuousOn (auxiliaryBarrierWeight a C) (Ioi 3) := by
    intro s hs
    exact (hasDerivAt_auxiliaryBarrierWeight a C s hs).continuousAt.continuousWithinAt
  have hL : ContinuousOn (auxiliaryBarrierSlope a C) (Ioi 3) := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith [show 3 < s from hs]
    exact ((((Real.continuousAt_log hs0).add continuousAt_const).const_mul a).add
      continuousAt_const).continuousWithinAt
  have hI : ContinuousOn (fun s : ℝ => 2 / s) (Ioi 3) :=
    continuousOn_const.div continuousOn_id
      (by intro s hs; change s ≠ 0; linarith [show 3 < s from hs])
  have hR := continuousOn_auxiliaryShiftRatio.mono
    (show Ioi (3 : ℝ) ⊆ Ioi 2 from by intro s hs; change 2 < s; linarith [show 3 < s from hs])
  apply (hW.mul ((hL.sub hI).sub hR)).congr
  intro s hs
  exact (hasDerivAt_auxiliaryBarrierWeight a C s hs).deriv
theorem lowerAuxiliaryBarrier_deriv_neg_of_initial (C A : ℝ)
    (hC : 0 ≤ C) (hA : 4 ≤ A) (hlog : 20 ≤ Real.log A)
    (hinit : ∀ s ∈ Icc A (A + 1), deriv (auxiliaryBarrierWeight (1 / 2) (-C)) s < 0) :
    ∀ s : ℝ, A ≤ s → deriv (auxiliaryBarrierWeight (1 / 2) (-C)) s < 0 := by
  intro s hs
  by_contra hn
  have hg := (continuousOn_deriv_auxiliaryBarrierWeight (1 / 2) (-C)).mono
    (show Icc A s ⊆ Ioi 3 from by intro t ht; change 3 < t; linarith [ht.1])
  obtain ⟨m, hm, hzero, hbefore⟩ := exists_first_zero_of_nonneg
    (deriv (auxiliaryBarrierWeight (1 / 2) (-C))) A s hs hg
    (hinit A ⟨le_rfl, by linarith⟩) (le_of_not_gt hn)
  have hmA : A + 1 < m := by
    by_contra h
    have hz := hinit m ⟨hm.1.le, le_of_not_gt h⟩
    rw [hzero] at hz
    exact lt_irrefl _ hz
  have hanti : AntitoneOn (auxiliaryBarrierWeight (1 / 2) (-C)) (Icc (m - 1) m) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (m - 1) m)
    · intro t ht
      exact (hasDerivAt_auxiliaryBarrierWeight (1 / 2) (-C) t
        (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_auxiliaryBarrierWeight (1 / 2) (-C) t
        (by linarith [ht.1])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hbefore t ⟨by linarith [ht.1], ht.2⟩).le
  have hlogm : 20 ≤ Real.log m :=
    hlog.trans (Real.log_le_log (by linarith : 0 < A) hm.1.le)
  exact lowerAuxiliaryBarrier_no_stationary C m hC (by linarith) hlogm hanti hzero
theorem auxiliaryShiftRatio_logarithmic_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, Real.exp 20 ≤ s →
      (1 / 2 : ℝ) * Real.log s - C < auxiliaryShiftRatio s := by
  let A : ℝ := Real.exp 20
  let C : ℝ := (Real.log (A + 1) + 1) / 2 + 1
  have hA : 21 ≤ A := by dsimp [A]; linarith [Real.add_one_le_exp (20 : ℝ)]
  have hC : 0 < C := by
    have h := Real.log_pos (show 1 < A + 1 by linarith)
    dsimp [C]
    linarith
  have hinit : ∀ s ∈ Icc A (A + 1), deriv (auxiliaryBarrierWeight (1 / 2) (-C)) s < 0 := by
    intro s hs
    have hs3 : 3 < s := by linarith [hs.1]
    rw [(hasDerivAt_auxiliaryBarrierWeight (1 / 2) (-C) s hs3).deriv]
    apply mul_neg_of_pos_of_neg (auxiliaryBarrierWeight_pos _ _ s (by linarith))
    have hl := Real.log_le_log (show 0 < s by linarith) hs.2
    have hr := auxiliaryShiftRatio_pos s (by linarith)
    have hi := div_pos (by norm_num : (0 : ℝ) < 2) (show 0 < s by linarith)
    dsimp [auxiliaryBarrierSlope, C]
    nlinarith
  have hneg := lowerAuxiliaryBarrier_deriv_neg_of_initial C A hC.le (by linarith)
    (by dsimp [A]; rw [Real.log_exp]) hinit
  refine ⟨C, hC, ?_⟩
  intro s hs
  have hsA : A ≤ s := hs
  have hs3 : 3 < s := by linarith
  have hn := hneg s hsA
  rw [(hasDerivAt_auxiliaryBarrierWeight (1 / 2) (-C) s hs3).deriv] at hn
  have hp := auxiliaryBarrierWeight_pos (1 / 2) (-C) s (by linarith)
  have hfactor : auxiliaryBarrierSlope (1 / 2) (-C) s - 2 / s - auxiliaryShiftRatio s < 0 := by
    nlinarith
  have hi : 2 / s ≤ (1 / 2 : ℝ) :=
    (div_le_iff₀ (show 0 < s by linarith)).mpr (by linarith)
  dsimp [auxiliaryBarrierSlope] at hfactor
  nlinarith
theorem eventually_auxiliaryShiftRatio_log_lower :
    ∀ᶠ s : ℝ in atTop, (1 / 4 : ℝ) * Real.log s ≤ auxiliaryShiftRatio s := by
  obtain ⟨C, _, hC⟩ := auxiliaryShiftRatio_logarithmic_lower_bound
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (4 * C)
  filter_upwards [eventually_ge_atTop (Real.exp 20), hlog] with s hs hl
  have h := hC s hs
  nlinarith
end Chen.LinearSieve
end

-- AuxiliaryLogarithmicUpper
section
open Set Filter
namespace Chen.LinearSieve
theorem upperAuxiliaryBarrier_deriv_pos_of_initial (C A : ℝ)
    (hC : 0 ≤ C) (hA : 4 ≤ A)
    (hinit : ∀ s ∈ Icc A (A + 1), 0 < deriv (auxiliaryBarrierWeight 8 C) s) :
    ∀ s : ℝ, A ≤ s → 0 < deriv (auxiliaryBarrierWeight 8 C) s := by
  intro s hs
  by_contra hn
  have hg := (continuousOn_deriv_auxiliaryBarrierWeight 8 C).neg.mono
    (show Icc A s ⊆ Ioi 3 from by intro t ht; change 3 < t; linarith [ht.1])
  obtain ⟨m, hm, hzero, hbefore⟩ := exists_first_zero_of_nonneg
    (fun t => -deriv (auxiliaryBarrierWeight 8 C) t) A s hs hg
    (neg_neg_of_pos (hinit A ⟨le_rfl, by linarith⟩)) (neg_nonneg.mpr (le_of_not_gt hn))
  have hzero' : deriv (auxiliaryBarrierWeight 8 C) m = 0 := neg_eq_zero.mp hzero
  have hmA : A + 1 < m := by
    by_contra h
    have hz := hinit m ⟨hm.1.le, le_of_not_gt h⟩
    rw [hzero'] at hz
    exact lt_irrefl _ hz
  have hmono : MonotoneOn (auxiliaryBarrierWeight 8 C) (Icc (m - 1) m) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (m - 1) m)
    · intro t ht
      exact (hasDerivAt_auxiliaryBarrierWeight 8 C t
        (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_auxiliaryBarrierWeight 8 C t
        (by linarith [ht.1])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have h := hbefore t ⟨by linarith [ht.1], ht.2⟩
      linarith
  exact upperAuxiliaryBarrier_no_stationary C m hC (by linarith) hmono hzero'
theorem auxiliaryShiftRatio_logarithmic_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 4 ≤ s →
      auxiliaryShiftRatio s < 8 * Real.log s + C := by
  have hc := continuousOn_auxiliaryShiftRatio.mono
    (show Icc (4 : ℝ) 5 ⊆ Ioi 2 from by intro s hs; change 2 < s; linarith [hs.1])
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (by norm_num : (Icc (4 : ℝ) 5).Nonempty) hc
  let C := auxiliaryShiftRatio m + 1
  have hC : 0 < C := by
    have h := auxiliaryShiftRatio_pos m (by linarith [hm.1])
    dsimp [C]
    linarith
  have hinit : ∀ s ∈ Icc (4 : ℝ) (4 + 1), 0 < deriv (auxiliaryBarrierWeight 8 C) s := by
    intro s hs
    have hs3 : 3 < s := by linarith [hs.1]
    rw [(hasDerivAt_auxiliaryBarrierWeight 8 C s hs3).deriv]
    apply mul_pos (auxiliaryBarrierWeight_pos 8 C s (by linarith))
    have hr := hmax (show s ∈ Icc (4 : ℝ) 5 by constructor <;> linarith [hs.1, hs.2])
    change auxiliaryShiftRatio s ≤ auxiliaryShiftRatio m at hr
    have hl := Real.log_pos (show 1 < s by linarith)
    have hi : 2 / s ≤ (1 / 2 : ℝ) :=
      (div_le_iff₀ (show 0 < s by linarith)).mpr (by linarith [hs.1])
    dsimp [auxiliaryBarrierSlope, C]
    nlinarith
  have hpos := upperAuxiliaryBarrier_deriv_pos_of_initial C 4 hC.le le_rfl hinit
  refine ⟨C + 8, by linarith, ?_⟩
  intro s hs
  have hp := hpos s hs
  rw [(hasDerivAt_auxiliaryBarrierWeight 8 C s (by linarith)).deriv] at hp
  have hw := auxiliaryBarrierWeight_pos 8 C s (by linarith)
  have hf : 0 < auxiliaryBarrierSlope 8 C s - 2 / s - auxiliaryShiftRatio s := by nlinarith
  have hi := div_pos (by norm_num : (0 : ℝ) < 2) (show 0 < s by linarith)
  dsimp [auxiliaryBarrierSlope] at hf
  nlinarith
theorem eventually_auxiliaryShiftRatio_log_upper :
    ∀ᶠ s : ℝ in atTop, auxiliaryShiftRatio s ≤ 9 * Real.log s := by
  obtain ⟨C, _, hC⟩ := auxiliaryShiftRatio_logarithmic_upper_bound
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop C
  filter_upwards [eventually_ge_atTop (4 : ℝ), hlog] with s hs hl
  have h := hC s hs
  linarith
theorem eventually_auxiliaryShiftRatio_log_bounds :
    ∀ᶠ s : ℝ in atTop,
      (1 / 4 : ℝ) * Real.log s ≤ auxiliaryShiftRatio s ∧
      auxiliaryShiftRatio s ≤ 9 * Real.log s :=
  eventually_auxiliaryShiftRatio_log_lower.and eventually_auxiliaryShiftRatio_log_upper
end Chen.LinearSieve
end

-- AuxiliaryUniformShift
section
open Set Filter
namespace Chen.LinearSieve
theorem auxiliaryShiftRatio_uniform_log_bounds :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ s : ℝ, 3 ≤ s →
      k * Real.log s ≤ auxiliaryShiftRatio s ∧ auxiliaryShiftRatio s ≤ K * Real.log s := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp eventually_auxiliaryShiftRatio_log_bounds
  let B := max T 3
  let g : ℝ → ℝ := fun s => auxiliaryShiftRatio s / Real.log s
  have hB : 3 ≤ B := le_max_right _ _
  have hR := continuousOn_auxiliaryShiftRatio.mono
    (show Ici (3 : ℝ) ⊆ Ioi 2 from by intro s hs; change 2 < s; linarith [show 3 ≤ s from hs])
  have hL : ContinuousOn Real.log (Ici 3) := by
    intro s hs
    exact (Real.continuousAt_log (by linarith [show 3 ≤ s from hs])).continuousWithinAt
  have hg : ContinuousOn g (Ici 3) := hR.div hL
    (fun s hs => (Real.log_pos (by linarith [show 3 ≤ s from hs] : 1 < s)).ne')
  have hgc := hg.mono (show Icc (3 : ℝ) B ⊆ Ici 3 from fun _ hs => hs.1)
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hB) hgc
  obtain ⟨M, hM, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hB) hgc
  have hgm : 0 < g m := div_pos (auxiliaryShiftRatio_pos m (by linarith [hm.1]))
    (Real.log_pos (by linarith [hm.1]))
  refine ⟨min (1 / 4) (g m), max 9 (g M), lt_min (by norm_num) hgm,
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9) (le_max_left _ _), ?_⟩
  intro s hs
  have hl : 0 < Real.log s := Real.log_pos (by linarith)
  by_cases hsb : s ≤ B
  · have hlow : g m ≤ g s := hmin ⟨hs, hsb⟩
    have hhigh : g s ≤ g M := hmax ⟨hs, hsb⟩
    exact ⟨(le_div_iff₀ hl).mp ((min_le_right _ _).trans hlow),
      (div_le_iff₀ hl).mp (hhigh.trans (le_max_right _ _))⟩
  · have hts : T ≤ s := (le_max_left T 3).trans (le_of_not_ge hsb)
    have h := hT s hts
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hl.le).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl.le)⟩
theorem auxiliaryCrossShift_uniform_log_bounds :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ s : ℝ, 3 ≤ s →
      (k * s * Real.log s * upperAuxiliaryError s ≤ lowerAuxiliaryError (s - 1) ∧
        lowerAuxiliaryError (s - 1) ≤ K * s * Real.log s * upperAuxiliaryError s) ∧
      (k * s * Real.log s * lowerAuxiliaryError s ≤ upperAuxiliaryError (s - 1) ∧
        upperAuxiliaryError (s - 1) ≤ K * s * Real.log s * lowerAuxiliaryError s) := by
  obtain ⟨k, K, hk, hK, hr⟩ := auxiliaryShiftRatio_uniform_log_bounds
  obtain ⟨c, hc, _, h⟩ := auxiliaryCrossShift_ratios_comparable
  refine ⟨c * k, K / c, mul_pos hc hk, div_pos hK hc, ?_⟩
  intro s hs
  have hlo := mul_le_mul_of_nonneg_left (hr s hs).1 hc.le
  have hhi := div_le_div_of_nonneg_right (hr s hs).2 hc.le
  have he : K * Real.log s / c = (K / c) * Real.log s := by ring
  rw [he] at hhi
  have hu1 := (le_div_iff₀ (mul_pos (show 0 < s by linarith)
    (upperAuxiliaryError_pos s (by linarith)))).mp (hlo.trans (h s hs).1.1)
  have hu2 := (div_le_iff₀ (mul_pos (show 0 < s by linarith)
    (upperAuxiliaryError_pos s (by linarith)))).mp ((h s hs).1.2.trans hhi)
  have hl1 := (le_div_iff₀ (mul_pos (show 0 < s by linarith)
    (lowerAuxiliaryError_pos s (by linarith)))).mp (hlo.trans (h s hs).2.1)
  have hl2 := (div_le_iff₀ (mul_pos (show 0 < s by linarith)
    (lowerAuxiliaryError_pos s (by linarith)))).mp ((h s hs).2.2.trans hhi)
  constructor <;> constructor <;> nlinarith
end Chen.LinearSieve
end

-- AuxiliaryLowerInitialShift
section
open Set
namespace Chen.LinearSieve
theorem lowerAuxiliaryError_initial_shift_lower (s : ℝ) (hs : 2 < s) (hs3 : s ≤ 3) :
    (1 / 4 : ℝ) * s * lowerAuxiliaryError s ≤ upperAuxiliaryError (s - 1) := by
  have hA := linearSieveInitialConstant_ge_three
  have hH := lowerAuxiliaryError_nonneg s (by linarith)
  have hw := antitoneOn_sq_mul_lowerAuxiliaryError
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (show s ∈ Ioi 0 by change 0 < s; linarith) hs.le
  dsimp only at hw
  rw [sq_mul_lowerAuxiliaryError_initial 2 (by norm_num) le_rfl] at hw
  have hparent : s * lowerAuxiliaryError s ≤ linearSieveInitialConstant := by
    nlinarith [mul_nonneg (show 0 ≤ s * (s - 2) by positivity) hH]
  rw [upperAuxiliaryError_initial (s - 1) (by linarith) (by linarith)]
  have hc : linearSieveInitialConstant / 4 ≤ linearSieveInitialConstant / (s - 1) ^ 2 := by
    apply div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos (by linarith))
    nlinarith
  linarith
theorem lowerAuxiliaryError_initial_shift_upper (s : ℝ) (hs : 2 < s) (hs3 : s ≤ 3) :
    upperAuxiliaryError (s - 1) ≤
      (linearSieveInitialConstant / (2 * lowerAuxiliaryError 3)) * s * lowerAuxiliaryError s := by
  have hA := linearSieveInitialConstant_ge_three
  have hH3 := lowerAuxiliaryError_pos 3 (by norm_num)
  have hanti := antitoneOn_lowerAuxiliaryError
    (show s ∈ Ioi 0 by change 0 < s; linarith) (show (3 : ℝ) ∈ Ioi 0 by norm_num) hs3
  have hparent : 2 * lowerAuxiliaryError 3 ≤ s * lowerAuxiliaryError s := by
    have hH := lowerAuxiliaryError_nonneg s (by linarith)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hparent
    (show 0 ≤ linearSieveInitialConstant / (2 * lowerAuxiliaryError 3) by positivity)
  have he : (linearSieveInitialConstant / (2 * lowerAuxiliaryError 3)) *
      (2 * lowerAuxiliaryError 3) = linearSieveInitialConstant := by field_simp
  rw [he] at hmul
  rw [upperAuxiliaryError_initial (s - 1) (by linarith) (by linarith)]
  have hc : linearSieveInitialConstant / (s - 1) ^ 2 ≤ linearSieveInitialConstant := by
    apply (div_le_iff₀ (sq_pos_of_pos (show 0 < s - 1 by linarith))).mpr
    have hsq : 1 ≤ (s - 1) ^ 2 := by nlinarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ linearSieveInitialConstant)
  nlinarith
theorem lowerAuxiliaryError_uniform_log_shift :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ s : ℝ, 2 < s →
      k * s * Real.log s * lowerAuxiliaryError s ≤ upperAuxiliaryError (s - 1) ∧
      upperAuxiliaryError (s - 1) ≤ K * s * Real.log s * lowerAuxiliaryError s := by
  obtain ⟨k, K, hk, hK, hshift⟩ := auxiliaryCrossShift_uniform_log_bounds
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog3 := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  have hA := linearSieveInitialConstant_ge_three
  have hH3 := lowerAuxiliaryError_pos 3 (by norm_num)
  let K₀ := linearSieveInitialConstant / (2 * lowerAuxiliaryError 3)
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨min k (1 / (4 * Real.log 3)), max K (K₀ / Real.log 2),
    lt_min hk (by positivity), lt_of_lt_of_le hK (le_max_left _ _), ?_⟩
  intro s hs
  have hH := lowerAuxiliaryError_nonneg s (by linarith)
  have hlog := (Real.log_pos (show 1 < s by linarith)).le
  have hfactor : 0 ≤ s * Real.log s * lowerAuxiliaryError s := by positivity
  by_cases hs3 : 3 ≤ s
  · have h := (hshift s hs3).2
    have hlo := mul_le_mul_of_nonneg_right (min_le_left k (1 / (4 * Real.log 3))) hfactor
    have hhi := mul_le_mul_of_nonneg_right (le_max_left K (K₀ / Real.log 2)) hfactor
    constructor <;> nlinarith [h.1, h.2]
  · have hs3' := le_of_not_ge hs3
    have hl := Real.log_le_log (show 0 < s by linarith) hs3'
    have hl2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hs.le
    have hlo : min k (1 / (4 * Real.log 3)) * Real.log s ≤ 1 / 4 := by
      calc
        _ ≤ (1 / (4 * Real.log 3)) * Real.log s := mul_le_mul_of_nonneg_right (min_le_right _ _) hlog
        _ ≤ (1 / (4 * Real.log 3)) * Real.log 3 := mul_le_mul_of_nonneg_left hl (by positivity)
        _ = _ := by field_simp
    have hhi : K₀ ≤ max K (K₀ / Real.log 2) * Real.log s := by
      calc
        K₀ = (K₀ / Real.log 2) * Real.log 2 := by field_simp
        _ ≤ (K₀ / Real.log 2) * Real.log s := mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hlog
    have hmlo := mul_le_mul_of_nonneg_right hlo (mul_nonneg (show 0 ≤ s by linarith) hH)
    have hmhi := mul_le_mul_of_nonneg_right hhi (mul_nonneg (show 0 ≤ s by linarith) hH)
    have h1 := lowerAuxiliaryError_initial_shift_lower s hs hs3'
    have h2 := lowerAuxiliaryError_initial_shift_upper s hs hs3'
    change upperAuxiliaryError (s - 1) ≤ K₀ * s * lowerAuxiliaryError s at h2
    constructor <;> nlinarith
end Chen.LinearSieve
end

-- AuxiliaryWeightDerivative
section
open Set MeasureTheory
namespace Chen.LinearSieve
theorem hasDerivAt_childAuxiliaryWeight (δ t : ℝ) (ht : 1 < t) :
    HasDerivAt (childAuxiliaryWeight δ)
      (childAuxiliaryWeight δ t * (δ / t + (1 - δ) / (t - 1))) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have hr : 0 < t / (t - 1) := div_pos (by linarith) (by linarith)
  have hd := (((hasDerivAt_id t).div ((hasDerivAt_id t).sub_const 1) ht1).rpow_const
    (p := δ) (Or.inl hr.ne')).mul ((hasDerivAt_id t).sub_const 1)
  apply hd.congr_deriv
  dsimp only [id_eq, Pi.div_apply, childAuxiliaryWeight]
  rw [Real.rpow_sub hr, Real.rpow_one]
  field_simp
  ring
theorem hasDerivWithinAt_childAuxiliaryWeight_shift_left
    (δ t S : ℝ) (H : ℝ → ℝ) (ht : 1 < t)
    (hH : HasDerivWithinAt H (-(S + 2 * H (t - 1)) / (t - 1)) (Iio (t - 1)) (t - 1)) :
    HasDerivWithinAt (fun t => childAuxiliaryWeight δ t * H (t - 1))
      (-(childAuxiliaryWeight δ t / (t - 1) *
        (S + H (t - 1) * (1 + δ / t)))) (Iio t) t := by
  have hm : MapsTo (fun x : ℝ => x - 1) (Iio t) (Iio (t - 1)) := by
    intro x hx
    change x - 1 < t - 1
    exact sub_lt_sub_right hx 1
  have hh := hH.comp t ((hasDerivAt_id t).sub_const 1).hasDerivWithinAt hm
  have hd := (hasDerivAt_childAuxiliaryWeight δ t ht).hasDerivWithinAt.mul hh
  apply hd.congr_deriv
  dsimp only [Function.comp_def, id_eq]
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  field_simp
  ring
noncomputable def auxiliaryPrimeSlope (δ : ℝ) (H S : ℝ → ℝ) (D t : ℝ) : ℝ :=
  childAuxiliaryWeight δ (sieveParameter D t) / (sieveParameter D t - 1) *
    (S (sieveParameter D t - 1) + H (sieveParameter D t - 1) *
      (1 + δ / sieveParameter D t)) * (Real.log D * logSieveKernel t)
theorem hasDerivWithinAt_auxiliaryPrimeWeight_right
    (δ D t : ℝ) (H S : ℝ → ℝ) (hD : 1 < D) (ht : 1 < t)
    (hs : 1 < sieveParameter D t)
    (hH : HasDerivWithinAt H
      (-(S (sieveParameter D t - 1) + 2 * H (sieveParameter D t - 1)) /
        (sieveParameter D t - 1)) (Iio (sieveParameter D t - 1)) (sieveParameter D t - 1)) :
    HasDerivWithinAt (fun t => childAuxiliaryWeight δ (sieveParameter D t) *
        H (sieveParameter D t - 1)) (auxiliaryPrimeSlope δ H S D t) (Ioi t) t := by
  have hm : MapsTo (sieveParameter D) (Ioi t) (Iio (sieveParameter D t)) := by
    intro x hx
    change sieveParameter D x < sieveParameter D t
    exact div_lt_div_of_pos_left (Real.log_pos hD) (Real.log_pos ht)
      (Real.log_lt_log (by linarith) hx)
  have hh := (hasDerivWithinAt_childAuxiliaryWeight_shift_left δ (sieveParameter D t)
    (S (sieveParameter D t - 1)) H hs hH).comp t
      (hasDerivAt_sieveParameter D t ht).hasDerivWithinAt hm
  convert! hh using 1
  dsimp [auxiliaryPrimeSlope]
  ring
theorem integrableOn_auxiliaryPrimeSlope (δ D w z a : ℝ) (H S : ℝ → ℝ)
    (hD : 1 < D) (hw : 2 ≤ w) (ha : 0 ≤ a) (hs : a + 1 < sieveParameter D z)
    (hH : ContinuousOn H (Ioi a))
    (hS : IntegrableOn (fun t => S (sieveParameter D t - 1)) (Icc w z)) :
    IntegrableOn (auxiliaryPrimeSlope δ H S D) (Icc w z) := by
  have hu := continuousOn_sieveParameter D w z hw
  have hu1 : ContinuousOn (fun t => sieveParameter D t - 1) (Icc w z) :=
    hu.sub continuousOn_const
  have hpos : ∀ t ∈ Icc w z, a + 1 < sieveParameter D t :=
    fun t ht => hs.trans_le (sieveParameter_mem_Icc hD hw ht).1
  have huc : ∀ t ∈ Icc w z, 1 < sieveParameter D t := by
    intro t ht
    linarith [hpos t ht]
  have hfc := hH.comp hu1 (fun t ht => by change a < sieveParameter D t - 1; linarith [hpos t ht])
  have hscale : ContinuousOn (fun t => 1 + δ / sieveParameter D t) (Icc w z) :=
    continuousOn_const.add (continuousOn_const.div hu (fun t ht => by linarith [huc t ht]))
  have hi := hS.add (hfc.mul hscale).integrableOn_Icc
  have hfactor : ContinuousOn (fun t => childAuxiliaryWeight δ (sieveParameter D t) /
      (sieveParameter D t - 1) * (Real.log D * logSieveKernel t)) (Icc w z) :=
    (((continuousOn_childAuxiliaryWeight δ).comp hu huc).div hu1
      (fun t ht => by linarith [huc t ht])).mul
        (continuousOn_const.mul (continuousOn_logSieveKernel w z hw))
  apply (hi.mul_continuousOn hfactor isCompact_Icc).congr_fun _ measurableSet_Icc
  intro t _
  dsimp [auxiliaryPrimeSlope]
  ring
end Chen.LinearSieve
end

-- BuchstabRight
section
open Finset MeasureTheory Set
namespace Chen.LinearSieve
theorem weighted_buchstab_partial_summation_of_hasDeriv_right [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ w : ℝ, ∀ z : ℕ, 2 ≤ w → w ≤ z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ f g : ℝ → ℝ, ContinuousOn f (Icc w (z : ℝ)) →
        (∀ t ∈ Ioo w (z : ℝ), HasDerivWithinAt f (g t) (Ioi t) t) →
        IntegrableOn g (Icc w (z : ℝ)) →
        (∀ t ∈ Icc w (z : ℝ), 0 ≤ f t) →
        (∀ t ∈ Icc w (z : ℝ), 0 ≤ g t) →
        (∀ t ∈ Icc w (z : ℝ), f t * Real.log z ≤ f z * Real.log t) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z, f p * buchstabCoefficient P z p) ≤
          Real.log z * (∫ t in Ioc w (z : ℝ), f t * logSieveKernel t) +
            2 * K * f z / Real.log w := (Fact.out : PrimeEstimates).2.1
end Chen.LinearSieve
end

-- AuxiliaryMajorant
section
open Finset Set
namespace Chen.LinearSieve
theorem upperContinuousError_le_mul_auxiliary (s : ℝ) (hs : 1 < s) :
    upperContinuousError s ≤ s * upperAuxiliaryError s := by
  have hs0 : s ≠ 0 := by linarith
  rw [upperAuxiliaryError, mul_div_cancel₀ _ hs0]
  have h := (lowerContinuousError_bounds _ (le_max_right (s - 1) 2)).1
  linarith
theorem lowerContinuousError_le_mul_auxiliary (s : ℝ) (hs : 2 ≤ s) :
    lowerContinuousError s ≤ s * lowerAuxiliaryError s := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · rw [lowerContinuousError_two, lowerAuxiliaryError_initial 2 le_rfl]
    norm_num
    linarith [linearSieveInitialConstant_ge_three]
  · have hs0 : s ≠ 0 := by linarith
    rw [lowerAuxiliaryError, if_neg (not_le.mpr hs2), mul_div_cancel₀ _ hs0]
    have h := (upperContinuousError_bounds (s - 1) (by linarith)).1
    linarith
theorem upperContinuousPartial_le_error (N : ℕ) (s : ℝ) (hs : 1 < s) :
    upperContinuousPartial N s ≤ upperContinuousError s := by
  exact (summable_odd_rosserContinuousTerm s hs).sum_le_tsum (range (N + 1))
    (fun k _ => rosserContinuousTerm_nonneg _ s (by linarith))
theorem lowerContinuousPartial_le_error (N : ℕ) (s : ℝ) (hs : 2 ≤ s) :
    lowerContinuousPartial N s ≤ lowerContinuousError s := by
  exact (summable_even_rosserContinuousTerm s hs).sum_le_tsum (range N)
    (fun k _ => rosserContinuousTerm_nonneg _ s (by linarith))
theorem upperContinuousPartial_le_mul_auxiliary (N : ℕ) (s : ℝ) (hs : 1 < s) :
    upperContinuousPartial N s ≤ s * upperAuxiliaryError s :=
  (upperContinuousPartial_le_error N s hs).trans (upperContinuousError_le_mul_auxiliary s hs)
theorem lowerContinuousPartial_le_mul_auxiliary (N : ℕ) (s : ℝ) (hs : 2 ≤ s) :
    lowerContinuousPartial N s ≤ s * lowerAuxiliaryError s :=
  (lowerContinuousPartial_le_error N s hs).trans (lowerContinuousError_le_mul_auxiliary s hs)
end Chen.LinearSieve
end

-- ContinuousPartialLimits
section
open Filter Finset Set
open scoped Topology
namespace Chen.LinearSieve
theorem tendsto_upperContinuousPartial (s : ℝ) (hs : 1 < s) :
    Tendsto (fun N => upperContinuousPartial N s) atTop (𝓝 (upperContinuousError s)) := by
  exact (summable_odd_rosserContinuousTerm s hs).hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
theorem tendsto_lowerContinuousPartial (s : ℝ) (hs : 2 ≤ s) :
    Tendsto (fun N => lowerContinuousPartial N s) atTop (𝓝 (lowerContinuousError s)) :=
  (summable_even_rosserContinuousTerm s hs).hasSum.tendsto_sum_nat
theorem partialLimits_antitoneOn_upperContinuousError : AntitoneOn upperContinuousError (Ioi 1) := by
  intro s hs t ht hst
  exact (summable_odd_rosserContinuousTerm t ht).tsum_le_tsum
    (fun N => antitoneOn_rosserContinuousTerm _ (show 0 < s by linarith [show 1 < s from hs])
      (show 0 < t by linarith [show 1 < t from ht]) hst)
    (summable_odd_rosserContinuousTerm s hs)
theorem partialLimits_antitoneOn_lowerContinuousError : AntitoneOn lowerContinuousError (Ici 2) := by
  intro s hs t ht hst
  exact (summable_even_rosserContinuousTerm t ht).tsum_le_tsum
    (fun N => antitoneOn_rosserContinuousTerm _ (show 0 < s by linarith [show 2 ≤ s from hs])
      (show 0 < t by linarith [show 2 ≤ t from ht]) hst)
    (summable_even_rosserContinuousTerm s hs)
end Chen.LinearSieve
end

-- ContinuousTermJunction
section
open MeasureTheory Set Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def rosserTermLeftSource (n : ℕ) (s : ℝ) : ℝ :=
  if rosserContinuousCutoff (n + 2) < s then rosserContinuousTerm (n + 1) (s - 1) else 0
theorem rosserTermLeftSource_nonneg (n : ℕ) (s : ℝ) :
    0 ≤ rosserTermLeftSource n s := by
  unfold rosserTermLeftSource
  split_ifs with hs
  · apply rosserContinuousTerm_nonneg
    linarith [(rosserContinuousCutoff_bounds (n + 2)).1]
  · exact le_rfl
theorem hasDerivWithinAt_mul_rosserContinuousTerm_left (n : ℕ) (s : ℝ) (hs : 0 < s) :
    HasDerivWithinAt (fun t => t * rosserContinuousTerm (n + 2) t)
      (-rosserTermLeftSource n s) (Iio s) s := by
  by_cases hc : rosserContinuousCutoff (n + 2) < s
  · simpa only [rosserTermLeftSource, if_pos hc] using
      (hasDerivAt_mul_rosserContinuousTerm n s hc).hasDerivWithinAt (s := Iio s)
  · have hsc : s ≤ rosserContinuousCutoff (n + 2) := le_of_not_gt hc
    simp only [rosserTermLeftSource, if_neg hc, neg_zero]
    apply (hasDerivWithinAt_const s (Iio s)
      (rosserContinuousCutoff (n + 2) *
        rosserContinuousTerm (n + 2) (rosserContinuousCutoff (n + 2)))).congr_of_eventuallyEq
    · filter_upwards [(eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht0 hts
      exact mul_rosserContinuousTerm_constant_below n t ht0 (hts.le.trans hsc)
    · exact mul_rosserContinuousTerm_constant_below n s hs hsc
theorem hasDerivWithinAt_rosserContinuousTerm_left (n : ℕ) (s : ℝ) (hs : 0 < s) :
    HasDerivWithinAt (rosserContinuousTerm (n + 2))
      (-(rosserTermLeftSource n s + rosserContinuousTerm (n + 2) s) / s) (Iio s) s := by
  have hquot := (hasDerivWithinAt_mul_rosserContinuousTerm_left n s hs).div
    (hasDerivAt_id s).hasDerivWithinAt hs.ne'
  have hderiv : (-rosserTermLeftSource n s * s -
      (s * rosserContinuousTerm (n + 2) s) * 1) / s ^ 2 =
      -(rosserTermLeftSource n s + rosserContinuousTerm (n + 2) s) / s := by
    field_simp
    ring
  dsimp only [id_eq] at hquot
  rw [hderiv] at hquot
  apply hquot.congr_of_eventuallyEq
  · filter_upwards [(eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds] with t ht
    exact (mul_div_cancel_left₀ _ ht.ne').symm
  · exact (mul_div_cancel_left₀ _ hs.ne').symm
theorem integrableOn_rosserTermLeftSource_comp (n : ℕ) (a b : ℝ) (u : ℝ → ℝ)
    (huc : ContinuousOn u (Icc a b)) (hum : Measurable u) :
    IntegrableOn (fun t => rosserTermLeftSource n (u t)) (Icc a b) := by
  let c := rosserContinuousCutoff (n + 2)
  have hc : 2 ≤ c := (rosserContinuousCutoff_bounds (n + 2)).1
  have hcont : ContinuousOn
      (fun t => rosserContinuousTerm (n + 1) (max (u t) c - 1)) (Icc a b) := by
    apply (continuousOn_rosserContinuousTerm (n + 1)).comp
      ((huc.sup continuousOn_const).sub continuousOn_const)
    intro t _
    change 0 < max (u t) c - 1
    linarith [le_max_right (u t) c]
  have hi : IntegrableOn ({t | c < u t}.indicator
      (fun t => rosserContinuousTerm (n + 1) (max (u t) c - 1))) (Icc a b) :=
    hcont.integrableOn_Icc.indicator (measurableSet_lt measurable_const hum)
  apply hi.congr_fun _ measurableSet_Icc
  intro t _
  by_cases ht : c < u t
  · simp only [indicator_of_mem (show t ∈ {t | c < u t} from ht), max_eq_left ht.le, rosserTermLeftSource,
      show rosserContinuousCutoff (n + 2) < u t from ht, if_true]
  · simp only [indicator_of_notMem (show t ∉ {t | c < u t} from ht), rosserTermLeftSource,
      show ¬rosserContinuousCutoff (n + 2) < u t from ht, if_false]
end Chen.LinearSieve
end

-- BuchstabTerm
section
open Finset MeasureTheory Set
namespace Chen.LinearSieve
noncomputable def rosserTermWeightSlope (n : ℕ) (D t : ℝ) : ℝ :=
  (rosserTermLeftSource n (sieveParameter D t - 1) +
    rosserContinuousTerm (n + 2) (sieveParameter D t - 1)) /
      (sieveParameter D t - 1) * (Real.log D * logSieveKernel t)
theorem hasDerivWithinAt_rosserTermWeight_right (n : ℕ) (D t : ℝ)
    (hD : 1 < D) (ht : 1 < t) (hs : 1 < sieveParameter D t) :
    HasDerivWithinAt (fun t => rosserContinuousTerm (n + 2) (sieveParameter D t - 1))
      (rosserTermWeightSlope n D t) (Ioi t) t := by
  have hm : MapsTo (fun x => sieveParameter D x - 1) (Ioi t)
      (Iio (sieveParameter D t - 1)) := by
    intro x hx
    change sieveParameter D x - 1 < sieveParameter D t - 1
    apply sub_lt_sub_right
    exact div_lt_div_of_pos_left (Real.log_pos hD) (Real.log_pos ht)
      (Real.log_lt_log (by linarith) hx)
  have hh := (hasDerivWithinAt_rosserContinuousTerm_left n _ (sub_pos.mpr hs)).comp t
    ((hasDerivAt_sieveParameter D t ht).sub_const 1).hasDerivWithinAt hm
  convert! hh using 1
  dsimp [rosserTermWeightSlope]
  ring
theorem integrableOn_rosserTermWeightSlope (n : ℕ) (D w z : ℝ)
    (hD : 1 < D) (hw : 2 ≤ w) (hs : 1 < sieveParameter D z) :
    IntegrableOn (rosserTermWeightSlope n D) (Icc w z) := by
  have hc : ContinuousOn (fun t => sieveParameter D t - 1) (Icc w z) :=
    (continuousOn_sieveParameter D w z hw).sub continuousOn_const
  have hpos : ∀ t ∈ Icc w z, 0 < sieveParameter D t - 1 := by
    intro t ht
    linarith [(sieveParameter_mem_Icc hD hw ht).1]
  have hfc := (continuousOn_rosserContinuousTerm (n + 2)).comp hc hpos
  have hum : Measurable (fun t => sieveParameter D t - 1) := by
    unfold sieveParameter
    fun_prop
  have hi := (integrableOn_rosserTermLeftSource_comp n w z _ hc hum).add hfc.integrableOn_Icc
  have hfactor : ContinuousOn
      (fun t => (1 / (sieveParameter D t - 1)) * (Real.log D * logSieveKernel t)) (Icc w z) :=
    (continuousOn_const.div hc (fun t ht => (hpos t ht).ne')).mul
      (continuousOn_const.mul (continuousOn_logSieveKernel w z hw))
  apply (hi.mul_continuousOn hfactor isCompact_Icc).congr_fun _ measurableSet_Icc
  intro t _
  dsimp [rosserTermWeightSlope]
  ring
theorem rosserTermWeightSlope_nonneg (n : ℕ) (D t : ℝ)
    (hD : 1 < D) (ht : 1 < t) (hs : 1 < sieveParameter D t) :
    0 ≤ rosserTermWeightSlope n D t := by
  have hsource := rosserTermLeftSource_nonneg n (sieveParameter D t - 1)
  have hf := rosserContinuousTerm_nonneg (n + 2) _ (sub_pos.mpr hs)
  have hlog := (Real.log_pos hD).le
  have ht0 : 0 < t := zero_lt_one.trans ht
  unfold rosserTermWeightSlope logSieveKernel
  positivity
theorem weighted_buchstab_rosserTerm_parameter_bound [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ D w : ℝ, ∀ z : ℕ,
      1 < D → 2 ≤ w → w ≤ z → 1 < sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
          rosserContinuousTerm (n + 2) (sieveParameter D p - 1) * buchstabCoefficient P z p) ≤
          (1 / sieveParameter D z) * (∫ s in Ioc (sieveParameter D z) (sieveParameter D w),
            rosserContinuousTerm (n + 2) (s - 1)) +
              2 * K * rosserContinuousTerm (n + 2) (sieveParameter D z - 1) / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_partial_summation_of_hasDeriv_right
  refine ⟨K, hK, ?_⟩
  intro n D w z hD hw hwz hs P hP hodd
  have hpos : ∀ t ∈ Icc w (z : ℝ), 1 < sieveParameter D t :=
    fun t ht => hs.trans_le (sieveParameter_mem_Icc hD hw ht).1
  have hHc : ContinuousOn (fun s => rosserContinuousTerm (n + 2) (s - 1))
      (Icc (sieveParameter D z) (sieveParameter D w)) :=
    (continuousOn_shift_rosserContinuousTerm (n + 2)).mono
      (fun _ ht => hs.trans_le ht.1)
  have hfc := hHc.comp (continuousOn_sieveParameter D w z hw)
    (fun t ht => sieveParameter_mem_Icc hD hw ht)
  have hshape := (antitoneOn_mul_shift_rosserContinuousTerm (n + 2)).mono
    (show Icc (sieveParameter D z) (sieveParameter D w) ⊆ Ioi 1 from
      fun _ ht => hs.trans_le ht.1)
  have h := hb w z hw hwz P hP hodd _ (rosserTermWeightSlope n D) hfc
    (fun t ht => hasDerivWithinAt_rosserTermWeight_right n D t hD
      (by linarith [ht.1]) (hpos t ⟨ht.1.le, ht.2.le⟩))
    (integrableOn_rosserTermWeightSlope n D w z hD hw hs)
    (fun t ht => rosserContinuousTerm_nonneg (n + 2) _ (sub_pos.mpr (hpos t ht)))
    (fun t ht => rosserTermWeightSlope_nonneg n D t hD (by linarith [ht.1]) (hpos t ht))
    (sieveParameter_weight_log_growth D w z hD hw hwz _ hshape)
  dsimp only [Function.comp_def] at h
  rwa [integral_sieveParameter_substitution D w z hD hw hwz _ hHc] at h
theorem integral_shift_rosserContinuousTerm (n : ℕ) (s b : ℝ)
    (hs : rosserContinuousCutoff (n + 2) ≤ s) (hsb : s ≤ b) :
    (∫ t in s..b, rosserContinuousTerm (n + 1) (t - 1)) =
      s * rosserContinuousTerm (n + 2) s - b * rosserContinuousTerm (n + 2) b := by
  have hc := (rosserContinuousCutoff_bounds (n + 2)).1
  have hcont := (continuousOn_shift_rosserContinuousTerm (n + 1)).mono
    (show Icc s b ⊆ Ioi 1 from fun t ht => by change 1 < t; linarith [ht.1])
  have hi : IntervalIntegrable (fun t => rosserContinuousTerm (n + 1) (t - 1)) volume s b := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hsb] using hcont
  have hf : ContinuousOn (fun t => t * rosserContinuousTerm (n + 2) t) (Icc s b) :=
    continuousOn_id.mul ((continuousOn_rosserContinuousTerm (n + 2)).mono
      (fun t ht => by change 0 < t; linarith [ht.1]))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hsb hf
    (fun t ht => hasDerivAt_mul_rosserContinuousTerm n t (hs.trans_lt ht.1)) hi.neg
  rw [intervalIntegral.integral_neg] at h
  linarith
theorem parameter_integral_shift_rosserContinuousTerm_le (n : ℕ) (s b : ℝ)
    (hs : rosserContinuousCutoff (n + 2) ≤ s) (hsb : s ≤ b) :
    (1 / s) * (∫ t in Ioc s b, rosserContinuousTerm (n + 1) (t - 1)) ≤
      rosserContinuousTerm (n + 2) s := by
  have hc := (rosserContinuousCutoff_bounds (n + 2)).1
  have hs0 : 0 < s := by linarith
  have hb0 : 0 < b := hs0.trans_le hsb
  have hn := mul_nonneg hb0.le (rosserContinuousTerm_nonneg (n + 2) b hb0)
  rw [← intervalIntegral.integral_of_le hsb, integral_shift_rosserContinuousTerm n s b hs hsb,
    one_div, ← div_eq_inv_mul, div_le_iff₀ hs0]
  nlinarith
theorem weighted_buchstab_rosserTerm_bound [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ D w : ℝ, ∀ z : ℕ,
      1 < D → 2 ≤ w → w ≤ z → rosserContinuousCutoff (n + 3) ≤ sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
          rosserContinuousTerm (n + 2) (sieveParameter D p - 1) * buchstabCoefficient P z p) ≤
          rosserContinuousTerm (n + 3) (sieveParameter D z) +
            2 * K * rosserContinuousTerm (n + 2) (sieveParameter D z - 1) / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_rosserTerm_parameter_bound
  refine ⟨K, hK, ?_⟩
  intro n D w z hD hw hwz hs P hP hodd
  have hs1 : 1 < sieveParameter D z := by
    linarith [(rosserContinuousCutoff_bounds (n + 3)).1]
  apply (hb n D w z hD hw hwz hs1 P hP hodd).trans
  apply _root_.add_le_add _ le_rfl
  exact parameter_integral_shift_rosserContinuousTerm_le (n + 1) _ _ hs
    (sieveParameter_mem_Icc hD hw ⟨hwz, le_rfl⟩).2
end Chen.LinearSieve
end

-- BuchstabFirstTerm
section
open Finset MeasureTheory Set Filter
open scoped Topology
namespace Chen.LinearSieve
theorem hasDerivWithinAt_firstContinuousTerm_left (s : ℝ) (hs : 0 < s) :
    HasDerivWithinAt (rosserContinuousTerm 1)
      (if s ≤ 3 then -3 / s ^ 2 else 0) (Iio s) s := by
  by_cases hs3 : s ≤ 3
  · rw [if_pos hs3]
    have hd : HasDerivAt (fun t : ℝ => 3 / t - 1) (-3 / s ^ 2) s := by
      convert! ((hasDerivAt_const s (3 : ℝ)).fun_div (hasDerivAt_id s) hs.ne').sub_const 1 using 1
      simp
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [(eventually_gt_nhds hs).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ht0 hts
      rw [rosserContinuousTerm_one t ht0, max_eq_left (by linarith [show t < s from hts])]
      field_simp
    · rw [rosserContinuousTerm_one s hs, max_eq_left (by linarith)]
      field_simp
  · rw [if_neg hs3]
    have h3s : 3 < s := lt_of_not_ge hs3
    apply (hasDerivWithinAt_const s (Iio s) (0 : ℝ)).congr_of_eventuallyEq
    · filter_upwards [(eventually_gt_nhds h3s).filter_mono nhdsWithin_le_nhds] with t ht
      exact rosserContinuousTerm_eq_zero 1 t (by norm_num; exact ht.le)
    · exact rosserContinuousTerm_eq_zero 1 s (by norm_num; exact h3s.le)
noncomputable def firstContinuousTermWeightSlope (D t : ℝ) : ℝ :=
  if sieveParameter D t - 1 ≤ 3 then
    3 / (sieveParameter D t - 1) ^ 2 * (Real.log D * logSieveKernel t) else 0
theorem hasDerivWithinAt_firstContinuousTermWeight_right (D t : ℝ)
    (hD : 1 < D) (ht : 1 < t) (hs : 1 < sieveParameter D t) :
    HasDerivWithinAt (fun t => rosserContinuousTerm 1 (sieveParameter D t - 1))
      (firstContinuousTermWeightSlope D t) (Ioi t) t := by
  have hm : MapsTo (fun x => sieveParameter D x - 1) (Ioi t)
      (Iio (sieveParameter D t - 1)) := by
    intro x hx
    change sieveParameter D x - 1 < sieveParameter D t - 1
    apply sub_lt_sub_right
    exact div_lt_div_of_pos_left (Real.log_pos hD) (Real.log_pos ht)
      (Real.log_lt_log (by linarith) hx)
  have hh := (hasDerivWithinAt_firstContinuousTerm_left _ (sub_pos.mpr hs)).comp t
    ((hasDerivAt_sieveParameter D t ht).sub_const 1).hasDerivWithinAt hm
  convert! hh using 1
  unfold firstContinuousTermWeightSlope
  split_ifs <;> ring
theorem integrableOn_firstContinuousTermWeightSlope (D w z : ℝ)
    (hD : 1 < D) (hw : 2 ≤ w) (hs : 1 < sieveParameter D z) :
    IntegrableOn (firstContinuousTermWeightSlope D) (Icc w z) := by
  have hc : ContinuousOn (fun t => sieveParameter D t - 1) (Icc w z) :=
    (continuousOn_sieveParameter D w z hw).sub continuousOn_const
  have hpos : ∀ t ∈ Icc w z, 0 < sieveParameter D t - 1 := by
    intro t ht
    linarith [(sieveParameter_mem_Icc hD hw ht).1]
  have hum : Measurable (fun t => sieveParameter D t - 1) := by
    unfold sieveParameter
    fun_prop
  have hcont : ContinuousOn (fun t => 3 / (sieveParameter D t - 1) ^ 2 *
      (Real.log D * logSieveKernel t)) (Icc w z) :=
    (continuousOn_const.div (hc.pow 2) (fun t ht => pow_ne_zero _ (hpos t ht).ne')).mul
      (continuousOn_const.mul (continuousOn_logSieveKernel w z hw))
  have hi : IntegrableOn ({t | sieveParameter D t - 1 ≤ 3}.indicator
      (fun t => 3 / (sieveParameter D t - 1) ^ 2 * (Real.log D * logSieveKernel t)))
      (Icc w z) := hcont.integrableOn_Icc.indicator (measurableSet_le hum measurable_const)
  apply hi.congr_fun _ measurableSet_Icc
  intro t _
  by_cases ht : sieveParameter D t - 1 ≤ 3
  · rw [indicator_of_mem (show t ∈ {t | sieveParameter D t - 1 ≤ 3} from ht)]
    simp only [firstContinuousTermWeightSlope, if_pos ht]
  · rw [indicator_of_notMem (show t ∉ {t | sieveParameter D t - 1 ≤ 3} from ht)]
    simp only [firstContinuousTermWeightSlope, if_neg ht]
theorem firstContinuousTermWeightSlope_nonneg (D t : ℝ) (hD : 1 < D) (ht : 1 < t) :
    0 ≤ firstContinuousTermWeightSlope D t := by
  have hlog := (Real.log_pos hD).le
  have ht0 : 0 < t := zero_lt_one.trans ht
  unfold firstContinuousTermWeightSlope logSieveKernel
  split_ifs <;> positivity
theorem weighted_buchstab_firstContinuousTerm_bound [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ D w : ℝ, ∀ z : ℕ,
      1 < D → 2 ≤ w → w ≤ z → 2 ≤ sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
          rosserContinuousTerm 1 (sieveParameter D p - 1) * buchstabCoefficient P z p) ≤
          rosserContinuousTerm 2 (sieveParameter D z) +
            2 * K * rosserContinuousTerm 1 (sieveParameter D z - 1) / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_partial_summation_of_hasDeriv_right
  refine ⟨K, hK, ?_⟩
  intro D w z hD hw hwz hs P hP hodd
  have hs1 : 1 < sieveParameter D z := by linarith
  have hpos : ∀ t ∈ Icc w (z : ℝ), 1 < sieveParameter D t :=
    fun t ht => hs1.trans_le (sieveParameter_mem_Icc hD hw ht).1
  have hHc : ContinuousOn (fun s => rosserContinuousTerm 1 (s - 1))
      (Icc (sieveParameter D z) (sieveParameter D w)) :=
    (continuousOn_shift_rosserContinuousTerm 1).mono (fun _ ht => hs1.trans_le ht.1)
  have hfc := hHc.comp (continuousOn_sieveParameter D w z hw)
    (fun t ht => sieveParameter_mem_Icc hD hw ht)
  have hshape := (antitoneOn_mul_shift_rosserContinuousTerm 1).mono
    (show Icc (sieveParameter D z) (sieveParameter D w) ⊆ Ioi 1 from
      fun _ ht => hs1.trans_le ht.1)
  have h := hb w z hw hwz P hP hodd _ (firstContinuousTermWeightSlope D) hfc
    (fun t ht => hasDerivWithinAt_firstContinuousTermWeight_right D t hD
      (by linarith [ht.1]) (hpos t ⟨ht.1.le, ht.2.le⟩))
    (integrableOn_firstContinuousTermWeightSlope D w z hD hw hs1)
    (fun t ht => rosserContinuousTerm_nonneg 1 _ (sub_pos.mpr (hpos t ht)))
    (fun t ht => firstContinuousTermWeightSlope_nonneg D t hD (by linarith [ht.1]))
    (sieveParameter_weight_log_growth D w z hD hw hwz _ hshape)
  dsimp only [Function.comp_def] at h
  rw [integral_sieveParameter_substitution D w z hD hw hwz _ hHc] at h
  apply h.trans
  apply _root_.add_le_add _ le_rfl
  apply parameter_integral_shift_rosserContinuousTerm_le 0
  · simpa [rosserContinuousCutoff] using hs
  · exact (sieveParameter_mem_Icc hD hw ⟨hwz, le_rfl⟩).2
theorem weighted_buchstab_allContinuousTerms_bound [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ D w : ℝ, ∀ z : ℕ,
      1 < D → 2 ≤ w → w ≤ z → rosserContinuousCutoff (n + 2) ≤ sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
          rosserContinuousTerm (n + 1) (sieveParameter D p - 1) * buchstabCoefficient P z p) ≤
          rosserContinuousTerm (n + 2) (sieveParameter D z) +
            2 * K * rosserContinuousTerm (n + 1) (sieveParameter D z - 1) / Real.log w := by
  obtain ⟨K₁, hK₁, hb₁⟩ := weighted_buchstab_firstContinuousTerm_bound
  obtain ⟨K₂, hK₂, hb₂⟩ := weighted_buchstab_rosserTerm_bound
  refine ⟨K₁ + K₂, add_pos hK₁ hK₂, ?_⟩
  intro n D w z hD hw hwz hs P hP hodd
  have hs0 : 0 < sieveParameter D z - 1 := by
    linarith [(rosserContinuousCutoff_bounds (n + 2)).1]
  have hf := rosserContinuousTerm_nonneg (n + 1) _ hs0
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  cases n with
  | zero =>
    have hs2 : 2 ≤ sieveParameter D z := by simpa [rosserContinuousCutoff] using hs
    apply (hb₁ D w z hD hw hwz hs2 P hP hodd).trans
    gcongr
    linarith
  | succ n =>
    apply (hb₂ n D w z hD hw hwz hs P hP hodd).trans
    gcongr
    linarith
end Chen.LinearSieve
end

-- BuchstabPartials
section
open Finset Set
namespace Chen.LinearSieve
theorem upperContinuousPartial_eq_tail (N : ℕ) (s : ℝ) (hs : 3 ≤ s) :
    upperContinuousPartial N s = ∑ k ∈ range N, rosserContinuousTerm (2 * k + 3) s := by
  rw [upperContinuousPartial, sum_range_succ']
  have hf : rosserContinuousTerm 1 s = 0 := rosserContinuousTerm_eq_zero 1 s (by norm_num; exact hs)
  simp only [mul_zero, zero_add, hf, add_zero]
  apply sum_congr rfl
  intro k _
  congr 1
theorem weighted_buchstab_upperContinuousPartial [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∀ D w : ℝ, ∀ z : ℕ,
      1 < D → 2 ≤ w → w ≤ z → 2 ≤ sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
          upperContinuousPartial N (sieveParameter D p - 1) * buchstabCoefficient P z p) ≤
        lowerContinuousPartial (N + 1) (sieveParameter D z) +
          2 * K * upperContinuousPartial N (sieveParameter D z - 1) / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_allContinuousTerms_bound
  refine ⟨K, hK, ?_⟩
  intro N D w z hD hw hwz hs P hP hodd
  calc
    _ = ∑ k ∈ range (N + 1), ∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
        rosserContinuousTerm (2 * k + 1) (sieveParameter D p - 1) * buchstabCoefficient P z p := by
      simp only [upperContinuousPartial, sum_mul]
      rw [sum_comm]
    _ ≤ ∑ k ∈ range (N + 1), (rosserContinuousTerm (2 * k + 2) (sieveParameter D z) +
        2 * K * rosserContinuousTerm (2 * k + 1) (sieveParameter D z - 1) / Real.log w) := by
      apply sum_le_sum
      intro k _
      apply hb (2 * k) D w z hD hw hwz _ P hP hodd
      simpa [rosserContinuousCutoff, Nat.even_add, Nat.even_mul] using hs
    _ = _ := by
      simp only [sum_add_distrib, lowerContinuousPartial, upperContinuousPartial,
        ← sum_div, ← mul_sum]
theorem weighted_buchstab_lowerContinuousPartial [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∀ D w : ℝ, ∀ z : ℕ,
      1 < D → 2 ≤ w → w ≤ z → 3 ≤ sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
          lowerContinuousPartial N (sieveParameter D p - 1) * buchstabCoefficient P z p) ≤
        upperContinuousPartial N (sieveParameter D z) +
          2 * K * lowerContinuousPartial N (sieveParameter D z - 1) / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_allContinuousTerms_bound
  refine ⟨K, hK, ?_⟩
  intro N D w z hD hw hwz hs P hP hodd
  calc
    _ = ∑ k ∈ range N, ∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
        rosserContinuousTerm (2 * k + 2) (sieveParameter D p - 1) * buchstabCoefficient P z p := by
      simp only [lowerContinuousPartial, sum_mul]
      rw [sum_comm]
    _ ≤ ∑ k ∈ range N, (rosserContinuousTerm (2 * k + 3) (sieveParameter D z) +
        2 * K * rosserContinuousTerm (2 * k + 2) (sieveParameter D z - 1) / Real.log w) := by
      apply sum_le_sum
      intro k _
      convert! hb (2 * k + 1) D w z hD hw hwz (by
        simpa [rosserContinuousCutoff, Nat.even_add, Nat.even_mul] using hs) P hP hodd using 1
    _ = _ := by
      rw [upperContinuousPartial_eq_tail N _ hs]
      simp only [sum_add_distrib, lowerContinuousPartial, ← sum_div, ← mul_sum]
theorem weighted_buchstab_upperContinuousPartial_auxiliary [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∀ D w : ℝ, ∀ z : ℕ,
      1 < D → 2 ≤ w → w ≤ z → 2 < sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
          upperContinuousPartial N (sieveParameter D p - 1) * buchstabCoefficient P z p) ≤
        lowerContinuousPartial (N + 1) (sieveParameter D z) +
          2 * K * ((sieveParameter D z - 1) * upperAuxiliaryError (sieveParameter D z - 1)) /
            Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_upperContinuousPartial
  refine ⟨K, hK, ?_⟩
  intro N D w z hD hw hwz hs P hP hodd
  apply (hb N D w z hD hw hwz hs.le P hP hodd).trans
  apply _root_.add_le_add le_rfl
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (upperContinuousPartial_le_mul_auxiliary N _ (by linarith)) (by positivity))
      (Real.log_pos (by linarith)).le
theorem weighted_buchstab_lowerContinuousPartial_auxiliary [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∀ D w : ℝ, ∀ z : ℕ,
      1 < D → 2 ≤ w → w ≤ z → 3 ≤ sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
          lowerContinuousPartial N (sieveParameter D p - 1) * buchstabCoefficient P z p) ≤
        upperContinuousPartial N (sieveParameter D z) +
          2 * K * ((sieveParameter D z - 1) * lowerAuxiliaryError (sieveParameter D z - 1)) /
            Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_lowerContinuousPartial
  refine ⟨K, hK, ?_⟩
  intro N D w z hD hw hwz hs P hP hodd
  apply (hb N D w z hD hw hwz hs P hP hodd).trans
  apply _root_.add_le_add le_rfl
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (lowerContinuousPartial_le_mul_auxiliary N _ (by linarith)) (by positivity))
      (Real.log_pos (by linarith)).le
end Chen.LinearSieve
end

-- BuchstabErrors
section
open Filter Finset
open scoped Topology
namespace Chen.LinearSieve
theorem weighted_buchstab_lowerContinuousError_auxiliary [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ D w : ℝ, ∀ z : ℕ,
      1 < D → 2 ≤ w → w ≤ z → 3 ≤ sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∑ p ∈ Ioc ⌊w⌋₊ z, lowerContinuousError (sieveParameter D p - 1) * buchstabCoefficient P z p) ≤
        upperContinuousError (sieveParameter D z) +
          2 * K * ((sieveParameter D z - 1) * lowerAuxiliaryError (sieveParameter D z - 1)) / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_lowerContinuousPartial_auxiliary
  refine ⟨K, hK, ?_⟩
  intro D w z hD hw hwz hs P hP hodd
  have hchild : ∀ p ∈ Ioc ⌊w⌋₊ z, 2 ≤ sieveParameter D p - 1 := by
    intro p hp
    have hpw : w < (p : ℝ) := (Nat.floor_lt (by linarith : 0 ≤ w)).mp (mem_Ioc.mp hp).1
    have hpz : (p : ℝ) ≤ z := by exact_mod_cast (mem_Ioc.mp hp).2
    have ha := sieveParameter_antitone hD (show 1 < (p : ℝ) by linarith)
      (show 1 < (z : ℝ) by linarith) hpz
    linarith
  have hsum := tendsto_finsetSum (Ioc ⌊w⌋₊ z) (fun p hp =>
    (tendsto_lowerContinuousPartial (sieveParameter D p - 1) (hchild p hp)).mul_const (buchstabCoefficient P z p))
  have hmain := tendsto_upperContinuousPartial (sieveParameter D z) (by linarith)
  exact le_of_tendsto_of_tendsto hsum (hmain.add_const _) (Filter.Eventually.of_forall
    (fun N => hb N D w z hD hw hwz hs P hP hodd))
theorem weighted_buchstab_upperContinuousError_auxiliary [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ D w : ℝ, ∀ z : ℕ,
      1 < D → 2 ≤ w → w ≤ z → 2 < sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∑ p ∈ Ioc ⌊w⌋₊ z, upperContinuousError (sieveParameter D p - 1) * buchstabCoefficient P z p) ≤
        lowerContinuousError (sieveParameter D z) +
          2 * K * ((sieveParameter D z - 1) * upperAuxiliaryError (sieveParameter D z - 1)) / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_upperContinuousPartial_auxiliary
  refine ⟨K, hK, ?_⟩
  intro D w z hD hw hwz hs P hP hodd
  have hchild : ∀ p ∈ Ioc ⌊w⌋₊ z, 1 < sieveParameter D p - 1 := by
    intro p hp
    have hpw : w < (p : ℝ) := (Nat.floor_lt (by linarith : 0 ≤ w)).mp (mem_Ioc.mp hp).1
    have hpz : (p : ℝ) ≤ z := by exact_mod_cast (mem_Ioc.mp hp).2
    have ha := sieveParameter_antitone hD (show 1 < (p : ℝ) by linarith)
      (show 1 < (z : ℝ) by linarith) hpz
    linarith
  have hsum := tendsto_finsetSum (Ioc ⌊w⌋₊ z) (fun p hp =>
    (tendsto_upperContinuousPartial (sieveParameter D p - 1) (hchild p hp)).mul_const (buchstabCoefficient P z p))
  have hmain := (tendsto_lowerContinuousPartial (sieveParameter D z) hs.le).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto hsum (hmain.add_const _) (Filter.Eventually.of_forall
    (fun N => hb N D w z hD hw hwz hs P hP hodd))
end Chen.LinearSieve
end

-- RosserUpperTransport
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
theorem buchstabCoefficient_rescale (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z m p : ℕ) :
    buchstabCoefficient P z p =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        buchstabCoefficient P m p := by
  have hm0 := (primeDensity_sieveProduct_pos P hP hodd (m + 1)).ne'
  have hz0 := (primeDensity_sieveProduct_pos P hP hodd (z + 1)).ne'
  unfold buchstabCoefficient
  split_ifs
  · field_simp
  · ring
theorem rosserDefectPrefix_rescale (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (z m : ℕ) (upper : Bool) (D : ℝ) :
    rosserDefectPrefix P z upper D m =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        rosserDefectPrefix P m upper D m := by
  unfold rosserDefectPrefix
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  rw [buchstabCoefficient_rescale P hP hodd z m p]
  ring
theorem rosserDefectPrefix_upper_eq (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z m : ℕ) (D : ℝ) :
    rosserDefectPrefix P z true D m =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        rosserRelativeDefect P (m + 1) true D := by
  have h := rosserRelativeDefect_split P hP hodd m m le_rfl true D (by simp)
  simp only [Ioc_self, sum_empty, add_zero] at h
  rw [rosserDefectPrefix_rescale P hP hodd z m true D, ← h]
theorem rosserRelativeDefect_lower_stopped (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (p : ℕ) (D : ℝ) (hD : D ≤ (p : ℝ) ^ 2) :
    rosserRelativeDefect P p false D = 1 := by
  rw [rosserRelativeDefect_recursion P hP hodd, if_pos ⟨rfl, hD⟩]
theorem rosserRelativeDefect_upper_transport (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (m z : ℕ) (hmz : m ≤ z) (D : ℝ)
    (hstop : ∀ p ∈ Ioc m z, p ∈ P → D ≤ (p : ℝ) ^ 3) :
    rosserRelativeDefect P (z + 1) true D =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        (1 + rosserRelativeDefect P (m + 1) true D) - 1 := by
  rw [rosserRelativeDefect_split P hP hodd z m hmz true D (by simp),
    rosserDefectPrefix_upper_eq P hP hodd z m D]
  have htail : (∑ p ∈ Ioc m z, buchstabCoefficient P z p *
      rosserRelativeDefect P p (!true) (D / p)) =
        sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1) - 1 := by
    calc
      _ = ∑ p ∈ Ioc m z, buchstabCoefficient P z p := by
        apply sum_congr rfl
        intro p hp
        by_cases hpP : p ∈ P
        · have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hpP).pos
          have hlevel : D / p ≤ (p : ℝ) ^ 2 := by
            apply (div_le_iff₀ hp0).mpr
            nlinarith [hstop p hp hpP]
          rw [Bool.not_true, rosserRelativeDefect_lower_stopped P hP hodd p (D / p) hlevel, mul_one]
        · simp [buchstabCoefficient, hpP]
      _ = _ := sum_normalized_buchstab_mass P hP hodd m z hmz
  rw [htail]
  ring
theorem rosserRelativeDefect_upper_transport_of_cube (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (m z : ℕ) (hmz : m ≤ z) (D : ℝ) (hD : D ≤ ((m + 1 : ℕ) : ℝ) ^ 3) :
    rosserRelativeDefect P (z + 1) true D =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        (1 + rosserRelativeDefect P (m + 1) true D) - 1 := by
  apply rosserRelativeDefect_upper_transport P hP hodd m z hmz D
  intro p hp _
  apply hD.trans
  have hmp : ((m + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast (show m + 1 ≤ p by have := (mem_Ioc.mp hp).1; omega)
  gcongr
end Chen.LinearSieve
end

-- RosserCubeCutoff
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def rosserCubeCutoff (D : ℝ) : ℕ := ⌈D ^ ((3 : ℝ)⁻¹)⌉₊ - 1
theorem rosserCubeCutoff_cast (D : ℝ) (hD : 0 < D) :
    (rosserCubeCutoff D : ℝ) = (⌈D ^ ((3 : ℝ)⁻¹)⌉₊ : ℝ) - 1 := by
  have hr := Real.rpow_pos_of_pos hD ((3 : ℝ)⁻¹)
  have hc : 1 ≤ ⌈D ^ ((3 : ℝ)⁻¹)⌉₊ := by
    have h : 0 < ⌈D ^ ((3 : ℝ)⁻¹)⌉₊ := by rwa [Nat.lt_ceil, Nat.cast_zero]
    omega
  simp only [rosserCubeCutoff, Nat.cast_sub hc, Nat.cast_one]
theorem rosserCubeCutoff_root_bounds (D : ℝ) (hD : 0 < D) :
    D ^ ((3 : ℝ)⁻¹) - 1 ≤ (rosserCubeCutoff D : ℝ) ∧
      (rosserCubeCutoff D : ℝ) < D ^ ((3 : ℝ)⁻¹) := by
  rw [rosserCubeCutoff_cast D hD]
  have hle := Nat.le_ceil (D ^ ((3 : ℝ)⁻¹))
  have hlt := Nat.ceil_lt_add_one (Real.rpow_nonneg hD.le ((3 : ℝ)⁻¹))
  constructor <;> linarith
theorem rosserCubeCutoff_cube_bounds (D : ℝ) (hD : 0 < D) :
    (rosserCubeCutoff D : ℝ) ^ 3 < D ∧ D ≤ ((rosserCubeCutoff D + 1 : ℕ) : ℝ) ^ 3 := by
  have hr := rosserCubeCutoff_root_bounds D hD
  have heq : (D ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) = D :=
    Real.rpow_inv_natCast_pow hD.le (by norm_num)
  constructor
  · calc
      _ < (D ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) := by gcongr; exact hr.2
      _ = D := heq
  · have hc : D ^ ((3 : ℝ)⁻¹) ≤ ((rosserCubeCutoff D + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [hr.1]
    calc
      D = (D ^ ((3 : ℝ)⁻¹)) ^ (3 : ℕ) := heq.symm
      _ ≤ _ := by gcongr
theorem rosserCubeCutoff_tendsto : Tendsto rosserCubeCutoff atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hroot := tendsto_rpow_atTop (by norm_num : 0 < (3 : ℝ)⁻¹)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hroot.eventually (eventually_ge_atTop ((b : ℝ) + 1))] with D hD hroot
  have h := (rosserCubeCutoff_root_bounds D hD).1
  have hb : (b : ℝ) ≤ rosserCubeCutoff D := by linarith
  exact_mod_cast hb
theorem rosserCubeCutoff_div_root_tendsto :
    Tendsto (fun D : ℝ => (rosserCubeCutoff D : ℝ) / D ^ ((3 : ℝ)⁻¹)) atTop (𝓝 1) := by
  have hroot := tendsto_rpow_atTop (by norm_num : 0 < (3 : ℝ)⁻¹)
  have hc := tendsto_nat_ceil_div_atTop.comp hroot
  have hi := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hroot
  have h := hc.sub hi
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with D hD
  rw [rosserCubeCutoff_cast D hD, sub_div]
  rfl
theorem log_rosserCubeCutoff_div_log_tendsto :
    Tendsto (fun D : ℝ => Real.log (rosserCubeCutoff D) / Real.log D) atTop (𝓝 ((3 : ℝ)⁻¹)) := by
  have hr : Tendsto (fun D : ℝ => Real.log ((rosserCubeCutoff D : ℝ) / D ^ ((3 : ℝ)⁻¹)))
      atTop (𝓝 0) := by
    simpa only [Real.log_one] using rosserCubeCutoff_div_root_tendsto.log one_ne_zero
  have hsmall := hr.div_atTop Real.tendsto_log_atTop
  have hlim := (tendsto_const_nhds (x := (3 : ℝ)⁻¹)).add hsmall
  simp only [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    rosserCubeCutoff_tendsto.eventually (eventually_ge_atTop 2)] with D hD hm
  have hm0 : (0 : ℝ) < rosserCubeCutoff D := by exact_mod_cast (show 0 < rosserCubeCutoff D by omega)
  have hD0 : 0 < D := by linarith
  have hl0 := (Real.log_pos hD).ne'
  rw [Real.log_div hm0.ne' (Real.rpow_pos_of_pos hD0 _).ne', Real.log_rpow hD0]
  field_simp
  ring
theorem sieveParameter_rosserCubeCutoff_tendsto :
    Tendsto (fun D : ℝ => sieveParameter D (rosserCubeCutoff D)) atTop (𝓝 3) := by
  have h := log_rosserCubeCutoff_div_log_tendsto.inv₀ (by norm_num)
  simpa only [inv_div, inv_inv, sieveParameter] using h
theorem sieveParameter_rosserCubeCutoff_gt_three (D : ℝ) (hD : 1 < D)
    (hm : 2 ≤ rosserCubeCutoff D) : 3 < sieveParameter D (rosserCubeCutoff D) := by
  have hm1 : (1 : ℝ) < rosserCubeCutoff D := by exact_mod_cast (show 1 < rosserCubeCutoff D by omega)
  have hm0 : (0 : ℝ) < rosserCubeCutoff D := by linarith
  have hcube := (rosserCubeCutoff_cube_bounds D (by linarith)).1
  have hl := Real.log_lt_log (pow_pos hm0 3) hcube
  rw [Real.log_pow] at hl
  unfold sieveParameter
  apply (lt_div_iff₀ (Real.log_pos hm1)).mpr
  norm_num at hl ⊢
  exact hl
end Chen.LinearSieve
end

-- RosserStoppingMass
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
noncomputable def rosserStoppingMass (P : Finset ℕ) : ℕ → ℕ → Bool → ℝ → ℝ
  | 0, z, upper, D =>
      if upper = false ∧ D ≤ (z : ℝ) ^ 2 then sieveProduct P primeDensity z else 0
  | n + 1, z, upper, D =>
      if upper = false ∧ D ≤ (z : ℝ) ^ 2 then 0 else
        ∑ p : Fin z, if (p : ℕ) ∈ P then
          primeDensity p * rosserStoppingMass P n p (!upper) (D / p) else 0
theorem rosserStoppingMass_nonneg (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (n z : ℕ) (upper : Bool) (D : ℝ) : 0 ≤ rosserStoppingMass P n z upper D := by
  induction n generalizing z upper D with
  | zero =>
    rw [rosserStoppingMass]
    split_ifs
    · exact (primeDensity_sieveProduct_pos P hP hodd z).le
    · exact le_rfl
  | succ n ih =>
    rw [rosserStoppingMass]
    split_ifs
    · exact le_rfl
    · apply sum_nonneg
      intro p _
      split_ifs with hp
      · exact mul_nonneg (primeDensity_bounds (hP p hp) (hodd p hp)).1 (ih _ _ _)
      · exact le_rfl
theorem rosserStoppingMass_eq_zero_of_level (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n z : ℕ) (upper : Bool) (D : ℝ)
    (hD : (z : ℝ) ^ (n + 2) < D) : rosserStoppingMass P n z upper D = 0 := by
  induction n generalizing z upper D with
  | zero =>
    simp only [rosserStoppingMass]
    rw [if_neg (fun h => (not_le.mpr hD) h.2)]
  | succ n ih =>
    rw [rosserStoppingMass]
    split_ifs
    · rfl
    · apply sum_eq_zero
      intro p _
      split_ifs with hp
      · have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast (hP p hp).pos
        have hpz : ((p : ℕ) : ℝ) ≤ z := by exact_mod_cast p.isLt.le
        have hpower : ((p : ℕ) : ℝ) ^ (n + 3) ≤ (z : ℝ) ^ (n + 3) := by gcongr
        have hchild : ((p : ℕ) : ℝ) ^ (n + 2) < D / (p : ℕ) := by
          apply (lt_div_iff₀ hp0).mpr
          rw [← pow_succ]
          exact hpower.trans_lt hD
        rw [ih p (!upper) (D / p) hchild, mul_zero]
      · rfl
theorem sum_range_rosserStoppingMass_recursion (P : Finset ℕ)
    (N z : ℕ) (upper : Bool) (D : ℝ) :
    (∑ n ∈ range (N + 1), rosserStoppingMass P n z upper D) =
      if upper = false ∧ D ≤ (z : ℝ) ^ 2 then sieveProduct P primeDensity z else
        ∑ p : Fin z, if (p : ℕ) ∈ P then primeDensity p *
          (∑ n ∈ range N, rosserStoppingMass P n p (!upper) (D / p)) else 0 := by
  rw [sum_range_succ']
  by_cases hs : upper = false ∧ D ≤ (z : ℝ) ^ 2
  · simp [rosserStoppingMass, hs]
  · simp only [rosserStoppingMass, if_neg hs, add_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    by_cases hp : (p : ℕ) ∈ P
    · simp only [hp, if_true, mul_sum]
    · simp only [hp, if_false, sum_const_zero]
theorem sum_range_rosserStoppingMass_eq_defect (P : Finset ℕ)
    (N z : ℕ) (upper : Bool) (D : ℝ) (hN : z < N) :
    (∑ n ∈ range N, rosserStoppingMass P n z upper D) = rosserDefect P primeDensity z upper D := by
  induction N generalizing z upper D with
  | zero => omega
  | succ N ih =>
    rw [sum_range_rosserStoppingMass_recursion, rosserDefect_recursion]
    split_ifs
    · rfl
    · apply sum_congr rfl
      intro p _
      have hp : (p : ℕ) < N := by omega
      rw [ih p (!upper) (D / p) hp]
theorem rosserDefect_eq_sum_stoppingMass (P : Finset ℕ) (z : ℕ) (upper : Bool) (D : ℝ) :
    rosserDefect P primeDensity z upper D =
      ∑ n ∈ range (z + 1), rosserStoppingMass P n z upper D :=
  (sum_range_rosserStoppingMass_eq_defect P (z + 1) z upper D (by omega)).symm
end Chen.LinearSieve
end

-- RosserChainBound
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
noncomputable def decreasingChainMass (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, z => ∑ p : Fin z, g p * decreasingChainMass g n p
theorem decreasingChainMass_nonneg (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) (n z : ℕ) :
    0 ≤ decreasingChainMass g n z := by
  induction n generalizing z with
  | zero => exact zero_le_one
  | succ n ih => exact sum_nonneg (fun p _ => mul_nonneg (hg p) (ih p))
theorem decreasingChainMass_succ_cutoff (g : ℕ → ℝ) (n z : ℕ) :
    decreasingChainMass g (n + 1) (z + 1) =
      decreasingChainMass g (n + 1) z + g z * decreasingChainMass g n z := by
  rw [decreasingChainMass, Fin.sum_univ_castSucc]
  rfl
theorem factorial_mul_decreasingChainMass_le (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) (n z : ℕ) :
    (n.factorial : ℝ) * decreasingChainMass g n z ≤ (∑ p ∈ range z, g p) ^ n := by
  induction z generalizing n with
  | zero =>
    cases n <;> simp [decreasingChainMass]
  | succ z ih =>
    cases n with
    | zero => simp [decreasingChainMass]
    | succ n =>
      have hx : 0 ≤ ∑ p ∈ range z, g p := sum_nonneg (fun p _ => hg p)
      have h1 := ih (n + 1)
      have h2 := mul_le_mul_of_nonneg_left (ih n)
        (mul_nonneg (show (0 : ℝ) ≤ n + 1 by positivity) (hg z))
      have hb := pow_add_mul_le_add_pow hx (show 0 ≤ 2 * (∑ p ∈ range z, g p) + g z by linarith [hg z]) (n + 1)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hb
      rw [decreasingChainMass_succ_cutoff, sum_range_succ]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1 ⊢
      nlinarith
theorem decreasingChainMass_le_factorial (g : ℕ → ℝ) (hg : ∀ p, 0 ≤ g p) (n z : ℕ) :
    decreasingChainMass g n z ≤ (∑ p ∈ range z, g p) ^ n / n.factorial := by
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  apply (le_div_iff₀ hn).mpr
  simpa only [mul_comm] using factorial_mul_decreasingChainMass_le g hg n z
theorem primeDensity_sieveProduct_le_one (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z : ℕ) :
    sieveProduct P primeDensity z ≤ 1 := by
  apply prod_le_one
  · intro p _
    split_ifs with hp
    · exact sub_nonneg.mpr (primeDensity_bounds (hP p hp) (hodd p hp)).2.le
    · norm_num
  · intro p _
    split_ifs with hp
    · linarith [(primeDensity_bounds (hP p hp) (hodd p hp)).1]
    · norm_num
theorem rosserStoppingMass_le_chainMass (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (n z : ℕ) (upper : Bool) (D : ℝ) :
    rosserStoppingMass P n z upper D ≤
      decreasingChainMass (fun p => if p ∈ P then primeDensity p else 0) n z := by
  have hg : ∀ p, 0 ≤ if p ∈ P then primeDensity p else 0 := by
    intro p
    split_ifs with hp
    · exact (primeDensity_bounds (hP p hp) (hodd p hp)).1
    · exact le_rfl
  induction n generalizing z upper D with
  | zero =>
    rw [rosserStoppingMass, decreasingChainMass]
    split_ifs
    · exact primeDensity_sieveProduct_le_one P hP hodd z
    · exact zero_le_one
  | succ n ih =>
    rw [rosserStoppingMass]
    split_ifs
    · exact decreasingChainMass_nonneg _ hg _ _
    · rw [decreasingChainMass]
      apply sum_le_sum
      intro p _
      split_ifs with hp
      · exact mul_le_mul_of_nonneg_left (ih p (!upper) (D / p))
          (primeDensity_bounds (hP p hp) (hodd p hp)).1
      · simp only [zero_mul, le_refl]
theorem rosserStoppingMass_le_factorial (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (n z : ℕ) (upper : Bool) (D : ℝ) :
    rosserStoppingMass P n z upper D ≤
      (∑ p ∈ range z, if p ∈ P then primeDensity p else 0) ^ n / n.factorial := by
  apply (rosserStoppingMass_le_chainMass P hP hodd n z upper D).trans
  apply decreasingChainMass_le_factorial
  intro p
  split_ifs with hp
  · exact (primeDensity_bounds (hP p hp) (hodd p hp)).1
  · exact le_rfl
end Chen.LinearSieve
end

-- RosserDepthTail
section
open Finset
namespace Chen.LinearSieve
theorem pow_div_factorial_add_le (x : ℝ) (hx : 0 ≤ x) (N k : ℕ) :
    x ^ (N + k) / (N + k).factorial ≤ (x ^ N / N.factorial) * (x ^ k / k.factorial) := by
  have hfac : (N.factorial : ℝ) * k.factorial ≤ (N + k).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (N + k))
      (Nat.factorial_mul_factorial_dvd_factorial_add N k)
  have hpos : (0 : ℝ) < (N.factorial : ℝ) * k.factorial := by positivity
  calc
    _ ≤ x ^ (N + k) / ((N.factorial : ℝ) * k.factorial) :=
      div_le_div_of_nonneg_left (pow_nonneg hx _) hpos hfac
    _ = _ := by rw [pow_add]; ring
theorem sum_Ico_pow_div_factorial_le (x : ℝ) (hx : 0 ≤ x) (N M : ℕ) :
    (∑ n ∈ Ico N M, x ^ n / n.factorial) ≤ (x ^ N / N.factorial) * Real.exp x := by
  rw [sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ k ∈ range (M - N), (x ^ N / N.factorial) * (x ^ k / k.factorial) := by
      apply sum_le_sum
      intro k _
      simpa only [Nat.add_comm] using pow_div_factorial_add_le x hx N k
    _ = (x ^ N / N.factorial) * ∑ k ∈ range (M - N), x ^ k / k.factorial := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx (M - N)) (by positivity)
noncomputable def primeDensityMass (P : Finset ℕ) (z : ℕ) : ℝ :=
  ∑ p ∈ range z, if p ∈ P then primeDensity p else 0
theorem primeDensityMass_nonneg (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z : ℕ) :
    0 ≤ primeDensityMass P z := by
  apply sum_nonneg
  intro p _
  split_ifs with hp
  · exact (primeDensity_bounds (hP p hp) (hodd p hp)).1
  · exact le_rfl
theorem sum_Ico_rosserStoppingMass_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (N M z : ℕ) (upper : Bool) (D : ℝ) :
    (∑ n ∈ Ico N M, rosserStoppingMass P n z upper D) ≤
      (primeDensityMass P z ^ N / N.factorial) * Real.exp (primeDensityMass P z) := by
  apply (sum_le_sum (fun n _ => rosserStoppingMass_le_factorial P hP hodd n z upper D)).trans
  exact sum_Ico_pow_div_factorial_le _ (primeDensityMass_nonneg P hP hodd z) N M
theorem rosserDefect_partial_bounds (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (N z : ℕ) (upper : Bool) (D : ℝ) :
    0 ≤ rosserDefect P primeDensity z upper D -
      (∑ n ∈ range N, rosserStoppingMass P n z upper D) ∧
    rosserDefect P primeDensity z upper D -
      (∑ n ∈ range N, rosserStoppingMass P n z upper D) ≤
        (primeDensityMass P z ^ N / N.factorial) * Real.exp (primeDensityMass P z) := by
  by_cases hN : N ≤ z + 1
  · have hid := sum_range_add_sum_Ico (fun n => rosserStoppingMass P n z upper D) hN
    rw [← rosserDefect_eq_sum_stoppingMass P z upper D] at hid
    have heq : rosserDefect P primeDensity z upper D -
        (∑ n ∈ range N, rosserStoppingMass P n z upper D) =
          ∑ n ∈ Ico N (z + 1), rosserStoppingMass P n z upper D := by linarith
    rw [heq]
    exact ⟨sum_nonneg (fun n _ => rosserStoppingMass_nonneg P hP hodd n z upper D),
      sum_Ico_rosserStoppingMass_le P hP hodd N (z + 1) z upper D⟩
  · rw [sum_range_rosserStoppingMass_eq_defect P N z upper D (by omega), sub_self]
    have hL := primeDensityMass_nonneg P hP hodd z
    constructor
    · exact le_rfl
    · positivity
end Chen.LinearSieve
end

-- RosserMassLogBound
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
theorem primeDensityMass_le_neg_log_product (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z : ℕ) :
    primeDensityMass P z ≤ -Real.log (sieveProduct P primeDensity z) := by
  have hpos : ∀ p ∈ range z, 0 < 1 - if p ∈ P then primeDensity p else 0 := by
    intro p _
    split_ifs with hp
    · exact sub_pos.mpr (primeDensity_bounds (hP p hp) (hodd p hp)).2
    · norm_num
  have hlog : Real.log (sieveProduct P primeDensity z) =
      ∑ p ∈ range z, Real.log (1 - if p ∈ P then primeDensity p else 0) := by
    unfold sieveProduct
    exact Real.log_prod (fun p hp => (hpos p hp).ne')
  rw [hlog, ← sum_neg_distrib]
  apply sum_le_sum
  intro p hp
  have h := Real.log_le_sub_one_of_pos (hpos p hp)
  linarith
theorem primeDensity_sieveProduct_three (P : Finset ℕ) (hodd : ∀ p ∈ P, 2 < p) :
    sieveProduct P primeDensity 3 = 1 := by
  have h0 : 0 ∉ P := by intro hp; have := hodd 0 hp; omega
  have h1 : 1 ∉ P := by intro hp; have := hodd 1 hp; omega
  have h2 : 2 ∉ P := by intro hp; have := hodd 2 hp; omega
  norm_num [sieveProduct, prod_range_succ, h0, h1, h2]
theorem primeDensityMass_dimension_one [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℕ, 2 ≤ z → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      primeDensityMass P (z + 1) ≤
        Real.log ((1 + K / Real.log 2) * (Real.log z / Real.log 2)) ∧
      Real.exp (primeDensityMass P (z + 1)) ≤
        (1 + K / Real.log 2) * (Real.log z / Real.log 2) ∧
      (sieveProduct P primeDensity (z + 1))⁻¹ ≤
        (1 + K / Real.log 2) * (Real.log z / Real.log 2) := by
  obtain ⟨K, hK, hb⟩ := primeDensity_sieveProduct_dimension_one
  refine ⟨K, hK, ?_⟩
  intro z hz P hP hodd
  have hratio := hb 2 z le_rfl hz P hP hodd
  rw [primeDensity_sieveProduct_three P hodd, one_div] at hratio
  norm_num only [Nat.cast_ofNat] at hratio
  have hprod := primeDensity_sieveProduct_pos P hP hodd (z + 1)
  have hpos : 0 < (1 + K / Real.log 2) * (Real.log z / Real.log 2) :=
    (inv_pos.mpr hprod).trans_le hratio
  have hlog := Real.log_le_log (inv_pos.mpr hprod) hratio
  rw [Real.log_inv] at hlog
  have hmass := (primeDensityMass_le_neg_log_product P hP hodd (z + 1)).trans hlog
  refine ⟨hmass, ?_, hratio⟩
  have h := Real.exp_le_exp.mpr hmass
  rwa [Real.exp_log hpos] at h
end Chen.LinearSieve
end

-- RosserLargeParameter
section
open Finset
namespace Chen.LinearSieve
theorem sum_range_rosserStoppingMass_eq_zero_of_level (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (N z : ℕ) (hz : 1 ≤ z) (upper : Bool) (D : ℝ)
    (hD : (z : ℝ) ^ (N + 1) < D) :
    (∑ n ∈ range N, rosserStoppingMass P n z upper D) = 0 := by
  apply sum_eq_zero
  intro n hn
  apply rosserStoppingMass_eq_zero_of_level P hP n z upper D
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hpow := pow_le_pow_right₀ hzR (show n + 2 ≤ N + 1 by have := mem_range.mp hn; omega)
  exact hpow.trans_lt hD
theorem rosserDefect_le_factorial_of_level (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (N z : ℕ) (hz : 1 ≤ z) (upper : Bool) (D : ℝ)
    (hD : (z : ℝ) ^ (N + 1) < D) :
    rosserDefect P primeDensity z upper D ≤
      (primeDensityMass P z ^ N / N.factorial) * Real.exp (primeDensityMass P z) := by
  have h := (rosserDefect_partial_bounds P hP hodd N z upper D).2
  rwa [sum_range_rosserStoppingMass_eq_zero_of_level P hP N z hz upper D hD, sub_zero] at h
theorem rosserRelativeDefect_large_parameter_bound [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℕ, 2 ≤ z → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) → ∀ N : ℕ, ∀ upper : Bool, ∀ D : ℝ,
      ((z + 1 : ℕ) : ℝ) ^ (N + 1) < D →
      rosserRelativeDefect P (z + 1) upper D ≤
        ((1 + K / Real.log 2) * (Real.log z / Real.log 2)) ^ 2 *
        (Real.log ((1 + K / Real.log 2) * (Real.log z / Real.log 2)) ^ N / N.factorial) := by
  obtain ⟨K, hK, hb⟩ := primeDensityMass_dimension_one
  refine ⟨K, hK, ?_⟩
  intro z hz P hP hodd N upper D hD
  obtain ⟨hlog, hexp, hinv⟩ := hb z hz P hP hodd
  have hL := primeDensityMass_nonneg P hP hodd (z + 1)
  have hlog0 := hL.trans hlog
  have hV := primeDensity_sieveProduct_pos P hP hodd (z + 1)
  have hB : 0 ≤ (1 + K / Real.log 2) * (Real.log z / Real.log 2) :=
    (Real.exp_pos _).le.trans hexp
  have hdef := rosserDefect_le_factorial_of_level P hP hodd N (z + 1) (by omega) upper D hD
  unfold rosserRelativeDefect
  rw [div_eq_mul_inv]
  calc
    _ ≤ ((primeDensityMass P (z + 1) ^ N / N.factorial) * Real.exp (primeDensityMass P (z + 1))) *
        (sieveProduct P primeDensity (z + 1))⁻¹ :=
      mul_le_mul_of_nonneg_right hdef (inv_nonneg.mpr hV.le)
    _ ≤ (Real.log ((1 + K / Real.log 2) * (Real.log z / Real.log 2)) ^ N / N.factorial) *
        ((1 + K / Real.log 2) * (Real.log z / Real.log 2)) *
        ((1 + K / Real.log 2) * (Real.log z / Real.log 2)) := by gcongr
    _ = _ := by ring
end Chen.LinearSieve
end

-- RosserStoppingParity
section
open Finset
namespace Chen.LinearSieve
noncomputable def rosserRelativeStoppingMass (P : Finset ℕ) (n z : ℕ)
    (upper : Bool) (D : ℝ) : ℝ :=
  rosserStoppingMass P n z upper D / sieveProduct P primeDensity z
end Chen.LinearSieve
end

-- RosserGrowingTail
section
open Finset Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def depthMassMajorant (K z : ℝ) : ℝ :=
  (1 + K / Real.log 2) * (Real.log z / Real.log 2)
end Chen.LinearSieve
end

-- FactorialExponentialTail
section
namespace Chen.LinearSieve
theorem pow_div_factorial_le_exponential (x : ℝ) (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    x ^ N / N.factorial ≤ Real.exp ((N : ℝ) * (1 + Real.log x - Real.log N)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have h := Real.pow_div_factorial_le_exp (N : ℝ) hNR.le N
  calc
    _ = (x / N) ^ N * ((N : ℝ) ^ N / N.factorial) := by rw [div_pow]; field_simp
    _ ≤ (x / N) ^ N * Real.exp N := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos hx hNR),
        Real.log_div hx.ne' hNR.ne', ← Real.exp_add]
      congr 1
      ring
theorem factorial_log_tail_le_exponential (B : ℝ) (hB : 1 < B) (N : ℕ) (hN : 0 < N) :
    B ^ 2 * (Real.log B ^ N / N.factorial) ≤
      Real.exp (2 * Real.log B + (N : ℝ) *
        (1 + Real.log (Real.log B) - Real.log N)) := by
  have h := mul_le_mul_of_nonneg_left
    (pow_div_factorial_le_exponential (Real.log B) (Real.log_pos hB) N hN) (sq_nonneg B)
  have he : B ^ 2 = Real.exp (2 * Real.log B) := by
    symm
    simpa using Real.exp_nat_mul (Real.log B) 2 |>.trans
      (by rw [Real.exp_log (by linarith : 0 < B)])
  rw [he, ← Real.exp_add] at h
  rwa [he]
theorem factorial_log_tail_le_parameter_exponential (B s : ℝ) (hB : 1 < B) (hs : 6 ≤ s)
    (N : ℕ) (hNlo : s - 3 ≤ (N : ℝ)) (hNhi : (N : ℝ) ≤ s) :
    B ^ 2 * (Real.log B ^ N / N.factorial) ≤
      Real.exp (2 * Real.log B + 3 * Real.log s +
        s * (2 + Real.log (1 + Real.log B) - Real.log s)) := by
  have hs0 : 0 < s := by linarith
  have hNR : (0 : ℝ) < N := by linarith
  have hN : 0 < N := by exact_mod_cast hNR
  have hb0 := Real.log_pos hB
  have hl := Real.log_le_log hb0 (show Real.log B ≤ 1 + Real.log B by linarith)
  have hlplus : 0 ≤ Real.log (1 + Real.log B) := Real.log_nonneg (by linarith)
  have hlogN := Real.log_le_log (by positivity : 0 < s / 2)
    (show s / 2 ≤ (N : ℝ) by linarith)
  rw [Real.log_div hs0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlogN
  have hlogS : 0 ≤ Real.log s - Real.log 2 := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ s)
    linarith
  have hlinear : (N : ℝ) * (1 + Real.log (Real.log B)) ≤
      s * (1 + Real.log (1 + Real.log B)) := by
    calc
      _ ≤ (N : ℝ) * (1 + Real.log (1 + Real.log B)) :=
        mul_le_mul_of_nonneg_left (_root_.add_le_add le_rfl hl) hNR.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hNhi (by linarith)
  have hquad := _root_.mul_le_mul hNlo hlogN hlogS hNR.le
  have hl2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hl2one : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hsmall := mul_nonneg hs0.le (sub_nonneg.mpr hl2one)
  apply (factorial_log_tail_le_exponential B hB N hN).trans
  apply Real.exp_le_exp.mpr
  nlinarith
end Chen.LinearSieve
end

-- RosserParameterExponential
section
namespace Chen.LinearSieve
noncomputable def largeParameterDepth (s : ℝ) : ℕ := ⌊s⌋₊ - 2
theorem largeParameterDepth_bounds (s : ℝ) (hs : 4 ≤ s) :
    2 ≤ largeParameterDepth s ∧ s - 3 ≤ (largeParameterDepth s : ℝ) ∧
      (largeParameterDepth s : ℝ) + 1 < s := by
  have hfloor : 4 ≤ ⌊s⌋₊ := Nat.le_floor hs
  have hfle := Nat.floor_le (by linarith : 0 ≤ s)
  have hflt := Nat.lt_floor_add_one s
  have he : (largeParameterDepth s : ℝ) = (⌊s⌋₊ : ℝ) - 2 := by
    rw [largeParameterDepth, Nat.cast_sub (by omega : 2 ≤ ⌊s⌋₊), Nat.cast_ofNat]
  refine ⟨by unfold largeParameterDepth; omega, ?_, ?_⟩
  · rw [he]
    linarith
  · rw [he]
    linarith
theorem largeParameterDepth_level_bound (D z : ℝ) (hD : 1 < D) (hz : 1 < z)
    (hs : 4 ≤ sieveParameter D z) :
    z ^ (largeParameterDepth (sieveParameter D z) + 1) < D := by
  have hn := (largeParameterDepth_bounds (sieveParameter D z) hs).2.2
  change (largeParameterDepth (sieveParameter D z) : ℝ) + 1 < Real.log D / Real.log z at hn
  have hm := (lt_div_iff₀ (Real.log_pos hz)).mp hn
  apply (Real.log_lt_log_iff (pow_pos (by linarith : 0 < z) _) (by linarith : 0 < D)).mp
  rw [Real.log_pow]
  simpa only [Nat.cast_add, Nat.cast_one] using hm
theorem depthMassMajorant_gt_one (K z : ℝ) (hK : 0 < K) (hz : 2 ≤ z) :
    1 < depthMassMajorant K z := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq := div_pos hK hL
  have hzlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hz
  have hr : 1 ≤ Real.log z / Real.log 2 := (le_div_iff₀ hL).2 (by simpa using hzlog)
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + K / Real.log 2 by linarith)
  unfold depthMassMajorant
  nlinarith
theorem rosserRelativeDefect_parameter_exponential [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℕ, 2 ≤ z → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) → ∀ upper : Bool, ∀ D : ℝ,
      1 < D → 6 ≤ sieveParameter D (z + 1) →
      rosserRelativeDefect P (z + 1) upper D ≤
        Real.exp (2 * Real.log (depthMassMajorant K z) +
          3 * Real.log (sieveParameter D (z + 1)) + sieveParameter D (z + 1) *
            (2 + Real.log (1 + Real.log (depthMassMajorant K z)) -
              Real.log (sieveParameter D (z + 1)))) := by
  obtain ⟨K, hK, hb⟩ := rosserRelativeDefect_large_parameter_bound
  refine ⟨K, hK, ?_⟩
  intro z hz P hP hodd upper D hD hs
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hdepth := largeParameterDepth_bounds (sieveParameter D (z + 1)) (by linarith)
  have hlevel := largeParameterDepth_level_bound D (z + 1) hD (by linarith) (by linarith)
  have h := hb z hz P hP hodd (largeParameterDepth (sieveParameter D (z + 1))) upper D
    (by simpa only [Nat.cast_add, Nat.cast_one] using hlevel)
  change rosserRelativeDefect P (z + 1) upper D ≤ depthMassMajorant K z ^ 2 *
    (Real.log (depthMassMajorant K z) ^ largeParameterDepth (sieveParameter D (z + 1)) /
      (largeParameterDepth (sieveParameter D (z + 1))).factorial) at h
  exact h.trans (factorial_log_tail_le_parameter_exponential _ _
    (depthMassMajorant_gt_one K z hK hzR) hs _ hdepth.2.1 (by linarith [hdepth.2.2]))
end Chen.LinearSieve
end

-- InflatedAuxiliaryError
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def inflatedAuxiliaryError (d δ D s : ℝ) (H : ℝ → ℝ) : ℝ :=
  auxiliaryInflation d D s * auxiliaryErrorScale δ D s H
theorem inflatedAuxiliaryError_nonneg (d δ D s : ℝ) (H : ℝ → ℝ)
    (hD : 1 < D) (hs : 0 ≤ s) (hH : 0 ≤ H s) :
    0 ≤ inflatedAuxiliaryError d δ D s H :=
  mul_nonneg (auxiliaryInflation_pos d D s hD hs).le
    (auxiliaryErrorScale_nonneg δ D s H hD hs hH)
theorem auxiliaryErrorScale_le_inflated (d δ D s : ℝ) (H : ℝ → ℝ)
    (hD : 1 < D) (hs : 0 ≤ s) (hH : 0 ≤ H s) :
    auxiliaryErrorScale δ D s H ≤ inflatedAuxiliaryError d δ D s H := by
  have h := mul_le_mul_of_nonneg_right (one_le_auxiliaryInflation d D s hD hs)
    (auxiliaryErrorScale_nonneg δ D s H hD hs hH)
  simpa only [one_mul, inflatedAuxiliaryError] using h
theorem inflatedAuxiliaryError_child_le (d δ D p : ℝ) (H : ℝ → ℝ)
    (hd : 1 ≤ d) (hD : 1 < D) (hp : 1 < p) (hs : 1 < sieveParameter D p)
    (hH : 0 ≤ H (sieveParameter D p - 1)) :
    inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) H ≤
      (Real.log D) ^ (-δ) * auxiliaryChildInflation d D (sieveParameter D p) *
        childAuxiliaryWeight δ (sieveParameter D p) * H (sieveParameter D p - 1) := by
  rw [inflatedAuxiliaryError, auxiliaryErrorScale_child δ D p H hD hp hs]
  have hn := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (Real.log_pos hD).le (-δ))
      (childAuxiliaryWeight_nonneg δ _ hs)) hH
  have hm := mul_le_mul_of_nonneg_right (auxiliaryInflation_child_le d D p hd hD hp hs) hn
  calc
    _ ≤ auxiliaryChildInflation d D (sieveParameter D p) *
        ((Real.log D) ^ (-δ) * childAuxiliaryWeight δ (sieveParameter D p) *
          H (sieveParameter D p - 1)) := hm
    _ = _ := by ring
theorem tendsto_inflatedAuxiliaryError_zero (d δ s : ℝ) (H : ℝ → ℝ) (hδ : 0 < δ) :
    Tendsto (fun D => inflatedAuxiliaryError d δ D s H) atTop (𝓝 0) := by
  have h := (tendsto_auxiliaryInflation_one d s).mul (tendsto_auxiliaryErrorScale_zero δ s H hδ)
  simpa only [inflatedAuxiliaryError, mul_zero] using h
end Chen.LinearSieve
end

-- InflatedAuxiliaryLowerBound
section
namespace Chen.LinearSieve
theorem auxiliaryInflation_exponential_lower (d D s : ℝ) (hD : 1 < D) (hs : 0 < s) :
    Real.exp (s * (d * Real.log s - Real.log (Real.log D))) ≤ auxiliaryInflation d D s := by
  have hq : 0 < s ^ d / Real.log D :=
    div_pos (Real.rpow_pos_of_pos hs d) (Real.log_pos hD)
  have hm := Real.rpow_le_rpow hq.le (show s ^ d / Real.log D ≤ 1 + s ^ d / Real.log D
    by linarith) hs.le
  rw [Real.rpow_def_of_pos hq, Real.log_div
    (Real.rpow_pos_of_pos hs d).ne' (Real.log_pos hD).ne', Real.log_rpow hs] at hm
  simpa only [auxiliaryInflation, mul_comm] using hm
theorem inflatedAuxiliaryError_logarithmic_lower_bound (d δ D s : ℝ)
    (hD : 1 < D) (hs : 3 ≤ s) (hlog : 2 ≤ Real.log s) :
    auxiliaryLowerConstant * s * (Real.log D) ^ (-δ) *
        Real.exp (s * ((d - 1) * Real.log s - Real.log (Real.log s) -
          Real.log (Real.log D) - 6)) ≤ inflatedAuxiliaryError d δ D s upperAuxiliaryError ∧
      auxiliaryLowerConstant * s * (Real.log D) ^ (-δ) *
        Real.exp (s * ((d - 1) * Real.log s - Real.log (Real.log s) -
          Real.log (Real.log D) - 6)) ≤ inflatedAuxiliaryError d δ D s lowerAuxiliaryError := by
  have hs0 : 0 < s := by linarith
  have hI := auxiliaryInflation_exponential_lower d D s hD hs0
  have hH := auxiliaryError_logarithmic_lower_bound s hs hlog
  have hcoef : 0 ≤ (Real.log D) ^ (-δ) * s :=
    mul_nonneg (Real.rpow_nonneg (Real.log_pos hD).le (-δ)) hs0.le
  have hstep : ∀ H : ℝ → ℝ,
      auxiliaryLowerConstant * Real.exp
        (-s * Real.log s - s * Real.log (Real.log s) - 6 * s) ≤ H s →
      auxiliaryLowerConstant * s * (Real.log D) ^ (-δ) *
        Real.exp (s * ((d - 1) * Real.log s - Real.log (Real.log s) -
          Real.log (Real.log D) - 6)) ≤ inflatedAuxiliaryError d δ D s H := by
    intro H hH
    have hm := _root_.mul_le_mul hI hH
      (mul_nonneg auxiliaryLowerConstant_pos.le (Real.exp_pos _).le)
      (auxiliaryInflation_pos d D s hD hs0.le).le
    have hc := mul_le_mul_of_nonneg_left hm hcoef
    have heq : s * (d * Real.log s - Real.log (Real.log D)) +
        (-s * Real.log s - s * Real.log (Real.log s) - 6 * s) =
        s * ((d - 1) * Real.log s - Real.log (Real.log s) - Real.log (Real.log D) - 6) := by
      ring
    have he : (Real.log D) ^ (-δ) * s *
        (Real.exp (s * (d * Real.log s - Real.log (Real.log D))) *
          (auxiliaryLowerConstant * Real.exp
            (-s * Real.log s - s * Real.log (Real.log s) - 6 * s))) =
        auxiliaryLowerConstant * s * (Real.log D) ^ (-δ) *
          Real.exp (s * ((d - 1) * Real.log s - Real.log (Real.log s) -
            Real.log (Real.log D) - 6)) := by
      rw [← heq, Real.exp_add]
      ring
    rw [he] at hc
    calc
      _ ≤ (Real.log D) ^ (-δ) * s * (auxiliaryInflation d D s * H s) := hc
      _ = _ := by unfold inflatedAuxiliaryError auxiliaryErrorScale; ring
  exact ⟨hstep upperAuxiliaryError hH.1, hstep lowerAuxiliaryError hH.2⟩
end Chen.LinearSieve
end

-- RosserAuxiliaryComparison
section
namespace Chen.LinearSieve
noncomputable def auxiliaryComparisonExponent (B d δ D s : ℝ) : ℝ :=
  2 * Real.log B + 2 * Real.log s + δ * Real.log (Real.log D) - Real.log auxiliaryLowerConstant +
    s * (8 + Real.log (1 + Real.log B) + Real.log (Real.log s) +
      Real.log (Real.log D) - d * Real.log s)
theorem parameter_exponential_le_inflated_auxiliary (B d δ D s : ℝ)
    (hD : 1 < D) (hs : 3 ≤ s) (hlog : 2 ≤ Real.log s) :
    Real.exp (2 * Real.log B + 3 * Real.log s +
        s * (2 + Real.log (1 + Real.log B) - Real.log s)) ≤
      Real.exp (auxiliaryComparisonExponent B d δ D s) *
        inflatedAuxiliaryError d δ D s upperAuxiliaryError ∧
      Real.exp (2 * Real.log B + 3 * Real.log s +
        s * (2 + Real.log (1 + Real.log B) - Real.log s)) ≤
      Real.exp (auxiliaryComparisonExponent B d δ D s) *
        inflatedAuxiliaryError d δ D s lowerAuxiliaryError := by
  have hs0 : 0 < s := by linarith
  have hL := Real.log_pos hD
  have h := inflatedAuxiliaryError_logarithmic_lower_bound d δ D s hD hs hlog
  have he : Real.exp (auxiliaryComparisonExponent B d δ D s) *
      (auxiliaryLowerConstant * s * (Real.log D) ^ (-δ) *
        Real.exp (s * ((d - 1) * Real.log s - Real.log (Real.log s) -
          Real.log (Real.log D) - 6))) =
      Real.exp (2 * Real.log B + 3 * Real.log s +
        s * (2 + Real.log (1 + Real.log B) - Real.log s)) := by
    calc
      _ = Real.exp (auxiliaryComparisonExponent B d δ D s) *
          (Real.exp (Real.log auxiliaryLowerConstant) * Real.exp (Real.log s) *
            Real.exp (Real.log (Real.log D) * (-δ)) *
              Real.exp (s * ((d - 1) * Real.log s - Real.log (Real.log s) -
                Real.log (Real.log D) - 6))) := by
        rw [Real.exp_log auxiliaryLowerConstant_pos, Real.exp_log hs0,
          Real.rpow_def_of_pos hL]
      _ = Real.exp (auxiliaryComparisonExponent B d δ D s + Real.log auxiliaryLowerConstant +
          Real.log s + Real.log (Real.log D) * (-δ) +
          s * ((d - 1) * Real.log s - Real.log (Real.log s) - Real.log (Real.log D) - 6)) := by
        simp only [Real.exp_add]
        ring
      _ = _ := by
        congr 1
        unfold auxiliaryComparisonExponent
        ring
  have hu := mul_le_mul_of_nonneg_left h.1 (Real.exp_pos (auxiliaryComparisonExponent B d δ D s)).le
  have hl := mul_le_mul_of_nonneg_left h.2 (Real.exp_pos (auxiliaryComparisonExponent B d δ D s)).le
  rw [he] at hu hl
  exact ⟨hu, hl⟩
theorem rosserRelativeDefect_le_inflated_auxiliary [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℕ, 2 ≤ z → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) → ∀ upper : Bool, ∀ d δ D : ℝ,
      1 < D → 6 ≤ sieveParameter D (z + 1) → 2 ≤ Real.log (sieveParameter D (z + 1)) →
      rosserRelativeDefect P (z + 1) upper D ≤
        Real.exp (auxiliaryComparisonExponent (depthMassMajorant K z) d δ D
          (sieveParameter D (z + 1))) * inflatedAuxiliaryError d δ D
            (sieveParameter D (z + 1)) upperAuxiliaryError ∧
      rosserRelativeDefect P (z + 1) upper D ≤
        Real.exp (auxiliaryComparisonExponent (depthMassMajorant K z) d δ D
          (sieveParameter D (z + 1))) * inflatedAuxiliaryError d δ D
            (sieveParameter D (z + 1)) lowerAuxiliaryError := by
  obtain ⟨K, hK, hb⟩ := rosserRelativeDefect_parameter_exponential
  refine ⟨K, hK, ?_⟩
  intro z hz P hP hodd upper d δ D hD hs hlog
  have h := hb z hz P hP hodd upper D hD hs
  have hc := parameter_exponential_le_inflated_auxiliary (depthMassMajorant K z) d δ D
    (sieveParameter D (z + 1)) hD (by linarith) hlog
  exact ⟨h.trans hc.1, h.trans hc.2⟩
end Chen.LinearSieve
end

-- ComparisonEnvelope
section
open Set
namespace Chen.LinearSieve
noncomputable def comparisonEnvelope (M d δ L s : ℝ) : ℝ :=
  (2 * Real.log M + |δ| * Real.log L + |Real.log auxiliaryLowerConstant|) / s +
    2 * (Real.log s / s) + 8 + Real.log (1 + Real.log M) +
      Real.log (Real.log s) + Real.log L - d * Real.log s
theorem log_sub_mul_antitoneOn (d : ℝ) (hd : 1 ≤ d) :
    AntitoneOn (fun x : ℝ => Real.log x - d * x) (Ici 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := by change 1 ≤ x at hx; linarith
  have hy0 : 0 < y := hx0.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at h
  have hdiv : y / x - 1 ≤ y - x := by
    rw [sub_le_iff_le_add, div_le_iff₀ hx0]
    have hm := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hx)
    nlinarith
  have hdif := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hxy)
  dsimp only
  nlinarith
theorem comparisonEnvelope_antitoneOn (M d δ L : ℝ)
    (hM : 1 ≤ M) (hd : 1 ≤ d) (hL : 1 ≤ L) :
    AntitoneOn (comparisonEnvelope M d δ L) (Ici (Real.exp 1)) := by
  intro s hs t ht hst
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le hs
  have ht0 : 0 < t := hs0.trans_le hst
  have hC : 0 ≤ 2 * Real.log M + |δ| * Real.log L + |Real.log auxiliaryLowerConstant| := by
    have := Real.log_nonneg hM
    have := Real.log_nonneg hL
    positivity
  have hdiv := div_le_div_of_nonneg_left hC hs0 hst
  have hlogdiv := Real.log_div_self_antitoneOn hs ht hst
  have hslog : 1 ≤ Real.log s := (Real.le_log_iff_exp_le hs0).2 hs
  have htlog : 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).2 ht
  have hlogs := Real.log_le_log hs0 hst
  have hlast := log_sub_mul_antitoneOn d hd hslog htlog hlogs
  dsimp only [comparisonEnvelope] at *
  linarith
theorem auxiliaryComparisonExponent_le_envelope (B M d δ D s : ℝ)
    (hB : 1 ≤ B) (hBM : B ≤ M) (hL : 1 ≤ Real.log D) (hs : 0 < s) :
    auxiliaryComparisonExponent B d δ D s ≤ s * comparisonEnvelope M d δ (Real.log D) s := by
  have hB0 : 0 < B := by linarith
  have hb := Real.log_le_log hB0 hBM
  have hb0 := Real.log_nonneg hB
  have hnested := Real.log_le_log (by linarith : 0 < 1 + Real.log B)
    (_root_.add_le_add le_rfl hb)
  have hδ := mul_le_mul_of_nonneg_right (le_abs_self δ) (Real.log_nonneg hL)
  have hc := neg_le_abs (Real.log auxiliaryLowerConstant)
  have hnum : 2 * Real.log B + δ * Real.log (Real.log D) - Real.log auxiliaryLowerConstant ≤
      2 * Real.log M + |δ| * Real.log (Real.log D) + |Real.log auxiliaryLowerConstant| := by linarith
  have hm := mul_le_mul_of_nonneg_left hnested hs.le
  have he : s * comparisonEnvelope M d δ (Real.log D) s =
      (2 * Real.log M + |δ| * Real.log (Real.log D) + |Real.log auxiliaryLowerConstant|) +
        2 * Real.log s + s * (8 + Real.log (1 + Real.log M) + Real.log (Real.log s) +
          Real.log (Real.log D) - d * Real.log s) := by
    unfold comparisonEnvelope
    field_simp
    ring
  rw [he]
  unfold auxiliaryComparisonExponent
  nlinarith
theorem auxiliaryComparisonExponent_le_split_envelope (B M d δ D σ s : ℝ)
    (hB : 1 ≤ B) (hBM : B ≤ M) (hd : 1 ≤ d) (hL : 1 ≤ Real.log D)
    (hσ : Real.exp 1 ≤ σ) (hσs : σ ≤ s) :
    auxiliaryComparisonExponent B d δ D s ≤ s * comparisonEnvelope M d δ (Real.log D) σ := by
  have hs0 : 0 < s := (Real.exp_pos 1).trans_le (hσ.trans hσs)
  have h := comparisonEnvelope_antitoneOn M d δ (Real.log D) (hB.trans hBM) hd hL
    hσ (hσ.trans hσs) hσs
  exact (auxiliaryComparisonExponent_le_envelope B M d δ D s hB hBM hL hs0).trans
    (mul_le_mul_of_nonneg_left h hs0.le)
end Chen.LinearSieve
end

-- GrowingSieveParameter
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
noncomputable def growingSieveParameter (d L : ℝ) : ℝ := L ^ (1 / d) * Real.log L
theorem growingSieveParameter_pos (d L : ℝ) (hL : 1 < L) :
    0 < growingSieveParameter d L :=
  mul_pos (Real.rpow_pos_of_pos (by linarith : 0 < L) _) (Real.log_pos hL)
theorem tendsto_growingSieveParameter_atTop (d : ℝ) (hd : 0 < d) :
    Tendsto (growingSieveParameter d) atTop atTop :=
  (tendsto_rpow_atTop (one_div_pos.mpr hd)).atTop_mul_atTop₀ Real.tendsto_log_atTop
theorem log_growingSieveParameter (d L : ℝ) (hL : 1 < L) :
    Real.log (growingSieveParameter d L) = (1 / d) * Real.log L + Real.log (Real.log L) := by
  rw [growingSieveParameter, Real.log_mul
    (Real.rpow_pos_of_pos (by linarith : 0 < L) _).ne' (Real.log_pos hL).ne',
    Real.log_rpow (by linarith : 0 < L)]
theorem tendsto_log_growingSieveParameter_div_log (d : ℝ) :
    Tendsto (fun L => Real.log (growingSieveParameter d L) / Real.log L)
      atTop (𝓝 (1 / d)) := by
  have hsmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have h := (tendsto_const_nhds (x := 1 / d)).add hsmall
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  rw [log_growingSieveParameter d L hL]
  dsimp only [id_eq, Function.comp_def]
  simp [add_div, (Real.log_pos hL).ne']
theorem tendsto_log_log_growingSieveParameter_sub (d : ℝ) (hd : 0 < d) :
    Tendsto (fun L => Real.log (Real.log (growingSieveParameter d L)) - Real.log (Real.log L))
      atTop (𝓝 (Real.log (1 / d))) := by
  have h := (tendsto_log_growingSieveParameter_div_log d).log (one_div_pos.mpr hd).ne'
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_growingSieveParameter_atTop d hd).eventually_gt_atTop 1] with L hL hs
  exact Real.log_div (Real.log_pos hs).ne' (Real.log_pos hL).ne'
theorem tendsto_log_div_growingSieveParameter (d : ℝ) (hd : 0 < d) :
    Tendsto (fun L => Real.log L / growingSieveParameter d L) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℝ => 1 / L ^ (1 / d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (one_div_pos.mpr hd))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  unfold growingSieveParameter
  have hlog := (Real.log_pos hL).ne'
  field_simp
theorem tendsto_log_growingSieveParameter_div_self (d : ℝ) (hd : 0 < d) :
    Tendsto (fun L => Real.log (growingSieveParameter d L) / growingSieveParameter d L)
      atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_growingSieveParameter_atTop d hd)
end Chen.LinearSieve
end

-- InflationLogBounds
section
namespace Chen.LinearSieve
noncomputable def inflationLogBudget (d L : ℝ) : ℝ :=
  (2 : ℝ) ^ d / (L ^ (1 / 2 : ℝ) * Real.log 3) +
    2 * d * (Real.log (1 + (3 : ℝ) ^ d) + d * Real.log (Real.log L)) / Real.log L
theorem inflation_log_small_parameter (d L a s : ℝ)
    (hd : 0 < d) (hL : 0 < L) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : 1 ≤ s) (hcut : s ≤ L ^ (1 / (2 * d))) :
    Real.log (1 + (s + a) ^ d / L) ≤ (2 : ℝ) ^ d / L ^ (1 / 2 : ℝ) := by
  have hhalf := Real.rpow_pos_of_pos hL (1 / 2 : ℝ)
  have hroot := Real.rpow_pos_of_pos hL (1 / (2 * d))
  have hpow := Real.rpow_le_rpow (show 0 ≤ s + a by linarith)
    (show s + a ≤ 2 * L ^ (1 / (2 * d)) by linarith) hd.le
  have he : (L ^ (1 / (2 * d))) ^ d = L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hL.le]
    congr 1
    field_simp
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hroot.le, he] at hpow
  have hsq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
    rw [← Real.rpow_add hL]
    norm_num
  have hfrac := div_le_div_of_nonneg_right hpow hL.le
  have heq : ((2 : ℝ) ^ d * L ^ (1 / 2 : ℝ)) / L =
      (2 : ℝ) ^ d / L ^ (1 / 2 : ℝ) := by
    apply (div_eq_div_iff hL.ne' hhalf.ne').mpr
    rw [mul_assoc, hsq]
  rw [heq] at hfrac
  have hp := Real.rpow_pos_of_pos (show 0 < s + a by linarith) d
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + (s + a) ^ d / L by positivity)
  exact (by linarith : Real.log (1 + (s + a) ^ d / L) ≤ (s + a) ^ d / L).trans hfrac
theorem inflation_log_growing_parameter (d L a s : ℝ)
    (hd : 0 < d) (hL : 1 < L) (hlog : 1 ≤ Real.log L)
    (hσ : 1 ≤ growingSieveParameter d L) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : 0 ≤ s) (hcut : s ≤ 2 * growingSieveParameter d L) :
    Real.log (1 + (s + a) ^ d / L) ≤
      Real.log (1 + (3 : ℝ) ^ d) + d * Real.log (Real.log L) := by
  have hL0 : 0 < L := by linarith
  have hl := Real.log_pos hL
  have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) d
  have hσp := growingSieveParameter_pos d L hL
  have hpow := Real.rpow_le_rpow (show 0 ≤ s + a by linarith)
    (show s + a ≤ 3 * growingSieveParameter d L by linarith) hd.le
  have he : (growingSieveParameter d L) ^ d = L * (Real.log L) ^ d := by
    rw [growingSieveParameter, Real.mul_rpow (Real.rpow_nonneg hL0.le _) hl.le,
      ← Real.rpow_mul hL0.le]
    have heq : (1 / d) * d = 1 := by field_simp
    rw [heq, Real.rpow_one]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hσp.le, he] at hpow
  have hfrac := div_le_div_of_nonneg_right hpow hL0.le
  have heq : ((3 : ℝ) ^ d * (L * Real.log L ^ d)) / L =
      (3 : ℝ) ^ d * Real.log L ^ d := by field_simp
  rw [heq] at hfrac
  have hy := Real.one_le_rpow hlog hd.le
  have hbase : 1 + (s + a) ^ d / L ≤ (1 + (3 : ℝ) ^ d) * Real.log L ^ d := by
    nlinarith
  have hb : 0 < 1 + (s + a) ^ d / L := by
    have := Real.rpow_nonneg (show 0 ≤ s + a by linarith) d
    positivity
  have h := Real.log_le_log hb hbase
  rw [Real.log_mul (by positivity : 1 + (3 : ℝ) ^ d ≠ 0)
    (Real.rpow_pos_of_pos hl d).ne', Real.log_rpow hl] at h
  exact h
theorem inflation_log_uniform_bound (d L a s : ℝ)
    (hd : 0 < d) (hL : 1 < L) (hlog : 1 ≤ Real.log L)
    (hσ : 1 ≤ growingSieveParameter d L) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : 3 ≤ s) (hcut : s ≤ 2 * growingSieveParameter d L) :
    Real.log (1 + (s + a) ^ d / L) ≤ inflationLogBudget d L * Real.log s := by
  have hL0 : 0 < L := by linarith
  have hls := Real.log_pos (show 1 < s by linarith)
  have hl3 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
  have hhalf := Real.rpow_pos_of_pos hL0 (1 / 2 : ℝ)
  have hB : 0 ≤ Real.log (1 + (3 : ℝ) ^ d) + d * Real.log (Real.log L) := by
    have hp := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) d
    have h1 := Real.log_nonneg (show 1 ≤ 1 + (3 : ℝ) ^ d by linarith)
    have h2 := Real.log_nonneg hlog
    positivity
  have hsmall : 0 ≤ (2 : ℝ) ^ d / (L ^ (1 / 2 : ℝ) * Real.log 3) := by positivity
  have hlarge : 0 ≤ 2 * d * (Real.log (1 + (3 : ℝ) ^ d) + d * Real.log (Real.log L)) /
      Real.log L := by positivity
  by_cases hc : s ≤ L ^ (1 / (2 * d))
  · have h := inflation_log_small_parameter d L a s hd hL0 ha ha1 (by linarith) hc
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hs
    have hm := mul_le_mul_of_nonneg_left hl hsmall
    have he : ((2 : ℝ) ^ d / (L ^ (1 / 2 : ℝ) * Real.log 3)) * Real.log 3 =
        (2 : ℝ) ^ d / L ^ (1 / 2 : ℝ) := by field_simp
    rw [he] at hm
    dsimp [inflationLogBudget]
    nlinarith [mul_nonneg hlarge hls.le]
  · have h := inflation_log_growing_parameter d L a s hd hL hlog hσ ha ha1 (by linarith) hcut
    have hl := Real.log_le_log (Real.rpow_pos_of_pos hL0 (1 / (2 * d))) (le_of_not_ge hc)
    rw [Real.log_rpow hL0] at hl
    have hd2 : 0 < 2 * d := by positivity
    have hlogL := Real.log_pos hL
    have hr : Real.log L ≤ 2 * d * Real.log s := by
      have he : (1 / (2 * d)) * Real.log L = Real.log L / (2 * d) := by ring
      rw [he] at hl
      have h := (div_le_iff₀ hd2).mp hl
      nlinarith
    have hm := mul_le_mul_of_nonneg_right hr hB
    have hb : Real.log (1 + (3 : ℝ) ^ d) + d * Real.log (Real.log L) ≤
        (2 * d * (Real.log (1 + (3 : ℝ) ^ d) + d * Real.log (Real.log L)) / Real.log L) *
          Real.log s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlogL]
      nlinarith
    dsimp [inflationLogBudget]
    nlinarith [mul_nonneg hsmall hls.le]
end Chen.LinearSieve
end

-- InflationSlopeLimit
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem tendsto_inflationLogBudget_zero (d : ℝ) :
    Tendsto (inflationLogBudget d) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun L : ℝ => (2 : ℝ) ^ d / (L ^ (1 / 2 : ℝ) * Real.log 3))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_mul_const
      (Real.log_pos (by norm_num : (1 : ℝ) < 3)))
  have hconst : Tendsto (fun L : ℝ => Real.log (1 + (3 : ℝ) ^ d) / Real.log L)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hloglog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hbig := (hconst.add (hloglog.const_mul d)).const_mul (2 * d)
  have h := hsmall.add hbig
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [] with L
  dsimp [inflationLogBudget, Function.comp_def]
  ring
theorem eventually_auxiliaryInflationSlope_small (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∀ s : ℝ, 3 ≤ s → s ≤ 2 * growingSieveParameter d (Real.log D) →
        auxiliaryInflationSlope d D a s ≤ ε * Real.log s := by
  have hbudget := ((tendsto_inflationLogBudget_zero d).const_mul (d + 1)).comp Real.tendsto_log_atTop
  simp only [mul_zero] at hbudget
  have hL := Real.tendsto_log_atTop.eventually_gt_atTop 1
  have hlog := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  have hσ := ((tendsto_growingSieveParameter_atTop d hd).comp Real.tendsto_log_atTop).eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (1 : ℝ), hL, hlog, hσ,
    hbudget.eventually (gt_mem_nhds hε)] with D hD hL hlog hσ hb
  dsimp only [Function.comp_def] at hlog hσ hb
  refine ⟨hD, ?_⟩
  intro a ha ha1 s hs hcut
  have h := inflation_log_uniform_bound d (Real.log D) a s hd hL hlog hσ ha ha1 hs hcut
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ d + 1 by linarith)
  have hsl := auxiliaryInflationSlope_le d D a s hd.le hD ha (by linarith)
  have hls := (Real.log_pos (show 1 < s by linarith)).le
  have he := mul_le_mul_of_nonneg_right (le_of_lt hb) hls
  nlinarith
end Chen.LinearSieve
end

-- InflationInitialSlope
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem auxiliaryInflationSlope_initial_bound (d D a s : ℝ)
    (hd : 0 < d) (hD : 1 < D) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hs : 0 < s) (hs3 : s ≤ 3) :
    auxiliaryInflationSlope d D a s ≤ (d + 1) * (4 : ℝ) ^ d / Real.log D := by
  have hL := Real.log_pos hD
  have hpow := Real.rpow_le_rpow (show 0 ≤ s + a by linarith)
    (show s + a ≤ 4 by linarith) hd.le
  have hfrac := div_le_div_of_nonneg_right hpow hL.le
  have hbase : 0 < 1 + (s + a) ^ d / Real.log D := by
    have := Real.rpow_nonneg (show 0 ≤ s + a by linarith) d
    positivity
  have hlog := Real.log_le_sub_one_of_pos hbase
  have hlog' : Real.log (1 + (s + a) ^ d / Real.log D) ≤ (4 : ℝ) ^ d / Real.log D := by linarith
  have h := (auxiliaryInflationSlope_le d D a s hd.le hD ha hs).trans
    (mul_le_mul_of_nonneg_left hlog' (by linarith))
  simpa only [mul_div_assoc] using h
theorem eventually_auxiliaryInflationSlope_small_from_two (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      ∀ s : ℝ, 2 ≤ s → s ≤ 2 * growingSieveParameter d (Real.log D) →
        auxiliaryInflationSlope d D a s ≤ ε * Real.log s := by
  have hlim : Tendsto (fun D : ℝ => (d + 1) * (4 : ℝ) ^ d / Real.log D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  filter_upwards [eventually_auxiliaryInflationSlope_small d ε hd hε,
    hlim.eventually (gt_mem_nhds (mul_pos hε hlog2))] with D hD hsmall
  refine ⟨hD.1, ?_⟩
  intro a ha ha1 s hs hcut
  by_cases hs3 : 3 ≤ s
  · exact hD.2 a ha ha1 s hs3 hcut
  · have h := auxiliaryInflationSlope_initial_bound d D a s hd hD.1 ha ha1 (by linarith) (le_of_not_ge hs3)
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hs) hε.le
    exact h.trans (hsmall.le.trans hl)
end Chen.LinearSieve
end

-- InflatedAuxiliaryMonotonicity
section
open Filter Set
namespace Chen.LinearSieve
theorem shiftedInflation_sq_auxiliary_antitone (d D a B k : ℝ)
    (H J : ℝ → ℝ) (hD : 1 < D) (ha : 0 ≤ a) (hk : 0 < k)
    (hc : ContinuousOn H (Ici 3))
    (hd : ∀ s, 3 < s → HasDerivAt (fun t => t ^ 2 * H t) (-s * J (s - 1)) s)
    (hn : ∀ s, 3 ≤ s → 0 ≤ H s)
    (hj : ∀ s, 3 ≤ s → k * s * Real.log s * H s ≤ J (s - 1))
    (hslope : ∀ s, 3 ≤ s → s ≤ B → auxiliaryInflationSlope d D a s ≤ (k / 2) * Real.log s) :
    AntitoneOn (fun s => shiftedAuxiliaryInflation d D a s * (s ^ 2 * H s)) (Icc 3 B) := by
  have hi : ∀ s, 3 ≤ s → HasDerivAt (shiftedAuxiliaryInflation d D a)
      (shiftedAuxiliaryInflation d D a s * auxiliaryInflationSlope d D a s) s :=
    fun s hs => hasDerivAt_shiftedAuxiliaryInflation d D a s hD (by linarith)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 3 B)
    (f' := fun s => shiftedAuxiliaryInflation d D a s * s *
      (auxiliaryInflationSlope d D a s * s * H s - J (s - 1)))
  · have hci : ContinuousOn (shiftedAuxiliaryInflation d D a) (Icc 3 B) :=
      fun s hs => (hi s hs.1).continuousAt.continuousWithinAt
    exact hci.mul ((continuousOn_id.pow 2).mul (hc.mono (fun _ hs => hs.1)))
  · intro s hs
    rw [interior_Icc] at hs
    apply HasDerivAt.hasDerivWithinAt
    apply ((hi s hs.1.le).mul (hd s hs.1)).congr_deriv
    ring
  · intro s hs
    rw [interior_Icc] at hs
    have hH := hn s hs.1.le
    have hlog := (Real.log_pos (show 1 < s by linarith [hs.1])).le
    have h := mul_le_mul_of_nonneg_right (hslope s hs.1.le hs.2.le)
      (mul_nonneg (show 0 ≤ s by linarith [hs.1]) hH)
    have hj' := hj s hs.1.le
    have hm : auxiliaryInflationSlope d D a s * s * H s - J (s - 1) ≤ 0 := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hk.le (show 0 ≤ s by linarith [hs.1])) hlog) hH]
    apply mul_nonpos_of_nonneg_of_nonpos _ hm
    apply mul_nonneg _ (by linarith [hs.1])
    unfold shiftedAuxiliaryInflation
    apply Real.rpow_nonneg
    have hp := Real.rpow_nonneg (show 0 ≤ s + a by linarith [hs.1]) d
    have hL := Real.log_pos hD
    positivity
theorem eventually_inflatedAuxiliary_antitone (d : ℝ) (hd : 0 < d) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      AntitoneOn (fun s => shiftedAuxiliaryInflation d D a s * (s ^ 2 * upperAuxiliaryError s))
        (Icc 3 (2 * growingSieveParameter d (Real.log D))) ∧
      AntitoneOn (fun s => shiftedAuxiliaryInflation d D a s * (s ^ 2 * lowerAuxiliaryError s))
        (Icc 3 (2 * growingSieveParameter d (Real.log D))) := by
  obtain ⟨k, K, hk, _, hshift⟩ := auxiliaryCrossShift_uniform_log_bounds
  filter_upwards [eventually_auxiliaryInflationSlope_small d (k / 2) hd (by positivity)] with D hD
  refine ⟨hD.1, ?_⟩
  intro a ha ha1
  constructor
  · apply shiftedInflation_sq_auxiliary_antitone d D a _ k upperAuxiliaryError lowerAuxiliaryError hD.1 ha hk
    · exact continuousOn_upperAuxiliaryError.mono (by intro s hs; change 1 < s; linarith [show 3 ≤ s from hs])
    · exact hasDerivAt_sq_mul_upperAuxiliaryError
    · exact fun s hs => upperAuxiliaryError_nonneg s (by linarith)
    · exact fun s hs => (hshift s hs).1.1
    · exact hD.2 a ha ha1
  · apply shiftedInflation_sq_auxiliary_antitone d D a _ k lowerAuxiliaryError upperAuxiliaryError hD.1 ha hk
    · exact continuousOn_lowerAuxiliaryError.mono (by intro s hs; change 0 < s; linarith [show 3 ≤ s from hs])
    · exact fun s hs => hasDerivAt_sq_mul_lowerAuxiliaryError s (by linarith)
    · exact fun s hs => lowerAuxiliaryError_nonneg s (by linarith)
    · exact fun s hs => (hshift s hs).2.1
    · exact hD.2 a ha ha1
end Chen.LinearSieve
end

-- InflatedAuxiliaryTransport
section
open Filter Set
namespace Chen.LinearSieve
theorem inflatedAuxiliaryError_transport_of_antitone (d δ D s t B : ℝ)
    (H : ℝ → ℝ) (hD : 1 < D) (hs : 3 ≤ s) (hst : s ≤ t) (ht : t ≤ B)
    (hanti : AntitoneOn (fun u => shiftedAuxiliaryInflation d D 0 u * (u ^ 2 * H u)) (Icc 3 B)) :
    inflatedAuxiliaryError d δ D t H ≤ (s / t) * inflatedAuxiliaryError d δ D s H := by
  have h := hanti ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
  simp only [shiftedAuxiliaryInflation, add_zero] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (Real.log_pos hD).le (-δ))
  have ht0 : 0 < t := by linarith
  apply (mul_le_mul_iff_left₀ ht0).mp
  unfold inflatedAuxiliaryError auxiliaryInflation auxiliaryErrorScale
  convert! hm using 1 <;> field_simp
theorem eventually_inflatedAuxiliaryError_transport (d δ : ℝ) (hd : 0 < d) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ s t : ℝ, 3 ≤ s → s ≤ t →
      t ≤ 2 * growingSieveParameter d (Real.log D) →
      (inflatedAuxiliaryError d δ D t upperAuxiliaryError ≤
        (s / t) * inflatedAuxiliaryError d δ D s upperAuxiliaryError) ∧
      (inflatedAuxiliaryError d δ D t lowerAuxiliaryError ≤
        (s / t) * inflatedAuxiliaryError d δ D s lowerAuxiliaryError) := by
  filter_upwards [eventually_inflatedAuxiliary_antitone d hd] with D hD
  refine ⟨hD.1, ?_⟩
  intro s t hs hst ht
  have hanti := hD.2 0 (by norm_num) (by norm_num)
  exact ⟨inflatedAuxiliaryError_transport_of_antitone d δ D s t _ _ hD.1 hs hst ht hanti.1,
    inflatedAuxiliaryError_transport_of_antitone d δ D s t _ _ hD.1 hs hst ht hanti.2⟩
end Chen.LinearSieve
end

-- InflatedLowerMonotonicity
section
open Filter Set
namespace Chen.LinearSieve
theorem shiftedInflation_sq_antitone_of_interior_bounds (d D a b B k : ℝ)
    (H J : ℝ → ℝ) (hD : 1 < D) (ha : 0 ≤ a) (hb : 0 < b)
    (hc : ContinuousOn H (Ici b))
    (hd : ∀ s, b < s → HasDerivAt (fun t => t ^ 2 * H t) (-s * J (s - 1)) s)
    (hn : ∀ s, b < s → 0 ≤ H s)
    (hj : ∀ s, b < s → k * s * Real.log s * H s ≤ J (s - 1))
    (hslope : ∀ s, b < s → s < B → auxiliaryInflationSlope d D a s ≤ k * Real.log s) :
    AntitoneOn (fun s => shiftedAuxiliaryInflation d D a s * (s ^ 2 * H s)) (Icc b B) := by
  have hi : ∀ s, b ≤ s → HasDerivAt (shiftedAuxiliaryInflation d D a)
      (shiftedAuxiliaryInflation d D a s * auxiliaryInflationSlope d D a s) s :=
    fun s hs => hasDerivAt_shiftedAuxiliaryInflation d D a s hD (by linarith)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc b B)
    (f' := fun s => shiftedAuxiliaryInflation d D a s * s *
      (auxiliaryInflationSlope d D a s * s * H s - J (s - 1)))
  · have hci : ContinuousOn (shiftedAuxiliaryInflation d D a) (Icc b B) :=
      fun s hs => (hi s hs.1).continuousAt.continuousWithinAt
    exact hci.mul ((continuousOn_id.pow 2).mul (hc.mono (fun _ hs => hs.1)))
  · intro s hs
    rw [interior_Icc] at hs
    apply HasDerivAt.hasDerivWithinAt
    apply ((hi s hs.1.le).mul (hd s hs.1)).congr_deriv
    ring
  · intro s hs
    rw [interior_Icc] at hs
    have hH := hn s hs.1
    have h := mul_le_mul_of_nonneg_right (hslope s hs.1 hs.2)
      (mul_nonneg (show 0 ≤ s by linarith [hs.1]) hH)
    have hj' := hj s hs.1
    have hm : auxiliaryInflationSlope d D a s * s * H s - J (s - 1) ≤ 0 := by nlinarith
    apply mul_nonpos_of_nonneg_of_nonpos _ hm
    apply mul_nonneg _ (by linarith [hs.1])
    unfold shiftedAuxiliaryInflation
    apply Real.rpow_nonneg
    have hp := Real.rpow_nonneg (show 0 ≤ s + a by linarith [hs.1]) d
    have hL := Real.log_pos hD
    positivity
theorem eventually_inflatedLowerAuxiliary_antitone (d : ℝ) (hd : 0 < d) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      AntitoneOn (fun s => shiftedAuxiliaryInflation d D a s * (s ^ 2 * lowerAuxiliaryError s))
        (Icc 2 (2 * growingSieveParameter d (Real.log D))) := by
  obtain ⟨k, K, hk, _, hshift⟩ := lowerAuxiliaryError_uniform_log_shift
  filter_upwards [eventually_auxiliaryInflationSlope_small_from_two d k hd hk] with D hD
  refine ⟨hD.1, ?_⟩
  intro a ha ha1
  apply shiftedInflation_sq_antitone_of_interior_bounds d D a 2 _ k
    lowerAuxiliaryError upperAuxiliaryError hD.1 ha (by norm_num)
  · exact continuousOn_lowerAuxiliaryError.mono (by intro s hs; change 0 < s; linarith [show 2 ≤ s from hs])
  · exact hasDerivAt_sq_mul_lowerAuxiliaryError
  · exact fun s hs => lowerAuxiliaryError_nonneg s (by linarith)
  · exact fun s hs => (hshift s hs).1
  · exact fun s hs hcut => hD.2 a ha ha1 s hs.le hcut.le
theorem eventually_inflatedLowerAuxiliaryError_transport (d δ : ℝ) (hd : 0 < d) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ s t : ℝ, 2 ≤ s → s ≤ t →
      t ≤ 2 * growingSieveParameter d (Real.log D) →
      inflatedAuxiliaryError d δ D t lowerAuxiliaryError ≤
        (s / t) * inflatedAuxiliaryError d δ D s lowerAuxiliaryError := by
  filter_upwards [eventually_inflatedLowerAuxiliary_antitone d hd] with D hD
  refine ⟨hD.1, ?_⟩
  intro s t hs hst ht
  have h := hD.2 0 (by norm_num) (by norm_num) ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst
  simp only [shiftedAuxiliaryInflation, add_zero] at h
  have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (Real.log_pos hD.1).le (-δ))
  have ht0 : 0 < t := by linarith
  apply (mul_le_mul_iff_left₀ ht0).mp
  unfold inflatedAuxiliaryError auxiliaryInflation auxiliaryErrorScale
  convert! hm using 1 <;> field_simp
end Chen.LinearSieve
end

-- InflatedChildWeight
section
open Filter Set
namespace Chen.LinearSieve
noncomputable def inflatedChildAuxiliaryWeight (d δ D t : ℝ) (H : ℝ → ℝ) : ℝ :=
  auxiliaryChildInflation d D t * childAuxiliaryWeight δ t * H (t - 1)
theorem inflatedChildAuxiliaryWeight_nonneg (d δ D t : ℝ) (H : ℝ → ℝ)
    (hD : 1 < D) (ht : 1 < t) (hH : 0 ≤ H (t - 1)) :
    0 ≤ inflatedChildAuxiliaryWeight d δ D t H := by
  apply mul_nonneg (mul_nonneg _ (childAuxiliaryWeight_nonneg δ t ht)) hH
  unfold auxiliaryChildInflation
  apply Real.rpow_nonneg
  have hp := Real.rpow_nonneg (show 0 ≤ t by linarith) d
  have hL := Real.log_pos hD
  positivity
theorem inflatedChildAuxiliaryWeight_factorization (d δ D t : ℝ) (H : ℝ → ℝ)
    (ht : 1 < t) :
    t * inflatedChildAuxiliaryWeight d δ D t H =
      (shiftedAuxiliaryInflation d D 1 (t - 1) * ((t - 1) ^ 2 * H (t - 1))) *
        (t / (t - 1)) ^ (δ + 1) := by
  have ht1 : 0 < t - 1 := by linarith
  have hr : 0 < t / (t - 1) := div_pos (by linarith) ht1
  rw [Real.rpow_add hr, Real.rpow_one]
  unfold inflatedChildAuxiliaryWeight auxiliaryChildInflation shiftedAuxiliaryInflation childAuxiliaryWeight
  simp only [sub_add_cancel]
  field_simp
theorem inflatedChildAuxiliaryWeight_antitone_of_shifted (d δ D b B : ℝ)
    (H : ℝ → ℝ) (hδ : -1 ≤ δ) (hD : 1 < D) (hb : 0 < b)
    (hH : ∀ s ∈ Icc b B, 0 ≤ H s)
    (hanti : AntitoneOn (fun s => shiftedAuxiliaryInflation d D 1 s * (s ^ 2 * H s)) (Icc b B)) :
    AntitoneOn (fun t => t * inflatedChildAuxiliaryWeight d δ D t H) (Icc (b + 1) (B + 1)) := by
  intro s hs t ht hst
  have hs1 : 1 < s := by linarith [hs.1]
  have ht1 : 1 < t := by linarith [ht.1]
  have hsm : s - 1 ∈ Icc b B := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htm : t - 1 ∈ Icc b B := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hΛ := hanti hsm htm (by linarith)
  have hr : t / (t - 1) ≤ s / (s - 1) := by
    apply (div_le_div_iff₀ (by linarith : 0 < t - 1) (by linarith : 0 < s - 1)).mpr
    nlinarith
  have hp := Real.rpow_le_rpow (div_nonneg (by linarith : 0 ≤ t) (by linarith)) hr (by linarith : 0 ≤ δ + 1)
  have hΛs : 0 ≤ shiftedAuxiliaryInflation d D 1 (s - 1) * ((s - 1) ^ 2 * H (s - 1)) := by
    apply mul_nonneg _ (mul_nonneg (sq_nonneg _) (hH _ hsm))
    unfold shiftedAuxiliaryInflation
    apply Real.rpow_nonneg
    have hL := Real.log_pos hD
    have hr := Real.rpow_nonneg (show 0 ≤ s - 1 + 1 by linarith) d
    positivity
  have h := mul_le_mul hΛ hp (Real.rpow_nonneg (by positivity) _) hΛs
  simpa only [inflatedChildAuxiliaryWeight_factorization d δ D t H ht1,
    inflatedChildAuxiliaryWeight_factorization d δ D s H hs1] using h
theorem eventually_inflatedChildLowerWeight_antitone (d δ : ℝ) (hd : 0 < d) (hδ : -1 ≤ δ) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧
      AntitoneOn (fun t => t * inflatedChildAuxiliaryWeight d δ D t lowerAuxiliaryError)
        (Icc 3 (2 * growingSieveParameter d (Real.log D) + 1)) := by
  filter_upwards [eventually_inflatedLowerAuxiliary_antitone d hd] with D hD
  refine ⟨hD.1, ?_⟩
  convert! inflatedChildAuxiliaryWeight_antitone_of_shifted d δ D 2 _ lowerAuxiliaryError
    hδ hD.1 (by norm_num) (fun s hs => lowerAuxiliaryError_nonneg s (by linarith [hs.1]))
    (hD.2 1 (by norm_num) le_rfl) using 1
  norm_num
theorem eventually_inflatedChildUpperWeight_antitone_above_four (d δ : ℝ)
    (hd : 0 < d) (hδ : -1 ≤ δ) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧
      AntitoneOn (fun t => t * inflatedChildAuxiliaryWeight d δ D t upperAuxiliaryError)
        (Icc 4 (2 * growingSieveParameter d (Real.log D) + 1)) := by
  filter_upwards [eventually_inflatedAuxiliary_antitone d hd] with D hD
  refine ⟨hD.1, ?_⟩
  convert! inflatedChildAuxiliaryWeight_antitone_of_shifted d δ D 3 _ upperAuxiliaryError
    hδ hD.1 (by norm_num) (fun s hs => upperAuxiliaryError_nonneg s (by linarith [hs.1]))
    (hD.2 1 (by norm_num) le_rfl).1 using 1
  norm_num
end Chen.LinearSieve
end

-- ChildInflationDerivative
section
open Set
namespace Chen.LinearSieve
theorem continuousAt_auxiliaryInflationSlope (d D a s : ℝ) (hD : 1 < D) (hs : 0 < s + a) :
    ContinuousAt (auxiliaryInflationSlope d D a) s := by
  have hL := Real.log_pos hD
  have hp := Real.rpow_pos_of_pos hs d
  have hb : 0 < 1 + (s + a) ^ d / Real.log D := by positivity
  have hden : 0 < Real.log D + (s + a) ^ d := by positivity
  have hc : ContinuousAt (fun t : ℝ => t + a) s := continuousAt_id.add continuousAt_const
  have hpow := hc.rpow_const (p := d) (Or.inl hs.ne')
  have hpowm := hc.rpow_const (p := d - 1) (Or.inl hs.ne')
  have hnum : ContinuousAt (fun t : ℝ => d * t * (t + a) ^ (d - 1)) s :=
    (continuousAt_const.mul continuousAt_id).mul hpowm
  exact ((continuousAt_const.add (hpow.div_const (Real.log D))).log hb.ne').add
    (hnum.div (continuousAt_const.add hpow) hden.ne')
theorem hasDerivAt_auxiliaryChildInflation (d D s : ℝ) (hD : 1 < D) (hs : 0 < s) :
    HasDerivAt (auxiliaryChildInflation d D)
      (auxiliaryChildInflation d D s * auxiliaryInflationSlope d D 1 (s - 1)) s := by
  have h := (hasDerivAt_shiftedAuxiliaryInflation d D 1 (s - 1) hD (by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  unfold auxiliaryChildInflation
  simpa only [Function.comp_def, shiftedAuxiliaryInflation, auxiliaryChildInflation,
    sub_add_cancel, mul_one, id_eq] using h
theorem continuousOn_auxiliaryChildInflation (d D : ℝ) (hD : 1 < D) :
    ContinuousOn (auxiliaryChildInflation d D) (Ioi 0) :=
  fun s hs => (hasDerivAt_auxiliaryChildInflation d D s hD hs).continuousAt.continuousWithinAt
noncomputable def childInflationPrimeSlope (d D t : ℝ) : ℝ :=
  auxiliaryChildInflation d D (sieveParameter D t) *
    auxiliaryInflationSlope d D 1 (sieveParameter D t - 1) * (-Real.log D * logSieveKernel t)
theorem hasDerivAt_childInflationPrimeWeight (d D t : ℝ) (hD : 1 < D) (ht : 1 < t) :
    HasDerivAt (fun t => auxiliaryChildInflation d D (sieveParameter D t))
      (childInflationPrimeSlope d D t) t :=
  (hasDerivAt_auxiliaryChildInflation d D (sieveParameter D t) hD (sieveParameter_pos hD ht)).comp t
    (hasDerivAt_sieveParameter D t ht)
theorem continuousOn_childInflationPrimeSlope (d D w z : ℝ) (hD : 1 < D) (hw : 2 ≤ w) :
    ContinuousOn (childInflationPrimeSlope d D) (Icc w z) := by
  have hu := continuousOn_sieveParameter D w z hw
  have hi := (continuousOn_auxiliaryChildInflation d D hD).comp hu
    (fun t ht => sieveParameter_pos hD (by linarith [ht.1]))
  have hsl : ContinuousOn (fun t => auxiliaryInflationSlope d D 1 (sieveParameter D t - 1)) (Icc w z) := by
    intro t ht
    have hp := sieveParameter_pos hD (show 1 < t by linarith [ht.1])
    exact (continuousAt_auxiliaryInflationSlope d D 1 (sieveParameter D t - 1) hD (by linarith)).comp_continuousWithinAt
      (f := fun x : ℝ => sieveParameter D x - 1)
      ((hu t ht).sub continuousWithinAt_const)
  exact (hi.mul hsl).mul (continuousOn_const.mul (continuousOn_logSieveKernel w z hw))
end Chen.LinearSieve
end

-- InflatedWeightRegularity
section
open Set MeasureTheory
namespace Chen.LinearSieve
theorem continuousOn_inflatedChildAuxiliaryWeight (d δ D a b c : ℝ) (H : ℝ → ℝ)
    (hD : 1 < D) (ha : 0 ≤ a) (hb : a + 1 < b) (hH : ContinuousOn H (Ioi a)) :
    ContinuousOn (fun t => inflatedChildAuxiliaryWeight d δ D t H) (Icc b c) := by
  have hp : ∀ t ∈ Icc b c, 1 < t := by intro t ht; linarith [ht.1]
  have hi := (continuousOn_auxiliaryChildInflation d D hD).mono
    (show Icc b c ⊆ Ioi 0 from fun t ht => by change 0 < t; linarith [hp t ht])
  have hw := (continuousOn_childAuxiliaryWeight δ).mono hp
  have hh := hH.comp (continuousOn_id.sub continuousOn_const)
    (show MapsTo (fun t : ℝ => t - 1) (Icc b c) (Ioi a) from
      fun t ht => by change a < t - 1; linarith [ht.1])
  exact (hi.mul hw).mul hh
noncomputable def inflatedAuxiliaryPrimeSlope (d δ : ℝ) (H S : ℝ → ℝ) (D t : ℝ) : ℝ :=
  childInflationPrimeSlope d D t *
    (childAuxiliaryWeight δ (sieveParameter D t) * H (sieveParameter D t - 1)) +
  auxiliaryChildInflation d D (sieveParameter D t) * auxiliaryPrimeSlope δ H S D t
theorem hasDerivWithinAt_inflatedAuxiliaryPrimeWeight_right
    (d δ D t : ℝ) (H S : ℝ → ℝ) (hD : 1 < D) (ht : 1 < t)
    (hs : 1 < sieveParameter D t)
    (hH : HasDerivWithinAt H
      (-(S (sieveParameter D t - 1) + 2 * H (sieveParameter D t - 1)) /
        (sieveParameter D t - 1)) (Iio (sieveParameter D t - 1)) (sieveParameter D t - 1)) :
    HasDerivWithinAt (fun t => inflatedChildAuxiliaryWeight d δ D (sieveParameter D t) H)
      (inflatedAuxiliaryPrimeSlope d δ H S D t) (Ioi t) t := by
  have hi := (hasDerivAt_childInflationPrimeWeight d D t hD ht).hasDerivWithinAt (s := Ioi t)
  have hh := hasDerivWithinAt_auxiliaryPrimeWeight_right δ D t H S hD ht hs hH
  have hd := hi.mul hh
  convert! hd using 1
  · funext x
    dsimp [inflatedChildAuxiliaryWeight]
    ring
theorem integrableOn_inflatedAuxiliaryPrimeSlope (d δ D w z a : ℝ) (H S : ℝ → ℝ)
    (hD : 1 < D) (hw : 2 ≤ w) (ha : 0 ≤ a) (hs : a + 1 < sieveParameter D z)
    (hH : ContinuousOn H (Ioi a))
    (hS : IntegrableOn (fun t => S (sieveParameter D t - 1)) (Icc w z)) :
    IntegrableOn (inflatedAuxiliaryPrimeSlope d δ H S D) (Icc w z) := by
  have hu := continuousOn_sieveParameter D w z hw
  have hpos : ∀ t ∈ Icc w z, a + 1 < sieveParameter D t :=
    fun t ht => hs.trans_le (sieveParameter_mem_Icc hD hw ht).1
  have huc : ∀ t ∈ Icc w z, 1 < sieveParameter D t := by
    intro t ht
    linarith [hpos t ht]
  have hi := (continuousOn_auxiliaryChildInflation d D hD).comp hu
    (fun t ht => sieveParameter_pos hD (by linarith [ht.1]))
  have hweight := (continuousOn_childAuxiliaryWeight δ).comp hu huc
  have hshift := hH.comp (hu.sub continuousOn_const)
    (fun t ht => by change a < sieveParameter D t - 1; linarith [hpos t ht])
  have hfirst := ((continuousOn_childInflationPrimeSlope d D w z hD hw).mul
    (hweight.mul hshift)).integrableOn_Icc (μ := volume)
  have hsecond := (integrableOn_auxiliaryPrimeSlope δ D w z a H S hD hw ha hs hH hS).mul_continuousOn hi isCompact_Icc
  apply (hfirst.add hsecond).congr_fun _ measurableSet_Icc
  intro t _
  dsimp [inflatedAuxiliaryPrimeSlope]
  ring
end Chen.LinearSieve
end

-- BuchstabMonotoneRight
section
open Set Filter MeasureTheory
open scoped Topology
namespace Chen.LinearSieve
theorem right_derivative_nonneg_of_monotoneOn (w z t : ℝ) (f : ℝ → ℝ) (g : ℝ)
    (ht : t ∈ Ioo w z) (hm : MonotoneOn f (Icc w z))
    (hd : HasDerivWithinAt f g (Ioi t) t) : 0 ≤ g := by
  have ha : AccPt t (𝓟 (Ioc t z)) := by
    rw [accPt_principal_iff_nhdsWithin]
    have he : Ioc t z \ {t} = Ioc t z := by
      ext x
      simp only [Set.mem_sdiff, mem_Ioc, mem_singleton_iff]
      constructor
      · exact fun h => h.1
      · intro h
        exact ⟨h, ne_of_gt h.1⟩
    rw [he]
    exact left_nhdsWithin_Ioc_neBot ht.2
  exact (hd.mono (fun _ hx => hx.1)).nonneg_of_monotoneOn ha
    (hm.mono (fun x hx => ⟨ht.1.le.trans hx.1.le, hx.2⟩))
theorem weighted_buchstab_partial_summation_monotone_right [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ w : ℝ, ∀ z : ℕ, 2 ≤ w → w ≤ z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ f g : ℝ → ℝ, ContinuousOn f (Icc w (z : ℝ)) →
        (∀ t ∈ Ioo w (z : ℝ), HasDerivWithinAt f (g t) (Ioi t) t) →
        IntegrableOn g (Icc w (z : ℝ)) →
        (∀ t ∈ Icc w (z : ℝ), 0 ≤ f t) → MonotoneOn f (Icc w (z : ℝ)) →
        (∀ t ∈ Icc w (z : ℝ), f t * Real.log z ≤ f z * Real.log t) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z, f p * buchstabCoefficient P z p) ≤
          Real.log z * (∫ t in Ioc w (z : ℝ), f t * logSieveKernel t) +
            2 * K * f z / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_partial_summation_of_hasDeriv_right
  refine ⟨K, hK, ?_⟩
  intro w z hw hwz P hP hodd f g hfc hfd hgi hfn hfm hscale
  apply hb w z hw hwz P hP hodd f (fun t => max (g t) 0) hfc
  · intro t ht
    rw [max_eq_left (right_derivative_nonneg_of_monotoneOn w z t f (g t) ht hfm (hfd t ht))]
    exact hfd t ht
  · exact hgi.pos_part
  · exact hfn
  · exact fun t _ => le_max_right _ _
  · exact hscale
end Chen.LinearSieve
end

-- InflatedChildInitialWeight
section
open Filter Set
open scoped Topology
namespace Chen.LinearSieve
noncomputable def inflatedUpperInitialWeight (d δ D t : ℝ) : ℝ :=
  shiftedAuxiliaryInflation d D 1 (t - 1) * (t / (t - 1)) ^ (δ + 1) * linearSieveInitialConstant
theorem inflatedChildUpperWeight_initial (d δ D t : ℝ) (ht : 2 < t) (ht4 : t ≤ 4) :
    t * inflatedChildAuxiliaryWeight d δ D t upperAuxiliaryError = inflatedUpperInitialWeight d δ D t := by
  rw [inflatedChildAuxiliaryWeight_factorization d δ D t upperAuxiliaryError (by linarith),
    sq_mul_upperAuxiliaryError_initial (t - 1) (by linarith) (by linarith)]
  unfold inflatedUpperInitialWeight
  ring
theorem hasDerivAt_auxiliaryRatioPower (κ t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun t : ℝ => (t / (t - 1)) ^ κ)
      ((t / (t - 1)) ^ κ * (-κ / (t * (t - 1)))) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have hr : 0 < t / (t - 1) := div_pos (by linarith) (by linarith)
  apply ((((hasDerivAt_id t).div ((hasDerivAt_id t).sub_const 1) ht1).rpow_const
    (p := κ) (Or.inl hr.ne'))).congr_deriv
  dsimp only [Pi.div_apply, id_eq]
  rw [Real.rpow_sub hr, Real.rpow_one]
  field_simp
  ring
theorem hasDerivAt_inflatedUpperInitialWeight (d δ D t : ℝ) (hD : 1 < D) (ht : 1 < t) :
    HasDerivAt (inflatedUpperInitialWeight d δ D)
      (inflatedUpperInitialWeight d δ D t *
        (auxiliaryInflationSlope d D 1 (t - 1) - (δ + 1) / (t * (t - 1)))) t := by
  have hi := (hasDerivAt_shiftedAuxiliaryInflation d D 1 (t - 1) hD (by linarith)).comp t
    ((hasDerivAt_id t).sub_const 1)
  apply ((hi.mul (hasDerivAt_auxiliaryRatioPower (δ + 1) t ht)).mul_const linearSieveInitialConstant).congr_deriv
  dsimp only [Function.comp_def, id_eq, inflatedUpperInitialWeight]
  ring
theorem eventually_inflatedUpperInitialWeight_antitone (d δ : ℝ) (hd : 0 < d) (hδ : -1 < δ) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ AntitoneOn (inflatedUpperInitialWeight d δ D) (Icc 2 4) := by
  have hlim : Tendsto (fun D : ℝ => (d + 1) * (4 : ℝ) ^ d / Real.log D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), hlim.eventually (gt_mem_nhds
    (show 0 < (δ + 1) / 12 by linarith))] with D hD hsmall
  refine ⟨hD, ?_⟩
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 2 4)
    (f' := fun t => inflatedUpperInitialWeight d δ D t *
      (auxiliaryInflationSlope d D 1 (t - 1) - (δ + 1) / (t * (t - 1))))
  · exact fun t ht => (hasDerivAt_inflatedUpperInitialWeight d δ D t hD
      (by linarith [ht.1])).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_inflatedUpperInitialWeight d δ D t hD (by linarith [ht.1])).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hs := auxiliaryInflationSlope_initial_bound d D 1 (t - 1) hd hD
      (by norm_num) le_rfl (by linarith) (by linarith [ht.2])
    have hfrac : (δ + 1) / 12 ≤ (δ + 1) / (t * (t - 1)) := by
      apply div_le_div_of_nonneg_left (by linarith) (by positivity)
      nlinarith [ht.1, ht.2]
    apply mul_nonpos_of_nonneg_of_nonpos _ (by linarith)
    unfold inflatedUpperInitialWeight shiftedAuxiliaryInflation
    have hA := linearSieveInitialConstant_ge_three
    have hL := Real.log_pos hD
    have hp := Real.rpow_nonneg (show 0 ≤ t - 1 + 1 by linarith) d
    have hbase : 0 ≤ 1 + (t - 1 + 1) ^ d / Real.log D := by positivity
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hbase _)
      (Real.rpow_nonneg (by positivity) _)) (by linarith)
theorem eventually_inflatedChildUpperWeight_antitone (d δ : ℝ) (hd : 0 < d) (hδ : -1 < δ) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧
      AntitoneOn (fun t => t * inflatedChildAuxiliaryWeight d δ D t upperAuxiliaryError)
        (Ioc 2 (2 * growingSieveParameter d (Real.log D) + 1)) := by
  filter_upwards [eventually_inflatedUpperInitialWeight_antitone d δ hd hδ,
    eventually_inflatedChildUpperWeight_antitone_above_four d δ hd hδ.le] with D hi hg
  refine ⟨hi.1, ?_⟩
  have hinit : AntitoneOn (fun t => t * inflatedChildAuxiliaryWeight d δ D t upperAuxiliaryError) (Ioc 2 4) := by
    intro s hs t ht hst
    dsimp only
    rw [inflatedChildUpperWeight_initial d δ D s hs.1 hs.2,
      inflatedChildUpperWeight_initial d δ D t ht.1 ht.2]
    exact hi.2 ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ hst
  intro s hs t ht hst
  by_cases hs4 : 4 ≤ s
  · exact hg.2 ⟨hs4, hs.2⟩ ⟨hs4.trans hst, ht.2⟩ hst
  · by_cases ht4 : t ≤ 4
    · exact hinit ⟨hs.1, le_of_not_ge hs4⟩ ⟨ht.1, ht4⟩ hst
    · exact (hg.2 ⟨le_rfl, (le_of_not_ge ht4).trans ht.2⟩
        ⟨le_of_not_ge ht4, ht.2⟩ (le_of_not_ge ht4)).trans
        (hinit ⟨hs.1, le_of_not_ge hs4⟩ (by norm_num) (le_of_not_ge hs4))
end Chen.LinearSieve
end

-- InflatedPrimeWeight
section
open Filter Set
namespace Chen.LinearSieve
theorem sieveParameter_weight_monotone_of_weighted_antitone (D w z : ℝ)
    (hD : 1 < D) (hw : 2 ≤ w) (H : ℝ → ℝ)
    (hn : ∀ s ∈ Icc (sieveParameter D z) (sieveParameter D w), 0 ≤ H s)
    (ha : AntitoneOn (fun s => s * H s) (Icc (sieveParameter D z) (sieveParameter D w))) :
    MonotoneOn (fun t => H (sieveParameter D t)) (Icc w z) := by
  intro x hx y hy hxy
  have hxs := sieveParameter_mem_Icc hD hw hx
  have hys := sieveParameter_mem_Icc hD hw hy
  have hst := sieveParameter_antitone hD (by change 1 < x; linarith [hx.1])
    (by change 1 < y; linarith [hy.1]) hxy
  have h := ha hys hxs hst
  have hm := mul_le_mul_of_nonneg_right hst (hn _ hxs)
  have hspos := sieveParameter_pos hD (show 1 < y by linarith [hy.1])
  dsimp only at h ⊢
  nlinarith
theorem eventually_inflatedPrimeLowerWeight_shape (d δ : ℝ) (hd : 0 < d) (hδ : -1 ≤ δ) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      3 ≤ sieveParameter D z → sieveParameter D w ≤ 2 * growingSieveParameter d (Real.log D) + 1 →
      MonotoneOn (fun t => inflatedChildAuxiliaryWeight d δ D (sieveParameter D t) lowerAuxiliaryError) (Icc w z) ∧
      ∀ t ∈ Icc w z,
        inflatedChildAuxiliaryWeight d δ D (sieveParameter D t) lowerAuxiliaryError * Real.log z ≤
          inflatedChildAuxiliaryWeight d δ D (sieveParameter D z) lowerAuxiliaryError * Real.log t := by
  filter_upwards [eventually_inflatedChildLowerWeight_antitone d δ hd hδ] with D hD
  refine ⟨hD.1, ?_⟩
  intro w z hw hwz hs hcut
  have ha := hD.2.mono (show Icc (sieveParameter D z) (sieveParameter D w) ⊆
      Icc 3 (2 * growingSieveParameter d (Real.log D) + 1) from
    fun _ ht => ⟨hs.trans ht.1, ht.2.trans hcut⟩)
  refine ⟨sieveParameter_weight_monotone_of_weighted_antitone D w z hD.1 hw
    (fun s => inflatedChildAuxiliaryWeight d δ D s lowerAuxiliaryError) ?_ ha,
    sieveParameter_weight_log_growth D w z hD.1 hw hwz _ ha⟩
  intro s ht
  exact inflatedChildAuxiliaryWeight_nonneg d δ D s lowerAuxiliaryError hD.1
    (by linarith [ht.1]) (lowerAuxiliaryError_nonneg _ (by linarith [ht.1]))
theorem eventually_inflatedPrimeUpperWeight_shape (d δ : ℝ) (hd : 0 < d) (hδ : -1 < δ) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      2 < sieveParameter D z → sieveParameter D w ≤ 2 * growingSieveParameter d (Real.log D) + 1 →
      MonotoneOn (fun t => inflatedChildAuxiliaryWeight d δ D (sieveParameter D t) upperAuxiliaryError) (Icc w z) ∧
      ∀ t ∈ Icc w z,
        inflatedChildAuxiliaryWeight d δ D (sieveParameter D t) upperAuxiliaryError * Real.log z ≤
          inflatedChildAuxiliaryWeight d δ D (sieveParameter D z) upperAuxiliaryError * Real.log t := by
  filter_upwards [eventually_inflatedChildUpperWeight_antitone d δ hd hδ] with D hD
  refine ⟨hD.1, ?_⟩
  intro w z hw hwz hs hcut
  have ha := hD.2.mono (show Icc (sieveParameter D z) (sieveParameter D w) ⊆
      Ioc 2 (2 * growingSieveParameter d (Real.log D) + 1) from
    fun _ ht => ⟨hs.trans_le ht.1, ht.2.trans hcut⟩)
  refine ⟨sieveParameter_weight_monotone_of_weighted_antitone D w z hD.1 hw
    (fun s => inflatedChildAuxiliaryWeight d δ D s upperAuxiliaryError) ?_ ha,
    sieveParameter_weight_log_growth D w z hD.1 hw hwz _ ha⟩
  intro s ht
  exact inflatedChildAuxiliaryWeight_nonneg d δ D s upperAuxiliaryError hD.1
    (by linarith [ht.1]) (upperAuxiliaryError_nonneg _ (by linarith [ht.1]))
end Chen.LinearSieve
end

-- BuchstabInflatedParameter
section
open Set MeasureTheory
namespace Chen.LinearSieve
theorem weighted_buchstab_inflated_parameter_bound [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ d δ a : ℝ, ∀ H S : ℝ → ℝ,
      0 ≤ a → ContinuousOn H (Ioi a) → (∀ s ∈ Ioi a, 0 ≤ H s) →
      (∀ s ∈ Ioi a, HasDerivWithinAt H (-(S s + 2 * H s) / s) (Iio s) s) →
      ∀ D w : ℝ, ∀ z : ℕ, 1 < D → 2 ≤ w → w ≤ z → a + 1 < sieveParameter D z →
      IntegrableOn (fun t => S (sieveParameter D t - 1)) (Icc w (z : ℝ)) →
      MonotoneOn (fun t => inflatedChildAuxiliaryWeight d δ D (sieveParameter D t) H) (Icc w (z : ℝ)) →
      (∀ t ∈ Icc w (z : ℝ),
        inflatedChildAuxiliaryWeight d δ D (sieveParameter D t) H * Real.log z ≤
          inflatedChildAuxiliaryWeight d δ D (sieveParameter D z) H * Real.log t) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        (∑ p ∈ Finset.Ioc ⌊w⌋₊ z, inflatedChildAuxiliaryWeight d δ D (sieveParameter D p) H *
          buchstabCoefficient P z p) ≤
        (1 / sieveParameter D z) * (∫ s in Ioc (sieveParameter D z) (sieveParameter D w),
          inflatedChildAuxiliaryWeight d δ D s H) +
        2 * K * inflatedChildAuxiliaryWeight d δ D (sieveParameter D z) H / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_partial_summation_monotone_right
  refine ⟨K, hK, ?_⟩
  intro d δ a H S ha hHc hHn hleft D w z hD hw hwz hs hSi hmono hscale P hP hodd
  have hpos : ∀ t ∈ Icc w (z : ℝ), a + 1 < sieveParameter D t :=
    fun t ht => hs.trans_le (sieveParameter_mem_Icc hD hw ht).1
  have hqc := continuousOn_inflatedChildAuxiliaryWeight d δ D a
    (sieveParameter D z) (sieveParameter D w) H hD ha hs hHc
  have hfc := hqc.comp (continuousOn_sieveParameter D w z hw)
    (fun t ht => sieveParameter_mem_Icc hD hw ht)
  have h := hb w z hw hwz P hP hodd _ (inflatedAuxiliaryPrimeSlope d δ H S D) hfc
    (fun t ht => hasDerivWithinAt_inflatedAuxiliaryPrimeWeight_right d δ D t H S hD
      (by linarith [ht.1]) (by linarith [hpos t ⟨ht.1.le, ht.2.le⟩])
      (hleft _ (by change a < sieveParameter D t - 1; linarith [hpos t ⟨ht.1.le, ht.2.le⟩])))
    (integrableOn_inflatedAuxiliaryPrimeSlope d δ D w z a H S hD hw ha hs hHc hSi)
    (fun t ht => inflatedChildAuxiliaryWeight_nonneg d δ D _ H hD
      (by linarith [hpos t ht]) (hHn _ (by change a < sieveParameter D t - 1; linarith [hpos t ht])))
    hmono hscale
  dsimp only [Function.comp_def] at h
  rwa [integral_sieveParameter_substitution D w z hD hw hwz _ hqc] at h
end Chen.LinearSieve
end

-- BuchstabInflated
section
open Set MeasureTheory Filter
namespace Chen.LinearSieve
theorem weighted_buchstab_inflated_lower [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ d δ : ℝ, 0 < d → -1 ≤ δ → ∀ᶠ D in atTop,
      ∀ w : ℝ, ∀ z : ℕ, 2 ≤ w → w ≤ z → 3 ≤ sieveParameter D z →
      sieveParameter D w ≤ 2 * growingSieveParameter d (Real.log D) + 1 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
        inflatedChildAuxiliaryWeight d δ D (sieveParameter D p) lowerAuxiliaryError * buchstabCoefficient P z p) ≤
      (1 / sieveParameter D z) * (∫ s in Ioc (sieveParameter D z) (sieveParameter D w),
        inflatedChildAuxiliaryWeight d δ D s lowerAuxiliaryError) +
      2 * K * inflatedChildAuxiliaryWeight d δ D (sieveParameter D z) lowerAuxiliaryError / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_inflated_parameter_bound
  refine ⟨K, hK, ?_⟩
  intro d δ hd hδ
  filter_upwards [eventually_inflatedPrimeLowerWeight_shape d δ hd hδ] with D hshape
  intro w z hw hwz hs hcut P hP hodd
  have hu : ContinuousOn (fun t => sieveParameter D t - 1) (Icc w (z : ℝ)) :=
    (continuousOn_sieveParameter D w z hw).sub continuousOn_const
  have hum : Measurable (fun t => sieveParameter D t - 1) := by unfold sieveParameter; fun_prop
  have hSi := integrableOn_lowerAuxiliaryLeftSource_comp w z _ hu hum
  have h := hshape.2 w z hw hwz hs hcut
  exact hb d δ 0 lowerAuxiliaryError lowerAuxiliaryLeftSource le_rfl
    continuousOn_lowerAuxiliaryError (fun s hs => lowerAuxiliaryError_nonneg s hs)
    (fun s hs => hasDerivWithinAt_lowerAuxiliaryError_left s hs)
    D w z hshape.1 hw hwz (by linarith) hSi h.1 h.2 P hP hodd
theorem weighted_buchstab_inflated_upper [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ d δ : ℝ, 0 < d → -1 < δ → ∀ᶠ D in atTop,
      ∀ w : ℝ, ∀ z : ℕ, 2 ≤ w → w ≤ z → 2 < sieveParameter D z →
      sieveParameter D w ≤ 2 * growingSieveParameter d (Real.log D) + 1 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
        inflatedChildAuxiliaryWeight d δ D (sieveParameter D p) upperAuxiliaryError * buchstabCoefficient P z p) ≤
      (1 / sieveParameter D z) * (∫ s in Ioc (sieveParameter D z) (sieveParameter D w),
        inflatedChildAuxiliaryWeight d δ D s upperAuxiliaryError) +
      2 * K * inflatedChildAuxiliaryWeight d δ D (sieveParameter D z) upperAuxiliaryError / Real.log w := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_inflated_parameter_bound
  refine ⟨K, hK, ?_⟩
  intro d δ hd hδ
  filter_upwards [eventually_inflatedPrimeUpperWeight_shape d δ hd hδ] with D hshape
  intro w z hw hwz hs hcut P hP hodd
  have hu : ContinuousOn (fun t => sieveParameter D t - 1) (Icc w (z : ℝ)) :=
    (continuousOn_sieveParameter D w z hw).sub continuousOn_const
  have hum : Measurable (fun t => sieveParameter D t - 1) := by unfold sieveParameter; fun_prop
  have hSi := integrableOn_upperAuxiliaryLeftSource_comp w z _ hu hum
  have h := hshape.2 w z hw hwz hs hcut
  exact hb d δ 1 upperAuxiliaryError upperAuxiliaryLeftSource (by norm_num)
    continuousOn_upperAuxiliaryError (fun s hs => upperAuxiliaryError_nonneg s hs)
    (fun s hs => hasDerivWithinAt_upperAuxiliaryError_left s hs)
    D w z hshape.1 hw hwz (by linarith) hSi h.1 h.2 P hP hodd
end Chen.LinearSieve
end

-- RosserPartialDefect
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
noncomputable def rosserPartialDefect (P : Finset ℕ) (N z : ℕ) (upper : Bool) (D : ℝ) : ℝ :=
  ∑ n ∈ range N, rosserRelativeStoppingMass P n z upper D
theorem rosserPartialDefect_eq_div (P : Finset ℕ) (N z : ℕ) (upper : Bool) (D : ℝ) :
    rosserPartialDefect P N z upper D =
      (∑ n ∈ range N, rosserStoppingMass P n z upper D) / sieveProduct P primeDensity z := by
  simp only [rosserPartialDefect, rosserRelativeStoppingMass, sum_div]
theorem rosserPartialDefect_eq_defect (P : Finset ℕ) (N z : ℕ) (upper : Bool) (D : ℝ)
    (hN : z < N) : rosserPartialDefect P N z upper D = rosserRelativeDefect P z upper D := by
  rw [rosserPartialDefect_eq_div, sum_range_rosserStoppingMass_eq_defect P N z upper D hN]
  rfl
theorem rosserPartialDefect_recursion (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (N z : ℕ) (upper : Bool) (D : ℝ) :
    rosserPartialDefect P (N + 1) z upper D =
      if upper = false ∧ D ≤ (z : ℝ) ^ 2 then 1 else
        ∑ p : Fin z, if (p : ℕ) ∈ P then
          primeDensity p * (sieveProduct P primeDensity p / sieveProduct P primeDensity z) *
            rosserPartialDefect P N p (!upper) (D / p) else 0 := by
  rw [rosserPartialDefect_eq_div, sum_range_rosserStoppingMass_recursion]
  have hz0 := (primeDensity_sieveProduct_pos P hP hodd z).ne'
  split_ifs with hstop
  · exact div_self hz0
  · rw [sum_div]
    apply sum_congr rfl
    intro p _
    have hp0 := (primeDensity_sieveProduct_pos P hP hodd p).ne'
    split_ifs
    · rw [rosserPartialDefect_eq_div]
      field_simp
    · simp
noncomputable def rosserPartialPrefix (P : Finset ℕ) (N z : ℕ) (upper : Bool)
    (D : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ range (m + 1), buchstabCoefficient P z p * rosserPartialDefect P N p (!upper) (D / p)
theorem rosserPartialDefect_split (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (N z m : ℕ) (hmz : m ≤ z) (upper : Bool) (D : ℝ)
    (hactive : ¬(upper = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2)) :
    rosserPartialDefect P (N + 1) (z + 1) upper D = rosserPartialPrefix P N z upper D m +
      ∑ p ∈ Ioc m z, buchstabCoefficient P z p * rosserPartialDefect P N p (!upper) (D / p) := by
  rw [rosserPartialDefect_recursion P hP hodd, if_neg hactive]
  have heq : (∑ p : Fin (z + 1), if (p : ℕ) ∈ P then
      primeDensity p * (sieveProduct P primeDensity p / sieveProduct P primeDensity (z + 1)) *
        rosserPartialDefect P N p (!upper) (D / p) else 0) =
      ∑ p ∈ range (z + 1), buchstabCoefficient P z p * rosserPartialDefect P N p (!upper) (D / p) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro p _
    unfold buchstabCoefficient
    split_ifs <;> simp
  rw [heq, rosserPartialPrefix]
  have hset : Ioc m z = Ico (m + 1) (z + 1) := by
    ext p
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hset]
  exact (sum_range_add_sum_Ico _ (show m + 1 ≤ z + 1 by omega)).symm
theorem rosserPartialDefect_step_of_child_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (N z m : ℕ) (hmz : m ≤ z) (upper : Bool) (D : ℝ) (H E : ℕ → ℝ)
    (hactive : ¬(upper = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2))
    (hchild : ∀ p ∈ Ioc m z, p ∈ P → rosserPartialDefect P N p (!upper) (D / p) ≤ H p + E p) :
    rosserPartialDefect P (N + 1) (z + 1) upper D ≤ rosserPartialPrefix P N z upper D m +
      (∑ p ∈ Ioc m z, H p * buchstabCoefficient P z p) +
      ∑ p ∈ Ioc m z, E p * buchstabCoefficient P z p := by
  rw [rosserPartialDefect_split P hP hodd N z m hmz upper D hactive, add_assoc]
  apply _root_.add_le_add le_rfl
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  by_cases hpP : p ∈ P
  · have h := mul_le_mul_of_nonneg_right (hchild p hp hpP)
      (normalized_buchstab_mass_nonneg P hP hodd (z + 1) p)
    change rosserPartialDefect P N p (!upper) (D / p) * buchstabCoefficient P z p ≤
      (H p + E p) * buchstabCoefficient P z p at h
    nlinarith
  · simp [buchstabCoefficient, hpP]
end Chen.LinearSieve
end

-- InflatedAuxiliaryChildSum
section
open Set MeasureTheory Filter
namespace Chen.LinearSieve
theorem sum_inflatedAuxiliaryError_child_le (d δ D w : ℝ) (z : ℕ) (H : ℝ → ℝ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (hd : 1 ≤ d) (hD : 1 < D) (hw : 2 ≤ w) (hz : 2 ≤ z) (hs : 1 < sieveParameter D z)
    (hH : ∀ s : ℝ, sieveParameter D z ≤ s → 0 ≤ H (s - 1)) :
    (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
      inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) H * buchstabCoefficient P z p) ≤
    (Real.log D) ^ (-δ) * (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
      inflatedChildAuxiliaryWeight d δ D (sieveParameter D p) H * buchstabCoefficient P z p) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpI := Finset.mem_Ioc.mp hp
  have hp2 : 2 ≤ p := (Nat.le_floor hw).trans hpI.1.le
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hz1 : 1 < (z : ℝ) := by exact_mod_cast (show 1 < z by omega)
  have hsp := (sieveParameter_antitone hD) hp1 hz1 (Nat.cast_le.mpr hpI.2)
  have h := inflatedAuxiliaryError_child_le d δ D p H hd hD hp1 (hs.trans_le hsp) (hH _ hsp)
  have hn := normalized_buchstab_mass_nonneg P hP hodd (z + 1) p
  change 0 ≤ buchstabCoefficient P z p at hn
  have hm := mul_le_mul_of_nonneg_right h hn
  dsimp only [inflatedChildAuxiliaryWeight]
  nlinarith
theorem weighted_buchstab_inflated_level_lower [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ d δ : ℝ, 1 ≤ d → -1 ≤ δ → ∀ᶠ D in atTop,
      ∀ w : ℝ, ∀ z : ℕ, 2 ≤ w → w ≤ z → 3 ≤ sieveParameter D z →
      sieveParameter D w ≤ 2 * growingSieveParameter d (Real.log D) + 1 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
        inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError * buchstabCoefficient P z p) ≤
      (Real.log D) ^ (-δ) * ((1 / sieveParameter D z) *
        (∫ s in Ioc (sieveParameter D z) (sieveParameter D w), inflatedChildAuxiliaryWeight d δ D s lowerAuxiliaryError) +
        2 * K * inflatedChildAuxiliaryWeight d δ D (sieveParameter D z) lowerAuxiliaryError / Real.log w) := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_inflated_lower
  refine ⟨K, hK, ?_⟩
  intro d δ hd hδ
  filter_upwards [hb d δ (by linarith) hδ, eventually_gt_atTop (1 : ℝ)] with D hbound hD
  intro w z hw hwz hs hcut P hP hodd
  have hz : 2 ≤ z := by exact_mod_cast hw.trans hwz
  have h := sum_inflatedAuxiliaryError_child_le d δ D w z lowerAuxiliaryError P hP hodd hd hD hw hz
    (by linarith) (fun s hsp => lowerAuxiliaryError_nonneg _ (by linarith))
  exact h.trans (mul_le_mul_of_nonneg_left (hbound w z hw hwz hs hcut P hP hodd)
    (Real.rpow_nonneg (Real.log_pos hD).le (-δ)))
theorem weighted_buchstab_inflated_level_upper [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ d δ : ℝ, 1 ≤ d → -1 < δ → ∀ᶠ D in atTop,
      ∀ w : ℝ, ∀ z : ℕ, 2 ≤ w → w ≤ z → 2 < sieveParameter D z →
      sieveParameter D w ≤ 2 * growingSieveParameter d (Real.log D) + 1 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
        inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) upperAuxiliaryError * buchstabCoefficient P z p) ≤
      (Real.log D) ^ (-δ) * ((1 / sieveParameter D z) *
        (∫ s in Ioc (sieveParameter D z) (sieveParameter D w), inflatedChildAuxiliaryWeight d δ D s upperAuxiliaryError) +
        2 * K * inflatedChildAuxiliaryWeight d δ D (sieveParameter D z) upperAuxiliaryError / Real.log w) := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_inflated_upper
  refine ⟨K, hK, ?_⟩
  intro d δ hd hδ
  filter_upwards [hb d δ (by linarith) hδ, eventually_gt_atTop (1 : ℝ)] with D hbound hD
  intro w z hw hwz hs hcut P hP hodd
  have hz : 2 ≤ z := by exact_mod_cast hw.trans hwz
  have h := sum_inflatedAuxiliaryError_child_le d δ D w z upperAuxiliaryError P hP hodd hd hD hw hz
    (by linarith) (fun s hsp => upperAuxiliaryError_nonneg _ (by linarith))
  exact h.trans (mul_le_mul_of_nonneg_left (hbound w z hw hwz hs hcut P hP hodd)
    (Real.rpow_nonneg (Real.log_pos hD).le (-δ)))
end Chen.LinearSieve
end

-- InflationContractionGap
section
namespace Chen.LinearSieve
noncomputable def inflationContractionGap (α x t : ℝ) : ℝ := (x + α / t) / (1 + x)
theorem childAuxiliaryWeight_linear_loss (δ t : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (ht : 1 < t) :
    childAuxiliaryWeight δ t ≤ t - (1 - δ) := by
  have ht0 : 0 < t := by linarith
  have hfrac : -1 ≤ -(1 / t) := by
    have h := (div_le_one ht0).mpr ht.le
    linarith
  have h := rpow_one_add_le_one_add_mul_self hfrac (by linarith : 0 ≤ 1 - δ) (by linarith : 1 - δ ≤ 1)
  have he : 1 + -(1 / t) = (t - 1) / t := by field_simp; ring
  rw [he] at h
  rw [childAuxiliaryWeight_eq_complement_power δ t ht]
  have hm := mul_le_mul_of_nonneg_right h ht0.le
  convert! hm using 1
  field_simp
  ring
theorem inflationContractionGap_bounds (α x t : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : 0 ≤ x) (ht : 1 ≤ t) :
    0 ≤ inflationContractionGap α x t ∧ α / t ≤ inflationContractionGap α x t ∧
      inflationContractionGap α x t ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have hb : 0 < 1 + x := by linarith
  have ha : 0 ≤ α / t := div_nonneg hα ht0.le
  have ha1 : α / t ≤ 1 := (div_le_one ht0).mpr (hα1.trans ht)
  refine ⟨div_nonneg (add_nonneg hx ha) hb.le, ?_, ?_⟩
  · rw [inflationContractionGap, le_div_iff₀ hb]
    nlinarith [mul_nonneg hx (sub_nonneg.mpr ha1)]
  · exact (div_le_one hb).mpr (by linarith)
theorem inflationContractionGap_contraction (α x t B : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hx : 0 ≤ x) (ht : 2 ≤ t) (htB : t ≤ B) :
    0 ≤ 1 - α / (4 * B) ∧
      1 - inflationContractionGap α x t ≤
        (1 - α / (4 * B)) * (1 - inflationContractionGap α x t / 2) := by
  have hB : 0 < B := by linarith
  have hg := inflationContractionGap_bounds α x t hα hα1 hx (by linarith)
  have hab : α / B ≤ α / t := div_le_div_of_nonneg_left hα (by linarith) htB
  have hc0 : 0 ≤ α / (4 * B) := by positivity
  have he : α / B = 4 * (α / (4 * B)) := by field_simp
  rw [he] at hab
  constructor
  · linarith [hg.2.1, hg.2.2]
  · nlinarith [mul_nonneg hc0 hg.1]
theorem auxiliaryChildInflation_eq_div (d D t : ℝ) (hD : 1 < D) (ht : 0 ≤ t) :
    auxiliaryChildInflation d D t = auxiliaryInflation d D t / (1 + t ^ d / Real.log D) := by
  have hp := Real.rpow_nonneg ht d
  have hL := Real.log_pos hD
  have hb : 0 < 1 + t ^ d / Real.log D := by positivity
  unfold auxiliaryChildInflation auxiliaryInflation
  rw [Real.rpow_sub hb, Real.rpow_one]
end Chen.LinearSieve
end

-- InflationSlopeGap
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem auxiliaryInflationSlope_zero_le_power (d D t : ℝ) (hd : 0 ≤ d) (hD : 1 < D) (ht : 0 < t) :
    auxiliaryInflationSlope d D 0 t ≤ (d + 1) * (t ^ d / Real.log D) := by
  have hp := Real.rpow_nonneg ht.le d
  have hL := Real.log_pos hD
  have hb : 0 < 1 + t ^ d / Real.log D := by positivity
  have hl := Real.log_le_sub_one_of_pos hb
  have hs := auxiliaryInflationSlope_le d D 0 t hd hD le_rfl ht
  simp only [add_zero] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
theorem eventually_auxiliaryInflationSlope_gap (d α k : ℝ) (hd : 0 < d)
    (hα : 0 < α) (hα1 : α ≤ 1) (hk : 0 < k) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ t : ℝ, 2 ≤ t →
      t ≤ 2 * growingSieveParameter d (Real.log D) →
      auxiliaryInflationSlope d D 0 t ≤ k * Real.log t *
        inflationContractionGap α (t ^ d / Real.log D) t / 2 := by
  have hlogT := (Real.tendsto_log_atTop.const_mul_atTop hk).eventually_ge_atTop (4 * (d + 1))
  obtain ⟨T, hT2, hTk⟩ := ((eventually_ge_atTop (2 : ℝ)).and hlogT).exists
  have hT : 0 < T := by linarith
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlim : Tendsto (fun D : ℝ => (d + 1) * T ^ d / Real.log D) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hsmall := hlim.eventually (gt_mem_nhds (show 0 < k * Real.log 2 * α / (2 * T) by positivity))
  filter_upwards [eventually_auxiliaryInflationSlope_small_from_two d (k / 4) hd (by positivity), hsmall]
    with D hD hcompact
  refine ⟨hD.1, ?_⟩
  intro t ht hcut
  let x := t ^ d / Real.log D
  have ht0 : 0 < t := by linarith
  have hx : 0 ≤ x := div_nonneg (Real.rpow_nonneg ht0.le d) (Real.log_pos hD.1).le
  have hden : 0 < 1 + x := by linarith
  have hat : 0 ≤ α / t := div_nonneg hα.le ht0.le
  have hg := inflationContractionGap_bounds α x t hα.le hα1 hx (by linarith)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) ht
  have hkl : 0 ≤ k * Real.log t := mul_nonneg hk.le (hl2.le.trans hlog)
  by_cases htT : t ≤ T
  · have hp := Real.rpow_le_rpow ht0.le htT hd.le
    have hpow := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hp (Real.log_pos hD.1).le) (show 0 ≤ d + 1 by linarith)
    have hsl := auxiliaryInflationSlope_zero_le_power d D t hd.le hD.1 ht0
    have hb : auxiliaryInflationSlope d D 0 t ≤ k * Real.log 2 * α / (2 * T) := by
      have he : (d + 1) * (T ^ d / Real.log D) = (d + 1) * T ^ d / Real.log D := by ring
      rw [he] at hpow
      exact (hsl.trans hpow).trans hcompact.le
    have haT := div_le_div_of_nonneg_left hα.le ht0 htT
    have hgap : α / T ≤ inflationContractionGap α x t := haT.trans hg.2.1
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hlog hk.le) hgap
      (div_nonneg hα.le hT.le) hkl
    have he : k * Real.log 2 * α / (2 * T) = (k * Real.log 2 * (α / T)) / 2 := by ring
    rw [he] at hb
    exact hb.trans (div_le_div_of_nonneg_right hm (by norm_num))
  · have hlarge : 4 * (d + 1) ≤ k * Real.log t :=
      hTk.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hT (le_of_not_ge htT)) hk.le)
    by_cases hx1 : x ≤ 1
    · have hgx : x / 2 ≤ inflationContractionGap α x t := by
        rw [inflationContractionGap, le_div_iff₀ hden]
        nlinarith
      have hs := auxiliaryInflationSlope_zero_le_power d D t hd.le hD.1 ht0
      change auxiliaryInflationSlope d D 0 t ≤ (d + 1) * x at hs
      have hmul := mul_le_mul_of_nonneg_right hlarge hx
      have hgap := mul_le_mul_of_nonneg_left hgx hkl
      nlinarith
    · have hgx : (1 / 2 : ℝ) ≤ inflationContractionGap α x t := by
        rw [inflationContractionGap, le_div_iff₀ hden]
        linarith [le_of_not_ge hx1]
      have hs := hD.2 0 le_rfl (by norm_num) t ht hcut
      have hgap := mul_le_mul_of_nonneg_left hgx hkl
      nlinarith
end Chen.LinearSieve
end

-- InflatedAuxiliaryDissipation
section
open Filter
namespace Chen.LinearSieve
noncomputable def inflatedAuxiliaryDissipation (d D t : ℝ) (H J : ℝ → ℝ) : ℝ :=
  auxiliaryInflation d D t * t *
    (J (t - 1) - auxiliaryInflationSlope d D 0 t * t * H t)
theorem inflatedChildWeight_le_dissipation (d δ D t B k : ℝ) (H J : ℝ → ℝ)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hD : 1 < D) (ht : 2 ≤ t) (htB : t ≤ B)
    (hH : 0 ≤ H t) (hJ : 0 ≤ J (t - 1))
    (hshift : k * t * Real.log t * H t ≤ J (t - 1))
    (hsl : auxiliaryInflationSlope d D 0 t ≤ k * Real.log t *
      inflationContractionGap (1 - δ) (t ^ d / Real.log D) t / 2) :
    inflatedChildAuxiliaryWeight d δ D t J ≤
      (1 - (1 - δ) / (4 * B)) * inflatedAuxiliaryDissipation d D t H J := by
  let x := t ^ d / Real.log D
  let g := inflationContractionGap (1 - δ) x t
  have ht0 : 0 < t := by linarith
  have hx : 0 ≤ x := div_nonneg (Real.rpow_nonneg ht0.le d) (Real.log_pos hD).le
  have hden : 0 < 1 + x := by linarith
  have hg := inflationContractionGap_bounds (1 - δ) x t (by linarith) (by linarith) hx (by linarith)
  have hc := inflationContractionGap_contraction (1 - δ) x t B (by linarith) (by linarith) hx ht htB
  have hI := (auxiliaryInflation_pos d D t hD ht0.le).le
  have hA : 0 ≤ auxiliaryInflation d D t * t * J (t - 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hsl (mul_nonneg ht0.le hH)
  have h2 := mul_le_mul_of_nonneg_left hshift (div_nonneg hg.1 (by norm_num : (0 : ℝ) ≤ 2))
  have hder : auxiliaryInflationSlope d D 0 t * t * H t ≤ g * J (t - 1) / 2 := by
    dsimp [g, x] at h2 ⊢
    nlinarith
  have hw := childAuxiliaryWeight_linear_loss δ t hδ hδ1 (by linarith)
  have hq : inflatedChildAuxiliaryWeight d δ D t J ≤
      (auxiliaryInflation d D t * t * J (t - 1)) * (1 - g) := by
    rw [inflatedChildAuxiliaryWeight, auxiliaryChildInflation_eq_div d D t hD ht0.le]
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (div_nonneg hI hden.le)) hJ
    change auxiliaryInflation d D t / (1 + x) * childAuxiliaryWeight δ t * J (t - 1) ≤ _
    calc
      _ ≤ auxiliaryInflation d D t / (1 + x) * (t - (1 - δ)) * J (t - 1) := hm
      _ = _ := by
        dsimp [g, inflationContractionGap]
        field_simp
        ring
  have hdiss : (auxiliaryInflation d D t * t * J (t - 1)) * (1 - g / 2) ≤
      inflatedAuxiliaryDissipation d D t H J := by
    have hm := mul_le_mul_of_nonneg_left hder (mul_nonneg hI ht0.le)
    dsimp [inflatedAuxiliaryDissipation]
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hc.2 hA
  have hh := mul_le_mul_of_nonneg_left hdiss hc.1
  dsimp only [g] at hq hdiss hh
  nlinarith
theorem eventually_inflatedChildLower_dissipation (d δ : ℝ) (hd : 0 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ t B : ℝ, 3 ≤ t → t ≤ B →
      t ≤ 2 * growingSieveParameter d (Real.log D) →
      inflatedChildAuxiliaryWeight d δ D t lowerAuxiliaryError ≤
        (1 - (1 - δ) / (4 * B)) * inflatedAuxiliaryDissipation d D t upperAuxiliaryError lowerAuxiliaryError := by
  obtain ⟨k, K, hk, _, hshift⟩ := auxiliaryCrossShift_uniform_log_bounds
  filter_upwards [eventually_auxiliaryInflationSlope_gap d (1 - δ) k hd (by linarith) (by linarith) hk] with D hD
  refine ⟨hD.1, ?_⟩
  intro t B ht htB hcut
  exact inflatedChildWeight_le_dissipation d δ D t B k upperAuxiliaryError lowerAuxiliaryError hδ hδ1.le hD.1
    (by linarith) htB (upperAuxiliaryError_nonneg _ (by linarith)) (lowerAuxiliaryError_nonneg _ (by linarith))
    (hshift t ht).1.1 (hD.2 t (by linarith) hcut)
theorem eventually_inflatedChildUpper_dissipation (d δ : ℝ) (hd : 0 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ t B : ℝ, 2 < t → t ≤ B →
      t ≤ 2 * growingSieveParameter d (Real.log D) →
      inflatedChildAuxiliaryWeight d δ D t upperAuxiliaryError ≤
        (1 - (1 - δ) / (4 * B)) * inflatedAuxiliaryDissipation d D t lowerAuxiliaryError upperAuxiliaryError := by
  obtain ⟨k, K, hk, _, hshift⟩ := lowerAuxiliaryError_uniform_log_shift
  filter_upwards [eventually_auxiliaryInflationSlope_gap d (1 - δ) k hd (by linarith) (by linarith) hk] with D hD
  refine ⟨hD.1, ?_⟩
  intro t B ht htB hcut
  exact inflatedChildWeight_le_dissipation d δ D t B k lowerAuxiliaryError upperAuxiliaryError hδ hδ1.le hD.1
    ht.le htB (lowerAuxiliaryError_nonneg _ (by linarith)) (upperAuxiliaryError_nonneg _ (by linarith))
    (hshift t ht).1 (hD.2 t ht.le hcut)
end Chen.LinearSieve
end

-- InflatedAuxiliaryIntegral
section
open Set MeasureTheory
namespace Chen.LinearSieve
theorem hasDerivAt_auxiliaryInflation (d D t : ℝ) (hD : 1 < D) (ht : 0 < t) :
    HasDerivAt (auxiliaryInflation d D)
      (auxiliaryInflation d D t * auxiliaryInflationSlope d D 0 t) t := by
  have h := hasDerivAt_shiftedAuxiliaryInflation d D 0 t hD (by simpa using ht)
  unfold shiftedAuxiliaryInflation at h
  unfold auxiliaryInflation
  simpa only [add_zero] using h
theorem hasDerivAt_inflatedAuxiliary_weight (d D t : ℝ) (H J : ℝ → ℝ)
    (hD : 1 < D) (ht : 0 < t)
    (hH : HasDerivAt (fun t => t ^ 2 * H t) (-t * J (t - 1)) t) :
    HasDerivAt (fun t => auxiliaryInflation d D t * (t ^ 2 * H t))
      (-inflatedAuxiliaryDissipation d D t H J) t := by
  apply ((hasDerivAt_auxiliaryInflation d D t hD ht).mul hH).congr_deriv
  unfold inflatedAuxiliaryDissipation
  ring
theorem continuousOn_inflatedAuxiliaryDissipation (d D s b : ℝ) (H J : ℝ → ℝ)
    (hD : 1 < D) (hs : 0 < s) (hH : ContinuousOn H (Icc s b))
    (hJ : ContinuousOn (fun t => J (t - 1)) (Icc s b)) :
    ContinuousOn (fun t => inflatedAuxiliaryDissipation d D t H J) (Icc s b) := by
  have hi : ContinuousOn (auxiliaryInflation d D) (Icc s b) :=
    fun t ht => (hasDerivAt_auxiliaryInflation d D t hD (hs.trans_le ht.1)).continuousAt.continuousWithinAt
  have hl : ContinuousOn (auxiliaryInflationSlope d D 0) (Icc s b) :=
    fun t ht => (continuousAt_auxiliaryInflationSlope d D 0 t hD (by linarith [ht.1])).continuousWithinAt
  exact (hi.mul continuousOn_id).mul (hJ.sub ((hl.mul continuousOn_id).mul hH))
theorem integral_inflatedAuxiliaryDissipation (d D s b : ℝ) (H J : ℝ → ℝ)
    (hD : 1 < D) (hs : 0 < s) (hsb : s ≤ b) (hH : ContinuousOn H (Icc s b))
    (hJ : ContinuousOn (fun t => J (t - 1)) (Icc s b))
    (hd : ∀ t ∈ Ioo s b, HasDerivAt (fun u => u ^ 2 * H u) (-t * J (t - 1)) t) :
    (∫ t in s..b, inflatedAuxiliaryDissipation d D t H J) =
      auxiliaryInflation d D s * (s ^ 2 * H s) - auxiliaryInflation d D b * (b ^ 2 * H b) := by
  have hi : ContinuousOn (auxiliaryInflation d D) (Icc s b) :=
    fun t ht => (hasDerivAt_auxiliaryInflation d D t hD (hs.trans_le ht.1)).continuousAt.continuousWithinAt
  have hc := hi.mul ((continuousOn_id.pow 2).mul hH)
  have hg := continuousOn_inflatedAuxiliaryDissipation d D s b H J hD hs hH hJ
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hsb hc
    (fun t ht => (hasDerivAt_inflatedAuxiliary_weight d D t H J hD (by linarith [ht.1])
      (hd t ht)).hasDerivWithinAt (s := Ioi t))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hsb).mpr (hg.neg.integrableOn_Icc (μ := volume)))
  rw [intervalIntegral.integral_neg] at h
  change -(∫ t in s..b, inflatedAuxiliaryDissipation d D t H J) =
    auxiliaryInflation d D b * (b ^ 2 * H b) - auxiliaryInflation d D s * (s ^ 2 * H s) at h
  linarith
end Chen.LinearSieve
end

-- InflatedAuxiliaryContraction
section
open Set MeasureTheory Filter
namespace Chen.LinearSieve
theorem integral_inflatedChildWeight_le_of_dissipation (d δ D s b B : ℝ) (H J : ℝ → ℝ)
    (hD : 1 < D) (hs : 0 < s) (hsb : s ≤ b)
    (hqc : ContinuousOn (fun t => inflatedChildAuxiliaryWeight d δ D t J) (Icc s b))
    (hH : ContinuousOn H (Icc s b)) (hJ : ContinuousOn (fun t => J (t - 1)) (Icc s b))
    (hd : ∀ t ∈ Ioo s b, HasDerivAt (fun u => u ^ 2 * H u) (-t * J (t - 1)) t)
    (hpoint : ∀ t ∈ Icc s b, inflatedChildAuxiliaryWeight d δ D t J ≤
      (1 - (1 - δ) / (4 * B)) * inflatedAuxiliaryDissipation d D t H J) :
    (∫ t in s..b, inflatedChildAuxiliaryWeight d δ D t J) ≤
      (1 - (1 - δ) / (4 * B)) *
        (auxiliaryInflation d D s * (s ^ 2 * H s) - auxiliaryInflation d D b * (b ^ 2 * H b)) := by
  have hc := continuousOn_inflatedAuxiliaryDissipation d D s b H J hD hs hH hJ
  have hm := intervalIntegral.integral_mono_on (μ := volume) hsb
    (hqc.intervalIntegrable_of_Icc hsb)
    ((continuousOn_const.mul hc).intervalIntegrable_of_Icc hsb) hpoint
  simp only [Pi.mul_apply] at hm
  rw [intervalIntegral.integral_const_mul,
    integral_inflatedAuxiliaryDissipation d D s b H J hD hs hsb hH hJ hd] at hm
  exact hm
theorem eventually_integral_inflatedChildLower_contraction (d δ : ℝ) (hd : 0 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ s b B : ℝ, 3 ≤ s → s ≤ b → b ≤ B →
      B ≤ 2 * growingSieveParameter d (Real.log D) →
      (∫ t in s..b, inflatedChildAuxiliaryWeight d δ D t lowerAuxiliaryError) ≤
        (1 - (1 - δ) / (4 * B)) *
          (auxiliaryInflation d D s * (s ^ 2 * upperAuxiliaryError s) -
            auxiliaryInflation d D b * (b ^ 2 * upperAuxiliaryError b)) := by
  filter_upwards [eventually_inflatedChildLower_dissipation d δ hd hδ hδ1] with D hD
  refine ⟨hD.1, ?_⟩
  intro s b B hs hsb hbB hcut
  have hH := continuousOn_upperAuxiliaryError.mono
    (show Icc s b ⊆ Ioi 1 from fun t ht => by change 1 < t; linarith [ht.1])
  have hJ := continuousOn_lowerAuxiliaryError.comp (continuousOn_id.sub continuousOn_const)
    (show MapsTo (fun t : ℝ => t - 1) (Icc s b) (Ioi 0) from
      fun t ht => by change 0 < t - 1; linarith [ht.1])
  exact integral_inflatedChildWeight_le_of_dissipation d δ D s b B upperAuxiliaryError lowerAuxiliaryError
    hD.1 (by linarith) hsb
    (continuousOn_inflatedChildAuxiliaryWeight d δ D 0 s b lowerAuxiliaryError hD.1 le_rfl (by linarith)
      continuousOn_lowerAuxiliaryError) hH hJ
    (fun t ht => hasDerivAt_sq_mul_upperAuxiliaryError t (by linarith [ht.1]))
    (fun t ht => hD.2 t B (hs.trans ht.1) (ht.2.trans hbB) (ht.2.trans (hbB.trans hcut)))
theorem eventually_integral_inflatedChildUpper_contraction (d δ : ℝ) (hd : 0 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ s b B : ℝ, 2 < s → s ≤ b → b ≤ B →
      B ≤ 2 * growingSieveParameter d (Real.log D) →
      (∫ t in s..b, inflatedChildAuxiliaryWeight d δ D t upperAuxiliaryError) ≤
        (1 - (1 - δ) / (4 * B)) *
          (auxiliaryInflation d D s * (s ^ 2 * lowerAuxiliaryError s) -
            auxiliaryInflation d D b * (b ^ 2 * lowerAuxiliaryError b)) := by
  filter_upwards [eventually_inflatedChildUpper_dissipation d δ hd hδ hδ1] with D hD
  refine ⟨hD.1, ?_⟩
  intro s b B hs hsb hbB hcut
  have hH := continuousOn_lowerAuxiliaryError.mono
    (show Icc s b ⊆ Ioi 0 from fun t ht => by change 0 < t; linarith [ht.1])
  have hJ := continuousOn_upperAuxiliaryError.comp (continuousOn_id.sub continuousOn_const)
    (show MapsTo (fun t : ℝ => t - 1) (Icc s b) (Ioi 1) from
      fun t ht => by change 1 < t - 1; linarith [ht.1])
  exact integral_inflatedChildWeight_le_of_dissipation d δ D s b B lowerAuxiliaryError upperAuxiliaryError
    hD.1 (by linarith) hsb
    (continuousOn_inflatedChildAuxiliaryWeight d δ D 1 s b upperAuxiliaryError hD.1 (by norm_num) (by linarith)
      continuousOn_upperAuxiliaryError) hH hJ
    (fun t ht => hasDerivAt_sq_mul_lowerAuxiliaryError t (by linarith [ht.1]))
    (fun t ht => hD.2 t B (hs.trans_le ht.1) (ht.2.trans hbB) (ht.2.trans (hbB.trans hcut)))
end Chen.LinearSieve
end

-- InflatedContractedChildSum
section
open Set MeasureTheory Filter
namespace Chen.LinearSieve
theorem scaled_inflatedIntegral_le_parent (d δ D s b ρ : ℝ) (H J : ℝ → ℝ)
    (hD : 1 < D) (hs : 0 < s) (hsb : s ≤ b) (hρ : 0 ≤ ρ) (hHb : 0 ≤ H b)
    (hi : (∫ t in s..b, inflatedChildAuxiliaryWeight d δ D t J) ≤
      ρ * (auxiliaryInflation d D s * (s ^ 2 * H s) - auxiliaryInflation d D b * (b ^ 2 * H b))) :
    (Real.log D) ^ (-δ) * ((1 / s) * (∫ t in Ioc s b, inflatedChildAuxiliaryWeight d δ D t J)) ≤
      ρ * inflatedAuxiliaryError d δ D s H := by
  have hn : 0 ≤ auxiliaryInflation d D b * (b ^ 2 * H b) :=
    mul_nonneg (auxiliaryInflation_pos d D b hD (hs.le.trans hsb)).le (mul_nonneg (sq_nonneg _) hHb)
  have hp := hi.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hn) hρ)
  have hm := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (Real.rpow_nonneg (Real.log_pos hD).le (-δ)) (one_div_nonneg.mpr hs.le))
  rw [intervalIntegral.integral_of_le hsb] at hm
  convert! hm using 1
  · ring
  · unfold inflatedAuxiliaryError auxiliaryErrorScale
    field_simp
theorem weighted_buchstab_inflated_contracted_lower [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ d δ : ℝ, 1 ≤ d → 0 ≤ δ → δ < 1 → ∀ᶠ D in atTop,
      ∀ w B : ℝ, ∀ z : ℕ, 2 ≤ w → w ≤ z → 3 ≤ sieveParameter D z →
      sieveParameter D w ≤ B → B ≤ 2 * growingSieveParameter d (Real.log D) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
        inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError * buchstabCoefficient P z p) ≤
        (1 - (1 - δ) / (4 * B)) * inflatedAuxiliaryError d δ D (sieveParameter D z) upperAuxiliaryError +
        (Real.log D) ^ (-δ) * (2 * K * inflatedChildAuxiliaryWeight d δ D (sieveParameter D z) lowerAuxiliaryError / Real.log w) := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_inflated_level_lower
  refine ⟨K, hK, ?_⟩
  intro d δ hd hδ hδ1
  filter_upwards [hb d δ hd (by linarith),
    eventually_integral_inflatedChildLower_contraction d δ (by linarith) hδ hδ1] with D hsum hC
  intro w B z hw hwz hs hbB hcut P hP hodd
  have hsb := (sieveParameter_mem_Icc hC.1 hw (show (z : ℝ) ∈ Icc w z from ⟨hwz, le_rfl⟩)).2
  have hρ : 0 ≤ 1 - (1 - δ) / (4 * B) := by
    have hB : 3 ≤ B := hs.trans (hsb.trans hbB)
    have h := (div_le_one (show 0 < 4 * B by linarith)).mpr (show 1 - δ ≤ 4 * B by linarith)
    linarith
  have hi := scaled_inflatedIntegral_le_parent d δ D _ _ _ upperAuxiliaryError lowerAuxiliaryError hC.1
    (by linarith) hsb hρ (upperAuxiliaryError_nonneg _ (by linarith))
    (hC.2 _ _ B hs hsb hbB hcut)
  have h := hsum w z hw hwz hs (by linarith [hbB.trans hcut]) P hP hodd
  nlinarith
theorem weighted_buchstab_inflated_contracted_upper [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ d δ : ℝ, 1 ≤ d → 0 ≤ δ → δ < 1 → ∀ᶠ D in atTop,
      ∀ w B : ℝ, ∀ z : ℕ, 2 ≤ w → w ≤ z → 2 < sieveParameter D z →
      sieveParameter D w ≤ B → B ≤ 2 * growingSieveParameter d (Real.log D) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∑ p ∈ Finset.Ioc ⌊w⌋₊ z,
        inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) upperAuxiliaryError * buchstabCoefficient P z p) ≤
        (1 - (1 - δ) / (4 * B)) * inflatedAuxiliaryError d δ D (sieveParameter D z) lowerAuxiliaryError +
        (Real.log D) ^ (-δ) * (2 * K * inflatedChildAuxiliaryWeight d δ D (sieveParameter D z) upperAuxiliaryError / Real.log w) := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_inflated_level_upper
  refine ⟨K, hK, ?_⟩
  intro d δ hd hδ hδ1
  filter_upwards [hb d δ hd (by linarith),
    eventually_integral_inflatedChildUpper_contraction d δ (by linarith) hδ hδ1] with D hsum hC
  intro w B z hw hwz hs hbB hcut P hP hodd
  have hsb := (sieveParameter_mem_Icc hC.1 hw (show (z : ℝ) ∈ Icc w z from ⟨hwz, le_rfl⟩)).2
  have hρ : 0 ≤ 1 - (1 - δ) / (4 * B) := by
    have hB : 2 < B := hs.trans_le (hsb.trans hbB)
    have h := (div_le_one (show 0 < 4 * B by linarith)).mpr (show 1 - δ ≤ 4 * B by linarith)
    linarith
  have hi := scaled_inflatedIntegral_le_parent d δ D _ _ _ lowerAuxiliaryError upperAuxiliaryError hC.1
    (by linarith) hsb hρ (lowerAuxiliaryError_nonneg _ (by linarith))
    (hC.2 _ _ B hs hsb hbB hcut)
  have h := hsum w z hw hwz hs (by linarith [hbB.trans hcut]) P hP hodd
  nlinarith
end Chen.LinearSieve
end

-- InflatedTerminalLoss
section
namespace Chen.LinearSieve
theorem inflatedChildWeight_scaled_le_parent (d δ D t M : ℝ) (H J : ℝ → ℝ)
    (hδ : δ ≤ 1) (hD : 1 < D) (ht : 1 < t) (hJ : 0 ≤ J (t - 1))
    (hshift : J (t - 1) ≤ M * t * Real.log t * H t) :
    (Real.log D) ^ (-δ) * inflatedChildAuxiliaryWeight d δ D t J ≤
      (M * t * Real.log t) * inflatedAuxiliaryError d δ D t H := by
  have ht0 : 0 ≤ t := by linarith
  have hI := (auxiliaryInflation_pos d D t hD ht0).le
  have hi := mul_le_mul (auxiliaryChildInflation_le d D t hD ht0)
    (childAuxiliaryWeight_le δ t hδ ht) (childAuxiliaryWeight_nonneg δ t ht) hI
  have hq := mul_le_mul_of_nonneg_right hi hJ
  have hh := mul_le_mul_of_nonneg_left hshift (mul_nonneg hI ht0)
  have h : inflatedChildAuxiliaryWeight d δ D t J ≤
      auxiliaryInflation d D t * t * (M * t * Real.log t * H t) := hq.trans hh
  have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (Real.log_pos hD).le (-δ))
  unfold inflatedAuxiliaryError auxiliaryErrorScale
  convert! hm using 1
  ring
theorem inflatedTerminalLoss_le_parent_factor (d δ D t w K M : ℝ) (H J : ℝ → ℝ)
    (hδ : δ ≤ 1) (hD : 1 < D) (ht : 1 < t) (hw : 1 < w) (hK : 0 ≤ K)
    (hJ : 0 ≤ J (t - 1)) (hshift : J (t - 1) ≤ M * t * Real.log t * H t) :
    (Real.log D) ^ (-δ) * (2 * K * inflatedChildAuxiliaryWeight d δ D t J / Real.log w) ≤
      (2 * K * M * t * Real.log t / Real.log w) * inflatedAuxiliaryError d δ D t H := by
  have h := inflatedChildWeight_scaled_le_parent d δ D t M H J hδ hD ht hJ hshift
  have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * K / Real.log w by
    have := Real.log_pos hw
    positivity)
  convert! hm using 1 <;> ring
end Chen.LinearSieve
end

-- GrowingEnvelopeLimit
section
open Filter Set
open scoped Topology
namespace Chen.LinearSieve
theorem tendsto_log_log_mass_sub (C : ℝ) (hC : 0 < C) :
    Tendsto (fun L => Real.log (1 + Real.log (C * L)) - Real.log (Real.log L))
      atTop (𝓝 0) := by
  have hsmall : Tendsto (fun L => (1 + Real.log C) / Real.log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hratio : Tendsto (fun L => (1 + Real.log (C * L)) / Real.log L) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    rw [Real.log_mul hC.ne' (by linarith : L ≠ 0)]
    have hlog := (Real.log_pos hL).ne'
    field_simp
    ring
  have h := hratio.log (by norm_num : (1 : ℝ) ≠ 0)
  simp only [Real.log_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (max 1 (1 / C))] with L hL
  have hL1 : 1 < L := (le_max_left _ _).trans_lt hL
  have hCL : 1 < C * L := by
    have h := (div_lt_iff₀ hC).mp ((le_max_right _ _).trans_lt hL)
    nlinarith
  exact Real.log_div (by have := Real.log_pos hCL; linarith) (Real.log_pos hL1).ne'
theorem tendsto_comparisonEnvelope_prefactor (C d δ : ℝ) (hC : 0 < C) (hd : 0 < d) :
    Tendsto (fun L => (2 * Real.log (C * L) + |δ| * Real.log L +
      |Real.log auxiliaryLowerConstant|) / growingSieveParameter d L) atTop (𝓝 0) := by
  have hc : Tendsto (fun L => (2 * Real.log C + |Real.log auxiliaryLowerConstant|) /
      growingSieveParameter d L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_growingSieveParameter_atTop d hd)
  have h := hc.add ((tendsto_log_div_growingSieveParameter d hd).mul_const (2 + |δ|))
  simp only [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  rw [Real.log_mul hC.ne' (by linarith : L ≠ 0)]
  ring
theorem tendsto_comparisonEnvelope_renormalized (C d δ : ℝ) (hC : 0 < C) (hd : 0 < d) :
    Tendsto (fun L => comparisonEnvelope (C * L) d δ L (growingSieveParameter d L) +
      (d - 2) * Real.log (Real.log L)) atTop (𝓝 (8 + Real.log (1 / d))) := by
  have h := ((((tendsto_comparisonEnvelope_prefactor C d δ hC hd).add
    ((tendsto_log_growingSieveParameter_div_self d hd).mul_const 2)).add_const 8).add
      (tendsto_log_log_mass_sub C hC)).add (tendsto_log_log_growingSieveParameter_sub d hd)
  simp only [zero_mul, zero_add, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have he : d * Real.log (growingSieveParameter d L) =
      Real.log L + d * Real.log (Real.log L) := by
    rw [log_growingSieveParameter d L hL]
    field_simp
  dsimp only [comparisonEnvelope]
  nlinarith
theorem eventually_comparisonEnvelope_le_neg_one (C d δ : ℝ) (hC : 0 < C) (hd : 2 < d) :
    ∀ᶠ L in atTop, comparisonEnvelope (C * L) d δ L (growingSieveParameter d L) ≤ -1 := by
  have hlim := tendsto_comparisonEnvelope_renormalized C d δ hC (by linarith)
  have hupper := hlim.eventually (Iio_mem_nhds
    (by linarith : 8 + Real.log (1 / d) < (8 + Real.log (1 / d)) + 1))
  have hlower := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
    (((8 + Real.log (1 / d)) + 2) / (d - 2))
  filter_upwards [hupper, hlower] with L hu hl
  have h := (div_le_iff₀ (by linarith : 0 < d - 2)).mp hl
  dsimp only [Function.comp_def] at h
  change comparisonEnvelope (C * L) d δ L (growingSieveParameter d L) +
    (d - 2) * Real.log (Real.log L) < (8 + Real.log (1 / d)) + 1 at hu
  nlinarith
end Chen.LinearSieve
end

-- DepthMassLevelBound
section
namespace Chen.LinearSieve
noncomputable def depthMassLevelConstant (K : ℝ) : ℝ :=
  1 + (1 + K / Real.log 2) / Real.log 2
theorem depthMassLevelConstant_ge_one (K : ℝ) (hK : 0 < K) :
    1 ≤ depthMassLevelConstant K := by
  have hL := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold depthMassLevelConstant
  have : 0 ≤ (1 + K / Real.log 2) / Real.log 2 := by positivity
  linarith
theorem depthMassMajorant_le_log_level (K D z : ℝ) (hK : 0 < K) (hD : 1 < D)
    (hz : 2 ≤ z) (hs : 1 ≤ sieveParameter D (z + 1)) :
    depthMassMajorant K z ≤ depthMassLevelConstant K * Real.log D := by
  have hL2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hz0 : 0 < z := by linarith
  have hz1 : 1 < z + 1 := by linarith
  have hlz : Real.log (z + 1) ≤ Real.log D := by
    have h := (le_div_iff₀ (Real.log_pos hz1)).mp hs
    simpa only [one_mul] using h
  have hzlog := (Real.log_le_log hz0 (by linarith : z ≤ z + 1)).trans hlz
  have hcoeff : 0 ≤ (1 + K / Real.log 2) / Real.log 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hzlog hcoeff
  unfold depthMassMajorant depthMassLevelConstant
  have hL := (Real.log_pos hD).le
  nlinarith [show (1 + K / Real.log 2) * (Real.log z / Real.log 2) =
    ((1 + K / Real.log 2) / Real.log 2) * Real.log z by ring]
end Chen.LinearSieve
end

-- RosserGrowingParameter
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem eventually_auxiliaryComparisonExponent_le_neg (K d δ : ℝ) (hK : 0 < K) (hd : 2 < d) :
    ∀ᶠ D in atTop, 1 < D ∧ 6 ≤ growingSieveParameter d (Real.log D) ∧
      Real.exp 2 ≤ growingSieveParameter d (Real.log D) ∧
      ∀ z : ℕ, 2 ≤ z → growingSieveParameter d (Real.log D) ≤ sieveParameter D (z + 1) →
        auxiliaryComparisonExponent (depthMassMajorant K z) d δ D (sieveParameter D (z + 1)) ≤
          -sieveParameter D (z + 1) := by
  let C := depthMassLevelConstant K
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (depthMassLevelConstant_ge_one K hK)
  have he := Real.tendsto_log_atTop.eventually (eventually_comparisonEnvelope_le_neg_one C d δ hC hd)
  have hg := (tendsto_growingSieveParameter_atTop d (by linarith)).comp Real.tendsto_log_atTop
  have hσ := hg.eventually_ge_atTop (max 6 (Real.exp 2))
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    hσ, he] with D hD hL hσ he
  have hσ6 : 6 ≤ growingSieveParameter d (Real.log D) := (le_max_left _ _).trans hσ
  have hσ2 : Real.exp 2 ≤ growingSieveParameter d (Real.log D) := (le_max_right _ _).trans hσ
  refine ⟨hD, hσ6, hσ2, ?_⟩
  intro z hz hzs
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hs6 : 6 ≤ sieveParameter D (z + 1) := hσ6.trans hzs
  have hB := depthMassMajorant_gt_one K z hK hzR
  have hBM := depthMassMajorant_le_log_level K D z hK hD hzR (by linarith)
  have hσ1 : Real.exp 1 ≤ growingSieveParameter d (Real.log D) :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)).trans hσ2
  have h := auxiliaryComparisonExponent_le_split_envelope (depthMassMajorant K z)
    (C * Real.log D) d δ D (growingSieveParameter d (Real.log D)) (sieveParameter D (z + 1))
      hB.le hBM (by linarith) hL hσ1 hzs
  calc
    _ ≤ sieveParameter D (z + 1) * comparisonEnvelope (C * Real.log D) d δ
        (Real.log D) (growingSieveParameter d (Real.log D)) := h
    _ ≤ sieveParameter D (z + 1) * (-1) := mul_le_mul_of_nonneg_left he (by linarith)
    _ = _ := by ring
theorem rosserRelativeDefect_growing_parameter [Fact PrimeEstimates] (d δ : ℝ) (hd : 2 < d) :
    ∀ᶠ D in atTop, ∀ z : ℕ, 2 ≤ z →
      growingSieveParameter d (Real.log D) ≤ sieveParameter D (z + 1) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) → ∀ upper : Bool,
      rosserRelativeDefect P (z + 1) upper D ≤ Real.exp (-sieveParameter D (z + 1)) *
        inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) upperAuxiliaryError ∧
      rosserRelativeDefect P (z + 1) upper D ≤ Real.exp (-sieveParameter D (z + 1)) *
        inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError := by
  obtain ⟨K, hK, hb⟩ := rosserRelativeDefect_le_inflated_auxiliary
  filter_upwards [eventually_auxiliaryComparisonExponent_le_neg K d δ hK hd] with D hD
  intro z hz hzs P hP hodd upper
  have hs6 : 6 ≤ sieveParameter D (z + 1) := hD.2.1.trans hzs
  have hs0 : 0 < sieveParameter D (z + 1) := by linarith
  have hlog : 2 ≤ Real.log (sieveParameter D (z + 1)) :=
    (Real.le_log_iff_exp_le hs0).2 (hD.2.2.1.trans hzs)
  have h := hb z hz P hP hodd upper d δ D hD.1 hs6 hlog
  have he := Real.exp_le_exp.mpr (hD.2.2.2 z hz hzs)
  have hu := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D (z + 1)) upperAuxiliaryError
    hD.1 hs0.le (upperAuxiliaryError_nonneg _ (by linarith))
  have hl := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError
    hD.1 hs0.le (lowerAuxiliaryError_nonneg _ hs0)
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right he hu),
    h.2.trans (mul_le_mul_of_nonneg_right he hl)⟩
end Chen.LinearSieve
end

-- GrowingPrefixCutoff
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem tendsto_growingSieveParameter_div_self (d : ℝ) (hd : 1 < d) :
    Tendsto (fun L => growingSieveParameter d L / L) atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  have hr : 0 < 1 - 1 / d := by
    have := (div_lt_one hd0).2 hd
    linarith
  have h := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have hL0 : 0 < L := by linarith
  unfold growingSieveParameter
  rw [Real.rpow_sub hL0, Real.rpow_one]
  field_simp
theorem tendsto_level_div_growingSieveParameter (d : ℝ) (hd : 1 < d) :
    Tendsto (fun L => L / (2 * growingSieveParameter d L)) atTop atTop := by
  have hwithin : Tendsto (fun L => growingSieveParameter d L / L) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_growingSieveParameter_div_self d hd, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    exact div_pos (growingSieveParameter_pos d L hL) (by linarith)
  have h := (tendsto_inv_nhdsGT_zero.comp hwithin).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  simpa only [Function.comp_def, inv_div, div_div, mul_comm] using h
noncomputable def growingPrefixCutoff (d D : ℝ) : ℝ :=
  Real.exp (Real.log D / (2 * growingSieveParameter d (Real.log D)))
noncomputable def growingPrefixIndex (d D : ℝ) : ℕ := ⌊growingPrefixCutoff d D⌋₊
theorem growingPrefixCutoff_pos (d D : ℝ) : 0 < growingPrefixCutoff d D := Real.exp_pos _
theorem log_growingPrefixCutoff (d D : ℝ) :
    Real.log (growingPrefixCutoff d D) = Real.log D / (2 * growingSieveParameter d (Real.log D)) :=
  Real.log_exp _
theorem tendsto_growingPrefixCutoff_atTop (d : ℝ) (hd : 1 < d) :
    Tendsto (growingPrefixCutoff d) atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_level_div_growingSieveParameter d hd).comp Real.tendsto_log_atTop)
theorem sieveParameter_growingPrefixCutoff (d D : ℝ) (hL : 1 < Real.log D) :
    sieveParameter D (growingPrefixCutoff d D) = 2 * growingSieveParameter d (Real.log D) := by
  have hL0 : Real.log D ≠ 0 := by linarith
  have hσ := (growingSieveParameter_pos d (Real.log D) hL).ne'
  rw [sieveParameter, log_growingPrefixCutoff]
  field_simp
theorem growingPrefixIndex_parameter_bounds (d D : ℝ) (hD : 1 < D) (hL : 1 < Real.log D)
    (hw : 2 ≤ growingPrefixCutoff d D) :
    2 ≤ growingPrefixIndex d D ∧
      growingSieveParameter d (Real.log D) ≤ sieveParameter D (growingPrefixIndex d D + 1) ∧
      sieveParameter D (growingPrefixIndex d D + 1) ≤ 2 * growingSieveParameter d (Real.log D) := by
  have hm : 2 ≤ growingPrefixIndex d D := Nat.le_floor hw
  have hmR : (2 : ℝ) ≤ growingPrefixIndex d D := by exact_mod_cast hm
  have hfloor := Nat.floor_le (growingPrefixCutoff_pos d D).le
  have hfloorlt := Nat.lt_floor_add_one (growingPrefixCutoff d D)
  change growingPrefixCutoff d D < (growingPrefixIndex d D : ℝ) + 1 at hfloorlt
  change (growingPrefixIndex d D : ℝ) ≤ growingPrefixCutoff d D at hfloor
  have hm1 : (1 : ℝ) < (growingPrefixIndex d D : ℝ) + 1 := by linarith
  have hpow : (growingPrefixIndex d D : ℝ) + 1 ≤ growingPrefixCutoff d D ^ 2 := by nlinarith
  have hlogs := Real.log_le_log (by linarith : 0 < (growingPrefixIndex d D : ℝ) + 1) hpow
  rw [Real.log_pow] at hlogs
  norm_num only [Nat.cast_ofNat] at hlogs
  have hσ := growingSieveParameter_pos d (Real.log D) hL
  have he : growingSieveParameter d (Real.log D) * (2 * Real.log (growingPrefixCutoff d D)) =
      Real.log D := by rw [log_growingPrefixCutoff]; field_simp
  have hmul := mul_le_mul_of_nonneg_left hlogs hσ.le
  rw [he] at hmul
  refine ⟨hm, ?_, ?_⟩
  · exact (le_div_iff₀ (Real.log_pos hm1)).mpr hmul
  · have h := sieveParameter_antitone hD (show growingPrefixCutoff d D ∈ Set.Ioi 1 by
      change 1 < growingPrefixCutoff d D; linarith) hm1 hfloorlt.le
    rwa [sieveParameter_growingPrefixCutoff d D hL] at h
theorem eventually_growingPrefixCutoff_properties (d : ℝ) (hd : 1 < d) :
    ∀ᶠ D in atTop, 1 < D ∧ 1 < Real.log D ∧ 2 ≤ growingPrefixCutoff d D ∧
      2 ≤ growingPrefixIndex d D ∧
      growingSieveParameter d (Real.log D) ≤ sieveParameter D (growingPrefixIndex d D + 1) ∧
      sieveParameter D (growingPrefixIndex d D + 1) ≤ 2 * growingSieveParameter d (Real.log D) ∧
      (((growingPrefixIndex d D + 1 : ℕ) : ℝ)) ^ 2 < D := by
  have hg := (tendsto_growingSieveParameter_atTop d (by linarith)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_growingPrefixCutoff_atTop d hd).eventually_ge_atTop 2,
      hg.eventually_ge_atTop 6] with D hD hL hw hσ
  dsimp only [Function.comp_def] at hσ
  obtain ⟨hm, hlo, hhi⟩ := growingPrefixIndex_parameter_bounds d D hD hL hw
  refine ⟨hD, hL, hw, hm, hlo, hhi, ?_⟩
  have hmR : (2 : ℝ) ≤ growingPrefixIndex d D := by exact_mod_cast hm
  have hs : 2 < sieveParameter D (growingPrefixIndex d D + 1) := by linarith
  have hlog := (lt_div_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < (growingPrefixIndex d D : ℝ) + 1))).mp hs
  apply (Real.log_lt_log_iff (pow_pos (by positivity) 2) (by linarith : 0 < D)).mp
  rw [Real.log_pow]
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hlog
end Chen.LinearSieve
end

-- GrowingDensityBudget
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem tendsto_log_twice_growing_div_log (d : ℝ) :
    Tendsto (fun L => Real.log (2 * growingSieveParameter d L) / Real.log L)
      atTop (𝓝 (1 / d)) := by
  have hc : Tendsto (fun L : ℝ => Real.log 2 / Real.log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h := hc.add (tendsto_log_growingSieveParameter_div_log d)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (growingSieveParameter_pos d L hL).ne', add_div]
theorem tendsto_growingDensityBudget_zero (d β : ℝ) (hβ : 3 / d < β) :
    Tendsto (fun L => (2 * growingSieveParameter d L) ^ 3 *
      Real.log (2 * growingSieveParameter d L) / L ^ β) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun L : ℝ => (Real.log L) ^ 4 / L ^ (β - 3 / d)) atTop (𝓝 0) := by
    simpa only [Real.rpow_ofNat] using
      (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (show 0 < β - 3 / d by linarith)).tendsto_div_nhds_zero
  have h := (hsmall.mul (tendsto_log_twice_growing_div_log d)).const_mul 8
  simp only [zero_mul, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have hL0 : 0 < L := by linarith
  have hlog := (Real.log_pos hL).ne'
  have hpow : (L ^ (1 / d)) ^ 3 = L ^ (3 / d) := by
    have hp := Real.rpow_mul hL0.le (1 / d) 3
    have he : (1 / d) * 3 = 3 / d := by ring
    rw [he, Real.rpow_ofNat] at hp
    exact hp.symm
  rw [Real.rpow_sub hL0]
  unfold growingSieveParameter
  rw [mul_pow, mul_pow, hpow]
  field_simp
  ring
end Chen.LinearSieve
end

-- InflatedTerminalAbsorption
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem terminalFactor_growing_bound (d D t C : ℝ) (hL : 1 < Real.log D)
    (ht : 2 ≤ t) (htB : t ≤ 2 * growingSieveParameter d (Real.log D)) (hC : 0 ≤ C) :
    (C * t * Real.log t / Real.log (growingPrefixCutoff d D)) *
        (2 * growingSieveParameter d (Real.log D)) ≤
      C * (2 * growingSieveParameter d (Real.log D)) ^ 3 *
        Real.log (2 * growingSieveParameter d (Real.log D)) / Real.log D := by
  let B := 2 * growingSieveParameter d (Real.log D)
  have hB : 0 < B := by dsimp [B]; exact mul_pos (by norm_num) (growingSieveParameter_pos d _ hL)
  have hL0 : 0 < Real.log D := by linarith
  have hlog := Real.log_le_log (show 0 < t by linarith) htB
  have hprod := mul_le_mul htB hlog (Real.log_nonneg (show 1 ≤ t by linarith)) hB.le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hC)
    (div_nonneg (sq_nonneg B) hL0.le)
  rw [log_growingPrefixCutoff]
  change C * t * Real.log t / (Real.log D / B) * B ≤ C * B ^ 3 * Real.log B / Real.log D
  change C * (t * Real.log t) * (B ^ 2 / Real.log D) ≤ C * (B * Real.log B) * (B ^ 2 / Real.log D) at hm
  convert! hm using 1 <;> field_simp
theorem eventually_inflatedTerminalLoss_small_of_shift (d δ K M ε : ℝ)
    (hd : 3 < d) (hδ : δ ≤ 1) (hK : 0 ≤ K) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ t : ℝ, ∀ H J : ℝ → ℝ,
      2 ≤ t → t ≤ 2 * growingSieveParameter d (Real.log D) → 0 ≤ H t → 0 ≤ J (t - 1) →
      J (t - 1) ≤ M * t * Real.log t * H t →
      (Real.log D) ^ (-δ) * (2 * K * inflatedChildAuxiliaryWeight d δ D t J /
        Real.log (growingPrefixCutoff d D)) ≤
      (ε / (2 * growingSieveParameter d (Real.log D))) * inflatedAuxiliaryError d δ D t H := by
  have hd0 : 0 < d := by linarith
  have hlim := ((tendsto_growingDensityBudget_zero d 1 ((div_lt_one hd0).mpr hd)).const_mul (2 * K * M)).comp
    Real.tendsto_log_atTop
  simp only [mul_zero] at hlim
  filter_upwards [eventually_growingPrefixCutoff_properties d (by linarith),
    hlim.eventually (gt_mem_nhds hε)] with D hc hbudget
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  simp only [Function.comp_def, Real.rpow_one] at hbudget
  have hbudget' : 2 * K * M * (2 * growingSieveParameter d (Real.log D)) ^ 3 *
      Real.log (2 * growingSieveParameter d (Real.log D)) / Real.log D < ε := by
    convert! hbudget using 1
    ring
  refine ⟨hD, ?_⟩
  intro t H J ht htB hH hJ hshift
  have hB := mul_pos (by norm_num : (0 : ℝ) < 2) (growingSieveParameter_pos d _ hL)
  have hfactor := terminalFactor_growing_bound d D t (2 * K * M) hL ht htB (by positivity)
  have hsmall : 2 * K * M * t * Real.log t / Real.log (growingPrefixCutoff d D) ≤
      ε / (2 * growingSieveParameter d (Real.log D)) := by
    apply (le_div_iff₀ hB).mpr
    exact hfactor.trans hbudget'.le
  have hb := inflatedTerminalLoss_le_parent_factor d δ D t (growingPrefixCutoff d D) K M H J
    hδ hD (by linarith) (by linarith) hK hJ hshift
  exact hb.trans (mul_le_mul_of_nonneg_right hsmall
    (inflatedAuxiliaryError_nonneg d δ D t H hD (by linarith) hH))
theorem eventually_inflatedTerminalLower_small (d δ K ε : ℝ)
    (hd : 3 < d) (hδ : δ ≤ 1) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ t : ℝ, 3 ≤ t → t ≤ 2 * growingSieveParameter d (Real.log D) →
      (Real.log D) ^ (-δ) * (2 * K * inflatedChildAuxiliaryWeight d δ D t lowerAuxiliaryError /
        Real.log (growingPrefixCutoff d D)) ≤
      (ε / (2 * growingSieveParameter d (Real.log D))) * inflatedAuxiliaryError d δ D t upperAuxiliaryError := by
  obtain ⟨k, M, _, hM, hshift⟩ := auxiliaryCrossShift_uniform_log_bounds
  filter_upwards [eventually_inflatedTerminalLoss_small_of_shift d δ K M ε hd hδ hK hM.le hε] with D hD
  intro t ht hcut
  exact hD.2 t upperAuxiliaryError lowerAuxiliaryError (by linarith) hcut
    (upperAuxiliaryError_nonneg _ (by linarith)) (lowerAuxiliaryError_nonneg _ (by linarith)) (hshift t ht).1.2
theorem eventually_inflatedTerminalUpper_small (d δ K ε : ℝ)
    (hd : 3 < d) (hδ : δ ≤ 1) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ t : ℝ, 2 < t → t ≤ 2 * growingSieveParameter d (Real.log D) →
      (Real.log D) ^ (-δ) * (2 * K * inflatedChildAuxiliaryWeight d δ D t upperAuxiliaryError /
        Real.log (growingPrefixCutoff d D)) ≤
      (ε / (2 * growingSieveParameter d (Real.log D))) * inflatedAuxiliaryError d δ D t lowerAuxiliaryError := by
  obtain ⟨k, M, _, hM, hshift⟩ := lowerAuxiliaryError_uniform_log_shift
  filter_upwards [eventually_inflatedTerminalLoss_small_of_shift d δ K M ε hd hδ hK hM.le hε] with D hD
  intro t ht hcut
  exact hD.2 t lowerAuxiliaryError upperAuxiliaryError ht.le hcut
    (lowerAuxiliaryError_nonneg _ (by linarith)) (upperAuxiliaryError_nonneg _ (by linarith)) (hshift t ht).2
end Chen.LinearSieve
end

-- ContinuousTerminalLoss
section
namespace Chen.LinearSieve
theorem rpow_mul_inflatedAuxiliaryError_ge (d δ D t : ℝ) (H : ℝ → ℝ)
    (hD : 1 < D) (ht : 0 ≤ t) (hH : 0 ≤ H t) :
    t * H t ≤ (Real.log D) ^ δ * inflatedAuxiliaryError d δ D t H := by
  have hL := Real.log_pos hD
  have hp : (Real.log D) ^ δ * (Real.log D) ^ (-δ) = 1 := by
    rw [← Real.rpow_add hL]
    simp
  have he : (Real.log D) ^ δ * inflatedAuxiliaryError d δ D t H = auxiliaryInflation d D t * (t * H t) := by
    unfold inflatedAuxiliaryError auxiliaryErrorScale
    calc
      _ = ((Real.log D) ^ δ * (Real.log D) ^ (-δ)) * (auxiliaryInflation d D t * (t * H t)) := by ring
      _ = _ := by rw [hp, one_mul]
  rw [he]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_auxiliaryInflation d D t hD ht) (mul_nonneg ht hH)
theorem continuousTerminalLoss_le_parent_factor (d δ D t w K M : ℝ) (H J : ℝ → ℝ)
    (hD : 1 < D) (ht : 1 < t) (hw : 1 < w) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hH : 0 ≤ H t) (hJ : 0 ≤ J (t - 1))
    (hshift : J (t - 1) ≤ M * t * Real.log t * H t) :
    2 * K * ((t - 1) * J (t - 1)) / Real.log w ≤
      ((Real.log D) ^ δ * (2 * K * M * t * Real.log t / Real.log w)) * inflatedAuxiliaryError d δ D t H := by
  have ht0 : 0 ≤ t := by linarith
  have hlog := (Real.log_pos hw).le
  have hc : 0 ≤ 2 * K / Real.log w := by positivity
  have h1 := mul_le_mul_of_nonneg_right (show t - 1 ≤ t by linarith) hJ
  have h2 := mul_le_mul_of_nonneg_left hshift ht0
  have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hc
  have hf : 0 ≤ 2 * K * M * t * Real.log t / Real.log w := by
    have := (Real.log_pos ht).le
    positivity
  have h4 := mul_le_mul_of_nonneg_left (rpow_mul_inflatedAuxiliaryError_ge d δ D t H hD ht0 hH) hf
  have hbase : 2 * K * ((t - 1) * J (t - 1)) / Real.log w ≤
      (2 * K * M * t * Real.log t / Real.log w) * (t * H t) := by
    convert! h3 using 1 <;> ring
  have h := hbase.trans h4
  convert! h using 1
  ring
end Chen.LinearSieve
end

-- ContinuousTerminalAbsorption
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem eventually_growingTerminalFactor_small (d δ C ε : ℝ) (hd : 3 < d)
    (hgap : 3 / d < 1 - δ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ 1 < growingPrefixCutoff d D ∧ ∀ t : ℝ,
      2 ≤ t → t ≤ 2 * growingSieveParameter d (Real.log D) →
      (Real.log D) ^ δ * (C * t * Real.log t / Real.log (growingPrefixCutoff d D)) ≤
        ε / (2 * growingSieveParameter d (Real.log D)) := by
  have hlim := ((tendsto_growingDensityBudget_zero d (1 - δ) hgap).const_mul C).comp Real.tendsto_log_atTop
  simp only [mul_zero] at hlim
  filter_upwards [eventually_growingPrefixCutoff_properties d (by linarith),
    hlim.eventually (gt_mem_nhds hε)] with D hc hbudget
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  dsimp only [Function.comp_def] at hbudget
  have hL0 : 0 < Real.log D := by linarith
  have hp := Real.rpow_pos_of_pos hL0 δ
  have hbudget' : C * (2 * growingSieveParameter d (Real.log D)) ^ 3 *
      Real.log (2 * growingSieveParameter d (Real.log D)) / (Real.log D) ^ (1 - δ) < ε := by
    convert! hbudget using 1
    ring
  refine ⟨hD, by linarith, ?_⟩
  intro t ht htB
  have hB := mul_pos (by norm_num : (0 : ℝ) < 2) (growingSieveParameter_pos d _ hL)
  have hf := terminalFactor_growing_bound d D t C hL ht htB hC
  have hm := mul_le_mul_of_nonneg_left hf hp.le
  have he : (Real.log D) ^ δ * (C * (2 * growingSieveParameter d (Real.log D)) ^ 3 *
        Real.log (2 * growingSieveParameter d (Real.log D)) / Real.log D) =
      C * (2 * growingSieveParameter d (Real.log D)) ^ 3 *
        Real.log (2 * growingSieveParameter d (Real.log D)) / (Real.log D) ^ (1 - δ) := by
    rw [Real.rpow_sub hL0, Real.rpow_one]
    field_simp
  rw [he] at hm
  apply (le_div_iff₀ hB).mpr
  have h := hm.trans hbudget'.le
  convert! h using 1
  ring
theorem eventually_continuousTerminalLoss_small_of_shift (d δ K M ε : ℝ)
    (hd : 3 < d) (hgap : 3 / d < 1 - δ) (hK : 0 ≤ K) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ t : ℝ, ∀ H J : ℝ → ℝ,
      2 ≤ t → t ≤ 2 * growingSieveParameter d (Real.log D) → 0 ≤ H t → 0 ≤ J (t - 1) →
      J (t - 1) ≤ M * t * Real.log t * H t →
      2 * K * ((t - 1) * J (t - 1)) / Real.log (growingPrefixCutoff d D) ≤
        (ε / (2 * growingSieveParameter d (Real.log D))) * inflatedAuxiliaryError d δ D t H := by
  filter_upwards [eventually_growingTerminalFactor_small d δ (2 * K * M) ε hd hgap (by positivity) hε] with D hD
  intro t H J ht htB hH hJ hshift
  have h := continuousTerminalLoss_le_parent_factor d δ D t (growingPrefixCutoff d D) K M H J
    hD.1 (by linarith) hD.2.1 hK hM hH hJ hshift
  exact h.trans (mul_le_mul_of_nonneg_right (hD.2.2 t ht htB)
    (inflatedAuxiliaryError_nonneg d δ D t H hD.1 (by linarith) hH))
theorem eventually_continuousTerminalLower_small (d δ K ε : ℝ)
    (hd : 3 < d) (hgap : 3 / d < 1 - δ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ t : ℝ, 3 ≤ t → t ≤ 2 * growingSieveParameter d (Real.log D) →
      2 * K * ((t - 1) * lowerAuxiliaryError (t - 1)) / Real.log (growingPrefixCutoff d D) ≤
        (ε / (2 * growingSieveParameter d (Real.log D))) * inflatedAuxiliaryError d δ D t upperAuxiliaryError := by
  obtain ⟨k, M, _, hM, hshift⟩ := auxiliaryCrossShift_uniform_log_bounds
  filter_upwards [eventually_continuousTerminalLoss_small_of_shift d δ K M ε hd hgap hK hM.le hε] with D hD
  intro t ht hcut
  exact hD t upperAuxiliaryError lowerAuxiliaryError (by linarith) hcut
    (upperAuxiliaryError_nonneg _ (by linarith)) (lowerAuxiliaryError_nonneg _ (by linarith)) (hshift t ht).1.2
theorem eventually_continuousTerminalUpper_small (d δ K ε : ℝ)
    (hd : 3 < d) (hgap : 3 / d < 1 - δ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ t : ℝ, 2 < t → t ≤ 2 * growingSieveParameter d (Real.log D) →
      2 * K * ((t - 1) * upperAuxiliaryError (t - 1)) / Real.log (growingPrefixCutoff d D) ≤
        (ε / (2 * growingSieveParameter d (Real.log D))) * inflatedAuxiliaryError d δ D t lowerAuxiliaryError := by
  obtain ⟨k, M, _, hM, hshift⟩ := lowerAuxiliaryError_uniform_log_shift
  filter_upwards [eventually_continuousTerminalLoss_small_of_shift d δ K M ε hd hgap hK hM.le hε] with D hD
  intro t ht hcut
  exact hD t lowerAuxiliaryError upperAuxiliaryError ht.le hcut
    (lowerAuxiliaryError_nonneg _ (by linarith)) (upperAuxiliaryError_nonneg _ (by linarith)) (hshift t ht).2
end Chen.LinearSieve
end

-- CubeCutoffRounding
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem log_add_one_sub_log_le (x : ℝ) (hx : 0 < x) :
    Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < x + 1) hx)
  rw [Real.log_div (by linarith : x + 1 ≠ 0) hx.ne'] at h
  convert! h using 1
  field_simp
  ring
theorem sieveParameter_rosserCubeCutoff_gap (D : ℝ) (hD : 1 < D)
    (hm : 2 ≤ rosserCubeCutoff D) :
    0 ≤ sieveParameter D (rosserCubeCutoff D) - 3 ∧
      sieveParameter D (rosserCubeCutoff D) - 3 ≤
        3 / ((rosserCubeCutoff D : ℝ) * Real.log (rosserCubeCutoff D)) := by
  have hm1 : (1 : ℝ) < rosserCubeCutoff D := by exact_mod_cast (show 1 < rosserCubeCutoff D by omega)
  have hm0 : (0 : ℝ) < rosserCubeCutoff D := by linarith
  have hlog := Real.log_pos hm1
  have hc := (rosserCubeCutoff_cube_bounds D (by linarith)).2
  have hl := Real.log_le_log (by linarith : 0 < D) hc
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hl
  have hr := log_add_one_sub_log_le (rosserCubeCutoff D) hm0
  refine ⟨by linarith [sieveParameter_rosserCubeCutoff_gt_three D hD hm], ?_⟩
  apply (le_div_iff₀ (mul_pos hm0 hlog)).mpr
  have ht : sieveParameter D (rosserCubeCutoff D) * Real.log (rosserCubeCutoff D) = Real.log D := by
    unfold sieveParameter
    field_simp
  have hr' := (le_div_iff₀ hm0).mp hr
  nlinarith
theorem weighted_upperFunction_le_initial_add (t : ℝ) (ht : 3 ≤ t) :
    t * upperLinearSieveFunction t ≤ linearSieveInitialConstant + (t - 3) := by
  have h := antitoneOn_mul_upperContinuousError (by norm_num : (1 : ℝ) < 3)
    (show 1 < t by linarith) ht
  unfold upperLinearSieveFunction linearSieveInitialConstant
  linarith
theorem tendsto_log_rpow_mul_cubeCutoff_gap (a : ℝ) :
    Tendsto (fun D : ℝ => (Real.log D) ^ a * (sieveParameter D (rosserCubeCutoff D) - 3))
      atTop (𝓝 0) := by
  have hlim := ((isLittleO_log_rpow_rpow_atTop a (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)).tendsto_div_nhds_zero).mul_const (6 / Real.log 2)
  simp only [zero_mul] at hlim
  have hev : ∀ᶠ D : ℝ in atTop, 0 ≤ (Real.log D) ^ a * (sieveParameter D (rosserCubeCutoff D) - 3) ∧
      (Real.log D) ^ a * (sieveParameter D (rosserCubeCutoff D) - 3) ≤
        ((Real.log D) ^ a / D ^ ((3 : ℝ)⁻¹)) * (6 / Real.log 2) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      rosserCubeCutoff_tendsto.eventually_ge_atTop 2,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹)).eventually_ge_atTop 2] with D hD hm hr
    have hm1 : (1 : ℝ) < rosserCubeCutoff D := by exact_mod_cast (show 1 < rosserCubeCutoff D by omega)
    have hm0 : (0 : ℝ) < rosserCubeCutoff D := by linarith
    have hroot := Real.rpow_pos_of_pos (by linarith : 0 < D) ((3 : ℝ)⁻¹)
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hlogm := Real.log_pos hm1
    have hlogle := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ rosserCubeCutoff D by exact_mod_cast hm)
    have hmroot : D ^ ((3 : ℝ)⁻¹) / 2 ≤ rosserCubeCutoff D := by
      have h := (rosserCubeCutoff_root_bounds D (by linarith)).1
      linarith
    have hden : D ^ ((3 : ℝ)⁻¹) * Real.log 2 / 2 ≤
        (rosserCubeCutoff D : ℝ) * Real.log (rosserCubeCutoff D) := by
      have h := mul_le_mul hmroot hlogle hlog2.le hm0.le
      nlinarith
    have hfrac := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)
      (by positivity : 0 < D ^ ((3 : ℝ)⁻¹) * Real.log 2 / 2) hden
    have hgap := sieveParameter_rosserCubeCutoff_gap D hD hm
    have hp := Real.rpow_nonneg (Real.log_pos hD).le a
    refine ⟨mul_nonneg hp hgap.1, ?_⟩
    have h := mul_le_mul_of_nonneg_left (hgap.2.trans hfrac) hp
    convert! h using 1
    field_simp
    ring
  exact squeeze_zero' (hev.mono fun _ h => h.1) (hev.mono fun _ h => h.2) hlim
end Chen.LinearSieve
end

-- CubeInitialBudget
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem tendsto_growing_log_rpow_div (d δ : ℝ) (hgap : δ + 1 / d < 1) :
    Tendsto (fun L : ℝ => growingSieveParameter d L * L ^ δ / L) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by linarith : 0 < 1 - δ - 1 / d)).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
  have hL0 : 0 < L := by linarith
  unfold growingSieveParameter
  rw [Real.rpow_sub hL0, Real.rpow_sub hL0, Real.rpow_one]
  field_simp
theorem tendsto_growing_log_rpow_cube_gap (d δ : ℝ) :
    Tendsto (fun D : ℝ => growingSieveParameter d (Real.log D) * (Real.log D) ^ δ *
      (sieveParameter D (rosserCubeCutoff D) - 3)) atTop (𝓝 0) := by
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have h := (tendsto_log_rpow_mul_cubeCutoff_gap (δ + 1 / d + 1)).mul hlog
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with D hD
  have hL := Real.log_pos hD
  dsimp only [Function.comp_def, id_eq]
  unfold growingSieveParameter
  rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_one]
  field_simp
theorem tendsto_cube_initial_density_budget (d δ K : ℝ) (hgap : δ + 1 / d < 1) :
    Tendsto (fun D : ℝ => growingSieveParameter d (Real.log D) * (Real.log D) ^ δ *
      (K / Real.log (rosserCubeCutoff D) +
        (1 + K / Real.log (rosserCubeCutoff D)) *
          (sieveParameter D (rosserCubeCutoff D) - 3) / linearSieveInitialConstant)) atTop (𝓝 0) := by
  have hb := (tendsto_growing_log_rpow_div d δ hgap).comp Real.tendsto_log_atTop
  have hm := (hb.const_mul K).mul sieveParameter_rosserCubeCutoff_tendsto
  have hk := (sieveParameter_rosserCubeCutoff_tendsto.const_mul K).div_atTop Real.tendsto_log_atTop
  have hf := ((tendsto_const_nhds (x := (1 : ℝ))).add hk).div_const linearSieveInitialConstant
  have h := hm.add ((tendsto_growing_log_rpow_cube_gap d δ).mul hf)
  simp only [mul_zero, zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    rosserCubeCutoff_tendsto.eventually_ge_atTop 2] with D hD hm
  have hL := (Real.log_pos hD).ne'
  have hlogm := (Real.log_pos (show (1 : ℝ) < rosserCubeCutoff D by
    exact_mod_cast (show 1 < rosserCubeCutoff D by omega))).ne'
  dsimp only [Function.comp_def]
  unfold sieveParameter
  field_simp
theorem eventually_cube_initial_density_budget (d δ K ε : ℝ) (hd : 1 < d)
    (hgap : δ + 1 / d < 1) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧
      (Real.log D) ^ δ * (K / Real.log (rosserCubeCutoff D) +
        (1 + K / Real.log (rosserCubeCutoff D)) *
          (sieveParameter D (rosserCubeCutoff D) - 3) / linearSieveInitialConstant) ≤
        ε / growingSieveParameter d (Real.log D) := by
  filter_upwards [eventually_growingPrefixCutoff_properties d hd,
    (tendsto_cube_initial_density_budget d δ K hgap).eventually (gt_mem_nhds hε)] with D hc hb
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  refine ⟨hD, (le_div_iff₀ (growingSieveParameter_pos d (Real.log D) hL)).mpr ?_⟩
  convert! hb.le using 1
  ring
end Chen.LinearSieve
end

-- GrowingPrefixRatio
section
namespace Chen.LinearSieve
theorem growingPrefix_log_ratio_bound (d D : ℝ) (hD : 1 < D) (hL : 1 < Real.log D)
    (hw : 2 ≤ growingPrefixCutoff d D) (z : ℕ) (hmz : growingPrefixIndex d D ≤ z) :
    Real.log z / Real.log (growingPrefixIndex d D) ≤
      4 * growingSieveParameter d (Real.log D) / sieveParameter D (z + 1) := by
  have hm := (growingPrefixIndex_parameter_bounds d D hD hL hw).1
  have hmR : (2 : ℝ) ≤ growingPrefixIndex d D := by exact_mod_cast hm
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast (hm.trans hmz)
  have hfloor := Nat.lt_floor_add_one (growingPrefixCutoff d D)
  change growingPrefixCutoff d D < (growingPrefixIndex d D : ℝ) + 1 at hfloor
  have hwm : growingPrefixCutoff d D ≤ (growingPrefixIndex d D : ℝ) ^ 2 := by nlinarith
  have hlogw := Real.log_le_log (growingPrefixCutoff_pos d D) hwm
  rw [Real.log_pow] at hlogw
  norm_num only [Nat.cast_ofNat] at hlogw
  have hσ := growingSieveParameter_pos d (Real.log D) hL
  have he : (2 * growingSieveParameter d (Real.log D)) * Real.log (growingPrefixCutoff d D) =
      Real.log D := by rw [log_growingPrefixCutoff]; field_simp
  have hmass := mul_le_mul_of_nonneg_left hlogw (show 0 ≤ 2 * growingSieveParameter d (Real.log D) by positivity)
  rw [he] at hmass
  have hs := sieveParameter_pos hD (by linarith : (1 : ℝ) < (z : ℝ) + 1)
  apply (div_le_div_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < growingPrefixIndex d D)) hs).2
  have hzlog := Real.log_le_log (by linarith : (0 : ℝ) < z) (by linarith : (z : ℝ) ≤ (z : ℝ) + 1)
  have hzmul := mul_le_mul_of_nonneg_right hzlog hs.le
  have hez : Real.log ((z : ℝ) + 1) * sieveParameter D (z + 1) = Real.log D := by
    unfold sieveParameter
    have hn := (Real.log_pos (by linarith : (1 : ℝ) < (z : ℝ) + 1)).ne'
    field_simp
  rw [hez] at hzmul
  nlinarith
theorem growingPrefix_product_ratio_bound [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ d D : ℝ, 1 < D → 1 < Real.log D → 2 ≤ growingPrefixCutoff d D →
      ∀ z : ℕ, growingPrefixIndex d D ≤ z → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      sieveProduct P primeDensity (growingPrefixIndex d D + 1) / sieveProduct P primeDensity (z + 1) ≤
        (4 * (1 + K / Real.log 2)) * growingSieveParameter d (Real.log D) / sieveParameter D (z + 1) := by
  obtain ⟨K, hK, hb⟩ := primeDensity_sieveProduct_dimension_one
  refine ⟨K, hK, ?_⟩
  intro d D hD hL hw z hmz P hP hodd
  have hm := (growingPrefixIndex_parameter_bounds d D hD hL hw).1
  have hmR : (2 : ℝ) ≤ growingPrefixIndex d D := by exact_mod_cast hm
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast (hm.trans hmz)
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlogm := Real.log_pos (by linarith : (1 : ℝ) < growingPrefixIndex d D)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hmR
  have hcoeff := _root_.add_le_add (le_refl (1 : ℝ))
    (div_le_div_of_nonneg_left hK.le hlog2 hlog)
  have hratio := growingPrefix_log_ratio_bound d D hD hL hw z hmz
  have hmul := _root_.mul_le_mul hcoeff hratio
    (div_nonneg (Real.log_nonneg (by linarith : (1 : ℝ) ≤ z)) hlogm.le)
    (show 0 ≤ 1 + K / Real.log 2 by positivity)
  calc
    _ ≤ (1 + K / Real.log (growingPrefixIndex d D)) *
        (Real.log z / Real.log (growingPrefixIndex d D)) := hb _ z hm hmz P hP hodd
    _ ≤ (1 + K / Real.log 2) *
        (4 * growingSieveParameter d (Real.log D) / sieveParameter D (z + 1)) := hmul
    _ = _ := by ring
end Chen.LinearSieve
end

-- InflatedAbsorbedChildSum
section
open Filter
namespace Chen.LinearSieve
theorem weighted_buchstab_inflated_absorbed_lower [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∀ᶠ D : ℝ in atTop, ∀ z : ℕ, growingPrefixCutoff d D ≤ z → 3 ≤ sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∑ p ∈ Finset.Ioc (growingPrefixIndex d D) z,
        inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError * buchstabCoefficient P z p) ≤
      (1 - (1 - δ) / (16 * growingSieveParameter d (Real.log D))) *
        inflatedAuxiliaryError d δ D (sieveParameter D z) upperAuxiliaryError := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_inflated_contracted_lower
  filter_upwards [hb d δ (by linarith) hδ hδ1,
    eventually_inflatedTerminalLower_small d δ K ((1 - δ) / 8) hd hδ1.le hK.le (by linarith),
    eventually_growingPrefixCutoff_properties d (by linarith)] with D hsum hterminal hc
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  intro z hwz hs P hP hodd
  have hσ := (growingSieveParameter_pos d (Real.log D) hL).ne'
  have hparam := sieveParameter_growingPrefixCutoff d D hL
  have hsB := (sieveParameter_mem_Icc hD hw
    (show (z : ℝ) ∈ Set.Icc (growingPrefixCutoff d D) z from ⟨hwz, le_rfl⟩)).2
  rw [hparam] at hsB
  have h := hsum (growingPrefixCutoff d D) (2 * growingSieveParameter d (Real.log D)) z hw hwz hs
    hparam.le le_rfl P hP hodd
  have he := hterminal (sieveParameter D z) hs hsB
  have hcEq : (1 - (1 - δ) / (4 * (2 * growingSieveParameter d (Real.log D)))) +
      ((1 - δ) / 8) / (2 * growingSieveParameter d (Real.log D)) =
      1 - (1 - δ) / (16 * growingSieveParameter d (Real.log D)) := by field_simp; ring
  have hfinal := h.trans (_root_.add_le_add le_rfl he)
  rw [← add_mul, hcEq] at hfinal
  simpa only [growingPrefixIndex] using hfinal
theorem weighted_buchstab_inflated_absorbed_upper [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∀ᶠ D : ℝ in atTop, ∀ z : ℕ, growingPrefixCutoff d D ≤ z → 2 < sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∑ p ∈ Finset.Ioc (growingPrefixIndex d D) z,
        inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) upperAuxiliaryError * buchstabCoefficient P z p) ≤
      (1 - (1 - δ) / (16 * growingSieveParameter d (Real.log D))) *
        inflatedAuxiliaryError d δ D (sieveParameter D z) lowerAuxiliaryError := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_inflated_contracted_upper
  filter_upwards [hb d δ (by linarith) hδ hδ1,
    eventually_inflatedTerminalUpper_small d δ K ((1 - δ) / 8) hd hδ1.le hK.le (by linarith),
    eventually_growingPrefixCutoff_properties d (by linarith)] with D hsum hterminal hc
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  intro z hwz hs P hP hodd
  have hσ := (growingSieveParameter_pos d (Real.log D) hL).ne'
  have hparam := sieveParameter_growingPrefixCutoff d D hL
  have hsB := (sieveParameter_mem_Icc hD hw
    (show (z : ℝ) ∈ Set.Icc (growingPrefixCutoff d D) z from ⟨hwz, le_rfl⟩)).2
  rw [hparam] at hsB
  have h := hsum (growingPrefixCutoff d D) (2 * growingSieveParameter d (Real.log D)) z hw hwz hs
    hparam.le le_rfl P hP hodd
  have he := hterminal (sieveParameter D z) hs hsB
  have hcEq : (1 - (1 - δ) / (4 * (2 * growingSieveParameter d (Real.log D)))) +
      ((1 - δ) / 8) / (2 * growingSieveParameter d (Real.log D)) =
      1 - (1 - δ) / (16 * growingSieveParameter d (Real.log D)) := by field_simp; ring
  have hfinal := h.trans (_root_.add_le_add le_rfl he)
  rw [← add_mul, hcEq] at hfinal
  simpa only [growingPrefixIndex] using hfinal
end Chen.LinearSieve
end

-- InitialInflationBudget
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem auxiliaryInflation_initial_bound (d D s : ℝ) (hd : 0 ≤ d)
    (hD : 1 < D) (hL : (4 : ℝ) ^ d ≤ Real.log D) (hs : 0 ≤ s) (hs4 : s ≤ 4) :
    auxiliaryInflation d D s ≤ 1 + 15 * (4 : ℝ) ^ d / Real.log D := by
  have hmono := monotoneOn_auxiliaryInflation d D hd hD hs (by norm_num) hs4
  have hlog := Real.log_pos hD
  let x := (4 : ℝ) ^ d / Real.log D
  have hx0 : 0 ≤ x := div_nonneg (Real.rpow_nonneg (by norm_num) d) hlog.le
  have hx1 : x ≤ 1 := (div_le_one hlog).mpr hL
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hx3 : x ^ 3 ≤ x := by
    have h := mul_le_mul_of_nonneg_right hx2 hx0
    nlinarith
  have hx4 : x ^ 4 ≤ x := by
    have h := mul_le_mul hx2 hx2 (sq_nonneg x) hx0
    nlinarith
  have hp : (1 + x) ^ (4 : ℕ) ≤ 1 + 15 * x := by nlinarith
  apply hmono.trans
  unfold auxiliaryInflation
  rw [Real.rpow_ofNat]
  convert! hp using 1
  dsimp [x]
  ring
theorem eventually_auxiliaryInflation_initial_small (d ε : ℝ) (hd : 1 < d) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 4 →
      auxiliaryInflation d D s ≤ 1 + ε / growingSieveParameter d (Real.log D) := by
  have hlim := ((tendsto_growingSieveParameter_div_self d hd).const_mul (15 * (4 : ℝ) ^ d)).comp Real.tendsto_log_atTop
  simp only [mul_zero] at hlim
  filter_upwards [eventually_growingPrefixCutoff_properties d hd,
    Real.tendsto_log_atTop.eventually_ge_atTop ((4 : ℝ) ^ d),
    hlim.eventually (gt_mem_nhds hε)] with D hc hL hb
  rcases hc with ⟨hD, hlog, hw, hm, hlo, hhi, hlevel⟩
  dsimp only [Function.comp_def] at hb
  have hσ := growingSieveParameter_pos d (Real.log D) hlog
  have hsmall : 15 * (4 : ℝ) ^ d / Real.log D ≤ ε / growingSieveParameter d (Real.log D) := by
    apply (le_div_iff₀ hσ).mpr
    convert! hb.le using 1
    ring
  refine ⟨hD, ?_⟩
  intro s hs hs4
  exact (auxiliaryInflation_initial_bound d D s (by linarith) hD hL hs hs4).trans
    (_root_.add_le_add le_rfl hsmall)
theorem inflatedUpperError_weighted_transfer (d δ D s t : ℝ)
    (hD : 1 < D) (hs : 1 < s) (hst : s ≤ t) :
    t * inflatedAuxiliaryError d δ D t upperAuxiliaryError ≤
      auxiliaryInflation d D t * (s * inflatedAuxiliaryError d δ D s upperAuxiliaryError) := by
  have ht : 1 < t := hs.trans_le hst
  have hshape := antitoneOn_sq_mul_upperAuxiliaryError hs ht hst
  have hn : 0 ≤ s ^ 2 * upperAuxiliaryError s := mul_nonneg (sq_nonneg _) (upperAuxiliaryError_nonneg s hs)
  have hi := le_mul_of_one_le_left hn (one_le_auxiliaryInflation d D s hD (by linarith))
  have h := mul_le_mul_of_nonneg_left (hshape.trans hi)
    (mul_nonneg (auxiliaryInflation_pos d D t hD (by linarith)).le (Real.rpow_nonneg (Real.log_pos hD).le (-δ)))
  unfold inflatedAuxiliaryError auxiliaryErrorScale
  convert! h using 1 <;> ring
theorem eventually_inflatedUpperError_initial_transfer (d δ ε : ℝ) (hd : 1 < d) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, 1 < D ∧ ∀ s t : ℝ, 1 < s → s ≤ t → t ≤ 4 →
      t * inflatedAuxiliaryError d δ D t upperAuxiliaryError ≤
        (1 + ε / growingSieveParameter d (Real.log D)) *
          (s * inflatedAuxiliaryError d δ D s upperAuxiliaryError) := by
  filter_upwards [eventually_auxiliaryInflation_initial_small d ε hd hε] with D hD
  refine ⟨hD.1, ?_⟩
  intro s t hs hst ht4
  apply (inflatedUpperError_weighted_transfer d δ D s t hD.1 hs hst).trans
  apply mul_le_mul_of_nonneg_right (hD.2 t (by linarith) ht4)
  exact mul_nonneg (by linarith) (inflatedAuxiliaryError_nonneg d δ D s upperAuxiliaryError hD.1
    (by linarith) (upperAuxiliaryError_nonneg s hs))
end Chen.LinearSieve
end

-- InitialTransferAlgebra
section
namespace Chen.LinearSieve
theorem initial_density_loss_le_error (d δ D s r g : ℝ)
    (hD : 1 < D) (hs : 1 < s) (hs3 : s ≤ 3) (hr : 0 ≤ r) (hg : 0 ≤ g) :
    (linearSieveInitialConstant * r + (1 + r) * g) / s ≤
      ((Real.log D) ^ δ * (r + (1 + r) * g / linearSieveInitialConstant)) *
        inflatedAuxiliaryError d δ D s upperAuxiliaryError := by
  have hA : 0 < linearSieveInitialConstant := by linarith [linearSieveInitialConstant_ge_three]
  have hc : 0 ≤ r + (1 + r) * g / linearSieveInitialConstant := by positivity
  have h := rpow_mul_inflatedAuxiliaryError_ge d δ D s upperAuxiliaryError hD
    (by linarith) (upperAuxiliaryError_nonneg s hs)
  rw [upperAuxiliaryError_initial s hs hs3] at h
  have hm := mul_le_mul_of_nonneg_left h hc
  convert! hm using 1
  · field_simp
  · ring
theorem initial_transfer_absorption (α σ r : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hσ : 1 ≤ σ) (hr : 0 ≤ r) (hrx : r ≤ α / (512 * σ)) :
    α / (512 * σ) + (1 - α / (64 * σ)) * (1 + r) * (1 + α / (512 * σ)) ≤ 1 := by
  have hσ0 : 0 < σ := by linarith
  let x := α / (512 * σ)
  have hx : 0 ≤ x := div_nonneg hα (by positivity)
  have he : α / (64 * σ) = 8 * x := by dsimp [x]; field_simp; ring
  have hρ : 0 ≤ 1 - α / (64 * σ) := by
    have h := (div_le_one (by positivity : 0 < 64 * σ)).mpr (show α ≤ 64 * σ by linarith)
    linarith
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (_root_.add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hrx) hρ) (show 0 ≤ 1 + x by linarith)
  change (1 - α / (64 * σ)) * (1 + r) * (1 + x) ≤
    (1 - α / (64 * σ)) * (1 + x) * (1 + x) at hm
  rw [he] at hm ⊢
  change x + (1 - 8 * x) * (1 + r) * (1 + x) ≤ 1
  have hx3 := mul_nonneg hx (sq_nonneg x)
  nlinarith [sq_nonneg x]
end Chen.LinearSieve
end

-- RosserFullErrorStep
section
open Filter Finset
namespace Chen.LinearSieve
theorem rosserPartialDefect_fullError_upper_step [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∀ᶠ D : ℝ in atTop, ∀ R : ℕ, ∀ M : ℝ, 1 ≤ M → ∀ z : ℕ,
      growingPrefixCutoff d D ≤ z → 3 ≤ sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (¬(true = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2)) →
      (∀ p ∈ Ioc (growingPrefixIndex d D) z, p ∈ P →
        rosserPartialDefect P R p false (D / p) ≤
          lowerContinuousError (sieveParameter D p - 1) +
          M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError) →
      rosserPartialDefect P (R + 1) (z + 1) true D ≤
        rosserPartialPrefix P R z true D (growingPrefixIndex d D) +
        upperContinuousError (sieveParameter D z) +
        M * ((1 - (1 - δ) / (32 * growingSieveParameter d (Real.log D))) *
          inflatedAuxiliaryError d δ D (sieveParameter D z) upperAuxiliaryError) := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_lowerContinuousError_auxiliary
  filter_upwards [weighted_buchstab_inflated_absorbed_lower d δ hd hδ hδ1,
    eventually_continuousTerminalLower_small d δ K ((1 - δ) / 16)
      hd hgap hK.le (by linarith),
    eventually_growingPrefixCutoff_properties d (by linarith)] with D hsum hterminal hc
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  intro R M hM z hwz hs P hP hodd hactive hchild
  have hM0 : 0 ≤ M := by linarith
  have hmz : growingPrefixIndex d D ≤ z :=
    (Nat.floor_le_floor hwz).trans_eq (Nat.floor_natCast z)
  have h := rosserPartialDefect_step_of_child_bound P hP hodd R z
    (growingPrefixIndex d D) hmz true D
    (fun p => lowerContinuousError (sieveParameter D p - 1))
    (fun p => M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError)
    hactive hchild
  have hscale : (∑ p ∈ Ioc (growingPrefixIndex d D) z,
      (M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError) *
        buchstabCoefficient P z p) =
      M * ∑ p ∈ Ioc (growingPrefixIndex d D) z,
        inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError *
          buchstabCoefficient P z p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hscale] at h
  have hparam := sieveParameter_growingPrefixCutoff d D hL
  have hsB := (sieveParameter_mem_Icc hD hw
    (show (z : ℝ) ∈ Set.Icc (growingPrefixCutoff d D) z from ⟨hwz, le_rfl⟩)).2
  rw [hparam] at hsB
  have hb' := hb D (growingPrefixCutoff d D) z hD hw hwz hs P hP hodd
  have ht := hterminal (sieveParameter D z) hs hsB
  have he := mul_le_mul_of_nonneg_left (hsum z hwz hs P hP hodd) hM0
  have hE := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D z)
    upperAuxiliaryError hD (by linarith) (upperAuxiliaryError_nonneg _ (by linarith))
  have hσ := growingSieveParameter_pos d (Real.log D) hL
  have hsmall : 0 ≤ (((1 - δ) / 16) / (2 * growingSieveParameter d (Real.log D))) *
      inflatedAuxiliaryError d δ D (sieveParameter D z) upperAuxiliaryError :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) hE
  have htM := ht.trans (le_mul_of_one_le_left hsmall hM)
  have hbM := hb'.trans (_root_.add_le_add le_rfl htM)
  have hfinal := h.trans (_root_.add_le_add (_root_.add_le_add le_rfl hbM) he)
  have hcEq : (((1 - δ) / 16) / (2 * growingSieveParameter d (Real.log D))) +
      (1 - (1 - δ) / (16 * growingSieveParameter d (Real.log D))) =
      1 - (1 - δ) / (32 * growingSieveParameter d (Real.log D)) := by
    field_simp
    ring
  calc
    _ ≤ _ := hfinal
    _ = _ := by rw [← hcEq]; ring
theorem rosserPartialDefect_fullError_lower_step [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∀ᶠ D : ℝ in atTop, ∀ R : ℕ, ∀ M : ℝ, 1 ≤ M → ∀ z : ℕ,
      growingPrefixCutoff d D ≤ z → 2 < sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (¬(false = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2)) →
      (∀ p ∈ Ioc (growingPrefixIndex d D) z, p ∈ P →
        rosserPartialDefect P R p true (D / p) ≤
          upperContinuousError (sieveParameter D p - 1) +
          M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) upperAuxiliaryError) →
      rosserPartialDefect P (R + 1) (z + 1) false D ≤
        rosserPartialPrefix P R z false D (growingPrefixIndex d D) +
        lowerContinuousError (sieveParameter D z) +
        M * ((1 - (1 - δ) / (32 * growingSieveParameter d (Real.log D))) *
          inflatedAuxiliaryError d δ D (sieveParameter D z) lowerAuxiliaryError) := by
  obtain ⟨K, hK, hb⟩ := weighted_buchstab_upperContinuousError_auxiliary
  filter_upwards [weighted_buchstab_inflated_absorbed_upper d δ hd hδ hδ1,
    eventually_continuousTerminalUpper_small d δ K ((1 - δ) / 16)
      hd hgap hK.le (by linarith),
    eventually_growingPrefixCutoff_properties d (by linarith)] with D hsum hterminal hc
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  intro R M hM z hwz hs P hP hodd hactive hchild
  have hM0 : 0 ≤ M := by linarith
  have hmz : growingPrefixIndex d D ≤ z :=
    (Nat.floor_le_floor hwz).trans_eq (Nat.floor_natCast z)
  have h := rosserPartialDefect_step_of_child_bound P hP hodd R z
    (growingPrefixIndex d D) hmz false D
    (fun p => upperContinuousError (sieveParameter D p - 1))
    (fun p => M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) upperAuxiliaryError)
    hactive hchild
  have hscale : (∑ p ∈ Ioc (growingPrefixIndex d D) z,
      (M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) upperAuxiliaryError) *
        buchstabCoefficient P z p) =
      M * ∑ p ∈ Ioc (growingPrefixIndex d D) z,
        inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) upperAuxiliaryError *
          buchstabCoefficient P z p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  rw [hscale] at h
  have hparam := sieveParameter_growingPrefixCutoff d D hL
  have hsB := (sieveParameter_mem_Icc hD hw
    (show (z : ℝ) ∈ Set.Icc (growingPrefixCutoff d D) z from ⟨hwz, le_rfl⟩)).2
  rw [hparam] at hsB
  have hb' := hb D (growingPrefixCutoff d D) z hD hw hwz hs P hP hodd
  have ht := hterminal (sieveParameter D z) hs hsB
  have he := mul_le_mul_of_nonneg_left (hsum z hwz hs P hP hodd) hM0
  have hE := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D z)
    lowerAuxiliaryError hD (by linarith) (lowerAuxiliaryError_nonneg _ (by linarith))
  have hσ := growingSieveParameter_pos d (Real.log D) hL
  have hsmall : 0 ≤ (((1 - δ) / 16) / (2 * growingSieveParameter d (Real.log D))) *
      inflatedAuxiliaryError d δ D (sieveParameter D z) lowerAuxiliaryError :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) hE
  have htM := ht.trans (le_mul_of_one_le_left hsmall hM)
  have hbM := hb'.trans (_root_.add_le_add le_rfl htM)
  have hfinal := h.trans (_root_.add_le_add (_root_.add_le_add le_rfl hbM) he)
  have hcEq : (((1 - δ) / 16) / (2 * growingSieveParameter d (Real.log D))) +
      (1 - (1 - δ) / (16 * growingSieveParameter d (Real.log D))) =
      1 - (1 - δ) / (32 * growingSieveParameter d (Real.log D)) := by
    field_simp
    ring
  calc
    _ ≤ _ := hfinal
    _ = _ := by rw [← hcEq]; ring
end Chen.LinearSieve
end

-- RosserPrefixNormalization
section
open Finset
open scoped Classical
namespace Chen.LinearSieve
theorem rosserPartialDefect_le_defect (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (N z : ℕ) (upper : Bool) (D : ℝ) :
    rosserPartialDefect P N z upper D ≤ rosserRelativeDefect P z upper D := by
  have h := (rosserDefect_partial_bounds P hP hodd N z upper D).1
  rw [rosserPartialDefect_eq_div, rosserRelativeDefect]
  apply div_le_div_of_nonneg_right _ (primeDensity_sieveProduct_pos P hP hodd z).le
  linarith
theorem rosserPartialPrefix_eq_product_ratio (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (N z m : ℕ) (upper : Bool) (D : ℝ)
    (hactive : ¬(upper = false ∧ D ≤ ((m + 1 : ℕ) : ℝ) ^ 2)) :
    rosserPartialPrefix P N z upper D m =
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        rosserPartialDefect P (N + 1) (m + 1) upper D := by
  rw [rosserPartialDefect_split P hP hodd N m m le_rfl upper D hactive]
  simp only [Ioc_self, sum_empty, add_zero]
  unfold rosserPartialPrefix
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  have hm := (primeDensity_sieveProduct_pos P hP hodd (m + 1)).ne'
  have hz := (primeDensity_sieveProduct_pos P hP hodd (z + 1)).ne'
  unfold buchstabCoefficient
  split_ifs
  · field_simp
  · simp
theorem rosserPartialPrefix_le_product_ratio_defect (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (N z m : ℕ) (upper : Bool) (D : ℝ)
    (hactive : ¬(upper = false ∧ D ≤ ((m + 1 : ℕ) : ℝ) ^ 2)) :
    rosserPartialPrefix P N z upper D m ≤
      (sieveProduct P primeDensity (m + 1) / sieveProduct P primeDensity (z + 1)) *
        rosserRelativeDefect P (m + 1) upper D := by
  rw [rosserPartialPrefix_eq_product_ratio P hP hodd N z m upper D hactive]
  exact mul_le_mul_of_nonneg_left (rosserPartialDefect_le_defect P hP hodd (N + 1) (m + 1) upper D)
    (div_nonneg (primeDensity_sieveProduct_pos P hP hodd (m + 1)).le
      (primeDensity_sieveProduct_pos P hP hodd (z + 1)).le)
end Chen.LinearSieve
end

-- RosserGrowingPrefix
section
open Filter
namespace Chen.LinearSieve
theorem rosserPartialPrefix_growing_bound [Fact PrimeEstimates] (d δ : ℝ) (hd : 2 < d) :
    ∀ᶠ D in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ N z : ℕ, ∀ upper : Bool,
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        (sieveProduct P primeDensity (growingPrefixIndex d D + 1) / sieveProduct P primeDensity (z + 1)) *
          Real.exp (-growingSieveParameter d (Real.log D)) * inflatedAuxiliaryError d δ D
            (sieveParameter D (growingPrefixIndex d D + 1)) upperAuxiliaryError ∧
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        (sieveProduct P primeDensity (growingPrefixIndex d D + 1) / sieveProduct P primeDensity (z + 1)) *
          Real.exp (-growingSieveParameter d (Real.log D)) * inflatedAuxiliaryError d δ D
            (sieveParameter D (growingPrefixIndex d D + 1)) lowerAuxiliaryError := by
  have hg := (tendsto_growingSieveParameter_atTop d (by linarith)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_growingPrefixCutoff_properties d (by linarith),
    rosserRelativeDefect_growing_parameter d δ hd, hg.eventually_ge_atTop 6] with D hc hb hσ
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  dsimp only [Function.comp_def] at hσ
  intro P hP hodd N z upper
  have hs : 6 ≤ sieveParameter D (growingPrefixIndex d D + 1) := hσ.trans hlo
  have hactive : ¬(upper = false ∧ D ≤ (((growingPrefixIndex d D + 1 : ℕ) : ℝ)) ^ 2) := by
    rintro ⟨_, h⟩
    exact (not_le.mpr hlevel) h
  have hprefix := rosserPartialPrefix_le_product_ratio_defect P hP hodd N z
    (growingPrefixIndex d D) upper D hactive
  have hsmall := hb (growingPrefixIndex d D) hm hlo P hP hodd upper
  have hratio : 0 ≤ sieveProduct P primeDensity (growingPrefixIndex d D + 1) /
      sieveProduct P primeDensity (z + 1) :=
    div_nonneg (primeDensity_sieveProduct_pos P hP hodd _).le
      (primeDensity_sieveProduct_pos P hP hodd _).le
  have he := Real.exp_le_exp.mpr (neg_le_neg hlo)
  have hstep : ∀ H : ℝ → ℝ,
      rosserRelativeDefect P (growingPrefixIndex d D + 1) upper D ≤
        Real.exp (-sieveParameter D (growingPrefixIndex d D + 1)) *
          inflatedAuxiliaryError d δ D (sieveParameter D (growingPrefixIndex d D + 1)) H →
      0 ≤ H (sieveParameter D (growingPrefixIndex d D + 1)) →
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        (sieveProduct P primeDensity (growingPrefixIndex d D + 1) / sieveProduct P primeDensity (z + 1)) *
          Real.exp (-growingSieveParameter d (Real.log D)) * inflatedAuxiliaryError d δ D
            (sieveParameter D (growingPrefixIndex d D + 1)) H := by
    intro H hbound hH
    have hE := inflatedAuxiliaryError_nonneg d δ D _ H hD (by linarith) hH
    have htail := hbound.trans (mul_le_mul_of_nonneg_right he hE)
    calc
      _ ≤ (sieveProduct P primeDensity (growingPrefixIndex d D + 1) /
          sieveProduct P primeDensity (z + 1)) * rosserRelativeDefect P (growingPrefixIndex d D + 1) upper D := hprefix
      _ ≤ (sieveProduct P primeDensity (growingPrefixIndex d D + 1) /
          sieveProduct P primeDensity (z + 1)) *
            (Real.exp (-growingSieveParameter d (Real.log D)) *
              inflatedAuxiliaryError d δ D (sieveParameter D (growingPrefixIndex d D + 1)) H) :=
        mul_le_mul_of_nonneg_left htail hratio
      _ = _ := by ring
  exact ⟨hstep upperAuxiliaryError hsmall.1 (upperAuxiliaryError_nonneg _ (by linarith)),
    hstep lowerAuxiliaryError hsmall.2 (lowerAuxiliaryError_nonneg _ (by linarith))⟩
theorem rosserPartialPrefix_growing_uniform_bound [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ d δ : ℝ, 2 < d → ∀ᶠ D in atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ N z : ℕ, growingPrefixIndex d D ≤ z → ∀ upper : Bool,
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        ((4 * (1 + K / Real.log 2)) * growingSieveParameter d (Real.log D) / sieveParameter D (z + 1)) *
          Real.exp (-growingSieveParameter d (Real.log D)) * inflatedAuxiliaryError d δ D
            (sieveParameter D (growingPrefixIndex d D + 1)) upperAuxiliaryError ∧
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        ((4 * (1 + K / Real.log 2)) * growingSieveParameter d (Real.log D) / sieveParameter D (z + 1)) *
          Real.exp (-growingSieveParameter d (Real.log D)) * inflatedAuxiliaryError d δ D
            (sieveParameter D (growingPrefixIndex d D + 1)) lowerAuxiliaryError := by
  obtain ⟨K, hK, hratio⟩ := growingPrefix_product_ratio_bound
  refine ⟨K, hK, ?_⟩
  intro d δ hd
  have hg := (tendsto_growingSieveParameter_atTop d (by linarith)).comp Real.tendsto_log_atTop
  filter_upwards [rosserPartialPrefix_growing_bound d δ hd,
    eventually_growingPrefixCutoff_properties d (by linarith), hg.eventually_ge_atTop 6] with D hp hc hσ
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  dsimp only [Function.comp_def] at hσ
  intro P hP hodd N z hmz upper
  have h := hp P hP hodd N z upper
  have hr := hratio d D hD hL hw z hmz P hP hodd
  have hs : 6 ≤ sieveParameter D (growingPrefixIndex d D + 1) := hσ.trans hlo
  have hu := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D (growingPrefixIndex d D + 1)) upperAuxiliaryError hD (by linarith)
    (upperAuxiliaryError_nonneg _ (by linarith))
  have hl := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D (growingPrefixIndex d D + 1)) lowerAuxiliaryError hD (by linarith)
    (lowerAuxiliaryError_nonneg _ (by linarith))
  have he := mul_le_mul_of_nonneg_right hr (Real.exp_pos (-growingSieveParameter d (Real.log D))).le
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right he hu), h.2.trans (mul_le_mul_of_nonneg_right he hl)⟩
end Chen.LinearSieve
end

-- RosserParentPrefix
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem growingPrefix_bound_transport (C σ s t e Es Et p : ℝ)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hs : 0 < s) (ht : 0 < t)
    (hσt : σ ≤ t) (he : 0 ≤ e) (hEs : 0 ≤ Es)
    (hp : p ≤ (C * σ / s) * e * Et) (hEt : Et ≤ (s / t) * Es) :
    p ≤ C * e * Es := by
  have hmul := mul_le_mul_of_nonneg_left hEt
    (mul_nonneg (div_nonneg (mul_nonneg hC hσ) hs.le) he)
  have hr : σ / t ≤ 1 := (div_le_one ht).mpr hσt
  have hlast := mul_le_mul_of_nonneg_right hr (mul_nonneg (mul_nonneg hC he) hEs)
  calc
    p ≤ (C * σ / s) * e * Et := hp
    _ ≤ (C * σ / s) * e * ((s / t) * Es) := hmul
    _ = (σ / t) * (C * e * Es) := by field_simp
    _ ≤ C * e * Es := by simpa only [one_mul] using hlast
theorem rosserPartialPrefix_parent_bound [Fact PrimeEstimates] :
    ∃ C : ℝ, 0 < C ∧ ∀ d δ : ℝ, 2 < d → ∀ᶠ D in atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ N z : ℕ, growingPrefixIndex d D ≤ z → 3 ≤ sieveParameter D (z + 1) →
      ∀ upper : Bool,
      (rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        C * Real.exp (-growingSieveParameter d (Real.log D)) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) upperAuxiliaryError) ∧
      (rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        C * Real.exp (-growingSieveParameter d (Real.log D)) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError) := by
  obtain ⟨K, hK, hpref⟩ := rosserPartialPrefix_growing_uniform_bound
  let C := 4 * (1 + K / Real.log 2)
  have hC : 0 < C := by
    dsimp [C]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  refine ⟨C, hC, ?_⟩
  intro d δ hd
  filter_upwards [hpref d δ hd, eventually_inflatedAuxiliaryError_transport d δ (by linarith),
    eventually_growingPrefixCutoff_properties d (by linarith)] with D hp htrans hc
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  intro P hP hodd N z hmz hs upper
  have hst : sieveParameter D (z + 1) ≤ sieveParameter D (growingPrefixIndex d D + 1) := by
    apply sieveParameter_antitone hD
    · change 1 < (growingPrefixIndex d D : ℝ) + 1
      exact_mod_cast (show 1 < growingPrefixIndex d D + 1 by omega)
    · change 1 < (z : ℝ) + 1
      exact_mod_cast (show 1 < z + 1 by omega)
    · exact_mod_cast Nat.add_le_add_right hmz 1
  have ht0 : 0 < sieveParameter D (growingPrefixIndex d D + 1) := by linarith
  have hσ := (growingSieveParameter_pos d (Real.log D) hL).le
  have hb := hp P hP hodd N z hmz upper
  have ht := htrans.2 _ _ hs hst hhi
  have hstep : ∀ H : ℝ → ℝ, 0 ≤ H (sieveParameter D (z + 1)) →
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        (C * growingSieveParameter d (Real.log D) / sieveParameter D (z + 1)) *
          Real.exp (-growingSieveParameter d (Real.log D)) * inflatedAuxiliaryError d δ D
            (sieveParameter D (growingPrefixIndex d D + 1)) H →
      inflatedAuxiliaryError d δ D (sieveParameter D (growingPrefixIndex d D + 1)) H ≤
        (sieveParameter D (z + 1) / sieveParameter D (growingPrefixIndex d D + 1)) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) H →
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        C * Real.exp (-growingSieveParameter d (Real.log D)) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) H := by
    intro H hH hb ht
    exact growingPrefix_bound_transport _ _ _ _ _ _ _ _ hC.le hσ (by linarith) ht0 hlo
      (Real.exp_pos _).le (inflatedAuxiliaryError_nonneg d δ D _ H hD (by linarith) hH) hb ht
  exact ⟨hstep upperAuxiliaryError (upperAuxiliaryError_nonneg _ (by linarith)) hb.1 ht.1,
    hstep lowerAuxiliaryError (lowerAuxiliaryError_nonneg _ (by linarith)) hb.2 ht.2⟩
end Chen.LinearSieve
end

-- RosserPrefixAbsorption
section
open Filter
open scoped Topology
namespace Chen.LinearSieve
theorem rosserPartialPrefix_lower_parent_bound [Fact PrimeEstimates] :
    ∃ C : ℝ, 0 < C ∧ ∀ d δ : ℝ, 2 < d → ∀ᶠ D in atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ N z : ℕ, growingPrefixIndex d D ≤ z → 2 ≤ sieveParameter D (z + 1) →
      ∀ upper : Bool,
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        C * Real.exp (-growingSieveParameter d (Real.log D)) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError := by
  obtain ⟨K, hK, hpref⟩ := rosserPartialPrefix_growing_uniform_bound
  let C := 4 * (1 + K / Real.log 2)
  have hC : 0 < C := by
    dsimp [C]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  refine ⟨C, hC, ?_⟩
  intro d δ hd
  filter_upwards [hpref d δ hd, eventually_inflatedLowerAuxiliaryError_transport d δ (by linarith),
    eventually_growingPrefixCutoff_properties d (by linarith)] with D hp htrans hc
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  intro P hP hodd N z hmz hs upper
  have hst : sieveParameter D (z + 1) ≤ sieveParameter D (growingPrefixIndex d D + 1) := by
    apply sieveParameter_antitone hD
    · change 1 < (growingPrefixIndex d D : ℝ) + 1
      exact_mod_cast (show 1 < growingPrefixIndex d D + 1 by omega)
    · change 1 < (z : ℝ) + 1
      exact_mod_cast (show 1 < z + 1 by omega)
    · exact_mod_cast Nat.add_le_add_right hmz 1
  have ht0 : 0 < sieveParameter D (growingPrefixIndex d D + 1) := by linarith
  have hσ := (growingSieveParameter_pos d (Real.log D) hL).le
  have hb := (hp P hP hodd N z hmz upper).2
  have ht := htrans.2 _ _ hs hst hhi
  exact growingPrefix_bound_transport _ _ _ _ _ _ _ _ hC.le hσ (by linarith) ht0 hlo
    (Real.exp_pos _).le
    (inflatedAuxiliaryError_nonneg d δ D _ lowerAuxiliaryError hD (by linarith)
      (lowerAuxiliaryError_nonneg _ (by linarith))) hb ht
theorem eventually_growingPrefix_coefficient_small (d C ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop,
      C * Real.exp (-growingSieveParameter d (Real.log D)) ≤ ε / growingSieveParameter d (Real.log D) := by
  have hg := (tendsto_growingSieveParameter_atTop d hd).comp Real.tendsto_log_atTop
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 (by norm_num)).comp hg).const_mul C
  simp only [Real.rpow_one, neg_one_mul, mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds hε), hg.eventually (eventually_gt_atTop 0)] with D he hσ
  dsimp only [Function.comp_def] at he hσ
  apply (le_div_iff₀ hσ).mpr
  convert! he.le using 1
  ring
theorem rosserPartialPrefix_parent_inverse_small [Fact PrimeEstimates] (d δ ε : ℝ) (hd : 2 < d) (hε : 0 < ε) :
    ∀ᶠ D in atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ N z : ℕ, growingPrefixIndex d D ≤ z → 3 ≤ sieveParameter D (z + 1) →
      ∀ upper : Bool,
      (rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        (ε / growingSieveParameter d (Real.log D)) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) upperAuxiliaryError) ∧
      (rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        (ε / growingSieveParameter d (Real.log D)) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError) := by
  obtain ⟨C, _, hb⟩ := rosserPartialPrefix_parent_bound
  filter_upwards [hb d δ hd, eventually_growingPrefix_coefficient_small d C ε (by linarith) hε,
    eventually_gt_atTop (1 : ℝ)] with D hb he hD
  intro P hP hodd N z hmz hs upper
  have h := hb P hP hodd N z hmz hs upper
  have hu := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D (z + 1)) upperAuxiliaryError hD (by linarith)
    (upperAuxiliaryError_nonneg _ (by linarith))
  have hl := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError hD (by linarith)
    (lowerAuxiliaryError_nonneg _ (by linarith))
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right he hu), h.2.trans (mul_le_mul_of_nonneg_right he hl)⟩
theorem rosserPartialPrefix_lower_parent_inverse_small [Fact PrimeEstimates] (d δ ε : ℝ) (hd : 2 < d) (hε : 0 < ε) :
    ∀ᶠ D in atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ N z : ℕ, growingPrefixIndex d D ≤ z → 2 ≤ sieveParameter D (z + 1) →
      ∀ upper : Bool,
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        (ε / growingSieveParameter d (Real.log D)) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError := by
  obtain ⟨C, _, hb⟩ := rosserPartialPrefix_lower_parent_bound
  filter_upwards [hb d δ hd, eventually_growingPrefix_coefficient_small d C ε (by linarith) hε,
    eventually_gt_atTop (1 : ℝ)] with D hb he hD
  intro P hP hodd N z hmz hs upper
  exact (hb P hP hodd N z hmz hs upper).trans (mul_le_mul_of_nonneg_right he
    (inflatedAuxiliaryError_nonneg d δ D _ lowerAuxiliaryError hD (by linarith)
      (lowerAuxiliaryError_nonneg _ (by linarith))))
end Chen.LinearSieve
end

-- RosserUnroundedPrefix
section
open Filter
namespace Chen.LinearSieve
theorem sieveParameter_adjacent_bound (D : ℝ) (hD : 1 < D) (z : ℕ) (hz : 2 ≤ z) :
    sieveParameter D z ≤ 2 * sieveParameter D (z + 1) := by
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hlogz := Real.log_pos (by linarith : (1 : ℝ) < z)
  have hlogz1 := Real.log_pos (by linarith : (1 : ℝ) < z + 1)
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < z + 1)
    (by nlinarith : (z : ℝ) + 1 ≤ (z : ℝ) ^ 2)
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  unfold sieveParameter
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hlogz hlogz1).mpr
  have h := mul_le_mul_of_nonneg_left hlog (Real.log_pos hD).le
  nlinarith
theorem rosserPartialPrefix_unrounded_upper_bound [Fact PrimeEstimates] :
    ∃ C : ℝ, 0 < C ∧ ∀ d δ : ℝ, 2 < d → ∀ᶠ D in atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ N z : ℕ, growingPrefixIndex d D + 1 ≤ z → 3 ≤ sieveParameter D z →
      ∀ upper : Bool,
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        C * Real.exp (-growingSieveParameter d (Real.log D)) *
          inflatedAuxiliaryError d δ D (sieveParameter D z) upperAuxiliaryError := by
  obtain ⟨K, hK, hpref⟩ := rosserPartialPrefix_growing_uniform_bound
  let C := 4 * (1 + K / Real.log 2)
  have hC : 0 < C := by
    dsimp [C]
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  refine ⟨2 * C, by positivity, ?_⟩
  intro d δ hd
  filter_upwards [hpref d δ hd, eventually_inflatedAuxiliaryError_transport d δ (by linarith),
    eventually_growingPrefixCutoff_properties d (by linarith)] with D hp htrans hc
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  intro P hP hodd N z hmz hs upper
  have hz : 2 ≤ z := by omega
  have hzR : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hsp := sieveParameter_pos hD (show 1 < (z : ℝ) + 1 by linarith)
  have hsz : 0 < sieveParameter D z := by linarith
  have hst : sieveParameter D z ≤ sieveParameter D (growingPrefixIndex d D + 1) := by
    apply sieveParameter_antitone hD
    · change 1 < (growingPrefixIndex d D : ℝ) + 1
      exact_mod_cast (show 1 < growingPrefixIndex d D + 1 by omega)
    · exact hzR
    · exact_mod_cast hmz
  have ht0 : 0 < sieveParameter D (growingPrefixIndex d D + 1) := hsz.trans_le hst
  have hσ := (growingSieveParameter_pos d (Real.log D) hL).le
  have hb := (hp P hP hodd N z (by omega) upper).1
  have ht := (htrans.2 _ _ hs hst hhi).1
  have hratio := sieveParameter_adjacent_bound D hD z hz
  have hcoef : C * growingSieveParameter d (Real.log D) / sieveParameter D (z + 1) ≤
      (2 * C) * growingSieveParameter d (Real.log D) / sieveParameter D z := by
    apply (div_le_div_iff₀ hsp hsz).mpr
    have h := mul_le_mul_of_nonneg_left hratio (mul_nonneg hC.le hσ)
    nlinarith
  have hEt := inflatedAuxiliaryError_nonneg d δ D _ upperAuxiliaryError hD ht0.le
    (upperAuxiliaryError_nonneg _ (by linarith))
  have hb' := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le) hEt)
  exact growingPrefix_bound_transport _ _ _ _ _ _ _ _ (by positivity) hσ hsz ht0 hlo
    (Real.exp_pos _).le (inflatedAuxiliaryError_nonneg d δ D _ upperAuxiliaryError hD hsz.le
      (upperAuxiliaryError_nonneg _ (by linarith))) hb' ht
theorem rosserPartialPrefix_unrounded_upper_inverse_small [Fact PrimeEstimates] (d δ ε : ℝ) (hd : 2 < d) (hε : 0 < ε) :
    ∀ᶠ D in atTop,
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ N z : ℕ, growingPrefixIndex d D + 1 ≤ z → 3 ≤ sieveParameter D z →
      ∀ upper : Bool,
      rosserPartialPrefix P N z upper D (growingPrefixIndex d D) ≤
        (ε / growingSieveParameter d (Real.log D)) *
          inflatedAuxiliaryError d δ D (sieveParameter D z) upperAuxiliaryError := by
  obtain ⟨C, _, hb⟩ := rosserPartialPrefix_unrounded_upper_bound
  filter_upwards [hb d δ hd, eventually_growingPrefix_coefficient_small d C ε (by linarith) hε,
    eventually_gt_atTop (1 : ℝ)] with D hb he hD
  intro P hP hodd N z hmz hs upper
  exact (hb P hP hodd N z hmz hs upper).trans (mul_le_mul_of_nonneg_right he
    (inflatedAuxiliaryError_nonneg d δ D _ upperAuxiliaryError hD (by linarith)
      (upperAuxiliaryError_nonneg _ (by linarith))))
end Chen.LinearSieve
end

-- RosserCubeErrorStep
section
open Filter Finset
open scoped Topology
namespace Chen.LinearSieve
theorem rosserRelativeDefect_unrounded_upper_step [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∀ᶠ D : ℝ in atTop, ∀ M : ℝ, 1 ≤ M → ∀ z : ℕ,
      growingPrefixCutoff d D ≤ z → growingPrefixIndex d D + 1 ≤ z → 3 ≤ sieveParameter D z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∀ p ∈ Ioc (growingPrefixIndex d D) z, p ∈ P →
        rosserRelativeDefect P p false (D / p) ≤ lowerContinuousError (sieveParameter (D / p) p) +
          M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError) →
      rosserRelativeDefect P (z + 1) true D ≤ upperContinuousError (sieveParameter D z) +
        M * ((1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D))) *
          inflatedAuxiliaryError d δ D (sieveParameter D z) upperAuxiliaryError) := by
  filter_upwards [rosserPartialDefect_fullError_upper_step d δ hd hδ hδ1 hgap,
    rosserPartialPrefix_unrounded_upper_inverse_small d δ ((1 - δ) / 64) (by linarith) (by linarith),
    eventually_growingPrefixCutoff_properties d (by linarith)] with D hb hpref hc
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  intro M hM z hwz hmz hs P hP hodd hchild
  have h := hb (z + 1) M hM z hwz hs P hP hodd (by simp) (by
    intro p hp hpP
    have hpz := (mem_Ioc.mp hp).2
    rw [rosserPartialDefect_eq_defect P (z + 1) p false (D / p) (by omega)]
    have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hodd p hpP; omega)
    simpa only [sieveParameter_div_self D p (by linarith : 0 < D) hpR] using hchild p hp hpP)
  rw [rosserPartialDefect_eq_defect P (z + 1 + 1) (z + 1) true D (by omega)] at h
  have hp := hpref P hP hodd (z + 1) z hmz hs true
  have hσ := growingSieveParameter_pos d (Real.log D) hL
  have hE := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D z) upperAuxiliaryError hD
    (by linarith) (upperAuxiliaryError_nonneg _ (by linarith))
  have hn : 0 ≤ (((1 - δ) / 64) / growingSieveParameter d (Real.log D)) *
      inflatedAuxiliaryError d δ D (sieveParameter D z) upperAuxiliaryError := by positivity
  have hpM := hp.trans (le_mul_of_one_le_left hn hM)
  have hfinal := h.trans (_root_.add_le_add (_root_.add_le_add hpM le_rfl) le_rfl)
  have he : (((1 - δ) / 64) / growingSieveParameter d (Real.log D)) +
      (1 - (1 - δ) / (32 * growingSieveParameter d (Real.log D))) =
      1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D)) := by field_simp; ring
  calc
    _ ≤ _ := hfinal
    _ = _ := by rw [← he]; ring
theorem eventually_growingPrefix_before_cube (d : ℝ) (hd : 1 < d) :
    ∀ᶠ D : ℝ in atTop, growingPrefixCutoff d D < rosserCubeCutoff D ∧
      growingPrefixIndex d D + 1 ≤ rosserCubeCutoff D := by
  have hg := (tendsto_growingSieveParameter_atTop d (by linarith)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_growingPrefixCutoff_properties d hd,
    rosserCubeCutoff_tendsto.eventually_ge_atTop 2, hg.eventually_ge_atTop 3,
    sieveParameter_rosserCubeCutoff_tendsto.eventually (gt_mem_nhds (by norm_num : (3 : ℝ) < 4))]
      with D hc hm hσ ht
  rcases hc with ⟨hD, hL, hw, hidx, hlo, hhi, hlevel⟩
  dsimp only [Function.comp_def] at hσ
  have hlt : growingPrefixCutoff d D < rosserCubeCutoff D := by
    by_contra h
    have hle := le_of_not_gt h
    have hmR : (1 : ℝ) < rosserCubeCutoff D := by exact_mod_cast (show 1 < rosserCubeCutoff D by omega)
    have ha := sieveParameter_antitone hD hmR (show 1 < growingPrefixCutoff d D by linarith) hle
    rw [sieveParameter_growingPrefixCutoff d D hL] at ha
    linarith
  refine ⟨hlt, ?_⟩
  have h := (Nat.floor_lt (by linarith : 0 ≤ growingPrefixCutoff d D)).mpr hlt
  change growingPrefixIndex d D < rosserCubeCutoff D at h
  omega
theorem rosserRelativeDefect_cube_upper_step [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∀ᶠ D : ℝ in atTop, ∀ M : ℝ, 1 ≤ M →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∀ p ∈ Ioc (growingPrefixIndex d D) (rosserCubeCutoff D), p ∈ P →
        rosserRelativeDefect P p false (D / p) ≤ lowerContinuousError (sieveParameter (D / p) p) +
          M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError) →
      rosserRelativeDefect P (rosserCubeCutoff D + 1) true D ≤
        upperContinuousError (sieveParameter D (rosserCubeCutoff D)) +
        M * ((1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D))) *
          inflatedAuxiliaryError d δ D (sieveParameter D (rosserCubeCutoff D)) upperAuxiliaryError) := by
  filter_upwards [rosserRelativeDefect_unrounded_upper_step d δ hd hδ hδ1 hgap,
    eventually_growingPrefix_before_cube d (by linarith), eventually_gt_atTop (1 : ℝ),
    rosserCubeCutoff_tendsto.eventually_ge_atTop 2] with D hb hp hD hm
  intro M hM P hP hodd hchild
  exact hb M hM _ hp.1.le hp.2 (sieveParameter_rosserCubeCutoff_gt_three D hD hm).le P hP hodd hchild
end Chen.LinearSieve
end

-- RosserInitialErrorTransfer
section
open Filter Finset
open scoped Topology
namespace Chen.LinearSieve
theorem eventually_rosser_initial_error_transfer [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∀ᶠ D : ℝ in atTop, ∀ M : ℝ, 1 ≤ M → ∀ z : ℕ, 2 ≤ z →
      1 < sieveParameter D (z + 1) → sieveParameter D (z + 1) ≤ 3 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      rosserRelativeDefect P (rosserCubeCutoff D + 1) true D ≤
        upperContinuousError (sieveParameter D (rosserCubeCutoff D)) +
        M * ((1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D))) *
          inflatedAuxiliaryError d δ D (sieveParameter D (rosserCubeCutoff D)) upperAuxiliaryError) →
      rosserRelativeDefect P (z + 1) true D ≤ upperContinuousError (sieveParameter D (z + 1)) +
        M * inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) upperAuxiliaryError := by
  obtain ⟨K, hK, hratio⟩ := primeDensity_sieveProduct_dimension_one
  have hd0 : 0 < d := by linarith
  have hgap1 : δ + 1 / d < 1 := by
    have h := div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 3) hd0.le
    linarith
  have hε : 0 < (1 - δ) / 512 := by linarith
  have hg := (tendsto_growingSieveParameter_atTop d hd0).comp Real.tendsto_log_atTop
  filter_upwards [eventually_cube_initial_density_budget d δ K ((1 - δ) / 512) (by linarith) hgap1 hε,
    eventually_inflatedUpperError_initial_transfer d δ ((1 - δ) / 512) (by linarith) hε,
    eventually_growingPrefixCutoff_properties d (by linarith),
    rosserCubeCutoff_tendsto.eventually_ge_atTop 2, hg.eventually_ge_atTop 1,
    sieveParameter_rosserCubeCutoff_tendsto.eventually (gt_mem_nhds (by norm_num : (3 : ℝ) < 4))]
      with D hb hi hc hm hσ ht4
  rcases hc with ⟨hD, hL, hw, hidx, hlo, hhi, hlevel⟩
  dsimp only [Function.comp_def] at hσ
  let t := sieveParameter D (rosserCubeCutoff D)
  let σ := growingSieveParameter d (Real.log D)
  let r := K / Real.log (rosserCubeCutoff D)
  let x := (1 - δ) / (512 * σ)
  let ρ := 1 - (1 - δ) / (64 * σ)
  have ht : 3 < t := sieveParameter_rosserCubeCutoff_gt_three D hD hm
  have hmR : (1 : ℝ) < rosserCubeCutoff D := by exact_mod_cast (show 1 < rosserCubeCutoff D by omega)
  have hlogm := Real.log_pos hmR
  have hA : 0 < linearSieveInitialConstant := by linarith [linearSieveInitialConstant_ge_three]
  have hr : 0 ≤ r := div_nonneg hK.le hlogm.le
  have hx : 0 ≤ x := by dsimp [x, σ]; positivity
  have hρ : 0 ≤ ρ := by
    have h := (div_le_one (by dsimp [σ]; positivity : 0 < 64 * σ)).mpr
      (show 1 - δ ≤ 64 * σ by change 1 - δ ≤ 64 * growingSieveParameter d (Real.log D); linarith)
    dsimp [ρ]
    linarith
  have hbudget : (Real.log D) ^ δ * (r + (1 + r) * (t - 3) / linearSieveInitialConstant) ≤ x := by
    convert! hb.2 using 1
    dsimp [x, σ]
    ring
  have hrx : r ≤ x := by
    have hC : 0 ≤ r + (1 + r) * (t - 3) / linearSieveInitialConstant := by positivity
    have hrC : r ≤ r + (1 + r) * (t - 3) / linearSieveInitialConstant := le_add_of_nonneg_right (by positivity)
    exact hrC.trans ((le_mul_of_one_le_left hC (Real.one_le_rpow hL.le hδ)).trans hbudget)
  intro M hM z hz hs hs3 P hP hodd hroot
  let s := sieveParameter D (z + 1)
  let E := inflatedAuxiliaryError d δ D s upperAuxiliaryError
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hE : 0 ≤ E := inflatedAuxiliaryError_nonneg d δ D s upperAuxiliaryError hD hs0.le
    (upperAuxiliaryError_nonneg s hs)
  have hM0 : 0 ≤ M := by linarith
  have hzR : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hz1 : 1 < (z : ℝ) + 1 := by linarith
  have hmz : rosserCubeCutoff D ≤ z := by
    by_contra h
    have hzm : z + 1 ≤ rosserCubeCutoff D := by omega
    have ha := sieveParameter_antitone hD hz1 hmR (show (z : ℝ) + 1 ≤ rosserCubeCutoff D by exact_mod_cast hzm)
    change t ≤ s at ha
    linarith
  have hR := hratio (rosserCubeCutoff D) z hm hmz P hP hodd
  have hlogz := Real.log_le_log (by linarith : (0 : ℝ) < z) (show (z : ℝ) ≤ z + 1 by linarith)
  have hR' := hR.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogz hlogm.le)
    (show 0 ≤ 1 + r by linarith))
  have he : Real.log ((z : ℝ) + 1) / Real.log (rosserCubeCutoff D) = t / s := by
    dsimp [t, s, sieveParameter]
    have hlogD := (Real.log_pos hD).ne'
    field_simp
  rw [he] at hR'
  have hroot0 : 0 ≤ 1 + rosserRelativeDefect P (rosserCubeCutoff D + 1) true D := by
    have h := rosserRelativeDefect_nonneg P hP hodd (rosserCubeCutoff D + 1) true D
    linarith
  have hprod := mul_le_mul hR' (_root_.add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hroot) hroot0
    (mul_nonneg (show 0 ≤ 1 + r by linarith) (div_nonneg (by linarith : 0 ≤ t) hs0.le))
  have hstart : rosserRelativeDefect P (z + 1) true D ≤
      (1 + r) * (t / s) * (1 + upperContinuousError t +
        M * (ρ * inflatedAuxiliaryError d δ D t upperAuxiliaryError)) - 1 := by
    rw [rosserRelativeDefect_upper_transport_of_cube P hP hodd _ _ hmz D
      (rosserCubeCutoff_cube_bounds D (by linarith)).2]
    convert! sub_le_sub_right hprod 1 using 1
    ring
  have hweight := weighted_upperFunction_le_initial_add t ht.le
  change t * (1 + upperContinuousError t) ≤ linearSieveInitialConstant + (t - 3) at hweight
  have htransfer : t * inflatedAuxiliaryError d δ D t upperAuxiliaryError ≤ (1 + x) * (s * E) := by
    convert! hi.2 s t hs (by linarith) ht4.le using 1
    dsimp [x, σ]
    ring
  have hnum := _root_.add_le_add hweight (mul_le_mul_of_nonneg_left htransfer (mul_nonneg hM0 hρ))
  have hscaled := mul_le_mul_of_nonneg_left hnum (div_nonneg (show 0 ≤ 1 + r by linarith) hs0.le)
  have hmajor : rosserRelativeDefect P (z + 1) true D ≤
      (1 + r) / s * (linearSieveInitialConstant + (t - 3) + M * ρ * ((1 + x) * (s * E))) - 1 := by
    apply hstart.trans
    convert! sub_le_sub_right hscaled 1 using 1
    ring
  have hloss := (initial_density_loss_le_error d δ D s r (t - 3) hD hs hs3 hr (by linarith)).trans
    (mul_le_mul_of_nonneg_right hbudget hE)
  have hlossM := hloss.trans (le_mul_of_one_le_left (mul_nonneg hx hE) hM)
  have halgebra := initial_transfer_absorption (1 - δ) σ r (by linarith) (by linarith) hσ hr hrx
  have hexpand : rosserRelativeDefect P (z + 1) true D ≤ upperContinuousError s +
      (linearSieveInitialConstant * r + (1 + r) * (t - 3)) / s + M * (ρ * (1 + r) * (1 + x)) * E := by
    convert! hmajor using 1
    rw [upperContinuousError_initial s hs hs3]
    field_simp
    ring
  have hfinal := hexpand.trans (_root_.add_le_add (_root_.add_le_add le_rfl hlossM) le_rfl)
  calc
    _ ≤ upperContinuousError s + M * ((x + ρ * (1 + r) * (1 + x)) * E) := by
      convert! hfinal using 1
      ring
    _ ≤ upperContinuousError s + M * E := _root_.add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using mul_le_mul_of_nonneg_right halgebra hE) hM0)
theorem rosserRelativeDefect_initial_upper_step [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∀ᶠ D : ℝ in atTop, ∀ M : ℝ, 1 ≤ M → ∀ z : ℕ, 2 ≤ z →
      1 < sieveParameter D (z + 1) → sieveParameter D (z + 1) ≤ 3 →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∀ p ∈ Ioc (growingPrefixIndex d D) (rosserCubeCutoff D), p ∈ P →
        rosserRelativeDefect P p false (D / p) ≤ lowerContinuousError (sieveParameter (D / p) p) +
          M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError) →
      rosserRelativeDefect P (z + 1) true D ≤ upperContinuousError (sieveParameter D (z + 1)) +
        M * inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) upperAuxiliaryError := by
  filter_upwards [eventually_rosser_initial_error_transfer d δ hd hδ hδ1 hgap,
    rosserRelativeDefect_cube_upper_step d δ hd hδ hδ1 hgap] with D ht hc
  intro M hM z hz hs hs3 P hP hodd hchild
  exact ht M hM z hz hs hs3 P hP hodd (hc M hM P hP hodd hchild)
end Chen.LinearSieve
end

-- RosserInductionParameters
section
namespace Chen.LinearSieve
theorem strictAntiOn_sieveParameter {D : ℝ} (hD : 1 < D) :
    StrictAntiOn (sieveParameter D) (Set.Ioi 1) := by
  intro p hp z hz hpz
  exact div_lt_div_of_pos_left (Real.log_pos hD) (Real.log_pos hp)
    (Real.log_lt_log (by linarith [show 1 < p from hp]) hpz)
theorem child_level_gt_one {D p : ℝ} (hD : 1 < D) (hp : 1 < p)
    (hs : 1 < sieveParameter D p) : 1 < D / p := by
  have hlog := (lt_div_iff₀ (Real.log_pos hp)).mp hs
  have hlt : p < D := (Real.log_lt_log_iff (by linarith) (by linarith)).mp (by simpa using hlog)
  exact (lt_div_iff₀ (by linarith : 0 < p)).mpr (by simpa using hlt)
theorem rosserCubeCutoff_le_of_actual_parameter (D : ℝ) (hD : 1 < D)
    (hm : 2 ≤ rosserCubeCutoff D) (z : ℕ) (hz : 2 ≤ z)
    (hs : sieveParameter D (z + 1) ≤ 3) : rosserCubeCutoff D ≤ z := by
  have ht := sieveParameter_rosserCubeCutoff_gt_three D hD hm
  have hzR : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hmR : (1 : ℝ) < rosserCubeCutoff D := by exact_mod_cast (show 1 < rosserCubeCutoff D by omega)
  by_contra h
  have hzm : z + 1 ≤ rosserCubeCutoff D := by omega
  have ha := sieveParameter_antitone hD (show 1 < (z : ℝ) + 1 by linarith) hmR
    (show (z : ℝ) + 1 ≤ rosserCubeCutoff D by exact_mod_cast hzm)
  linarith
end Chen.LinearSieve
end

-- RosserFullErrorParentStep
section
open Filter Finset
namespace Chen.LinearSieve
theorem rosserPartialDefect_fullError_upper_parent_step [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∀ᶠ D : ℝ in atTop, ∀ R : ℕ, ∀ M : ℝ, 1 ≤ M → ∀ z : ℕ,
      growingPrefixCutoff d D ≤ z → 3 ≤ sieveParameter D (z + 1) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (¬(true = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2)) →
      (∀ p ∈ Ioc (growingPrefixIndex d D) z, p ∈ P →
        rosserPartialDefect P R p false (D / p) ≤
          lowerContinuousError (sieveParameter D p - 1) +
          M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError) →
      rosserPartialDefect P (R + 1) (z + 1) true D ≤
        upperContinuousError (sieveParameter D (z + 1)) +
        M * ((1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D))) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) upperAuxiliaryError) := by
  have hg := (tendsto_growingSieveParameter_atTop d (by linarith)).comp Real.tendsto_log_atTop
  filter_upwards [rosserPartialDefect_fullError_upper_step d δ hd hδ hδ1 hgap,
    rosserPartialPrefix_parent_inverse_small d δ ((1 - δ) / 64) (by linarith) (by linarith),
    eventually_inflatedAuxiliaryError_transport d δ (by linarith),
    eventually_growingPrefixCutoff_properties d (by linarith), hg.eventually_ge_atTop 1]
      with D hstep hpref htrans hc hσ1
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  dsimp only [Function.comp_def] at hσ1
  intro R M hM z hwz hs P hP hodd hactive hchild
  have hz : 1 < (z : ℝ) := by linarith
  have hst : sieveParameter D (z + 1) ≤ sieveParameter D z :=
    sieveParameter_antitone hD hz (show 1 < (z : ℝ) + 1 by linarith) (by linarith)
  have hsz : 3 ≤ sieveParameter D z := hs.trans hst
  have hmz : growingPrefixIndex d D ≤ z :=
    (Nat.floor_le_floor hwz).trans_eq (Nat.floor_natCast z)
  have h := hstep R M hM z hwz hsz P hP hodd hactive hchild
  have hp := (hpref P hP hodd R z hmz hs true).1
  have hsB := (sieveParameter_mem_Icc hD hw
    (show (z : ℝ) ∈ Set.Icc (growingPrefixCutoff d D) z from ⟨hwz, le_rfl⟩)).2
  rw [sieveParameter_growingPrefixCutoff d D hL] at hsB
  have ht := (htrans.2 _ _ hs hst hsB).1
  have hE := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D (z + 1))
    upperAuxiliaryError hD (by linarith) (upperAuxiliaryError_nonneg _ (by linarith))
  have hr : sieveParameter D (z + 1) / sieveParameter D z ≤ 1 :=
    (div_le_one (by linarith : 0 < sieveParameter D z)).mpr hst
  have hEt := ht.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hE)
  have hσ : 0 < growingSieveParameter d (Real.log D) := by linarith
  have hcoef : 0 ≤ 1 - (1 - δ) / (32 * growingSieveParameter d (Real.log D)) := by
    have hdiv : (1 - δ) / (32 * growingSieveParameter d (Real.log D)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEt hcoef) (by linarith : 0 ≤ M)
  have hmain := antitoneOn_upperContinuousError
    (show 1 < sieveParameter D (z + 1) by linarith)
    (show 1 < sieveParameter D z by linarith) hst
  have hsmall : 0 ≤ (((1 - δ) / 64) / growingSieveParameter d (Real.log D)) *
      inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) upperAuxiliaryError :=
    mul_nonneg (div_nonneg (by linarith) hσ.le) hE
  have hpM := hp.trans (le_mul_of_one_le_left hsmall hM)
  have hfinal := h.trans (_root_.add_le_add (_root_.add_le_add hpM hmain) he)
  have hcEq : (((1 - δ) / 64) / growingSieveParameter d (Real.log D)) +
      (1 - (1 - δ) / (32 * growingSieveParameter d (Real.log D))) =
      1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D)) := by
    field_simp
    ring
  calc
    _ ≤ _ := hfinal
    _ = _ := by rw [← hcEq]; ring
theorem rosserPartialDefect_fullError_lower_parent_step [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∀ᶠ D : ℝ in atTop, ∀ R : ℕ, ∀ M : ℝ, 1 ≤ M → ∀ z : ℕ,
      growingPrefixCutoff d D ≤ z → 2 < sieveParameter D (z + 1) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (¬(false = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2)) →
      (∀ p ∈ Ioc (growingPrefixIndex d D) z, p ∈ P →
        rosserPartialDefect P R p true (D / p) ≤
          upperContinuousError (sieveParameter D p - 1) +
          M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) upperAuxiliaryError) →
      rosserPartialDefect P (R + 1) (z + 1) false D ≤
        lowerContinuousError (sieveParameter D (z + 1)) +
        M * ((1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D))) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError) := by
  have hg := (tendsto_growingSieveParameter_atTop d (by linarith)).comp Real.tendsto_log_atTop
  filter_upwards [rosserPartialDefect_fullError_lower_step d δ hd hδ hδ1 hgap,
    rosserPartialPrefix_lower_parent_inverse_small d δ ((1 - δ) / 64) (by linarith) (by linarith),
    eventually_inflatedLowerAuxiliaryError_transport d δ (by linarith),
    eventually_growingPrefixCutoff_properties d (by linarith), hg.eventually_ge_atTop 1]
      with D hstep hpref htrans hc hσ1
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  dsimp only [Function.comp_def] at hσ1
  intro R M hM z hwz hs P hP hodd hactive hchild
  have hz : 1 < (z : ℝ) := by linarith
  have hst : sieveParameter D (z + 1) ≤ sieveParameter D z :=
    sieveParameter_antitone hD hz (show 1 < (z : ℝ) + 1 by linarith) (by linarith)
  have hsz : 2 < sieveParameter D z := hs.trans_le hst
  have hmz : growingPrefixIndex d D ≤ z :=
    (Nat.floor_le_floor hwz).trans_eq (Nat.floor_natCast z)
  have h := hstep R M hM z hwz hsz P hP hodd hactive hchild
  have hp := hpref P hP hodd R z hmz hs.le false
  have hsB := (sieveParameter_mem_Icc hD hw
    (show (z : ℝ) ∈ Set.Icc (growingPrefixCutoff d D) z from ⟨hwz, le_rfl⟩)).2
  rw [sieveParameter_growingPrefixCutoff d D hL] at hsB
  have ht := htrans.2 _ _ hs.le hst hsB
  have hE := inflatedAuxiliaryError_nonneg d δ D (sieveParameter D (z + 1))
    lowerAuxiliaryError hD (by linarith) (lowerAuxiliaryError_nonneg _ (by linarith))
  have hr : sieveParameter D (z + 1) / sieveParameter D z ≤ 1 :=
    (div_le_one (by linarith : 0 < sieveParameter D z)).mpr hst
  have hEt := ht.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr hE)
  have hσ : 0 < growingSieveParameter d (Real.log D) := by linarith
  have hcoef : 0 ≤ 1 - (1 - δ) / (32 * growingSieveParameter d (Real.log D)) := by
    have hdiv : (1 - δ) / (32 * growingSieveParameter d (Real.log D)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEt hcoef) (by linarith : 0 ≤ M)
  have hmain := antitoneOn_lowerContinuousError hs.le hsz.le hst
  have hsmall : 0 ≤ (((1 - δ) / 64) / growingSieveParameter d (Real.log D)) *
      inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError :=
    mul_nonneg (div_nonneg (by linarith) hσ.le) hE
  have hpM := hp.trans (le_mul_of_one_le_left hsmall hM)
  have hfinal := h.trans (_root_.add_le_add (_root_.add_le_add hpM hmain) he)
  have hcEq : (((1 - δ) / 64) / growingSieveParameter d (Real.log D)) +
      (1 - (1 - δ) / (32 * growingSieveParameter d (Real.log D))) =
      1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D)) := by
    field_simp
    ring
  calc
    _ ≤ _ := hfinal
    _ = _ := by rw [← hcEq]; ring
end Chen.LinearSieve
end

-- RosserStoppedError
section
namespace Chen.LinearSieve
theorem sieveParameter_le_two_of_stop {D z : ℝ} (hD : 1 < D) (hz : 1 < z)
    (hstop : D ≤ z ^ 2) : sieveParameter D z ≤ 2 := by
  apply (div_le_iff₀ (Real.log_pos hz)).mpr
  have h := Real.log_le_log (by linarith : 0 < D) hstop
  simpa only [Real.log_pow, Nat.cast_ofNat] using h
end Chen.LinearSieve
end

-- RosserFullDefectStep
section
open Filter Finset
namespace Chen.LinearSieve
theorem rosserRelativeDefect_fullError_upper_step [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∀ᶠ D : ℝ in atTop, ∀ M : ℝ, 1 ≤ M → ∀ z : ℕ,
      growingPrefixCutoff d D ≤ z → 3 ≤ sieveParameter D (z + 1) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∀ p ∈ Ioc (growingPrefixIndex d D) z, p ∈ P →
        rosserRelativeDefect P p false (D / p) ≤
          lowerContinuousError (sieveParameter (D / p) p) +
          M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError) →
      rosserRelativeDefect P (z + 1) true D ≤
        upperContinuousError (sieveParameter D (z + 1)) +
        M * ((1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D))) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) upperAuxiliaryError) := by
  filter_upwards [rosserPartialDefect_fullError_upper_parent_step d δ hd hδ hδ1 hgap,
    eventually_growingPrefixCutoff_properties d (by linarith)] with D hb hc
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  intro M hM z hwz hs P hP hodd hchild
  have hactive : ¬(true = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2) := by
    simp
  have h := hb (z + 1) M hM z hwz hs P hP hodd hactive (by
    intro p hp hpP
    have hpz : p ≤ z := (mem_Ioc.mp hp).2
    rw [rosserPartialDefect_eq_defect P (z + 1) p false (D / p) (by omega)]
    have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hodd p hpP; omega)
    simpa only [sieveParameter_div_self D p (by linarith : 0 < D) hpR] using hchild p hp hpP)
  rwa [rosserPartialDefect_eq_defect P (z + 1 + 1) (z + 1) true D (by omega)] at h
theorem rosserRelativeDefect_fullError_lower_step [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∀ᶠ D : ℝ in atTop, ∀ M : ℝ, 1 ≤ M → ∀ z : ℕ,
      growingPrefixCutoff d D ≤ z → 2 < sieveParameter D (z + 1) →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      (∀ p ∈ Ioc (growingPrefixIndex d D) z, p ∈ P →
        rosserRelativeDefect P p true (D / p) ≤
          upperContinuousError (sieveParameter (D / p) p) +
          M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) upperAuxiliaryError) →
      rosserRelativeDefect P (z + 1) false D ≤
        lowerContinuousError (sieveParameter D (z + 1)) +
        M * ((1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D))) *
          inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError) := by
  filter_upwards [rosserPartialDefect_fullError_lower_parent_step d δ hd hδ hδ1 hgap,
    eventually_growingPrefixCutoff_properties d (by linarith)] with D hb hc
  rcases hc with ⟨hD, hL, hw, hm, hlo, hhi, hlevel⟩
  intro M hM z hwz hs P hP hodd hchild
  have hactive : ¬(false = false ∧ D ≤ ((z + 1 : ℕ) : ℝ) ^ 2) := by
    rintro ⟨_, hstop⟩
    have hz : 1 < ((z + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h := sieveParameter_le_two_of_stop hD hz hstop
    simp only [Nat.cast_add, Nat.cast_one] at h
    linarith
  have h := hb (z + 1) M hM z hwz hs P hP hodd hactive (by
    intro p hp hpP
    have hpz : p ≤ z := (mem_Ioc.mp hp).2
    rw [rosserPartialDefect_eq_defect P (z + 1) p true (D / p) (by omega)]
    have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hodd p hpP; omega)
    simpa only [sieveParameter_div_self D p (by linarith : 0 < D) hpR] using hchild p hp hpP)
  rwa [rosserPartialDefect_eq_defect P (z + 1 + 1) (z + 1) false D (by omega)] at h
end Chen.LinearSieve
end

-- RosserBoundedLevel
section
open Finset
namespace Chen.LinearSieve
theorem rosserRelativeDefect_dimension_one_bound [Fact PrimeEstimates] :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℕ, 2 ≤ z → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) → ∀ upper : Bool, ∀ D : ℝ,
      rosserRelativeDefect P (z + 1) upper D ≤
        ((1 + K / Real.log 2) * (Real.log z / Real.log 2)) ^ 2 := by
  obtain ⟨K, hK, hb⟩ := primeDensityMass_dimension_one
  refine ⟨K, hK, ?_⟩
  intro z hz P hP hodd upper D
  obtain ⟨_, hexp, hinv⟩ := hb z hz P hP hodd
  have hdef := (rosserDefect_partial_bounds P hP hodd 0 (z + 1) upper D).2
  simp only [range_zero, sum_empty, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul] at hdef
  have hV := primeDensity_sieveProduct_pos P hP hodd (z + 1)
  unfold rosserRelativeDefect
  rw [div_eq_mul_inv, pow_two]
  exact (mul_le_mul_of_nonneg_right hdef (inv_nonneg.mpr hV.le)).trans
    (mul_le_mul hexp hinv (inv_nonneg.mpr hV.le) ((Real.exp_pos _).le.trans hexp))
theorem inflatedAuxiliaryError_bounded_level_lower (d δ D B s c : ℝ) (H : ℝ → ℝ)
    (hδ : 0 ≤ δ) (hD : 1 < D) (hDB : D ≤ B) (hs : 1 ≤ s)
    (hc : 0 ≤ c) (hcH : c ≤ H s) :
    (Real.log B) ^ (-δ) * c ≤ inflatedAuxiliaryError d δ D s H := by
  have hH := hc.trans hcH
  have hp := Real.rpow_le_rpow_of_nonpos (Real.log_pos hD)
    (Real.log_le_log (by linarith : 0 < D) hDB) (by linarith : -δ ≤ 0)
  have hcs : c ≤ s * H s := hcH.trans (le_mul_of_one_le_left hH hs)
  have h := mul_le_mul hp hcs hc (Real.rpow_nonneg (Real.log_pos hD).le (-δ))
  apply h.trans
  simpa only [auxiliaryErrorScale, mul_assoc] using
    auxiliaryErrorScale_le_inflated d δ D s H hD (by linarith) hH
theorem sieveParameter_bounded_level {D B : ℝ} {z : ℕ}
    (hD : 1 < D) (hDB : D ≤ B) (hz : 2 ≤ z) :
    sieveParameter D z ≤ Real.log B / Real.log 2 := by
  unfold sieveParameter
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hlogz := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hzR
  have hlogD := Real.log_le_log (by linarith : 0 < D) hDB
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  calc
    Real.log D / Real.log z ≤ Real.log D / Real.log 2 :=
      div_le_div_of_nonneg_left (Real.log_pos hD).le hlog2 hlogz
    _ ≤ Real.log B / Real.log 2 := div_le_div_of_nonneg_right hlogD hlog2.le
theorem rosserRelativeDefect_bounded_level [Fact PrimeEstimates] (d δ B : ℝ) (hδ : 0 ≤ δ) (hB : 1 < B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ D : ℝ, 1 < D → D ≤ B → ∀ z : ℕ, 2 ≤ z →
      1 < sieveParameter D (z + 1) → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) → ∀ upper : Bool,
      (rosserRelativeDefect P (z + 1) upper D ≤
        M * inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) upperAuxiliaryError) ∧
      (rosserRelativeDefect P (z + 1) upper D ≤
        M * inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError) := by
  obtain ⟨K, hK, hb⟩ := rosserRelativeDefect_dimension_one_bound
  let T := max 3 (Real.log B / Real.log 2)
  let c := min (upperAuxiliaryError T) (lowerAuxiliaryError T)
  let q := (Real.log B) ^ (-δ) * c
  let A := (1 + K / Real.log 2) * (Real.log B / Real.log 2)
  let M := max 1 (A ^ 2 / q)
  have hT : 3 ≤ T := le_max_left _ _
  have hc : 0 < c := lt_min (upperAuxiliaryError_pos T (by linarith))
    (lowerAuxiliaryError_pos T (by linarith))
  have hq : 0 < q := mul_pos (Real.rpow_pos_of_pos (Real.log_pos hB) _) hc
  have hM : 1 ≤ M := le_max_left _ _
  have hMq : A ^ 2 ≤ M * q := (div_le_iff₀ hq).mp (le_max_right _ _)
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hcoef : 0 ≤ 1 + K / Real.log 2 := by positivity
  refine ⟨M, hM, ?_⟩
  intro D hD hDB z hz hs P hP hodd upper
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hlogz1 : 0 < Real.log ((z : ℝ) + 1) := Real.log_pos (by linarith)
  have hzD : (z : ℝ) + 1 < D := by
    apply (Real.log_lt_log_iff (by linarith) (by linarith)).mp
    have h := (lt_div_iff₀ hlogz1).mp hs
    simpa only [one_mul] using h
  have hzB : (z : ℝ) ≤ B := by linarith
  have hlogzB := Real.log_le_log (by linarith : (0 : ℝ) < z) hzB
  have ha : (1 + K / Real.log 2) * (Real.log z / Real.log 2) ≤ A :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogzB hlog2.le) hcoef
  have ha0 : 0 ≤ (1 + K / Real.log 2) * (Real.log z / Real.log 2) := by
    have := (Real.log_pos (by linarith : (1 : ℝ) < z)).le
    positivity
  have hdef := (hb z hz P hP hodd upper D).trans (pow_le_pow_left₀ ha0 ha 2)
  have hsT : sieveParameter D (z + 1) ≤ T := by
    have h := sieveParameter_bounded_level hD hDB (show 2 ≤ z + 1 by omega)
    simp only [Nat.cast_add, Nat.cast_one] at h
    exact h.trans (le_max_right _ _)
  have hcu : c ≤ upperAuxiliaryError (sieveParameter D (z + 1)) :=
    (min_le_left _ _).trans (antitoneOn_upperAuxiliaryError hs (show 1 < T by linarith) hsT)
  have hcl : c ≤ lowerAuxiliaryError (sieveParameter D (z + 1)) :=
    (min_le_right _ _).trans (antitoneOn_lowerAuxiliaryError (show 0 < sieveParameter D (z + 1) by linarith)
      (show 0 < T by linarith) hsT)
  have hu := inflatedAuxiliaryError_bounded_level_lower d δ D B _ c upperAuxiliaryError hδ hD hDB hs.le hc.le hcu
  have hl := inflatedAuxiliaryError_bounded_level_lower d δ D B _ c lowerAuxiliaryError hδ hD hDB hs.le hc.le hcl
  exact ⟨hdef.trans (hMq.trans (mul_le_mul_of_nonneg_left hu (by linarith))),
    hdef.trans (hMq.trans (mul_le_mul_of_nonneg_left hl (by linarith)))⟩
end Chen.LinearSieve
end

-- RosserUniformError
section
open Filter Finset
namespace Chen.LinearSieve
theorem rosserRelativeDefect_uniform_error [Fact PrimeEstimates] (d δ : ℝ) (hd : 3 < d)
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hgap : 3 / d < 1 - δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      ∀ z : ℕ, 2 ≤ z → ∀ D : ℝ, 1 < D →
      (1 < sieveParameter D (z + 1) →
        rosserRelativeDefect P (z + 1) true D ≤ upperContinuousError (sieveParameter D (z + 1)) +
          M * inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) upperAuxiliaryError) ∧
      (2 < sieveParameter D (z + 1) →
        rosserRelativeDefect P (z + 1) false D ≤ lowerContinuousError (sieveParameter D (z + 1)) +
          M * inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) lowerAuxiliaryError) := by
  have hevent := (rosserRelativeDefect_fullError_upper_step d δ hd hδ hδ1 hgap).and
    ((rosserRelativeDefect_fullError_lower_step d δ hd hδ hδ1 hgap).and
    ((rosserRelativeDefect_initial_upper_step d δ hd hδ hδ1 hgap).and
    ((rosserRelativeDefect_growing_parameter d δ (by linarith)).and
    ((eventually_growingPrefixCutoff_properties d (by linarith)).and
      (rosserCubeCutoff_tendsto.eventually_ge_atTop 2)))))
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hevent
  let B := max B₀ 2
  have hB : 1 < B := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨M, hM, hbase⟩ := rosserRelativeDefect_bounded_level d δ B hδ hB
  have hM0 : 0 ≤ M := by linarith
  refine ⟨M, hM, ?_⟩
  intro P hP hodd z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hz D hD
    by_cases hDB : D ≤ B
    · constructor
      · intro hs
        exact (hbase D hD hDB z hz hs P hP hodd true).1.trans
          (le_add_of_nonneg_left (upperContinuousError_bounds _ hs).1)
      · intro hs
        exact (hbase D hD hDB z hz (by linarith) P hP hodd false).2.trans
          (le_add_of_nonneg_left (lowerContinuousError_bounds _ hs.le).1)
    · have hDB₀ : B₀ ≤ D := (le_max_left _ _).trans (le_of_not_ge hDB)
      rcases hB₀ D hDB₀ with ⟨hupper, hlower, hinitial, hlarge, hcut, hcube⟩
      rcases hcut with ⟨_, hL, hw, hm, hσlo, hσhi, hlevel⟩
      have hzR : (1 : ℝ) < z := by exact_mod_cast (show 1 < z by omega)
      have hz1 : 1 < (z : ℝ) + 1 := by linarith
      have hs0 := sieveParameter_pos hD hz1
      have hσ := growingSieveParameter_pos d (Real.log D) hL
      have hcoef : 1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D)) ≤ 1 := by
        have h := div_nonneg (show 0 ≤ 1 - δ by linarith) (show 0 ≤ 64 * growingSieveParameter d (Real.log D) by positivity)
        linarith
      have relax (H : ℝ → ℝ) (hH : 0 ≤ H (sieveParameter D (z + 1))) :
          M * ((1 - (1 - δ) / (64 * growingSieveParameter d (Real.log D))) *
            inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) H) ≤
          M * inflatedAuxiliaryError d δ D (sieveParameter D (z + 1)) H := by
        apply mul_le_mul_of_nonneg_left _ hM0
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef
          (inflatedAuxiliaryError_nonneg d δ D _ H hD hs0.le hH)
      by_cases hzm : z ≤ growingPrefixIndex d D
      · have hst : sieveParameter D (growingPrefixIndex d D + 1) ≤ sieveParameter D (z + 1) :=
          sieveParameter_antitone hD hz1
            (show 1 < (growingPrefixIndex d D : ℝ) + 1 by exact_mod_cast (show 1 < growingPrefixIndex d D + 1 by omega))
            (show (z : ℝ) + 1 ≤ (growingPrefixIndex d D : ℝ) + 1 by exact_mod_cast Nat.add_le_add_right hzm 1)
        have he : Real.exp (-sieveParameter D (z + 1)) ≤ M :=
          (Real.exp_le_one_iff.mpr (by linarith)).trans hM
        have hb := hlarge z hz (hσlo.trans hst) P hP hodd
        constructor
        · intro hs
          exact ((hb true).1.trans (mul_le_mul_of_nonneg_right he
            (inflatedAuxiliaryError_nonneg d δ D _ upperAuxiliaryError hD hs0.le
              (upperAuxiliaryError_nonneg _ hs)))).trans
            (le_add_of_nonneg_left (upperContinuousError_bounds _ hs).1)
        · intro hs
          exact ((hb false).2.trans (mul_le_mul_of_nonneg_right he
            (inflatedAuxiliaryError_nonneg d δ D _ lowerAuxiliaryError hD hs0.le
              (lowerAuxiliaryError_nonneg _ hs0)))).trans
            (le_add_of_nonneg_left (lowerContinuousError_bounds _ hs.le).1)
      · have hwz : growingPrefixCutoff d D ≤ z := by
          have hf := Nat.lt_floor_add_one (growingPrefixCutoff d D)
          have hmz : growingPrefixIndex d D + 1 ≤ z := by omega
          exact hf.le.trans (show ((⌊growingPrefixCutoff d D⌋₊ : ℕ) : ℝ) + 1 ≤ z by exact_mod_cast hmz)
        have child (p : ℕ) (hpP : p ∈ P) (hpz : p ≤ z) (hDp : 1 < D / p) :=
          ih (p - 1) (show p - 1 < z by have := hodd p hpP; omega)
            (show 2 ≤ p - 1 by have := hodd p hpP; omega) (D / p) hDp
        have child' (p : ℕ) (hpP : p ∈ P) (hpz : p ≤ z) (hDp : 1 < D / p) :
            (1 < sieveParameter (D / p) p → rosserRelativeDefect P p true (D / p) ≤
              upperContinuousError (sieveParameter (D / p) p) +
                M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) upperAuxiliaryError) ∧
            (2 < sieveParameter (D / p) p → rosserRelativeDefect P p false (D / p) ≤
              lowerContinuousError (sieveParameter (D / p) p) +
                M * inflatedAuxiliaryError d δ (D / p) (sieveParameter (D / p) p) lowerAuxiliaryError) := by
          have hp1 : 1 ≤ p := by have := hodd p hpP; omega
          simpa only [Nat.sub_add_cancel hp1, Nat.cast_sub hp1, Nat.cast_one, sub_add_cancel] using child p hpP hpz hDp
        constructor
        · intro hs
          by_cases hs3 : 3 ≤ sieveParameter D (z + 1)
          · have hb := hupper M hM z hwz hs3 P hP hodd (by
              intro p hp hpP
              have hpz := (mem_Ioc.mp hp).2
              have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hodd p hpP; omega)
              have hst := strictAntiOn_sieveParameter hD hpR hz1 (show (p : ℝ) < (z : ℝ) + 1 by exact_mod_cast (show p < z + 1 by omega))
              have hDp := child_level_gt_one hD hpR (by linarith)
              apply (child' p hpP hpz hDp).2
              rw [sieveParameter_div_self D p (by linarith) hpR]
              linarith)
            exact hb.trans (_root_.add_le_add le_rfl (relax upperAuxiliaryError (upperAuxiliaryError_nonneg _ hs)))
          · have hs3' := le_of_not_ge hs3
            have hmz := rosserCubeCutoff_le_of_actual_parameter D hD hcube z hz hs3'
            have ht := sieveParameter_rosserCubeCutoff_gt_three D hD hcube
            exact hinitial M hM z hz hs hs3' P hP hodd (by
              intro p hp hpP
              have hpm := (mem_Ioc.mp hp).2
              have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hodd p hpP; omega)
              have hmR : (1 : ℝ) < rosserCubeCutoff D := by exact_mod_cast (show 1 < rosserCubeCutoff D by omega)
              have hst := sieveParameter_antitone hD hpR hmR (show (p : ℝ) ≤ rosserCubeCutoff D by exact_mod_cast hpm)
              have hDp := child_level_gt_one hD hpR (by linarith)
              apply (child' p hpP (hpm.trans hmz) hDp).2
              rw [sieveParameter_div_self D p (by linarith) hpR]
              linarith)
        · intro hs
          have hb := hlower M hM z hwz hs P hP hodd (by
            intro p hp hpP
            have hpz := (mem_Ioc.mp hp).2
            have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by have := hodd p hpP; omega)
            have hst := strictAntiOn_sieveParameter hD hpR hz1 (show (p : ℝ) < (z : ℝ) + 1 by exact_mod_cast (show p < z + 1 by omega))
            have hDp := child_level_gt_one hD hpR (by linarith)
            apply (child' p hpP hpz hDp).1
            rw [sieveParameter_div_self D p (by linarith) hpR]
            linarith)
          exact hb.trans (_root_.add_le_add le_rfl (relax lowerAuxiliaryError (lowerAuxiliaryError_nonneg _ hs0)))
end Chen.LinearSieve
end

-- RosserAsymptoticError
section
open Filter Set
open scoped Topology
namespace Chen.LinearSieve
theorem eventually_inflatedError_compact_small (d δ a b ε : ℝ) (H : ℝ → ℝ)
    (hd : 0 ≤ d) (hδ : 0 < δ) (ha : 1 < a) (hab : a ≤ b) (hε : 0 < ε)
    (hH : 0 ≤ H a) (hanti : AntitoneOn H (Ioi 1)) :
    ∀ᶠ D : ℝ in atTop, ∀ s : ℝ, a ≤ s → s ≤ b → inflatedAuxiliaryError d δ D s H ≤ ε := by
  filter_upwards [(tendsto_inflatedAuxiliaryError_zero d δ b (fun _ => H a) hδ).eventually (gt_mem_nhds hε),
    eventually_gt_atTop (1 : ℝ)] with D hεD hD
  intro s has hsb
  have hs : 1 < s := ha.trans_le has
  have hsbH : s * H s ≤ b * H a :=
    (mul_le_mul_of_nonneg_left (hanti ha hs has) (by linarith : 0 ≤ s)).trans
      (mul_le_mul_of_nonneg_right hsb hH)
  have hi := monotoneOn_auxiliaryInflation d D hd hD
    (show 0 ≤ s by linarith) (show 0 ≤ b by linarith) hsb
  have hpow := Real.rpow_nonneg (Real.log_pos hD).le (-δ)
  have hfirst := mul_le_mul_of_nonneg_left hsbH
    (mul_nonneg (auxiliaryInflation_pos d D s hD (by linarith)).le hpow)
  have hsecond := mul_le_mul_of_nonneg_right hi
    (mul_nonneg hpow (mul_nonneg (show 0 ≤ b by linarith) hH))
  have he : inflatedAuxiliaryError d δ D s H ≤ inflatedAuxiliaryError d δ D b (fun _ => H a) := by
    unfold inflatedAuxiliaryError auxiliaryErrorScale
    calc
      _ ≤ auxiliaryInflation d D s * ((Real.log D) ^ (-δ) * (b * H a)) := by
        convert! hfirst using 1 <;> ring
      _ ≤ _ := by convert! hsecond using 1; ring
  exact he.trans hεD.le
theorem eventually_rosser_lower_error_compact [Fact PrimeEstimates] (a b ε : ℝ) (ha : 2 < a)
    (hab : a ≤ b) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ z : ℕ, 2 ≤ z → a ≤ sieveParameter D (z + 1) →
      sieveParameter D (z + 1) ≤ b → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      rosserRelativeDefect P (z + 1) false D ≤ lowerContinuousError (sieveParameter D (z + 1)) + ε := by
  obtain ⟨M, hM, hb⟩ := rosserRelativeDefect_uniform_error 8 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hM0 : 0 < M := by linarith
  have hanti : AntitoneOn lowerAuxiliaryError (Ioi 1) := antitoneOn_lowerAuxiliaryError.mono (by
    intro s hs; change 0 < s; linarith [show 1 < s from hs])
  filter_upwards [eventually_inflatedError_compact_small 8 (1 / 2) a b (ε / M) lowerAuxiliaryError
    (by norm_num) (by norm_num) (by linarith) hab (div_pos hε hM0) (lowerAuxiliaryError_nonneg a (by linarith)) hanti,
    eventually_gt_atTop (1 : ℝ)] with D he hD
  intro z hz has hsb P hP hodd
  have h := (hb P hP hodd z hz D hD).2 (ha.trans_le has)
  have hm := mul_le_mul_of_nonneg_left (he _ has hsb) hM0.le
  rw [mul_div_cancel₀ _ hM0.ne'] at hm
  exact h.trans (_root_.add_le_add le_rfl hm)
theorem eventually_rosser_lower_polynomial_compact [Fact PrimeEstimates] (a b ε : ℝ) (ha : 2 < a)
    (hab : a ≤ b) (hε : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ z : ℕ, 2 ≤ z → a ≤ sieveParameter D (z + 1) →
      sieveParameter D (z + 1) ≤ b → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
      sieveProduct P primeDensity (z + 1) * (lowerLinearSieveFunction (sieveParameter D (z + 1)) - ε) ≤
        rosserEval P primeDensity (z + 1) false D := by
  filter_upwards [eventually_rosser_lower_error_compact a b ε ha hab hε] with D hb
  intro z hz has hsb P hP hodd
  rw [(rosserEval_eq_product_mul_relativeDefect P hP hodd (z + 1) D).1]
  apply mul_le_mul_of_nonneg_left _ (primeDensity_sieveProduct_pos P hP hodd _).le
  have h := hb z hz has hsb P hP hodd
  unfold lowerLinearSieveFunction
  linarith
end Chen.LinearSieve
end
section
namespace A006512R3H1
open Finset Real Filter
noncomputable def primes (z : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (z^5 / 2 - 2) (z^5 - 2)).filter fun p : ℕ =>
    p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, z < q
def starts (z : ℕ) : Finset ℕ :=
  (Ioc (z^5 / 2) (z^5)).filter fun n =>
    3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
private theorem mem_primes {z p : ℕ} : p ∈ primes z ↔
    (z^5 / 2 - 2 < p ∧ p ≤ z^5 - 2) ∧ p.Prime ∧ ∀ q ∈ (p+2).primeFactors, z < q := by
  classical
  simp only [primes, Finset.mem_filter, Finset.mem_Ioc]
private theorem mem_starts {z n : ℕ} : n ∈ starts z ↔
    (z^5 / 2 < n ∧ n ≤ z^5) ∧ 3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q := by
  simp only [starts, Finset.mem_filter, Finset.mem_Ioc]
theorem shifted_card_eq (z : ℕ) : (primes z).card = (starts z).card := by
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn (· + 2)
    · intro p hp
      rcases mem_primes.mp hp with ⟨⟨hlo, hhi⟩, hprime, hrough⟩
      have hp2 := hprime.two_le
      change p+2 ∈ starts z
      exact mem_starts.mpr ⟨⟨by omega, by omega⟩,
        by omega, by simpa using hprime, hrough⟩
    · intro p _ q _ he
      exact Nat.add_right_cancel he
  · apply Finset.card_le_card_of_injOn (· - 2)
    · intro n hn
      rcases mem_starts.mp hn with ⟨⟨hlo,hhi⟩, hn3, hp, hrough⟩
      change n-2 ∈ primes z
      refine mem_primes.mpr ⟨⟨?_, by omega⟩, hp, ?_⟩
      · omega
      · simpa [Nat.sub_add_cancel (by omega : 2 ≤ n)] using hrough
    · intro m hm n hn he
      have hm3 := (mem_starts.mp hm).2.1
      have hn3 := (mem_starts.mp hn).2.1
      change m - 2 = n - 2 at he
      omega
end A006512R3H1
end
section
open Finset
namespace A006512R3H1
def shiftedDivisorCount (u v d : ℕ) : ℕ :=
  ((Ioc u v).filter (fun p : ℕ => p.Prime ∧ d ∣ p+2)).card
noncomputable def shiftedRemainder (u v d : ℕ) : ℝ :=
  shiftedDivisorCount u v d - ((v.primeCounting : ℝ) - (u.primeCounting : ℝ)) / d.totient
noncomputable def oddModuli (u : ℕ) (θ : ℝ) : Finset ℕ :=
  (Icc 1 ⌊(u : ℝ)^θ⌋₊).filter (fun d => Odd d)
end A006512R3H1
end
section
open Filter Real
namespace A006512R3H1
noncomputable def rosserLevel (z : ℕ) : ℝ := ((z+1 : ℕ) : ℝ) ^ (17/8 : ℝ)
noncomputable def windowLevel (z : ℕ) : ℕ := ⌊((z^5/2 - 2 : ℕ) : ℝ) ^ (9/20 : ℝ)⌋₊
theorem rosserLevel_tendsto : Tendsto rosserLevel atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (17/8 : ℝ))).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
theorem log_rosserLevel (z : ℕ) (hz : 1 ≤ z) :
    log (rosserLevel z) / log ((z+1 : ℕ) : ℝ) = (17/8 : ℝ) := by
  rw [rosserLevel, Real.log_rpow (by positivity)]
  have hh : 0 < log ((z+1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < z+1 by omega))
  exact mul_div_cancel_right₀ _ hh.ne'
theorem rosserLevel_le_windowLevel : ∀ᶠ z : ℕ in atTop, rosserLevel z ≤ windowLevel z := by
  have hlarge := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 40
  filter_upwards [hlarge, eventually_ge_atTop (3:ℕ)] with z hbig hz
  change 40 ≤ (z:ℝ)^(1/8:ℝ) at hbig
  let u := z^5/2-2
  have h1 : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
  have h0 : (0:ℝ) < z := by linarith
  have hn : z^5 ≤ 4*u := by
    have h := Nat.pow_le_pow_left hz 5
    dsimp [u]
    omega
  have hl : (z:ℝ)^(9/4:ℝ) ≤ 4*(u:ℝ)^(9/20:ℝ) := by
    calc
      _ = ((z:ℝ)^5)^(9/20:ℝ) := by
        rw [← Real.rpow_natCast (x := (z:ℝ)) (n := 5), ← Real.rpow_mul h0.le]
        norm_num
      _ ≤ (4*(u:ℝ))^(9/20:ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
      _ = (4:ℝ)^(9/20:ℝ) * (u:ℝ)^(9/20:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (9/20:ℝ) ≤ 1)
  have hu : rosserLevel z ≤ 8*(z:ℝ)^(17/8:ℝ) := by
    unfold rosserLevel
    calc
      _ ≤ (2*(z:ℝ))^(17/8:ℝ) := by
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        push_cast
        linarith
      _ = (2:ℝ)^(17/8:ℝ) * (z:ℝ)^(17/8:ℝ) := Real.mul_rpow (by norm_num) h0.le
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (17/8:ℝ) ≤ 3)
        norm_num at h
        exact h
  have hp : (z:ℝ)^(9/4:ℝ) = (z:ℝ)^(17/8:ℝ) * (z:ℝ)^(1/8:ℝ) := by
    rw [← Real.rpow_add h0]
    norm_num
  have hpos : 1 ≤ (z:ℝ)^(17/8:ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hfloor := Nat.lt_floor_add_one ((u:ℝ)^(9/20:ℝ))
  change rosserLevel z ≤ (⌊(u:ℝ)^(9/20:ℝ)⌋₊ : ℝ)
  rw [hp] at hl
  nlinarith [mul_le_mul_of_nonneg_left hbig (show 0 ≤ (z:ℝ)^(17/8:ℝ) by positivity)]
end A006512R3H1
end
section
open Finset Real
namespace A006512R3H1
def oddPrimesThrough (z : ℕ) : Finset ℕ := z.primesLE.filter (2 < ·)
private theorem mem_oddPrimesThrough {p z : ℕ} :
    p ∈ oddPrimesThrough z ↔ (p ≤ z ∧ p.Prime) ∧ 2 < p := by
  simp only [oddPrimesThrough, mem_filter, Nat.mem_primesLE]
def oddPrimorial (z : ℕ) : ℕ := ∏ q ∈ oddPrimesThrough z, q
private theorem prime_mem_of_dvd_primorial {q z : ℕ} (hq : q.Prime)
    (hd : q ∣ oddPrimorial z) : q ∈ oddPrimesThrough z := by
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq (mem_oddPrimesThrough.mp hp).1.2).mp hqp]
theorem odd_of_dvd_oddPrimorial {d z : ℕ} (hd : d ∣ oddPrimorial z) : Odd d := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro he
  have := (mem_oddPrimesThrough.mp (prime_mem_of_dvd_primorial Nat.prime_two (he.trans hd))).2
  omega
theorem coprime_oddPrimorial_iff {n z : ℕ} (hn : Odd n) :
    (oddPrimorial z).Coprime n ↔ ∀ q ∈ n.primeFactors, z < q := by
  unfold oddPrimorial
  rw [Nat.coprime_prod_left_iff]
  constructor
  · intro h q hq
    obtain ⟨hqprime, hd, _⟩ := Nat.mem_primeFactors.mp hq
    have hne : q ≠ 2 := by
      rintro rfl
      exact (Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr hn)) hd
    by_contra! hsmall
    have hlt : 2 < q := lt_of_le_of_ne hqprime.two_le hne.symm
    exact (hqprime.coprime_iff_not_dvd.mp (h q (mem_oddPrimesThrough.mpr ⟨⟨hsmall,hqprime⟩,hlt⟩))) hd
  · intro h q hq
    have hm := mem_oddPrimesThrough.mp hq
    apply hm.1.2.coprime_iff_not_dvd.mpr
    intro hd
    have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    exact (not_lt_of_ge hm.1.1) (h q (Nat.mem_primeFactors.mpr ⟨hm.1.2,hd,hn0⟩))
noncomputable def reducedDensity : ArithmeticFunction ℝ :=
  ⟨fun d => ((d.totient : ℝ))⁻¹, by simp⟩
def windowPrimeSet (u v : ℕ) := (Ioc u v).filter Nat.Prime
noncomputable def windowSieve (u v z : ℕ) : BoundingSieve where
  support := (windowPrimeSet u v).image (fun p => p+2)
  prodPrimes := oddPrimorial z
  prodPrimes_squarefree := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (mem_oddPrimesThrough.mp hp).1.2.squarefree)
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (mem_oddPrimesThrough.mp hp).1.2
      (mem_oddPrimesThrough.mp hq).1.2).mpr hpq
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (v.primeCounting : ℝ) - (u.primeCounting : ℝ)
  nu := reducedDensity
  nu_mult := by
    constructor
    · simp [reducedDensity]
    · intro m n hmn
      simp [reducedDensity, Nat.totient_mul hmn, mul_comm]
  nu_pos_of_prime := by
    intro p hp _
    change 0 < ((p.totient : ℝ))⁻¹
    exact inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr hp.pos)
  nu_lt_one_of_prime := by
    intro p hp hd
    have hgt := (mem_oddPrimesThrough.mp (prime_mem_of_dvd_primorial hp hd)).2
    change ((p.totient : ℝ))⁻¹ < 1
    rw [Nat.totient_prime hp]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < p-1 by omega))
private theorem shift_inj : Function.Injective (fun p : ℕ => p+2) :=
  fun _ _ h => Nat.add_right_cancel h
theorem window_multSum (u v z d : ℕ) :
    (windowSieve u v z).multSum d = (shiftedDivisorCount u v d : ℝ) := by
  classical
  change (∑ n ∈ (windowPrimeSet u v).image (fun p => p+2),
    if d ∣ n then (1:ℝ) else 0) = _
  rw [Finset.sum_boole, Finset.filter_image, Finset.card_image_of_injective _ shift_inj]
  simp only [windowPrimeSet, shiftedDivisorCount, filter_filter]
theorem window_rem (u v z d : ℕ) :
    (windowSieve u v z).rem d = shiftedRemainder u v d := by
  rw [BoundingSieve.rem, window_multSum, shiftedRemainder]
  change (shiftedDivisorCount u v d : ℝ) -
    ((d.totient : ℝ))⁻¹ * ((v.primeCounting : ℝ) - u.primeCounting) = _
  ring
theorem window_siftedSum (z : ℕ) (hz : 3 ≤ z) :
    (windowSieve (z^5/2-2) (z^5-2) z).siftedSum = ((primes z).card : ℝ) := by
  classical
  let u := z^5/2-2
  let v := z^5-2
  change (∑ n ∈ (windowPrimeSet u v).image (fun p => p+2),
    if (oddPrimorial z).Coprime n then (1:ℝ) else 0) = _
  rw [Finset.sum_boole, Finset.filter_image, Finset.card_image_of_injective _ shift_inj]
  congr 2
  ext p
  simp only [windowPrimeSet, primes, mem_filter, mem_Ioc]
  have hlo : 2 ≤ u := by
    have h : 3^5 ≤ z^5 := Nat.pow_le_pow_left hz 5
    dsimp [u]
    omega
  constructor
  · rintro ⟨⟨hmem, hprime⟩, hcop⟩
    have hodd : Odd (p+2) := by
      have := hprime.odd_of_ne_two (by omega)
      exact this.add_even (by decide)
    exact ⟨hmem, hprime, (coprime_oddPrimorial_iff hodd).mp hcop⟩
  · rintro ⟨hmem, hprime, hrough⟩
    have hodd : Odd (p+2) := by
      have := hprime.odd_of_ne_two (by dsimp only [u] at hlo; omega)
      exact this.add_even (by decide)
    exact ⟨⟨hmem,hprime⟩, (coprime_oddPrimorial_iff hodd).mpr hrough⟩
end A006512R3H1
end
section
open Finset Real
namespace A006512R3H1
theorem windowPrimeSet_mass (u v : ℕ) (huv : u ≤ v) :
    ((windowPrimeSet u v).card : ℝ) = (v.primeCounting : ℝ) - u.primeCounting := by
  have he : windowPrimeSet u v = v.primesLE \ u.primesLE := by
    ext p
    simp only [windowPrimeSet, mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hlo,hhi⟩, hp⟩
      exact ⟨⟨hhi,hp⟩, fun h => (not_le_of_gt hlo) h.1⟩
    · rintro ⟨⟨hhi,hp⟩, hu⟩
      exact ⟨⟨lt_of_not_ge (fun h => hu ⟨h,hp⟩), hhi⟩,hp⟩
  have hsub : u.primesLE ⊆ v.primesLE := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans huv, (Nat.mem_primesLE.mp hp).2⟩
  rw [he]
  apply (eq_sub_iff_add_eq).mpr
  have hh := card_sdiff_add_card_eq_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hh
  exact_mod_cast hh
theorem window_mass_lower [Fact PrimeEstimates] (z : ℕ) (hz : 33 ≤ z) :
    (z : ℝ)^5 ≤ 1296 * (windowSieve (z^5/2-2) (z^5-2) z).totalMass * log (z : ℝ) :=
  (Fact.out : PrimeEstimates).2.2 z hz
end A006512R3H1
end
section
open Finset Filter Chen.LinearSieve
namespace A006512R3H1
noncomputable def windowPolynomial (z : ℕ) : ℝ :=
  rosserEval (oddPrimesThrough z) reducedDensity (z+1) false (rosserLevel z)
theorem finite_rosser_window (z : ℕ) (hz : 3 ≤ z)
    (hD : 1 < rosserLevel z) (hDQ : rosserLevel z ≤ windowLevel z) :
    let u := z^5/2-2
    let v := z^5-2
    (windowSieve u v z).totalMass * windowPolynomial z -
        (∑ d ∈ oddModuli u (9/20), |shiftedRemainder u v d|) ≤ ((primes z).card : ℝ) := by
  classical
  let u := z^5/2-2
  let v := z^5-2
  let S := windowSieve u v z
  let P := oddPrimesThrough z
  let Q := windowLevel z
  let E (d : ℕ) := |shiftedRemainder u v d|
  have hp (p : ℕ) (h : p ∈ P) := (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hzP (p : ℕ) (h : p ∈ P) : p < z+1 := by
    exact Nat.lt_succ_of_le (Nat.mem_primesLE.mp (mem_filter.mp h).1).1
  have he := (rosser_sieve_bounds_of_divisor_remainders S P hp rfl (z+1) hzP
    (rosserLevel z) hD Q hDQ E (by
      intro d _ _
      exact le_of_eq (congrArg abs (window_rem u v z d)))).1
  have hsub : (S.prodPrimes.divisors.filter (· ≤ Q)) ⊆ oddModuli u (9/20) := by
    intro d hd
    obtain ⟨hdiv, hQ⟩ := mem_filter.mp hd
    obtain ⟨hdvd, hnonzero⟩ := Nat.mem_divisors.mp hdiv
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hdiv, hQ⟩,
      odd_of_dvd_oddPrimorial (z := z) hdvd⟩
  have hers := Finset.sum_le_sum_of_subset_of_nonneg (f := E) hsub
    (fun d _ _ => abs_nonneg (shiftedRemainder u v d))
  have hresult := (sub_le_sub_left hers (S.totalMass * windowPolynomial z)).trans he
  simpa only [S, u, v, window_siftedSum z hz] using hresult
end A006512R3H1
end
section
open Filter Finset Real
namespace A006512R3H1
def PositiveWindowPolynomial : Prop :=
  ∃ k : ℝ, 0 < k ∧ ∀ᶠ z : ℕ in atTop, k ≤ windowPolynomial z * log (z : ℝ)
end A006512R3H1
end
section
open Filter Real Finset Chen.LinearSieve
namespace A006512R3H1
theorem positive_window_polynomial [Fact PrimeEstimates] : PositiveWindowPolynomial := by
  let s : ℝ := 17/8
  let f := lowerLinearSieveFunction s
  have hs : 2 < s := by norm_num [s]
  have hf : 0 < f := by
    dsimp only [f]
    rw [lowerLinearSieveFunction_initial s hs.le (by norm_num [s])]
    have hinit : 0 < linearSieveInitialConstant :=
      lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) linearSieveInitialConstant_ge_three
    exact div_pos (mul_pos hinit (log_pos (by linarith))) (by linarith)
  obtain ⟨K, hK, hprod⟩ := primeDensityMass_dimension_one
  let B := (1 + K/log 2)/log 2
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(1/B)*(f/2), by positivity, ?_⟩
  have hRosser := eventually_rosser_lower_polynomial_compact s s (f/2) hs le_rfl (by positivity)
  filter_upwards [rosserLevel_tendsto.eventually hRosser, eventually_ge_atTop (3:ℕ)] with z hR hz
  let P := oddPrimesThrough z
  have hP (p : ℕ) (h : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hodd (p : ℕ) (h : p ∈ P) : 2 < p := (mem_filter.mp h).2
  have hparam : sieveParameter (rosserLevel z) ((z:ℝ)+1) = s := by
    simpa only [sieveParameter, Nat.cast_add, Nat.cast_one, s] using log_rosserLevel z (by omega)
  have hmain := hR z (by omega) hparam.ge hparam.le P hP hodd
  rw [hparam] at hmain
  let V := sieveProduct P primeDensity (z+1)
  have hV : 0 < V := primeDensity_sieveProduct_pos P hP hodd _
  have hh : V*(f/2) ≤ windowPolynomial z := by
    change V*(f-f/2) ≤ windowPolynomial z at hmain
    linarith
  have hvinv := (hprod z (by omega) P hP hodd).2.2
  have hden : V⁻¹ ≤ B * log z := by
    refine hvinv.trans_eq ?_
    dsimp [B]
    ring
  have hvlog : 1 / B ≤ V*log z := by
    apply (div_le_iff₀ hB).mpr
    calc
      1 = V*V⁻¹ := (mul_inv_cancel₀ hV.ne').symm
      _ ≤ V*(B*log z) := mul_le_mul_of_nonneg_left hden hV.le
      _ = _ := by ring
  calc
    _ ≤ (V*log z)*(f/2) := mul_le_mul_of_nonneg_right hvlog (by positivity)
    _ = (V*(f/2))*log z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (log_nonneg (by exact_mod_cast (show 1 ≤ z by omega)))
end A006512R3H1
end
section
open Finset Filter Real
namespace A006512R3H1
theorem sieve_with_discrepancy : OMA.R_oeis_a006512_R3_H1_R2.H3 := by
  intro hprime
  letI : Fact OMA.R_oeis_a006512_R3_H1_R2.H4 := ⟨hprime⟩
  obtain ⟨k,hk,hpol⟩ := positive_window_polynomial
  refine ⟨k/1296, by positivity, ?_⟩
  filter_upwards [hpol,rosserLevel_tendsto.eventually_gt_atTop 1,
    rosserLevel_le_windowLevel, eventually_ge_atTop (33:ℕ)] with z hp hD hDQ hz
  let u := z^5/2-2
  let v := z^5-2
  let X := (windowSieve u v z).totalMass
  let l := log (z:ℝ)
  let E := ∑ d ∈ oddModuli u (9/20), |shiftedRemainder u v d|
  let P := windowPolynomial z
  have hl : 0 < l := log_pos (by exact_mod_cast (show 1 < z by omega))
  have hX : 0 ≤ X := by
    change (0:ℝ) ≤ (v.primeCounting : ℝ) - u.primeCounting
    rw [← windowPrimeSet_mass u v (Nat.sub_le_sub_right (Nat.div_le_self _ _) _)]
    positivity
  have hm : (z:ℝ)^5 ≤ 1296*X*l := window_mass_lower z hz
  change k ≤ P*l at hp
  have hmain : k/1296*(z:ℝ)^5 ≤ X*P*l^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hm hk.le,
      mul_le_mul_of_nonneg_left hp (mul_nonneg hX hl.le)]
  have he : X*P-E ≤ ((primes z).card : ℝ) := finite_rosser_window z (by omega) hD hDQ
  change k/1296*(z:ℝ)^5 ≤ (((starts z).card:ℝ)+E)*l^2
  rw [← shifted_card_eq]
  nlinarith only [hmain, mul_le_mul_of_nonneg_right he (sq_nonneg l)]
end A006512R3H1
end
theorem OMA.solution : OMA.R_oeis_a006512_R3_H1_R2.H3 := A006512R3H1.sieve_with_discrepancy
