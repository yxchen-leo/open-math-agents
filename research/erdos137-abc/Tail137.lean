import Range137

/-!
# A fully explicit tail for D(y) with the first hundred indices

This is the elementary central binomial method in Mathlib's
NumberTheory/Bertrand.lean, keeping every prime in the top half.
A dyadic induction supplies numerical constants without real logarithms.
-/

namespace E137Proof.FiniteTest
open Finset E137Proof.Sharp

lemma pow_envelope (y : ℕ) (hy : 16384 ≤ y) :
    ∃ j : ℕ, 2 ≤ j ∧ y < 2^j ∧ 3*j*(Nat.sqrt y+100) ≤ y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases h : y < 65536
    · have hs : Nat.sqrt y < 256 := Nat.sqrt_lt'.mpr (by omega)
      by_cases h' : y < 32768
      · exact ⟨15,by decide,by omega,by omega⟩
      · exact ⟨16,by decide,by omega,by omega⟩
    let z := y/4
    obtain ⟨j,hj,hz,hc⟩ := ih z (by unfold z;omega) (by unfold z;omega)
    have h₁ : y < 4*(z+1) := by unfold z;omega
    have h₂ : 4*z ≤ y := by unfold z;omega
    have h₃ : z < (Nat.sqrt z+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
    have h₄ : Nat.sqrt y < 2*(Nat.sqrt z+1) := by
      apply Nat.sqrt_lt'.mpr
      rw [mul_pow]
      omega
    refine ⟨j+2,by omega,?_,?_⟩
    · rw [pow_add]
      omega
    · calc
        _ ≤ (2*(3*j)) * (2*(Nat.sqrt z+100)) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (3*j*(Nat.sqrt z+100)) := by ring
        _ ≤ y := by omega

lemma central_upper (b : ℕ) (hb : 4 ≤ b) :
    Nat.centralBinom b ≤ (2*b)^(Nat.sqrt (2*b)+halfCount (2*b)) * 4^(2*b/3) := by
  let y := 2*b
  let S := (y.choose b).primeFactors
  let T := Icc 1 (Nat.sqrt y) ∪ strip b y
  let f := fun p : ℕ => p ^ (y.choose b).factorization p
  have ey : y=2*b := rfl
  have hy : 0 < y := by omega
  have hc := (Nat.choose_pos (by omega : b ≤ y)).ne'
  have hT : T.card ≤ Nat.sqrt y + halfCount y := by
    have ht : (strip b y).card = halfCount y := by
      rw [←strip_half,show y/2=b by omega]
    exact (card_union_le _ _).trans (by rw [ht];simp)
  have he : Nat.centralBinom b = ∏ p ∈ S, f p :=
    (Nat.prod_factorization_pow_eq_self hc).symm
  have hlo : ∏ p ∈ S.filter (· ∈ T), f p ≤ y^(Nat.sqrt y+halfCount y) := by
    have hsub : S.filter (· ∈ T) ⊆ T := fun _ hp => (mem_filter.mp hp).2
    refine (prod_le_prod' (fun p _ => (Nat.pow_factorization_choose_le
      (p:=p) (k:=b) hy : f p ≤ y))).trans ?_
    rw [prod_const]
    exact Nat.pow_le_pow_right hy ((card_le_card hsub).trans hT)
  have hm : S.filter (fun p => p ∉ T) ⊆ Nat.primesLE (y/3) := by
    intro p hp
    obtain ⟨hp,ht⟩ := mem_filter.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hf := hpp.factorization_pos_of_dvd hc (Nat.dvd_of_mem_primeFactors hp)
    have hu : p ≤ y := (Nat.le_self_pow hf.ne' p).trans (Nat.pow_factorization_choose_le hy)
    have hpb : p ≤ b := le_of_not_gt (fun h => ht (mem_union_right _ (mem_strip.mpr ⟨h,hu,hpp⟩)))
    apply Nat.mem_primesLE.mpr
    refine ⟨?_,hpp⟩
    by_contra! h
    have hz := Nat.factorization_choose_of_lt_three_mul (p:=p) (n:=y) (k:=b)
      (by omega) (by omega) (by omega) (by omega)
    omega
  have hhi : ∏ p ∈ S.filter (fun p => p ∉ T), f p ≤ 4^(y/3) := by
    refine le_trans ?_ (primorial_le_four_pow (y/3))
    rw [primorial_eq_prod_primesLE]
    refine (prod_le_prod' (g:=fun p : ℕ => p) ?_).trans
      (prod_le_prod_of_subset_of_one_le' hm (fun p hp _ => (Nat.prime_of_mem_primesLE hp).pos))
    intro p hp
    have hpos := (Nat.prime_of_mem_primesLE (hm hp)).pos
    have hT' := (mem_filter.mp hp).2
    have hs : Nat.sqrt y < p := lt_of_not_ge
      (fun h => hT' (mem_union_left _ (mem_Icc.mpr ⟨hpos,h⟩)))
    exact (Nat.pow_le_pow_right hpos (Nat.factorization_choose_le_one (k:=b)
      (Nat.sqrt_lt'.mp hs))).trans_eq (pow_one p)
  rw [he,← prod_filter_mul_prod_filter_not S (· ∈ T)]
  exact Nat.mul_le_mul hlo hhi

lemma tail_even (b : ℕ) (hb : 8192 ≤ b) : 100 ≤ halfCount (2*b) := by
  let y := 2*b
  have ey : y=2*b := rfl
  have hy : 16384 ≤ y := by omega
  obtain ⟨j,_,hj,hc⟩ := pow_envelope y hy
  have h := Nat.four_pow_lt_mul_centralBinom b (by omega)
  by_contra! hbad
  change halfCount y < 100 at hbad
  apply h.not_ge
  calc
    _ ≤ b*(y^(Nat.sqrt y+halfCount y)*4^(y/3)) := Nat.mul_le_mul_left _
      (central_upper b (by omega))
    _ ≤ y^(Nat.sqrt y+100) * 4^(y/3) := by
      rw [←mul_assoc]
      apply Nat.mul_le_mul_right
      calc
        _ ≤ y^(Nat.sqrt y+halfCount y)*y := by rw [mul_comm b];exact Nat.mul_le_mul_left _ (by omega)
        _ = y^(Nat.sqrt y+halfCount y+1) := (pow_succ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ (2^j)^(Nat.sqrt y+100)*4^(y/3) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hj.le _)
    _ ≤ 4^b := by
      rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_mul,←pow_add]
      rw [mul_assoc 3 j] at hc
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tail_hundred {y : ℕ} (hy : 16384 ≤ y) : 100 ≤ halfCount y := by
  have h := tail_even (y/2) (by omega)
  have hc := Nat.monotone_primeCounting (show 2*(y/2) ≤ y by omega)
  unfold halfCount at *
  rw [show 2*(y/2)/2=y/2 by omega] at h
  omega

end E137Proof.FiniteTest

#print axioms E137Proof.FiniteTest.tail_hundred
