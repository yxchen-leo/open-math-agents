import Density137
import Joint137

/-!
# A third proof and sharper high-interval estimates

This route can use the binomial estimate of ChooseMany for the low part.
It makes no use of the sextic bound or of the polynomial-height theorem
in its proof of the high estimate. The proof term for solution uses
the integer abc theorem and the arbitrary-diameter descent.
-/

namespace E137Proof.Fold
open Filter Finset E137Proof.Elementary E137Proof.Sharp

theorem cluster (D k : ℕ) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∀ s : Finset ℕ, (∀ x ∈ s, m ≤ x ∧ x ≤ m+D) →
      (∏ x ∈ s, loss x)^k ≤ m^(k+1) :=
  cluster_bound OAI.NumberTheory.ABC.abc D k hk

theorem mass_lower (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n,
      m^(k*n) ≤ m^n * n^(k*n) * (weight m n)^k :=
  weight_lower OAI.NumberTheory.ABC.abc k hk

theorem density (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n,
      m^(k*(n-(witnessRows m n).card)) ≤ m^n * n^(k*n) :=
  row_density OAI.NumberTheory.ABC.abc k hk

theorem ratio (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ a b : ℕ, n^b ≤ m^a →
      b*k*(n-(witnessRows m n).card) ≤ (a*k+b)*n :=
  height_ratio OAI.NumberTheory.ABC.abc k hk

theorem almost_all (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n^(2*k) ≤ m →
      k*(n-(witnessRows m n).card) ≤ n := by
  filter_upwards [ratio (2*k) (by omega)] with n h
  intro m hm
  have hnm : n ≤ m := (Nat.le_self_pow (by omega : 2*k ≠ 0) n).trans hm
  have he := h m hnm 1 (2*k) (by simpa using hm)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*k by omega)
  linarith only [he]

theorem at_least_half (k : ℕ) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n^2 < 4*(m+n) →
      k*n ≤ 2*k*(witnessRows m n).card+2*n := by
  filter_upwards [ratio (2*k) (by omega),eventually_ge_atTop 8,
    eventually_ge_atTop (8^k)] with n h hn hn'
  intro m hm
  have hsq : 8*n ≤ n^2 := by rw [sq];exact Nat.mul_le_mul_right _ hn
  have hnm : n ≤ m := by omega
  have hp : n^(2*k) ≤ m^(k+1) := calc
    _ = (n^2)^k := pow_mul _ _ _
    _ ≤ (8*m)^k := Nat.pow_le_pow_left (by omega) k
    _ = 8^k*m^k := by rw [mul_pow]
    _ ≤ m*m^k := Nat.mul_le_mul_right _ (hn'.trans hnm)
    _ = m^(k+1) := (pow_succ' m k).symm
  have he := h m hnm (k+1) (2*k) hp
  let w := (witnessRows m n).card
  have hu : 2*k*(2*k)*n ≤ 2*k*(2*k)*(n-w) + 2*k*(2*k)*w := by
    rw [←mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*k by omega)
  change 2*k*(2*k)*(n-w) ≤ _ at he
  change 2*k*(k*n) ≤ 2*k*(2*k*w+2*n)
  linarith only [he,hu]

theorem uniform : Uniform := by
  filter_upwards [low,at_least_half 6 (by decide),eventually_ge_atTop 2] with n hlo hhi hn
  intro m hm k hk
  rcases le_or_gt (m+n) (n^2) with hl|hl
  · exact hlo m hm hl k hk
  have hw := hhi m (by omega)
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hn (64*k)).trans hk)
  exact from_witness_rows (by omega)

theorem solution : Goal := fixed_of_uniform uniform

/-!
## A uniform sparsity bound for the square parts of adjacent quotients

The scale d is arbitrary, including d depending on m and n. The new
condition omits the prime, fundamental unit and ordinate restrictions in
@0thomas's R3.H2.R1.H2 proposal in Left to Solve PR 276861. The proof
uses the long interval defect estimate. It also suffices to consider just one scale.
-/

lemma adjacent_loss (z : ℕ) :
    loss (z*(z+1)) = loss z * loss (z+1) := by
  have hp : IsRelPrime z (z+1) :=
    Nat.coprime_iff_isRelPrime.mp (Nat.coprime_self_add_right.mpr (by simp))
  apply Nat.eq_of_mul_eq_mul_right (Nat.radical_pos (z*(z+1)))
  rw [loss_eq,UniqueFactorizationMonoid.radical_mul hp,mul_mul_mul_comm,loss_eq,loss_eq]

lemma quotient_charge {x d D h : ℕ} (hx : 0 < x) (hd : d ∣ x)
    (he : x/d * (x/d+1) = D*h^2) (hD : D ≤ x/d) :
    x ≤ d * (loss x * loss (x+d))^2 := by
  let z := x/d
  have ex : d*z=x := Nat.mul_div_cancel' hd
  have ey : d*(z+1)=x+d := by rw [mul_add,ex,mul_one]
  have hz : 0 < z := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at ex;omega)
  change z*(z+1)=D*h^2 at he
  have hz2 : z+1 ≤ h^2 := Nat.le_of_mul_le_mul_left
    (he.le.trans (Nat.mul_le_mul_right _ hD)) hz
  have hh : 0 < h := Nat.pos_of_ne_zero (fun e => by simp [e] at hz2)
  have hhi : h ≤ loss (z*(z+1)) := calc
    h ≤ h^(2-1)*loss h := by simpa using Nat.le_mul_of_pos_right h (loss_pos hh)
    _ ≤ loss (h^2) := loss_pow h (by decide)
    _ ≤ loss (z*(z+1)) := loss_mono (by rw [he];exact dvd_mul_left _ _) (by positivity)
  rw [adjacent_loss] at hhi
  have hhl := hhi.trans (Nat.mul_le_mul
    (loss_mono (show z ∣ x from ⟨d,((mul_comm z d).trans ex).symm⟩) hx)
    (loss_mono (show z+1 ∣ x+d from ⟨d,((mul_comm (z+1) d).trans ey).symm⟩) (by omega)))
  exact ex.symm.le.trans (Nat.mul_le_mul_left _
    ((Nat.le_succ z).trans (hz2.trans (Nat.pow_le_pow_left hhl _))))

lemma sub_defect {m n : ℕ} {s : Finset ℕ} (hs : s ⊆ Ioc m (m+n)) :
    (∏ x ∈ s, loss x) ≤ defect m n :=
  prod_le_prod_of_subset_of_one_le' hs fun _ hx _ =>
    loss_pos ((Nat.zero_le _).trans_lt (mem_Ioc.mp hx).1)

lemma scale_charge {m n d : ℕ} (hm : 0 < m) (hs : d^2 ≤ m)
    (W : Finset ℕ) (hw : W ⊆ Ioc m (m+n))
    (h : ∀ x ∈ W, d ∣ x ∧ x+d ≤ m+n ∧ ∃ D u : ℕ,
      x/d * (x/d+1) = D*u^2 ∧ D ≤ x/d) :
    m^W.card ≤ defect m n ^ 8 := by
  have ht : (W.image (fun x => x+d)) ⊆ Ioc m (m+n) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hw hx)).1.trans_le (Nat.le_add_right _ _),(h x hx).2.1⟩
  have hu := sub_defect ht
  rw [prod_image (show Function.Injective (fun x : ℕ => x+d) from
    fun _ _ e => Nat.add_right_cancel e).injOn] at hu
  have hb : (∏ _x ∈ W, m) ≤ ∏ x ∈ W, (loss x * loss (x+d))^4 := by
    apply prod_le_prod'
    intro x hx
    obtain ⟨hd,_,D,u,he,hD⟩ := h x hx
    have hm' := (mem_Ioc.mp (hw hx)).1
    have hp := hm'.le.trans (quotient_charge (hm.trans hm') hd he hD)
    apply Nat.le_of_mul_le_mul_left _ hm
    calc
      m*m = m^2 := (sq m).symm
      _ ≤ (d*(loss x*loss (x+d))^2)^2 := Nat.pow_le_pow_left hp _
      _ = d^2*(loss x*loss (x+d))^4 := by rw [mul_pow,←pow_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hs
  rw [prod_const,prod_pow,prod_mul_distrib] at hb
  exact hb.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul (sub_defect hw) hu) _).trans_eq
    (by rw [←sq,←pow_mul]))

theorem sparse_scales (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≥ n, ∀ d : ℕ, 0 < d →
    ∀ W : Finset ℕ, W ⊆ Ioc m (m+n) →
      (∀ x ∈ W, d ∣ x ∧ x+d ≤ m+n ∧ ∃ D u : ℕ,
        x/d * (x/d+1) = D*u^2 ∧ D ≤ x/d) → C*W.card ≤ n := by
  by_cases hc : C = 0
  · simp [hc]
  filter_upwards [defect_long OAI.NumberTheory.ABC.abc (48*C) (by omega),
    eventually_ge_atTop ((2*C)^2),eventually_gt_atTop 1] with n h hn hn'
  intro m hm d hd W hw hW
  have hm' : 1 < m := hn'.trans_le hm
  rcases le_or_gt d (2*C) with hl|hl
  · have hs := (Nat.pow_le_pow_left hl 2).trans (hn.trans hm)
    have hr := scale_charge (by omega) hs W hw hW
    have he : m^(6*(C*W.card)) ≤ m^(6*n) := calc
      _ = (m^W.card)^(6*C) := by rw [←pow_mul,show 6*(C*W.card) = W.card*(6*C) by ring]
      _ ≤ (defect m n ^ 8)^(6*C) := Nat.pow_le_pow_left hr _
      _ = defect m n ^ (48*C) := by rw [←pow_mul,show 8*(6*C)=48*C by ring]
      _ ≤ _ := h m hm
    have := (Nat.pow_le_pow_iff_right hm').mp he
    omega
  have hsub : W ⊆ (Ioc m (m+n)).filter (fun x => d ∣ x) :=
    fun x hx => mem_filter.mpr ⟨hw hx,(hW x hx).1⟩
  have hk : 2*C ≤ n := (Nat.le_self_pow (by decide : 2≠0) (2*C)).trans hn
  have hu := (Nat.mul_le_mul_right _ (card_le_card hsub)).trans (scaled_multiples m hd hk)
  rw [Nat.Ioc_filter_dvd_card_eq_div,Nat.div_eq_of_lt hl] at hu
  linarith only [hu]

-- Statement from @0thomas, PR 276861, R3.H2.R1.H2, at e9cea6a290ac6053e4795fb1e0c374050a72cef9.
-- https://github.com/lefttosolve2/open-math-agents/pull/276861
-- Apache-2.0. We use the type only and give a direct proof with K = J = E = 1.
open Pell Pell.Solution₁ in
theorem proposed_step :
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
      C*W.card ≤ n := by
  refine ⟨1,1,by decide,by decide,?_⟩
  intro M C
  refine ⟨1,?_⟩
  filter_upwards [sparse_scales C] with n hn
  intro m hm S hs hc W hw hW
  rw [pow_one] at hm
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < S.card by omega)
  refine hn m hm d (mem_Icc.mp (hs hd)).1 W hw ?_
  intro x hx
  obtain ⟨_,hp⟩ := hW x hx
  obtain ⟨hdx,hy,_,_,_,_,D,u,_,_,_,_,_,he,hD,_⟩ := hp d hd
  exact ⟨hdx,hy,D,u,he,(Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hD⟩

end E137Proof.Fold

#print axioms E137Proof.Fold.cluster
#print axioms E137Proof.Fold.fixed_mass
#print axioms E137Proof.Fold.mass_lower
#print axioms E137Proof.Fold.density
#print axioms E137Proof.Fold.ratio
#print axioms E137Proof.Fold.almost_all
#print axioms E137Proof.Fold.at_least_half
#print axioms E137Proof.Fold.uniform
#print axioms E137Proof.Fold.solution
#print axioms E137Proof.Fold.prescribed
#print axioms E137Proof.Fold.eventually_full
#print axioms E137Proof.Fold.exact_pair
#print axioms E137Proof.Fold.fixed_separated
#print axioms E137Proof.Fold.joint_finite
#print axioms E137Proof.Fold.joint_iff
#print axioms E137Proof.Fold.ordinary_finite
#print axioms E137Proof.Fold.powerful_finite
#print axioms E137Proof.Fold.sparse_scales
#print axioms E137Proof.Fold.proposed_step
