import Statement137

/-!
# A seven-shift product from the split sextic

The split sextic appeared in earlier notes on this Left to Solve problem
(@iLvoznyi, @FelixDou and @0thomas). The arguments below specialize it
to step 1. The image of the exceptional set under projection to c suffices.
-/

namespace E137Proof.Elementary
open UniqueFactorizationMonoid Filter

def Primitive (a b c : ℕ) : Prop := 0 < a ∧ 0 < b ∧ 0 < c ∧ a.Coprime b ∧ a+b = c

lemma rad_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) :
    radical a ≤ radical b :=
  Nat.le_of_dvd (Nat.radical_pos _) (radical_dvd_radical h hb.ne')

lemma rad_mul (a b : ℕ) : radical (a*b) ≤ radical a * radical b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _)) radical_mul_dvd

lemma rad_pow (a i : ℕ) : radical (a^i) ≤ radical a :=
  Nat.le_of_dvd (Nat.radical_pos _) radical_pow_dvd

lemma primitive_of_add {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (he : A+B=C)
    {g : ℕ} (hg : g = Nat.gcd A B) :
    ∃ a b c : ℕ, Primitive a b c ∧ A = g*a ∧ B = g*b ∧ C = g*c ∧
      radical (a*b*c) ≤ radical (A*B*C) := by
  subst g
  have hg := Nat.gcd_pos_of_pos_left B hA
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left A B
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right A B
  have ha' : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at ha; omega)
  have hb' : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hb; omega)
  have hc : C = Nat.gcd A B * (a+b) := by rw [mul_add,← ha,← hb,he]
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hda : A / Nat.gcd A B = a := by
    exact (congrArg (fun u => u / Nat.gcd A B) ha).trans (Nat.mul_div_cancel_left _ hg)
  have hdb : B / Nat.gcd A B = b := by
    exact (congrArg (fun u => u / Nat.gcd A B) hb).trans (Nat.mul_div_cancel_left _ hg)
  rw [hda,hdb] at hcop
  refine ⟨a,b,a+b,⟨ha',hb',by omega,hcop,rfl⟩,ha,hb,hc,?_⟩
  have hC : 0 < C := by omega
  apply rad_mono _ (by positivity)
  exact mul_dvd_mul (mul_dvd_mul (ha.symm ▸ dvd_mul_left _ _) (hb.symm ▸ dvd_mul_left _ _))
    (hc.symm ▸ dvd_mul_left _ _)

lemma Primitive.pairwise {a b c : ℕ} (h : Primitive a b c) :
    ({a,b,c} : Set ℕ).Pairwise Nat.Coprime := by
  obtain ⟨_,_,_,hab,he⟩ := h
  have hac : a.Coprime c := he ▸ (Nat.coprime_self_add_right.mpr hab)
  have hbc : b.Coprime c := he ▸ (Nat.coprime_add_self_right.mpr hab.symm)
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | contradiction | assumption | exact hab.symm | exact hac.symm | exact hbc.symm

namespace Sextic

def A (x d : ℕ) := x * (x+4*d)^3 * (x+9*d)^2
def B (x d : ℕ) := 432*d^5 * (x+5*d)
def C (x d : ℕ) := (x+10*d) * (x+6*d)^3 * (x+d)^2
def G (x d : ℕ) := Nat.gcd (A x d) (B x d)

lemma identity (x d : ℕ) : A x d + B x d = C x d := by
  unfold A B C
  ring

lemma gcd_bound {x d : ℕ} (hc : x.Coprime d) : G x d ∣ 34560 := by
  have hA : G x d ∣ A x d := Nat.gcd_dvd_left _ _
  have hB : G x d ∣ B x d := Nat.gcd_dvd_right _ _
  have hcop : (A x d).Coprime d :=
    (hc.mul_left (((Nat.coprime_add_mul_right_left _ _ _).mpr hc).pow_left 3)).mul_left
      (((Nat.coprime_add_mul_right_left _ _ _).mpr hc).pow_left 2)
  apply ((Nat.Coprime.of_dvd_left hA hcop).pow_right 11).dvd_of_dvd_mul_right
  let Q := 1040*d^4*x + 800*d^3*x^2 + 220*d^2*x^3 + 25*d*x^4 + x^5
  have he : 34560*d^11 + B x d * Q = 432*d^5*A x d + B x d * (16*d^5) := by
    unfold A B Q
    ring
  apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hB Q)).mpr
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_left hB _)

lemma rad_bound {x d : ℕ} (hd : 0 < d) :
    radical (A x d * B x d * C x d) ≤ 432*d *
      (radical x * radical (x+4*d) * radical (x+9*d) *
       radical (x+5*d) * radical (x+10*d) * radical (x+6*d) * radical (x+d)) := by
  have ha : radical (A x d) ≤ radical x * radical (x+4*d) * radical (x+9*d) :=
    (rad_mul _ _).trans (Nat.mul_le_mul
      ((rad_mul _ _).trans (Nat.mul_le_mul_left _ (rad_pow _ _))) (rad_pow _ _))
  have hb : radical (B x d) ≤ 432*d * radical (x+5*d) :=
    (rad_mul _ _).trans (Nat.mul_le_mul_right _ <| (rad_mul _ _).trans (Nat.mul_le_mul
      (Nat.radical_le_self_iff.mpr (by decide))
      ((rad_pow _ _).trans (Nat.radical_le_self_iff.mpr hd.ne'))))
  have hc : radical (C x d) ≤ radical (x+10*d) * radical (x+6*d) * radical (x+d) :=
    (rad_mul _ _).trans (Nat.mul_le_mul
      ((rad_mul _ _).trans (Nat.mul_le_mul_left _ (rad_pow _ _))) (rad_pow _ _))
  refine (rad_mul _ _).trans ((Nat.mul_le_mul ((rad_mul _ _).trans
    (Nat.mul_le_mul ha hb)) hc).trans ?_)
  exact le_of_eq (by ring)

lemma c_lower (x d : ℕ) : x^6 ≤ C x d := by
  calc
    _ = x * x^3 * x^2 := by ring
    _ ≤ C x d := Nat.mul_le_mul (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_left (by omega) _)) (Nat.pow_le_pow_left (by omega) _)

noncomputable def Z (x : ℕ) := radical x * radical (x+4) * radical (x+9) *
  radical (x+5) * radical (x+10) * radical (x+6) * radical (x+1)

lemma integer_abc (habc : FiniteABC) :
    ∃ L : ℕ, ∀ a b c : ℕ, Primitive a b c → L < c →
      c^239 ≤ radical (a*b*c)^240 := by
  obtain ⟨L,hL⟩ := ((habc (1/239) (by norm_num)).image
    (fun q : ℕ × ℕ × ℕ => q.2.2)).bddAbove
  refine ⟨L,?_⟩
  intro a b c hp hc
  have h : (c:ℝ) ≤ ((radical (a*b*c) : ℕ) : ℝ)^(1+1/239:ℝ) := by
    by_contra! hu
    rw [Nat.radical_eq_prod_primeFactors] at hu
    exact hc.not_ge (hL ⟨(a,b,c), ⟨hp.1,hp.2.1,hp.2.2.1,
      hp.pairwise,hp.2.2.2.2,hu⟩,rfl⟩)
  have hb := pow_le_pow_left₀ (by positivity) h 239
  rw [←Real.rpow_mul_natCast (by positivity),
    show (1+1/239:ℝ)*((239:ℕ):ℝ) = ((240:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hb
  exact_mod_cast hb

lemma lower (habc : FiniteABC) :
    ∀ᶠ x : ℕ in atTop, x^1430 ≤ (Z x)^240 := by
  obtain ⟨L,hL⟩ := integer_abc habc
  let K : ℕ := 34560^239 * 432^240
  filter_upwards [eventually_gt_atTop (34560*L),eventually_ge_atTop K] with x hx hK
  have hx0 : 0 < x := (Nat.zero_le _).trans_lt hx
  obtain ⟨a,b,c,hp,_,_,hc,hr⟩ := primitive_of_add (by unfold A; positivity)
    (by unfold B; positivity) (identity x 1) (show G x 1 = _ from rfl)
  have hg : G x 1 ≤ 34560 := Nat.le_of_dvd (by decide) (gcd_bound (Nat.coprime_one_right x))
  have hxc : x^6 ≤ 34560*c :=
    (c_lower x 1).trans (hc.le.trans (Nat.mul_le_mul_right _ hg))
  have hcL : L < c := by
    have : 34560*L < 34560*c :=
      (hx.trans_le (Nat.le_self_pow (by decide : 6 ≠ 0) x)).trans_le hxc
    omega
  have hr' : radical (a*b*c) ≤ 432 * Z x := by
    exact hr.trans (by simpa only [Z,mul_one] using rad_bound (x:=x) (d:=1) (by decide))
  have hbig : x^1434 ≤ K * (Z x)^240 := calc
    _ = (x^6)^239 := by rw [←pow_mul]
    _ ≤ (34560*c)^239 := Nat.pow_le_pow_left hxc _
    _ = 34560^239 * c^239 := by rw [mul_pow]
    _ ≤ 34560^239 * (432 * Z x)^240 :=
      Nat.mul_le_mul_left _ ((hL a b c hp hcL).trans (Nat.pow_le_pow_left hr' _))
    _ = K * (Z x)^240 := by unfold K; rw [mul_pow,mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < x^4)
  rw [←pow_add,show 4+1430=1434 by decide]
  exact hbig.trans (Nat.mul_le_mul_right _
    (hK.trans (Nat.le_self_pow (by decide : 4 ≠ 0) x)))

end Sextic
end E137Proof.Elementary
