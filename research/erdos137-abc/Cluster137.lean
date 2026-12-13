import FoldLoss137

/-!
# A product bound for every finite set of shifts

For any fixed diameter D and k>0, the product of the ratios x/rad x,
over an arbitrary set in [m,m+D], raised to k, is at most m^(k+1)
for all large m. The induction is on the number of points. The next
diameter is bounded independently of m, even though it can be very large.
-/

namespace E137Proof.Fold
open Finset Filter

lemma choose_three {s : Finset ℕ} (hc : 2 < s.card) :
    ∃ x y z : ℕ, x ∈ s ∧ y ∈ s.erase x ∧ z ∈ s.erase x ∧ x < y ∧ y < z ∧
      ∀ w ∈ s.erase x, y ≤ w ∧ w ≤ z := by
  obtain ⟨x, hx, hmin⟩ := s.exists_min_image id (card_pos.mp (by omega))
  have hc' : 1 < (s.erase x).card := by rw [card_erase_of_mem hx];omega
  have ht := card_pos.mp (show 0 < (s.erase x).card by omega)
  let y := (s.erase x).min' ht
  let z := (s.erase x).max' ht
  have hy : y ∈ s.erase x := min'_mem _ ht
  have hz : z ∈ s.erase x := max'_mem _ ht
  refine ⟨x,y,z,hx,hy,hz,?_,min'_lt_max'_of_card _ hc',?_⟩
  · exact lt_of_le_of_ne (hmin y (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
  · intro w hw
    exact ⟨min'_le _ w hw,le_max' _ w hw⟩

lemma reduce {D m : ℕ} {s : Finset ℕ} (hm : D^D < m) (hmD : D ≤ m)
    (hsize : 2 < s.card) (hc : Cluster m D s) :
    ∃ (d M : ℕ) (t : Finset ℕ), 2 ≤ d ∧ d ≤ D ∧
      m ≤ M + D^D ∧ M ≤ (2*m)^d ∧ Cluster M (2*D^D) t ∧
      t.card < s.card ∧ m^(d-1) * (∏ x ∈ s, loss x) ≤ ∏ x ∈ t, loss x := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,ht⟩ := choose_three hsize
  let a := y-x
  let b := z-y
  have ha : 0 < a := by unfold a;omega
  have hb : 0 < b := by unfold b;omega
  have ea : x+a=y := by unfold a;omega
  have eb : y+b=z := by unfold b;omega
  have hzx : x+a+b=z := by omega
  have h₁ := hc x hx
  have h₂ := hc z (mem_erase.mp hz).2
  have hD : a+b ≤ D := by omega
  let P := x^a*z^b
  let f := imageAt x z a b
  have hlo : m ≤ P := by
    have hu : x^a ≤ P := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0 < z))
    exact h₁.1.trans ((Nat.le_self_pow ha.ne' x).trans hu)
  have hblo : D^D ≤ P := by omega
  have hbnd : ∀ w ∈ s.erase x, |difference x z a b w - (P:ℤ)| ≤ ((D^D:ℕ):ℤ) := by
    intro w hw
    have h := ht w hw
    exact diff_abs (by omega) h.2 (by omega) hD (by omega)
  have hpos : ∀ w ∈ s.erase x, 0 < difference x z a b w := by
    intro w hw
    have h := abs_le.mp (hbnd w hw)
    omega
  have hinj : Set.InjOn f ↑(s.erase x) := by
    intro u hu v hv h
    have hp := hpos u hu
    have hq := hpos v hv
    change (difference x z a b u).toNat = (difference x z a b v).toNat at h
    have e : difference x z a b u = difference x z a b v := by omega
    obtain ⟨hu₁,hu₂⟩ := ht u hu
    obtain ⟨hv₁,hv₂⟩ := ht v hv
    rcases lt_trichotomy u v with hl|he|hg
    · exact False.elim (inj_diff ha hb hzx (by omega) hl hv₂ e)
    · exact he
    · exact False.elim (inj_diff ha hb hzx (by omega) hg hu₂ e.symm)
  refine ⟨a+b, P-D^D, (s.erase x).image f, by omega, hD, by omega, ?_, ?_, ?_, ?_⟩
  · exact (Nat.sub_le P _).trans (show P ≤ (2*m)^(a+b) by
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : x ≤ 2*m) _)
        (Nat.pow_le_pow_left (by omega : z ≤ 2*m) _))
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    have h := abs_le.mp (hbnd u hu)
    change P-D^D ≤ (difference x z a b u).toNat ∧
      (difference x z a b u).toNat ≤ P-D^D+2*D^D
    omega
  · rw [card_image_of_injOn hinj,card_erase_of_mem hx]
    omega
  · rw [prod_image hinj,←mul_prod_erase _ _ hx]
    apply step_product ha hb ea eb h₁.1 hy hz
    intro w hw
    have := hpos w hw
    unfold imageAt
    omega

lemma exponents {P Q m M d D k : ℕ} (hd : 2 ≤ d) (hd' : d ≤ D)
    (hu : M ≤ (2*m)^d) (hm : 0 < m)
    (hc : 2^(D*(k*(2*D)+1)) ≤ m)
    (hl : m^(d-1)*P ≤ Q) (hq : Q^(k*(2*D)) ≤ M^(k*(2*D)+1)) :
    P^k ≤ m^(k+1) := by
  let r := k*(2*D)
  have h₂ : 2^(d*(r+1)) ≤ m := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right (r+1) hd')).trans hc
  have hv : m^((d-1)*r)*P^r ≤ m^((d-1)*r)*(m^(k+1))^(2*D) := calc
    _ = (m^(d-1)*P)^r := by rw [mul_pow,←pow_mul]
    _ ≤ Q^r := Nat.pow_le_pow_left hl _
    _ ≤ M^(r+1) := hq
    _ ≤ ((2*m)^d)^(r+1) := Nat.pow_le_pow_left hu _
    _ = 2^(d*(r+1))*m^(d*(r+1)) := by rw [←pow_mul,mul_pow]
    _ ≤ m^(2*D-d)*m^(d*(r+1)) := Nat.mul_le_mul_right _
      (h₂.trans (Nat.le_self_pow (by omega : 2*D-d ≠ 0) m))
    _ = _ := by
      have hh : 2*D-d+d*(r+1) = (d-1)*r+(k+1)*(2*D) := by
        have he : d*r = (d-1)*r+r := by
          conv => lhs;lhs;rw [show d=d-1+1 by omega]
          ring
        rw [mul_add,mul_one,add_mul,one_mul]
        change 2*D-d+(d*r+d)=(d-1)*r+(r+2*D)
        omega
      rw [←pow_add,←pow_mul m (k+1),←pow_add,hh]
  have he := Nat.le_of_mul_le_mul_left hv (by positivity)
  exact (Nat.pow_le_pow_iff_left (by omega : 2*D ≠ 0)).mp (by rw [←pow_mul];exact he)

theorem all_sizes (habc : FiniteABC) (h : ℕ) : Bound h := by
  induction h with
  | zero =>
    intro D k hk
    filter_upwards [start habc D k hk] with m h
    exact fun s hs hc => h s (by omega) hc
  | succ n ih =>
    intro D k hk
    by_cases hD : D < 2
    · filter_upwards [start habc D k hk] with m h
      intro s _hc0 hc
      have hs : s ⊆ Icc m (m+D) := fun x hx => mem_Icc.mpr (hc x hx)
      have hc' := card_le_card hs
      rw [Nat.card_Icc] at hc'
      exact h s (by omega) hc
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ih (2*D^D) (k*(2*D)) (by
      have : 0 < D := by omega
      positivity))
    filter_upwards [eventually_gt_atTop (N+D^D),eventually_ge_atTop D,
      eventually_ge_atTop (2^(D*(k*(2*D)+1))),start habc D k hk] with m hm hmD hbig hs
    intro s hc hr
    rcases le_or_gt s.card 2 with hl|hl
    · exact hs s hl hr
    obtain ⟨d,M,t,hd,hd',hlo,hu,ht,ht',hprod⟩ := reduce (by omega) hmD hl hr
    exact exponents hd hd' hu (by omega) hbig hprod (hN M (by omega) t (by omega) ht)

theorem cluster_bound (habc : FiniteABC) (D k : ℕ) (hk : 0 < k) :
    ∀ᶠ m : ℕ in atTop, ∀ s : Finset ℕ, Cluster m D s →
      (∏ x ∈ s, loss x)^k ≤ m^(k+1) := by
  filter_upwards [all_sizes habc (D+1) D k hk] with m h
  intro s hc
  have hs : s ⊆ Icc m (m+D) := fun x hx => mem_Icc.mpr (hc x hx)
  have hc' := card_le_card hs
  rw [Nat.card_Icc] at hc'
  exact h s (by omega) hc

end E137Proof.Fold

#print axioms E137Proof.Fold.cluster_bound
