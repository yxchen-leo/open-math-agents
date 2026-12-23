import OMAReductions.R_mo_330240_R1_H1_R2

-- Credit: @yxchen-leo
-- Source: https://mathoverflow.net/questions/330240
-- Source: https://lefttosolve.com/p/mo-330240.R1.H1.R2.H2

/-!
# A square-lift obstruction for the second recurrence

For the companion span W of reduction mo-330240.R1.H1.R2:
* (X^(2n), c^2) belongs to W for some c if and only if n is 0 or 1.
* (X^n, 0) belongs to W if and only if n is 0 or 1.
* (0, X^n) belongs to W if and only if n is 0 or 2.

In particular the generator at index 6 has first entry X^4, but no
change of its second entry can give a square while keeping the first.

A false-step entry on the LTS wiki already gives the sixth-generator
counterexample via even-row expansions. Here we prove the stronger
nonexistence statement directly by descent at the node. The coordinates
r, t, y are those of the nodal parametrization in the problem discussion
(see notes 1586062 and 2497210). The last theorem targets H2 only.
The original spanning question remains open in this argument.
-/

open OMA.S_mo_330240

open Polynomial

namespace NodalSpan

abbrev P := (ZMod 2)[X]

lemma two : (2 : P) = 0 := CharP.cast_eq_zero _ 2

lemma twice (x : P) : x + x = 0 := by rw [← two_mul, two, zero_mul]

lemma undo {a b : P} (h : a + b = 0) : a = b := by
  rw [← add_zero a, ← twice b, ← add_assoc, h, zero_add]

lemma sqinj {a b : P} (h : a^2 = b^2) : a = b := by
  apply undo
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [add_pow_char, h, twice]

lemma dsq (a : P) : derivative (a^2) = 0 := by
  rw [derivative_sq, show (2 : ZMod 2) = 0 by decide, map_zero, zero_mul, zero_mul]

lemma split_poly (p : P) : ∃ a b : P, p = a^2 + X*b^2 := by
  induction p using Polynomial.induction_on with
  | C z =>
    have hz : z = 0 ∨ z = 1 := by revert z; decide
    rcases hz with rfl | rfl
    · exact ⟨0,0,by simp⟩
    · exact ⟨1,0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,rfl⟩ := hp
    obtain ⟨c,d,rfl⟩ := hq
    refine ⟨a+c,b+d,?_⟩
    rw [add_pow_char, add_pow_char]
    ring
  | monomial n a ih =>
    obtain ⟨s,t,h⟩ := ih
    refine ⟨X*t,s,?_⟩
    rw [pow_succ, ← mul_assoc, h]
    ring

lemma square_of_deriv {p : P} (h : derivative p = 0) : ∃ g : P, p = g^2 := by
  obtain ⟨a,b,rfl⟩ := split_poly p
  rw [derivative_add, dsq, derivative_mul, derivative_X, dsq, mul_zero, add_zero,
    one_mul, zero_add] at h
  exact ⟨a, by rw [h, mul_zero, add_zero]⟩

noncomputable def r : P := X^2 + X

noncomputable def t : P := X * r

noncomputable def y : P := (X+1) * r

lemma r_ne : r ≠ 0 := by
  intro h
  have ha : r.natDegree = 2 := by
    unfold r
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  simp [h] at ha

lemma tr : t.comp (X+1) = y := by
  have hr : r.comp (X+1) = r := by
    unfold r
    rw [add_comp, pow_comp, X_comp, add_pow_char, one_pow]
    ring_nf
    simp [two]
  rw [t, mul_comp, X_comp, hr, y]

lemma yr : y.comp (X+1) = t := by
  rw [← tr, comp_assoc, add_comp, X_comp, one_comp, add_assoc, twice,
    add_zero, comp_X]

lemma dt : derivative t = X^2 := by
  unfold t r
  rw [derivative_mul, derivative_add, derivative_X, dsq]
  ring_nf
  simp [two]

lemma dy : derivative y = (X+1)^2 := by
  unfold y r
  simp only [derivative_mul, derivative_add, derivative_X, dsq, derivative_one]
  ring_nf

/-- Equal substitutions have no nonconstant common invariant. At zero, t vanishes
to order two and y to order one. -/
lemma invariant_zero {p : P} (hp : p.eval 0 = 0) (eq : p.comp t = p.comp y) : p = 0 := by
  by_contra ne
  let n := p.rootMultiplicity 0
  have pos : n ≠ 0 := ((rootMultiplicity_pos ne).2 (show p.IsRoot 0 from hp)).ne'
  obtain ⟨q,hq,nq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p ne 0
  have q0 : q.eval 0 ≠ 0 := fun h => nq (dvd_iff_isRoot.mpr h)
  have h : p = X^n * q := by simpa only [map_zero,sub_zero] using hq
  rw [h, mul_comp, mul_comp, pow_comp, pow_comp, X_comp, X_comp] at eq
  have e : X^n * q.comp t = (X+1)^n * q.comp y := by
    apply mul_left_cancel₀ (pow_ne_zero n r_ne)
    convert eq using 1
    · unfold t
      rw [mul_pow]
      ring
    · unfold y
      rw [mul_pow]
      ring
  have ev := congrArg (fun a : P => a.eval 0) e
  apply q0
  simpa [eval_mul,eval_pow,eval_comp,pos,y,r] using ev.symm

lemma separate {p q : P} (hp : p.eval 0 = 0) (hq : q.eval 0 = 0)
    (eq : p.comp t = q.comp y) : p = 0 ∧ q = 0 := by
  have e := congrArg (fun a : P => a.comp (X+1)) eq
  change (p.comp t).comp (X+1) = (q.comp y).comp (X+1) at e
  rw [comp_assoc,comp_assoc,tr,yr] at e
  have same : p = q := by
    apply undo
    apply invariant_zero (by rw [eval_add,hp,hq,add_zero])
    rw [add_comp,add_comp,eq,← e,add_comm]
  subst q
  exact ⟨invariant_zero hp eq, invariant_zero hp eq⟩

/-- The operator obtained by weighting the formal derivative by X squared.
It commutes with substitution along either branch after rescaling by r squared. -/
noncomputable def diff (p : P) := X^2 * derivative p

lemma diff_t (p : P) : (diff p).comp t = r^2 * derivative (p.comp t) := by
  rw [diff,mul_comp,pow_comp,X_comp,derivative_comp,dt]
  unfold t
  ring

lemma diff_y (p : P) : (diff p).comp y = r^2 * derivative (p.comp y) := by
  rw [diff,mul_comp,pow_comp,X_comp,derivative_comp,dy]
  unfold y
  ring

lemma diff0 (p : P) : (diff p).eval 0 = 0 := by simp [diff]

lemma diff_sq {p : P} (h : diff p = 0) : ∃ q : P, p = q^2 :=
  square_of_deriv ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ X_ne_zero))

lemma reps_square {p q a : P} (h : p.comp t + q.comp y = a^2) :
    (∃ s : P, p = s^2) ∧ (∃ s : P, q = s^2) := by
  have e : (diff p).comp t = (diff q).comp y := by
    apply undo
    rw [diff_t,diff_y,← mul_add,← derivative_add,h,dsq,mul_zero]
  have pair := separate (diff0 p) (diff0 q) e
  exact ⟨diff_sq pair.1,diff_sq pair.2⟩

noncomputable def D (p : P) := p.comp t + p.comp y

lemma dadd (p q : P) : D (p + q) = D p + D q := by
  simp only [D,add_comp]
  ac_rfl

lemma dsquare (p : P) : D (p^2) = (D p)^2 := by
  simp only [D,pow_comp,add_pow_char]

noncomputable def step : P := X^5 + X^6 + X^7

lemma step_id : D step = r^5 + (r^5)^2 := by
  simp only [D,step,add_comp,pow_comp,X_comp,t,y,r]
  grind only [two]

lemma six_id : D (X^6 + X^8) = r^6 := by
  simp only [D,add_comp,pow_comp,X_comp,t,y,r]
  grind only [two]

lemma sym_id : t * y^2 + y * t^2 = D (X^4) := by
  simp only [D,pow_comp,X_comp,t,y,r]
  grind only [two]

lemma five_id : t * y^2 + y^4 = r^5 + r^6 := by
  unfold t y r
  grind only [two]

lemma curve : t^4 = y^4 + y^2*t + y*t^2 := by
  unfold t y r
  grind only [two]

lemma three : t^3 = y^3 + t*(y^2+y) + t^2*y := by
  unfold t y r
  grind only [two]

lemma low (p : P) (h : D p = r^5) : 4 ≤ p.natDegree := by
  have le := natDegree_add_le (p.comp t) (p.comp y)
  change (D p).natDegree ≤ _ at le
  have u : t.natDegree ≤ 3 := by
    unfold t r
    compute_degree!
  have w : y.natDegree ≤ 3 := by
    unfold y r
    compute_degree!
  have d : r.natDegree = 2 := by
    unfold r
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  rw [h,natDegree_pow,d,natDegree_comp,natDegree_comp] at le
  have h1 := Nat.mul_le_mul_left p.natDegree u
  have h2 := Nat.mul_le_mul_left p.natDegree w
  omega

/-- The fixed degree-seven polynomial removes precisely the nonsquare part
of a hypothetical representative. Its removal followed by a square root
strictly lowers the degree. -/
theorem no_five (p : P) : D p ≠ r^5 := by
  suffices h : ∀ n : ℕ, ∀ b : P, b.natDegree = n → D b ≠ r^5 from h _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b deg e
    have bound := low b e
    have sq : D (b + step) = (r^5)^2 := by
      rw [dadd,e,step_id,← add_assoc,twice,zero_add]
    obtain ⟨q,hq⟩ := (reps_square (p := b+step) (q := b+step) (a := r^5) sq).1
    rw [hq,dsquare] at sq
    have s : step.natDegree ≤ 7 := by
      unfold step
      compute_degree!
    have k := natDegree_add_le b step
    rw [hq,natDegree_pow] at k
    exact ih q.natDegree (by omega) q rfl (sqinj sq)

/-- This obstruction survives any number of Frobenius powers. -/
theorem no_five_frob (n : ℕ) (p : P) : D p ≠ (r^5)^(2^n) := by
  induction n generalizing p with
  | zero => simpa using no_five p
  | succ n ih =>
    intro h
    rw [pow_succ (2 : ℕ) n,pow_mul] at h
    obtain ⟨q,hq⟩ := (reps_square (p := p) (q := p) (a := (r^5)^(2^n)) h).1
    rw [hq,dsquare] at h
    exact ih q (sqinj h)

def Split (a : P) : Prop := ∃ p q : P, p.comp t + q.comp y = a

lemma Split.root {a : P} (h : Split (a^2)) : Split a := by
  obtain ⟨p,q,h⟩ := h
  obtain ⟨⟨b,rfl⟩,⟨c,rfl⟩⟩ := reps_square h
  refine ⟨b,c,sqinj ?_⟩
  rwa [add_pow_char,← pow_comp,← pow_comp]

theorem no_mixed : ¬ Split (t * y^2) := by
  rintro ⟨p,q,h⟩
  have hs := congrArg (fun a : P => a.comp (X+1)) h
  change (p.comp t + q.comp y).comp (X+1) = (t * y^2).comp (X+1) at hs
  rw [add_comp,comp_assoc,comp_assoc,mul_comp,pow_comp,tr,yr] at hs
  have sum : p+q+X^4 = 0 := by
    have ev := congrArg (fun a : P => a.eval 0) h
    have e : p.eval 0 + q.eval 0 = 0 := by simpa [eval_comp,t,y,r] using ev
    apply invariant_zero (by simp [e])
    apply undo
    change D (p+q+X^4) = 0
    rw [dadd,dadd,← sym_id]
    unfold D
    rw [← h,← hs]
    grind only [two]
  have eq : p+q = X^4 := undo sum
  have dle : D p = r^5 + r^6 := by
    rw [← five_id,← h]
    have a : p.comp y + q.comp y = y^4 := by rw [← add_comp,eq,pow_comp,X_comp]
    unfold D
    rw [← a]
    grind only [two]
  apply no_five (p + (X^6+X^8))
  rw [dadd,dle,six_id,add_assoc,twice,add_zero]

lemma Split.plus {a b : P} (ha : Split a) (hb : Split b) : Split (a+b) := by
  obtain ⟨p,q,rfl⟩ := ha
  obtain ⟨f,g,rfl⟩ := hb
  refine ⟨p+f,q+g,?_⟩
  rw [add_comp,add_comp]
  ac_rfl

lemma Split.differentiate {a : P} (ha : Split a) : Split (r^2 * derivative a) := by
  obtain ⟨p,q,rfl⟩ := ha
  exact ⟨diff p,diff q, by rw [diff_t,diff_y,derivative_add,mul_add]⟩

lemma necessary {f g : P}
    (h : Split (t * (f^2).comp y + t^2 * (g^2).comp y)) :
    Split (t * f.comp y) := by
  apply Split.root
  have e := h.differentiate
  rw [pow_comp,pow_comp,derivative_add,derivative_mul,derivative_mul,dt,
    dsq, dsq, dsq, mul_zero,zero_mul,mul_zero,add_zero,add_zero,add_zero] at e
  convert e using 1
  unfold t
  ring

lemma Split.symmetrize {a : P} (h : Split a) :
    ∃ p : P, D p = a + a.comp (X+1) := by
  obtain ⟨p,q,rfl⟩ := h
  refine ⟨p+q,?_⟩
  rw [dadd, add_comp, comp_assoc, comp_assoc, tr, yr]
  unfold D
  ring

lemma no_three : ¬ Split (t * y^3) := by
  intro h
  obtain ⟨p,e⟩ := h.symmetrize
  rw [mul_comp,pow_comp,tr,yr] at e
  apply no_five p
  rw [e]
  unfold t y r
  grind only [two]

lemma no_fifth : ¬ Split (t * y^5) := by
  intro h
  obtain ⟨p,e⟩ := h.symmetrize
  rw [mul_comp,pow_comp,tr,yr] at e
  apply no_five (p + (X^5 + X^6 + X^8))
  rw [dadd,e]
  simp only [D,add_comp,pow_comp,X_comp,t,y,r]
  grind only [two]

lemma even_down (m : ℕ) (h : Split (t * y^(2*m))) : Split (t*y^m) := by
  have e := h.differentiate
  rw [Nat.mul_comm 2 m,pow_mul,derivative_mul,dt,dsq,mul_zero,add_zero] at e
  apply Split.root
  convert e using 1
  unfold t
  ring

lemma split_y (p : P) : Split (p.comp y) :=
  ⟨0,p,by rw [zero_comp,zero_add]⟩

lemma odd_down (m : ℕ) (h : Split (t * y^(2*m+1))) : Split (t^2*y^m) := by
  have e := h.differentiate
  rw [pow_succ y (2*m),Nat.mul_comm 2 m,pow_mul,derivative_mul,dt,derivative_mul,dsq,
    zero_mul,zero_add,dy] at e
  have st : t+y = r := by unfold t y; grind only [two]
  have prod : t*y = r^3 := by unfold t y r; grind only [two]
  have k : Split (r^2 * y^m) := by
    apply Split.root
    have a : (r^2*y^m)^2 =
        r^2 * (X^2 * ((y^m)^2*y) + t * ((y^m)^2*(X+1)^2)) := by
      calc
        _ = (t*y)*(t+y)*(y^m)^2 := by rw [prod,st]; ring
        _ = _ := by unfold t y; ring
    exact a.symm ▸ e
  have ky := split_y (X^2 * X^m)
  rw [mul_comp,pow_comp,pow_comp,X_comp] at ky
  rw [← st,add_pow_char,add_mul] at k
  have z := k.plus ky
  rwa [add_assoc,twice,add_zero] at z

lemma tail_down (m : ℕ) (h : Split (t^2*y^(2*m+1))) : Split (t*y^(m+1)) := by
  have e := h.differentiate
  rw [pow_succ y,Nat.mul_comm 2 m,pow_mul,derivative_mul,dsq,zero_mul,zero_add,
    derivative_mul,dsq,zero_mul,zero_add,dy] at e
  apply Split.root
  convert e using 1
  rw [pow_succ y]
  unfold y
  ring

/-- A mixed monomial with first exponent one can never split once its other
exponent is at least two. Every descent is uniform in the degree of the
hypothetical splitting polynomials. -/
theorem no_power (n : ℕ) (lo : 2 ≤ n) : ¬ Split (t * y^n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro h
    by_cases e : n % 2 = 0
    · by_cases b : n = 2
      · exact no_mixed (b ▸ h)
      have eq : n = 2*(n/2) := by omega
      apply ih (n/2) (by omega) (by omega)
      apply even_down
      rwa [← eq]
    by_cases b : n = 3
    · exact no_three (b ▸ h)
    by_cases c : n = 5
    · exact no_fifth (c ▸ h)
    let m := n / 2
    have eq : n = 2*m+1 := by omega
    have a := odd_down m (eq ▸ h)
    by_cases me : m % 2 = 0
    · apply ih (m/2) (by omega) (by omega)
      apply Split.root
      rw [mul_pow,← pow_mul,Nat.mul_comm (m/2) 2,show 2*(m/2)=m by omega]
      exact a
    · apply ih (m/2 + 1) (by omega) (by omega)
      apply tail_down
      rwa [show 2*(m/2)+1=m by omega]

/-- Coordinates of the powers along the nodal cubic. -/
noncomputable def Q (n : ℕ) := A (n+1) + X * A n

lemma qrec (n : ℕ) :
    Q (n+4) = X^4*Q n + X^2*Q (n+1) + X*Q (n+2) := by
  unfold Q
  rw [show n+4+1 = (n+1)+4 by omega]
  rw [show A (n+4) = X^4 * A n + X^2 * A (n+1) + X * A (n+2) by rfl,
    show A (n+1+4) = X^4 * A (n+1) + X^2 * A (n+2) + X * A (n+3) by rfl]
  ring

lemma power_row (n : ℕ) : ∃ a : P,
    t^n = a.comp y + t*(Q n).comp y + t^2*(A n).comp y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨1,by simp [Q,A]⟩
    | 1 => exact ⟨0,by simp [Q,A]⟩
    | 2 =>
      refine ⟨0,?_⟩
      simp [Q,A,twice]
    | 3 =>
      refine ⟨X^3,?_⟩
      simp only [Q,A,pow_comp,add_comp,mul_comp,X_comp,zero_comp,one_comp]
      convert three using 1
      ring
    | m+4 =>
      obtain ⟨a,ha⟩ := ih m (by omega)
      obtain ⟨b,hb⟩ := ih (m+1) (by omega)
      obtain ⟨c,hc⟩ := ih (m+2) (by omega)
      refine ⟨X^4*a + X^2*b + X*c,?_⟩
      have next : t^(m+4) = y^4*t^m + y^2*t^(m+1) + y*t^(m+2) := by
        rw [pow_add,curve,pow_add,pow_add]
        ring
      rw [next,ha,hb,hc,qrec,
        show A (m+4) = X^4*A m + X^2*A (m+1) + X*A (m+2) by rfl]
      simp only [add_comp,mul_comp,pow_comp,X_comp]
      ring

noncomputable def pairs : Submodule (ZMod 2) (P × P) :=
  Submodule.span (ZMod 2) (Set.range fun n : ℕ => (Q n,A n))

lemma of_pair (z : P × P) (h : z ∈ pairs) :
    Split (t*z.1.comp y + t^2*z.2.comp y) := by
  unfold pairs at h
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨n,rfl⟩ := hw
    obtain ⟨a,ha⟩ := power_row n
    refine ⟨X^n,a,?_⟩
    rw [pow_comp,X_comp,ha]
    dsimp only
    grind only [two]
  | zero => exact ⟨0,0,by simp⟩
  | add x y' _ _ hx hy =>
    simp only [Prod.fst_add,Prod.snd_add,add_comp,mul_add]
    convert hx.plus hy using 1
    ac_rfl
  | smul a z _ h =>
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · exact ⟨0,0,by simp⟩
    · simpa only [one_smul] using h

/-- The stronger repair asking for one lift with a square second coordinate also
fails, uniformly in all exponents n at least two. -/
theorem not_square_pair (n : ℕ) (lo : 2 ≤ n) (c : P) : (X^(2*n),c^2) ∉ pairs := by
  intro h
  have e : Split (t * ((X^n)^2).comp y + t^2 * (c^2).comp y) := by
    have eq : (X^n : P)^2 = X^(2*n) := by rw [← pow_mul, Nat.mul_comm n 2]
    rw [eq]
    exact of_pair (X^(2*n),c^2) h
  have s := necessary (f := X^n) (g := c) e
  rw [pow_comp,X_comp] at s
  exact no_power n lo s

lemma gener (i : ℕ) : (Q i,A i) ∈ pairs := Submodule.subset_span (Set.mem_range_self i)

set_option maxHeartbeats 1000000 in
lemma one_lift : (X^2,(X+X^2)^2) ∈ pairs := by
  have h := pairs.add_mem (pairs.add_mem (pairs.add_mem
    (pairs.add_mem (gener 5) (gener 6)) (gener 7)) (gener 12)) (gener 16)
  convert h using 1
  ext1 <;> simp only [Prod.fst_add,Prod.snd_add,Q,A] <;> grind only [two]

theorem square_pair_iff (n : ℕ) :
    (∃ c : P, (X^(2*n),c^2) ∈ pairs) ↔ n ≤ 1 := by
  constructor
  · rintro ⟨c,h⟩
    by_contra bad
    exact not_square_pair n (by omega) c h
  · intro h
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
    · exact ⟨0,by simpa [Q,A] using gener 1⟩
    · exact ⟨X+X^2,by simpa using one_lift⟩

lemma sixth : ((X^2)^2, A 6) ∈ pairs := by
  have q : Q 6 = (X^2)^2 := by
    norm_num [Q,A]
    grind only [two]
  rw [← q]
  exact Submodule.subset_span (Set.mem_range_self 6)

theorem first_axis (n : ℕ) : (X^n,0) ∈ pairs ↔ n ≤ 1 := by
  constructor
  · intro h
    have s := of_pair (X^n,0) h
    simp only [pow_comp,X_comp,zero_comp,mul_zero,add_zero] at s
    by_contra bad
    exact no_power n (by omega) s
  · intro h
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
    · simpa [Q,A] using gener 1
    · convert pairs.add_mem (gener 3) (gener 4) using 1
      ext1 <;> simp only [Prod.fst_add,Prod.snd_add,Q,A] <;> grind only [two]

lemma Split.swap {a : P} (h : Split a) : Split (a.comp (X+1)) := by
  obtain ⟨p,q,rfl⟩ := h
  refine ⟨q,p,?_⟩
  rw [add_comp,comp_assoc,comp_assoc,tr,yr,add_comm]

theorem second_axis (n : ℕ) : ((0 : P),X^n) ∈ pairs ↔ n = 0 ∨ n = 2 := by
  constructor
  · intro h
    have s := of_pair (0,X^n) h
    simp only [pow_comp,X_comp,zero_comp,mul_zero,zero_add] at s
    by_contra bad
    by_cases e : n = 1
    · have k := s.swap
      rw [e,pow_one,mul_comp,pow_comp,tr,yr,mul_comm] at k
      exact no_mixed k
    by_cases even : n % 2 = 0
    · apply no_power (n/2) (by omega)
      apply Split.root
      rw [mul_pow,← pow_mul,Nat.mul_comm (n/2) 2,show 2*(n/2)=n by omega]
      exact s
    · apply no_power (n/2+1) (by omega)
      apply tail_down
      rwa [show 2*(n/2)+1=n by omega]
  · rintro (rfl|rfl)
    · simpa [Q,A,twice] using gener 2
    · convert pairs.add_mem (gener 6) (gener 8) using 1
      ext1 <;> simp only [Prod.fst_add,Prod.snd_add,Q,A] <;> grind only [two]

/-- For a fixed lift, the possibility of correcting its second coordinate is
independent of which lift was chosen. -/
theorem correct_iff (n : ℕ) (b : P) (hb : (X^(2*n),b) ∈ pairs) :
    (∃ c : P, ((0 : P),b+c^2) ∈ pairs) ↔ n ≤ 1 := by
  rw [← square_pair_iff]
  constructor
  · rintro ⟨c,hc⟩
    have e := pairs.add_mem hb hc
    change ((X^(2*n) : P)+0,b+(b+c^2)) ∈ pairs at e
    rw [add_zero, ← add_assoc, twice, zero_add] at e
    exact ⟨c,e⟩
  · rintro ⟨c,hc⟩
    have e := pairs.add_mem hb hc
    change ((X^(2*n) : P)+X^(2*n),b+c^2) ∈ pairs at e
    rw [twice] at e
    exact ⟨c,e⟩

end NodalSpan

theorem OMA.disproof : ¬ (OMA.R_mo_330240_R1_H1_R2.H2) := by
  intro h
  obtain ⟨c,hc⟩ := h (X^2) (A 6) NodalSpan.sixth
  have hi : ((X^2)^2,A 6) + ((0 : NodalSpan.P),A 6 + c^2) ∈ NodalSpan.pairs :=
    Submodule.add_mem _ NodalSpan.sixth hc
  apply NodalSpan.not_square_pair 2 (by decide) c
  change ((X^2)^2+0,A 6+(A 6+c^2)) ∈ NodalSpan.pairs at hi
  rw [add_zero,← add_assoc,NodalSpan.twice,zero_add,← pow_mul] at hi
  exact hi
