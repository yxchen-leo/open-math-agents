import Mathlib

/-!
# Triangles inscribed in a lobe of a real-rooted polynomial

Source: https://mathoverflow.net/questions/441947
Credit: @strickvl

The global supremum is taken after the affine normalization sending the two
base endpoints to -1 and 1 and the height to 1. An overhanging apex can first
be included in the base by extending the base to its vertical projection.
For the proposed extremizing family the roots defining the lobe stay at ±1
and the inscribed triangle is free to vary.
-/
namespace OMA.S_mo_441947

open Set Filter Polynomial
open scoped Interval Topology Polynomial

noncomputable def shoulder (w s : ℝ) : ℝ := if 0 < w then max 0 (1 - s / w) else 0

noncomputable def ratios : Set ℝ :=
  {r | ∃ (p : ℝ[X]) (a L U : ℝ), p.Splits ∧ a ∈ Icc (-1 : ℝ) 1 ∧ L ≤ -1 ∧ 1 ≤ U ∧
    p.eval L = 0 ∧ p.eval U = 0 ∧ (∀ x ∈ Ioo L U, 0 < p.eval x) ∧ 1 ≤ p.eval a ∧
    (∀ s ∈ Icc 0 (a-L), shoulder (a+1) s ≤ p.eval (a-s)) ∧
    (∀ s ∈ Icc 0 (U-a), shoulder (1-a) s ≤ p.eval (a+s)) ∧
    r = 1 / (∫ x in L..U, p.eval x)}

noncomputable def family (A : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 - x^2) * (1 - (x/A)^2)^n

noncomputable def familyRatios (A : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (l u a h : ℝ), 0 < n ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ family A n ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ family A n ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1:ℝ)..1, family A n x)}

def FullStatement : Prop := sSup ratios < 1 ∧
    Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (sSup ratios))

end OMA.S_mo_441947


-- Credit: @yxchen-leo with Codex (GPT-6).
-- Source: https://mathoverflow.net/questions/441947
-- The affine inclusion and Gaussian approximation use work by other
-- contributors. The comparisons and attributions are detailed below.

/-!
# The sharp triangle-to-lobe area ratio (MO 441947)

For the affine normalization in the statement the supremum is W/J, between
0.895530951208 and 0.895530951210. Here J is the area under the kernel
(1-x²) exp(-D x²) on [-1,1]. The parameter D and the contact point T are
chosen by the two contact equations and the second moment identity.

* For the lower bound, transfer the centered tent from this kernel to the
  polynomial family. The affine change of variables is adapted from
  @bigdegenenergy (#256823). The transfer argument is adapted from
  @para1lel (#261786), building on @ordinarybob (note 2398627).
* Earlier work by Zinc-acetate on even lobes (notes 1020063 and 1021684)
  and the contact analysis of yuka30240 (notes 2510500 to 2510507) helped
  identify the sharp comparison. The proof here directly handles arbitrary
  asymmetric configurations without reducing the number of distinct roots.
* For the upper bound, normalize an inner interval of a lobe and factor the
  polynomial. Its logarithm is a sum of elementary concave functions. Test
  these against a cubic squared times the kernel. A three-node rule, with
  a tangent at the middle node, leads to the bound in `gain_suffices`.
* The central region, which contains equality, uses a quadratic form with
  rigorously bounded remainders. The other regions use the finite cover in
  `Survey`. The kernel checks all bounds and all subdivisions. The data
  contain no assumed values of integrals, derivatives, or minima.

See `Lobe.Dual.compare_lobe` for the bound on a single polynomial and
`Lobe.Dual.sharp_value` for the value of the supremum.
-/

namespace Lobe

open Set Filter Polynomial
open OMA.S_mo_441947 (shoulder ratios family familyRatios)
open scoped Interval Topology Polynomial

/-- Convert an interpolated edge bound into a bound by the truncated shoulder. -/
private lemma shoulder_from_edge {w v : ℝ} {f : ℝ → ℝ}
    (hn : ∀ s ∈ Icc 0 v, 0 ≤ f s) (he : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ f ((1-t)*w)) :
    ∀ s ∈ Icc 0 v, shoulder w s ≤ f s := by
  intro s hs
  by_cases hw : 0 < w
  · rw [shoulder, if_pos hw, max_le_iff]
    refine ⟨hn s hs, ?_⟩
    by_cases hsw : s ≤ w
    · have hdiv0 := div_nonneg hs.1 hw.le
      have hdiv1 : s/w ≤ 1 := (div_le_iff₀ hw).2 (by simpa using hsw)
      have hh := he (1-s/w) ⟨by linarith, by linarith⟩
      have hx : (1-(1-s/w))*w = s := by field_simp; ring
      rwa [hx] at hh
    · have hh : 1 ≤ s/w := (le_div_iff₀ hw).2 (by simpa using (le_of_not_ge hsw))
      exact (sub_nonpos.mpr hh).trans (hn s hs)
  · simpa [shoulder, hw] using hn s hs

/-- Affine normalization places every family triangle among the global competitors. -/
private lemma family_subset {A : ℝ} (hA : 1 < A) : familyRatios A ⊆ ratios := by
  intro r hr
  obtain ⟨n, l, u, a, h, _, hl, hlu, hu, ha, hh, hleft, hright, rfl⟩ := hr
  let d := (u-l)/2
  let m := (l+u)/2
  have hd : 0 < d := by dsimp [d]; linarith
  let L := (-1-m)/d
  let U := (1-m)/d
  let b := (a-m)/d
  have affine_inv (y : ℝ) : d*((y-m)/d)+m = y := by field_simp; ring
  have eL : d*L+m = -1 := affine_inv _
  have eU : d*U+m = 1 := affine_inv _
  have eb : d*b+m = a := affine_inv _
  have el : d*(-1)+m = l := by dsimp [d, m]; ring
  have eu : d*1+m = u := by dsimp [d, m]; ring
  have hmono : StrictMono (fun z : ℝ => d*z+m) :=
    fun _ _ hxy => add_lt_add_left (mul_lt_mul_of_pos_left hxy hd) _
  have hL : L ≤ -1 := hmono.le_iff_le.mp (show d*L+m ≤ d*(-1)+m by rwa [eL, el])
  have hU : 1 ≤ U := hmono.le_iff_le.mp (show d*1+m ≤ d*U+m by rwa [eu, eU])
  have hb : b ∈ Icc (-1 : ℝ) 1 :=
    ⟨hmono.le_iff_le.mp (show d*(-1)+m ≤ d*b+m by rw [el, eb]; exact ha.1),
      hmono.le_iff_le.mp (show d*b+m ≤ d*1+m by rw [eb, eu]; exact ha.2)⟩
  let Q : ℝ[X] := C d * X + C m
  let P : ℝ[X] := (1-X)*(1+X) * ((1-C (1/A)*X)*(1+C (1/A)*X))^n
  let p : ℝ[X] := C (1/h) * P.comp Q
  have hsplits : P.Splits := by
    have hminus (c : ℝ) : (1 - C c * X : ℝ[X]).Splits := by
      apply Splits.of_natDegree_le_one
      compute_degree
    have hplus (c : ℝ) : (1 + C c * X : ℝ[X]).Splits := by
      apply Splits.of_natDegree_le_one
      compute_degree
    have h₁ := (hminus 1).mul (hplus 1)
    simp only [map_one, one_mul] at h₁
    exact h₁.mul (((hminus (1/A)).mul (hplus (1/A))).pow n)
  have hq : Q.natDegree ≤ 1 := by dsimp [Q]; compute_degree
  have hp : p.Splits := (Splits.C _).mul (hsplits.comp_of_natDegree_le_one hq)
  have eP (x : ℝ) : P.eval x = family A n x := by
    simp only [P, family, eval_mul, eval_sub, eval_add, eval_one, eval_C, eval_X, eval_pow]
    have h₁ : (1-x)*(1+x) = 1-x^2 := by ring
    have h₂ : (1-1/A*x)*(1+1/A*x) = 1-(x/A)^2 := by ring
    rw [h₁, h₂]
  have ep (z : ℝ) : p.eval z = family A n (d*z+m)/h := by
    simp only [p, eval_mul, eval_C, eval_comp, eP, Q, eval_add, eval_X]
    ring
  have hAf : 0 < A := by linarith
  have hfactor (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 < 1-(x/A)^2 := by
    have hs : x/A < 1 := (div_lt_iff₀ hAf).2 (by linarith [hx.2])
    have ht : -1 < x/A := (lt_div_iff₀ hAf).2 (by linarith [hx.1])
    nlinarith only [mul_pos (show 0 < 1-x/A by linarith) (show 0 < 1+x/A by linarith)]
  have hf (z : ℝ) (hz : z ∈ Icc L U) : 0 ≤ p.eval z := by
    have hxl : -1 ≤ d*z+m := eL ▸ hmono.monotone hz.1
    have hxu : d*z+m ≤ 1 := eU ▸ hmono.monotone hz.2
    have hnon : 0 ≤ 1-(d*z+m)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1-(d*z+m) by linarith)
        (show 0 ≤ 1+(d*z+m) by linarith)]
    rw [ep, family]
    exact div_nonneg (mul_nonneg hnon (pow_nonneg (hfactor _ ⟨hxl, hxu⟩).le _)) hh.le
  have hevalL : p.eval L = 0 := by rw [ep, eL]; simp [family]
  have hevalU : p.eval U = 0 := by rw [ep, eU]; simp [family]
  refine ⟨p, b, L, U, hp, hb, hL, hU, hevalL, hevalU, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hxl : -1 < d*z+m := eL ▸ hmono hz.1
    have hxu : d*z+m < 1 := eU ▸ hmono hz.2
    have hpos : 0 < 1-(d*z+m)^2 := by
      nlinarith only [mul_pos (show 0 < 1-(d*z+m) by linarith)
        (show 0 < 1+(d*z+m) by linarith)]
    rw [ep, family]
    exact div_pos (mul_pos hpos (pow_pos (hfactor _ ⟨hxl.le, hxu.le⟩) _)) hh
  · rw [ep, eb, le_div_iff₀ hh]
    simpa using hleft 1 ⟨by norm_num, le_rfl⟩
  · apply shoulder_from_edge (f := fun s => p.eval (b-s))
    · intro s hs
      exact hf _ ⟨by linarith [hs.2], by linarith [hb.2, hU, hs.1]⟩
    · intro t ht
      have e : d*(b-(1-t)*(b+1))+m = (1-t)*l+t*a := by
        calc
          _ = (1-t)*(d*(-1)+m)+t*(d*b+m) := by ring
          _ = _ := by rw [el, eb]
      simpa only [ep, e, le_div_iff₀ hh] using hleft t ht
  · apply shoulder_from_edge (f := fun s => p.eval (b+s))
    · intro s hs
      exact hf _ ⟨by linarith [hs.1, hb.1, hL], by linarith [hs.2]⟩
    · intro t ht
      have e : d*(b+(1-t)*(1-b))+m = (1-t)*u+t*a := by
        calc
          _ = (1-t)*(d*1+m)+t*(d*b+m) := by ring
          _ = _ := by rw [eu, eb]
      simpa only [ep, e, le_div_iff₀ hh] using hright t ht
  · simp_rw [ep]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_mul_add (family A n) hd.ne' m, eL, eU, smul_eq_mul]
    rw [show (u-l)*h/2 = d*h by dsimp [d]; ring]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
    ring

end Lobe

-- Adapted from @para1lel, PR #261786.
namespace Lobe.Convergence
-- Step mo-441947.R2.H4
-- Credit: @para1lel
-- Thanks to @ordinarybob (note #2398627) for the two-sided exponential comparison.

open Set Filter intervalIntegral OMA.S_mo_441947
open scoped Topology

private noncomputable def area (f : ℝ → ℝ) := ∫ x in (-1:ℝ)..1, f x
private def Cap (f : ℝ → ℝ) := Continuous f ∧ ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ f x
private def Triangle (f : ℝ → ℝ) (r l u a h : ℝ) :=
  -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
  (∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
  (∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
  r = ((u-l)*h/2)/area f

private noncomputable def bell (c x : ℝ) := (1-x^2)*Real.exp (-c*x^2)
private def G : Set ℝ := {r | ∃ c l u a h : ℝ, 0 ≤ c ∧ Triangle (bell c) r l u a h}

private lemma area_subinterval {f : ℝ → ℝ} (hf : Cap f) {l u : ℝ}
    (hl : -1 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) : (∫ x in l..u, f x) ≤ area f := by
  have hi : 0 ≤ ∫ x in (-1:ℝ)..l, f x :=
    integral_nonneg hl fun x hx => hf.2 x ⟨hx.1,hx.2.trans (hlu.trans hu)⟩
  have hj : 0 ≤ ∫ x in u..1, f x :=
    integral_nonneg hu fun x hx => hf.2 x ⟨(hl.trans hlu).trans hx.1,hx.2⟩
  unfold area
  rw [← integral_add_adjacent_intervals (hf.1.intervalIntegrable (-1) u)
      (hf.1.intervalIntegrable u 1),
    ← integral_add_adjacent_intervals (hf.1.intervalIntegrable (-1) l)
      (hf.1.intervalIntegrable l u)]
  linarith only [hi,hj]

private lemma area_triangle {f : ℝ → ℝ} (hf : Cap f) {r l u a h : ℝ}
    (ht : Triangle f r l u a h) : 0 < area f ∧ r ≤ 1 := by
  obtain ⟨hl,hlu,hu,ha,hh,hL,hU,rfl⟩ := ht
  have edge (b : ℝ) (he : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*b+t*a)) :
      h/2 ≤ ∫ t in (0:ℝ)..1, f ((a-b)*t+b) := by
    have ht : h/2 = ∫ t in (0:ℝ)..1, t*h := by
      rw [integral_mul_const h (fun t : ℝ => t), integral_id]; ring
    rw [ht]
    apply integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((hf.1.comp (by fun_prop : Continuous (fun t => (a-b)*t+b))).intervalIntegrable _ _)
    intro t hm
    rw [Function.comp_apply, show (a-b)*t+b = (1-t)*b+t*a by ring]
    exact he t hm
  have eq (b : ℝ) : (a-b)*(∫ t in (0:ℝ)..1, f ((a-b)*t+b)) = ∫ x in b..a, f x := by
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
      (smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1) f (a-b) b)
  have le := mul_le_mul_of_nonneg_left (edge l hL) (sub_nonneg.mpr ha.1)
  have ge := mul_le_mul_of_nonpos_left (edge u hU) (sub_nonpos.mpr ha.2)
  rw [eq] at le
  rw [eq, integral_symm a u] at ge
  have ha' : (u-l)*h/2 ≤ area f := by
    apply le_trans _ (area_subinterval hf hl hlu.le hu)
    rw [← integral_add_adjacent_intervals (hf.1.intervalIntegrable l a) (hf.1.intervalIntegrable a u)]
    linarith only [le,ge]
  have hp := lt_of_lt_of_le (show 0 < (u-l)*h/2 by positivity) ha'
  exact ⟨hp, (div_le_one hp).mpr ha'⟩

/-- Horizontally and vertically rescale the same triangle. The area comparison
accounts separately for the changing denominator of the ratio. -/
private lemma transfer {f g : ℝ → ℝ} (hf : Cap f) (hg : Cap g) {r l u a h : ℝ}
    (ht : Triangle f r l u a h) {d m k : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hm : 0 < m) (hc : ∀ x ∈ Icc (-1:ℝ) 1, m*f x ≤ g (d*x))
    (hi : k*area g ≤ area f) :
    ∃ s, Triangle g s (d*l) (d*u) (d*a) (m*h) ∧ d*m*k*r ≤ s := by
  have hf₀ := (area_triangle hf ht).1
  obtain ⟨hl,hlu,hu,ha,hh,hL,hU,rfl⟩ := ht
  have edge (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1)
      (he : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*b+t*a)) :
      ∀ t ∈ Icc (0:ℝ) 1, t*(m*h) ≤ g ((1-t)*(d*b)+t*(d*a)) := by
    intro t ht
    have hx : (1-t)*b+t*a ∈ Icc (-1:ℝ) 1 :=
      convex_Icc (𝕜 := ℝ) _ _ hb ⟨hl.trans ha.1,ha.2.trans hu⟩
        (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [show (1-t)*(d*b)+t*(d*a) = d*((1-t)*b+t*a) by ring,
      show t*(m*h) = m*(t*h) by ring]
    exact (mul_le_mul_of_nonneg_left (he t ht) hm.le).trans (hc _ hx)
  have hs : Triangle g (((d*u-d*l)*(m*h)/2)/area g) (d*l) (d*u) (d*a) (m*h) := by
    refine ⟨?_, mul_lt_mul_of_pos_left hlu hd, ?_,
      ⟨mul_le_mul_of_nonneg_left ha.1 hd.le,mul_le_mul_of_nonneg_left ha.2 hd.le⟩,
      mul_pos hm hh, edge l ⟨hl,hlu.le.trans hu⟩ hL, edge u ⟨hl.trans hlu.le,hu⟩ hU, rfl⟩
    · linarith only [mul_le_mul_of_nonneg_left hl hd.le,hd₁]
    · linarith only [mul_le_mul_of_nonneg_left hu hd.le,hd₁]
  refine ⟨_,hs,?_⟩
  have hg₀ := (area_triangle hg hs).1
  rw [← mul_div_assoc, div_le_div_iff₀ hf₀ hg₀]
  have hp : 0 ≤ d*m*((u-l)*h/2) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hi hp]

private lemma sq_le_one' {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : x^2 ≤ 1 := by
  nlinarith [hx.1,hx.2]

private lemma bell_cap (c : ℝ) : Cap (bell c) := by
  refine ⟨by unfold bell; fun_prop, fun x hx => ?_⟩
  exact mul_nonneg (sub_nonneg.mpr (sq_le_one' hx)) (Real.exp_pos _).le

private lemma family_cap {A : ℝ} (hA : 1 < A) (n : ℕ) : Cap (family A n) := by
  refine ⟨by unfold family; fun_prop, fun x hx => ?_⟩
  have ha : 0 < A := by linarith
  have hn : (x/A)^2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    nlinarith [sq_le_one' hx]
  exact mul_nonneg (sub_nonneg.mpr (sq_le_one' hx)) (pow_nonneg (sub_nonneg.mpr hn) _)

private lemma scaled_exp {w d : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d) (hw₁ : w ≤ 1-d) :
    Real.exp (-w) ≤ 1-d^2*w := by
  have hd₁ : d ≤ 1 := by linarith
  have hd₂ : d^2 ≤ d := by nlinarith
  have hprod : d^2*(w+1) ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hd₂ (by linarith : 0 ≤ w+1),
      mul_le_mul_of_nonneg_left hw₁ hd, sq_nonneg (1-d)]
  rw [Real.exp_neg, ← one_div]
  apply (one_div_le_one_div_of_le (by linarith : 0 < w+1) (Real.add_one_le_exp w)).trans
  rw [div_le_iff₀ (by linarith : 0 < w+1)]
  nlinarith only [mul_le_mul_of_nonneg_left hprod hw]

private noncomputable def scale (A : ℝ) := 1-1/A^2

private lemma scale_bounds {A : ℝ} (hA : 1 < A) : 0 < scale A ∧ scale A ≤ 1 := by
  have ha : 0 < A := by linarith
  unfold scale
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith)),
    sub_le_self _ (by positivity)⟩

/-- Both inequalities are uniform in the exponent n. -/
private lemma sandwich {A : ℝ} (hA : 1 < A) (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    family A n x ≤ bell (n/A^2) x ∧ bell (n/A^2) x ≤ family A n (scale A*x) := by
  have ha : 0 < A := by linarith
  have hd := scale_bounds hA
  have hw : (x/A)^2 ≤ 1-scale A := by
    unfold scale
    rw [sub_sub_cancel, div_pow]
    exact div_le_div_of_nonneg_right (sq_le_one' hx) (sq_nonneg _)
  have he : Real.exp (-((n:ℝ)/A^2)*x^2) = Real.exp (-((x/A)^2)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hx₀ := sub_nonneg.mpr (sq_le_one' hx)
  unfold family bell
  rw [he]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hx₀
    apply pow_le_pow_left₀ (by linarith [hd.1]) _
    linarith only [Real.add_one_le_exp (-((x/A)^2))]
  · have hs := scaled_exp (sq_nonneg (x/A)) hd.1.le hw
    rw [mul_div_assoc, mul_pow (scale A) (x/A)]
    have h1 : (scale A*x)^2 ≤ x^2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hd.1,hd.2])
    exact mul_le_mul (sub_le_sub_left h1 1) (pow_le_pow_left₀ (Real.exp_pos _).le hs n)
      (by positivity) (hx₀.trans (sub_le_sub_left h1 1))

/-- Round upwards, including at zero. The exponent error costs at most a factor
`scale A` in height, independently of the Gaussian parameter. -/
private lemma rounded {c A : ℝ} (hc : 0 ≤ c) (hA : 1 < A) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ Icc (-1:ℝ) 1,
      family A n x ≤ bell c x ∧ scale A*bell c x ≤ family A n (scale A*x) := by
  have hA₂ : 0 < A^2 := by
    have : 0 < A := by linarith
    positivity
  let n := ⌊c*A^2⌋₊ + 1
  have hn : (n:ℝ) = (⌊c*A^2⌋₊:ℝ)+1 := by simp [n]
  have hlo : c ≤ (n:ℝ)/A^2 := by
    rw [le_div_iff₀ hA₂, hn]
    exact (Nat.lt_floor_add_one _).le
  have hhi : (n:ℝ)/A^2 ≤ c+1/A^2 := by
    rw [div_le_iff₀ hA₂, add_mul, div_mul_cancel₀ _ hA₂.ne', hn]
    exact add_le_add_left (Nat.floor_le (mul_nonneg hc hA₂.le)) _
  refine ⟨n,Nat.succ_pos _,?_⟩
  intro x hx
  obtain ⟨h₁,h₂⟩ := sandwich hA n hx
  have hx' := sub_nonneg.mpr (sq_le_one' hx)
  constructor
  · apply h₁.trans
    apply mul_le_mul_of_nonneg_left _ hx'
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlo) (sq_nonneg x))
  · apply le_trans _ h₂
    unfold bell
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hx'
    have he : scale A ≤ Real.exp (-(1/A^2)) := by
      unfold scale
      linarith only [Real.add_one_le_exp (-(1/A^2))]
    apply (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans
    rw [← Real.exp_add, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_right hhi (sq_nonneg x)
    have hx₁ := mul_le_mul_of_nonneg_left (sq_le_one' hx) (by positivity : 0 ≤ 1/A^2)
    linarith only [hmul,hx₁]

private lemma from_gaussian {A r : ℝ} (hA : 1 < A) (hr : r ∈ G) :
    ∃ s ∈ familyRatios A, (scale A)^2*r ≤ s := by
  obtain ⟨c,l,u,a,h,hc,ht⟩ := hr
  obtain ⟨n,hn,hw⟩ := rounded hc hA
  have hf := family_cap hA n
  have hg := bell_cap c
  have hi : 1*area (family A n) ≤ area (bell c) := by
    rw [one_mul]
    exact integral_mono_on (by norm_num) (hf.1.intervalIntegrable _ _) (hg.1.intervalIntegrable _ _)
      (fun _ hx => (hw _ hx).1)
  obtain ⟨hd,hd₁⟩ := scale_bounds hA
  obtain ⟨s,hs,hle⟩ := transfer hg hf ht hd hd₁ hd (fun _ hx => (hw _ hx).2) hi
  exact ⟨s,⟨n,_,_,_,_,hn,hs⟩,by simpa only [sq,mul_one] using hle⟩

end Lobe.Convergence

/-! Proof by testing the logarithm against a polynomially weighted Gaussian.
Only elementary operations on natural numbers are needed for the finite checks.
An enclosure stores the positive and negative parts of a centre and an absolute
error, all in the same fixed units. -/
noncomputable section
namespace Lobe.Dual
open Set Real Polynomial MeasureTheory
open scoped Interval Topology

def unitN : ℕ := 100000000000000000000000000000000000000000000000000
lemma unitNpos : (0:ℝ) < unitN := by norm_num [unitN]

structure V where
  p : ℕ
  q : ℕ
  r : ℕ
  ok : Bool
  v : ℝ
  sound : ok → |v * unitN - (p - (q:ℝ))| ≤ r

namespace V

def num (n : ℕ) : V :=
  ⟨Nat.mul n unitN,0,0,true,n,by intro; simp [Nat.mul_eq]⟩
instance (n : ℕ) : OfNat V n := ⟨num n⟩

def neg (a : V) : V := ⟨a.q,a.p,a.r,a.ok,-a.v,by
  intro h
  rw [show -a.v * unitN - (a.q-(a.p:ℝ)) = -(a.v * unitN - (a.p - (a.q:ℝ))) by ring,
      abs_neg]
  exact a.sound h⟩
instance : Neg V := ⟨neg⟩

def tight (a : V) : V :=
 ⟨Nat.sub a.p a.q,Nat.sub a.q a.p,a.r,a.ok,a.v,by
   intro h
   have e : ((a.p - a.q:ℕ):ℝ) - ↑(a.q - a.p) = (a.p:ℝ) - a.q := by
     rcases le_total a.p a.q with hh|hh <;>
       simp [Nat.sub_eq_zero_of_le hh,Nat.cast_sub hh]
   rw [Nat.sub_eq,Nat.sub_eq,e]
   exact a.sound h⟩
@[simp] lemma tight_v (a : V) : a.tight.v = a.v := rfl

def add (a b : V) : V :=
  tight ⟨Nat.add a.p b.p,Nat.add a.q b.q,Nat.add a.r b.r,a.ok && b.ok,a.v+b.v,by
    intro h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
    simp only [Nat.add_eq,Nat.cast_add]
    rw [show (a.v+b.v) * unitN - ((a.p:ℝ)+b.p - (a.q+b.q : ℝ)) =
        (a.v * unitN - (a.p - (a.q:ℝ))) + (b.v * unitN - (b.p - (b.q:ℝ))) by ring]
    exact (abs_add_le _ _).trans (add_le_add (a.sound ha) (b.sound hb))⟩
instance : Add V := ⟨add⟩
instance : Sub V := ⟨fun a b => a + -b⟩

@[simp] lemma num_v (n : ℕ) : (num n).v = n := rfl
@[simp] lemma nat_v (n : ℕ) : (OfNat.ofNat n : V).v = n := rfl
@[simp] lemma neg_v (a : V) : (-a).v = -a.v := rfl
@[simp] lemma add_v (a b : V) : (a+b).v = a.v+b.v := rfl
@[simp] lemma sub_v (a b : V) : (a-b).v = a.v-b.v := rfl

lemma quotb (n d : ℕ) (h : 0 < (d:ℝ)) :
    ↑(n/d) * (d:ℝ) ≤ n ∧ (n:ℝ) ≤ (↑(n/d)+1) * d := by
  have hd : 0 < d := by exact_mod_cast h
  constructor
  · exact_mod_cast Nat.div_mul_le_self n d
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ n hd).le

lemma div_eq' (x y : ℕ) : Nat.div x y = x / y := rfl
lemma abs_pq (p q : ℕ) : |(p:ℝ)-q| ≤ (p:ℝ)+q := by
  simpa using abs_sub (p:ℝ) (q:ℝ)

set_option maxHeartbeats 800000 in
def mul (a b : V) : V :=
 ⟨Nat.div (Nat.add (Nat.mul a.p b.p) (Nat.mul a.q b.q)) unitN,
  Nat.div (Nat.add (Nat.mul a.p b.q) (Nat.mul a.q b.p)) unitN,
  Nat.add (Nat.div (Nat.add (Nat.mul (Nat.add (Nat.add a.p a.q) a.r) b.r)
    (Nat.mul (Nat.add b.p b.q) a.r)) unitN) 2,
  a.ok && b.ok,a.v*b.v,by
    intro h
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
    have hai := a.sound ha
    have hbi := b.sound hb
    have hx : |a.v * unitN| ≤ (a.p:ℝ) + a.q + a.r := by
      linarith [abs_sub_abs_le_abs_sub (a.v*unitN) ((a.p:ℝ)-a.q), abs_pq a.p a.q]
    have hc := mul_le_mul hx hbi (abs_nonneg _) (by positivity)
    have hd := mul_le_mul (abs_pq b.p b.q) hai (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hc hd
    have he := (abs_add_le _ _).trans (add_le_add hc hd)
    have hp := quotb (a.p*b.p+a.q*b.q) unitN unitNpos
    have hq := quotb (a.p*b.q+a.q*b.p) unitN unitNpos
    have hr := (quotb ((a.p+a.q+a.r)*b.r+(b.p+b.q)*a.r) unitN unitNpos).2
    simp only [div_eq',Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp hq hr ⊢
    rw [abs_le] at he ⊢
    constructor
    · apply le_of_mul_le_mul_right _ unitNpos
      linear_combination hp.1 + hq.2 + hr + he.1
    · apply le_of_mul_le_mul_right _ unitNpos
      linear_combination hp.2 + hq.1 + hr + he.2⟩
instance : Mul V := ⟨mul⟩
@[simp] lemma mul_v (a b : V) : (a*b).v = a.v*b.v := rfl

def good (a : V) : Bool := a.ok && Nat.ble (Nat.add a.q a.r) a.p
def pos (a : V) : Bool := a.ok && Nat.blt (Nat.add a.q a.r) a.p
lemma good_spec {a : V} (h : a.good) : 0 ≤ a.v := by
  simp only [good,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq] at h
  have h₁ : (a.q:ℝ)+a.r ≤ a.p := by exact_mod_cast h.2
  apply nonneg_of_mul_nonneg_left _ unitNpos
  linarith [(abs_le.mp (a.sound h.1)).1]

lemma pos_spec {a : V} (h : a.pos) : 0 < a.v := by
  simp only [pos,Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at h
  have h₁ : (a.q:ℝ)+a.r < a.p := by exact_mod_cast h.2
  apply pos_of_mul_pos_left _ unitNpos.le
  linarith [(abs_le.mp (a.sound h.1)).1]

def below (a b : V) : Bool := (b-a).good
def lt (a b : V) : Bool := (b-a).pos
lemma le_of {a b : V} (h : a.below b) : a.v ≤ b.v := sub_nonneg.mp (good_spec h)
lemma lt_of {a b : V} (h : a.lt b) : a.v < b.v := sub_pos.mp (pos_spec h)

def lo (a : V) := Nat.sub a.p (Nat.add a.q a.r)
def hi (a : V) := Nat.sub (Nat.add a.p a.r) a.q
lemma bounds {a : V} (h : a.pos) : (0:ℝ) < a.lo ∧
    (a.lo:ℝ) ≤ a.v * unitN ∧ a.v * unitN ≤ a.hi := by
  simp only [pos,Bool.and_eq_true,Nat.blt_eq,Nat.add_eq] at h
  have hs := abs_le.mp (a.sound h.1)
  have hq : a.q ≤ a.p + a.r := by omega
  simp only [lo,hi,Nat.add_eq,Nat.sub_eq,Nat.cast_sub h.2.le,Nat.cast_sub hq,Nat.cast_add]
  have ht : (a.q:ℝ)+a.r < a.p := by exact_mod_cast h.2
  exact ⟨by linarith,by linarith,by linarith⟩

def quotN (n : ℕ) := Nat.div (Nat.mul unitN unitN) n
def radN (l h : ℕ) := Nat.add (Nat.div (Nat.sub h l) 2) 2
lemma radN_hi (l h : ℕ) : (h:ℝ)+1 ≤ (l:ℝ) + 2 * ↑(radN l h) := by
  have : h+1 ≤ l+2*radN l h := by
    simp only [radN,Nat.add_eq,Nat.sub_eq,div_eq']
    omega
  exact_mod_cast this

def inv (a : V) : V :=
 ⟨Nat.add (quotN a.hi) (radN (quotN a.hi) (quotN a.lo)),0,radN (quotN a.hi) (quotN a.lo),
   a.pos,a.v⁻¹,by
   intro h
   have ha := pos_spec h
   obtain ⟨hl,hx,hy⟩ := bounds h
   have hu : (0:ℝ) < a.hi := hl.trans_le (hx.trans hy)
   have hs := unitNpos
   have aux : (quotN a.hi:ℝ) ≤ a.v⁻¹ * unitN := by
     have he := (quotb (unitN*unitN) a.hi hu).1
     rw [Nat.cast_mul] at he
     rw [inv_mul_eq_div, le_div_iff₀ ha]
     apply le_of_mul_le_mul_right _ hs
     rw [mul_assoc]
     exact (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)).trans he
   have aub : a.v⁻¹ * unitN ≤ (quotN a.lo:ℝ)+1 := by
     have he := (quotb (unitN*unitN) a.lo hl).2
     rw [Nat.cast_mul] at he
     rw [inv_mul_eq_div,div_le_iff₀ ha]
     apply le_of_mul_le_mul_right _ hs
     rw [mul_assoc]
     exact he.trans (mul_le_mul_of_nonneg_left hx (by positivity))
   simp only [Nat.add_eq,Nat.cast_add,Nat.cast_zero,sub_zero,abs_le]
   constructor
   · linarith
   · linarith [radN_hi (quotN a.hi) (quotN a.lo)]⟩
instance : Inv V := ⟨inv⟩
instance : Div V := ⟨fun a b => a * b⁻¹⟩
@[simp] lemma inv_v (a : V) : (a⁻¹).v = a.v⁻¹ := rfl
@[simp] lemma div_v (a b : V) : (a/b).v = a.v/b.v := by
  change a.v*b.v⁻¹ = _
  exact (div_eq_mul_inv ..).symm

def blur (a : V) (r : ℕ) (z : ℝ) (h : a.ok → |(z-a.v)*unitN| ≤ r) : V :=
 ⟨a.p,a.q,Nat.add a.r r,a.ok,z,by
   intro hok
   simp only [Nat.add_eq,Nat.cast_add]
   rw [show z * unitN - (a.p-(a.q:ℝ)) =
      a.v * unitN - (a.p-(a.q:ℝ)) + (z-a.v)*unitN by ring]
   exact (abs_add_le _ _).trans (add_le_add (a.sound hok) (h hok))⟩

@[simp] lemma zero_v : (0 : V).v = 0 := Nat.cast_zero
@[simp] lemma one_v : (1 : V).v = 1 := Nat.cast_one
def restrict (a : V) (b : Bool) : V :=
 ⟨a.p,a.q,a.r,b && a.ok,a.v,fun h => a.sound ((Bool.and_eq_true ..).mp h).2⟩

def atpol (z : V) (i : ℕ) : ℕ → V
 | 0 => 0
 | n+1 => (num (2*i+1))⁻¹ + z * atpol z (i+1) n

lemma atpol_eq (z : V) (i n : ℕ) :
    (atpol z i n).v = ∑ j ∈ Finset.range n, z.v^j/(2*((i:ℝ)+j)+1) := by
  induction n generalizing i with
  | zero => simp [atpol]
  | succ n ih =>
    rw [atpol,Finset.sum_range_succ',add_v,mul_v,ih,inv_v,num_v]
    push_cast
    rw [Finset.mul_sum,add_comm]
    simp only [add_zero,pow_zero,one_div]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ',mul_div_assoc]
    ring

def atval (x : V) (n : ℕ) : V := 2*x*atpol (x*x) 0 n

lemma atval_eq (x : V) (n : ℕ) :
    (atval x n).v = 2 * ∑ i ∈ Finset.range n, x.v^(2*i+1)/(2*(i:ℝ)+1) := by
  simp only [atval,mul_v,atpol_eq,Nat.cast_zero,zero_add]
  rw [mul_assoc,Finset.mul_sum (s := Finset.range n) (a := x.v)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_succ',pow_mul, sq,mul_div_assoc]

lemma atbound (z : ℝ) (hz : |z| < 1) (n : ℕ) :
    |Real.log ((1+z)/(1-z)) - 2 * ∑ i ∈ Finset.range n, z^(2*i+1)/(2*(i:ℝ)+1)| ≤
    2 * (|z|^(2*n+1)/(1-|z|^2)) := by
  have hp := Real.log_div_le_sum_range_add (abs_nonneg z) hz n
  have hm := Real.sum_range_le_log_div (abs_nonneg z) hz n
  have hn : 0 ≤ |z|^(2*n+1)/(1-|z|^2) :=
    div_nonneg (by positivity) (sub_nonneg.mpr (by nlinarith [abs_nonneg z]))
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h] at hp hm hn ⊢
    rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_nonpos h] at hp hm hn ⊢
    have he : (1+ -z)/(1- -z) = ((1+z)/(1-z))⁻¹ := by rw [inv_div]; simp [sub_eq_add_neg]
    simp only [he,Real.log_inv,odd_two_mul_add_one _ |>.neg_pow,neg_div,
      Finset.sum_neg_distrib] at hp hm hn ⊢
    rw [abs_le]
    constructor <;> linarith

@[simp] lemma v2 : (2:V).v = 2 := Nat.cast_ofNat
@[simp] lemma v3 : (3:V).v = 3 := Nat.cast_ofNat
@[simp] lemma v4 : (4:V).v = 4 := Nat.cast_ofNat
@[simp] lemma v5 : (5:V).v = 5 := Nat.cast_ofNat
def ln2 : V :=
 (atval (1/3) 31).blur 10000000000000000000000 (Real.log 2) (by
   intro _
   rw [atval_eq]
   have h := atbound (1/3) (by norm_num) 31
   simp only [div_v,one_v,v3,Nat.cast_ofNat]
   rw [abs_mul,abs_of_pos unitNpos]
   rw [show (1+(1:ℝ)/3)/(1-1/3)=2 by norm_num] at h
   apply (mul_le_mul_of_nonneg_right h unitNpos.le).trans
   norm_num [unitN])

def scaleIdx (x : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => if Nat.ble (Nat.mul 14 unitN) (Nat.mul 5 x) then 0 else
   Nat.add 1 (scaleIdx (Nat.mul 2 x) n)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 800000 in
def lnAux (a : V) (k : ℕ) : V :=
 let b := num (2^k) * a
 let t := (b-4)/(b+4)
 let c := atval t 10 + (2 - num k)*ln2
 let r := c.restrict (a.pos && (5*t).below 1 && (-1 : V).below (5*t))
 r.blur 500000000000000000000000000000000000 (Real.log a.v) (by
   intro h
   simp only [r,restrict,Bool.and_eq_true] at h
   have ha := pos_spec h.1.1.1
   have hp := le_of h.1.1.2
   have hm := le_of h.1.2
   simp only [mul_v,v5,one_v,neg_v] at hp hm
   have hx : |t.v| ≤ 1/5 := abs_le.mpr ⟨by linarith,by linarith⟩
   have ht := atbound t.v (hx.trans_lt (by norm_num)) 10
   have hb : b.v = 2^k*a.v := by simp [b]
   have hr : 0 < b.v := by rw [hb]; positivity
   have ht1 : (1+t.v)/(1-t.v) = b.v/4 := by
     have he : t.v = (b.v-4)/(b.v+4) := by simp [t]
     rw [he,div_eq_div_iff]
     · field_simp
       ring
     · have := (abs_le.mp hx).2
       rw [he] at this
       linarith
     · norm_num
   rw [ht1,hb,Real.log_div (by positivity) (by norm_num),Real.log_mul (by positivity) ha.ne',
     Real.log_pow,show Real.log 4 = 2 * Real.log 2 by
       have hh := Real.log_pow (2:ℝ) 2; norm_num at hh; exact hh] at ht
   have hc : ln2.v = Real.log 2 := rfl
   change |(Real.log a.v - c.v)*unitN| ≤ _
   simp only [c,add_v,mul_v,num_v,sub_v,v2,Nat.cast_ofNat,hc,atval_eq]
   rw [abs_mul,abs_of_pos unitNpos]
   apply le_trans (b := 2 * ((1/5:ℝ)^(2*10+1)/(1-(1/5:ℝ)^2)) * unitN)
   · apply mul_le_mul_of_nonneg_right _ unitNpos.le
     have he := ht.trans (mul_le_mul_of_nonneg_left (div_le_div₀
       (by positivity : (0:ℝ) ≤ (1/5:ℝ)^(2*10+1)) (pow_le_pow_left₀ (abs_nonneg _) hx (2*10+1))
       (show (0:ℝ) < 1 - (1/5:ℝ)^2 by norm_num)
       (sub_le_sub_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) 1)) (by norm_num))
     rw [abs_le] at he ⊢
     constructor <;> linarith only [he]
   · norm_num [unitN])

def ln (a : V) : V := lnAux a (scaleIdx a.lo 14)
@[simp] lemma ln_v (a : V) : a.ln.v = Real.log a.v := rfl

def pow (a : V) : ℕ → V
 | 0 => 1
 | n+1 => (pow a n) * a
instance : Pow V ℕ := ⟨pow⟩
@[simp] lemma pow_v (a : V) (n : ℕ) : (a^n).v = a.v^n := by
  change (pow a n).v = _
  induction n with
  | zero => simp [pow]
  | succ n ih => simp only [pow,mul_v,ih,pow_succ]

def sum (f : ℕ → V) : ℕ → V
 | 0 => 0
 | n+1 => sum f n + f n

@[simp] lemma sum_v (f : ℕ → V) (n : ℕ) :
    (sum f n).v = ∑ i ∈ Finset.range n, (f i).v := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum,add_v,ih,Finset.sum_range_succ]

lemma expB {x : ℝ} (h : |x| ≤ 2) :
    |Real.exp x - ∑ i ∈ Finset.range 36, x^i/(i.factorial:ℝ)| ≤ 1/10^29 := by
  have hx : ‖(x:ℂ)‖ / ↑(36:ℕ).succ ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    norm_num
    linarith
  have he := Complex.exp_bound' hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_sum,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  apply he.trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 36)
      (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 2)).trans
  norm_num [Nat.factorial]

def exp (a : V) : V :=
 let c := sum (fun i => a^i/num i.factorial) 36
 (c.restrict ((-2 : V).below a && a.below 2)).blur 1000000000000000000000
   (Real.exp a.v) (by
     intro h
     simp only [restrict,Bool.and_eq_true] at h
     have he := expB (show |a.v| ≤ 2 from abs_le.mpr (by
       simpa using And.intro (le_of h.1.1) (le_of h.1.2)))
     change |(Real.exp a.v - c.v)*unitN| ≤ _
     simp only [c,sum_v,pow_v,div_v,num_v,abs_mul,abs_of_pos unitNpos]
     exact (mul_le_mul_of_nonneg_right he unitNpos.le).trans (by norm_num [unitN]))
@[simp] lemma exp_v (a : V) : a.exp.v = Real.exp a.v := rfl

end V
open intervalIntegral

def pw (i : ℕ) := ∫ x : ℝ in (-1)..1, x^i
def lw (i : ℕ) := ∫ x : ℝ in (-1)..1, x^i*Real.log (1+x)

lemma intLog : IntervalIntegrable (fun x : ℝ => Real.log (1+x)) volume (-1) 1 := by
  convert! (intervalIntegrable_log' (a:=0) (b:=2)).comp_add_left 1 using 1 <;> norm_num

lemma intLw (i : ℕ) : IntervalIntegrable (fun x : ℝ => x^i*Real.log (1+x)) volume (-1) 1 :=
  intLog.continuousOn_mul (by fun_prop)

lemma logprim {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun t : ℝ => (1+t)*Real.log (1+t)) (Real.log (1+x)+1) x := by
  have ht := (Real.hasDerivAt_mul_log (by linarith [hx.1] : 1+x ≠ 0)).comp x
      ((hasDerivAt_id' x).const_add 1)
  simpa [Function.comp_def] using ht

lemma lw_zero : lw 0 = 2*Real.log 2-2 := by
  have h := integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
    (Real.continuous_mul_log.comp (show Continuous (fun x : ℝ => 1+x) by fun_prop)).continuousOn
    (fun _ hx => logprim hx) (intLog.add (intervalIntegrable_const (c:=(1:ℝ))))
  rw [integral_add intLog intervalIntegrable_const,intervalIntegral.integral_const] at h
  simp only [Function.comp_apply,smul_eq_mul,mul_one,show (1:ℝ) - -1 = 2 by norm_num,
    show (1:ℝ)+1=2 by norm_num,add_neg_cancel,zero_mul,sub_zero] at h
  simp only [lw,pow_zero,one_mul]
  linarith

lemma lw_succ (n : ℕ) : lw (n+1) =
    (2*Real.log 2 - ((n:ℝ)+1)*lw n - pw (n+1))/((n:ℝ)+2) := by
  have hu : IntervalIntegrable (fun x : ℝ => x^(n+1)) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi : IntervalIntegrable (fun x : ℝ => (n+1:ℝ)*x^n) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hd : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt (fun t : ℝ => t^(n+1)) ((n+1:ℝ)*x^n) x :=
    fun x _ => by simpa using hasDerivAt_pow (n+1) x
  have hg := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (show Continuous (fun t : ℝ => t^(n+1)) by fun_prop).continuousOn
    (Real.continuous_mul_log.comp (show Continuous (fun x : ℝ => 1+x) by fun_prop)).continuousOn
    (by norm_num; exact fun x h k => hd x ⟨h,k⟩) (by norm_num; exact fun x h k => logprim ⟨h,k⟩)
    hi (intLog.add (intervalIntegrable_const (c:=(1:ℝ))))
  simp only [Function.comp_apply] at hg
  have eq : (fun x : ℝ => ((n:ℝ)+1)*x^n*((1+x)*Real.log (1+x))) =
      fun x => ((n:ℝ)+1)*(x^n*Real.log (1+x)+x^(n+1)*Real.log (1+x)) := by
    funext x; rw [pow_succ]; ring
  rw [eq,intervalIntegral.integral_const_mul,integral_add (intLw n) (intLw (n+1))] at hg
  simp only [mul_add,mul_one] at hg
  rw [integral_add (intLw (n+1)) hu] at hg
  norm_num only [one_pow,one_mul,add_neg_cancel,zero_mul,mul_zero,sub_zero,
    show (1:ℝ)+1=2 by norm_num] at hg
  rw [eq_div_iff (by positivity)]
  unfold lw pw
  linarith

def pwV (n : ℕ) : V := (1-(-1:V)^(n+1))/(V.num n+1)
def lwV : ℕ → V
 | 0 => 2*V.ln2-2
 | n+1 => (2*V.ln2-(V.num n+1)*lwV n-pwV (n+1))/(V.num n+2)

@[simp] lemma pwV_v (n : ℕ) : (pwV n).v = pw n := by
  simp [pwV,pw,integral_pow]
@[simp] lemma lwV_v (n : ℕ) : (lwV n).v = lw n := by
  have hl : V.ln2.v = Real.log 2 := rfl
  induction n with
  | zero => simp [lwV,hl,lw_zero]
  | succ n ih => simp [lwV,hl,lw_succ,ih]

def psi (m : Bool) (x : ℝ) := if m then Real.log (1+x) else 1
def bas (n : ℕ) (m : Bool) (x : ℝ) := (1-x^2)*x^n*psi m x
def ker (d x : ℝ) := (1-x^2)*Real.exp (-d*x^2)
def raw (d : ℝ) (n : ℕ) (m : Bool) :=
  ∫ x in (-1:ℝ)..1, Real.exp (-d*x^2)*bas n m x

lemma ker_cont (d : ℝ) : Continuous (ker d) := by unfold ker; fun_prop
lemma bas_cont (n : ℕ) (m : Bool) : Continuous (bas n m) := by
  cases m
  · unfold bas psi; simp only [Bool.false_eq_true,if_false]; fun_prop
  · convert! (show Continuous (fun x : ℝ => (1-x)*x^n) by fun_prop).mul
      (Real.continuous_mul_log.comp (show Continuous (fun x : ℝ => 1+x) by fun_prop)) using 1
    funext x; simp only [bas,psi,if_true,Pi.mul_apply,Function.comp_apply]; ring

lemma bas_bnd (n : ℕ) (m : Bool) {x : ℝ} (h : |x| ≤ 1) : |bas n m x| ≤ 4 := by
  have hh := abs_le.mp h
  have hpow : |x^n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h
  have hz : |(1+x)*psi m x| ≤ 2 := by
    cases m
    · simp only [psi,Bool.false_eq_true,if_false,mul_one,abs_le]; constructor <;> linarith
    simp only [psi,if_true]
    rcases (show 0 ≤ 1+x by linarith).eq_or_lt with he|he
    · rw [← he]; norm_num
    have hp := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos he) he.le
    have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr he)) he.le
    rw [Real.log_inv,mul_sub (1+x) (1+x)⁻¹,mul_inv_cancel₀ he.ne'] at hm
    rw [abs_le]; constructor
    · linarith
    · nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith) (sub_nonneg.mpr hh.2)]
  rw [show bas n m x = (1-x)*x^n*((1+x)*psi m x) by unfold bas; ring,abs_mul,abs_mul]
  have h1 : |1-x| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (mul_le_mul (mul_le_mul h1 hpow (abs_nonneg _) (by norm_num)) hz (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

def bareV (n : ℕ) (m : Bool) := if m then lwV n else pwV n
lemma bareV_int (n : ℕ) (m : Bool) :
    IntervalIntegrable (fun x : ℝ => x^n*psi m x) volume (-1) 1 := by
  cases m
  · simp [psi]
  exact intLw n
lemma bas_int (n : ℕ) (m : Bool) : (∫ x in (-1:ℝ)..1, bas n m x) =
    (bareV n m).v - (bareV (n+2) m).v := by
  have he : ∀ j, (bareV j m).v = ∫ x : ℝ in (-1)..1, x^j*psi m x := by
    intro j; cases m <;> simp [bareV,lw,pw,psi]
  rw [he,he,← intervalIntegral.integral_sub (bareV_int n m) (bareV_int _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [bas,pow_add]; ring

def approx (d : V) (n : ℕ) (m : Bool) :=
  V.sum (fun i => ((-d)^i / V.num i.factorial) *
    (bareV (n+2*i) m - bareV (n+2*i+2) m)) 36

lemma approx_eq (d : V) (n : ℕ) (m : Bool) :
    (approx d n m).v = ∫ x in (-1:ℝ)..1,
      (∑ i ∈ Finset.range 36, (-d.v*x^2)^i/(i.factorial:ℝ))*bas n m x := by
  simp only [approx,V.sum_v,V.mul_v,V.pow_v,V.div_v,V.num_v,V.neg_v,V.sub_v,
    ← bas_int,Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro i _
    apply Continuous.intervalIntegrable
    apply Continuous.mul _ (bas_cont n m)
    fun_prop
  apply Finset.sum_congr rfl
  intro i _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [bas,pow_add,pow_mul,mul_pow]
  ring

lemma approx_bnd (d : V) (n : ℕ) (m : Bool) (hd : |d.v| ≤ 2) :
    |raw d.v n m - (approx d n m).v| ≤ 8/10^29 := by
  rw [approx_eq,raw,← intervalIntegral.integral_sub]
  case hf => apply Continuous.intervalIntegrable; apply Continuous.mul _ (bas_cont n m); fun_prop
  case hg => apply Continuous.intervalIntegrable; apply Continuous.mul _ (bas_cont n m); fun_prop
  rw [← Real.norm_eq_abs]
  apply le_trans (b := (4/10^29:ℝ)*|(1:ℝ)- -1|)
  · exact intervalIntegral.norm_integral_le_of_norm_le_const (C := 4/10^29) (by
      intro x h
      have hx : |x| ≤ 1 := by
        simp only [uIoc,min_eq_left (by norm_num : (-1:ℝ) ≤ 1),
          max_eq_right (by norm_num : (-1:ℝ) ≤ 1),mem_Ioc] at h
        exact abs_le.mpr ⟨h.1.le,h.2⟩
      have he : |-d.v*x^2| ≤ 2 := by
        rw [abs_mul,abs_neg,abs_pow]
        exact (mul_le_mul hd (pow_le_one₀ (abs_nonneg _) hx) (by positivity)
          (by norm_num)).trans (by norm_num)
      rw [Real.norm_eq_abs,← sub_mul,abs_mul]
      exact (mul_le_mul (V.expB he) (bas_bnd n m hx) (abs_nonneg _)
        (by norm_num)).trans (by norm_num))
  · norm_num

def rawV (d : V) (n : ℕ) (m : Bool) : V :=
 ((approx d n m).restrict ((-2:V).below d && d.below 2)).blur 8000000000000000000000
   (raw d.v n m) (by
     intro h
     simp only [V.restrict,Bool.and_eq_true] at h
     have hd : |d.v| ≤ 2 := abs_le.mpr (by simpa using And.intro (V.le_of h.1.1) (V.le_of h.1.2))
     rw [abs_mul,abs_of_pos unitNpos]
     exact (mul_le_mul_of_nonneg_right (approx_bnd d n m hd) unitNpos.le).trans
       (by norm_num [unitN]))
@[simp] lemma rawV_v (d : V) (n : ℕ) (m : Bool) : (rawV d n m).v = raw d.v n m := rfl

def grid (n : ℕ) : V :=
 ⟨n,0,0,true,(n:ℝ)/unitN,by
   intro; rw [div_mul_cancel₀ _ unitNpos.ne']; simp⟩
def gridSpan (n r : ℕ) (x : ℝ) (h : x ∈ Icc (grid n).v (grid (n+r)).v) : V :=
 ⟨n,0,r,true,x,by
   intro
   change (n:ℝ)/unitN ≤ x ∧ x ≤ ((n+r:ℕ):ℝ)/unitN at h
   rw [div_le_iff₀ unitNpos, le_div_iff₀ unitNpos,Nat.cast_add] at h
   rw [Nat.cast_zero,sub_zero,abs_of_nonneg (sub_nonneg.mpr h.1)]
   linarith⟩
def dN : ℕ := 188021493519788981800000000000000000000000000000000
def dR : ℕ := 100000000000000000000000000000000
def dLo := grid dN
def dHi := grid (dN+dR)

def normJ (d : ℝ) := raw d 0 false
def zed (d : ℝ) := raw d 2 false / normJ d
def xsq (d : ℝ) := 1 - 2*zed d/(1-2*d*zed d)
def cross (d : ℝ) := (1-xsq d)*Real.exp (-d*xsq d)*(zed d+xsq d)-zed d
def normV (d : V) := (rawV d 0 false).tight
def zV (d : V) := (rawV d 2 false / normV d).tight
def xV (d : V) := (1 - 2*zV d/(1-2*d*zV d)).tight
def crossV (d : V) := (1-xV d)*V.exp (-d*xV d)*(zV d+xV d)-zV d
@[simp] lemma normV_v (d : V) : (normV d).v = normJ d.v := rfl
@[simp] lemma zV_v (d : V) : (zV d).v = zed d.v := by simp [zV,zed]
@[simp] lemma xV_v (d : V) : (xV d).v = xsq d.v := by simp [xV,xsq]
@[simp] lemma crossV_v (d : V) : (crossV d).v = cross d.v := by simp [crossV,cross]

def hardest {α : Type} [Nonempty α] (P : α → Prop) : α :=
 Classical.epsilon (fun a => ¬ P a)
lemma all_of_hardest {α : Type} [Nonempty α] (P : α → Prop)
    (h : P (hardest P)) : ∀ a, P a := by
  intro a
  by_contra hn
  exact (Classical.epsilon_spec (p:=fun a => ¬P a) ⟨a,hn⟩) h

lemma dLe : dLo.v ≤ dHi.v := V.le_of (a:=dLo) (b:=dHi) (by decide +kernel)
def Dints := Icc dLo.v dHi.v
instance : Nonempty (↥Dints) := ⟨⟨dLo.v,left_mem_Icc.mpr dLe⟩⟩
def dPick (z : ↥Dints) := gridSpan dN dR z.val z.property

lemma d_bounds : ∀ z : ↥Dints, 0 < normJ z.val ∧ 0 < 1-2*z.val*zed z.val := by
  apply all_of_hardest
  let z := hardest (fun z : ↥Dints => 0 < normJ z.val ∧ 0 < 1-2*z.val*zed z.val)
  have hp := V.pos_spec (a:=1-2*dPick z*zV (dPick z)) (by decide +kernel)
  refine ⟨V.pos_spec (a:=normV (dPick z)) (by decide +kernel),?_⟩
  simpa only [V.sub_v,V.one_v,V.mul_v,V.v2,zV_v,show (dPick z).v=z.val from rfl] using hp

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma cross_cont : ContinuousOn cross (Icc dLo.v dHi.v) := by
  have he : ∀ i : ℕ, Continuous (fun x => raw x i false) := by
    intro i
    unfold raw
    apply continuous_parametric_intervalIntegral_of_continuous'
    simp only [Function.uncurry_def]
    apply Continuous.mul (by fun_prop)
    exact (bas_cont ..).comp continuous_snd
  have hn : ∀ d ∈ Icc dLo.v dHi.v, normJ d ≠ 0 := by
    exact fun d hd => (d_bounds ⟨d,hd⟩).1.ne'
  have hz : ContinuousOn zed (Icc dLo.v dHi.v) :=
    (he 2).continuousOn.div (he 0).continuousOn hn
  have hh : ∀ d ∈ Icc dLo.v dHi.v, 1-2*d*zed d ≠ 0 := by
    exact fun d hd => (d_bounds ⟨d,hd⟩).2.ne'
  have hx : ContinuousOn xsq (Icc dLo.v dHi.v) := by
    unfold xsq
    exact continuousOn_const.sub ((continuousOn_const.mul hz).div
      (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).mul hz)) hh)
  unfold cross
  fun_prop

/- Fixed enclosures for quantities reused in the finite computation. -/
def capRad : ℕ := 10000000000000000000000000000000000
def capVal (p q : ℕ) := (grid (Nat.mul p 100000000000000000000000000000000)) -
   grid (Nat.mul q 100000000000000000000000000000000)
def capOk (a : V) (p q : ℕ) :=
 ((capVal p q - grid capRad).below a && a.below (capVal p q + grid capRad))

set_option maxRecDepth 4000 in
def pin (a : V) (p q : ℕ) (h : capOk a p q) : V :=
  (capVal p q).blur capRad a.v (by
    intro _
    obtain ⟨h₁,h₂⟩ := (Bool.and_eq_true ..).mp h
    have e := V.le_of h₁
    have f := V.le_of h₂
    have he : (grid capRad).v = (capRad:ℝ)/unitN := rfl
    rw [V.sub_v,he] at e
    rw [V.add_v,he] at f
    rw [abs_mul,abs_of_pos unitNpos,← le_div_iff₀ unitNpos,abs_le]
    constructor <;> linarith)

def upTo (f : ℕ → Bool) : ℕ → Bool
 | 0 => true
 | n+1 => upTo f n && f n
lemma upTo_spec {f : ℕ → Bool} {n : ℕ} (h : upTo f n) {i : ℕ} (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upTo,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · exact e.symm ▸ h.2
    exact ih h.1 e

lemma zero_exists : ∃ d ∈ Icc dLo.v dHi.v, cross d = 0 := by
  apply intermediate_value_Icc' dLe cross_cont
  have ha := V.pos_spec (a:=crossV dLo) (by decide +kernel)
  have hb := V.pos_spec (a:= -crossV dHi) (by decide +kernel)
  rw [V.neg_v,crossV_v] at hb
  rw [crossV_v] at ha
  exact ⟨neg_pos.mp hb |>.le,ha.le⟩

def D : V := gridSpan dN dR (Classical.choose zero_exists) (Classical.choose_spec zero_exists).1
lemma D_cross : cross D.v = 0 := (Classical.choose_spec zero_exists).2
def tN : ℕ := 68265369669765000000000000000000000000000000000000
def tR : ℕ := 5000000000000000000000000000000000000

lemma x_bounds : Real.sqrt (xsq D.v) ∈ Icc (grid tN).v (grid (tN+tR)).v := by
  have ha := V.lt_of (a:=(grid tN)^2) (b:=xV D) (by decide +kernel)
  have hb := V.lt_of (a:=xV D) (b:=(grid (tN+tR))^2) (by decide +kernel)
  simp only [xV_v,V.pow_v] at ha hb
  have hd := V.pos_spec (a:=grid tN) (by decide +kernel)
  have he := V.pos_spec (a:=grid (tN+tR)) (by decide +kernel)
  exact ⟨((Real.lt_sqrt hd.le).mpr ha).le,((Real.sqrt_lt' he).mpr hb).le⟩
def T : V := gridSpan tN tR _ x_bounds
def Z := pin (zV D) 133229220322002422 0 (by decide +kernel)
def W := ((T^2 + Z) / T).tight
def J := normV D

lemma sqT : T.v^2 = xsq D.v :=
  Real.sq_sqrt (by simpa only [xV_v] using (V.pos_spec (a:=xV D) (by decide +kernel)).le)
lemma eqW : W.v = (T.v^2+Z.v)/T.v := by simp only [W,V.tight_v,V.div_v,V.pow_v,V.add_v]
lemma d0 : 1.88 ≤ D.v := by
  have h := V.le_of (a:=188/100) (b:=D) (by decide +kernel)
  change (188:ℝ)/(100:ℝ) ≤ D.v at h
  linarith
lemma d1 : D.v ≤ 1.89 := by
  have h := V.le_of (a:=D) (b:=189/100) (by decide +kernel)
  change D.v ≤ (189:ℝ)/(100:ℝ) at h
  linarith
lemma zp : 0 < Z.v := V.pos_spec (a:=Z) (by decide +kernel)
lemma jp : 0 < J.v := V.pos_spec (a:=J) (by decide +kernel)
lemma tp : 0 < T.v := V.pos_spec (a:=T) (by decide +kernel)
lemma tw : T.v < W.v := V.lt_of (a:=T) (b:=W) (by decide +kernel)
lemma w1 : W.v < 1 := by
  simpa only [V.one_v] using V.lt_of (a:=W) (b:=1) (by decide +kernel)
lemma wp : 0 < W.v := tp.trans tw
lemma t1 : T.v < 1 := tw.trans w1
lemma dp : 0 < D.v := lt_of_lt_of_le (by norm_num) d0

lemma tz : (W.v-T.v)*T.v = Z.v := by
  rw [eqW]; field_simp [tp.ne']; ring

lemma sqTlt : 0 < 1-T.v^2 := by nlinarith [tp,t1]

lemma center1 : ker D.v T.v = 1-T.v/W.v := by
  have h := D_cross
  unfold cross at h
  rw [← sqT, ← zV_v] at h
  change (1-T.v^2) * Real.exp (-D.v*T.v^2) * (Z.v+T.v^2)-Z.v=0 at h
  rw [eqW,ker]
  have hp : 0 < T.v^2+Z.v := by have := zp; positivity
  rw [div_div_eq_mul_div]
  field_simp
  rw [neg_mul,mul_comm D.v] at h
  linarith

lemma center2 : 1/(W.v-T.v) = 2*T.v/(1-T.v^2)+2*D.v*T.v := by
  have h := sqT
  rw [xsq,← zV_v] at h
  change T.v^2 = 1 - 2*Z.v/(1-2*D.v*Z.v) at h
  have hb : 0 < 1-2*D.v*Z.v := by
    simpa only [V.sub_v,V.one_v,V.mul_v,V.v2] using
      V.pos_spec (a:=1-2*D*Z) (by decide +kernel)
  rw [eq_sub_iff_add_eq,add_comm,← eq_sub_iff_add_eq,div_eq_iff hb.ne'] at h
  have hs := sqTlt
  have hw := sub_pos.mpr tw
  field_simp
  rw [← tz] at h
  linarith

def sec (x : ℝ) := 1+2*D.v*(1-x^2) -
  D.v*((Real.exp (D.v*x^2)-1)/(D.v*x^2))

lemma sec_T : sec T.v = 0 := by
  have h := center1
  rw [ker,neg_mul,Real.exp_neg] at h
  have h' : Real.exp (D.v*T.v^2) = (1-T.v^2)*W.v/(W.v-T.v) := by
    rw [eq_div_iff (sub_pos.mpr tw).ne']
    have hw := wp
    field_simp at h
    rw [mul_comm D.v]
    exact h.symm
  unfold sec
  rw [h']
  have h2 := center2
  have hs := sqTlt
  have hw := sub_pos.mpr tw
  have ht := tp
  have hd := dp
  field_simp at h2 ⊢
  linear_combination -T.v * h2

lemma sec_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : sec y ≤ sec x := by
  have hy := hx.trans_le hxy
  have hd := dp
  have hh := pow_le_pow_left₀ hx.le hxy 2
  have he := convexOn_exp.secant_mono (a:=0) (x:=D.v*x^2) (y:=D.v*y^2)
    (mem_univ _) (mem_univ _) (mem_univ _) (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hh hd.le)
  rw [Real.exp_zero,sub_zero,sub_zero] at he
  exact sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) (by positivity)))
     (mul_le_mul_of_nonneg_left he hd.le)

def lineSlope (x : ℝ) := (1-ker D.v x)/x
def lineDer (x : ℝ) := Real.exp (-D.v*x^2) * sec x

lemma line_hd {x : ℝ} (hx : 0 < x) : HasDerivAt lineSlope (lineDer x) x := by
  have h := hasDerivAt_pow 2 x
  have h₁ := (h.const_sub 1).mul (h.const_mul (-D.v)).exp
  have h₂ := (h₁.const_sub 1).div (hasDerivAt_id' x) hx.ne'
  convert! h₂ using 1
  unfold lineDer sec
  simp only [Pi.mul_apply,Nat.cast_ofNat,show 2-1=(1:ℕ) by rfl,pow_one,neg_mul,Real.exp_neg]
  have := dp
  field_simp
  ring

lemma line_le {x : ℝ} (hx : 0 < x) : lineSlope x ≤ lineSlope T.v := by
  have hc : ∀ a b : ℝ, 0 < a → ContinuousOn lineSlope (Icc a b) :=
    fun _ _ ha _ hh => (line_hd (ha.trans_le hh.1)).continuousAt.continuousWithinAt
  have ht := tp
  rcases le_total x T.v with h|h
  · have hm : MonotoneOn lineSlope (Icc x T.v) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (hc _ _ hx) (f':=lineDer)
      · exact fun t ht' => (line_hd (hx.trans_le (interior_subset ht').1)).hasDerivWithinAt
      intro t ht'
      have hi := interior_subset ht'
      exact mul_nonneg (Real.exp_pos _).le (sec_T ▸ sec_anti (hx.trans_le hi.1) hi.2)
    exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  have hm : AntitoneOn lineSlope (Icc T.v x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) (hc _ _ ht) (f':=lineDer)
    · exact fun t ht' => (line_hd (ht.trans_le (interior_subset ht').1)).hasDerivWithinAt
    intro t ht'
    have hi := interior_subset ht'
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ((sec_anti ht hi.1).trans_eq sec_T)
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma tent_ge (x : ℝ) (hx : 0 ≤ x) : 1-x/W.v ≤ ker D.v x := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,ker]
  have hl := line_le h
  rw [lineSlope,lineSlope,center1,sub_sub_cancel,div_le_div_iff₀ h tp] at hl
  apply le_of_mul_le_mul_right _ tp
  linear_combination hl

lemma normJ_int (d : ℝ) : normJ d = ∫ x in (-1:ℝ)..1, ker d x := by
  unfold normJ raw
  apply intervalIntegral.integral_congr
  intro x _
  simp [bas,psi,ker,mul_comm]

def model : Set ℝ := {r | ∃ (c l u a h : ℝ),
    let f := fun x : ℝ => (1 - x^2) * Real.exp (-c*x^2)
    0 ≤ c ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*l+t*a)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t*h ≤ f ((1-t)*u+t*a)) ∧
    r = ((u-l)*h/2)/(∫ x in (-1 : ℝ)..1, f x)}

lemma realized : W.v/J.v ∈ model := by
  refine ⟨D.v,-W.v,W.v,0,1,dp.le,neg_le_neg w1.le,by linarith [wp],w1.le,
    ⟨neg_nonpos.mpr wp.le,wp.le⟩,zero_lt_one,?_,?_,?_⟩
  · intro t ht
    have hh := tent_ge ((1-t)*W.v) (mul_nonneg (sub_nonneg.mpr ht.2) wp.le)
    rw [mul_div_cancel_right₀ _ wp.ne',sub_sub_cancel] at hh
    simp only [mul_zero,add_zero,mul_one,mul_neg,neg_sq]
    exact hh
  · intro t ht
    have hh := tent_ge ((1-t)*W.v) (mul_nonneg (sub_nonneg.mpr ht.2) wp.le)
    rw [mul_div_cancel_right₀ _ wp.ne',sub_sub_cancel] at hh
    simpa only [ker,mul_zero,add_zero,mul_one] using hh
  · change W.v/normJ D.v = ((W.v- -W.v)*1/2)/(∫ x in (-1:ℝ)..1, ker D.v x)
    rw [normJ_int]; ring

theorem enclose_value : (895530951208:ℝ)/10^12 < W.v/J.v ∧
    W.v/J.v < (895530951210:ℝ)/10^12 := by
  have ha := V.lt_of (a:=V.num 895530951208/(V.num 10)^12) (b:=W/J) (by decide +kernel)
  have hb := V.lt_of (b:=V.num 895530951210/(V.num 10)^12) (a:=W/J) (by decide +kernel)
  simpa only [V.div_v,V.pow_v,V.num_v,Nat.cast_ofNat] using And.intro ha hb

/-! The logarithm test. Each slope contributes the same scalar inequality.
Use a chord for the integrated remainder and a supporting line for each node. -/

def remL (z : ℝ) (n : ℕ) := ∫ r : ℝ in 0..1, r^n/(1+z*r)

lemma aff_pos {z r : ℝ} (hz : -1 < z) (hr : r ∈ Icc (0:ℝ) 1) : 0 < 1+z*r := by
  rcases hr.1.eq_or_lt with h|h
  · simp [← h]
  linarith [mul_lt_mul_of_pos_right hz h,hr.2]

lemma rem_int {z : ℝ} (hz : -1 < z) (n : ℕ) :
    IntervalIntegrable (fun r => r^n/(1+z*r)) volume (0:ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun r hr => (aff_pos hz hr).ne')

lemma rem_zero {z : ℝ} (hz : -1 < z) : Real.log (1+z) = z * remL z 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r : ℝ => Real.log (1+z*r)) (by
      rw [uIcc_of_le zero_le_one]
      intro r hr
      simpa [div_eq_mul_inv] using
        (((hasDerivAt_id' r).const_mul z).const_add 1).log (aff_pos hz hr).ne')
    ((rem_int hz 0).const_mul z)
  rw [intervalIntegral.integral_const_mul] at h
  simpa [remL] using h.symm

lemma rem_step {z : ℝ} (hz : -1 < z) (n : ℕ) :
    remL z n = 1/((n:ℝ)+1)-z*remL z (n+1) := by
  have he : (∫ r : ℝ in 0..1, r^n) = 1/((n:ℝ)+1) := by simp [integral_pow]
  rw [← he,remL,remL,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
      ((rem_int hz _).const_mul z)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro r hr
  dsimp
  have hp := aff_pos hz hr
  rw [pow_succ]
  field_simp
  ring

def first7 (z : ℝ) := z-z^2/2+z^3/3-z^4/4+z^5/5-z^6/6+z^7/7

lemma log7 {z : ℝ} (hz : -1 < z) :
    Real.log (1+z) = first7 z - z^8 * remL z 7 := by
  rw [rem_zero hz,rem_step hz 0,rem_step hz 1,rem_step hz 2,rem_step hz 3,rem_step hz 4,
    rem_step hz 5,rem_step hz 6,first7]
  push_cast
  ring

lemma scale_gt {z t : ℝ} (hz : -1 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    -1 < t*z := by linarith [aff_pos hz ht]

lemma rem_chord {z t : ℝ} (hz : -1 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    remL (t*z) 7 ≤ (1-t)/8 + t*remL z 7 := by
  have he : (∫ r : ℝ in 0..1, r^7) = 1/8 := by norm_num [integral_pow]
  have hp : IntervalIntegrable (fun r : ℝ => r^7) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [div_eq_mul_one_div (1-t), ← he, remL,remL,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hp.const_mul (1-t)) ((rem_int hz _).const_mul t)]
  apply intervalIntegral.integral_mono_on zero_le_one (rem_int (scale_gt hz ht) 7)
    ((hp.const_mul (1-t)).add ((rem_int hz _).const_mul t))
  intro r hr
  have h1 := aff_pos hz hr
  have h2 := aff_pos (scale_gt hz ht) hr
  have h3 := hr.1
  have h4 := ht.1
  have h5 := sub_nonneg.mpr ht.2

  rw [← mul_div_assoc,add_div' _ _ _ h1.ne',div_le_div_iff₀ h2 h1]
  nlinarith only [show 0 ≤ t*(1-t)*z^2*r^9 by positivity]

lemma rem_tan {z a : ℝ} (hz : -1 < z) (ha : -1 < a) :
    ((1+2*a)/8-z/9)/(1+a)^2 ≤ remL z 7 := by
  have he : (∫ r : ℝ in 0..1, r^7) = 1/8 := by norm_num [integral_pow]
  have hf : (∫ r : ℝ in 0..1, r^8) = 1/9 := by norm_num [integral_pow]
  have hp (n : ℕ) : IntervalIntegrable (fun r : ℝ => r^n) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (((hp 7).const_mul (1+2*a)).sub ((hp 8).const_mul z))
    ((rem_int hz 7).mul_const ((1+a)^2)) (by
      intro r hr
      have h1 := aff_pos hz hr
      have h2 := hr.1

      rw [div_mul_eq_mul_div,le_div_iff₀ h1]
      nlinarith only [mul_nonneg (pow_nonneg h2 7) (sq_nonneg (z*r-a))])
  rw [intervalIntegral.integral_sub ((hp 7).const_mul _) ((hp 8).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,he,hf] at hm
  rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
  unfold remL
  linarith

def lowLog (t z : ℝ) := first7 (t*z) - (t*z)^8/8 +
  t^9 * (Real.log (1+z) - first7 z + z^8/8)
def topLog (t z : ℝ) := first7 (t*z) -
   (t*z)^8 * (((1+2*(3*z/4))/8-t*z/9)/(1+3*z/4)^2)

lemma lowLog_le {z t : ℝ} (hz : -1 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    lowLog t z ≤ Real.log (1+t*z) := by
  rw [lowLog,log7 hz,log7 (scale_gt hz ht)]
  linear_combination (t*z)^8 * rem_chord hz ht

lemma le_topLog {z t : ℝ} (hz : -1 < z) (ht : t ∈ Icc (0:ℝ) 1) :
    Real.log (1+t*z) ≤ topLog t z := by
  rw [topLog,log7 (scale_gt hz ht)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (rem_tan (scale_gt hz ht) (by linarith)) (by positivity)) _

/-! We extend integration linearly to simplify algebraic expansions. Every use
of an order inequality is on integrable functions, on which the extension is
the ordinary integral. -/
def spaceI : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | IntervalIntegrable f volume (-1:ℝ) 1}
  zero_mem' := intervalIntegrable_const
  add_mem' := fun hf hg => IntervalIntegrable.add hf hg
  smul_mem' := fun r _ hf => IntervalIntegrable.smul hf r

def onI : spaceI →ₗ[ℝ] ℝ where
  toFun f := ∫ x in (-1:ℝ)..1, f.val x
  map_add' f g := intervalIntegral.integral_add f.property g.property
  map_smul' r f := intervalIntegral.integral_const_mul r f.val

def linI := Classical.choose (LinearMap.exists_extend onI)
lemma linI_eq {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) :
    linI f = ∫ x in (-1:ℝ)..1, f x :=
  DFunLike.congr_fun (Classical.choose_spec (LinearMap.exists_extend onI)) (⟨f,hf⟩ : spaceI)

lemma linI_mono {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1) (h : ∀ x ∈ Ioo (-1:ℝ) 1, f x ≤ g x) :
    linI f ≤ linI g := by
  rw [linI_eq hf,linI_eq hg]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hf hg h

def av (f : ℝ → ℝ) := linI (fun x => ker D.v x * f x) / J.v
lemma av_add (f g : ℝ → ℝ) : av (fun x => f x + g x) = av f + av g := by
  have e : (fun x => ker D.v x * (f x + g x)) =
      (fun x => ker D.v x*f x) + (fun x => ker D.v x*g x) := by ext; simp [mul_add]
  rw [av,av,av,e,map_add,add_div]

lemma av_sub (f g : ℝ → ℝ) : av (fun x => f x - g x) = av f - av g := by
  have e : (fun x => ker D.v x * (f x - g x)) =
      (fun x => ker D.v x*f x) - (fun x => ker D.v x*g x) := by ext; simp [mul_sub]
  rw [av,av,av,e,map_sub,sub_div]

lemma av_mul (a : ℝ) (f : ℝ → ℝ) : av (fun x => a*f x) = a*av f := by
  have e : (fun x => ker D.v x * (a*f x)) =
      a • (fun x => ker D.v x*f x) := by ext; simp [mul_left_comm]
  rw [av,av,e,map_smul,smul_eq_mul,mul_div_assoc]

lemma av_one : av (fun _ => 1) = 1 := by
  simp only [av,mul_one]
  rw [linI_eq ((ker_cont _).intervalIntegrable _ _),← normJ_int]
  exact div_self jp.ne'

lemma av_const (c : ℝ) : av (fun _ => c) = c := by
  simpa only [mul_one,av_one] using av_mul c (fun _ => 1)

lemma av_mono {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1)
    (h : ∀ x ∈ Ioo (-1:ℝ) 1, f x ≤ g x) : av f ≤ av g := by
  apply div_le_div_of_nonneg_right _ jp.le
  apply linI_mono (hf.continuousOn_mul (ker_cont D.v).continuousOn)
    (hg.continuousOn_mul (ker_cont D.v).continuousOn)
  intro x hx
  apply mul_le_mul_of_nonneg_left (h x hx)
  exact mul_nonneg (by nlinarith [hx.1,hx.2]) (Real.exp_pos _).le

def lg (t x : ℝ) := Real.log (1+t*x)
lemma lg_int (t : ℝ) : IntervalIntegrable (lg t) volume (-1) 1 := by
  exact (show AnalyticOnNhd ℝ (fun x : ℝ => 1+t*x) [[(-1:ℝ),1]] by
    exact analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).meromorphicOn.intervalIntegrable_log

def tabm : ℕ → ℕ × ℕ
 | 0 => (1000000000000000000,0)
 | 1 => (0,0)
 | 2 => (133229220322002422,0)
 | 3 => (0,0)
 | 4 => (44448439960088569,0)
 | 5 => (0,0)
 | 6 => (20900977489775919,0)
 | 7 => (0,0)
 | 8 => (11823982686288976,0)
 | 9 => (0,0)
 | 10 => (7504520965402489,0)
 | 11 => (0,0)
 | 12 => (5149186088372531,0)
 | 13 => (0,0)
 | 14 => (3736597773494492,0)
 | _ => (0,0)

def datam (i : ℕ) : V := (rawV D i false / J).tight
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
lemma capsm : upTo (fun i => capOk (datam i) (tabm i).1 (tabm i).2) 15 := by
  decide +kernel
def am (i : ℕ) : V :=
 if h : i < 15 then pin (datam i) (tabm i).1 (tabm i).2 (upTo_spec capsm h)
 else datam i
lemma am_v (i : ℕ) : (am i).v = (rawV D i false / J).tight.v := by
  unfold am; split <;> rfl

def tabl : ℕ → ℕ × ℕ
 | 0 => (0,84908726218725604)
 | 1 => (156314612258786008,0)
 | 2 => (0,32035604278231221)
 | 3 => (56660699307228963,0)
 | 4 => (0,16622492706635358)
 | 5 => (28500554683908159,0)
 | 6 => (0,10187642255405444)
 | _ => (0,0)

def datal (i : ℕ) : V := (rawV D i true / J).tight
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4000 in
lemma capsl : upTo (fun i => capOk (datal i) (tabl i).1 (tabl i).2) 7 := by
  decide +kernel
def al (i : ℕ) : V :=
 if h : i < 7 then pin (datal i) (tabl i).1 (tabl i).2 (upTo_spec capsl h)
 else datal i
lemma al_v (i : ℕ) : (al i).v = (rawV D i true / J).tight.v := by
  unfold al; split <;> rfl

lemma av_raw (n : ℕ) (m : Bool) :
    av (fun x => x^n*psi m x) = raw D.v n m / J.v := by
  rw [av,linI_eq ((bareV_int n m).continuousOn_mul (ker_cont _).continuousOn)]
  unfold raw
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [ker,bas]
  ring

lemma am_eq (n : ℕ) : (am n).v = av (fun x => x^n) := by
  simpa only [am_v,V.tight_v,V.div_v,rawV_v,psi,Bool.false_eq_true,if_false,mul_one] using
    (av_raw n false).symm
lemma al_eq (n : ℕ) : (al n).v = av (fun x => x^n*Real.log (1+x)) := by
  simpa only [al_v,V.tight_v,V.div_v,rawV_v,psi,if_true] using (av_raw n true).symm

lemma av_reflect (f : ℝ → ℝ) (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable (fun x => f (-x)) volume (-1) 1) :
    av (fun x => f (-x)) = av f := by
  rw [av,av,linI_eq (hg.continuousOn_mul (ker_cont _).continuousOn),
    linI_eq (hf.continuousOn_mul (ker_cont _).continuousOn)]
  have he := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=1) (fun x => ker D.v x * f x)
  simpa only [neg_neg,ker,neg_sq] using congrArg (fun x : ℝ => x/J.v) he

lemma als_eq (s : V) (hs : s.v=1 ∨ s.v= -1) (n : ℕ) :
    (s^n * al n).v = av (fun x => x^n * lg s.v x) := by
  rw [V.mul_v,V.pow_v,al_eq]
  rcases hs with h|h
  · simp only [h,one_pow,one_mul,lg]
  rw [h,← av_mul]
  have hf := (lg_int (-1)).continuousOn_mul (show ContinuousOn (fun x : ℝ => x^n)
    [[(-1:ℝ),1]] by fun_prop)
  apply Eq.trans _ (av_reflect _ hf (by
    simp only [lg,neg_mul,one_mul,neg_neg]
    exact intLog.continuousOn_mul (by fun_prop)))
  congr 1
  funext x
  simp [lg,← mul_assoc,← mul_pow]

lemma am0 : (am 0).v = 1 := by simp [am_eq,av_one]
lemma am2 : (am 2).v = Z.v := rfl
lemma am_odd (n : ℕ) (h : Odd n) : (am n).v = 0 := by
  have he := av_reflect (fun x : ℝ => x^n)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [h.neg_pow] at he
  rw [show (fun x : ℝ => -(x^n)) = fun x => (-1:ℝ)*x^n by ext; simp,
    av_mul] at he
  rw [am_eq]; linarith

structure Trial where
  a : V
  b : V
  c : V
  d : V

namespace Trial
def val (p : Trial) (x : ℝ) := p.a.v+p.b.v*x+p.c.v*x^2+p.d.v*x^3
lemma cont (p : Trial) : Continuous p.val := by unfold val; fun_prop
def act (p : Trial) (u : ℕ → V) (i : ℕ) : V :=
  p.a*u i+p.b*u (i+1)+p.c*u (i+2)+p.d*u (i+3)
def lin (p : Trial) (f : ℝ → ℝ) := av (fun x => p.val x^2*f x)
def mom (p : Trial) (i : ℕ) := p.act (p.act am) i
def ml (p : Trial) (s : V) := p.act (p.act (fun i => s^i*al i)) 0
def N (p : Trial) := p.mom 0
def M (p : Trial) := p.mom 1
def cost (p : Trial) := 2*(p.act am 0)-2/3*(p.act p.mom 0)-4/3

lemma act_eq (p : Trial) (u : ℕ → V) (f : ℝ → ℝ)
    (hu : ∀ i, (u i).v = av (fun x => x^i*f x)) (i : ℕ) :
    (p.act u i).v = av (fun x => x^i*(p.val x*f x)) := by
  simp only [act,V.add_v,V.mul_v,hu,← av_mul,← av_add]
  congr 1
  ext x
  unfold val; simp only [pow_add]; ring

lemma act1 (p : Trial) (i : ℕ) :
    (p.act am i).v = av (fun x => x^i*p.val x) := by
  simpa only [mul_one] using act_eq p am (fun _ => 1) (by simp [am_eq]) i
lemma mom_eq (p : Trial) (i : ℕ) :
    (p.mom i).v = p.lin (fun x => x^i) := by
  rw [mom,act_eq _ _ _ (act1 p),lin]
  congr 1
  ext; ring
lemma ml_eq (p : Trial) (s : V) (hs : s.v=1 ∨ s.v= -1) :
    (p.ml s).v = p.lin (lg s.v) := by
  rw [ml,act_eq _ _ _ (act_eq p _ _ (als_eq s hs)),lin]
  congr 1; ext; ring
lemma N_eq (p : Trial) : p.N.v = p.lin (fun _ => 1) := by simp [N,mom_eq]
lemma M_eq (p : Trial) : p.M.v = p.lin (fun x => x) := by simp [M,mom_eq]

lemma lin_add (p : Trial) (f g : ℝ → ℝ) :
    p.lin (fun x => f x + g x) = p.lin f + p.lin g := by
  simp only [lin,mul_add,av_add]
lemma lin_sub (p : Trial) (f g : ℝ → ℝ) :
    p.lin (fun x => f x - g x) = p.lin f - p.lin g := by
  simp only [lin,mul_sub,av_sub]
lemma lin_mul (p : Trial) (c : ℝ) (f : ℝ → ℝ) :
    p.lin (fun x => c*f x) = c*p.lin f := by
  rw [lin,lin,← av_mul]; congr 1; ext; ring
lemma lin_const (p : Trial) (c : ℝ) : p.lin (fun _ => c) = c*p.N.v := by
  simpa only [mul_one,N_eq] using p.lin_mul c (fun _ => 1)
lemma lin_mono (p : Trial) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1)
    (h : ∀ x ∈ Ioo (-1:ℝ) 1, f x ≤ g x) : p.lin f ≤ p.lin g := by
  exact av_mono (hf.continuousOn_mul (p.cont.pow 2).continuousOn)
    (hg.continuousOn_mul (p.cont.pow 2).continuousOn)
    (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (sq_nonneg _))

lemma cost_eq (p : Trial) : p.cost.v =
    av (fun x => 2*p.val x-(2/3)*p.val x^3 - 4/3) := by
  have he : ∀ i, (p.mom i).v = av (fun x => x^i*p.val x^2) := by
    intro i; rw [mom_eq,lin]; congr 1; ext; ring
  simp only [cost,V.sub_v,V.mul_v,V.div_v,V.v2,V.v3,V.v4,
    act1,act_eq _ _ _ he,pow_zero,one_mul,av_sub,av_mul,av_const]
  simp only [show ∀ x : ℝ, x * x^2 = x^3 by intro x; ring]

end Trial

def errD (x : ℝ) := 2*(x^2-1)-4*x*Real.log x
def errH (x : ℝ) := 2/3*x^3+x^2-2*x+1/3-2*x^2*Real.log x

lemma errD_inc : MonotoneOn errD (Ioi 0) := by
  have hd : ∀ x > (0:ℝ), HasDerivAt errD (4*(x-1-Real.log x)) x := by
    intro x hx
    have h := (((hasDerivAt_pow 2 x).sub_const 1).const_mul 2).sub
      (((hasDerivAt_id' x).const_mul 4).mul (Real.hasDerivAt_log hx.ne'))
    convert! h using 1
    norm_num
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun _ hx => (hd _ hx).continuousAt.continuousWithinAt)
    (f':=fun x => 4*(x-1-Real.log x))
  · exact fun _ hx => (hd _ (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (interior_subset hx)))

lemma errH_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ errH x := by
  have hd : ∀ t > (0:ℝ), HasDerivAt errH (errD t) t := by
    intro t ht
    have ha := ((((((hasDerivAt_pow 3 t).const_mul (2/3)).add (hasDerivAt_pow 2 t)).sub
        ((hasDerivAt_id' t).const_mul 2)).add_const (1/3))).sub
        (((hasDerivAt_pow 2 t).const_mul 2).mul (Real.hasDerivAt_log ht.ne'))
    convert! ha using 1
    unfold errD
    norm_num
    field_simp
    ring
  have e1 : errD 1 = 0 := by norm_num [errD]
  have e2 : errH 1 = 0 := by norm_num [errH]
  have h1 : (1:ℝ) ∈ Ioi (0:ℝ) := by norm_num
  rw [← e2]
  rcases le_total 1 x with h|h
  · have hm : MonotoneOn errH (Ici 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
        (fun _ hi => (hd _ (zero_lt_one.trans_le hi)).continuousAt.continuousWithinAt)
        (f':=errD)
      · exact fun _ hi => (hd _ (zero_lt_one.trans_le (interior_subset hi))).hasDerivWithinAt
      · exact fun _ hi => e1.ge.trans
          (errD_inc h1 (zero_lt_one.trans_le (interior_subset hi)) (interior_subset hi))
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  have hm : AntitoneOn errH (Icc x 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun _ hi => (hd _ (hx.trans_le hi.1)).continuousAt.continuousWithinAt) (f':=errD)
    · exact fun _ hi => (hd _ (hx.trans_le (interior_subset hi).1)).hasDerivWithinAt
    · exact fun _ hi => (errD_inc (hx.trans_le (interior_subset hi).1) h1 (interior_subset hi).2).trans_eq e1
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma entropy {x t : ℝ} (hx : -1 ≤ x) (ht : 0 < t) :
    1+(2*x-(2/3)*x^3-4/3) + x^2*Real.log t ≤ t := by
  rcases le_or_gt x 0 with h|h
  · have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) (sq_nonneg x)
    have h2 : x^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 ht.le, mul_le_mul_of_nonpos_right h2 h,
      sq_nonneg x]
  have ha := errH_nonneg h
  unfold errH at ha
  have hh := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos
    (div_pos ht (sq_pos_of_pos h))) (sq_nonneg x)
  rw [Real.log_div ht.ne' (sq_pos_of_pos h).ne',Real.log_pow,sub_mul,sub_mul,div_mul_cancel₀ _ (sq_pos_of_pos h).ne'] at hh
  push_cast at hh
  linarith

/-! A three-node formula. The central node c may be replaced by the tangent
there, evaluated at y. This makes it possible to cover an interval of apices. -/

structure Rule where
  p : Trial
  l : V
  r : V
  c : V
  y : V
  u : V
  e : V
  v : V

namespace Rule
def atNodes (b : Rule) (f : ℝ → ℝ) (m : ℝ) :=
 b.u.v*f b.l.v + b.v.v*f b.r.v + b.e.v*(f b.c.v+(b.y.v-b.c.v)*m)
def nodeLog (b : Rule) (t : ℝ) := b.atNodes (lg t) (t/(1+t*b.c.v))

structure Valid (b : Rule) : Prop where
  support : ∀ x ∈ Ioo (-1:ℝ) 1, -1 ≤ b.p.val x
  left : b.l.v ∈ Ioo (-1:ℝ) 1
  right : b.r.v ∈ Ioo (-1:ℝ) 1
  cen : b.c.v ∈ Ioo (-1:ℝ) 1
  posL : 0 ≤ b.u.v
  posR : 0 ≤ b.v.v
  posE : 0 ≤ b.e.v
  mass : b.u.v+b.v.v+b.e.v = b.p.N.v
  test : ∀ t ∈ Icc (-1:ℝ) 1, b.nodeLog t ≤ b.p.lin (lg t)

lemma add_nodes (b : Rule) (f g : ℝ → ℝ) (m n : ℝ) :
    b.atNodes (fun x => f x + g x) (m+n) = b.atNodes f m + b.atNodes g n := by
  unfold atNodes; ring

def corr (b : Rule) (t : ℝ) (flag : Bool) :=
 if flag then b.nodeLog t else b.p.lin (lg t)
def base (b : Rule) (i j : Bool) :=
 b.p.cost.v + D.v * (b.p.mom 2).v - b.corr 1 i - b.corr (-1) j
def level (b : Rule) (i j : Bool) (s t : ℝ) :=
 b.base i j + b.p.N.v * Real.log (2*W.v/(t-s))

end Rule

inductive Potential : (ℝ → ℝ) → Prop where
 | const (a : ℝ) : Potential (fun _ => a)
 | root (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : Potential (lg t)
 | plus {f g : ℝ → ℝ} : Potential f → Potential g → Potential (fun x => f x+g x)

lemma inner {t x : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (hx : x ∈ Ioo (-1:ℝ) 1) :
    0 < 1+t*x := by
  have hh : |t*x| < 1 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr ht) (abs_nonneg x)).trans_lt
      (by simpa using abs_lt.mpr hx)
  linarith [(abs_lt.mp hh).1]

def endLog (t : ℝ) (i : Bool) (x : ℝ) := if i then lg t x else 0
def totalLog (f : ℝ → ℝ) (i j : Bool) (x : ℝ) := f x+endLog 1 i x+endLog (-1) j x

def Tangent (f : ℝ → ℝ) (c m : ℝ) :=
  ∀ x ∈ Ioo (-1:ℝ) 1, f x ≤ f c + (x-c)*m

lemma lg_tan (t c : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) (hc : c ∈ Ioo (-1:ℝ) 1) :
    Tangent (lg t) c (t/(1+t*c)) := by
  intro x hx
  have h1 := inner ht hx
  have h2 := inner ht hc
  have h := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  rw [Real.log_div h1.ne' h2.ne'] at h
  unfold lg
  rw [← mul_div_assoc]
  apply (sub_le_iff_le_add'.mp _)
  apply h.trans
  rw [div_sub_one h2.ne',div_le_div_iff_of_pos_right h2]
  linarith

lemma Potential.int {f : ℝ → ℝ} (hf : Potential f) :
    IntervalIntegrable f volume (-1:ℝ) 1 := by
  induction hf with
  | const => exact intervalIntegrable_const
  | root => exact lg_int _
  | plus _ _ h k => exact h.add k

lemma Tangent.plus {f g : ℝ → ℝ} {c m n : ℝ} (hf : Tangent f c m) (hg : Tangent g c n) :
    Tangent (fun x => f x + g x) c (m+n) := by
  intro x hx
  linarith [hf x hx,hg x hx]

lemma Potential.bound {f : ℝ → ℝ} (hf : Potential f) {c : ℝ} (hc : c ∈ Ioo (-1:ℝ) 1) :
    ∃ m, Tangent f c m ∧ ∀ b : Rule, b.Valid → b.c.v = c →
      b.atNodes f m ≤ b.p.lin f := by
  induction hf with
  | const a =>
    refine ⟨0,by intro x _; simp,?_⟩
    intro b hb _
    rw [b.p.lin_const,← hb.mass,Rule.atNodes]
    exact le_of_eq (by ring)
  | root t ht =>
    refine ⟨_,lg_tan t c ht hc,?_⟩
    rintro b hb rfl
    exact hb.test t ht
  | plus _ _ h k =>
    obtain ⟨m,hm,em⟩ := h
    obtain ⟨n,hn,en⟩ := k
    refine ⟨_,hm.plus hn,?_⟩
    intro b hb e
    rw [Rule.add_nodes,Trial.lin_add]
    exact add_le_add (em b hb e) (en b hb e)

lemma end_potential (s : ℝ) (h : s ∈ Icc (-1:ℝ) 1) (i : Bool) :
    Potential (endLog s i) := by
  cases i
  · exact Potential.const 0
  · exact Potential.root s h

lemma end_bound {s c : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) (i : Bool)
    (hc : c ∈ Ioo (-1:ℝ) 1) :
    ∃ m, Tangent (endLog s i) c m ∧ ∀ b : Rule, b.c.v = c →
       b.atNodes (endLog s i) m = b.p.lin (endLog s i) + b.corr s i - b.p.lin (lg s) := by
  cases i
  · refine ⟨0,by intro _ _; simp [endLog],?_⟩
    intros; rw [show endLog s false = fun _ => 0 from rfl]; simp [Rule.atNodes,Rule.corr,Trial.lin_const]
  · refine ⟨_,lg_tan s c hs hc,?_⟩
    rintro b rfl
    unfold Rule.corr
    rw [show endLog s true = lg s from rfl]; simp [Rule.nodeLog]

lemma Potential.total {f : ℝ → ℝ} (hf : Potential f) (i j : Bool) :
    Potential (totalLog f i j) :=
  (hf.plus (end_potential 1 (by norm_num) i)).plus (end_potential (-1) (by norm_num) j)

def gain (p : Trial) (s t : ℝ) (F : ℝ → ℝ) :=
 p.cost.v + D.v * (p.mom 2).v - p.lin (lg 1) - p.lin (lg (-1)) +
   p.N.v * Real.log (2*W.v/(t-s)) + p.lin F

lemma Potential.total_bound {f : ℝ → ℝ} (hf : Potential f) {c : ℝ}
    (hc : c ∈ Ioo (-1:ℝ) 1) (i j : Bool) :
    ∃ m, Tangent (totalLog f i j) c m ∧ ∀ (b : Rule) (s t : ℝ), b.Valid → b.c.v = c →
      b.level i j s t + b.atNodes (totalLog f i j) m ≤ gain b.p s t (totalLog f i j) := by
  obtain ⟨m,hm,em⟩ := hf.bound hc
  obtain ⟨l,hl,el⟩ := end_bound (s:=1) (by norm_num) i hc
  obtain ⟨r,hr,er⟩ := end_bound (s:=-1) (by norm_num) j hc
  refine ⟨_,(hm.plus hl).plus hr,?_⟩
  intro b s t hb ec
  unfold gain totalLog Rule.level Rule.base
  rw [Rule.add_nodes,Rule.add_nodes,Trial.lin_add,Trial.lin_add,el b ec,er b ec]
  linarith [em b hb ec]

def compareF (p : Trial) (s t : ℝ) (F : ℝ → ℝ) (x : ℝ) :=
  1+(2*p.val x-(2/3)*p.val x^3-4/3)+p.val x^2*
    (D.v*x^2 - lg 1 x - lg (-1) x + Real.log (2*W.v/(t-s)) + F x)

lemma compare_av (p : Trial) (s t : ℝ) (F : ℝ → ℝ) :
    av (compareF p s t F) = 1 + gain p s t F := by
  rw [show av (compareF p s t F) =
      av (fun x => 1+(2*p.val x-(2/3)*p.val x^3-4/3)) +
      p.lin (fun x => D.v*x^2-lg 1 x-lg (-1) x+Real.log (2*W.v/(t-s))+F x) from
        av_add _ _,av_add,av_one,← p.cost_eq,p.lin_add,p.lin_add,p.lin_sub,p.lin_sub,
     p.lin_mul,p.lin_const,← p.mom_eq]
  unfold gain
  ring

lemma ker_pos {x : ℝ} (h : x ∈ Ioo (-1:ℝ) 1) : 0 < ker D.v x :=
  mul_pos (by nlinarith [h.1,h.2]) (Real.exp_pos _)

lemma compare_on {f F : ℝ → ℝ} {s t x : ℝ} {p : Trial}
    (hp : -1 ≤ p.val x) (hst : s < t) (hx : x ∈ Ioo (-1:ℝ) 1)
    (hf : 0 < f x) (hF : F x = Real.log (f x)) :
    ker D.v x * compareF p s t F x ≤ (2*W.v/(t-s))*f x := by
  have hk := ker_pos hx
  have hw := wp
  have hr := sub_pos.mpr hst
  have hc : 0 < 2*W.v/(t-s) := by positivity
  have he := entropy hp (div_pos (mul_pos hc hf) hk)
  have hl : Real.log (ker D.v x) = lg 1 x+lg (-1) x - D.v*x^2 := by
    have h1 : 0 < 1+x := by linarith [hx.1]
    have h2 : 0 < 1-x := by linarith [hx.2]
    simp only [ker,lg,one_mul,neg_one_mul,← sub_eq_add_neg]
    rw [show 1-x^2 = (1+x)*(1-x) by ring,Real.log_mul (mul_pos h1 h2).ne' (Real.exp_pos _).ne',
      Real.log_mul h1.ne' h2.ne',Real.log_exp]
    ring
  rw [Real.log_div (mul_pos hc hf).ne' hk.ne',Real.log_mul hc.ne' hf.ne',hl] at he
  rw [mul_comm,← le_div_iff₀ hk]
  unfold compareF
  rw [hF]
  linarith

lemma gain_suffices {f F : ℝ → ℝ} {s t : ℝ} {p : Trial}
    (hp : ∀ x ∈ Ioo (-1:ℝ) 1, -1 ≤ p.val x) (hst : s < t)
    (hf : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < f x)
    (hF : ∀ x ∈ Ioo (-1:ℝ) 1, F x = Real.log (f x)) (hP : Potential F)
    (hc : IntervalIntegrable f volume (-1:ℝ) 1) (h : 0 ≤ gain p s t F) :
    J.v ≤ (2*W.v/(t-s))*(∫ x in (-1:ℝ)..1, f x) := by
  have hi : IntervalIntegrable (compareF p s t F) volume (-1:ℝ) 1 := by
    apply IntervalIntegrable.add
    · have := p.cont
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    · apply IntervalIntegrable.continuousOn_mul _ (p.cont.pow 2).continuousOn
      exact ((((Continuous.intervalIntegrable (u:=fun x : ℝ => D.v*x^2) (by fun_prop) _ _).sub
        (lg_int 1)).sub (lg_int (-1))).add intervalIntegrable_const).add hP.int
  have h1 : 1 ≤ av (compareF p s t F) := by rw [compare_av]; linarith
  rw [av,le_div_iff₀ jp,one_mul] at h1
  have h2 := linI_mono (hi.continuousOn_mul (ker_cont D.v).continuousOn)
    (hc.const_mul (2*W.v/(t-s))) (fun _ hx => compare_on (hp _ hx) hst hx (hf _ hx) (hF _ hx))
  rw [linI_eq (hc.const_mul _),intervalIntegral.integral_const_mul] at h2
  exact h1.trans h2

namespace V
@[simp] lemma v6 : (6:V).v = 6 := Nat.cast_ofNat
@[simp] lemma v7 : (7:V).v = 7 := Nat.cast_ofNat
@[simp] lemma v8 : (8:V).v = 8 := Nat.cast_ofNat
@[simp] lemma v9 : (9:V).v = 9 := Nat.cast_ofNat
end V

def trunc (m : ℕ → ℝ) (t : ℝ) :=
  t*m 1-t^2/2*m 2+t^3/3*m 3-t^4/4*m 4+t^5/5*m 5-t^6/6*m 6+t^7/7*m 7
def alt (m : ℕ → V) :=
  m 1-m 2/2+m 3/3-m 4/4+m 5/5-m 6/6+m 7/7
def pv (m : ℕ → V) (i : ℕ) := (m i).v

lemma alt_eq (m : ℕ → V) : (alt m).v = trunc (pv m) 1 := by
  simp [alt,trunc,pv]; ring

lemma first7_eq (x t : ℝ) : first7 (t*x) = trunc (fun i => x^i) t := by
  unfold first7 trunc; ring

def signedM (p : Trial) (s : V) (i : ℕ) := s^i*p.mom i

lemma lin7 (p : Trial) (t : ℝ) (s : V) :
    p.lin (fun x => first7 (t*(s.v*x))) = trunc (pv (signedM p s)) t := by
  simp only [first7_eq,trunc,mul_pow,pv,signedM,V.mul_v,V.pow_v,Trial.mom_eq,
    Trial.lin_add,Trial.lin_sub,Trial.lin_mul]

lemma lower_int (p : Trial) (s : V) (hs : s.v=1 ∨ s.v= -1)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    trunc (pv (signedM p s)) t - t^8/8*pv (signedM p s) 8 +
       t^9*((p.ml s).v - (alt (signedM p s)).v + pv (signedM p s) 8/8) ≤
       p.lin (lg (t*s.v)) := by
  have hl : p.lin (fun x => lowLog t (s.v*x)) ≤ p.lin (lg (t*s.v)) := by
    apply p.lin_mono _ (lg_int _)
    · intro x hx
      rw [lg,mul_assoc]
      exact lowLog_le (by rcases hs with h|h <;> rw [h] <;> linarith [hx.1,hx.2]) ht
    · apply IntervalIntegrable.add
      · unfold first7; exact Continuous.intervalIntegrable (by fun_prop) _ _
      · apply IntervalIntegrable.const_mul
        apply IntervalIntegrable.add
        · apply IntervalIntegrable.sub (lg_int _)
          unfold first7; exact Continuous.intervalIntegrable (by fun_prop) _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hm : p.lin (fun x => first7 (s.v*x)) = (alt (signedM p s)).v := by
    simpa only [alt_eq,one_mul] using lin7 p 1 s
  have hp : p.lin (fun x => (s.v*x)^8/8) = pv (signedM p s) 8/8 := by
    rw [show (fun x : ℝ => (s.v*x)^8/8) = (fun x => (s.v^8/8)*x^8) by ext; ring,
       p.lin_mul]
    simp only [pv,signedM,V.mul_v,V.pow_v,Trial.mom_eq]; ring
  have he : p.lin (fun x => (t*(s.v*x))^8/8) = t^8/8*pv (signedM p s) 8 := by
    rw [show (fun x => (t*(s.v*x))^8/8) = fun x => t^8*((s.v*x)^8/8) by ext; ring,
      p.lin_mul,hp]; ring
  unfold lowLog at hl
  rw [p.lin_add,p.lin_sub,p.lin_mul,p.lin_add,p.lin_sub,lin7,he,hm,hp] at hl
  rw [Trial.ml_eq _ s hs]
  exact hl

namespace Rule

def node (b : Rule) (g : V → V) := b.u*g b.l + b.v*g b.r + b.e*g b.c
def signedQ (b : Rule) (s : V) (i : ℕ) := b.node (fun x => (s*x)^i)
def cap8 (z : V) := z^8*((1+2*(3*z/4))/8)/(1+3*z/4)^2
def cap9 (z : V) := z^9/9/(1+3*z/4)^2
def q8 (b : Rule) (s : V) := b.node (fun x => cap8 (s*x))
def q9 (b : Rule) (s : V) := b.node (fun x => cap9 (s*x))

lemma top_eq (s x : V) (t : ℝ) :
    topLog t (s.v*x.v) = trunc (fun i => (s.v*x.v)^i) t -
      t^8 * (cap8 (s*x)).v + t^9 * (cap9 (s*x)).v := by
  simp only [topLog,first7_eq,cap8,cap9,V.div_v,V.mul_v,V.pow_v,V.add_v,V.one_v,V.v2,
    V.v3,V.v4,V.v8,V.v9,div_eq_mul_inv]
  ring

lemma upper_sum (b : Rule) (s : V) (t : ℝ) :
    b.u.v * topLog t (s.v*b.l.v)+b.v.v*topLog t (s.v*b.r.v)+
       b.e.v*topLog t (s.v*b.c.v) =
     trunc (pv (b.signedQ s)) t - t^8*(b.q8 s).v + t^9*(b.q9 s).v := by
  rw [top_eq,top_eq,top_eq]
  simp only [trunc,pv,signedQ,node,q8,q9,V.add_v,V.mul_v,V.pow_v]
  ring

lemma upper_nodes (b : Rule) (s : V) (hs : s.v=1 ∨ s.v= -1)
    (hl : b.l.v ∈ Ioo (-1:ℝ) 1) (hr : b.r.v ∈ Ioo (-1:ℝ) 1) (hc : b.c.v ∈ Ioo (-1:ℝ) 1)
    (h₁ : 0 ≤ b.u.v) (h₂ : 0 ≤ b.v.v) (h₃ : 0 ≤ b.e.v)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    b.nodeLog (t*s.v) ≤
      trunc (pv (b.signedQ s)) t - t^8*(b.q8 s).v + t^9*(b.q9 s).v +
        b.e.v*(b.y.v-b.c.v)*(t*s.v/(1+t*s.v*b.c.v)) := by
  have hu (x : ℝ) (h : x ∈ Ioo (-1:ℝ) 1) : lg (t*s.v) x ≤ topLog t (s.v*x) := by
    rw [lg,mul_assoc]
    exact le_topLog (by rcases hs with he|he <;> rw [he] <;> linarith [h.1,h.2]) ht
  rw [← upper_sum,nodeLog,atNodes]
  linarith [mul_le_mul_of_nonneg_left (hu _ hl) h₁,mul_le_mul_of_nonneg_left (hu _ hr) h₂,
    mul_le_mul_of_nonneg_left (hu _ hc) h₃]

def mean (b : Rule) : Prop :=
  b.u.v*b.l.v + b.v.v*b.r.v + b.e.v*b.y.v = b.p.M.v

lemma lead (b : Rule) (s : V) (hm : b.mean) :
    pv (signedM b.p s) 1 - pv (b.signedQ s) 1 = b.e.v*(b.y.v-b.c.v)*s.v := by
  simp only [pv,signedM,signedQ,node,V.mul_v,V.pow_v,V.add_v,pow_one]
  unfold mean Trial.M at hm
  rw [← hm]
  ring

def hor : List V → ℝ → ℝ
 | [], _ => 0
 | a::r, t => a.v + t*hor r t

def diff (b : Rule) (s : V) (i : ℕ) := (b.signedQ s i - signedM b.p s i) / V.num i

def d2 (b : Rule) (s : V) := b.diff s 2 +
    b.e*(b.y-b.c)*s*s*b.c
def d3 (b : Rule) (s : V) := s*b.c*b.diff s 2 - b.diff s 3

def trail (b : Rule) (s : V) : List V :=
 let k := s*b.c
 let a := b.q8 s - signedM b.p s 8/8
 let z := b.p.ml s - alt (signedM b.p s) + signedM b.p s 8/8 - b.q9 s
 [b.diff s 4-k*b.diff s 3,k*b.diff s 4-b.diff s 5,b.diff s 6-k*b.diff s 5,
  k*b.diff s 6-b.diff s 7,a-k*b.diff s 7,z+k*a,k*z]

def co (b : Rule) (s : V) : List V := b.d2 s :: b.d3 s :: b.trail s

def lower (b : Rule) (s : V) (t : ℝ) :=
    trunc (pv (signedM b.p s)) t - t^8/8*pv (signedM b.p s) 8 +
       t^9*((b.p.ml s).v - (alt (signedM b.p s)).v + pv (signedM b.p s) 8/8)

def upper (b : Rule) (s : V) (t : ℝ) :=
      trunc (pv (b.signedQ s)) t - t^8*(b.q8 s).v + t^9*(b.q9 s).v

set_option maxHeartbeats 1400000 in
lemma hor_eq (b : Rule) (s : V) (t : ℝ) (hm : b.mean) :
    (1+t*s.v*b.c.v)*(b.lower s t - b.upper s t) -
      b.e.v*(b.y.v-b.c.v)*(t*s.v) = t^2*hor (b.co s) t := by
  have he := b.lead s hm
  rw [lower,upper,trunc,trunc,sub_eq_iff_eq_add.mp he]
  simp only [co,trail,d2,d3,diff,hor,pv,V.mul_v,V.sub_v,V.add_v,V.div_v,V.num_v,
    Nat.cast_ofNat,V.v8]
  ring

lemma valid (b : Rule) (hp : ∀ x ∈ Ioo (-1:ℝ) 1, -1 ≤ b.p.val x)
    (hl : b.l.v ∈ Ioo (-1:ℝ) 1) (hr : b.r.v ∈ Ioo (-1:ℝ) 1) (hc : b.c.v ∈ Ioo (-1:ℝ) 1)
    (h₁ : 0 ≤ b.u.v) (h₂ : 0 ≤ b.v.v) (h₃ : 0 ≤ b.e.v)
    (hn : b.u.v+b.v.v+b.e.v=b.p.N.v) (hm : b.mean)
    (hp' : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ hor (b.co 1) t)
    (hm' : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ hor (b.co (-1)) t) : b.Valid := by
  refine ⟨hp,hl,hr,hc,h₁,h₂,h₃,hn,?_⟩
  have sub (s : V) (hs : s.v=1 ∨ s.v= -1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (h : 0 ≤ hor (b.co s) t) : b.nodeLog (t*s.v) ≤ b.p.lin (lg (t*s.v)) := by
    apply (b.upper_nodes s hs hl hr hc h₁ h₂ h₃ ht).trans
    apply le_trans _ (lower_int b.p s hs ht)
    have he : 0 < 1+t*s.v*b.c.v := inner (by rcases hs with hh|hh <;>
      rw [hh] <;> constructor <;> linarith [ht.1,ht.2]) hc
    change b.upper s t + _ ≤ b.lower s t
    rw [← mul_div_assoc, ← le_sub_iff_add_le',div_le_iff₀ he]
    linarith only [b.hor_eq s t hm, mul_nonneg (sq_nonneg t) h]
  intro t ht
  rcases le_total 0 t with h|h
  · simpa only [V.one_v,mul_one] using sub 1 (Or.inl V.one_v) t ⟨h,ht.2⟩ (hp' _ ⟨h,ht.2⟩)
  · have ht' : -t ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [ht.1]⟩
    simpa using sub (-1) (by simp) (-t) ht' (hm' _ ht')
end Rule

/-! Nonnegativity of short polynomials. Partial sums give a lower bound on
[0,1]. Near a small positive minimum one first divides twice about a trial point. -/
namespace PolyCheck
open Rule

def scan (a s : V) : List V → Bool
 | [] => s.good
 | b::r => let k := s+a*b; k.good && scan a k r

lemma scan_spec {a s : V} {l : List V} (h : scan a s l)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ s.v + a.v * hor l t := by
  induction l generalizing s with
  | nil => simpa [hor] using V.good_spec (show s.good from h)
  | cons b r ih =>
    simp only [scan,Bool.and_eq_true] at h
    have h0 := V.good_spec h.1
    have h1 := ih h.2
    rw [V.add_v,V.mul_v] at h0 h1
    rw [hor]
    have := ht.1
    have hp := sub_nonneg.mpr ht.2
    linear_combination (1-t)*h0 + t*h1

def splitP (z : V) : List V → V × List V
 | [] => (0,[])
 | a::r =>
   let b := splitP z r
   (a + z*b.1,b.1::b.2)

lemma split_spec (z : V) (l : List V) (t : ℝ) :
    hor l t = (splitP z l).1.v + (t-z.v)*hor (splitP z l).2 t := by
  induction l with
  | nil => simp [splitP,hor]
  | cons a r ih =>
    simp only [splitP,hor,V.add_v,V.mul_v]
    rw [ih]
    ring

def quad (z : V) (l : List V) : Bool :=
 let a := splitP z l
 let b := splitP z a.2
 a.1.pos && scan (4*a.1) (-(b.1*b.1)) b.2

lemma quad_spec {z : V} {l : List V} (h : quad z l)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ hor l t := by
  let a := splitP z l
  let b := splitP z a.2
  have h0 : a.1.pos ∧ scan (4*a.1) (-(b.1*b.1)) b.2 := (Bool.and_eq_true _ _).mp h
  have ha := V.pos_spec h0.1
  have hb := scan_spec h0.2 ht
  rw [V.neg_v,V.mul_v,V.mul_v,V.v4] at hb
  rw [split_spec z l]
  change 0 ≤ a.1.v + (t-z.v)*hor a.2 t
  rw [split_spec z a.2]
  change 0 ≤ a.1.v + (t-z.v)*(b.1.v+(t-z.v)*hor b.2 t)
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4*a.1.v by positivity)
  linear_combination (t-z.v)^2 * hb + sq_nonneg (2*a.1.v + b.1.v*(t-z.v))

def sums (x : V) : List V → V × List V
 | [] => (x,[])
 | y::l =>
   let b := sums (x+y) l
   (b.1,(x+y)::b.2)

lemma sums_spec (x : V) (l : List V) (t : ℝ) :
    x.v + hor l t = (1-t)*hor (sums x l).2 t + t^l.length*(sums x l).1.v := by
  induction l generalizing x with
  | nil => simp [sums,hor]
  | cons y r ih =>
    simp only [sums,hor,List.length_cons,pow_succ,V.add_v]
    have he := ih (x+y)
    rw [V.add_v] at he
    linear_combination t * he

def basic (k : ℕ) (l : List V) : Bool :=
 if Nat.beq k 0 then scan 1 0 l else quad (V.num (Nat.sub k 1)/128) l

def poly (k : ℕ) (l : List V) : Bool :=
 if Nat.blt k 256 then basic k l else
 let a := sums 0 l
 a.1.good && (if Nat.blt k 512 then basic (Nat.sub k 256) a.2 else
 let b := sums 0 a.2
 b.1.good && basic (Nat.sub k 512) b.2)

lemma basic_spec {k : ℕ} {l : List V} (h : basic k l)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ hor l t := by
  unfold basic at h
  split at h
  · simpa using scan_spec h ht
  · exact quad_spec h ht

lemma sums_pos {l : List V} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hs : (sums 0 l).1.good) (h : 0 ≤ hor (sums 0 l).2 t) : 0 ≤ hor l t := by
  have he := sums_spec 0 l t
  rw [V.zero_v,zero_add] at he
  rw [he]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) h)
    (mul_nonneg (pow_nonneg ht.1 _) (V.good_spec hs))

lemma poly_spec {k : ℕ} {l : List V} (h : poly k l)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ hor l t := by
  simp only [poly] at h
  split at h
  · exact basic_spec h ht
  rw [Bool.and_eq_true] at h
  apply sums_pos ht h.1
  have ha := h.2
  split at ha
  · exact basic_spec ha ht
  rw [Bool.and_eq_true] at ha
  exact sums_pos ht ha.1 (basic_spec ha.2 ht)

def supp (p : Trial) : Bool :=
 scan 1 0 [1+p.a,p.b,p.c,p.d] && scan 1 0 [1+p.a,-p.b,p.c,-p.d]

lemma supp_spec {p : Trial} (h : supp p) (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    -1 ≤ p.val x := by
  simp only [supp,Bool.and_eq_true] at h
  rw [Trial.val]
  rcases le_total 0 x with h0|h0
  · have ha := scan_spec h.1 (t:=x) ⟨h0,hx.2.le⟩
    simp only [hor,V.zero_v,V.one_v,V.add_v] at ha
    linarith
  · have ha := scan_spec h.2 (t:=-x) ⟨by linarith,by linarith [hx.1]⟩
    simp only [hor,V.zero_v,V.one_v,V.add_v,V.neg_v] at ha
    linarith

def inside (x : V) := V.lt (-1) x && V.lt x 1
lemma inside_spec {x : V} (h : inside x) : x.v ∈ Ioo (-1:ℝ) 1 := by
  simp only [inside,Bool.and_eq_true] at h
  exact ⟨by simpa using V.lt_of h.1,by simpa using V.lt_of h.2⟩

def check (b : Rule) (m n : ℕ) :=
  supp b.p && inside b.l && inside b.r && inside b.c &&
    b.u.good && b.v.good && b.e.good && poly m (b.co 1) && poly n (b.co (-1))

lemma check_spec {b : Rule} {m n : ℕ} (h : check b m n)
    (hn : b.u.v+b.v.v+b.e.v=b.p.N.v) (hm : b.mean) : b.Valid := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp,hl⟩,hr⟩,hc⟩,h₁⟩,h₂⟩,h₃⟩,ht⟩,ht'⟩ := h
  exact b.valid (supp_spec hp) (inside_spec hl) (inside_spec hr) (inside_spec hc)
    (V.good_spec h₁) (V.good_spec h₂) (V.good_spec h₃) hn hm
    (fun _ hx => poly_spec ht hx) (fun _ hx => poly_spec ht' hx)
end PolyCheck

def blend (p : Trial) (l r c y e : V) : Rule :=
 let u := (p.N*r-p.M-e*(r-y))/(r-l)
 ⟨p,l,r,c,y,u,e,p.N-u-e⟩

lemma blend_spec {p : Trial} {l r c y e : V} {m n : ℕ} (hl : l.lt r)
    (h : PolyCheck.check (blend p l r c y e) m n) : (blend p l r c y e).Valid := by
  have hr := sub_pos.mpr (V.lt_of hl)
  apply PolyCheck.check_spec h
  · simp only [blend,V.sub_v]
    ring
  · simp only [Rule.mean,blend,V.sub_v,V.mul_v,V.div_v]
    field_simp
    ring

/-! Covering all triangles. At a fixed apex we only have to test the corners
of each rectangle of base endpoints. Indeed the sign of the derivative in
one endpoint can only switch from positive to negative. -/
def arm (l c y x : ℝ) := log (l-x) - log (c-x) - (y-c)/(c-x)

def edge (k n u l c y t x : ℝ) :=
    k - n*log (t-x) + u*arm l c y x

def turn (l c y t x : ℝ) :=
  ((t-x)/(c-x))*((y-l+(c-l)^2/(l-x))/(c-x))

lemma edge_der (k n u l c y t x : ℝ) (hl : x < l) (hc : l < c) (ht : c < t) :
    HasDerivAt (edge k n u l c y t)
      ((n-u*turn l c y t x)/(t-x)) x := by
  have hL := sub_pos.mpr hl
  have hC := sub_pos.mpr (hl.trans hc)
  have hT := sub_pos.mpr ((hl.trans hc).trans ht)
  have hd (a : ℝ) : HasDerivAt (fun x : ℝ => a-x) (-1) x := (hasDerivAt_id' x).const_sub _
  have ha := (((hd l).log hL.ne').fun_sub ((hd c).log hC.ne')).fun_sub
     ((hasDerivAt_const x (y-c)).div (hd c) hC.ne')
  convert ((((hd t).log hT.ne').const_mul n).const_sub k).fun_add (ha.const_mul u) using 1
  all_goals try rfl
  unfold turn
  field_simp
  ring

lemma turn_mono {l c y t a b : ℝ} (hab : a ≤ b) (hl : b < l)
    (hc : l < c) (hy : l < y) (ht : c < t) : turn l c y t a ≤ turn l c y t b := by
  have hb := sub_pos.mpr hl
  have ha := sub_pos.mpr (hab.trans_lt hl)
  have hbc := sub_pos.mpr (hl.trans hc)
  have hac := sub_pos.mpr ((hab.trans_lt hl).trans hc)
  have hyt := sub_pos.mpr hy
  have hb' := sub_pos.mpr ((hl.trans hc).trans ht)
  unfold turn
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [div_le_div_iff₀ hac hbc]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr ht.le)]
  · apply div_le_div₀
    · positivity
    · exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) hb (by linarith))
    · exact hbc
    · linarith

lemma edge_min {k n u l c y t a b x : ℝ} (hu : 0 ≤ u)
    (hl : b < l) (hc : l < c) (hy : l < y) (ht : c < t)
    (hx : x ∈ Icc a b) (ha : 0 ≤ edge k n u l c y t a) (hb : 0 ≤ edge k n u l c y t b) :
    0 ≤ edge k n u l c y t x := by
  by_contra! h
  obtain ⟨hax,hxb⟩ := hx
  rcases hax.eq_or_lt with e|hax
  · exact h.not_ge (e ▸ ha)
  rcases hxb.eq_or_lt with e|hxb
  · exact h.not_ge (e.symm ▸ hb)
  have slope {v w : ℝ} (hv : v < w) (hw : w ≤ b) :=
    exists_hasDerivAt_eq_slope (edge k n u l c y t) (fun z => (n-u*turn l c y t z)/(t-z))
      hv (fun z hz => (edge_der k n u l c y t z ((hz.2.trans hw).trans_lt hl)
        hc ht).continuousAt.continuousWithinAt)
      (fun z hz => edge_der k n u l c y t z ((hz.2.le.trans hw).trans_lt hl) hc ht)
  obtain ⟨v,hv,dv⟩ := slope hax hxb.le
  obtain ⟨w,hw,dw⟩ := slope hxb le_rfl
  have htv : 0 < t-v := by linarith [hv.2]
  have htw : 0 < t-w := by linarith [hw.2]
  have e₁ := (div_lt_iff₀ htv).mp (dv.trans_lt
    (div_neg_of_neg_of_pos (sub_neg.mpr (h.trans_le ha)) (sub_pos.mpr hax)))
  have e₂ := (lt_div_iff₀ htw).mp (dw.trans_gt
    (div_pos (sub_pos.mpr (h.trans_le hb)) (sub_pos.mpr hxb)))
  have e := turn_mono (hv.2.trans hw.1).le (hw.2.trans hl) hc hy ht
  linarith [mul_le_mul_of_nonneg_left e hu]

def Rule.score (b : Rule) (i j : Bool) (s t : ℝ) :=
  b.level i j s t + b.u.v*arm b.l.v b.c.v b.y.v s +
    b.v.v*arm (-b.r.v) (-b.c.v) (-b.y.v) (-t)

structure Box where
  s : V
  S : V
  t : V
  T : V
  y : V
  Y : V

def Box.mem (z : Box) (s t y : ℝ) : Prop :=
 s ∈ Icc z.s.v z.S.v ∧ t ∈ Icc z.t.v z.T.v ∧ y ∈ Icc z.y.v z.Y.v

def Rule.Corners (b : Rule) (z : Box) (i j : Bool) : Prop :=
  0 ≤ b.score i j z.s.v z.t.v ∧ 0 ≤ b.score i j z.s.v z.T.v ∧
  0 ≤ b.score i j z.S.v z.t.v ∧ 0 ≤ b.score i j z.S.v z.T.v

lemma level_eq (b : Rule) (i j : Bool) {s t : ℝ} (h : s < t) :
    b.level i j s t = b.base i j+b.p.N.v*log (2*W.v) - b.p.N.v*log (t-s) := by
  have := wp
  rw [Rule.level,Real.log_div (by positivity) (sub_ne_zero.mpr h.ne')]
  ring

lemma Rule.in_box {b : Rule} {z : Box} {i j : Bool} {s t : ℝ}
    (hb : b.Valid) (hl : z.S.v < b.l.v) (hr : b.r.v < z.t.v)
    (h₁ : b.l.v < b.c.v) (h₂ : b.c.v < b.r.v) (h₃ : b.l.v < b.y.v) (h₄ : b.y.v < b.r.v)
    (hs : s ∈ Icc z.s.v z.S.v) (ht : t ∈ Icc z.t.v z.T.v)
    (ha : b.Corners z i j) : 0 ≤ b.score i j s t := by
  let k := b.base i j+b.p.N.v*log (2*W.v)
  have hs' : z.S.v < b.c.v := hl.trans h₁
  have ht' : b.c.v < z.t.v := h₂.trans hr
  have row (r : ℝ) (h : z.t.v ≤ r)
      (h0 : 0 ≤ b.score i j z.s.v r) (h1 : 0 ≤ b.score i j z.S.v r) :
      0 ≤ b.score i j s r := by
    let w := k+b.v.v*arm (-b.r.v) (-b.c.v) (-b.y.v) (-r)
    have he (a : ℝ) (e : a ≤ z.S.v) :
        b.score i j a r = edge w b.p.N.v b.u.v b.l.v b.c.v b.y.v r a := by
      rw [Rule.score,level_eq _ _ _ ((e.trans_lt hs').trans (ht'.trans_le h))]
      unfold edge w k
      ring
    rw [he _ (hs.1.trans hs.2)] at h0
    rw [he _ le_rfl] at h1
    rw [he _ hs.2]
    exact edge_min hb.posL hl h₁ h₃ (ht'.trans_le h) hs h0 h1
  have a := row _ le_rfl ha.1 ha.2.2.1
  have d := row _ (ht.1.trans ht.2) ha.2.1 ha.2.2.2
  let w := k+b.u.v*arm b.l.v b.c.v b.y.v s
  have he (r : ℝ) (e : z.t.v ≤ r) :
      b.score i j s r = edge w b.p.N.v b.v.v (-b.r.v) (-b.c.v) (-b.y.v) (-s) (-r) := by
    rw [Rule.score,level_eq _ _ _ ((hs.2.trans_lt hs').trans (ht'.trans_le e))]
    unfold edge w k
    rw [show -s - -r = r-s by ring]
    ring
  rw [he _ le_rfl] at a
  rw [he _ (ht.1.trans ht.2)] at d
  rw [he _ ht.1]
  exact edge_min hb.posR (neg_lt_neg hr) (neg_lt_neg h₂) (neg_lt_neg h₄)
    (neg_lt_neg (hs.2.trans_lt hs')) ⟨neg_le_neg ht.2,neg_le_neg ht.1⟩ d a

structure Over (F : ℝ → ℝ) (s t y : ℝ) : Prop where
  yi : y ∈ Ioo (-1:ℝ) 1
  yl : s ≤ y
  yr : y ≤ t
  apex : 0 ≤ F y
  left : ∀ l ∈ Ioo s y, log (l-s) - log (y-s) ≤ F l
  right : ∀ r ∈ Ioo y t, log (t-r) - log (t-y) ≤ F r

def Certifies (i j : Bool) (s t y : ℝ) : Prop :=
 ∀ f, Potential f → Over (totalLog f i j) s t y →
   ∃ p : Trial, (∀ x ∈ Ioo (-1:ℝ) 1, -1 ≤ p.val x) ∧ 0 ≤ gain p s t (totalLog f i j)

lemma arm_tan {s y l c : ℝ} (hy : s < y) (hc : s < c) :
    arm l c y s ≤ log (l-s) - log (y-s) := by
  have hY := sub_pos.mpr hy
  have hC := sub_pos.mpr hc
  have h := Real.log_le_sub_one_of_pos (div_pos hY hC)
  rw [Real.log_div hY.ne' hC.ne',div_sub_one hC.ne',sub_sub_sub_cancel_right] at h
  unfold arm
  linarith

def Rule.rate (b : Rule) (s t m : ℝ) :=
  b.e.v*m + b.u.v/(b.c.v-s)-b.v.v/(t-b.c.v)

lemma Rule.gain_mid {i j : Bool} {b : Rule} {s t y m : ℝ} {F : ℝ → ℝ}
    (hb : b.Valid) (hl : b.l.v ∈ Ioo s y) (hr : b.r.v ∈ Ioo y t)
    (hc : b.c.v ∈ Ioo s t) (h : Over F s t y) (hm : Tangent F b.c.v m)
    (he : b.level i j s t + b.atNodes F m ≤ gain b.p s t F)
    (ha : 0 ≤ b.score i j s t) (hd : 0 ≤ (b.y.v-y)*b.rate s t m) :
    0 ≤ gain b.p s t F := by
  have hu := (arm_tan (l:=b.l.v) (hl.1.trans hl.2) hc.1).trans (h.left _ hl)
  have hv : arm (-b.r.v) (-b.c.v) (-y) (-t) ≤ F b.r.v := by
    have hg := arm_tan (l:=-b.r.v) (neg_lt_neg (hr.1.trans hr.2)) (neg_lt_neg hc.2)
    rw [show -b.r.v - -t = t-b.r.v by ring,show -y - -t = t-y by ring] at hg
    exact hg.trans (h.right _ hr)
  have hw : 0 ≤ F b.c.v + (y-b.c.v)*m := h.apex.trans (hm _ h.yi)
  apply le_trans _ he
  simp only [Rule.score,Rule.rate,Rule.atNodes,arm,show -b.c.v - -t = t-b.c.v by ring,
    div_eq_mul_inv] at ha hd hu hv ⊢
  have h₁ := hb.posL
  have h₂ := hb.posR
  have h₃ := hb.posE
  linear_combination ha+hd+b.u.v*hu+b.v.v*hv+b.e.v*hw

lemma choose_rate {a b : Rule} {s t y : ℝ} (m : ℝ)
    (h : a.c.v ∈ Ioo s t) (hc : b.c.v=a.c.v)
    (hy : y ∈ Icc a.y.v b.y.v) (ha : 0 < a.e.v) (hb : 0 < b.e.v)
    (hl : a.u.v*b.e.v ≤ b.u.v*a.e.v) (hr : b.v.v*a.e.v ≤ a.v.v*b.e.v) :
    0 ≤ (a.y.v-y)*a.rate s t m ∨ 0 ≤ (b.y.v-y)*b.rate s t m := by
  rcases le_total (a.rate s t m) 0 with hu|hu
  · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.1) hu)
  right
  apply mul_nonneg (sub_nonneg.mpr hy.2)
  apply nonneg_of_mul_nonneg_left _ ha
  have h1 := div_le_div_of_nonneg_right hl (sub_nonneg.mpr h.1.le)
  have h2 := div_le_div_of_nonneg_right hr (sub_nonneg.mpr h.2.le)
  simp only [Rule.rate,hc,div_eq_mul_inv] at hu h1 h2 ⊢
  linear_combination b.e.v*hu + h1 + h2

def Rule.basV (b : Rule) (i j : Bool) : V :=
 let f (u : V) (k : Bool) :=
   if k then b.u*(1+u*b.l).ln+b.v*(1+u*b.r).ln+
     b.e*((1+u*b.c).ln+(b.y-b.c)*(u/(1+u*b.c))) else b.p.ml u
 b.p.cost+D*b.p.mom 2-f 1 i-f (-1) j

lemma Rule.basV_eq (b : Rule) (i j : Bool) : (b.basV i j).v = b.base i j := by
  have he := b.p.ml_eq 1 (Or.inl V.one_v)
  have hm := b.p.ml_eq (-1) (by simp)
  cases i <;> cases j <;>
    simp only [basV,base,corr,nodeLog,atNodes,V.sub_v,V.add_v,V.mul_v,V.div_v,
      V.ln_v,he,hm,V.neg_v,V.one_v,lg,Bool.false_eq_true,if_false,if_true]

def Rule.levV (b : Rule) (i j : Bool) (s t : V) : V :=
  b.basV i j + b.p.N * (2*W/(t-s)).ln

lemma Rule.levV_eq (b : Rule) (i j : Bool) (s t : V) :
    (b.levV i j s t).v = b.level i j s.v t.v := by
  simp only [levV,level,basV_eq,V.add_v,V.mul_v,V.ln_v,V.div_v,V.v2,V.sub_v]

def Rule.scoreV (b : Rule) (i j : Bool) (s t : V) : V :=
  b.levV i j s t + b.u*((b.l-s).ln-(b.c-s).ln-(b.y-b.c)/(b.c-s)) +
    b.v*((t-b.r).ln-(t-b.c).ln+(b.y-b.c)/(t-b.c))

lemma Rule.scoreV_eq (b : Rule) (i j : Bool) (s t : V) :
    (b.scoreV i j s t).v = b.score i j s.v t.v := by
  simp only [scoreV,score,levV_eq,arm,V.sub_v,V.add_v,V.mul_v,V.ln_v,V.div_v]
  rw [show -b.r.v - -t.v = t.v-b.r.v by ring,show -b.c.v - -t.v = t.v-b.c.v by ring]
  ring

def Rule.corners (b : Rule) (z : Box) (i j : Bool) :=
  (b.scoreV i j z.s z.t).good && (b.scoreV i j z.s z.T).good &&
  (b.scoreV i j z.S z.t).good && (b.scoreV i j z.S z.T).good
lemma Rule.corners_spec {b : Rule} {z : Box} {i j : Bool} (h : b.corners z i j) :
    b.Corners z i j := by
  simp only [corners,Bool.and_eq_true] at h
  simpa only [scoreV_eq,Corners] using
    And.intro (V.good_spec h.1.1.1) (And.intro (V.good_spec h.1.1.2)
      (And.intro (V.good_spec h.1.2) (V.good_spec h.2)))

def Box.mid (z : Box) := (z.y+z.Y)/2

structure Sample where
  p : Trial
  l : V
  r : V
  e : V
  E : V
  m : ℕ
  n : ℕ
  m' : ℕ
  n' : ℕ

def Sample.mid (x : Sample) (z : Box) (i j : Bool) :=
 let a := blend x.p x.l x.r z.mid z.y x.e
 let b := blend x.p x.l x.r z.mid z.Y x.E
 z.S.lt x.l && x.r.lt z.t && x.l.lt z.y && z.Y.lt x.r && x.l.lt x.r &&
   x.e.pos && x.E.pos && (a.u*x.E).below (b.u*x.e) && (b.v*x.e).below (a.v*x.E) &&
   PolyCheck.check a x.m x.n && PolyCheck.check b x.m' x.n' &&
   a.corners z i j && b.corners z i j

set_option maxRecDepth 4000 in
lemma Sample.mid_spec {x : Sample} {z : Box} {i j : Bool}
    (h : x.mid z i j) {s t y : ℝ} (hz : z.mem s t y) : Certifies i j s t y := by
  let a := blend x.p x.l x.r z.mid z.y x.e
  let b := blend x.p x.l x.r z.mid z.Y x.E
  simp only [mid,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,hlr⟩,he⟩,hE⟩,hr₁⟩,hr₂⟩,va⟩,vb⟩,ca⟩,cb⟩ := h
  have ha : a.Valid := blend_spec hlr va
  have hb : b.Valid := blend_spec hlr vb
  have hl := V.lt_of h₁
  have hr := V.lt_of h₂
  have hly := V.lt_of h₃
  have hry := V.lt_of h₄
  obtain ⟨hs,ht,hy⟩ := hz
  have hy' := hy.1.trans hy.2
  have hc₁ : x.l.v < z.mid.v := by rw [Box.mid,V.div_v,V.add_v,V.v2]; linarith
  have hc₂ : z.mid.v < x.r.v := by rw [Box.mid,V.div_v,V.add_v,V.v2]; linarith
  have hc : z.mid.v ∈ Ioo s t :=
    ⟨(hs.2.trans_lt hl).trans hc₁,hc₂.trans (hr.trans_le ht.1)⟩
  have hh : x.l.v ∈ Ioo s y := ⟨hs.2.trans_lt hl,hly.trans_le hy.1⟩
  have hk : x.r.v ∈ Ioo y t := ⟨hy.2.trans_lt hry,hr.trans_le ht.1⟩
  intro f hf ho
  obtain ⟨m,hm,hg⟩ := hf.total_bound ha.cen i j
  have e₁ := V.le_of hr₁
  have e₂ := V.le_of hr₂
  rw [V.mul_v,V.mul_v] at e₁ e₂
  refine ⟨x.p,ha.support,?_⟩
  rcases choose_rate (a:=a) (b:=b) m hc rfl (y:=y) hy (V.pos_spec he) (V.pos_spec hE)
      e₁ e₂ with h|h
  · have hw := Rule.in_box ha hl hr hc₁ hc₂ hly (hy'.trans_lt hry) hs ht
      (Rule.corners_spec ca)
    exact Rule.gain_mid (i:=i) (j:=j) (b:=a) ha hh hk hc ho hm (hg a s t ha rfl) hw h
  · have hw := Rule.in_box hb hl hr hc₁ hc₂ (hly.trans_le hy') hry hs ht
      (Rule.corners_spec cb)
    exact Rule.gain_mid (i:=i) (j:=j) (b:=b) hb hh hk hc ho hm (hg b s t hb rfl) hw h

lemma Over.side {F : ℝ → ℝ} {s t y x a b : ℝ} (h : Over F s t y)
    (hs : s ≤ a) (hx : a < x) (hxy : x ≤ y) (hy : y ≤ b) :
    log (x-a)-log (b-a) ≤ F x := by
  have Ha := sub_pos.mpr hx
  have Hb := sub_pos.mpr (hx.trans_le (hxy.trans hy))
  have Hs := sub_pos.mpr (hs.trans_lt hx)
  have Hy := sub_pos.mpr ((hs.trans_lt hx).trans_le hxy)
  have hv : (x-a)/(b-a) ≤ (x-s)/(y-s) := by
    rw [div_le_div_iff₀ Hb Hy]
    nlinarith only [mul_nonneg Hs.le (sub_nonneg.mpr hy),
       mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hxy)]
  have hu := Real.log_le_log (div_pos Ha Hb) hv
  rw [Real.log_div Ha.ne' Hb.ne',Real.log_div Hs.ne' Hy.ne'] at hu
  refine hu.trans ?_
  rcases hxy.eq_or_lt with he|he
  · rw [he,sub_self]
    exact h.apex
  exact h.left x ⟨hs.trans_lt hx,he⟩

def Sample.side (x : Sample) (z : Box) (i j : Bool) :=
 let b := blend x.p x.l x.r z.y z.y 0
 z.S.lt x.l && x.r.below z.y && x.l.lt x.r &&
   PolyCheck.check b x.m x.n &&
   (b.levV i j z.s z.T + b.u*((x.l-z.S).ln-(z.Y-z.S).ln) +
                         b.v*((x.r-z.S).ln-(z.Y-z.S).ln)).good

set_option maxRecDepth 4000 in
lemma Sample.side_spec {x : Sample} {z : Box} {i j : Bool}
    (h : x.side z i j) {s t y : ℝ} (hz : z.mem s t y) : Certifies i j s t y := by
  let b := blend x.p x.l x.r z.y z.y 0
  simp only [side,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hl,hr⟩,hlr⟩,hc⟩,ha⟩ := h
  have hb : b.Valid := blend_spec hlr hc
  have hl' := V.lt_of hl
  have hr' := V.le_of hr
  have hlr' := V.lt_of hlr
  obtain ⟨hs,ht,hy⟩ := hz
  intro f hf ho
  obtain ⟨m,hm,hg⟩ := hf.total_bound hb.cen i j
  refine ⟨b.p,hb.support,le_trans ?_ (hg b s t hb rfl)⟩
  have hu := ho.side hs.2 hl' ((hlr'.trans_le hr').le.trans hy.1) hy.2
  have hv := ho.side hs.2 (hl'.trans hlr') (hr'.trans hy.1) hy.2
  have hst := ((hs.2.trans_lt hl').trans hlr').trans_le ((hr'.trans hy.1).trans ho.yr)
  have he : 0 < t-s := sub_pos.mpr hst
  have hw := wp
  have hw' := sub_pos.mpr ((hs.1.trans_lt hst).trans_le ht.2)
  have hlog := Real.log_le_log (div_pos (show 0 < 2*W.v by positivity) hw')
    (div_le_div_of_nonneg_left (by positivity) he (sub_le_sub ht.2 hs.1))
  have hN : 0 ≤ b.p.N.v := by rw [← hb.mass]; exact add_nonneg (add_nonneg hb.posL hb.posR) hb.posE
  have he₀ : b.e.v = 0 := V.zero_v
  have hw₀ := V.good_spec ha
  simp only [V.add_v,V.sub_v,V.mul_v,V.ln_v,Rule.levV_eq] at hw₀
  change 0 ≤ b.level i j z.s.v z.T.v + b.u.v*(log (b.l.v-z.S.v)-log (z.Y.v-z.S.v)) +
    b.v.v*(log (b.r.v-z.S.v)-log (z.Y.v-z.S.v)) at hw₀
  rw [Rule.atNodes,he₀,zero_mul,add_zero]
  rw [Rule.level] at hw₀ ⊢
  have hl₀ := hb.posL
  have hr₀ := hb.posR
  change log (b.l.v-z.S.v)-_ ≤ totalLog f i j b.l.v at hu
  change log (b.r.v-z.S.v)-_ ≤ totalLog f i j b.r.v at hv
  linear_combination hw₀ + b.p.N.v*hlog + b.u.v*hu + b.v.v*hv

/- The covering is encoded as binary trees. A node cuts the current box in
two equal halves in one coordinate. A leaf contains a trial cubic, two nodes,
two weights and the choices of polynomial tests. All of these are just
hints. The predicate checked below contains all the inequalities. -/
namespace Survey

def LocalCase := ∀ s t y : ℝ, |s+W.v| ≤ 1/1000 → |t-W.v| ≤ 1/1000 →
    0 ≤ y → y ≤ 2/1000 → Certifies true true s t y

def Cover (z : Box) (i j : Bool) : Prop :=
 LocalCase → ∀ s t y, 0 ≤ y → z.mem s t y → Certifies i j s t y

def near (z : Box) (i j : Bool) :=
 let a : V := 1/1000
 i && j && V.below (-a) (z.s+W) && V.below (z.S+W) a &&
   V.below (-a) (z.t-W) && V.below (z.T-W) a && V.below z.Y (2*a)

lemma near_spec {z : Box} {i j : Bool} (h : near z i j) : Cover z i j := by
  intro hp s t y hy hz
  simp only [near,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hi,hj⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  rw [hi,hj]
  have ha := V.le_of h₁
  have hb := V.le_of h₂
  have hc := V.le_of h₃
  have hd := V.le_of h₄
  have he := V.le_of h₅
  simp only [V.neg_v,V.add_v,V.sub_v,V.div_v,V.mul_v,V.v2,V.one_v,show (1000:V).v=1000 by exact Nat.cast_ofNat (n:=1000)]
    at ha hb hc hd he
  apply hp s t y _ _ hy
  · exact hz.2.2.2.trans (by linarith)
  · rw [abs_le]; exact ⟨ha.trans (add_le_add_left hz.1.1 _),
      (add_le_add_left hz.1.2 _).trans hb⟩
  · rw [abs_le]; exact ⟨hc.trans (sub_le_sub hz.2.1.1 le_rfl),
      (sub_le_sub hz.2.1.2 le_rfl).trans hd⟩

def child (z : Box) (k : ℕ) (b : Bool) : Box :=
 if Nat.beq k 1 then
   let m := (z.s+z.S)/2
   if b then { z with s := m } else { z with S := m }
 else if Nat.beq k 2 then
   let m := (z.t+z.T)/2
   if b then { z with t := m } else { z with T := m }
 else
   let m := (z.y+z.Y)/2
   if b then { z with y := m } else { z with Y := m }

set_option maxRecDepth 3000 in
lemma halves {z : Box} (k : ℕ) {s t y : ℝ} (hz : z.mem s t y) :
    (child z k false).mem s t y ∨ (child z k true).mem s t y := by
  obtain ⟨hs,ht,hy⟩ := hz
  simp only [child,Bool.false_eq_true,if_true,if_false]
  split
  · rcases le_total s ((z.s+z.S)/2).v with h|h
    · exact Or.inl ⟨⟨hs.1,h⟩,ht,hy⟩
    · exact Or.inr ⟨⟨h,hs.2⟩,ht,hy⟩
  split
  · rcases le_total t ((z.t+z.T)/2).v with h|h
    · exact Or.inl ⟨hs,⟨ht.1,h⟩,hy⟩
    · exact Or.inr ⟨hs,⟨h,ht.2⟩,hy⟩
  rcases le_total y ((z.y+z.Y)/2).v with h|h
  · exact Or.inl ⟨hs,ht,⟨hy.1,h⟩⟩
  · exact Or.inr ⟨hs,ht,⟨h,hy.2⟩⟩

lemma join (k : ℕ) {z : Box} {i j : Bool}
    (h : Cover (child z k false) i j) (g : Cover (child z k true) i j) : Cover z i j := by
  intro hp s t y hy hz
  exact (halves k hz).elim (h hp s t y hy) (g hp s t y hy)

def readCode (w n i : ℕ) :=
 Nat.land (Nat.shiftRight n (Nat.mul i w)) (Nat.sub (Nat.shiftLeft 1 w) 1)

def pivot (i n : ℕ) :=
 if Nat.beq (Nat.land n 1) 0 then readCode 10 (Nat.shiftRight n 1) i
 else match readCode 4 (Nat.shiftRight n 1) i with
 | 0 => 0
 | 1 => 1
 | 2 => 65
 | 3 => 17
 | 4 => 33
 | 5 => 256
 | 6 => 9
 | 7 => 97
 | 8 => 129
 | 9 => 49
 | 10 => 5
 | 11 => 113
 | 12 => 25
 | 13 => 81
 | 14 => 41
 | _ => 121

/- The first 16 bits give three bit counts. Next come six signed offsets
for the cubic and the nodes, two nonnegative weights, then four polynomial
test indices, either directly or via a short table. Bit order is low first. -/
def hint (n : ℕ) : Sample :=
 let w := Nat.land n 31
 let den := Nat.land (Nat.shiftRight n 5) 31
 let e := Nat.land (Nat.shiftRight n 10) 63
 let a := Nat.shiftRight n 16
 let b := Nat.shiftRight a (Nat.mul 6 w)
 let c := Nat.shiftRight b (Nat.mul 2 e)
 let d := grid 68265369669767500000000000000000000000000000000000
 let x (i : ℕ) := (V.num (readCode w a i) - V.num (Nat.shiftLeft 1 (Nat.sub w 1))) /
                   V.num (Nat.shiftLeft 1 den)
 let y (i : ℕ) := V.num (readCode e b i) / V.num (Nat.shiftLeft 1 e)
 ⟨⟨1+x 0,4*x 1,4*x 2,6*x 3⟩,x 4-d,x 5+d,y 0,y 1,pivot 0 c,pivot 1 c,pivot 2 c,pivot 3 c⟩

/- The two low bits specify a leaf (0) or a split (1, 2, 3). For a split
the next 14 bits locate the right subtree. For a leaf the next bit selects
the central theorem or an explicit trial. The soundness proof does not
assume that the encoding is well formed or that subtrees are disjoint. -/
def verify (i j side : Bool) : ℕ → ℕ → Box → Bool
 | 0, _, _ => false
 | k+1, n, z =>
   let d := Nat.land n 3
   if Nat.beq d 0 then
     if Nat.beq (Nat.land n 4) 0 then near z i j else
     let x := hint (Nat.shiftRight n 3)
     if side then x.side z i j else x.mid z i j
   else
     let b := Nat.shiftRight n 16
     let c := Nat.shiftRight b (Nat.land (Nat.shiftRight n 2) 16383)
     verify i j side k b (child z d false) && verify i j side k c (child z d true)

lemma verify_spec {i j side : Bool} {k n : ℕ} {z : Box}
    (h : verify i j side k n z) : Cover z i j := by
  induction k generalizing n z with
  | zero => simp [verify] at h
  | succ k ih =>
    simp only [verify] at h
    split at h
    · split at h
      · exact near_spec h
      split at h
      · exact fun _ _ _ _ _ hz => Sample.side_spec h hz
      · exact fun _ _ _ _ _ hz => Sample.mid_spec h hz
    rw [Bool.and_eq_true] at h
    exact join (Nat.land n 3) (ih h.1) (ih h.2)

def start (i j side : Bool) : Box :=
 let v : V := 4/5
 let t : V := if j then 1 else v
 let a : V := 3/5
 ⟨if i then -1 else -v,-v,v,t,if side then a else 0,if side then t else a⟩

def route (z : Box) : ℕ → ℕ → Box
 | 0,_ => z
 | d+1,p => child (route z d (Nat.shiftRight p 3)) (Nat.add 1 (Nat.land (Nat.shiftRight p 1) 3))
   (Nat.beq (Nat.land p 1) 1)

def sector (i j side : Bool) := Cover (start i j side) i j

lemma survey (main : ∀ i j side, sector i j side) (loc : LocalCase)
    {i j : Bool} {s t y : ℝ} (hl : -1 ≤ s) (hr : t ≤ 1) (hs : s ≤ -(4/5))
    (ht : 4/5 ≤ t) (as : i = false → s = -(4/5)) (at' : j = false → t = 4/5)
    (hy : 0 ≤ y) (hyt : y ≤ t) : Certifies i j s t y := by
  have hs₀ : (if i then (-1:V) else -(4/5:V)).v ≤ s := by
    cases i <;> simp only [Bool.false_eq_true,if_false,if_true,V.neg_v,V.div_v,V.v4,V.v5,
      V.one_v] <;> first | exact hl | exact (as rfl).symm.le
  have ht₀ : t ≤ (if j then (1:V) else (4/5:V)).v := by
    cases j <;> simp only [Bool.false_eq_true,if_false,if_true,V.div_v,V.v4,V.v5,V.one_v] <;>
      first | exact hr | exact (at' rfl).le
  have hs₁ : s ≤ (-(4/5:V)).v := by simpa only [V.neg_v,V.div_v,V.v4,V.v5] using hs
  have ht₁ : (4/5:V).v ≤ t := by simpa only [V.div_v,V.v4,V.v5] using ht
  rcases le_total y (3/5:V).v with h|h
  · exact main i j false loc _ _ _ hy ⟨⟨hs₀,hs₁⟩,⟨ht₁,ht₀⟩,by simpa only [start,
      Bool.false_eq_true,if_false,V.zero_v] using (show y ∈ Icc (0:ℝ) (3/5:V).v from ⟨hy,h⟩)⟩
  exact main i j true loc _ _ _ hy ⟨⟨hs₀,hs₁⟩,⟨ht₁,ht₀⟩,h,hyt.trans ht₀⟩

end Survey

/-! The central box contains equality. Taylor bounds with remainders
reduce the gain here to a positive quadratic form in three variables:
change of half-width, translation of the base, position of the vertex. -/
namespace Center

def top (z : ℝ) := 1/6 + 1/3/(1+z)
def bot (z : ℝ) := 1/(2+4*z/3)

lemma log_split {z : ℝ} (h : -1 < z) : log (1+z) = z-z^2*remL z 1 := by
  rw [rem_zero h,rem_step h 0]
  push_cast
  ring

lemma log_low {z : ℝ} (hz : -1 < z) : z - top z*z^2 ≤ log (1+z) := by
  have he : (∫ r : ℝ in 0..1, r) = 1/2 := by simp
  have hf : (∫ r : ℝ in 0..1, r^2) = 1/3 := by norm_num [integral_pow]
  have h1 : IntervalIntegrable (fun r : ℝ => r) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r : ℝ => r^2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have ha : 0 < 1+z := by linarith
  have hm := intervalIntegral.integral_mono_on zero_le_one (rem_int hz 1)
    (h1.sub (h2.mul_const (z/(1+z)))) (by
      intro r hr
      have h := aff_pos hz hr
      rw [pow_one,div_le_iff₀ h]
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg (z*r)) (sub_nonneg.mpr hr.2)])
  rw [intervalIntegral.integral_sub h1 (h2.mul_const _),intervalIntegral.integral_mul_const,
    he,hf] at hm
  have hp : remL z 1 ≤ top z := hm.trans (le_of_eq (by unfold top; field_simp; ring))
  rw [log_split hz,mul_comm (top z)]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hp (sq_nonneg _))

lemma log_high {z : ℝ} (hz : -1 < z) : log (1+z) ≤ z - bot z*z^2 := by
  have he : (∫ r : ℝ in 0..1, r) = 1/2 := by simp
  have hf : (∫ r : ℝ in 0..1, r^2) = 1/3 := by norm_num [integral_pow]
  have h1 : IntervalIntegrable (fun r : ℝ => r) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun r : ℝ => r^2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  let a := 2*z/3
  have ha : 0 < 1+a := by unfold a; linarith
  have hm := intervalIntegral.integral_mono_on zero_le_one
    ((h1.const_mul (1+2*a)).sub (h2.const_mul z))
    ((rem_int hz 1).mul_const ((1+a)^2)) (by
      intro r hr
      have h := aff_pos hz hr
      rw [pow_one,div_mul_eq_mul_div,le_div_iff₀ h]
      nlinarith only [mul_nonneg hr.1 (sq_nonneg (z*r-a))])
  rw [intervalIntegral.integral_sub (h1.const_mul _) (h2.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,he,hf] at hm
  have hp : bot z ≤ remL z 1 := by
    rw [← div_le_iff₀ (sq_pos_of_pos ha)] at hm
    refine le_trans (le_of_eq ?_) hm
    have hb : 0 < 2+4*z/3 := by linarith
    rw [bot,div_eq_div_iff hb.ne' (sq_pos_of_pos ha).ne']
    unfold a; ring
  rw [log_split hz,mul_comm (bot z)]
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hp (sq_nonneg _))

def linearPart (h y : ℝ) := -h*(T.v/W.v/(W.v-T.v))-y/W.v

def weightF (f : ℝ) :=
  D.v+bot (-f/(1+T.v))/(1+T.v)^2+bot (f/(1-T.v))/(1-T.v)^2

def second (f h y : ℝ) :=
    -top ((f-h)/(W.v-T.v))/(W.v-T.v)^2*(f-h)^2 +
    bot ((y-h)/W.v)/W.v^2*(y-h)^2 + weightF f*f^2

def free (l : ℝ) := D.v*l^2-lg 1 l-lg (-1) l
lemma free_neg (l : ℝ) : free (-l) = free l := by simp [free,lg]; ring
lemma free_low {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1) :
    (1+D.v)*y^2 ≤ free y := by
  have ha : 0 < 1+y := by linarith [hy.1]
  have hb : 0 < 1-y := by linarith [hy.2]
  have he := Real.log_le_sub_one_of_pos (mul_pos ha hb)
  rw [Real.log_mul ha.ne' hb.ne'] at he
  simp only [free,lg,one_mul,neg_one_mul,← sub_eq_add_neg]
  linarith

lemma atContact : log (W.v-T.v) - log W.v + D.v*T.v^2 -
    log (1-T.v) - log (1+T.v) = 0 := by
  have h : 0 < 1-T.v := sub_pos.mpr t1
  have k : 0 < 1+T.v := by linarith [tp]
  have he := congrArg Real.log center1
  rw [ker,show 1-T.v^2=(1-T.v)*(1+T.v) by ring,
    Real.log_mul (mul_pos h k).ne' (Real.exp_pos _).ne',Real.log_mul h.ne' k.ne',
    Real.log_exp,show 1-T.v/W.v = (W.v-T.v)/W.v by field_simp [wp.ne'],
    Real.log_div (sub_pos.mpr tw).ne' wp.ne'] at he
  linarith

lemma inc {u v : ℝ} (hu : 0 < u) (h : 0 < u+v) :
    -1 < v/u ∧ log (u+v) = log u + log (1+v/u) := by
  have hv : 0 < (u+v)/u := div_pos h hu
  rw [add_div,div_self hu.ne'] at hv
  refine ⟨by linarith,?_⟩
  rw [← Real.log_mul hu.ne' hv.ne',mul_add,mul_one,mul_div_cancel₀ _ hu.ne']

lemma contact (f h y : ℝ) (hl : -T.v+f ∈ Ioo (-1:ℝ) 1)
    (hs : -W.v+h < -T.v+f) (hy : -W.v+h < y) :
    linearPart h y + second f h y ≤ log ((-T.v+f)-(-W.v+h)) -
      log (y-(-W.v+h)) + free (-T.v+f) := by
  have ht := sub_pos.mpr tw
  have hw := wp
  have hm := sub_pos.mpr t1
  have hp : 0 < 1+T.v := by linarith [tp]
  obtain ⟨h₁,e₁⟩ := inc (v:=f-h) ht (by linarith)
  obtain ⟨h₂,e₂⟩ := inc (v:=y-h) hw (by linarith)
  obtain ⟨h₃,e₃⟩ := inc (v:=f) hm (by linarith [hl.1])
  obtain ⟨h₄,e₄⟩ := inc (v:=-f) hp (by linarith [hl.2])
  have lin : (f-h)/(W.v-T.v)-(y-h)/W.v - 2*D.v*T.v*f - f/(1-T.v) - -f/(1+T.v) =
      linearPart h y := by
    have he := center2
    rw [show 1-T.v^2=(1-T.v)*(1+T.v) by ring] at he
    unfold linearPart
    field_simp at he ⊢
    linear_combination W.v*f*he
  simp only [free,lg,one_mul,neg_one_mul]
  rw [show -T.v+f-(-W.v+h) = W.v-T.v+(f-h) by ring,
    show y-(-W.v+h) = W.v+(y-h) by ring,show 1+(-T.v+f) = 1-T.v+f by ring,
    show 1+ -(-T.v+f)=1+T.v+ -f by ring,e₁,e₂,e₃,e₄]
  unfold second weightF
  simp only [div_eq_mul_inv,← inv_pow]
  have e := atContact
  have a := log_low h₁
  have b := log_high h₂
  have c := log_high h₃
  have d := log_high h₄
  simp only [div_eq_mul_inv,← inv_pow] at lin a b c d
  linear_combination a+b+c+d-e-lin

/- Matching the first moment and allowing a quadratic correction to
the second. The residual in the cubic moment is g. -/
def cubic (b : Rule) :=
 (b.p.mom 3).v-(b.l.v+b.r.v+b.c.v)*(b.p.mom 2).v+
   (b.l.v*b.r.v+(b.l.v+b.r.v)*b.c.v)*b.p.M.v-b.l.v*b.r.v*b.c.v*b.p.N.v

structure Fits (b : Rule) (g : V) : Prop where
  center : b.y.v = b.c.v
  mass : b.u.v+b.v.v+b.e.v = b.p.N.v
  mean : b.mean
  moment : b.u.v*b.l.v^2+b.v.v*b.r.v^2+b.e.v*b.c.v^2 = (b.p.mom 2).v+14*g.v^2
  diff : g.v = cubic b

lemma fit {b : Rule} {g : V} (hc : b.y.v = b.c.v)
    (hn : b.u.v+b.v.v+b.e.v = b.p.N.v)
    (hlr : b.l.v < b.r.v)
    (hu : b.u.v*((b.c.v-b.l.v)*(b.r.v-b.l.v)) =
      (b.p.mom 2).v+14*g.v^2-(b.r.v+b.c.v)*b.p.M.v+b.r.v*b.c.v*b.p.N.v)
    (hv : b.v.v*((b.r.v-b.c.v)*(b.r.v-b.l.v)) =
      (b.p.mom 2).v+14*g.v^2-(b.l.v+b.c.v)*b.p.M.v+b.l.v*b.c.v*b.p.N.v)
    (hg : g.v = cubic b) : Fits b g := by
  have hm : b.u.v*b.l.v + b.v.v*b.r.v + b.e.v*b.c.v = b.p.M.v := by
    apply mul_left_cancel₀ (sub_pos.mpr hlr).ne'
    linear_combination hv-hu+(b.r.v-b.l.v)*b.c.v*hn
  refine ⟨hc,hn,by unfold Rule.mean; rw [hc,hm],?_,hg⟩
  linear_combination hu+(b.r.v+b.c.v)*hm-b.r.v*b.c.v*hn

lemma Fits.third {b : Rule} {g : V} (h : Fits b g) :
    b.u.v*b.l.v^3 + b.v.v*b.r.v^3 + b.e.v*b.c.v^3 =
    (b.p.mom 3).v + (b.l.v+b.r.v+b.c.v)*14*g.v^2 - g.v := by
  have he := h.diff
  have hm := h.mean
  rw [Rule.mean,h.center] at hm
  unfold cubic at he
  linear_combination he+(b.l.v+b.r.v+b.c.v)*h.moment -
    (b.l.v*b.r.v+(b.l.v+b.r.v)*b.c.v)*hm+b.l.v*b.r.v*b.c.v*h.mass

@[simp] lemma n14 : (14:V).v = 14 := Nat.cast_ofNat
@[simp] lemma n28 : (28:V).v = 28 := Nat.cast_ofNat

def tilt (b : Rule) (g s : V) := s*(1/3+14*g*(b.c/6-(b.l+b.r)/3))

lemma Fits.first {b : Rule} {g s : V} (h : Fits b g) (hs : s.v=1 ∨ s.v= -1) :
    (b.d2 s).v = 7*g.v^2 ∧ (b.d3 s).v = g.v*(tilt b g s).v := by
  simp only [Rule.d2,Rule.d3,Rule.diff,Rule.signedQ,Rule.node,signedM,tilt,V.add_v,V.sub_v,
    V.mul_v,V.div_v,V.pow_v,V.num_v,V.one_v,V.v3,n14,V.v6,Nat.cast_ofNat,h.center]
  rcases hs with e|e <;> rw [e] <;> constructor
  · linear_combination h.moment/2
  · linear_combination b.c.v/2*h.moment - h.third/3
  · linear_combination h.moment/2
  · linear_combination -b.c.v/2*h.moment + h.third/3

open Rule PolyCheck

def shrink (v : V) : List V → List V
 | [] => []
 | x::r => v*x :: shrink (v/8) r
lemma hor_shrink (v : V) (l : List V) (t : ℝ) :
    hor (shrink v l) (8*t) = v.v*hor l t := by
  induction l generalizing v with
  | nil => simp [shrink,hor]
  | cons x r ih => rw [shrink,hor,hor,ih,V.mul_v,V.div_v,V.v8]; ring

def residual (b : Rule) (g s : V) :=
 let l := b.trail s
 let u := tilt b g s
 scan 28 (-(u^2)) (shrink 1 l) && scan 1 0 l && scan 1 (8*g*u) l

lemma residual_ok {b : Rule} {g s : V} (hf : Fits b g) (hs : s.v=1 ∨ s.v= -1)
    (h : residual b g s) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ hor (b.co s) t := by
  simp only [residual,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := hf.first hs
  rw [co,hor,hor,ha,hb]
  rcases le_total (8*t) 1 with e|e
  · have hv := scan_spec h.1.1 (t:=8*t) ⟨by linarith [ht.1],e⟩
    rw [hor_shrink,V.neg_v,V.pow_v,n28,V.one_v,one_mul] at hv
    linear_combination (t^2*hv + sq_nonneg (14*g.v + t*(tilt b g s).v))/28
  · have hn := scan_spec h.1.2 ht
    have hd := scan_spec h.2 ht
    rw [V.zero_v,V.one_v,zero_add,one_mul] at hn
    rw [V.mul_v,V.mul_v,V.v8,V.one_v,one_mul] at hd
    have hu := ht.1
    have hk := sub_nonneg.mpr e
    linear_combination 7*sq_nonneg g.v + t/8*hd + t/8*(8*t-1)*hn

def actual (b : Rule) (g : V) :=
 supp b.p && inside b.l && inside b.r && inside b.c && b.u.good && b.v.good &&
 b.e.good && residual b g 1 && residual b g (-1)

lemma actual_spec {b : Rule} {g : V} (hf : Fits b g) (h : actual b g) : b.Valid := by
  simp only [actual,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp,hl⟩,hr⟩,hc⟩,h₁⟩,h₂⟩,h₃⟩,ht⟩,ht'⟩ := h
  exact b.valid (supp_spec hp) (inside_spec hl) (inside_spec hr) (inside_spec hc)
    (V.good_spec h₁) (V.good_spec h₂) (V.good_spec h₃) hf.mass hf.mean
    (residual_ok hf (Or.inl V.one_v) ht) (residual_ok hf (by simp) ht')

def rho : V := Z/(2*T^2)
lemma rho_eq : rho.v = Z.v/(2*T.v^2) := by
  rw [rho,V.div_v,V.mul_v,V.v2,V.pow_v]

lemma stationary (h a y : ℝ) :
    rho.v * (linearPart (a-h) y + linearPart (-a-h) (-y)) = h/W.v := by
  have h₁ := tp
  have h₂ := wp
  have h₃ := sub_pos.mpr tw
  rw [rho_eq,← tz]
  unfold linearPart
  field_simp; ring

def contactTerm (m n f h y : ℝ) :=
  (m-n*rho.v)*linearPart h y + m*second f h y

def objective (b : Rule) (g : V) (h a : ℝ) :=
 b.p.cost.v - D.v*14*g.v^2 + b.p.N.v*bot (h/W.v)/W.v^2*h^2 +
   b.e.v*(1+D.v)*b.c.v^2 +
   contactTerm b.u.v b.p.N.v (b.l.v+T.v) (a-h) b.c.v +
   contactTerm b.v.v b.p.N.v (T.v-b.r.v) (-a-h) (-b.c.v)

lemma Fits.bare {b : Rule} {g : V} (hf : Fits b g) :
    b.base true true = b.p.cost.v - D.v*14*g.v^2 +
      b.u.v*free b.l.v+b.v.v*free b.r.v+b.e.v*free b.c.v := by
  simp only [base,corr,nodeLog,atNodes,free,hf.center,if_true]
  linear_combination -D.v*hf.moment

lemma near_level {b : Rule} {g : V} {h a s t : ℝ} {F : ℝ → ℝ}
    (hf : Fits b g) (hb : b.Valid) (ho : Over F s t b.c.v)
    (hs : s = -W.v+(a-h)) (ht : t = W.v+(a+h))
    (hl : b.l.v ∈ Ioo s b.c.v) (hr : b.r.v ∈ Ioo b.c.v t) (m : ℝ) :
    objective b g h a ≤ b.level true true s t + b.atNodes F m := by
  have hw : 0 < W.v+h := by linarith [hl.1,hl.2,hr.1,hr.2]
  have w := wp
  have logw : -(h/W.v)+bot (h/W.v)/W.v^2*h^2 ≤ log (2*W.v/(t-s)) := by
    have hlog := log_high (inc w hw).1
    rw [show 2*W.v/(t-s)=(1+h/W.v)⁻¹ by
        rw [show t-s=2*(W.v+h) by linarith]
        field_simp,Real.log_inv]
    rw [div_pow] at hlog
    linear_combination hlog
  have he := contact (b.l.v+T.v) (a-h) b.c.v
  rw [show -T.v+(b.l.v+T.v) = b.l.v by ring,← hs] at he
  have he' := he hb.left hl.1 (hl.1.trans hl.2)
  have he2 := contact (T.v-b.r.v) (-a-h) (-b.c.v)
  rw [show -T.v+(T.v-b.r.v) = -b.r.v by ring,
    show -W.v+(-a-h)= -t by linarith,show -b.r.v - -t = t-b.r.v by ring,
    show -b.c.v - -t = t-b.c.v by ring,free_neg] at he2
  have hr' := he2 ⟨by linarith [hb.right.2],by linarith [hb.right.1]⟩
    (neg_lt_neg hr.2) (neg_lt_neg (hr.1.trans hr.2))
  have hn : 0 ≤ b.p.N.v := by rw [← hb.mass]; exact add_nonneg (add_nonneg hb.posL hb.posR) hb.posE
  have hu := hb.posL
  have hv := hb.posR
  have hd := hb.posE
  rw [level,hf.bare,atNodes,hf.center,objective,contactTerm,contactTerm]
  linear_combination b.u.v*(he'+ho.left _ hl) + b.v.v*(hr'+ho.right _ hr) +
    b.e.v*(free_low hb.cen+ho.apex) + b.p.N.v*logw - b.p.N.v*stationary h a b.c.v

structure Vec where
  x : V
  y : V
  z : V

namespace Vec
def dot (u p : Vec) := u.x*p.x+u.y*p.y+u.z*p.z
def ev (u p : Vec) := (u.dot p).v
instance : Add Vec := ⟨fun u v => ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩⟩
instance : Neg Vec := ⟨fun u => ⟨-u.x,-u.y,-u.z⟩⟩
instance : Sub Vec := ⟨fun u v => u + -v⟩
instance : HMul V Vec Vec := ⟨fun a u => ⟨a*u.x,a*u.y,a*u.z⟩⟩
instance : HDiv Vec V Vec := ⟨fun u a => ⟨u.x/a,u.y/a,u.z/a⟩⟩
lemma ev_eq (u p : Vec) : u.ev p = u.x.v*p.x.v+u.y.v*p.y.v+u.z.v*p.z.v := by
  simp only [ev,dot,V.add_v,V.mul_v]
@[simp] lemma ev_add (u v p : Vec) : (u+v).ev p = u.ev p + v.ev p := by
  change (Vec.mk (u.x+v.x) (u.y+v.y) (u.z+v.z)).ev p = _
  simp only [ev_eq,V.add_v]; ring
@[simp] lemma ev_neg (u p : Vec) : (-u).ev p = -u.ev p := by
  change (Vec.mk (-u.x) (-u.y) (-u.z)).ev p = _
  simp only [ev_eq,V.neg_v]; ring
@[simp] lemma ev_sub (u v p : Vec) : (u-v).ev p = u.ev p - v.ev p := by
  change (u+ -v).ev p = _
  rw [ev_add,ev_neg,sub_eq_add_neg]
@[simp] lemma ev_mul (a : V) (u p : Vec) : (a*u).ev p = a.v*u.ev p := by
  change (Vec.mk (a*u.x) (a*u.y) (a*u.z)).ev p = _
  simp only [ev_eq,V.mul_v]; ring
@[simp] lemma ev_div (u p : Vec) (a : V) : (u/a).ev p = u.ev p/a.v := by
  change (Vec.mk (u.x/a) (u.y/a) (u.z/a)).ev p = _
  simp only [ev_eq,V.div_v]; ring

def X₁ : Vec := ⟨1,0,0⟩
def X₂ : Vec := ⟨0,1,0⟩
def X₃ : Vec := ⟨0,0,1⟩

@[simp] lemma x1 (p : Vec) : X₁.ev p = p.x.v := by simp [X₁,ev_eq]
@[simp] lemma x2 (p : Vec) : X₂.ev p = p.y.v := by simp [X₂,ev_eq]
@[simp] lemma x3 (p : Vec) : X₃.ev p = p.z.v := by simp [X₃,ev_eq]
end Vec

open Vec

structure Form where
  a : V
  b : V
  c : V
  d : V
  e : V
  f : V

namespace Form
def ev (r : Form) (p : Vec) :=
 r.a.v*p.x.v^2+r.b.v*p.x.v*p.y.v+r.c.v*p.x.v*p.z.v+
 r.d.v*p.y.v^2+r.e.v*p.y.v*p.z.v+r.f.v*p.z.v^2

def crossTerm (u v : Vec) : Form :=
 ⟨u.x*v.x,u.x*v.y+u.y*v.x,u.x*v.z+u.z*v.x,u.y*v.y,u.y*v.z+u.z*v.y,u.z*v.z⟩

instance : Add Form := ⟨fun u v =>
  ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d,u.e+v.e,u.f+v.f⟩⟩
instance : HMul V Form Form := ⟨fun a u => ⟨a*u.a,a*u.b,a*u.c,a*u.d,a*u.e,a*u.f⟩⟩

lemma cross_ev (u v p : Vec) : (crossTerm u v).ev p = u.ev p*v.ev p := by
  simp only [ev,crossTerm,ev_eq,V.add_v,V.mul_v]; ring

lemma add_ev (u v : Form) (p : Vec) : (u+v).ev p = u.ev p + v.ev p := by
  change (Form.mk (u.a+v.a) (u.b+v.b) (u.c+v.c) (u.d+v.d) (u.e+v.e) (u.f+v.f)).ev p = _
  simp only [ev,V.add_v]; ring

lemma mul_ev (a : V) (u : Form) (p : Vec) : (a*u).ev p = a.v*u.ev p := by
  change (Form.mk (a*u.a) (a*u.b) (a*u.c) (a*u.d) (a*u.e) (a*u.f)).ev p = _
  simp only [ev,V.mul_v]; ring

def test (r : Form) :=
 let u := r.d-r.b*r.b/(4*r.a)
 let v := r.e-r.b*r.c/(2*r.a)
 let w := r.f-r.c*r.c/(4*r.a)
 r.a.pos && u.pos && (w-v*v/(4*u)).good

lemma square (a b c d e f x y z : ℝ) (ha : 0 < a) :
    a*x^2+b*x*y+c*x*z+d*y^2+e*y*z+f*z^2 =
      a*(x+(b*y+c*z)/(2*a))^2+
      ((d-b*b/(4*a))*y^2+(e-b*c/(2*a))*y*z+(f-c*c/(4*a))*z^2) := by
  field_simp; ring

lemma test_spec {r : Form} (h : r.test) (p : Vec) : 0 ≤ r.ev p := by
  simp only [test,Bool.and_eq_true] at h
  have ha := V.pos_spec h.1.1
  have hu := V.pos_spec h.1.2
  have hw := V.good_spec h.2
  simp only [V.sub_v,V.div_v,V.mul_v,V.v4,V.v2] at hu hw
  rw [ev,square _ _ _ _ _ _ _ _ _ ha]
  apply add_nonneg (by positivity)
  generalize r.d.v - r.b.v*r.b.v/(4*r.a.v) = u at hu hw ⊢
  generalize r.e.v - r.b.v*r.c.v/(2*r.a.v) = v at hw ⊢
  generalize r.f.v - r.c.v*r.c.v/(4*r.a.v) = w at hw ⊢
  have he : u*p.y.v^2+v*p.y.v*p.z.v+w*p.z.v^2 =
      u*(p.y.v+v*p.z.v/(2*u))^2+(w-v*v/(4*u))*p.z.v^2 := by
    field_simp; ring
  rw [he]
  exact add_nonneg (by positivity) (mul_nonneg hw (sq_nonneg _))
end Form
open Form

def sqForm (u : Vec) := crossTerm u u
lemma sq_ev (u p : Vec) : (sqForm u).ev p = (u.ev p)^2 := by rw [sqForm,cross_ev,sq]

def botV (z : V) : V := 1/(2+4*z/3)
def topV (z : V) : V := 1/6+1/3/(1+z)
lemma botV_v (z : V) : (botV z).v = bot z.v := by simp [botV,bot]
lemma topV_v (z : V) : (topV z).v = top z.v := by simp [topV,top]

def tangentRow (h y : Vec) := -(T/W/(W-T))*h-y/W
def contactForm (p u h y : Vec) : Form :=
 let f := u.dot p
 let w := D+botV (-f/(1+T))/(1+T)^2 + botV (f/(1-T))/(1-T)^2
 (-topV ((f-h.dot p)/(W-T))/(W-T)^2)*sqForm (u-h) +
   (botV ((y.dot p-h.dot p)/W)/W^2)*sqForm (y-h) + w*sqForm u

lemma tangent_eq (h y p : Vec) :
    (tangentRow h y).ev p = linearPart (h.ev p) (y.ev p) := by
  simp only [tangentRow,linearPart,ev_sub,ev_mul,ev_div,V.neg_v,V.div_v,V.sub_v]
  ring

lemma contact_eq (p u h y : Vec) :
    (contactForm p u h y).ev p = second (u.ev p) (h.ev p) (y.ev p) := by
  simp only [contactForm,add_ev,mul_ev,sq_ev,topV_v,botV_v,V.div_v,V.neg_v,V.pow_v,
    V.sub_v,V.add_v,V.one_v,ev_sub,second,weightF]
  rfl

/- The perturbation of the constant trial polynomial 1. -/
def q₂ : Vec := ((17:V)/4)*X₁
def q₀ : Vec := (-Z)*q₂
def q₁ : Vec := ((1:V)/4)*X₂+((5:V)/2)*X₃
def q₃ : Vec := ((23:V)/4)*X₂-((71:V)/20)*X₃

def pert (p : Vec) : Trial := ⟨q₀.dot p,q₁.dot p,q₂.dot p,q₃.dot p⟩
def raise (q : Trial) : Trial := ⟨1+q.a,q.b,q.c,q.d⟩
def testPoly (p : Vec) := raise (pert p)

def coeffRow (p : Vec) (d : V) (i : ℕ) :=
 let g (j : ℕ) := d*am j+(pert p).act am j
 g i*q₀+g (i+1)*q₁+g (i+2)*q₂+g (i+3)*q₃

lemma row_eq (p : Vec) (d : V) (i : ℕ) :
   (coeffRow p d i).ev p = d.v*((pert p).act am i).v + ((pert p).mom i).v := by
  simp only [coeffRow,ev_add,ev_mul,V.add_v,V.mul_v]
  simp only [V.add_v,V.mul_v,Vec.ev,Trial.mom,Trial.act,pert]
  ring

lemma raised (q : Trial) (i : ℕ) :
    ((raise q).mom i).v = (am i).v + 2*(q.act am i).v + (q.mom i).v := by
  simp only [Trial.mom,Trial.act,raise,V.add_v,V.mul_v,V.one_v]
  ring

def drift (p : Vec) (i : ℕ) := coeffRow p 2 i
lemma drift_eq (p : Vec) (i : ℕ) :
    (drift p i).ev p = ((testPoly p).mom i).v - (am i).v := by
  rw [drift,row_eq,testPoly,raised,V.v2]; ring

def costForm (p : Vec) :=
 let r := coeffRow p 3
 (-(2:V)/3)*(crossTerm q₀ (r 0) + crossTerm q₁ (r 1) +
             crossTerm q₂ (r 2) + crossTerm q₃ (r 3))

lemma cost_change (q : Trial) : (raise q).cost.v =
    -(2:ℝ)/3*(q.a.v*(3*(q.act am 0).v+(q.mom 0).v) +
      q.b.v*(3*(q.act am 1).v+(q.mom 1).v) + q.c.v*(3*(q.act am 2).v+(q.mom 2).v) +
      q.d.v*(3*(q.act am 3).v+(q.mom 3).v)) := by
  have h : (q.mom 0).v =
      q.a.v*(q.act am 0).v + q.b.v*(q.act am 1).v +
      q.c.v*(q.act am 2).v + q.d.v*(q.act am 3).v := rfl
  have har : ((raise q).act am 0).v = 1+(q.act am 0).v := by
    simp only [Trial.act,raise,V.add_v,V.mul_v,V.one_v,am0]
    ring
  rw [Trial.cost,V.sub_v,V.sub_v,V.mul_v,V.mul_v,har,V.div_v,V.div_v,V.v2,V.v3,V.v4]
  change 2*(1+_) - (2/3)*((raise q).a.v*((raise q).mom 0).v +
    q.b.v*((raise q).mom 1).v + q.c.v*((raise q).mom 2).v + q.d.v*((raise q).mom 3).v) - _ = _
  have hr : (raise q).a.v = 1 + q.a.v := by simp [raise]
  rw [hr,raised,raised,raised,raised,am0]
  have hu : (q.act am 0).v = q.a.v + q.b.v*(am 1).v + q.c.v*(am 2).v + q.d.v*(am 3).v := by
    simp only [Trial.act,V.add_v,V.mul_v,am0,mul_one]
  linear_combination -(2/3)*h+(2/3)*hu

lemma costForm_eq (p : Vec) : (costForm p).ev p = (testPoly p).cost.v := by
  simp only [costForm,mul_ev,add_ev,cross_ev,row_eq,V.div_v,V.neg_v,V.v2,V.v3,
    testPoly,cost_change]
  rfl

def shiftL : Vec := ⟨-6/5,4/5,2/5⟩
def shiftR : Vec := ⟨6/5,4/5,2/5⟩
def ell (p : Vec) := -T + shiftL.dot p
def arr (p : Vec) := T + shiftR.dot p
def massV (p : Vec) := 1+(drift p 0).dot p

lemma ell_eq (p : Vec) : (ell p).v = -T.v+shiftL.ev p := rfl
lemma arr_eq (p : Vec) : (arr p).v = T.v+shiftR.ev p := rfl

lemma massV_eq (p : Vec) : (massV p).v = (testPoly p).N.v := by
  change (1:V).v + (drift p 0).ev p = _
  rw [V.one_v,drift_eq,am0,Trial.N]; ring

def rowG (p : Vec) :=
 let l := ell p
 let r := arr p
 let m := Z+(drift p 2).dot p
 drift p 3-m*(shiftL+shiftR+X₃) + (l*r+(l+r)*p.z)*drift p 1 -
   (l*r*massV p)*X₃

def gap (p : Vec) := (rowG p).dot p

def rowD (p : Vec) := (14*gap p)*rowG p

def rowL (p : Vec) :=
 let l := ell p
 let r := arr p
 let n := massV p
 let u := drift p 2+rowD p-(r+p.z)*drift p 1 + (r*n)*X₃
 let v := (r-l)*(X₃-shiftL)+T*(shiftR-shiftL)
 (u-rho*(n*v+(2*T*T)*drift p 0))/((p.z-l)*(r-l))

def rowR (p : Vec) :=
 let l := ell p
 let r := arr p
 let n := massV p
 let u := drift p 2+rowD p-(l+p.z)*drift p 1 + (l*n)*X₃
 let v := (r-l)*(shiftR-X₃)+T*(shiftR-shiftL)
 (u-rho*(n*v+(2*T*T)*drift p 0))/((r-p.z)*(r-l))

def leftWt (p : Vec) := massV p*rho+(rowL p).dot p
def rightWt (p : Vec) := massV p*rho+(rowR p).dot p
def midWt (p : Vec) := massV p-leftWt p-rightWt p
def ruleAt (p : Vec) : Rule :=
 ⟨testPoly p,ell p,arr p,p.z,p.z,leftWt p,midWt p,rightWt p⟩

lemma drift0 (p : Vec) : (drift p 0).ev p = (testPoly p).N.v-1 := by
  rw [drift_eq,am0,Trial.N]
lemma drift1 (p : Vec) : (drift p 1).ev p = (testPoly p).M.v := by
  rw [drift_eq,am_odd 1 (by decide),sub_zero,Trial.M]
lemma drift2 (p : Vec) : (drift p 2).ev p = ((testPoly p).mom 2).v-Z.v := by
  rw [drift_eq,am2]
lemma drift3 (p : Vec) : (drift p 3).ev p = ((testPoly p).mom 3).v := by
  rw [drift_eq,am_odd 3 (by decide),sub_zero]

lemma g_eq (p : Vec) : (gap p).v = cubic (ruleAt p) := by
  have he : ((drift p 2).dot p).v = ((testPoly p).mom 2).v-Z.v := drift2 p
  change (rowG p).ev p = _
  simp only [rowG,ev_sub,ev_add,ev_mul,x3,V.add_v,V.mul_v,he,drift3,drift1,massV_eq,
    cubic,ruleAt,ell_eq,arr_eq]
  ring

lemma d_eq (p : Vec) : (rowD p).ev p = 14*(gap p).v^2 := by
  rw [rowD,ev_mul,V.mul_v,n14,show (rowG p).ev p = (gap p).v from rfl]; ring

lemma rho_mul : rho.v*(2*T.v*T.v) = Z.v := by
  have := tp
  rw [rho_eq]; field_simp

lemma lwt (p : Vec) : (leftWt p).v = (testPoly p).N.v*rho.v+(rowL p).ev p := by
  rw [leftWt,V.add_v,V.mul_v,massV_eq]; rfl
lemma rwt (p : Vec) : (rightWt p).v = (testPoly p).N.v*rho.v+(rowR p).ev p := by
  rw [rightWt,V.add_v,V.mul_v,massV_eq]; rfl

lemma lwt_eq (p : Vec) (hl : (ell p).v < p.z.v) (hlr : (ell p).v < (arr p).v) :
    (leftWt p).v*((p.z.v-(ell p).v)*((arr p).v-(ell p).v)) =
      ((testPoly p).mom 2).v+14*(gap p).v^2-((arr p).v+p.z.v)*(testPoly p).M.v+
      (arr p).v*p.z.v*(testPoly p).N.v := by
  rw [lwt,rowL,ev_div,V.mul_v,V.sub_v,V.sub_v,add_mul,div_mul_cancel₀ _
    (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hlr)).ne']
  simp only [ev_add,ev_sub,ev_mul,V.add_v,V.sub_v,V.mul_v,x3,V.v2,drift0,drift1,
    drift2,d_eq,massV_eq,arr_eq,ell_eq]
  linear_combination rho_mul

lemma rwt_eq (p : Vec) (hr : p.z.v < (arr p).v) (hlr : (ell p).v < (arr p).v) :
    (rightWt p).v*(((arr p).v-p.z.v)*((arr p).v-(ell p).v)) =
      ((testPoly p).mom 2).v+14*(gap p).v^2-((ell p).v+p.z.v)*(testPoly p).M.v+
      (ell p).v*p.z.v*(testPoly p).N.v := by
  rw [rwt,rowR,ev_div,V.mul_v,V.sub_v,V.sub_v,add_mul,div_mul_cancel₀ _
    (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hlr)).ne']
  simp only [ev_add,ev_sub,ev_mul,V.add_v,V.sub_v,V.mul_v,x3,V.v2,drift0,drift1,
    drift2,d_eq,massV_eq,arr_eq,ell_eq]
  linear_combination rho_mul

lemma fitting (p : Vec) (hl : (ell p).v < p.z.v) (hr : p.z.v < (arr p).v) :
    Fits (ruleAt p) (gap p) := by
  have h := hl.trans hr
  apply fit rfl _ h (lwt_eq p hl h) (rwt_eq p hr h) (g_eq p)
  simp only [ruleAt,midWt,V.sub_v,massV_eq]
  ring

def whole (p : Vec) : Form :=
 costForm p + (-D*14)*sqForm (rowG p) + (massV p*botV (p.x/W)/W^2)*sqForm X₁ +
  (midWt p*(1+D))*sqForm X₃ +
  (crossTerm (rowL p) (tangentRow (X₂-X₁) X₃) +
    leftWt p*contactForm p shiftL (X₂-X₁) X₃) +
  (crossTerm (rowR p) (tangentRow (-X₂-X₁) (-X₃)) +
    rightWt p*contactForm p (-shiftR) (-X₂-X₁) (-X₃))

lemma whole_eq (p : Vec) :
    (whole p).ev p = objective (ruleAt p) (gap p) p.x.v p.y.v := by
  have e₁ : (rowL p).ev p = (leftWt p).v-(testPoly p).N.v*rho.v := by rw [lwt]; ring
  have e₂ : (rowR p).ev p = (rightWt p).v-(testPoly p).N.v*rho.v := by rw [rwt]; ring
  simp only [whole,add_ev,mul_ev,cross_ev,sq_ev,tangent_eq,contact_eq,costForm_eq,e₁,e₂,
    ev_sub,ev_neg,x1,x2,x3,V.mul_v,V.neg_v,V.add_v,V.div_v,V.one_v,n14,V.pow_v,botV_v,
    massV_eq,objective,ruleAt,contactTerm,show (rowG p).ev p = (gap p).v from rfl,
    ell_eq,arr_eq,show -T.v+shiftL.ev p+T.v=shiftL.ev p by ring,
    show T.v-(T.v+shiftR.ev p) = -shiftR.ev p by ring]
  ring

def localOK (p : Vec) :=
  (-W+(p.y-p.x)).lt (ell p) && (ell p).lt p.z &&
  p.z.lt (arr p) && (arr p).lt (W+(p.y+p.x)) &&
  actual (ruleAt p) (gap p) && (whole p).test

lemma localOK_spec {p : Vec} (h : localOK p) :
    Certifies true true (-W.v+(p.y.v-p.x.v)) (W.v+(p.y.v+p.x.v)) p.z.v := by
  simp only [localOK,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hs,hl⟩,hr⟩,ht⟩,ha⟩,hw⟩ := h
  have e₁ := V.lt_of hs
  have e₂ := V.lt_of ht
  simp only [V.add_v,V.neg_v,V.sub_v] at e₁ e₂
  have hf := fitting p (V.lt_of hl) (V.lt_of hr)
  have hv := actual_spec hf ha
  have ho := Form.test_spec hw p
  rw [whole_eq] at ho
  intro f hp he
  obtain ⟨m,hm,hh⟩ := hp.total_bound hv.cen true true
  refine ⟨_,hv.support,ho.trans (le_trans ?_ (hh (ruleAt p) _ _ hv rfl))⟩
  exact near_level hf hv he rfl rfl ⟨e₁,V.lt_of hl⟩ ⟨V.lt_of hr,e₂⟩ m

/- Four subintervals per coordinate. The value field can represent
any point in a subinterval while the integer enclosure stays fixed. -/
open Classical in
def blockV (c : V) (x : ℝ) :=
 c.blur 25000000000000000000000000000000000000000000000 (if |x-c.v| ≤ 1/4000 then x else c.v) (by
   intro _
   split
   · next h =>
     rw [abs_mul,abs_of_pos unitNpos]
     exact (mul_le_mul_of_nonneg_right h unitNpos.le).trans (by norm_num [unitN])
   · simp)

lemma blockV_v {c : V} {x : ℝ} (h : |x-c.v| ≤ 1/4000) : (blockV c x).v = x := by
  simp only [blockV,V.blur,if_pos h]

def tag (k i : ℕ) := (2*V.num i+1-V.num k)/4000

lemma tag_eq (k i : ℕ) : (tag k i).v = (2*(i:ℝ)+1-k)/4000 := by
  simp only [tag,V.div_v,V.sub_v,V.add_v,V.mul_v,V.v2,V.one_v,V.num_v,
    show (4000:V).v = 4000 from Nat.cast_ofNat (n:=4000)]

lemma covered (k : ℕ) (x : ℝ) (h₀ : -(k:ℝ) ≤ 4000*x) (h₁ : 4000*x ≤ 8-(k:ℝ)) :
    ∃ i : ℕ, i < 4 ∧ (blockV (tag k i) x).v = x := by
  by_cases a : 4000*x ≤ 2-(k:ℝ)
  · refine ⟨0,by decide,blockV_v ?_⟩
    rw [tag_eq,abs_le]; norm_num; constructor <;> linarith
  by_cases b : 4000*x ≤ 4-(k:ℝ)
  · refine ⟨1,by decide,blockV_v ?_⟩
    rw [tag_eq,abs_le]; norm_num; constructor <;> linarith
  by_cases c : 4000*x ≤ 6-(k:ℝ)
  · refine ⟨2,by decide,blockV_v ?_⟩
    rw [tag_eq,abs_le]; norm_num; constructor <;> linarith
  refine ⟨3,by decide,blockV_v ?_⟩
  rw [tag_eq,abs_le]; norm_num; constructor <;> linarith

def pt (u : ℝ × ℝ × ℝ) (i j k : ℕ) : Vec :=
 ⟨blockV (tag 4 i) u.1,blockV (tag 4 j) u.2.1,blockV (tag 0 k) u.2.2⟩

def allCells (u : ℝ × ℝ × ℝ) :=
 upTo (fun i => upTo (fun j => upTo (fun k => localOK (pt u i j k)) 4) 4) 4

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 6000 in
lemma cells : ∀ u, allCells u = true := by
  apply all_of_hardest
  decide +kernel

lemma case_box (x a y : ℝ) (hx : |x| ≤ 1/1000) (ha : |a| ≤ 1/1000)
    (h₁ : 0 ≤ y) (h₂ : y ≤ 2/1000) :
    Certifies true true (-W.v+(a-x)) (W.v+(a+x)) y := by
  rw [abs_le] at hx ha
  obtain ⟨i,hi,ei⟩ := covered 4 x (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨j,hj,ej⟩ := covered 4 a (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨k,hk,ek⟩ := covered 0 y (by norm_num; linarith) (by norm_num; linarith)
  have h := upTo_spec (upTo_spec (upTo_spec (cells (x,a,y)) hi) hj) hk
  simpa only [pt,ei,ej,ek] using localOK_spec h

theorem center : Survey.LocalCase := by
  intro s t y hs ht hy h₁
  rw [abs_le] at hs ht
  have hh := case_box ((t-s)/2-W.v) ((s+t)/2) y
    (by rw [abs_le]; constructor <;> linarith)
    (by rw [abs_le]; constructor <;> linarith) hy h₁
  rw [show -W.v+((s+t)/2-((t-s)/2-W.v)) = s by ring,
      show W.v+((s+t)/2+((t-s)/2-W.v)) = t by ring] at hh
  exact hh
end Center

/-! Apply the checked inequality after scaling to a possibly truncated
interval inside the lobe. Reflection permits an apex in the right half. -/
def Verified := ∀ i j side, Survey.sector i j side

lemma reflected {f : ℝ → ℝ} (h : Potential f) : Potential (fun x => f (-x)) := by
  induction h with
  | const a => exact Potential.const a
  | root t ht =>
    rw [show (fun x => lg t (-x)) = lg (-t) by funext; simp [lg] ]
    exact Potential.root _ ⟨by linarith [ht.2],by linarith [ht.1]⟩
  | plus _ _ a b => exact a.plus b

lemma reflected_log (f : ℝ → ℝ) (i j : Bool) :
    totalLog (fun x => f (-x)) j i = fun x => totalLog f i j (-x) := by
  funext x
  cases i <;> cases j <;> simp [totalLog,endLog,lg] <;> ring

lemma Over.flip {f : ℝ → ℝ} {s t y : ℝ} (h : Over f s t y) :
    Over (fun x => f (-x)) (-t) (-s) (-y) := by
  refine ⟨⟨by linarith [h.yi.2],by linarith [h.yi.1]⟩,neg_le_neg h.yr,neg_le_neg h.yl,
    by simpa using h.apex,?_,?_⟩
  · intro l hl
    have he := h.right (-l) ⟨by linarith [hl.2],by linarith [hl.1]⟩
    simpa only [show l - -t = t- -l by ring,show -y - -t=t-y by ring] using he
  · intro r hr
    have he := h.left (-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩
    simpa only [show -s-r = -r-s by ring,show -s- -y=y-s by ring] using he

structure Window (i j : Bool) (s t y : ℝ) (g : ℝ → ℝ) : Prop where
  s0 : -1 ≤ s
  s1 : s ≤ -(4/5)
  t0 : 4/5 ≤ t
  t1 : t ≤ 1
  sl : i = false → s = -(4/5)
  tr : j = false → t = 4/5
  cont : Continuous g
  pos : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < g x
  shape : ∃ f, Potential f ∧ (∀ x ∈ Ioo (-1:ℝ) 1, totalLog f i j x = log (g x)) ∧
     Over (totalLog f i j) s t y

lemma Window.mirror {i j : Bool} {s t y : ℝ} {g : ℝ → ℝ} (h : Window i j s t y g) :
    Window j i (-t) (-s) (-y) (fun x => g (-x)) := by
  refine ⟨neg_le_neg h.t1,neg_le_neg h.t0,by linarith [h.s1],by linarith [h.s0],
    fun k => congrArg Neg.neg (h.tr k),fun k => by linarith [h.sl k],
    h.cont.comp continuous_neg,fun x hx => h.pos _ ⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
  obtain ⟨f,hf,he,ho⟩ := h.shape
  refine ⟨_,reflected hf,?_⟩
  rw [reflected_log]
  exact ⟨fun x hx => he _ ⟨by linarith [hx.2],by linarith [hx.1]⟩,ho.flip⟩

lemma Window.integral_pos_side {i j : Bool} {s t y : ℝ} {g : ℝ → ℝ}
    (h : Window i j s t y g) (all : Verified) (hy : 0 ≤ y) :
    J.v ≤ 2*W.v/(t-s)*(∫ x in (-1:ℝ)..1, g x) := by
  obtain ⟨f,hf,he,ho⟩ := h.shape
  obtain ⟨p,hp,hg⟩ := Survey.survey all Center.center h.s0 h.t1 h.s1 h.t0 h.sl h.tr
    hy ho.yr f hf ho
  exact gain_suffices hp (by linarith [h.s1,h.t0]) h.pos he (hf.total i j)
     (h.cont.intervalIntegrable ..) hg

lemma Window.integral {i j : Bool} {s t y : ℝ} {g : ℝ → ℝ}
    (h : Window i j s t y g) (all : Verified) :
    J.v ≤ 2*W.v/(t-s)*(∫ x in (-1:ℝ)..1, g x) := by
  rcases le_total 0 y with hy|hy
  · exact h.integral_pos_side all hy
  have he := h.mirror.integral_pos_side all (neg_nonneg.mpr hy)
  rw [intervalIntegral.integral_comp_neg,neg_neg,show -s- -t=t-s by ring] at he
  exact he

def Far (c h r : ℝ) := r ≤ c-h ∨ c+h ≤ r

lemma Far.basic {c h r : ℝ} (hr : Far c h r) (hp : 0 < h) :
    c-r ≠ 0 ∧ h/(c-r) ∈ Icc (-1:ℝ) 1 := by
  rcases hr with a|a
  · have ha : 0 < c-r := by linarith
    exact ⟨ha.ne', (by linarith [(div_pos hp ha)]),
      (div_le_iff₀ ha).mpr (by linarith)⟩
  · have ha : c-r < 0 := by linarith
    exact ⟨ha.ne,(le_div_iff_of_neg ha).mpr (by linarith),
      (div_neg_of_pos_of_neg hp ha).le.trans zero_le_one⟩

lemma Far.open_ne {c h r x : ℝ} (hr : Far c h r) (hp : 0 < h)
    (hx : x ∈ Ioo (-1:ℝ) 1) : c+h*x-r ≠ 0 := by
  rcases hr with a|a
  · exact ne_of_gt (by nlinarith [hx.1])
  · exact ne_of_lt (by nlinarith [hx.2])

lemma Far.log_eq {c h r x : ℝ} (hr : Far c h r) (hp : 0 < h)
    (hx : x ∈ Ioo (-1:ℝ) 1) :
    log (c+h*x-r) = log (c-r) + lg (h/(c-r)) x := by
  obtain ⟨hn,ht⟩ := hr.basic hp
  rw [lg,← Real.log_mul hn (inner ht hx).ne']
  congr 1
  field_simp
  ring

lemma end_factor {c h r s : ℝ} {i : Bool} (hr : Far c h r) (hp : 0 < h)
    (he : i = true → h/(c-r) = s) :
    ∃ f, Potential f ∧ ∀ x ∈ Ioo (-1:ℝ) 1, log (c+h*x-r) = f x + endLog s i x := by
  cases i
  · refine ⟨_,(Potential.const (log (c-r))).plus (Potential.root _ (hr.basic hp).2),?_⟩
    intro x hx
    simp only [endLog,Bool.false_eq_true,if_false,add_zero,hr.log_eq hp hx]
  · refine ⟨_,Potential.const (log (c-r)),?_⟩
    intro x hx
    rw [hr.log_eq hp hx,he rfl]; rfl

lemma other_factors {c h : ℝ} (hp : 0 < h) (rs : Multiset ℝ)
    (hs : ∀ r ∈ rs, Far c h r) :
    ∃ f, Potential f ∧ ∀ x ∈ Ioo (-1:ℝ) 1,
      let z := (rs.map (fun r => c+h*x-r)).prod
      z ≠ 0 ∧ log z = f x := by
  induction rs using Multiset.induction_on with
  | empty => exact ⟨_,Potential.const 0,by simp⟩
  | @cons r rs ih =>
    have hr := hs r (Multiset.mem_cons_self ..)
    obtain ⟨f,hf,he⟩ := ih (fun r h => hs r (Multiset.mem_cons_of_mem h))
    refine ⟨_,((Potential.const (log (c-r))).plus (Potential.root _ (hr.basic hp).2)).plus hf,?_⟩
    intro x hx
    obtain ⟨hn,hx'⟩ := he x hx
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact ⟨mul_ne_zero (hr.open_ne hp hx) hn,
      by rw [Real.log_mul (hr.open_ne hp hx) hn,hr.log_eq hp hx,hx']⟩

lemma polynomial_log {p : ℝ[X]} {c h L U : ℝ} {i j : Bool}
    (hs : p.Splits) (hL : p.eval L = 0) (hU : p.eval U = 0)
    (hy : ∀ x ∈ Ioo L U, 0 < p.eval x)
    (hp : 0 < h) (hl : L ≤ c-h) (hu : c+h ≤ U)
    (ei : i = true → L = c-h) (ej : j = true → U = c+h) :
    ∃ f, Potential f ∧ ∀ x ∈ Ioo (-1:ℝ) 1, totalLog f i j x = log (p.eval (c+h*x)) := by
  have hp₀ : p ≠ 0 := by
    have ha := hy c ⟨by linarith,by linarith⟩
    intro e
    simp [e] at ha
  have hne : U ≠ L := by linarith
  have h1 : L ∈ p.roots := (Polynomial.mem_roots hp₀).mpr hL
  have h2 : U ∈ p.roots := (Polynomial.mem_roots hp₀).mpr hU
  obtain ⟨us,hu'⟩ := Multiset.exists_cons_of_mem h1
  rw [hu',Multiset.mem_cons] at h2
  obtain ⟨rs,hr⟩ := Multiset.exists_cons_of_mem (h2.resolve_left hne)
  rw [hr] at hu'
  have hout : ∀ r ∈ rs, Far c h r := by
    intro r h
    have hh : r ∈ p.roots := by rw [hu']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h)
    have he : p.eval r = 0 := (Polynomial.mem_roots hp₀).mp hh
    unfold Far
    by_contra! e
    exact (hy r ⟨hl.trans_lt e.1,e.2.trans_le hu⟩).ne' he
  have hi : i = true → h/(c-L) = 1 := by
    intro e
    rw [ei e,sub_sub_cancel,div_self hp.ne']
  have hj : j = true → h/(c-U) = -1 := by
    intro e
    rw [ej e,show c-(c+h) = -h by ring,div_neg,div_self hp.ne']
  have ha : Far c h L := Or.inl hl
  have hb : Far c h U := Or.inr hu
  obtain ⟨f,hf,ef⟩ := other_factors hp rs hout
  obtain ⟨a,ha',ea⟩ := end_factor ha hp hi
  obtain ⟨b,hb',eb⟩ := end_factor hb hp hj
  refine ⟨_,(((Potential.const (log p.leadingCoeff)).plus ha').plus hb').plus hf,?_⟩
  intro x hx
  obtain ⟨hn,hx'⟩ := ef x hx
  have e₁ := ha.open_ne hp hx
  have e₂ := hb.open_ne hp hx
  rw [hs.eval_eq_prod_roots,hu',Multiset.map_cons,Multiset.map_cons,
      Multiset.prod_cons,Multiset.prod_cons,Real.log_mul (Polynomial.leadingCoeff_ne_zero.mpr hp₀)
      (mul_ne_zero e₁ (mul_ne_zero e₂ hn)),Real.log_mul e₁ (mul_ne_zero e₂ hn),
      Real.log_mul e₂ hn,hx',ea _ hx,eb _ hx]
  unfold totalLog
  ring

/- Truncate each outer margin at one fifth of the new half-width.
An untruncated end supplies a compulsory logarithm. -/
structure Frame (L U : ℝ) where
  c : ℝ
  h : ℝ
  s : ℝ
  t : ℝ
  i : Bool
  j : Bool
  hp : 0 < h
  lower : L ≤ c-h
  upper : c+h ≤ U
  baseL : c+h*s = -1
  baseR : c+h*t = 1
  sl : -1 ≤ s
  su : s ≤ -(4/5)
  tl : 4/5 ≤ t
  tu : t ≤ 1
  i₁ : i = true → L = c-h
  j₁ : j = true → U = c+h
  i₀ : i = false → s = -(4/5)
  j₀ : j = false → t = 4/5

lemma frame_exists {L U : ℝ} (hL : L ≤ -1) (hU : 1 ≤ U) : Nonempty (Frame L U) := by
  let f (h : ℝ) := 2*h-2-min (-1-L) (h/5)-min (U-1) (h/5)
  have hf : Continuous f := by unfold f; fun_prop
  have hb : 0 ∈ Icc (f 1) (f (5/4)) := by
    unfold f
    constructor
    · linarith [show (0:ℝ) ≤ min (-1-L) (1/5) from le_min (by linarith) (by norm_num),
        show (0:ℝ) ≤ min (U-1) (1/5) from le_min (by linarith) (by norm_num)]
    · linarith [min_le_right (-1-L) ((5/4)/5),min_le_right (U-1) ((5/4)/5)]
  obtain ⟨h,hh,e⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 5/4) hf.continuousOn hb
  have hp : 0 < h := by linarith [hh.1]
  let l := min (-1-L) (h/5)
  let r := min (U-1) (h/5)
  have he : 2*h-2-l-r = 0 := e
  let c := (r-l)/2
  have el : c-h = -1-l := by unfold c; linarith
  have er : c+h = 1+r := by unfold c; linarith
  have l₀ : 0 ≤ l := le_min (by linarith) (by positivity)
  have l₁ : l ≤ -1-L := min_le_left ..
  have l₂ : l ≤ h/5 := min_le_right ..
  have r₀ : 0 ≤ r := le_min (by linarith) (by positivity)
  have r₁ : r ≤ U-1 := min_le_left ..
  have r₂ : r ≤ h/5 := min_le_right ..
  refine ⟨⟨c,h,(-1-c)/h,(1-c)/h,decide (L = c-h),decide (U = c+h),hp,
    by linarith,by linarith,?_,?_,?_,?_,?_,?_,of_decide_eq_true,of_decide_eq_true,?_,?_⟩⟩
  · rw [mul_div_cancel₀ _ hp.ne']; ring
  · rw [mul_div_cancel₀ _ hp.ne']; ring
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_le_iff₀ hp]; linarith
  · intro hdec
    have hn := of_decide_eq_false hdec
    have hk : l = h/5 := min_eq_right (show h/5 ≤ -1-L by
      exact le_of_not_gt (fun ha => hn (by
        have hi : l = -1-L := min_eq_left ha.le
        linarith)))
    rw [div_eq_iff hp.ne']; linarith
  · intro e
    have hn := of_decide_eq_false e
    have hk : r = h/5 := min_eq_right (le_of_not_gt (fun ha => hn (by
      have hi : r = U-1 := min_eq_left ha.le
      linarith)))
    rw [div_eq_iff hp.ne']; linarith

open OMA.S_mo_441947 (shoulder)

lemma shoulder_log {a b h z : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (he : shoulder (h*b) (h*(b-a)) ≤ z) : log a - log b ≤ log z := by
  rw [shoulder,if_pos (mul_pos hh hb)] at he
  rw [← Real.log_div ha.ne' hb.ne']
  apply Real.log_le_log (div_pos ha hb)
  apply le_trans _ ((le_max_right _ _).trans he)
  exact le_of_eq (by field_simp; ring)

lemma to_window {p : ℝ[X]} {a L U : ℝ} (w : Frame L U) (hs : p.Splits)
    (ha : a ∈ Icc (-1:ℝ) 1) (hL : p.eval L = 0) (hU : p.eval U = 0)
    (hy : ∀ x ∈ Ioo L U, 0 < p.eval x) (hg : 1 ≤ p.eval a)
    (hl : ∀ r ∈ Icc 0 (a-L), shoulder (a+1) r ≤ p.eval (a-r))
    (hr : ∀ r ∈ Icc 0 (U-a), shoulder (1-a) r ≤ p.eval (a+r)) :
    Window w.i w.j w.s w.t ((a-w.c)/w.h) (fun x => p.eval (w.c+w.h*x)) := by
  let y := (a-w.c)/w.h
  have hp := w.hp
  have ey : w.c+w.h*y = a := by unfold y; rw [mul_div_cancel₀ _ hp.ne']; ring
  have he₁ := w.baseL
  have he₂ := w.baseR
  have hs' : w.s ≤ y := by
    apply le_of_mul_le_mul_left _ hp
    linarith [ha.1]
  have ht' : y ≤ w.t := by
    apply le_of_mul_le_mul_left _ hp
    linarith [ha.2]
  have yi : y ∈ Ioo (-1:ℝ) 1 := by
    constructor
    · rcases (w.sl.trans hs').eq_or_lt with h|h
      · have ei := w.i₁ (by
          cases hq : w.i with
          | true => rfl
          | false => linarith [w.i₀ hq])
        have : a = L := by rw [← h] at ey; linarith
        rw [this,hL] at hg
        linarith
      exact h
    · rcases (ht'.trans w.tu).eq_or_lt with h|h
      · have ei := w.j₁ (by
          cases hq : w.j with
          | true => rfl
          | false => linarith [w.j₀ hq])
        have : a = U := by rw [h] at ey; linarith
        rw [this,hU] at hg
        linarith
      exact h
  refine ⟨w.sl,w.su,w.tl,w.tu,w.i₀,w.j₀,p.continuous.comp (by fun_prop :
     Continuous (fun x => w.c+w.h*x)),?_,?_⟩
  · intro x hx
    apply hy
    exact ⟨w.lower.trans_lt (by nlinarith [hx.1]),lt_of_lt_of_le (by nlinarith [hx.2]) w.upper⟩
  obtain ⟨f,hf,he⟩ := polynomial_log hs hL hU hy hp w.lower w.upper w.i₁ w.j₁
  refine ⟨f,hf,he,yi,hs',ht',?_,?_,?_⟩
  · rw [he _ yi,ey]
    exact Real.log_nonneg hg
  · intro x hx
    have hh : w.s < x := hx.1
    have hxy : x < y := hx.2
    have hin := he x ⟨w.sl.trans_lt hh,hxy.trans yi.2⟩
    rw [hin]
    have h₁ := mul_lt_mul_of_pos_left hh hp
    have h₂ := mul_lt_mul_of_pos_left hxy hp
    have h₃ := mul_le_mul_of_nonneg_left w.sl hp.le
    have h0 := hl (a-(w.c+w.h*x)) ⟨by linarith,by linarith [w.lower]⟩
    rw [sub_sub_cancel] at h0
    apply shoulder_log (sub_pos.mpr hh) (sub_pos.mpr (hh.trans hxy)) hp
    rw [show w.h*(y-w.s) = a+1 by linarith,
        show w.h*(y-w.s-(x-w.s))=a-(w.c+w.h*x) by linarith]
    exact h0
  · intro x hx
    have hh : x < w.t := hx.2
    have hxy : y < x := hx.1
    have hin := he x ⟨yi.1.trans hxy,hh.trans_le w.tu⟩
    rw [hin]
    have h₁ := mul_lt_mul_of_pos_left hh hp
    have h₂ := mul_lt_mul_of_pos_left hxy hp
    have h₃ := mul_le_mul_of_nonneg_left w.tu hp.le
    have h0 := hr (w.c+w.h*x-a) ⟨by linarith,by linarith [w.upper]⟩
    rw [add_sub_cancel] at h0
    apply shoulder_log (sub_pos.mpr hh) (sub_pos.mpr (hxy.trans hh)) hp
    rw [show w.h*(w.t-y) = 1-a by linarith,
        show w.h*(w.t-y-(w.t-x))=w.c+w.h*x-a by linarith]
    exact h0

lemma compare_lobe (all : Verified) {p : ℝ[X]} {a L U : ℝ} (hs : p.Splits)
    (ha : a ∈ Icc (-1:ℝ) 1) (h₁ : L ≤ -1) (h₂ : 1 ≤ U)
    (hL : p.eval L = 0) (hU : p.eval U = 0) (hy : ∀ x ∈ Ioo L U, 0 < p.eval x)
    (hg : 1 ≤ p.eval a)
    (hl : ∀ r ∈ Icc 0 (a-L), shoulder (a+1) r ≤ p.eval (a-r))
    (hr : ∀ r ∈ Icc 0 (U-a), shoulder (1-a) r ≤ p.eval (a+r)) :
    1 / (∫ x in L..U, p.eval x) ≤ W.v/J.v := by
  obtain ⟨w⟩ := frame_exists h₁ h₂
  have hp := w.hp
  have ht : 0 < w.t-w.s := by linarith [w.su,w.tl]
  have hn : 0 ≤ᵐ[volume.restrict (Ioc L U)] (fun x => p.eval x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change 0 ≤ p.eval x
    rcases hx.2.eq_or_lt with e|h
    · rw [e,hU]
    exact (hy x ⟨hx.1,h⟩).le
  have hm := intervalIntegral.integral_mono_interval w.lower
    (show w.c-w.h ≤ w.c+w.h by linarith) w.upper hn (p.continuous.intervalIntegrable ..)
  have hh := (to_window w hs ha hL hU hy hg hl hr).integral all
  have he : 2*W.v/(w.t-w.s)*w.h⁻¹ = W.v := by
    field_simp
    linear_combination W.v*(w.baseL-w.baseR)
  rw [intervalIntegral.integral_comp_add_mul (fun x => p.eval x) hp.ne' w.c,smul_eq_mul,
    show w.c+w.h*(-1) = w.c-w.h by ring,mul_one,← mul_assoc,he] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left hm wp.le)
  have hpos : 0 < ∫ x in L..U, p.eval x :=
    pos_of_mul_pos_right (jp.trans_le hu) wp.le
  rw [div_le_div_iff₀ hpos jp,one_mul]
  exact hu

open Filter
open OMA.S_mo_441947 (ratios familyRatios)
open Lobe.Convergence

lemma bound_all (all : Verified) : W.v/J.v ∈ upperBounds ratios := by
  rintro _ ⟨p,a,L,U,hs,ha,h₁,h₂,hL,hU,hy,hg,hl,hr,rfl⟩
  exact compare_lobe all hs ha h₁ h₂ hL hU hy hg hl hr

lemma sandwich_family (all : Verified) {A : ℝ} (hA : 1 < A) :
    (scale A)^2*(W.v/J.v) ≤ sSup (familyRatios A) ∧
    sSup (familyRatios A) ≤ sSup ratios ∧ sSup ratios ≤ W.v/J.v := by
  have hb := bound_all all
  have hs := Lobe.family_subset hA
  obtain ⟨r,hr,le⟩ := from_gaussian hA (r:=W.v/J.v) realized
  have hu : W.v/J.v ∈ upperBounds (familyRatios A) := fun _ h => hb (hs h)
  exact ⟨le.trans (le_csSup ⟨_,hu⟩ hr),
    csSup_le ⟨r,hr⟩ (fun _ h => le_csSup ⟨_,hb⟩ (hs h)),
    csSup_le ⟨r,hs hr⟩ hb⟩

theorem sharp (all : Verified) : sSup ratios = W.v/J.v ∧
    Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (W.v/J.v)) := by
  have hd : Tendsto scale atTop (𝓝 1) := by
    have ht : Tendsto (fun A : ℝ => (A^2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
    change Tendsto (fun A : ℝ => 1-1/A^2) atTop (𝓝 1)
    simpa only [one_div,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  have hl : Tendsto (fun A => scale A ^ 2 * (W.v/J.v)) atTop (𝓝 (W.v/J.v)) := by
    simpa using (hd.pow 2).mul (tendsto_const_nhds (x:=W.v/J.v))
  have hh := (eventually_gt_atTop (1:ℝ)).mono (fun _ h => sandwich_family all h)
  refine ⟨le_antisymm (sandwich_family all (A:=2) (by norm_num)).2.2
    (le_of_tendsto hl (hh.mono fun _ h => h.1.trans h.2.1)),?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2.1.trans h.2.2)

lemma answer (all : Verified) : OMA.S_mo_441947.FullStatement := by
  unfold OMA.S_mo_441947.FullStatement
  obtain ⟨he,ht⟩ := sharp all
  rw [he]
  exact ⟨enclose_value.2.trans (by norm_num),ht⟩

namespace Survey

/- The eight regions are split into separately checked blocks for kernel
replay. The 3613 explicit trials and 69 central leaves cover the domain. -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block0 : verify false false false 7 6510064797758570790631700512277694444860568698391469245945724019265098947826587623995367956216609161043007654418791204708669147803534496946106250409238226078150898128240971515106791514710884878904570672894818717033609995429999745205232877169246295140189966490450757069095355422972463605451747137377712489236666495265294010496689270479529263797435094626958421149402214588660659629596071925025926450836231166572526244248959677286016618888920934476073096811086354038078567693032017371180099971507734355749442066666022267405207439098100907366885470147260341780753464826471772777360179472870854833956198331070980011638466294571651828278569375059376652394320505864978396181699112664384403277347702526637171737895349542413001867752043222409711275228356898579335933007723120741492714033540291289040367238509577042111541443160374263452072548810061063500247610088957477782450720470209488418324088877801659260262378842483
    (route (start false false false) 0 0) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma reg00 : sector false false false := by
  exact verify_spec block0

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block1 : verify false false true 2 1801120316764020438492236150657715449104171323
    (route (start false false true) 0 0) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma reg01 : sector false false true := by
  exact verify_spec block1

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block2 : verify true false false 7 1007503892412504956976001509323715301792169524079861023310920164161930060311047962410887236546234710531024829829818087423452982837288983041013515699569814394279336386350576100603047533126019470788697935351501787234505584323813755397752728855482274216300467429764329851184158468433776460010149370295370736121143798926841987919511512421998195020112770579018341307262091413588567715003216959358027360122428570996887162377831623059012787892059757523115228005146154349553146305886625898443452861617083203
    (route (start true false false) 3 288) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block3 : verify true false false 7 153929951043159330783392484506936798777041781034262577721118133015788705678618852075656682019838819949453791227097803646009103668147076496900828586928477367916433656873501311981177049401062481401933300383651889867134474742316702140144880866113158052131340693826726335055763810708260707771174724762325160863335010926317362802643341870412809150689694900827231470227998322684766927948179627088992319917354298377756481835986813494134057340080127895739918158338754606214802053871805289466326286973067275902888974204009696502423201544556694202798328801215694398222086738327479868218083310156848066836752555409356089362498052732541562333084307371839142096046963793101780065996882355377965482713858747892937753817461352025965670789721891983764539273049614697287075385079881148030408812823626307266675740385427637708459440979356368759225460183830939681950770142222030782125697901234043131462450238161804932873924139272333664529109873354453585509608069880709676986246398942026142912401284108260892788992883384446328387250185853284006080178826008042807131852777654699974412366549406909112114789711112592953406371150158610049994348384750194818330370311578242462636422481101677350865403199721712881797155633507989640873802596675285968451017851008435359173386810707999161948787879962386323111876360352466964054342748448290555163418005397711769014673942891
    (route (start true false false) 4 2316) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block4 : verify true false false 6 165728443127339347853720549572351910086709601358874873800794793224856347363532191187347763861953406011296445944176409352732773220054497139634353311665214599555012615833391880942495478046240341724302737943179731594508999350701490121668161694413052723979914001039082649870971009536387870030886005699147343445578700958527973178453367176793497305941616007882469973023496512179743418858216945232734585872742959256857839500034504032811880238771528816560277938279116957527041192105296205878984567368026579098110442750219324386889504744442319774596435814580467233413452479804177620893807764191986386046093726260635601979568100347
    (route (start true false false) 4 2317) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block5 : verify true false false 6 138018606425757197053956555334894964808162419817911984378368944926624525724902196106941137949708651088308879903255454981330901786235063393845022708607607701564754543865544860207214481065920403496848549118060355658418130729610734410044856247976697
    (route (start true false false) 2 37) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block6 : verify true false false 3 2826672267370633675004861073336015746061684577677636595890510326243888285497141305608881220013237928579
    (route (start true false false) 1 5) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma reg10 : sector true false false := by
  apply join 3
  · apply join 3
    · apply join 1
      · exact verify_spec block2
      · apply join 3
        · exact verify_spec block3
        · exact verify_spec block4
    · exact verify_spec block5
  · exact verify_spec block6

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block7 : verify true false true 5 1699346910588718272921964575532861877973027344318701010695680612099283722837826453619309906766245386886201409993735467338068767570315108305145556730190497574001214939841532340038241632570956959056858022249490350915
    (route (start true false true) 0 0) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma reg11 : sector true false true := by
  exact verify_spec block7

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block8 : verify false true false 5 5849342820983101292933752938450609249934009989009359532640476558015421562791160845337575471208714400145159228146626162615292115308506166073519859219356247665774734747270365992237934651135519930356252422725916476592270911242540622562867234039565931942563459124650978196668896171964340033653990712949934699467110974669150603881484833442010972045433256282189653432982010412217423714417269002999101585897252695490328138316900573829294298234082896592578801978719428730165817434328896454562853084265009945049931180166557936596583788289006343782990374236707866313106931592798006122942190389887111211
    (route (start false true false) 5 18594) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block9 : verify false true false 7 521789278667330198940996392688093260688090432304658323078154946355418146817548490179122006967835638324088242711388412734082864223720091555005210771424368539494446777483895813788084131839173490205883719546921595445013202414757684961227223000031910862230892819178123041361913341547682416120560302860731775675868579649909725932516163968266058926093456153921667949335630487605176109720026552203079543887117109731885240108553865955834339545226739884567891207833472806181770669496285265602985478572627052126865685741954880046966877290363272923216807507203087250530787535165224083600125655665746711134703709338929066787291749028414622106685629483240748121219146007006411873646711564958805121647180158739379139608121862613537052824463391618220329523983401628774098435135391603452502954716905156393453841149847034629123768752925791653968574667413987438202534333633330717839079894900447724709674683724268582728755369155702524114565358043757108453205017034898182448972996187264703607140057812017793968417526527303513519386276561424197208697105178066768153094737796269284901828209689494982480615922293298228605268073517875839038086167751945362361701909985528737833310670589901272026639654696635480413168015861136460435715981307119170135616072292145377542650557053823954700238991864921572195887877419340905537674172972841606105130280710424637062017494916231758755461691145304761309011171222219
    (route (start false true false) 5 18595) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block10 : verify false true false 8 167996946692731216781304630568644243941460592340845033304019117705281408002039973620604920537185495637153155612354767233871920343117871580927942721602223896402725384866536501802519719632227548403597587905759119570709859382834044343658173706856614233753659337274132517741205617033222591187505663285756513247580705000050772411525082814758331073905261062388178798087513999023794184917427004932056510918792580626059829105084396224876945555939029506301081951741752190053363673544830481483756144195431525472933378221063931769454755529224435792637509074215615053879046923947918001777952973049385367671081322630230650616553598498251517927736420268562053234413583796638474329228490768290050903302295668497924764933587767960302524397417603248894151664211270842205585019303679804798617611204264302791863255645636739194098642189402060237506371037707822356108534938261126720731453346589061068641861633977282091400126652219616475070364668824420764209845463193224645408156683951066467728736812585711863264453072452808989286902795472125817785370734365955639767138131589480421357641726014310042294010533193131426991720107077019339780414420651013676632928883204395663114462074279212902100908916814237937531914785312965677206603610554814663673225596243300451081053784223357965274153743119149332501723794879434570079409803850927335198338014259783313862595263345625162114581870070952660415661926576583043548427490872876733953290909038140404211714436937573670138
    (route (start false true false) 4 2325) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block11 : verify false true false 8 124143988632426989859076994720405558470808407871708345061641235148384100610153086631507510056906473937880854933852844136157078993316067725073824415454511999526463560848667661087511292312871183539178610838130575297323203847695007685136295954891917708004405714521204828955870453132845126613404763077913316019347486582312902870772568811712129237489249295859273900759096248622805401603725451290030102292879545691214012006800847178651957087385872076185670929049191167108086432091713371203874284010822625090893588032260800658585399280599716178293021681058421423825776718233030115166536365921051727886236124167287009020403560862685525148654086678438251611767888058548990915890748178090339913214389251313382992630968897576411907154913558412273530897479119879345714580178102842950705613730596780142824208031293263891435953430959827114606794205259936297089732110164466194469324381528475491107058796821228293977067301283328398286371796941366382246777653160849886910847069146
    (route (start false true false) 4 2332) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block12 : verify false true false 8 9575738787149232130400681854501188479375099433812719471908754627446509269423457278519610222064975588586982551675264855353682225543936309298864797970707536698720715053974603851090351053247680738720478785110465952473351543514351244241243731459969881674452354278823010407824705879132928992648630136326224712340674105930432406287121314004109950351634314209915970033904768747642715211909847848842073972424310647902620801641033763701794841084738552655401344107845793872457469227296342797029553358142615486512036535062458892552014254838710587570049474288113484440824046031012076749440917678322697931854516634158906026383150959510933701077222629107157811023988598627603327932224908946803487978506749265767589876630805463352926794962507303868379264819325143235884132241436425406034055468415320277181512861506173719099949178780844687364274332793605858026828868043927233255313222774256438562713715984966180122088852129693592412166337142994986501820706646949047481718774261662709362767982610289470458
    (route (start false true false) 4 2333) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block13 : verify false true false 7 98226807486649940491259268915893083397962581651006974758048225922756617670641356038552120181357427397867950748285156721885700555030059905323759425721372072226938412687598862887282475641803997632761056213303359483354576762445209316802261748832158010278656128442247360082925938859487424834091374393788833990556752744942012037959185219698442772790459567960046042159075300812662299551046355735530974800446458420794555127041364578990539150402462471575666915784171785491770542075718885361162488315155010991476581185947089386541600475685273964172910985828671210090020669132190599281989768118983902570430470847967104762011429512413427334237528024037498824420971437212088371178318638004702514280225175576990347593006026643114192079393100592370407061291045206889411878625829870778647842261734346719800323790771250613847097242752963818873838042097020449515331851079689304723010325137283462805804088804739960715039587058107407873865267152134338759450064244786890544767063954198655197640891069248193655136541467519868514876383145093067498805158517003707001263162427175116512060220537920575909834691217480011072583577595123503675605532348103968726153106386143297442844931675817498991745517225822071372280647479328239165401713572572371126929435743885860727219788010343977371783003776214336429578863728182088736692261937914587216816447642544579922
    (route (start false true false) 4 2388) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block14 : verify false true false 8 53697188222069553771089785509746907362239897608553301266108052414248801742836373056635689504551384775056524615758642029503293860411812057323589985019174779845429621309060483924424538359734561371159519635553560653386803653055508315743124899237799901913167493936637931991861968633019868200726689100100921384192476347075873257544391680523260231247399740365045585636075314394723814007798863083061245795012660705441781769926245305105919625303778740244241618947696205003248416390192376046991741528388460723139528359708147046316379198411910718440743885100599407157415223662724120089131814897607334199792283102587688339046764134356448158948564983220105912734764325454601066058009413056554182657119705032566799148239794474916945833338564725977180401003958558644160935532386745849050552871951705831368556122034650850433579051930739528442415873547187647554651730759815277883494996569068961077254109827245135949732228780906313277352642607353649308264117656643575944450697621234590419427245200896713555715734150111229467904536900192148358027579275778774531308550766117780786338023998889530725524912106720303880965553975877693794832596496617452522331582369869731425683217667560988593680602582495795234703474397807093850203491338369488750469257591113545697989588740994573592086768870382158058580487156384867354038322811735190245964209205609157108162326105667802889033327897596511523420985127764420171793647304841735179018516517726766781604282503070084996970531607320731885346072594151420227703083609103100900822031757121713641117660070743839394
    (route (start false true false) 4 2389) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block15 : verify false true false 8 19146669215963157661083584519414148676803096405916387431187482660618083293748067671149193243668954725141920863160204319892227849731685513527592254180496948882901756976542378894859512367932469357281422459660611941969758397849650371779049420858983450546267049072727494760550336893358247402787213969868155713229298328754178996306440379001035272311294709359905547751097229290018311202248889818362820097048323042606338548349307093381013071834519259011243232881567952922357502929070998623769331251402373382754778739629883206430710211580880188646807355689637662362753934991715769429315665932738279313459570716665882613555098026073856838942878558310675869179211718907663924846931655484814525816008861252119622392566559053097356354794622787492406061860246127748438200809158005564158999485143312266251230386143826725248099168027744143764338537770052341905680375214777246261355852682158176930316785077093708869067876118864902718754290528694971204441266921042979001078287783482736557808489997490270831640414464797486116999040747587298356536845626128031621210705867321934930677848170127745563279254782919504212068223962384811655944123525436085319416318218553520416025913782191184103080211090935955075306804485034456389353763292268160266875897554448643072551393075535257182992715860531741525981775986544313125551854834048511681548578327496517047382042496777092466879126315732610338555878990029562002746864261863351390257038992574155439293107652854414426652157379325223753355064447872509329976169533082506849487078994653668958459058113048521352307
    (route (start false true false) 3 299) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block16 : verify false true false 9 160989118594355967155690552701494454614708574396651490623215909311412914675427061240163164901835321513867404659237177503363896542882042647207020886175530408808844006889795800435309337833608426441349026155323365785270311946778800674200602159826034538766475196476642216332279351371626774053479928211854231790747340502869897917025624726854975725506281257370365702448105357122092872306598321932564623468375366055333725078474761971425257348862939
    (route (start false true false) 2 42) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block17 : verify false true false 9 1874807531570342177121619855848122407868068113338066782131142156000342531282214476577509555362009173141881576945217840328417141095498630663406218200472354539195420941881518106715287688332183117883392245318730993234747164697334014395377934927447852605341543223834687821673686941521230603537635062751161841854974277133819884462685583349032169327055844450410870604563740141385476497860543421345975593699062061657883056801280649334194247327619314337927524864327257158670467680026585441990545774495549563786825208476063382383353697113657447681511407069168613757980302430546895418237871720937780703512630749323332838398317937110209734200994183875235598555627968552714254469214533464787748172985183894800854777316298503180172098186744349441983975260681281193597175058361678136884326280885107216681944573708649807924530002251733106124951310399780834032387762464782271969487030455437244616684735636836978297297253414742250380813437590898921601240782264523270862680479052028706745283658760420945308145038345709792863073110014139467405684541423331134943021948200222852038568918056786403531353809482578156478575427247882669724927244166132791050885714843869711947008742105131174205592883778501305202935978892691875539287264271678662455881261562698704793885265211692911521521027366445334973230179315040700733790970189126328717286453191910451276941090189565410650715003913159135865344079811407972536477317970167889873540615893403762145627769823813818160496581495476895157996177393363008625761392010852565945718902519560355785282830102935926177984694656951151481703865050917127680710521543688949835904424631519277217461408146165969474306096908195
    (route (start false true false) 2 43) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma reg20 : sector false true false := by
  apply join 3
  · apply join 3
    · apply join 2
      · apply join 3
        · apply join 2
          · exact verify_spec block8
          · exact verify_spec block9
        · exact verify_spec block10
      · apply join 3
        · exact verify_spec block11
        · exact verify_spec block12
    · apply join 2
      · apply join 3
        · exact verify_spec block13
        · exact verify_spec block14
      · exact verify_spec block15
  · apply join 2
    · exact verify_spec block16
    · exact verify_spec block17

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block18 : verify false true true 6 93446859604504132259624019437810408969539588396558354002237002913758858359434951836239794596570908385502568188081938793077644266944554352685233257295524627028619672358111255331281555390229563647835932904475716015742866396954640141487850334798007328724963509945050466984386618991547348371468069548438734178535925663520949872437392337153731276954835805871630792603034390723
    (route (start false true true) 0 0) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma reg21 : sector false true true := by
  exact verify_spec block18

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block19 : verify true true false 4 557497248929097954426255781818653223508931412402686198787697750864255741063400481910296896023820430343536464744230105260187901388488761435081396069964966732757075875496116989046058122937602
    (route (start true true false) 6 148512) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block20 : verify true true false 7 502316307989271597206684586458771741827991341459427939025626291844868591992806269851637876628509723588348323080002426471911861860383885295852594345242456397926315859689140147258723288553183720678763428959315751741614839811090925056709395664849790148528140737277562416138175850882142390598909684029846134388994203499964304302032789125741833172759822830772197264222058451412883415628802011086249994442582674585748443174055845172144085500747326749962223648367995096326645737537760990310487755005404447991818384527578225398537470485205329309527723207019609698467313375425673612244701713026350379491771994665598148900919485747587899052458396302798469112936824213428545252048712723657536385291053744171633564562102436476093589009485321300095956795790849674097159855930445836523772673545406722660325569051720704703788560105159195363307735291931
    (route (start true true false) 7 1188106) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block21 : verify true true false 9 4715371096675491485099544008051507594900091322173034764415735068902154018906973032339576025813875727130605376861338097645752594595799066993248502993746922077370405547686871401504368933484636315007789814187916898644170313068225860514628553658156839669551761660203990549231739907462004734880426352646839389089198477931023804188105078127722491742492538653065705721954855952353255522776007581407291986451516828180852855403013404010927263556942249321855435205359499042693356171129964919906659934456012446619959099886521381102918612917054007942744935181293090629716772735096721574169712863008814980693545379131106258042673978976370232632488368812199871118554197217791490494523113668494730942504895670541087662449526565334773417753176531592797638799997618044397738168303638283051837402663516813959813094262490673170245782043527625594608157985763593546439240516876801687419503881668695047561827595288926822686866531874346445400387778804095126757746002758168535148259860400297777730137585200381264404873124736295991743694941698486604479918686971994411654729515485077127097649621519364844801143374314021940671921841671897959387417330811322772879692455256123829212132953083916457275108832848489502401736768651915576783135699861797852734042598661833936430871175681856964071288977396956127042018068311343317423090275084967235753263038068868214501419
    (route (start true true false) 7 1188107) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block22 : verify true true false 7 6191527221469030322900815561010483383096834470345859018766239748481303094516962850244126087135188898359871033358347788291931680682694526655454306241287581393091295208676678849836191937428108829115349416128572032991627908723228919440132593789705993270087401740512238405609996716469258702839793487408981088334878728867737969501368704948429504431350105708246174593392744954002899687020571138056176854936891621875839141554125800848137838865518303097549766983646630154861795899859236796118813393642124587272955937494930253698910243133802427230707638356429932278052110715058558273492789289897873801502452620774839617837617994370511568176885256368177833055176569486727268677339757088612988340878761738229247593569978276604732993304638018077679672558920594062573681992662386699468164001963701540660119606061565353
    (route (start true true false) 5 18565) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block23 : verify true true false 5 6862246852859582642195399591041137717425919785906302469035420699179977153484007566254554841313146116992231354810540013179348176849665489112281631128836195043144571872767753349373497348826776266178616034490492843860035138227463215136928287321573438384856390213100568563125344190034285494412500120154610168854551887581254757318507604256726476637067700507997363188121979796011777361794844601416442162611783099092106516450018322549872129208701880916191855679181853087611354696033808780775362985050281306063339050243986056679948520518581615577063650115587808314759608835457575803674923406739353550743751038349676499
    (route (start true true false) 9 76072194) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block24 : verify true true false 7 22277921279428541964313736948293176306242776289818030578065112131442868164220603876123959303391867223107787838963522779099104377760340141609202495681374393828991954109880501917016005338983816108520834676798273054020630641791831167327189889481171576766926553763118685706063900888360233168469449344660184643462176311089501686709702914860340232843218503822368490546715019342791337917053237218023133250789839664358735190596726972148252954348970207913826509925263027601145172497062117336984623846763253241555767575896363216956546435587787395099580970415323425312554973500625316431184274128446194114245302840432115782217071221283662011203168474084667070118233430876897589721370946619034162788916235223948868765106410042980120478463544690225292953527110603512815082389363878991962520215534412713509041136091892011665045651976941129556300411270455566644473908096727340724013920716518274976193252001904249446746767138097157673629248207389105952913026151117757138925762963246455441215210601735200700245435439054353581393358643510602119142015722472025026215328013596124701923172511480801282417132901320712724834064493218122776982361103104845815402719747750173560761307247350801397514072993174119350774611518305894581546266436760686588407433651642450054714819041427611953965109946395
    (route (start true true false) 9 76072195) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block25 : verify true true false 7 23420449000039210946024299549584212969037365210539020623525655059980664319992183774636484103950197993846320407414619370860641276451432817514360974037854355464988571572425054348338863357926174004489314095079113360356932587956816312307040349342625168352845448851679218591371401105170634013262774233331425873928987305319723554275546715738527691126590979024374585044219432405894371410810804124123450656852461914590178890196690691748216800211139169242737438875096450333565660518317684566135230690573066695026890661376040642221491393382652450993894900183329890303022540200742116531370263770385002350812118967876328255538339024067215264305415571066614776365463278226435364182900074214047687867953351431889935705414157250873284675604504653544328233827378835650187301017273417029350838252215144298
    (route (start true true false) 8 9509025) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block26 : verify true true false 8 3192784208476761347771521577828246699953648782107858670905277307831649116785486118473892321097707070795857593255832867831213737157831617769629395026227524837456047376798507195523132005469147032611379018996898629027743623365997292500128886587329730250263292010395401852386040116424966612938901708691508589446535663806405114352042485927748433845488935181298242934018385533453764761322075553196307217599010762762349062126153616393428582312668672327025122714039994228185003965695276415131060604841233492351623619598769078259438433262519235623002977712162068638908730969933110925232644687029321569180905557868991594523456209479839488448777304974548915980148058914334730331598098026588276631163769377559184279386100180944678445843107379799484792091634276463825736142913245009035682807815419170651137866722973647911326611601043994830237954342707048943556088640151836668198623738410747842624926634691539134236989028557702190119401687406848576632690131516289424745401565566536670667356875143825645371986950366626144676467459211798813881296160829474970280369509108622113998448975140102237695691374389379578645861761809332204379878704393890120256965986394071318605031265603616286589830707970039745990846302664387537978319105710529303970098322214591043414453162240112251306870597105953449283481379747572076122297290905131022852032179268612574179214186304977999103752954701290088968358894760430799504949424786343606281433515830196771443482402992986964565985405887149389942232611410032874561985788035912857374710198456967672970052605200352682602173943689739519258966294146777
    (route (start true true false) 7 1188629) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block27 : verify true true false 6 18948666189548158696586949654955175117965621278841858676582864710565009031904213389014470346880140680202365827999081951438562927573288718756074806860446216127571136157199275345775178546528420586318281704082100843728707808090265459993630140593440831927238868562221001270244869681572198058478252824200421562449910090329964909599395643486725139881044341746189789270573215583442340724549984090071340174779851933529
    (route (start true true false) 13 311593805858) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block28 : verify true true false 5 138252240456397071473299017211608333929506596130226537172946082181300332208231058752907770279095084002797379142353834009939737792968400006682810344819268860140176124697305373986328304788629077954507322116161691945049280055969622715425943058741517613782356240360403710702450400819661379153913971891385347466725651
    (route (start true true false) 14 2492750446872) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block29 : verify true true false 5 395001225958308573787426619754867390115515847049205171498378458484487913081905120740990592493477166205638946067551545360680367414423325690762188484673234610537479978763453979320196352099607572293554303682512386261025034934801386785243188660369108514778713684693067648094674450284796181008376589930427778593
    (route (start true true false) 16 159536028599906) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block30 : verify true true false 6 18948668730342826480507619240767384663292176036433390654840077741760698459371633520325122148311511966860182000724460518328629339324706798501511760402903126089747254656715158897619790452589820451264192029396063348999895802627298197507903656775052620241310091288094540839192098068035911395806189193956297358171156260826561134190114897336308761760393030495399757881731881014196213855187506318880005068729801116795
    (route (start true true false) 17 1276288228799256) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block31 : verify true true false 9 669763688426731492245958643087333608698601843072418687240259502747604254255253168583018985729394145736236620851214310589154366041619884107925949776305185659654260626260147512341376226826711334814581204414782320849771647398349839553475833891891155523048638268033791910498981010555107971909149666737167965576873464027341219876456204025028973808098755110380853391185931492538243620387773228531206512300184337541045180077329932042397361955345310992443745128372278953127095835706495114600892123549890868340722025909235564120422712891946531619761519545507506865520641944129775499166309735311647802458432939041377583403052692997789402291278523132107235543773330641825896299295280318393139702980655146129805660649337374729884325237233162585107205704222565096524490383373929735036275699864239789523388951008512113056924708036501468700341358527027252774424919803325220978812387435262681882847138794670517083573685914451915320617994669515419087692106450661987341573435552866607600025007816915857665875423406184032584041877605771036640652332664476271146914340419752099120179497937542255581851905767015344470652125839045388141143570862416670165395942738987501791769506230030673860951689089058401089221644628420060781869751752178564947523395494581503250423555707447839829315321826541294253998277619907933397868113323350184900620599533403447242558593943026070157640306495970248569063165830493474248657919568635517819421031117667152325125317282814919069907642084421351441481930929377659989766964485920920973262674401169062003277576499142734155
    (route (start true true false) 17 1276288228799257) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block32 : verify true true false 8 6686556327109469898536107408345821425795212621510334957880125200627948728113917187035266596283031543532278432074328987904935741212677586322015313621137632677562716768079765847683473715662902975409556410721419707811595732209210742612515387993674240710788465476881355343582703630082132890439647491873571873680049936247596921060830623254285495408341782837026230313356269340069910622191408553003492334126918136039432839766290300446193620991543142731516593112222036082561711898257932078460537994932960207010375559456684504851966684064963541967780167359732932460083911034651722599444025714398452225206131836439591181188499510392047978012491673853589379774321498368054287427956287369762313767779061671656641048749104653480489315163112319801186181057780461019685929275984506932851581708030502167682086334578781368522229918369764420965684066729280544734100706054058636495333249566491517566256184709338005068117275738386712852880680698182418181293932833761634126211987038534375108462054154
    (route (start true true false) 15 19942003574989) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block33 : verify true true false 10 141054655431417703392666307508609040507271051036431652177035139835880157752542726724294697918068945685541844996182116557263604565483664877208974201648646979603472081597231186438911767643825991085117950408852021462358386183954053131390560040592375163132573054629645776228921979915775475674348038459002268820037525713850283200364428182413459400406865231970460370657101301688257543146179649913807612446131412593609425578149054103046403297477665025118597357722782196205183747169668618497584130384371466992435744275104834638066586917444383024678764823248667843705971989915524642834894212069018823164256055014441423630052238554781605685696995120859935929053175830805446455376365546368875243201267346951075207692211487675213819085488775393826622756666111670309043174938552280285597342576924058801754846745659488326823223973139930622819961464359478433813862463137953700960575132262184565168448163223667474038423719547278204631226820105896283109409190538454440121002714275021423522013769040099108767018498681761899635323268903074099248486054475783597415572643178859868366993738214078398286565344874150661787978631262131709569089587141742071063139763356601800055304274163514324110410036695611906526466
    (route (start true true false) 12 38949225733) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block34 : verify true true false 5 25224283153963932002402424613805212738435688410529675441811784427222625722096604400896049138807942051523067668210572512103905722293941734016458820176252354881232026097871704121816183919099711919470452243781343236970735882944002236618464830508070119097042664304349342826610655562532669389407654958034228859892413815877668832569803963833061818395152009721482153
    (route (start true true false) 13 311593805922) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block35 : verify true true false 9 143462700098829070386749604785173848195114653122302036214637954779107569807463213148240706900490747372414407866864054010798737586103859478882843471246135223968253219487439663864098316805871712573819421569926238459080389199525854068324836122952804364872958708242182881588946323870420629964555540263394605567232668020851132821442567238711658456923323587200561574437331542781294606392880961917677324430893759213206822387881415114676702788860509641334461321244009586905749421399354556434602420049138512465868021190367489561699065992796492288638005297050181400668193943122485602743506140509481273644660902045806407873048956147404113946812138622776468538585048003654839280452723317618853794600810246133380815539370474676113855560634647256449888919142145195962852523316508479901074084482995673639670505047795865931794055414513623179047034589531317648848303302738649720114533935776492640021313538694489610555172047607890964834728666170467134206195172915642170310777662826552886080095562600907874827431536779067868932827880599007830768451530518518735122599565119355825572772998376452632947141068036094435886462337514942221956546179634558246029235213896399784650
    (route (start true true false) 15 19942003579076) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block36 : verify true true false 8 8385040720232306249357933273970765800815991079896001015423914055735240230211765195613311530828405279809408665815125801531329878605865371149122681879449353307257295388925502315650408277424713146063099537482828606516874216754436827494848437802574701409995199623652142939727590402015349706888509639011768750107861018090412265779147582295124118911586897731371452721789580699016473597833270262480443041694566582232026737360007773823454596879090601838279912170844495064059944192259483875806095631974880430045027748256049050699305608012029351680766270293232587412140133350344999569716848351590036153856031124623764693469955850033406723071928922832346608818855403210598842140843634947453951898002308680440281501480128572780983782703791261983846977203582022082878903166101139032952452151675750843090012426
    (route (start true true false) 15 19942003579077) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block37 : verify true true false 5 231314428266642165196094023336964412246611282868793368165904596003117442116909063435038895603902687893794285558886308390081123426702714557967628135447916997689332349340637860030383036667082984009913849087830259618955905838465875894810652880535381641731352824269309840836896136089820249326435009073779632211378554634769921000507402140911899
    (route (start true true false) 14 2492750447385) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block38 : verify true true false 10 9043878559889459960271560311262030697273225302056029571714565367324987683196230148613084905565184196400431118307898858942622433918606403863857188847134111469908224505803166570863377956864548382715028597323108477854408618958222890270571882944642525041422314740080172756088801539696214077925189817602415801768481717543001202288500859056034655102508615361862301709884828529930720075739349887869752673231775543681570388028640733298420777560405496294429789766183861165822881175268457037560402864309001493304714207951984351109658264146323109067801648868736875133081101078208062360080621502789107486969636430308852846801891277725548171113507700875722284564126008531381716060994339299585800539125286886325919995435438399101494290350857791359817809837848414550579266630541496521360304734349781646737775989964767948077303445390662931166431847440880096580313297419624153468805386386577094179563173031999876319631426371786896646587922077920326529657356937749019036598843533263299281378023078221279600312453673735070316059663578451685409985945815985391458992509804214722856993718514477993143640082721586744647757895870153122427286279078854783639028924303564026640680243930163304679187103795084905103525605206881122272311182777462365869647747950320984403881494343210058487238026166361035016779546470233821462517468530646763360100493820326542611781019152790328032053722796683409146912916600232257731494235881812645330942397172203378350592677090077356065863871995657905777488665453484049144247023682303659882349577836236554
    (route (start true true false) 12 38949225741) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block39 : verify true true false 8 16346436605215536586204523418444735212716996982251957893297267000979582900604564961297661777982626347859963753106417710255677974046702392762022353270951904403448158689998172304508821045045351955287523615186448646092388189125434093057065621366741448577599465791984415459694977315153457090642701166000172466258689613897603894068326841570354468661898212655417635555246609991007963249133174927757110420357424616239045686913148952385464654527543418943474056334387366846472038736611416714849976982136660771414134495989342400112696170284260939811502951206867101797645388150443241560825509167550354623424072444972148563770274951997179561822293452338642096091045760246876460968838612609155506928952286662347236482291449444879283316828626539738761389133569785307517114615414421143701254816532518859807983635452088949268810480037770855568386145292165562675320979651006243860562387904953519578
    (route (start true true false) 11 4868653224) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block40 : verify true true false 8 75565822309723678608660046018115552534148479500233185212712065473051500930923526803334614333344673563385135820718647401808710160419695914269334578358905000014705644879588643355865461467487271299225345628187786921578670846489061785788470794596320040067938087950500868955963807392958565969988185291141471590762263625052651613202741046145066693889216086209995720871162897912184666099814738932649207037819868599493592472186174185030763179304138985425476839063873849211929947654827120352573724362099245175480909343226259742268038046330986019798334962552049275641633661650954471490348823957092537030519918316528307611115932065969107054656427673307543209357506158195228089061159244042660234737372582669473050159601658021535775717531740123540327495081146079572451482782711997926728889153095646537874457705630162849325430411119533501792119189179330812636392274252361409508626906861166929525131148552808020465422999776946611921141564245131866467369503549210207770675212770339337931919579286576818452145044273839895180097071135295724405389685706585538560915729478763661251035243586990503166842422425635003444984219167552146967622580357083169592080108686613066437556841305275475561350690561283435836939754654932322635353450391452931985608777224989210133478969546
    (route (start true true false) 11 4868653225) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block41 : verify true true false 6 29038753993703773219828007538131957560319991685289167393125343373739494602629558336947335058995644274740240606719579386529655113765277532083488950003195248509152271649174515417864263372762413858997276662067586446264970434361182747955782446076921868189603155679303581453279569245673295363094108176172184684425563345897417902660771630132144762521397238517148689615620232678162467371507008784644515208966280472840262679260897831933418889480453745585725640074039266715
    (route (start true true false) 14 2492750479632) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block42 : verify true true false 8 12759363949814691946658502226942846090294661661970901314768761028542838520847954326372434925138473893693343647567135441800212611361125622807062004705768139066470807874642696040507838101684379445490441779389930939968467313071722324325856943624069307891211131373768975759783649512492382251182769567065590995935440013508300024107179450649143775310312356020770985304884587833060927057541469947445256358942742098776225787731159954971628862527031024320558278271414455125391017726033929401341731146739523912142125802306005922430127472560953334502384655168317001395241526152451443587264144249719676003951018772724880936478346828584231047679095629443506780663242913495001374911127058632915719030096127299358900217800929142318024113280849441318038501588236792848112426106140525807937783801663317542455586376652415772539433292393624573925877204414582019534040736030107786703463672270240340998617390914067481274456170659412513608135685222136264999235660684295664023985817324999691736040398093705828606322465656026850692500677550314496219
    (route (start true true false) 17 1276288245572368) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block43 : verify true true false 7 88711839837370593023880724581644535183656204735052843101283862118844883072583292421053239624100909088373542829143302665123916872159677425645107173424772162417545332280782330056887612241883759577635579312155354630151879761095836810333155020550874880774989171906202757816085503272328522092970158468177594672140512772722720484762947484753520979577851774043933375555410141755986358526365005886020318636060938495228589452992035701452322122823879441882584646091656358413407977703609373137721407121460672795834027725242434961
    (route (start true true false) 22 41821413230915404834) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block44 : verify true true false 4 1522370672676153450833228362201824392115584470242109204460997371666049138981168050045011695579108232781555145993935939830331202721660786949947121305728581997093598510989398733106566028973505970576059596553059362622435513915213291
    (route (start true true false) 23 334571305847323238680) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block45 : verify true true false 8 9125847973800527801853909384777915016079230627220912928240063249042811805414528601513151219310604127064478919624859628968687650774371670306526929080717763754720778325541934747919713143674955488129503437495686905487453778770398841106041932080074483361986792998147165217391750314012658793086973392293234874293641350476202760724450027817154834281151215113313901345711874032743019347452933233119666167792213921820033052144881880129920866714627291813577288549994076515482987827570557151570683074942613980054242602673354515294370620430844681735704211459798912380885507572112765998911599255781129791907350155890141287829892805068750865029851919524148003168858023466240262849160601310551308516744850536705929613889299596489986839660442126288272332957201494443454171657845951476288340592550483937987503070111087611085699270955507226583730815076563542527944237485381948614718490684065256679174022113102803988551535405434173091124270210339231461674556943000419786503602023436225138885418469689140860793583494888776951042225942995714148901642195104480402105957577396447155896941085844148896830442990161326630941699012730476894204482968689422376764825341267573713883288705608050657479377268693242303101854686150108261802725477711907041136165609167031481745297479907883078610228201289496733670987009703133233470909708423392868766503122630497316837068286754120994946486789303293366937336783822400804955353884460202629277277515695140395
    (route (start true true false) 23 334571305847323238681) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block46 : verify true true false 9 92895196357921540407127367972880761372252699311190965673993577300688793267485080307889525374698628022318947141116323312058751191028239604905077365685130931910406655908567800616003890796576398386633567442295031853151330976480162800104883185818037297323916051684491584443551450172542455395949200306535170530281735645373533462337093912792340661370050279775881111663077810099779860777120958169158777347243500248317780885245560449495187108847774055339650030217787511618344913456625920327877349688121631607640057927688936962563278899359212301824166271209445033564122567232224044194449757376220078287633167086981940692057178671998765425840149516705923173049170614096118028833206972418411456796499076651515621736406523610742526334969759236007882612039086528681964227583975043567776656208602780227129002209214514052079201290770750676810013244800135992501262802773392450628879418076409839593343461486771478583904545497666758703862480403534033775415520262405506914429887129725786009998294892092243333064555086792525296980128785979135859771268339314675079107315773233695687552432934674
    (route (start true true false) 21 5227676653864425605) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block47 : verify true true false 7 1906538276011696981843201272014044826920233999632726267986308831910807566902564278203690139464138836834448165833154711528891752411399462683234664027160810593688912613682973437220225649706151944334707278436201154999752729582682874987399501610591283937820411610037067589865847229016481654132319149700848269106959700120901055972167421985235133208203836868794899328682072815389341492901712075857067916558396556261503920699752676450051416626950774847954666833653115006682700784910921267633678553082109206196798755190101174887936840464477971359420763490394452059488329890238811983443993851619732070642085312398685858360319442256289638912916065840113859308000923515838563417199112127719150049414130645481377276853081433272831833873104050910818939468262781277128101428742032138022550073187441
    (route (start true true false) 22 41821413230915404898) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block48 : verify true true false 7 1470810759410902730750283086940145436088544100463056361935024306699643943979522096743334747957365648122879619452668583185648957994349757799471300441761296370881704688227896028557579003356928514690495500161504408977519538254168343222719730456436902565889176287636601979657332136276314165323628497769783704165234885554850392853041049854992178436380353020134040072585421729980836044082952566355263880013399386551999826829473022885023897863069695244492817708202786473541447718666093519009324276015621072128687602092018142129317702713641232798004193599891925426176259877348894986910561427148969094383002135112981333719514135990274402040367154702304821589321433468105280342466929431729271345031503530515002459225841382402135964808874671840364272041097388665538255175568196832334065840413412969347522848789475772732590579858398669200588873472186
    (route (start true true false) 24 2676570446778585913540) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block49 : verify true true false 7 595392340388546303575847775796621796212395271521045257530084956490784210940690410544208239849947201670216102367630496331528192407417157945130586680746866572635306445105332476367287613943559153254322966232645386380364168183711473911178185151805899487749146435827874728054933407283407775977407775090340685974288406402172978490182837531375823062874566026259538215424471497305216915550273555896147448789502807625590461954964281440989122969046259337049251493529988085675792891270491844096318539842863074557473809530159731811282101932558938057529897752221900855918214269589063187226303822797467510349874017283869564464596642002836860982824112652239218141068561394117761719933213220989474321699453981547347692109779645848708256386
    (route (start true true false) 24 2676570446778585913541) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block50 : verify true true false 7 35408466348111602919132508025708189735288428230119307715061427938159693599096517355987987460792232634115748687891196404842750553612943914713162982010648171490042256052710131885158173184546781084929287312204320143187643940244027807563947392051336106403624372572899422440696020925334898545576094370435402023088766060010549839787659996892344887550080650500851291506689695933059146235254115172830051424648849868851847809783643271092950141742530341825096566712128394640133860620961840396819432796004472960320886007053412748995059765801233580055929127940585611128726841755278274146818581431274347533004419388284405983712310849602080238582216491204562051468700207491057588828370953539554834858402789051010659529912570821186916395553842536168777723027603856116766556204230996084582216027116402450657767474729787
    (route (start true true false) 23 334571305847323239193) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block51 : verify true true false 6 77032797967143670815954778361175100393678609143060499867875634108739220772725606565790268016355693878216993385458538765735598517150656113433414579160651987547199418823219261028052638014034347747482988963382946266025560416229546086651270071395740685655052821052377789512066141018569281232418391500554085826654082648921672182924641430346445151027527131764633021805474937591759199439874408157274086270297698665469836514496560264952215196756946701766573878945579010741709178007809511507032479165781869202121797920435104354228140305915592097740929600000233
    (route (start true true false) 22 41821413230915404906) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block52 : verify true true false 8 51427461800749324617815731054792907457416673638367587611585435041420357071642825626404520856851824693985442200926443385539665433586030377413231426083080416079304229730644312260098096014940622584322016200448880872926095263293532282192682254874589807589463647210594855180156609061016586302477651264544651372472290119920776045640066830720257268465107102957586375654649349433506501671657675785036996306962844310174145996015765237302036918600519923906006683542864649903375649548139532186804763847181081713607033341693505531156680013750937005392275932288435002120159472674418092120946895973404925659901392148196546261431758011141921094413554424103500660030906052014815007165533520779388109475451420324194725183661796359127349286602558236238449180483725662507418948950995415881687346685680317833492244604281768546305346480555664238329840728331591450301241014840227115283971609631855748070539172810086219201911965359714241098481843244997169134661125946579963123884409795800918219280511097139407751177046920397712758865495201348655056081914641154066876514585685036749219605721045900630275700401567912911111675473837835276074983479136180047415317039221556762856985621644934345840157351876645428623947243230550426828260006070093725911326213407385644942099819862159536174875392278197698883686103652495
    (route (start true true false) 23 334571305847323239256) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block53 : verify true true false 7 27192714056764737034934056014512985553894619527521735982689322756108760598003667931232646857589718390318307965097092767178701880993740745133012565996588995224758918394349590932012252820028363836490214327448711024734941102363924504993369503919562072523344423205622286211706757980034909005511096035062690178103962264990831216841842059979387173949582649354267283234005153830158966643745092556869894034251332336264655479371931030221962023676633662553615029438383358071124827008782390184238786518966616642595091838405842887498310095650173516770239787348921846329963929018975827107776156072913082322661417506417064820320593640731270554116906461489260695471397298910803635602204717236486228136478803487811788752812458721870117098901220602668745294890286539000743284486301685043
    (route (start true true false) 23 334571305847323239257) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block54 : verify true true false 9 181473083402982896884112823348344471974843265942233134198378796501883691827044431152685812891314789074747978011024657450136041568877973476829051293085496685358102969139414357913292266226290044157303141884072972444022468460081618230479748595344019760180832529058037868736982040976471195606064409326093570625110396534218093849796398748530361411358507294990594377054758231557157169081140556815113535091621253773651148107068225615148891322689229930462447338387850813203401189596510859053065897929126667515499954930390015874724593253931816098532173102045937659505974856170312278628544987631412413324848475881186983700808202235515800323179625450607748127844992597554446464436188589508803247312019555423116096256719921592204128461368061111126893560840332780154870193021746693031963468817716777102655823659861085707837562626771898213389745073505799257372304780934618312953741844022835783806813198595426056169887110551929604322955062553675221420196830599115767379971862618866867668837598260972014300026391788833102745021817202156702781739161806976994624472968796837994767404887743279121320665664101322993769809086001724919201309708111218445160930311838784354575576085421830400352406801912661707074048740958116531328286574686140315059031852803316799010597664156321391167697392496669423354136521773048014140604964734470031236554761335050789713202212920861399865649403721811320167717318925782854078228752928068927106679438833576751210987403734321283083289264978458697087149035837983612739209230576885589106111859862172927917041302045288624225778584641576473172691465647557006433479891025953732436224664166544477469428588102196884703116620320021580375094178585216694465891312606001892891182129859589700594835879351066097748513
    (route (start true true false) 22 41821413230915405346) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block55 : verify true true false 5 184167259867296259480495228199398135613614068201837355872365162505132459721766907259511250389230549802491081095979552535518399988795976694030840332036629124742485265242868736415672218963623254992577480994198403172806501372467863714156854459678224998505219255632333543575725450084943130363476523393445496680547313
    (route (start true true false) 22 41821413230915405347) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block56 : verify true true false 9 22755090586045534930331769465232785643896772099141468019909258164311373185070432022724932418288423795760808720659426614342354562250501501152898667900685492869160175543049237835455088539665837983710501494335873651762262261584866146068426583177395906040725116181827039312565350968896021176189287522501021436432080272475657187790396383694455014637467062047160925716798518715462044487203514622871486551548342737257967369662090439811234562698582446880768317140784367684937989212639108323550023593193671666872815050435244981512709479420083762138308250916355482325543322958151325101206402682020449792538787762742971854268614611004526382976910168809383310483090677450968310013067391332444979977247418415567589606798446666533955864547019228024041802065301033916533511776926501564012203087933926484116665813083515160729457581271562985745179130783343477550614966983819343289895563401627734162255760412740593072864844617305516253885979650116484612138174866254947187548781434917826838822971328044504115870908748327861950509691660203374538947921859960685559624467996522056640793254228314997116091338941772707387608740449488290008054224903006183886433596567960784623672314127687368927265201097836069790886831388375833439054871265214331683923991821436349149243936785330431862885745581699546
    (route (start true true false) 21 5227676653864425669) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block57 : verify true true false 8 2166020902056709930397431393315900697014173543019993923354272060065648239946494797168052170145343323862982612035517209350662548759178854600298720469284586344321739139789209826260432642774008157861515235086871931715995169688127379550248994703859597059727387713424740919440216599307895056437776598323349865642072043782103106535069402534280885748331574459231045485716603651361226365403623756179867800748109012166461188532465855305985019084722737240637666904683155246430415032890372453873499078889644434353460878268887858699372838952402059097453585876947815189452017481506630360254965358522806222990640872727567881051586641786807398896623408360912797268548238567732204644002821219677382098352540808651946398017075256539961431072232555740144048525540761346968945151312717362935260122577807539568831571463783567041076438658273341069855277751921044568332041814722807207673636172360822410838000357613720516958517266779015514735804282460950994596568701098027865195553874671352689895442675441690660844149269199525198448150551261705827703060483172405102458296516736038301880004397517341844624223149843980269356347058524609789981989086946113306112206654452868386
    (route (start true true false) 24 2676570446778585946244) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block58 : verify true true false 8 29041593329879507230183450063209104086091578416574039636281067300340066698643297205582243239979862057798116974585616508404583720454052420536514422723234675109222521430551490147015853634155546930189529046598725752546708772998443673239306331808378005963087547204318990213725695745308660904347094459010144717376626671322290042645768314572151819282490623655726651114179842974695030118997296752216363376043251897834276486107492700051110445384927613221647609422066510174871671641074602250313859489799609282605891530362166473415384922373873611438777858599292319551803479409154637159230534635911675650782015790790011266441859368445665688376208319643021960248069551985829306092518632691748691885396546258853124821369992394896664225058876165192604088192080643737256151198311851939698508555977653239982879755645831658586854858904737450056212751554208310104832718214303909311123493048274708525440495147323311839812658537495383804311705556053171475207977376012517164632897508882906085767310563712828664573436707484615299776570805279861750413046840081398029887127373932847749772241707528458877700209856909560715975816903292666298550496763969349996979357447063315283905979922806571942930608509290106888366532752575327450759704567853000013899285365427812502312283220901807536805619091315705782162403802351234326829541714
    (route (start true true false) 24 2676570446778585946245) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block59 : verify true true false 7 219396124438644676709284088651056362672834202686154789371445202805470723725577247722884162742034839863300276851131097620664285617717507200084573884107394093108335280359497731373785482511438578946040872150224979052973697639178059213015671861248874117168874251617505945457192451949582666164414231666182708257845963617481601067867426762560836089154964515303494727066298638283539460548826411710342302877764357507456041984890132040847907080742762237497096421991720543191223202672577890921622677269734133600431509081972440883787565047837589761692797982359212678544538203377395421115801194024006295771436264534652385964776654357877953495423516959762651477974444216885167451065519419367231363
    (route (start true true false) 23 334571305847323243281) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block60 : verify true true false 6 5812347068792618557048116031560503903777557950374751850159705980202025225128207015884496478560134172034695425076130644461615782777081841947964354526033274937572276348863185666921853533080543560112293009767241367393073938683518655126540583879023210777547259343495319633468104109560193419383365617650885882710938545311818378282679631015847510836965706180575707922544219420464945262903971054107407196177994719290204825841387707375383116715565158036245386750581178183373802528778334169782584647810191374314329023496898351255292209321982657615051929873380550049175628575085497
    (route (start true true false) 22 41821413230915405411) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block61 : verify true true false 8 8415723554935243870974248157044998476352260091535402332294949645279919888801013518880041022909642989418951611017749490928699746508236985369355592352186517479056409927196912194323806210144340827534449848773648360623214205272476987278908466697014848230062378408183649136515312063329237913640250212474921275226940536599391476872513280484874279497436606227081720732949939817062141918213629068547526683390318420001462236461540413654705536712226343683641110060466786655741864160499176457861609446311883342344652811943081552116419193336631377064825012846373836003381479199849870464682748200588161413848664806340336276630323678005520592940400349421814661280372404270833132175778013457816591828409639267053986003515647160733027743423187820846524875639227626490077808074293607332660052037978831517096579110700325661276528815939398234874433434124917500803529912923983758325462385581946413715341265357575437371561715782082561994810239449808396751320689516378219906319713803938177051257099215239434954934940653061877229894167608321019528279898329738182980180824927455648322897394543278177251717914754736738290985613484817211936044820110083741291386768055476498668377458170270440741684472746289121401170954428955391096815639157377077251611975296478
    (route (start true true false) 24 2676570446778585946756) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block62 : verify true true false 7 120986802165682315228736750166220328573536095151592602107755662734428959074412598243613332536999243229167651349947840691435881067255397054784408480256591983306385276177342542871057739481493057646341488222082261988042649684489084838246149958243229088768090482679906079347685489982527767279252162270856289654107226743091934863297169164300678778387043745079771034735398707064049563861249799734013220408381086262421866023798333488006617584276073060590451396705828292886937715763557059824613440499754506111805402244629838697287632480133997288495482802102922983372014022066960692315327077284026209539713709524272078230550824501010565467601078625523998265129348430824258864717507323029152570645260395085587383524217648692092959942021700628354991569541664650036798339432068383993793733901599491909507564805170736296402306714846212498586661457536323481668529685684253509937971016799057438791262370851939174623513742475690584375007401150841684159877880438288771175941329970256633292634376483074066706125342271692790570838527842347576252367831854446814167471458552022434220489243451918726511750724014140298774424046168981516473762248493801574819442282826496429769955030749915532244688638931948623843731348128376960733576591973678222478943483819058205383224111798402535327641786778824527794836909409804331209411848431282874
    (route (start true true false) 24 2676570446778585946757) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block63 : verify true true false 7 661705096479116239497142434997033211443245291415305128969929615117491475630744764332925114399309205490905844996258063257687715459908848020389294172900218940144791166171340792653500190227499556175811900995045764562955958558748915698602075726693900540344365174304314074962733265487498422976497096730919063986681441150092218937962940449202291729406177261381167025648194598975570067720067874433712500438221503287298414131978396664388104781625970648800746280951912982005678528762178951455900788548563379415398441382262033720082003192712309582460791676341284763862047805772879917110704869525050932166599397971544851407952729033982917535004092435740459664642309663903682643097817335066774840271703422032842708122324695479626195237026506506213316159855521553317557521185943126946343762878357335592570125118100023757224557578742574496548139857980311569485461281599035657039900947647952813421936589877373410288654792502797832651379843841372743518431007966317714413713987188420963618172246720275050630628383435
    (route (start true true false) 23 334571305847323243345) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block64 : verify true true false 6 40209144693954390246878999697825449748342631318620560374224325811448789770356922162432976297867496267401058050657494834263258972649306226598413201486899836057340644802401484891698736061006813442174428100825529211778781665161856976574560886305045762113629791053515457352169302082739430938604343601671956187918798950664397246914564157614548093437378664187255077818814559097888081338239893602016722304981453527558729679474170752247099514719302211991395779394400490596723334567578511917119981174548145103591333501476492567489023904880971739356152332170076905089559920332275428180485794035601751631231482282981489399226590247070863560542030331681699455479626792442448442974650336646727007779562544942048548825
    (route (start true true false) 22 41821413230915405419) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block65 : verify true true false 8 16330410566214198352994218674775600688092590121344538887426771016790606813087256806671307585235404215245971221484645666930177536233188742409643416180991830410276478408799278717918040364023295365265097408875437360397959823561854419654490130406001197704893747014661404695317216510831016967295894383814757732890022714817046253155158988964857045210593457056298513634246751648118520517991379282083709210159617180408335497169895692115709764331259764213568455208752045440017331581264592493414789463319151682984463765610553710762059951446892701693032832702161938341695312188907600839235532759196916340370245828226946329087493439828871652734067688595607307135529797673254763453219139671706842796162890407920194598722802066513398103242589018699413974339485904755288825247673677858372677621507622706586763357566368125283608181550491359648627
    (route (start true true false) 20 653459581733053264) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block66 : verify true true false 9 623766111999011028351472050763735940467302918567513142508730565936666897076460912630607507219128598308098323184863103855302612694257893614874836667990750889923607787911286142128851580153791395685809854749002041174545894768655490006747290202296106265960673108471359572355562071196908215804130566605308637236484764968401501971045892515733320425500620753511060308264511300900777289748224882569332761458018516266125776905375690069510604653967390498531508501849028097633069461533141778014817797233361343702471238192871511729820276474023781968622333708803094090735891366450456043580386755673609376286204210080659290224026126618069094581040747909620064901784377576647754264117770908500653746922118780328780685035764566703423927652524774305532260090787970923659602851923474216632452578181102591003544436511924196067530509342386228402389395387521946170223069482587779803454208850476704647437167043401122905310757717079195132275279791000217445979856032662874778793155566294904405518846923184412554937728271748916086324847058169571949045620685859878204469175219524895019987748574861492487410328044392310351454395713451477592992626287445620268570251869210407916874511269719165074138843895151200836470271473967116754699537521431637632603604433234236324363060112715840688627544287710749825804452636106515580192399503800310481315616488663116293895769330246173875194432517895972330697374013814308480413234858240974591664060116088666768365445446719144976062245678954757756453933361980038657911772333827072560766098975874598681893736490
    (route (start true true false) 21 5227676653864426124) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block67 : verify true true false 7 335176061864108495839040800532791316067623164644075530829830296155929718286745531101396417935776277695713571613556130893858694357232423967336116229710573480410040878885727731254348811959006922742237623767201693009901303728683760974092835152312141525451181961821603054990915589883384281513361089034858011188795545295562952144424797082078577318149588201772244763148701558853430723563526647245993050533949834921224573571070450030653307846503333808011006970501881880534855982068099584723457214247167281018014404707302198697552347885905338370871077894904767341945651693680839057460018949639372847488432531571600161909962726760909820424802550880944231232932612416822103386379677059201824363380715607118828481259026458086718086949868467790088290
    (route (start true true false) 21 5227676653864426125) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block68 : verify true true false 8 4398512981008309650349279713306102122580666147403519862940847553599335955114897234223171908050419483146545228223784815882457869725297196133215102540340029273358039681598329616725957273619389141469079208022439438494739825108283932995621821016577253665001442941949868486060992700606225279676712258573971465846131719260093410467939722397980603561663569420521769982331201787139024344574193599414980432605291189793517144906829580546180419614931865320945329680009516100949778396203716899828182271122443051404466696284701255106519683644149998596306461897674221253030224309829926328291376074693971685592460392224039496728353067372290921861705779286698638670861288285776984341716603434151432172209864206943952489031402242292590137004847431466072787394366979249743220433723616591635533520542403299086183663220557189777673035455595043423133903069637073799554322862535669103774532238295784456350066743930339479244942503763198969951300833580081640377451875450168727714609894543891871902551978442263816653532864619804713894189090030896570701723446345264615902659416053357387066191416885440667794252542466655573924582496639755270918289921276647818726512092706240615437512143249396136352090339650254946830729413073794769948434602532809410901319046949644371
    (route (start true true false) 20 653459581733053272) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block69 : verify true true false 7 16599820504875016705311954976589447112114434364899944203565828638829706123832582597625893313320960049527145989321251781829553686873221321608246784591330394437284400782076275357758355978785886448630995408756168735101803451003308242138225135890266464507516521478169295431224887221845192293712895026056016071878065232673614171062757397041263245838218799527789720491453183330521103533296501581043753998720111304421848975651029214964958342670470210134899149989263524357826757528262732080027276923650583804810832853485268033953624279310808201917892379766819732658567511184524579230200603617334322918739041920678189295309324562561788033726091576725052813614308305373584170631908967546934690008960276663574345167990368033252201920007396976531470886573415158331793491572514423220484538201325347425565379528962037479500687449576475189564735350332940919517415141393562652756489554449243594075572722140792206584110798029453055741975199798054843692952432001979370258962484209301367849109850294919955937652028125990270805401336543847469423026449677373943127062891222755358397126362122150839927888545751197758354150093193869934630681537131130644015844715762202100924435647943189465093226813676547992499239973173557841716363922916070174284526771171974599475153499218039969411836040279567405293142754400786267692160419831934807987924884382587240051378043146193823531735184521509903786072135526941495598299092948732205265989443
    (route (start true true false) 23 334571305847323276048) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block70 : verify true true false 6 72414658689693869452524050871674586533107988041814936302249027278306058690317818284188873616841407714466135378493428759598288990737873405956827960465338335250679830419865061575843281844599513648574205332546201690628504336510882445150463105985402877761141420861280138797207619667875080827395903869916132592409333180138641196523759043483721509246238713366188252778610175495053156619209882785350890075796832204590178554170389336755551713893349807682931083977064192948335804519824261132418647118293253380834328153344778932917769885393883233713230270136619546654596278926186273903425562454360951398039511255143667314049496226283521678071835417433949632273466670822202941621914647934089942093439941844084481851485826989561019
    (route (start true true false) 23 334571305847323276049) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block71 : verify true true false 6 5914911912872643279640593888729945684814527655599708339012211092761695542503708349881000363751591651041247090888563785520315246998024241485666937920346950659935521780581721701583883935183571184160323252668924985835396741628300084950650951768371619082810982007794594300238700695543774313986578786132941855171149462791068033755214016740921845824975421670411179521225980646953846102268005373219285825394828144827752645272120248309276456363704232135111213150128277525913161113050142072303128559414112193705582329525809495572760942413840460216451878926691945718363082485396892146498243252887821236976247144613845511689172945455987522052211486127064452992477029956195890668804598554292417709656506431412034643333789155692546451003328044868507259571252958801
    (route (start true true false) 22 41821413230915409507) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block72 : verify true true false 7 1109932260076987063766524072912541793213825605642931152324492016230457995434857132828971739144074568238358357530097374632470960082337389933397494163287372396761836585455817887065277461271817396854310754865112069182562456850690090484877528124342446297902292434497392137709716698435405395899196006485312968830548758664761617968465456978712554044140990398909765109630620261714934688548069958551264629495228248641590686463198540746276598374172195093850755002005553429933498585466816957139166151709210083447416801060115625531817477858144517361301221223241738058952986595523298038592268970476487388113649262269906885840372639934645866934146028678655373347512497515582232946517696557296959962685045298075141336215831111232708322286868423296638401951209444294795799781250034213571843740595706282629698863216180254968474210643718619352859389717340544477705112234308053333656207480858065724414296375848723402420962257233857495136947770976382091680492669926937570133735950492777783045846018677211034633954705099679388451758144694704453149226527235833144070296352345024843297817810091132533943080667718880933649941367411457712664835689199360045720168987301080682916390070012611032887935992879429697104601781522188696304661123731202026859516660948429121336892284185590861894972500375582212159364309062274717542948553508877327873177929703994609087628901229219924447958853822325916040898601804327899122390472798655439179110879407346
    (route (start true true false) 21 5227676653864426189) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block73 : verify true true false 6 475566015273103738844432989437179597923911706293350192665560259473681216983167635084712627282673952096529149207144911383004645094524377868045509227363731339505618589216532179415055876143469275144662142135604985036791609560224634247152207500293455558206301907940912552463503502151798805949041110830508036609512019565660455612729589697135425391276203054087722106338314732452546947615287270589530315257022456956274866122806027904224419
    (route (start true true false) 17 1276288245572376) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block74 : verify true true false 7 1324548403005927135954363027529395725632024214121816453249237266318060788348970336867206739964931265962423813324331321478645380571925295356707843072873250546259193022291612179031986958811155881089049642937876694225996057047733958711221183676440154727537722929746459597034793859984615869928404671947196806951156099412947344532797124685105932683563161838275231936338995656438665669147993779420519582846840940856835012947361464743273809184002738775922094540863514576738390205349067141506216131388352322971656605493543610067907497639720500006652121712750497461245983910593236536799789189179284451316340581072953232488860550925597840416329613930113382279728482567490447274507072825314452005254775694354484117846089692547327674719646780597807303753926550265944712512538345373567270906482361560590684491817386521641754496672995021380932575764988766681056981762877555549834382821047344563780670574034557442588494342034
    (route (start true true false) 18 10210305964579020) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block75 : verify true true false 7 521995329133045005419867296959075793781800205842369419183948251351160126378564379622140787369677220704785992928784841972743953862682797193806583676882720173777402337564560820679501551925771201861134709614035762644309875439140114762186692206647729381328477962220704945610558666287649677046276051232194621862905574923086500975151686344701427837403241856061144264045959850127326360524925881154943021172219896038955331382394999667164062794358519934190646573246454617998167820992253030038386322040215668236866240251536051928329905576392496886489702204195478537313374888268276114848605791524474944905188866196201789915094576633393795523573155275593235558567770484670903935697419807304298502441077118337979345447447208713998107853855977369317551940900900190821286786079733515657204558375116956906794288771594989057995391002340785192307148864332207965162204705729974446329171021037628327420715442764571883676634903150938259070128327131200758315597613790736676428990857142151754
    (route (start true true false) 18 10210305964579021) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block76 : verify true true false 6 116012307492369636885085978047248125464849620097723857571191160439533336896636761744326017832736154189850482574353426325454636374151553838998598282943096048236923434732754066543642780595001020620906907444705670157884933510729704645360159465003990833750350213590108333826984315014864901344393634333415550549450815646923603930907615555562955470619909940616648777626651748046882799795418432041654053992227386000465255954425449699
    (route (start true true false) 17 1276288245572432) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block77 : verify true true false 7 139684926170755059630521004897615891348250070824066877885077147792454120433087977601007854766237133482881468560831732825421752702480693519839232106059152923923900731086702020529163763632316745912006832760888048934045057039859731264351155808044749185877678939221444059859073986725552978893762189290959063405584626196008799348338756452025042067178710411854716152248015981563282580038892684051766914008520633803409724978686151765527998563180298416014981227250236320895405758570035401009182441911268823143754021749656951430314820412700576773174485552364358571716598710584204216271562129248785576610161406451485814707474930806713429950265923325639073045665482346687694614584779371925206089310976359453928805481019234910662787430682708206430025903188073342462675568499319712697646605766147300582505065525883434855713542147758351186829096356195809166076629062026112180306273722460150629977351006330033252189647611191252064375114327786062983686404415606775945800610923142982767375224625
    (route (start true true false) 19 81682447716635746) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block78 : verify true true false 6 65175168288179607056773348105758477526389806395845033300602868511212740917989492937553005315280035906958491492072241925680441530648512874268607776029854155283682788099490737142466018789946497542867995117536828397418731745135167157854133348517864205288096254568214163260919227005965342259495583855772051779755755535781184358467602233149196037141350118532257904281496489883635005693123049417227911679669467071913849189122920715749162753440879313722975164172447474746076238494436747
    (route (start true true false) 20 653459581733085976) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block79 : verify true true false 7 407026412067863422985898016968536847608015486398961139088939213309632680760967759495646707897206729600985827695311302015016726237237012814260412977482177135288973006971098093601310395007983387518335107564650093626947687997620449687435364066623302197671232479138715379833740778906215075636596268458817078794046027842975103943618657770282900984877968774467197665933988189200748873869268548042647450519898676329401278495182095646713288682125155388389671438023117347273680517289207377959347662260051364967111142037377696701901690062606453282486812101966219239855187397249608582457890220605048810405446652919298385076911855570147017566128933800293007358416196439303574552096424551254979258724785012056534799505824640987398640041693358746026646004577968465420759103372288640634337035108892388670790963058647547900390125461277535214223971887637242876934834925999004251906693882641107422441500538262928053379356590399976300470086834489827944801261321042311729440811513882745228081801941156837391087788642547049114282956778802978079480408866104879911075019303444916992586012803025506519867916984984300978775020513810237769746864389915981923237116590384795011973938416485833002881397513957654881934749284146434990433367030128922840625373019524983474292165547514653605531418394440748713901018372997238167583390956394216170541965594271904959672375381875328809884490920124520378199372942106666502312933875768687132630150949321690106830197316961838438646502190764832621722742643
    (route (start true true false) 20 653459581733085977) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block80 : verify true true false 7 21499481581883807297474622417282634665307697473050192770196379746116973038421503013818353117485870032603764047581321045135201807195443533485225956847716456563614039671828584099139263505199916591942629261148947157672071288180566354582862350284182348852746239364687746089845375545758321827421179564497023777906740757730026158878867326825671178714571121028418838657601142098550056330288066032201151053974302906432596258983597543563196366722938076338032526564568068673067057081162245278834754923418868988632025134527613084241138697827894649727683485428865535276011442338500572683666680970087020059451285030477261308144017941727443426144610706890333194632014998492509506674722143916405908621242980900990644772972396729569943825350657571195798429279044249527860923252930794942796580037756846185389118635120639864785697587438959223627743148183443957770482735876260402097690254199607424689974274203614188517312784376220230008240939337941029248942030104839625484933626476751501724711908846180276242594650960486339687258281762695683630455719184628669091362906601018389583833357269422918629973418906986
    (route (start true true false) 18 10210305964579469) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block81 : verify true true false 5 50808825790663171675029941260064708685967575591462938471739977844151598799704328424438589352475794661623384962253711846787973268386055937200748850967555348466223332945678842315288193031025473401713402812803689492508554202118619784506086500283151051765247093412937255133675893514429833552597277033112343751704957146158991643
    (route (start true true false) 17 1276288245572440) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block82 : verify true true false 8 580927623483509474909154836712764350911897342642981949858300934776000457693242724490330104851934516244365246158669000863708262386581467044839881051323158154404854031700964491773455132078092613942294773300866748369689142825990878102399866494054606288011523016524043014750333911886127208523548282200223661936246780485780600893139654595975140296660729434160066881125566305998601100465619594831717623392590446715008439179158617379720158875505508787112723856184972124891637040395992850048648599021230941456727742450034010394532156914432242871973143471946621078149042662363129633827690249351535102066487396927838770493828527750115461130715017426986114297736830746607137805771866787232228643706670036955232837650604074840513510301463165070119911825943882817008500992519323919123305539366404155611766144225170509704236884052856964501085686399817847832765362689661164114181700482203379444798526343386747155814740871512117112369639938285303622994500878498344158393518946099513473120261698664142365756279825786090446189708378872218469061017746051362314916864553010999988127882245033468178457721148009836097593576526439491474338514581563968532344071804997464199516033495067165443088792204403357559416891202816937831114792741705018687123002181014693929220530095274065645338185774448472331882125956270417620477708570255649526635867127143199580572356481378567981929214713784350502457778236209551540684399873657943560363263153739045447928322797695952806422488746374293733381372251222647387380798997564544437027179882702580603
    (route (start true true false) 17 1276288245572441) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block83 : verify true true false 8 12732283232663059435493626536063882756160736322013528695698090430024926143923252062717059099404571106645472759914980820083400675395233778388962115894395103147882587728535325737198602231240048847816668615238766403458681601600252196777770266725357703487508170838688585200063471498304511990384050238931214369511608630538081037172839023309111324677081372199965305812648742911509178509047705743557594989819996568917688540267264404134189228178900490535166752049749066007007666885073777883930359394663960607585365092211857678299253359314422590383909836032595328061724983331113247857924501353699030693120415599145749008154192265775584370417175093798718305462341511615536043056847224470343415630346297878422086363461398202046458304820337363308889760713573516980400855027072872402158395019357119327162273966091240037604435105983931231521570799406541041240681
    (route (start true true false) 13 311593809955) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block84 : verify true true false 5 9545289050163652540298185131209306349241902869628814200947364713003527379218931851428698284178778058161224609765220078689497753894874898344511794970063905846281954976451533770175575035443001477100037575575623962064637221952972208563744316802539918489976388458949845656395633082881345298
    (route (start true true false) 14 2492750479696) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block85 : verify true true false 9 104198770938174122700764252070333849936430522133278795743127025093815484121653772290306839333050773767182210276574489118198940064317463912525437879426076280053418265427235695474302121899083810868290519789431636475292215480900236276837525207286331016655680059395255991694885749087780576216361486606324440333570706864786737064385468687967927895208145841648928406072664002208231835336629662112053074461314048492363322427763180428479952798973260435106066225644665061713393440557988343214022282786432048051663931706039642821143944529970350383880951671159291025462796805583172491440208550078054654168325548012905530155861707896494300112195938891190834589608074865807293364255474057575788221873694029355673434967316222279876960290014919329151092922672542504459018763979719994184315473597169953700568653531725182292502475992776130875327858197258445678270814745292744826045929122276104462579659475344045332500979656582929540237746381341104777781496562124411842819140306677817764777914737059241468974701103867758583796138550371208072891411680070424628527181802255549258527294231638524304838142618155349966034610361898855031479690879975867213366512859016541283757329852551132016830937286062207930210736089388644341277810692491245764973696022002979751139858751193561129048186957370814391052459726559021192650755014232907808136371614341663033115331431461138699562509874891235361768000867671676140647923672664879257829304006365925254518554491848698572461277371864011295920642143651
    (route (start true true false) 15 19942003837578) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block86 : verify true true false 9 838076945776094524388894248152999767992311373140703793581123092606801771224531545541579466712645609054158586944505190936786271742160619362519630874831821805305211735432920832396387346014407552640969443520815222209378427613928815950569451926766556616684970425477282119106739410996142825394041575116339453120980295874032920963923926137164118940065546684165350052918389694186998475232376781013233603351165899342442474897014118568500187116117784718688351819023871204553455877885559859502423375801120328113111910625243930588675050020084794066487999592305369199769394930393910389203441338590361803111302628227360761342824476586265874654728981097051158607235645522072626573914478633656497925487363559659580766864859047579521994050980373967573931732146881630647928127701236036563768487449247723418055938477058060548889705199137179641555670234363424642348227793976807904712420405122367748004389482781218876676452067665452682951058520442002119236254006855122778267615549469031885385921608313334267201999612628112424342876677353062533076608741454572358653836557835023406160451536988337177551077608865481676868804955257238396678862218840146687322069879510600408932563435842311745455640019075088686886132147227035590875032057045499982813262910171404194976063000398509240794576241209557943160064494735609462857445968944846718281015999134853751547307540951174875663791129595393854155272661577971
    (route (start true true false) 15 19942003837579) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block87 : verify true true false 8 9440726927912613522618433761281276135205744700237588414627330505217424105253361980668555579002000261604813209575016865863149333847592975802888946022038360180689409700971512405529691582636479855854301645872785950864658015548378776775910287267595284727304194978253089312306350765065001214316681305183238941719795264363439737755107260619996181179813064961887372774499508336414606738948019529963928290518683300436066276478873071921810176292277340802982654017606612109716921526374975291645452672218127949468196080543015555483423310944932769051677773158203139112590832710308419887719808429215330382987861119980283060180209776570547922610693510806202197371276707959267419223457641267073650825421729320891880513884428470880946097715364697069289898078183534021855375990887093767824762581542595861714461493599101307193505
    (route (start true true false) 13 311593809963) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block88 : verify true true false 8 1787630352468891481081734534067877272774627628901397007253998849250391928418089517604065945788831746781992923979514629546140876270568276669321089705146881495062359881343856668461048424266918519127666085652127728837512179282070084845027601380981806156131253081004613149425929436686834175538654451123400622768809612378487472577938252465745141888049132192267704773614337590719994805799741492812656380891839805950607573597396313926252829738449663166663905756513867149236386875954375525974954999478876373674607461382804967236548240189460096292690803699642535201944583735428490140735932734768724703019390059088919250657572408506435358373324719135139325879517307738023867279585532142961307784001545642624524735874311055376207219355508870262847910924299907814627897277929434952803918364490635535639318033226689346022348479024852419714213928425946444875091536339091400967414526736289490607731656073898631250998586730335324184882864191012293494204769647575436573792680474265499806778582693193920081620182323381432967218680981491798246779475609439809391180989773758005322336125824188138741596349062275788484299141320331152366660413821940856068393120796340183655348694766105458221425007370712672684396226716358482604647723664372565394663432509056483552439299438651458688323485557797647819926374066914698399622653984469461085193680958973015115078474259464965688096508582397601670559712289585293245500353727764771633514129825490732321943296088479162222026641407095819408963142083700401754
    (route (start true true false) 18 10210305966672004) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block89 : verify true true false 8 3172288929521735865054539008146308446618739964853149727157651504424224831141808650714410228189392375732155698244250569379979422942298792089009084322531566063839544983841249469051220032043764960217282141796188722382186787263725481879030157487850286649654672130797307976175322634085789022972145497433911401119652957230427315842025402535903884684554531986634299053169541542733829081878232592426166274552383234961431358037118784634192696391294899667834635070897562824925399842159974512438876019740683073373387553093614654670142703760306746728918956271604530306758980425416041759321125110454662921587475524233941210615800125708396898614930368245563230752961635758383720186777201245743778360029147271593014964796386862209704560317100095563476016809769276638182551986553521152110555214885727750648241798044766877480445906704984694384969189779616383736835146749476551898108269584288882248629190283319992891876034141664978402413246308213360559622329173988894130632144682565698630319725375280222468483343501017626886488165985529633931773687500159223435669574565898023576559846970805439495401933499420152031039718093764009695446381991034813390555343197107231689803058847619335703737637544196280953567856659668871260007795522827655106151688111944787614295003906111479632277689751205080304787404432253349964604769177385171578410126849883997566454483003552782538992784216063589031477034485226896388269652330973151248627405145628550061400794555413632919264557946885013241676910283745724115088990393528895125129921375161226926560678864825794257145009728725025338820457638657069401282797762764909523754910330076789410005301247059487720194716964386746808209722912622349148679096325788499914977321073998384666567767115117453935226192995818
    (route (start true true false) 18 10210305966672005) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block90 : verify true true false 4 94758395705536957336188527220315607105575612327271422008947038125933429880469752519359572408402902977236936861596546237558884444868804246174613221409518745208604778917469280068228283619644506025343026431618635718732673577977187
    (route (start true true false) 17 1276288245834001) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block91 : verify true true false 9 1037889583282871443394591846221220286570312078866151571653029496360988775969382810870456641363257464230674104379449552265277626196822004592012015174724138752560055844188547117876036281814747048326013869553565983676697415796393274856973737599174822632125846101916890789497629842220193730995464890713849714874249567567209412797897186248135259614511548466161108397327968662634392902603205801684956283803746437093323348490628910841933023781392208192099751524303513626997355896089512660499262101322115100477088782089354495004423888466580645013950981517875066117432513358319100186607883377318445367541530588596053865248695409327371914432297693318917369154349335509806612594520144534017121622499922766326223227605415519732303959015307512764638157841415603243135703291443993369226182320644295155186857066928857413976774818408718378831050796965692822349533016159615007744681781537381688925317469934805120564356651726390593062349211353227840144438310853975738024132706273102426435650687069910898774286476227606948425
    (route (start true true false) 16 159536030729251) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block92 : verify true true false 8 25008145448419103145067235202145472082231636569295932753064621198319622029002051075411631739880809757561874850841990261287666619406222570719144730660307615647165691256629540582001320465862748209691556056254772973422715850321002134406243167312509253829511657101877053567202166475355341439758476393030521114310635750938193760746530354511597217802483741381516406291256552130552660430971341553593874077216775103233395047160447872654494433925765674365880037347094977978455739294373190699702802777030627945086086065644346731042337724781535100080531245970114299170285866476241896187275683797756712494497263886630848266475357429351688064986547557489961218488409965971226335623634456775250158746504050096315905490788934723853828300379640173332446154088495848713509941277953999176331717007475612110957787127393900271709383405662286711799488601676009614220326817511625040378623405557039706056786541195457206860362630310077896443072013836325789041424341238510569262124409296890121524709893765674105569010163679492928124274020265607902860046295311258243236470843024267976696631696305842091757066630136274777007282419056053161268253662523249709233760456847533036723949774037086026684997973043156984859777372880994651011076152177458545139807122232376977984646319037724723023086274712468945083210734386
    (route (start true true false) 18 10210305966672516) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block93 : verify true true false 7 3368561437586028264300815463969986757620681299691504193923833849918115080822478502486453477573200792243973327787208875587877319527907503227621239862850762335949524764805226269984800097128130699313826011169612465004183056034208130824801267896339298795414520899621446879215969336865559502859946583432534144726213416161578136061082050006508196861154270135503958425560960434418441065780166974583123015097648571256251799701450653072254175295964163448006577312731172111387203317291979195930573869261905555447126742917247620698519263341493462039027851290200242170612242522305334869740539826306335107587467574718973787626547122085114794334927495310640427789197980447616719878422485238950231413322081414926796093930841271542916783942423349203811239152589735845707751039344663281433888073050381412771607554403855714887254957381476216086803480154067466087562694168682
    (route (start true true false) 18 10210305966672517) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block94 : verify true true false 5 13360809874082246328479825544309595978956979945815468499058139584519411574189557417472925692140337982523214384213792897539906860620316024736076460932964428500699752420924309660646099856155048187476331924875382303293203769379094856975038725931172800987785958540627933819505200124278531406361722371223272428037400795537477199333259
    (route (start true true false) 17 1276288245834065) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block95 : verify true true false 9 856995151315225613155221609384986217867019949266016978548735702536926897973611354249628975492169855254696431315696913917830170322693909017385333406097056232285200605952294725019400295408636663900726018129137173795399135631196515565781892281843243056585779177826664386725037304176019201302296060426476929871087272299515944705262961822536414481390065747432695974076607814299410698351117539067329920701017682020111934032152942988167994842745962451262172762536976533490795825764811435700381594476800441933119525063566641962403790843583392961962157264527236552420206144371165551985982080302124413722321735778014874554652125337608198207824094114523039723005275237098337273582241099801239711299136109513387759159658280098788779777126805156198154774673830577054765542512212358493672502238185399729625537597901075476731591532015111812956383871649613298398698295746653111631411105781983298182677906637706550405643368234896454751743729002584813394813153019518315767118429854466792208378751294147988729828788454165152059360539129590076300590510497694901463872461171297290350164692930417907532728655725340503292142486273809187034521114948540556147216301672631113640808955327799869254607082404804038440953638711867406705152958209365830727425630357236050695851310673987516992305399208014035644236278348668149486546147771847044338201983831716890908609265840848418185063713454250478293850580532225
    (route (start true true false) 16 159536030729259) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block96 : verify true true false 5 1840625874535877785606033540612386601493092386403875262470922739951100532129696689302459284719833812651775502012655174380576216828457611609310469220547162321663928966670040393962475940674925629245342489003767860962708353866590366660689449293368703357063310360504162288721578729598208026497325811661561655994048538861027390966635936854780654966098021461503468111388930792423766070624260082879837953822159703963404689109359397555
    (route (start true true false) 14 2492750480145) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block97 : verify true true false 8 91931777966537409361905099841133081181475585802834636483875358576953265255647500556825275619952672353929157526530983242906883269766959379016281759519602461337562448205964937220373090257318527513123078894924514470701863657458805947389079825733290912552802362289196059924585440192023367544277968297895347678065052328352211482175831539060025072758228055282529090824139785252619611396835443271221633448043635517784991458987752258512529591789735410725741631164004498889349416798289911046887602190514249799295584131295771450058253899101539645108707053690443287987564078813960078265435017907522733589048573980152883261682255758574184903995392081817546770642572904543415723528153531299145310574130186723969101620985502815032860727817124044767043355099059571160677691124582237026625861671657073
    (route (start true true false) 13 311593810019) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block98 : verify true true false 8 355548105306222816266249735203623699903874464608194226571386409093850972285999319942212546841330890905210851813504429108190266098313908737774442894392831748946746177530332110694746875905249353935854670593219419272697329408451852332917736617233681042516999457593698160528394242025227585649854215527543750983428909709960860263287619066387741032388505072366444936893530089605332628271121114521292155245901924032544118771749098269918261573012313275423933867392163697714186055211660338736128068871978087611105854744781123899431848519143494194536824091898752466852150596810412768626735957264743297073004544332482646786428796802226464710536973443494869496290520017287426319778516210438074103314924334516406042409319624516393843567682775280069081676401012370881803345950902614800183431011778179119211211022262869307422502832385361571246910026170309754790208722694130199905394796553512477163997733467760715078586572590566218394551334112305099775474288002761928303937829151310404560423309780467848814092103306905177297490572127220939156096972736262400754475358082336836526886259302320592306140243875144215611414188650151343894403832485275643058937664819706610409042104128394831351776656435404274337982102778999867015731984985384058013546080064227325973422677524549586651060479145033
    (route (start true true false) 16 159536030733332) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block99 : verify true true false 6 28821390552532268261052560631394357271175713098685480327729918168329166401116017160859654972327356392730516495913055705160546463774227465657268420937521814189894909239398925634771021296281754102566031436757815028596681345258465836640676904316119950715183435510922071302019456580462540905168493959077716378664239014642188935430956216392899035377527329150235000340022873550045400237425185769118389661753315022031292378485989355449966151046951839146789320138779119489353386576758417102660238488034242682913186866778191615696335218438972058604507183447569973662078942204033949722405017300422926975024894873
    (route (start true true false) 16 159536030733333) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block100 : verify true true false 9 1194458809174595551858066977736262487476052260509127598493283182099085979667794399202101308609205122075657590344550131922210849002056395162261789559537747305568473126329458306813468349675888926269664372790553540701025783808654003650581829254382996419976991784449940545925476971713216906524731770219247107401884365992755428173696804869204885860195176154593575520951293069271114332712343696156099236881923967037383787557481066234475024207584927250078400996547772340383143382714435038997410256745410135282073464311498566978823793886012424018758531145248544654687380352636912711559017250114997070451524460395092047206575944024884982948971265791600264387485980605957539411978867674942562567193013510108705542025993141862920388892852408359155714872428772579156944482359728006360096047155078560845274397405217317305197769844481298339091477996232323175233025225442702069827125936837174704673873547429555935457581633502025464557062949704011549119166644600952576762553408576149954546145677754516559320261452808000258068439065955956548166692790734785609791397171025451131373618273143537333547785849920228259234114484092785195506796920965746212316762755683768382834462071026214892006650827255424123342883477406488494798929923930420153895879347085496057612159903954678470495991570689828958594652223346837760388527592173325980064057000440793164414880611154887841933987423578431918633363996482234603802420907470969433113367391650759854519483518225274301928042585267380715485150694735542559204837634200914568483916506206658805261544511627914875955411291816397522294727582271266790861312004089655128843260968662039142760997759972414943017024034075388524411735188935627586797570974753886215738579304630941056485211620625886733262398640136847688217962409789016549673898906346288485785102587607323
    (route (start true true false) 15 19942003841667) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block101 : verify true true false 5 122019637258854184727390826656536944863029221484883971791315977756589668534443306279218757508317889633537609309617582632733488453840140228731215222344476646378690787233422776883120481603518874548030055412604009031116872127757752568952619634091904489319574720150929924886578554837030708703678092796680291691066275240442190909733619381404953817419725734678695630359152321640690227855699050596529458353211964589806936103441745898048314
    (route (start true true false) 14 2492750480209) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block102 : verify true true false 8 121169955450299821392124910535778013643092191099252161344244303890029162952580561591122553477755354206711019592905726603558876193211880821780554924340190346600309594180250794625240680961253473756840437691159955129538279406159005499942345709426859807565193004624774992893519316890257385375392502847030168639219106102198295377766379104600504624120872697676751667408490950897874629273433348415399187296970883761229199641223463495531346791698861599385075846210138336949274403724362280325451942607354430315202234150484056842431050875107438191008713315992529281804302243543042040593274320455106595940357974008383390236412555274360381191765757690438679456841295289447386528281096963574208659638032271861436853753138014802724001579777219491934595310357338106369136092491180668083602229136229868015180497541784938566641655647217985928145453917502998675809423096289736225586913484386924406893224691921454301355570408681859028707987867461403442278321054970660292538708781458117253296923322732298238670759507218438767308714417892126433768824045795013416704813318121627909226943505147690576344518389752749897631165582458351654741303175430266825553
    (route (start true true false) 13 311593810027) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block103 : verify true true false 9 301334337737296200092914065607641313279611775518865327367202730655724382181278335158617632172934445354177323450712095749220617801618642448308143330721261606655112473591367345382899742314440673131496349266349073548322044056477708651603884419463256287740221439530915968461127271037060626503506120840517597864508067844390775859642157453710984806498991851510162583626078509373588005779238005900726049505935457462796277614341877867039240112247543770673499672083011371541023475904846891177889767663218039457100631996302537557577947720330204468117977063607382851923159824792082095543732379888085498755010723628408943013925869615744202208669035333023641976172592063403152118910281560398724759332116432304091805212027320088653729895047915977388380908498682322378947782956481528495512612995495797157910423134436164192267424840190735802113930051734806446687575647499341167773163566968894278999946023440650757743206068552044156670894937107781222729213353494678021585511650993763832027377302962583644127119205311610710688427060484939563967709056023223308035767529051756202506912742621089150796443775351326198133134199235163265383439763098953448255756450894446567691673923403347913002060429550977690526123292272294345111998351781966181797852735553158283279733959923
    (route (start true true false) 12 38949226306) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block104 : verify true true false 8 40459861403294416979291168716938471788375910066277150705363729678511257174032676851945747714082772365970326490168465565128584662500048708816057447734746737359600967117750741242728396734621450825505227209049751417462551517848357353217239341902710361949753317464072472915145316917472702958868537652127168160862770515170018521697473358644777949874161217543625861044530016860468127272622345870965306292434165549492108307516275030646806002032341137883462524643177491708073731748384679409842611025259126303599974750214208516138482702083560782197889767599586672619185082740314913400602411045505622721185734717425613569020573073429016111955112054328994611224247750623498295729496916083348633521754197376548167062398464638341017865451893334212068393764905319226677821885348167219931671525253979576519367471825609349474691791625545120362867503821011833626743725955995
    (route (start true true false) 12 38949226307) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block105 : verify true true false 8 51192283172341331928674744756699563171344459853845940446641828673235142878189457904870634092667759789511493676738271840612562283351777551776796994128101530300122220874114200125282009432784431062170115718772325341528118999156506600905705549173845228573398012554459904432335268173890795588055702993152002107704352560731445571739053815901099341520483683142493579684860442541466811288476271267557423356871470458105977847376438149587954342886833767761922961547817205772183452269525640619338933143355078877561944427403261437408336383615830052790565305503859569998012511478549373598100164219364819664616631376286634683844338960858973817763589873305895834137226669663986395778443003862331927784543110785399043169343902325844339997367401730676669780458681255143543177842845063477545353839160049887991600273070037577278823534899982117116430161751152121695032140411117196537144325550997855801454379789227551786796506427273213941894877774144396684322739907241474296825427694263215198649195678222818301820278968878088477531569677812905709583197915308196674341399281400256760920751096724184894408023424684051861095514682190541225406636003530609920531810989766325515535997137003387471960824757192193153818722206606009656566510181544826259479899232169074721730874184137744725981273733089240956022289119101014787997092035725206927261393067601114632902007764859636278303067904756599329581750432533588604977124611438597901019665448218686937743878118288262216426376287673030098201563996735043090730102782610217671849368735377950898182315596714615727399495671444661512636117937255219932507613892099695205426628623015504482869152441530725679501399563929462111199492509290269552570553729811545084968216644428123334672290164749838900206582475325063577
    (route (start true true false) 13 311593810516) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block106 : verify true true false 6 7128404103979299777020453702375708005868180562647518403879335484823585830724664465958542936775237249275053053928219347061324433699391158700020359952393008341396931097269740624007904151884892591011739507674076141145569513762074187261176621619616764695800418791643612137919317291732214917702886489553458383798682413676957118301686791506703791589914869687613094323840109428960138022426051982219334785422291366712595367943723023987770177566748650742168402907045316860201276035603231619077368907947771871980505278030112671599975634100156636937399141915081591186856576112324059804549658166902933309548883865195326350105878574163918182446789641344421700869182259513123628187186713188711400194976421328480549668689868522430650181872005569839068861252298889928175999751456299368978513
    (route (start true true false) 13 311593810517) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block107 : verify true true false 8 4829407556171430932238387934773924934072191541511459904358792354962536487702799101142028375117194429123819975864137006745939426307134532228615031630545197435477916796804968064342406348353768625609532801904228384298666469300938057526528726963883399085628409798793128391471071613665835682427060110256264214545875922900417307768005862463709453498327120938899672730216448995654611148131005126699282719329117143765678707908501622693878996230339262479262418511528774056971118916692496055573738636581226441189763761917394814965008667109315710926378962617529072182471438263475067968703856961563919412507566015451244621439635688819875120995553760389791442338509992054215799739525500800467667477656420415744837715997888302860677309454439866538252789960368406260695474556756981977064333861366394205494618654435940726264216790138979355138279214234868069659717914713847310260330961556216746255459189342266587915899439189915760930453110168904548556523129679082355622502936466477782312454465017269974435395982202203720047692689774747350661732302196340789104723574557801949263213267809051762567091127707761759954839865474211087071764804494092992464631142143583187063275646936614345952771113057426973318551508796142363039350874393800811470208361593393911073199613100370706659955594574202833279265351488408127929909852647386866054008719495877125738331137872644977537674700170772173322978697090581305063342796810550380302311045674794738213396120143219743209213978592820906973799035852092151263647788450348928706789025709625031481318125838360434499094466426008774714385044753934804910583963503718229570863874494072154042835
    (route (start true true false) 12 38949226315) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block108 : verify true true false 7 7121830290679314085509403936364283968194395261561263827364940954166992514927685449636163878740171158954118090849097025558511147891886049575375079087661261145266977763465727315055587807717748736551186469308123996271697129133170920119498663419241715018830796056661260188114477651920127824917142510382996360266775867889888956926182039657533318905902380804537865630974286626794777311607234545948980725580386358684214491727285100565489270816590126864312123315369889324663416003635142012353346326930129809950149314233974829407943406472325926748635792384210390949937629977579319845060140003608101200950179324649328432199483726732001986885862587616813595140021791138504252996963639067935777256591743582969816488854059505116419457280371094771519033285535180325062075437919122195381795511073499316136796304531111461073727616341081568995398432147533483993903580707721016901292444186606574878826975102743291590429106063343671318497309698634229590813444512728745614837362610755994371145580121392549560196294301906861754848951117385752702141563384300467785649663289280700845466676952673227832554053582207498490213562865022202772185630711579
    (route (start true true false) 9 76072714) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block109 : verify true true false 7 5923361491178921268470788645325503870956096262364702282338523310914385390907967121310162363848783651899750902990974096991135871793210216640261741233273563143623552046022167405210723209145045823069490518479477506941011118798487029912192500244349067955399708320522001830577632874724171523585948678944785962245139791509906370470472317172865319656249851974374689883566542556139204621743968423986585536479099649531992186208756964342183077378114884395621594552846792523333128818170675146157177549663724898509222618806215603847585653103246393434829209681606228967465090736608989443890073924284859390413747860600037046710890524536631530261737088454576970585069706589594919487718654048765599606252716233093033508261036500381059628919972235787079884425357814661619214425477842195858076472588837088995588301410578213529073795981297274762213173680300910990314741463466128130975670681
    (route (start true true false) 10 608581724) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block110 : verify true true false 7 6875650702363625280423611346624362331093053299105169004285958854869030251970540917993017181511367103699016771185665444636615446104405739776068883556980074745966182762286721687791291353657269041650586751369518986310852874460771704605846684395914667406015066563344791429711813639003237784565048555861874198802276867446780813827870246230314315845579349717652243715915756383934824010680636114663420797774140984308052212786096861332984475634655136091088313699310877351484284563189228058510639589224415360603281198140226269860010030591162943478427882958086050197614702630104408394814673926946779302022526672436451208742789351272314472225347915024834765417796343539564711631984439191957096242333706008892451217528303102424925766171267386225521938445849912898089297470211585467969680674887670205424214028670831696940932181628775963046382316545003895705799644168900964948632928063293002162926134945800076468184651150007177738344821993469936410741767437665410845905318656980712266445039014616174756345194144401246500865130417111131829381616453649514305754042487931924003230622053839765539710106436292875432882672951466535849
    (route (start true true false) 10 608581725) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block111 : verify true true false 8 19065044457983278910199635928002417506381685091313207690490430426921085525267328004716071859765009697061182581561738592406705732659841544079896054314560959825042258411273305701776820761847085472341448947220887247822537536324814379397339053457478053849441419717546899505790074205442145691202177479266260832951155324966384327985974518808973792982388230978093917894045233117231736136903479101272480239007302206456847479390481035633851241011200539724457761919302017658115112193096866456059331167892232297572962284078064286555325481225890670989430139842035223035062604095759640168599847793901610331158977194983298560622781395546914214565448565382010186994346905899979177387299277167261719968265601899935894145517252121651597636662527652473543807543857586745017170114364432988385496504518413253730606558887010678690542601884593329021420056099348221803051009417527229211250248449407390816175742104513188767605533421485657194187234600686935319481691239198587832789003642406050737087334486714024385604088971873151993653696650063074867158494812528879528712116356721146783759547312253730093616924094542692015005445168149502700558382030655226522325556541363115199945809930123
    (route (start true true false) 9 76072770) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block112 : verify true true false 6 6379964116248691042838191299169811075176775603079245244725959354440220947628073334713096166974685516615789801433710018467818936427777710566939512560372126410178226122570632028665616121119698553035290476719696346418963077194332804330409497602095852547299376344345727453011946813188656731655143308694547647384075678039513460929712954163389031042567443023340443820286107480906074771627759117221249754739555870796407852122707539162794112189457503169152673535077038061353082379422035165968558425157015343965631522140587213115825266106262529766116922881152541075724453216177706471704535174650
    (route (start true true false) 11 4868657376) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block113 : verify true true false 7 33184635687258647954678866892146391323095108110895078113497008013262506609659494819961907131424666614177928351779925877510549350055852161203370341590414225366419481442984203515506374168636070599823860728977549231830646850858520988321370634028118875715131915143792631103989822583622865409645936820638674024077791980403500496602971270587132863831930339863045969369506574750172659348057329149226291491095718659460039287985948571891011077214944599409018655812756156313314306052632133511199695658228339181866212419509372826079209390890749575851131881933534916510237273190493661981883432749454061845942639505767802249217039553681439443151218334663566789433239611631485498846525600053255256464695164846352126835666028822890930621995685915401206538186349150577127515945702158950874115069939350019386566878998098367648514294934405542164801956958857774303963680379216674779329292824630297171805033916165112371182202212010512204926289683492720158837140422960887609699047988695081457772807366469164258392281230724086051790152867427693242756800881578828409709135743279593464458342193581019114068939804651865057667325184464784946702861519148439345411778998748712321054342288508380589219757976036132441145604822746926976524657588018961918365580352149711323831369884370378015019152007427143686951053005661659478202321814141557284786990066298661672767265527078283090821587226
    (route (start true true false) 11 4868657377) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block114 : verify true true false 6 81578557899768662534778105976685806877040110174902466899939208363712943732864446516429651299763298745216516292347060262979694107248216102934848395687373980390605178046064916728879942232757783477969722901572063463947672637087013769115712304324635289168923517394463033508659127547733143885279371167927683657397041125973118135185142967747000514823415391424287616809455150980056204888397788827402383089251483623267541372208733603352316138940801560605116112989621063697898135920462900733096131525034206115959466640423347887644001621926883945015135734489266417813092746489981113560204587038231139290437891392467501346383781931285835389839577011874544792244769289818236902840615762505384989099368828898613414766686344196560056419209562950849
    (route (start true true false) 10 608582173) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block115 : verify true true false 7 192979482759960063286212789195941411026279274513597413727645800911218771051771144868790859929084286060759694247688144440201827585025234530325416743386145925086116015307958647150714631113686658241746837236342394260003339415537303653697303009348598900312690867059747946913806789554493186227618848167295888266593313750098796115206065681121105052420150642320600496976783013180231554310800946413507609126870985610929698213284751435934211548224775312502266809698431510740718806752472221586071106922965458737704979727242260117274359357496950771513198027777750139666289727188157878868793675498373742041526515041901007195901025364077224678450970142092595141442720653835995126201511825728593048179994701876345280872062520528011447303097016342091603
    (route (start true true false) 9 76072778) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block116 : verify true true false 8 4921143343538876809433530754245869350017044872905721793273468934676095360620372257651928393860034564482023194473579422042575989714006324089835584748611377421482550053510195410509003008465245710220267980589188622650690408740860191296795554129131177946173462003982843559684636293847321224568494567065152744941501321716602455920495150068227318635055767425662437801872717283115430839532238560593486736860751989832233280161185912280713793576607591848409766449972819470051003882065559423183826105569847351385322118762197192684026523442759108214818979322146816410124108480459572812365813736232748797514332872316748819220191626695723378861678696907761957666688461126805364804995693429205239619863442429539220241699236813983804024822612790399342818787423061403812403347691122540183226295659396418650618918461480701371781836777574178032341461806833859382779639517886716590323245479429007986321945212599503255200022726117229626829889049905623709202950574373124896871810959613939984533919834740055105256027144875103892574429610470028783049927704159755892131114922405049320982332527356393917130331690072279886567395546342452398377385381261948902757921254066886939786304715440302985687681018541726478149178248899906256717327524757166513607360677395476581996313067264114541831173159196663483257684001630579
    (route (start true true false) 9 76072779) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block117 : verify true true false 6 1967813697477958832608048673082015570248390905561168365542806466595440515587136341532455724517846447852874546883602984095324811488514825270568269117264013241738753041612308029585349761195921159302996922997873913568221893110183216756198274522121635995385467258733351210447033316970073980950631567494696645002774814158503844925124262141414582049621025827134106553166249788162128042938293752908899286821121476036267494346672893884187512235135228211533634609523549345483335738111487733455576164704588406686580701925239394526839631726974714077364589707928963480031830120542258925549142623097004466237889802936713226555079268370349613047066371614487800175955972405714412597471731568581856483396706531182630984956231081781920859541310765679550890508537812870402529631103358790806052704956297781282516785670006860813203639164345607860804144705922065930308677973436686418618563718383328362538822147893825495059505706394905276994325363835568467548386028599230772403017035649635942424375047799656855347388181367074574525152601019140803550234102671051198584273987740121241111099554739059209300246767532160504061475259087321899562704278095904335927562335497246345476364225879233
    (route (start true true false) 7 1188692) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block118 : verify true true false 6 1119517821531156780176948504176319563607509906119411258071460975860342442423190978770710594717944046035159886790180452853945605254456263239300958570264585621138712730802875520853309984130120598554473871636319821266005009920721924376912665607046410369202918593488576120729262722337006879038387573813634520717906808073127085832937923887976853208997302109439373801866472241352294619168584995800048088228390953922396742691131521783636365569467617793770263901705564057339702493716933891948063471410473325810896811708207555997425620700235334027755977859930527853265121140532330984077681632752095415583488901953607636867661101473641618290374632531443541108236852907448703671650026012021140143840133784095799245712738353555130187457052623622510049441550812031284035682689429740112032826152795844726934593887971928950647618847905806715376914809333975286577199069599211856545088069392829960726829596342831919377886644908617154581026019293600073237359061390699620934004421047181492486111527560926582218912248124129542081616228158195390004158507129617
    (route (start true true false) 7 1188693) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block119 : verify true true false 7 881444050929925682160961420686081258854207048559526267593163927783325573886216416516044315579370090967829356024474762416242579175882706080337697493876561012996661092733584769327933188916138553350372656326290662268004867027018757895586602673158140650438356411261965484232435855785254041061336238738835411320230853448898649980069406551873007327944865140627405199068053438058041249464626354099993425594817825829642105775404905275394595749240448295028773444640061914281931852083626055701544730688077148864516475107679574063631105303346402978633882397270606962358080546509239816368297356725421868902996156008876825168646852504392362654360606531865037161405384599284135031102852418834348249269354512028996901988182404545071641819968376143216540255105159184260356042660473015777704513385797097109522615100671693333490649924582752750728177651341691907369725500380162289407085473337096125186479152867517839208568157765147842400700071149255681331762081502162
    (route (start true true false) 8 9509600) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block120 : verify true true false 7 2704381794157169305494226277064746558321524990914668356242846056612603729786696860456518306344533140749345845073282898615433296747506676943822912804244736934135580496529915297620060241874012570343821399826895712424619843871087182842733728132849236290603549046921704934505715660187450608254620360489536923769806565714649101419262049268200651610241799149331695710797924217236817339410315392589327257926888211820854173434684629254075457461278190039288396195593441222226193680515553448021769503996885080374334251760690420330841083497197208757379040779909630823238177629467640535599590504911306987722281863393532616255189443738431548057306838236694784616702770492622924430541617968273036856593914817432630738518000234384659653753948985069288759355894945100191439335010103267727215321188385490212854986742428908762840343027846289364715869762591005669413105280298407325582799977106793193103799761289554891274
    (route (start true true false) 8 9509601) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block121 : verify true true false 6 529608216683640207190892499761008949747411094861201296073399589542170168412837511921969324325189360522903467622784936575761770137160835822096260312338341572215350340879574559791103802290469893539972077418288395957641198799359580759156745328373154683594346467294318175398182951563112100647091085965696788814391285040751776106423751709950588980228129379655042171752928442224122299030466887529939286335872992993928761629999177110396011180336128939378638105281257520292836031561711585707190156317302929704784266263979783392621015732038395900994714391489109649000299860348115412476836681415442348709332879882667106794911528144736216209495722788164834110921105080427554899918646922897890309887492445972042853336498530434559312774553545154158895067699261099058000876021239165323109519134964439971042148697824454907585404580020187870300601858345914567637206417672698343790769282542391947078825366060917349888285109375580631538254261030853733480116148072532133111106157618035555289560004980389232769898075520869211603557998085954603322070031311133290758510728059569
    (route (start true true false) 7 1188701) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block122 : verify true true false 10 25672951852395613245421129283028467791508054884345295151581611512514238850654897438290294877663686591509677905892095204220124096665029921238463210512702278722161573809060738543293876099923800970410784963574750167135020185642619925794055019325478346190024818686739516930247777924065415803833226809648228320057671886784734750388851051111620144227265092441331962537969443284899659121104447815469494236341241399028420391288006212197103811435351570617337009332018252899339641763991563676289507153720050946103156910045846139921285701370530827815341171159479190477606119033085961726400576537816846653490664124464895934128701407974321749326221343753700607336275935579754595069285140065233098560755260085758519640915941332023759788212076175689121170482309368680432074400813105472601574424677070026100031308076656296158517562705185981320491047460461764298055925492330061831269186823184235028485971897817297406830268175349065485693396893242420717131136628443736840256720132304912165206564518052354509508684735417517861313014839443607288014587715605008310353746095205159397864010105672401711156825728719083221626508197150638803288738966432001803962985682145470592748152821053186070939354283333374051147923121755701610009708660101670460135936787401657146928710745109083237406208136112482968748409684145438509870143915440434732980346494804964195704936176854316115055794784167481112494485099
    (route (start true true false) 4 2328) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block123 : verify true true false 7 3430965412672382554557101901463461042484478908680456307249834517964163058167859188049873739639302926992340325601863384000759582239763371492593027831495626614179622112063071640051755229081362085467568873129174840522827143574517763909287177539863847662516775492396873416507427646943863900888732255266243598999522999777958645321920833106701507965651076011842080737251304557589234880450598591397150462692544443692594581509076459990018662446058551933152143880791934575594548954047527409089925656449838721993130774256781208890137793256266618637098937618906505886769778962000896291422612815628352572642911298052070341128799940306825918091076706131849219827884408245815953821442753687404663178774202186417626781439708529253774584214935946478714070174754168592447691972564610448243970044924542834983690549775483713659593376604895307227214669168363296215086126012177
    (route (start true true false) 10 610674708) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block124 : verify true true false 7 72688235799752266406632819555791218873217673294870796781398068480014834203853254576995485824673728321198447126690975940829909603622660768338102041026108926329296516110934832506491666252203218260239493717836183704534107956579849597138543492803212286539918454503255406995253363320388662221175741762512959662399118357294016956757263334941310442657624976366334571621489950222581833554762754188625124425597919155703963225260448320171682399026660075345774115307504927129317485930434561668460226834745346669704827095868722267163497158144312799365636413390413052187302499898601285518011278476272149836530296032952644007030036969983663100467139003367229885847733211096348234408617969808369319638572359898564301747672482188591902248876013819874767819802277367896029546176058862738889984010154203009980140365726970417763992893636456484533600009024166185051307787835904646241025044607159829069763391919097
    (route (start true true false) 10 610674709) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block125 : verify true true false 4 353562357510470026557305725845337390562633430503019874776760013548967308127061518060515628228285594421867063252182813619481621457041804903404302288539825186703602528384029987134163488277367847418856889991554466803
    (route (start true true false) 9 76334339) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block126 : verify true true false 8 8812912335227988376343028004569950121691290263898025470691761627834167546249272225706495236603874516201705445719353684222555877532768443441377377634519452674943493593340364516541885412127719121353335041822840325733939627164938186347854287196591689665892748697405287062251337535086528634251646361335942184283989871035681875740716848161440450832427947102443501251703084677194621616692983926103003504060404873427801658683554306316446981062494705919421374954824002634696446195772325769892718092746674872753540511530220372024653171681507951682962279433754240516187090265797813513689817377635057495697948042273785677650558245698639749855164616742134662337121641036680677373777600345407665563433281826506473370087358604941550337374462407805966343902660260638776435783748149342260559938240989951833812265804530
    (route (start true true false) 8 9541793) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block127 : verify true true false 9 829128859494990528448794934844776946865460377355588677825286049363727655271186952081313638277928209287462232165289313213629100893373093899581466000592584698649792145709385600299587377290914766791950466182663414953989940122267793251474267605006218458225205125302978130228071988435712079416394368254760815749632783350423971610843781181340847385081998112697541780211683274599511582304983505227142177754422603575502776183604340569520829928646505053588321971669072258181201568942509700983635231171919959031635629318506881346348596471053486045255858705527884307154764150567786325411314299697394651383709471637527161742600664399268567432071534023070033710691062151764795611198258429124249864561434221538607162739116380406497128424121251864424073815145868021319082393651960731490288467752054498724013637096850006964559077339071391676957634954979611160178018821808151380779258437517967911195919610688395586428074545324146000921889409671288997835910206280575279065171640483695065672563555512807234873557233282874746652265459213492053748924532396013857374385666514929501839332145052709812073479908069397729652345745014295075823972310588038654178948181903456381524091699685961121380829750369746552305794617845656771969633612008637268886837471619516215072362597297929827582237746048363950303877514801674687270316976338921257683670701168991634870857988648822353492430621018031853505961918496279067438967225676476344075421266872584680293266809374006748614234387784599487365891383095592159011640969038226489606200719655321281944034023962536581064087047041037149712630426
    (route (start true true false) 8 9541800) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block128 : verify true true false 8 3932786227330168024646973800792677686838818474384948827289487308405991121274238869911982233376187344380629857330773443605919015599390407535282551821280856545794314145955095404019942626991357793177578344314321263036005032572083864826701171661029274781454144710678197145377002973826840390424497418790100848563262418586860399818699625792346267144915802299186690618054550796200168220260995085876180384056074548657292596113233206872031111208613850179366929314631341483733396214416953422859015705345960483454961787282444789602568811549748699177046694216734741267228824428132866282270841306522742837118128323491244869899958675736224518607006320559425131115437451472112019695580053352980075613721290725817114137196850719405600398688168608943580267734990216739417047745184230399505704169334139467914281562115321164275062410580519210521693802190262032920866149677546734169480731900874273526424468200689398994970785642734143394326057794753238336670825897836404307160086809569600518747397003802266893819889215228628433533652574639570279739343329500701964121090962
    (route (start true true false) 8 9541801) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block129 : verify true true false 4 7796815326454127009209688022198186854965370929744279310528664496813484403466233081132882061880714679706867007514882745495810734466608847380794645569975786354640096067577289150899890578543695525079719839236890874535262715710288100859461590060691819822909059
    (route (start true true false) 6 149091) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block130 : verify true true false 8 17157485540805395119695718143454494687146977629255254981845275864816861769167235164527603215402568653733185946992086749199026621505196937431618395516240343991093951139671876823794386418400279230540335430831910036758562405152912234172733508912203281333545736776652505647540659755178657428863695590358221404900923594717781909055213463219580965877246561254868014575631891743918351917561926115530111402605083844478050773053338365004274105293704663265434208022824093105570106810195824712765294271839063368566880604947083268753435955784933694749002952164031169036915935128216636441997229708426879026527581207538605823931916959010228178630856721892673595205290715327879185904826263136627449872802265070430029233332351163205416810773066587182885756814729951407202327609165296329696547443317082371550717144400540892956731610942859740847048534015868968787645747094505788891574554171902718809322041374526151377837667282197638045035075885387521828140415338647708016959786125950163796303020298090415011104624219670730820291340823237190050360483701934282251734172164992500801018326218503518006472622722868809370267743095772450686554544882452089058878500498528829455007041284380115480401433923471757536566504938890811715810059073847396407805294474501251958032852815661752049209147689136459517006770665776211376559642587492681654797044645007921624531836116835012606928912378827423600848763812086872537529943959659172123229188063179390354649222848517328430140396773834611935187897927962512689098617672305644058750417253152626355870235505150932360085128928018880336039122862275662062956544217664305547061121
    (route (start true true false) 7 1192788) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block131 : verify true true false 6 391840300331463010945323905519670041042032097526389425645356052268553826833235659061312826048468027118449343820304565147311468281203187946619146459061074151718150091059760661036780742745555138264739817648687612630317642930367527783259469948968216025074454727393715391263364833634747592816298455955488252039110722225911665754157751033283894586794962979440892940488005020578832626139501278365521350987510647816105487448665363948061745587356077959501994482371839950148522379647944295458885847450969551740890516427702749190584704156414875980971752278233060278553719143328043617051697655927305776053494736871623401203982561813847127389359806434928486559762757557863524360925028873200068184816695799293436200770827087331986029532540116764672910095211060900727241786519053321787032344513554518622171936433094392715579414254566707730453433
    (route (start true true false) 7 1192789) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block132 : verify true true false 4 37213686439570696933785917753231619274080932049055091982017384209532313533359586832446892990176537762422152384175755240887964865261999601048219176806899227185781986712064280327435697236180928459174264661658916221763976084701008254423187229190393168611780451720388441397700913661019907
    (route (start true true false) 6 149099) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block133 : verify true true false 7 36409543836382889098901453360555163672271402874145398005553179531355918301770036246570564923302268778544100282382729388126333329341038582937070110002650806447386669349768879709106909330135659085434683916192582235411799146865157953471581760044668689091870612460198245876496595297583416368767628695213821467919810629960965952768055141419672871959263797686875400234291250430690001987571848026416150254347072398052339314238914892203
    (route (start true true false) 4 2384) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block134 : verify true true false 7 2185030768803246869758418526454623091382920197873834132586626830778578861892401097675613778219004906834491921599318208295992285508458982485967216759963808364423565670694022473557949944127430557371608546215891747635228092734330382882119330106668535265558394229001295637939134937089453250894464926124939452508018518810904239707008755400582655656945265520301651936968442193559488997208632141027950910502066244499888533468954561971879535447922664152042657328802926612179786232130794170753237372619585515642958568155990234229685033937870488687885249732307542972701788975679220923137575685192206269919012907870167192936466169446470312637774160269781516150129860562261947072409876288731347760209631709181270110764028260130766505656943750665212650135507897428888769644444425190789367385258445024105124048660121994658495136624456076124174027654926616970043800003942648691760106279940318126673239449535892128520685212749702837132215446632656769015195356512106676229654377481660362361136006411471431776245935978833305035033113932542834018310640937135821623459440466893210130943664838639463537403012197403949316536981890831330109892171
    (route (start true true false) 6 152674) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block135 : verify true true false 7 24978327521117137483951687118319596024898611509649562939906312031077928501087032593307448042827965095285807528105434134909487168629899485502462602143981204556573743263602225615029992199028287959846026350452089685564903457410111994206652677099483916322905072808721484958461869891706157615334961395288480705847959277805491333570981661942482574283857196270343494217667327929959781606579323650088772333167231515163591182764864149908628950440506926703460446919801493491211100363892253185850902254896478606718714706107047888330865719666939519134254462294999393978551082162256540595973126771454152054120375862833834229487124884431931834195126989931981153653928106048471432634114889520425910397556570251427696750003628977458887497139002004327513291473042937346511305179825309423044681865788949169808868386550090016370464270899898785254710929403942016977135242435570654691954668237646919490756275179084584517418937662242973854043745785562989579999322144313552926085823415948962507904700584965917811834332444129893767729330246432296544996868801740500471771741608907272993899828680185035844695634836895790800900637769231373839691052891908310227556242744769542380029131857571475865678850823868800814475861749514888716843838808371237730849021500696094914251659619867105881223639992322198954594971547166831328445880463803805584884653949924502653179245897477952803853864970670108136341966191749885673827053975344498469291453712202963784709871460335548233553640298271879798987912875635280671800628364177985055497104759963445654100319531623724397973593303561142229860428227
    (route (start true true false) 6 152675) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block136 : verify true true false 8 1957075589171931094334218485711214485304835324865598972114529649285410374508939760306137945489251632023045763648729591360480817541683712351796244869534072766217847204112589684225111853024919487087601200111865913431728509820680406169040117854293252597268212528427128690248165922933543163627658339697608884886822290191642988352361953469143303680988954510665764927851624617109372070620119800264280505885244034871013722753344127930226351768404909913544585896038520450259196715045032015547755136837279390009199111296030508231625715812969048910884463940949818294154521064013476857322376240978085693273250921584792141514745590711930064032915532592879154282098931754886015880266694822319845249784281630687467017074967354031186738645010131220510504994658836750220530181243061482987074391264290021621673449163529253932450427064477984177109772933361518031852796141344809195343342089454437254252616914336894341166937462582108542579070081286473722
    (route (start true true false) 5 19085) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block137 : verify true true false 7 1809822271955246363302228527309000164378725878997506850341531157624642293980790185554179409456504001819652509754772678197509426957732668138111844451985874184249352997703554434809159302702263462238631168719644478087645207931973431120599065241828895728180900377382696322567277962843795557832684149101241459703415726421875400407839108265070082159883698821744060734204877803195494023461197335339998397986363960830121064636547273498759904725168972935338750727538715015611327752528115986425885232882261546454488068002115
    (route (start true true false) 4 2392) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block138 : verify true true false 8 2787598270556857112933648316827563329904468702988118934212953821776235978630747348199845399741826623874853743084870670932889820611663253983533547722447143374378043382290066783936691155605205359344882604905244738554959388884477455642156601258787493130532674026489507558519694246807182598791181588657274363783657123893513397535533564608513069813697592723930611414277960724973193728206856066157193691317258465406072164153537823304481757980985803226011467208293870193103213677863488537946850238402202497864990167296851494085695671118272798860717924969273871883619089105764274698556832929127163958642601723847620053922820430290973859650437326686981547547713945355373938258768669600623140618576616326634477860185043376820033145612112324215086750546523192928671813679235535601664364858815731979411773740569728926031263504531756044485600909957647073374801114696997186816998249139456997747478680726197310907307401457572510477025429699294483671150516061996809774882860519274575793421511142523702284157786750895516528686823195227881231707589317855079915122514334154433582621458228867116252155198629044577479592841021807299452055783523412431022523552070629910301051115133189492001743022071861529604248245829138516415794874370736472848491944853410764008553036291694161473347643453938
    (route (start true true false) 5 19148) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block139 : verify true true false 7 163748041299847388956743559616233510359991131914150492650521697604150111765148566399235759447262559063753751742094862470351282945862686354406185284494754333002223151530254884084596050246892586202279248659355246422180909049884071905621787515694849288849431755643922752488734526554713824940617753031396735077098874253180576118073127855668167354501772815143172919261596325932186517210323756551928591672728876186278527397803882910955468011580323713703534030843947677777085374541078414372995270209452004038214925080784101092722803421638898727700467621571153050672224011131177792678633874273399225528544212812028054599193797470468979340039304535002046488592539878217286207666030959190152241071143181024542683206524884430525503735471127160695198064594817549279475421722760756651959324427165689899448981016311052018755781067867856859401663714610544088027066330276592958949958492539662422959446368669962328121679578333547944574597671154199241570
    (route (start true true false) 5 19149) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block140 : verify true true false 10 60562108769170695205442986255907956806175369115478744609089766147249521952996928486249923033398361521454261545981362734950067281703726804826873492065799216149070518627394504266666884271146883584831461694017814609458516167011885883122691603591470472216689028587442438550177985292040841295925743651781681316179543795696394667384906594135190749445963658845925722653772131236147069081936031005155746866707582928013335427506308049384656834394437205395975880562884458082688314647408431375032396190824316494783522406355093994436174966287933130423543766768217988237303110843620559474510191394117464161397548564621388140947782933816284239970417790115711484269520753522755839448339322674112204308738049225946129140622683149729206909216443745407172828538667688402208138488346588899714992688165212919198941456580589123319983748104981105629768368341431010239226836501258041285185579576391661680742705290505632772221053621759488444336856434614776007199051823570836284450065726701831114015038349288538586417056285141041934769794943298770790441058268609415714883328550483564642246348832048289794374394199822940394134689487153083717380831687116230947427649211192362053223832138595310718061073091383327767334178
    (route (start true true false) 1 5) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma reg30 : sector true true false := by
  apply join 3
  · apply join 3
    · apply join 2
      · apply join 1
        · apply join 3
          · apply join 1
            · exact verify_spec block19
            · apply join 2
              · exact verify_spec block20
              · exact verify_spec block21
          · exact verify_spec block22
        · apply join 3
          · apply join 2
            · apply join 3
              · apply join 1
                · apply join 2
                  · exact verify_spec block23
                  · exact verify_spec block24
                · exact verify_spec block25
              · exact verify_spec block26
            · apply join 3
              · apply join 1
                · apply join 2
                  · apply join 3
                    · apply join 1
                      · apply join 3
                        · apply join 2
                          · exact verify_spec block27
                          · apply join 1
                            · exact verify_spec block28
                            · apply join 3
                              · apply join 2
                                · exact verify_spec block29
                                · apply join 1
                                  · exact verify_spec block30
                                  · exact verify_spec block31
                              · exact verify_spec block32
                        · exact verify_spec block33
                      · apply join 3
                        · apply join 2
                          · exact verify_spec block34
                          · apply join 1
                            · apply join 3
                              · exact verify_spec block35
                              · exact verify_spec block36
                            · exact verify_spec block37
                        · exact verify_spec block38
                    · apply join 1
                      · exact verify_spec block39
                      · exact verify_spec block40
                  · apply join 3
                    · apply join 1
                      · apply join 3
                        · apply join 2
                          · apply join 1
                            · exact verify_spec block41
                            · apply join 3
                              · apply join 2
                                · apply join 1
                                  · exact verify_spec block42
                                  · apply join 3
                                    · apply join 2
                                      · apply join 1
                                        · apply join 3
                                          · apply join 2
                                            · exact verify_spec block43
                                            · apply join 1
                                              · exact verify_spec block44
                                              · exact verify_spec block45
                                          · exact verify_spec block46
                                        · apply join 3
                                          · apply join 2
                                            · exact verify_spec block47
                                            · apply join 1
                                              · apply join 3
                                                · exact verify_spec block48
                                                · exact verify_spec block49
                                              · exact verify_spec block50
                                          · apply join 2
                                            · exact verify_spec block51
                                            · apply join 1
                                              · exact verify_spec block52
                                              · exact verify_spec block53
                                      · apply join 1
                                        · apply join 3
                                          · apply join 2
                                            · exact verify_spec block54
                                            · exact verify_spec block55
                                          · exact verify_spec block56
                                        · apply join 3
                                          · apply join 2
                                            · apply join 1
                                              · apply join 3
                                                · exact verify_spec block57
                                                · exact verify_spec block58
                                              · exact verify_spec block59
                                            · exact verify_spec block60
                                          · apply join 2
                                            · apply join 1
                                              · apply join 3
                                                · exact verify_spec block61
                                                · exact verify_spec block62
                                              · exact verify_spec block63
                                            · exact verify_spec block64
                                    · apply join 2
                                      · apply join 1
                                        · exact verify_spec block65
                                        · apply join 3
                                          · exact verify_spec block66
                                          · exact verify_spec block67
                                      · apply join 1
                                        · exact verify_spec block68
                                        · apply join 3
                                          · apply join 2
                                            · apply join 1
                                              · exact verify_spec block69
                                              · exact verify_spec block70
                                            · exact verify_spec block71
                                          · exact verify_spec block72
                                · apply join 1
                                  · exact verify_spec block73
                                  · apply join 3
                                    · exact verify_spec block74
                                    · exact verify_spec block75
                              · apply join 2
                                · apply join 1
                                  · exact verify_spec block76
                                  · apply join 3
                                    · apply join 2
                                      · exact verify_spec block77
                                      · apply join 1
                                        · exact verify_spec block78
                                        · exact verify_spec block79
                                    · exact verify_spec block80
                                · apply join 1
                                  · exact verify_spec block81
                                  · exact verify_spec block82
                          · exact verify_spec block83
                        · apply join 2
                          · apply join 1
                            · exact verify_spec block84
                            · apply join 2
                              · exact verify_spec block85
                              · exact verify_spec block86
                          · exact verify_spec block87
                      · apply join 3
                        · apply join 2
                          · apply join 1
                            · apply join 3
                              · apply join 2
                                · apply join 1
                                  · apply join 3
                                    · exact verify_spec block88
                                    · exact verify_spec block89
                                  · exact verify_spec block90
                                · exact verify_spec block91
                              · apply join 2
                                · apply join 1
                                  · apply join 3
                                    · exact verify_spec block92
                                    · exact verify_spec block93
                                  · exact verify_spec block94
                                · exact verify_spec block95
                            · exact verify_spec block96
                          · exact verify_spec block97
                        · apply join 2
                          · apply join 1
                            · apply join 2
                              · apply join 3
                                · exact verify_spec block98
                                · exact verify_spec block99
                              · exact verify_spec block100
                            · exact verify_spec block101
                          · exact verify_spec block102
                    · apply join 1
                      · apply join 2
                        · exact verify_spec block103
                        · exact verify_spec block104
                      · apply join 2
                        · apply join 3
                          · exact verify_spec block105
                          · exact verify_spec block106
                        · exact verify_spec block107
                · apply join 2
                  · exact verify_spec block108
                  · apply join 3
                    · exact verify_spec block109
                    · exact verify_spec block110
              · apply join 1
                · apply join 2
                  · exact verify_spec block111
                  · apply join 3
                    · apply join 1
                      · exact verify_spec block112
                      · exact verify_spec block113
                    · exact verify_spec block114
                · apply join 2
                  · exact verify_spec block115
                  · exact verify_spec block116
          · apply join 2
            · apply join 3
              · exact verify_spec block117
              · exact verify_spec block118
            · apply join 3
              · apply join 1
                · exact verify_spec block119
                · exact verify_spec block120
              · exact verify_spec block121
      · apply join 1
        · exact verify_spec block122
        · apply join 3
          · apply join 2
            · apply join 3
              · apply join 1
                · apply join 2
                  · apply join 3
                    · exact verify_spec block123
                    · exact verify_spec block124
                  · exact verify_spec block125
                · exact verify_spec block126
              · apply join 1
                · exact verify_spec block127
                · exact verify_spec block128
            · exact verify_spec block129
          · apply join 2
            · apply join 3
              · exact verify_spec block130
              · exact verify_spec block131
            · exact verify_spec block132
    · apply join 2
      · apply join 1
        · exact verify_spec block133
        · apply join 3
          · apply join 2
            · exact verify_spec block134
            · exact verify_spec block135
          · exact verify_spec block136
      · apply join 1
        · exact verify_spec block137
        · apply join 3
          · exact verify_spec block138
          · exact verify_spec block139
  · exact verify_spec block140

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block141 : verify true true true 9 65130404949848753587129142265538694512071668038128383820178587012682511478035484641708230597764184973784573703958943191459430265439467823273239440144330195993275894710411322266158832323596228959554130928638301830467213931407359985465686231215484354973460911795868651191415643504436804719997043700279433496028492740482005334239542793341171489401475081234837526453890025939490771590298261748661254282573966435640969790792932047647041049474197086184368088260856134242272799058462407939503861810682397546253854064012558241500132653973596350085916110362028656663881074556546312826190849201022266445102351288335535840132803682137797793382728907371529244014882162048327825481154895076153276696870098268555545447503002410945144715735799551452544505962923327513137540790993357950317287203865426274564511043403155442136274400888933966222012902614261395583435021705628254205194667267021104050955046344320464906616632488359112500127691782031733541014933915547047916560700475144212978870854747625235829058794943004826103985201416620502932316233897005766932748677311103429893333483986349089090828017909518500230186361702725121146735491069247548466876320666586023376593504001249569400690525939569159116863339393354792241420281803494352047703649799498226370765198172560635035
    (route (start true true true) 1 4) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 80000000 in
lemma block142 : verify true true true 3 136256605261310780416652135652903756668423244686334216176309352596099
    (route (start true true true) 1 5) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma reg31 : sector true true true := by
  apply join 3
  · exact verify_spec block141
  · exact verify_spec block142

theorem complete : ∀ i j side, sector i j side := by
  intro i j side
  cases i <;> cases j <;> cases side
  · exact reg00
  · exact reg01
  · exact reg20
  · exact reg21
  · exact reg10
  · exact reg11
  · exact reg30
  · exact reg31
end Survey

theorem sharp_value : sSup ratios = W.v/J.v ∧
    (895530951208:ℝ)/10^12 < sSup ratios ∧
    sSup ratios < (895530951210:ℝ)/10^12 := by
  rw [(sharp Survey.complete).1]
  exact ⟨rfl,enclose_value⟩

end Lobe.Dual
end

theorem OMA.solution : OMA.S_mo_441947.FullStatement :=
  Lobe.Dual.answer Lobe.Dual.Survey.complete
