import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import OAI.NumberTheory.Transcendence.MixedTate.CombinedInput
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.EulerPi

/-!
# The logarithmic sine problem, MathOverflow 147238

Source https://mathoverflow.net/questions/147238 (mathlove)
Left to Solve https://lefttosolve.com/p/mo-147238
Statement by @ymontenegro, git blob 77d4f3ac611cf67e2815291c9658eb6d415e7c06.
Formal proof by yxchen-leo with OpenAI Codex.

The closed forms appear in mathlove's post on Math Stack Exchange 533263.
See the Left to Solve discussion by @ymontenegro for the reduction to
three constants and @para1lel's proposed split in PR 256123.

We derive the moment formulas by Abel limits and apply the joint
independence theorem from openai/math 0a7d702ba75db81ba09de7600adeefcd637588c1,
Lean 4.34.1. The last theorem has exactly the type of the original statement.
-/

section
open Real MeasureTheory Filter Set Topology
open scoped Interval
noncomputable section

/-! Radial regularization of the logarithmic sine kernel.
All sums below start at 0. The term with denominator 0 is 0 by convention.
The endpoint 0 is excluded from the integration set Ioc. -/

namespace LogSine

def radius (r x : ℝ) : ℝ := ‖1 - (r : ℂ) * Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I)‖

theorem radius_sq (r x : ℝ) :
    radius r x ^ 2 = (1 - r) ^ 2 + 4 * r * sin x ^ 2 := by
  unfold radius
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
  have he : (Complex.exp (2 * (x : ℂ) * Complex.I)).re = cos (2*x) := by
    simpa using Complex.exp_ofReal_mul_I_re (2*x)
  simp [Complex.normSq_ofReal, he, cos_two_mul']
  linarith [congrArg (fun t : ℝ => r * t) (sin_sq_add_cos_sq x)]

theorem radius_bounds (r x : ℝ) (hr : 1 / 2 ≤ r) (hr' : r ≤ 1) :
    sin x ≤ radius r x ∧ radius r x ≤ 2 := by
  have h : 0 ≤ radius r x := norm_nonneg _
  constructor
  · nlinarith [radius_sq r x, sq_nonneg (1-r), sq_nonneg (sin x - radius r x),
      mul_nonneg (show 0 ≤ 4*r-1 by linarith) (sq_nonneg (sin x))]
  · unfold radius
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r)]
    linarith

theorem radius_one (x : ℝ) (hx : 0 < sin x) : radius 1 x = 2 * sin x := by
  have h : 0 ≤ radius 1 x := norm_nonneg _
  nlinarith [radius_sq 1 x]

theorem radial_series (r x : ℝ) (hr : 0 ≤ r) (h : r < 1) :
    HasSum (fun n : ℕ => r ^ n / n * cos (2 * n * x)) (-log (radius r x)) := by
  let z := (r : ℂ) * Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr, mul_one]
    exact h
  have ht := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz)
  rw [Complex.neg_re, Complex.log_re] at ht
  refine ht.congr_fun ?_
  intro n
  have he : Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) ^ n =
      Complex.exp (((2 * n * x : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring
  dsimp [z]
  rw [mul_pow, he, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

theorem sin_pos_half {x : ℝ} (hx : x ∈ Ι (0 : ℝ) (π / 2)) : 0 < sin x := by
  rw [uIoc_of_le (by positivity)] at hx
  exact sin_pos_of_pos_of_lt_pi hx.1 (lt_of_le_of_lt hx.2 (by linarith [pi_pos]))

def moment (k : ℕ) : ℝ := ∫ x in (0 : ℝ)..π / 2, x ^ k * log (sin x)
def cosineTerm (k n : ℕ) : ℝ :=
  (∫ x in (0 : ℝ)..π / 2, x ^ k * cos (2 * n * x)) / n

theorem moment_integrable (k : ℕ) :
    IntervalIntegrable (fun x => x ^ k * log (sin x)) volume 0 (π/2) :=
  intervalIntegrable_log_sin.continuousOn_mul (g := fun x => x ^ k) (by fun_prop)

theorem radial_integral (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun n => r ^ n * cosineTerm k n)
      (∫ x in (0 : ℝ)..π / 2, x ^ k * -log (radius r x)) := by
  let f := fun (n : ℕ) (x : ℝ) => x ^ k * (r ^ n / n * cos (2 * n * x))
  have hs := (hasSum_geometric_of_lt_one hr hr').summable.mul_left ((π / 2) ^ k)
  have hi : HasSum (fun n => ∫ x in (0 : ℝ)..π / 2, f n x)
      (∫ x in (0 : ℝ)..π / 2, x ^ k * -log (radius r x)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := f) (fun n _ => (π / 2) ^ k * r ^ n)
      (fun n => (show Continuous (f n) by unfold f; fun_prop).aestronglyMeasurable)
      (fun n => ae_of_all _ fun x hx => ?_) (ae_of_all _ fun _ _ => hs)
      intervalIntegrable_const (ae_of_all _ fun x _ => (radial_series r x hr hr').mul_left _)
    rw [uIoc_of_le (by positivity)] at hx
    have x0 : 0 ≤ x := hx.1.le
    have hp : r ^ n / (n : ℝ) ≤ r ^ n := by
      rcases n with _ | n
      · simp
      · apply div_le_self (by positivity)
        norm_cast
        omega
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg x0 _),
      abs_of_nonneg (by positivity : 0 ≤ r ^ n / (n : ℝ))]
    have hcos := mul_le_mul hp (abs_cos_le_one (2 * n * x))
      (abs_nonneg _) (pow_nonneg hr n)
    rw [mul_one] at hcos
    exact mul_le_mul (pow_le_pow_left₀ x0 hx.2 _) hcos (by positivity) (by positivity)
  refine hi.congr_fun fun n => ?_
  unfold f cosineTerm
  simp_rw [show ∀ x : ℝ, x ^ k * (r ^ n / n * cos (2 * n * x)) =
    r ^ n / n * (x ^ k * cos (2 * n * x)) from fun x => by ring]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem radial_limit (k : ℕ) :
    Tendsto (fun r : ℝ => ∫ x in (0 : ℝ)..π/2, x ^ k * -log (radius r x))
      (𝓝[<] 1) (𝓝 (∫ x in (0 : ℝ)..π/2, x ^ k * -(log 2 + log (sin x)))) := by
  have ev : ∀ᶠ r : ℝ in 𝓝[<] 1, 1 / 2 ≤ r ∧ r ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))] with r hr hz
    exact ⟨hz.le, le_of_lt hr⟩
  have hlog : IntervalIntegrable (fun x => log 2 + ‖log (sin x)‖) volume 0 (π/2) :=
    intervalIntegrable_const.add intervalIntegrable_log_sin.norm
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => x ^ k * (log 2 + ‖log (sin x)‖))
    (Eventually.of_forall fun r => ?_) (ev.mono fun r hr => ae_of_all _ fun x hx => ?_)
    (hlog.continuousOn_mul (by fun_prop)) (ae_of_all _ fun x hx => ?_)
  · have hc : Continuous (radius r) := by unfold radius; fun_prop
    exact ((measurable_id.pow_const k).mul (Real.measurable_log.comp hc.measurable).neg).aestronglyMeasurable
  · have hs := sin_pos_half hx
    have hb := radius_bounds r x hr.1 hr.2
    rw [uIoc_of_le (by positivity)] at hx
    rw [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le _)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx.1.le _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_le_abs (log (sin x)), Real.log_le_log hs hb.1,
        Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
    · linarith [Real.log_le_log (hs.trans_le hb.1) hb.2, abs_nonneg (log (sin x))]
  · have hs := sin_pos_half hx
    have hc : Continuous (fun r => radius r x) := by unfold radius; fun_prop
    have hz : radius 1 x ≠ 0 := by rw [radius_one x hs]; positivity
    have ht := (hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio (1:ℝ)))).log hz
    rw [radius_one x hs, Real.log_mul (by norm_num) hs.ne'] at ht
    exact tendsto_const_nhds.mul ht.neg

theorem abel (k : ℕ) {S : ℝ} (hs : HasSum (cosineTerm k) S) :
    moment k = -log 2 * ((π/2)^(k+1) / (k+1)) - S := by
  have hl : Tendsto (fun r : ℝ => ∑' n : ℕ, r ^ n * cosineTerm k n)
      (𝓝[<] 1) (𝓝 (∑' n, cosineTerm k n)) := by
    refine tendsto_tsum_of_dominated_convergence hs.summable.norm (fun n => ?_) ?_
    · simpa using ((show Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds).pow n).mul
        (tendsto_const_nhds (x := cosineTerm k n))
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hz n
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.le _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hz.le (le_of_lt hr))
  rw [hs.tsum_eq] at hl
  have he : S = ∫ x in (0 : ℝ)..π/2, x ^ k * -(log 2 + log (sin x)) := by
    apply tendsto_nhds_unique _ (radial_limit k)
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hz
    exact (radial_integral k hz.le hr).tsum_eq
  simp_rw [show ∀ x : ℝ, x ^ k * -(log 2 + log (sin x)) =
    -log 2 * x ^ k - x ^ k * log (sin x) from fun x => by ring] at he
  rw [intervalIntegral.integral_sub (by exact
    (show Continuous (fun x : ℝ => -log 2 * x ^ k) by fun_prop).intervalIntegrable _ _)
    (moment_integrable k), intervalIntegral.integral_const_mul, integral_pow] at he
  simp only [zero_pow (Nat.succ_ne_zero k), sub_zero] at he
  unfold moment
  linarith

end LogSine

end
end

section
/-! Fourier coefficients and the three exact logarithmic sine moments. -/

open Real MeasureTheory Filter Set Topology
open scoped Interval
noncomputable section

namespace LogSine

def zetaR (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ k

theorem zetaR_sum {k : ℕ} (hk : 1 < k) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ k) (zetaR k) :=
  (Real.summable_one_div_nat_pow.mpr hk).hasSum

theorem alternating_sum {k : ℕ} (hk : 1 < k) :
    HasSum (fun n : ℕ => (-1 : ℝ)^n / n ^ k) ((2 / (2 : ℝ)^k - 1) * zetaR k) := by
  let f := fun n : ℕ => 1 / (n : ℝ)^k
  let a := (1 / (2:ℝ)^k) * zetaR k
  let b := ∑' n : ℕ, f (2*n+1)
  have he : HasSum (fun n : ℕ => f (2*n)) a := by
    refine ((zetaR_sum hk).mul_left (1 / (2:ℝ)^k)).congr_fun ?_
    intro n
    simp [f, mul_pow, div_eq_mul_inv, mul_comm]
  have ho : HasSum (fun n : ℕ => f (2*n+1)) b :=
    ((zetaR_sum hk).summable.comp_injective
      (show Function.Injective (fun n : ℕ => 2*n+1) by intro u v huv; dsimp at huv; omega)).hasSum
  have eq : a + b = zetaR k := (HasSum.even_add_odd (f := f) he ho).unique (zetaR_sum hk)
  have h : (2 / (2 : ℝ)^k - 1) * zetaR k = a + -b := by
    have e : b = zetaR k - a := by linarith
    rw [e]
    unfold a
    ring
  rw [h]
  refine HasSum.even_add_odd (he.congr_fun ?_) (ho.neg.congr_fun ?_)
  · intro n
    simp [f, pow_mul]
  · intro n
    simp [f, pow_succ, pow_mul, neg_div]

def cm (k n : ℕ) : ℝ := ∫ x in (0 : ℝ)..π/2, x ^ k * cos (2 * n * x)
def sm (k n : ℕ) : ℝ := ∫ x in (0 : ℝ)..π/2, x ^ k * sin (2 * n * x)

theorem cos_by_parts (k n : ℕ) :
    cm k n * (2*n) = -(k : ℝ) * sm (k-1) n := by
  let w : ℝ := 2 * n
  have hu : ∀ x ∈ [[(0 : ℝ), π/2]],
      HasDerivAt (fun t : ℝ => t^k) ((k : ℝ) * x^(k-1)) x :=
    fun x _ => hasDerivAt_pow k x
  have hv : ∀ x ∈ [[(0 : ℝ), π/2]],
      HasDerivAt (fun t : ℝ => sin (w*t)) (cos (w*x) * w) x := by
    intro x _
    simpa using ((hasDerivAt_id' x).const_mul w).sin
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (by exact (show Continuous (fun x : ℝ => (k : ℝ) * x^(k-1)) by fun_prop).intervalIntegrable _ _)
    (by exact (show Continuous (fun x : ℝ => cos (w*x) * w) by fun_prop).intervalIntegrable _ _)
  simp only [show w * (π/2) = (n:ℝ) * π by unfold w; ring, sin_nat_mul_pi,
    mul_zero, sin_zero, sub_zero, zero_sub, ← mul_assoc] at he
  rw [intervalIntegral.integral_mul_const] at he
  simp_rw [show ∀ x : ℝ, k * x^(k-1) * sin (w*x) = k * (x^(k-1)*sin (w*x))
    from fun x => by ring] at he
  rw [intervalIntegral.integral_const_mul, ← neg_mul] at he
  exact he

theorem sin_by_parts (k n : ℕ) :
    sm k n * (2*n) = (0:ℝ)^k - (π/2)^k * (-1)^n + k * cm (k-1) n := by
  let w : ℝ := 2 * n
  have hu : ∀ x ∈ [[(0 : ℝ), π/2]],
      HasDerivAt (fun t : ℝ => t^k) ((k : ℝ) * x^(k-1)) x :=
    fun x _ => hasDerivAt_pow k x
  have hv : ∀ x ∈ [[(0 : ℝ), π/2]],
      HasDerivAt (fun t : ℝ => -cos (w*t)) (sin (w*x) * w) x := by
    intro x _
    simpa [Pi.neg_def] using ((hasDerivAt_id' x).const_mul w).cos.neg
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (by exact (show Continuous (fun x : ℝ => (k : ℝ) * x^(k-1)) by fun_prop).intervalIntegrable _ _)
    (by exact (show Continuous (fun x : ℝ => sin (w*x) * w) by fun_prop).intervalIntegrable _ _)
  simp only [show w * (π/2) = (n:ℝ) * π by unfold w; ring, cos_nat_mul_pi,
    mul_zero, cos_zero, mul_neg, mul_one, ← mul_assoc] at he
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg] at he
  simp_rw [show ∀ x : ℝ, k * x^(k-1) * cos (w*x) = k * (x^(k-1)*cos (w*x))
    from fun x => by ring] at he
  rw [intervalIntegral.integral_const_mul] at he
  change sm k n * w = _ - _ - -((k : ℝ) * cm (k-1) n) at he
  change sm k n * w = _
  rw [he]
  ring

theorem cm_zero {n : ℕ} (hn : n ≠ 0) : cm 0 n = 0 := by
  have h := cos_by_parts 0 n
  have hp : (2 * n : ℝ) ≠ 0 := by positivity
  apply (mul_eq_zero.mp _).resolve_right hp
  simpa using h

theorem cm_one {n : ℕ} (hn : n ≠ 0) :
    cm 1 n = ((-1)^n - 1) / (2*n:ℝ)^2 := by
  have c := cos_by_parts 1 n
  have s := sin_by_parts 0 n
  norm_num at c s
  rw [eq_div_iff (by positivity), sq, ← mul_assoc, c, neg_mul, s]
  ring

theorem cm_step (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    cm (k+2) n = ((k : ℝ)+2) * ((π/2)^(k+1) * (-1)^n - ((k : ℝ)+1)*cm k n) /
      (2*n:ℝ)^2 := by
  have c := cos_by_parts (k+2) n
  have s := sin_by_parts (k+1) n
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    zero_pow (Nat.succ_ne_zero k)] at c s
  rw [eq_div_iff (by positivity), sq, ← mul_assoc, c, mul_assoc]
  rw [show k+2-1 = k+1 by omega, s]
  ring

theorem term2 (n : ℕ) :
    cosineTerm 2 n = π/4 * ((-1 : ℝ)^n / n^3) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cosineTerm]
  change cm (0+2) n / n = _
  rw [cm_step 0 hn, cm_zero hn]
  push_cast
  field_simp
  ring

theorem term3 (n : ℕ) :
    cosineTerm 3 n = (3*π^2/16) * ((-1 : ℝ)^n / n^3) -
      (3/8) * (((-1 : ℝ)^n / n^5) - 1/(n:ℝ)^5) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cosineTerm]
  change cm (1+2) n / n = _
  rw [cm_step 1 hn, cm_one hn]
  push_cast
  field_simp
  ring

theorem term4 (n : ℕ) :
    cosineTerm 4 n = (π^3/8) * ((-1 : ℝ)^n / n^3) -
      (3*π/4) * ((-1 : ℝ)^n / n^5) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cosineTerm]
  change cm (2+2) n / n = _
  rw [cm_step 2 hn, cm_step 0 hn, cm_zero hn]
  push_cast
  field_simp
  ring

theorem moment_two : moment 2 = -π^3 / 24 * log 2 + 3*π/16 * zetaR 3 := by
  have h := (alternating_sum (k := 3) (by decide)).mul_left (π/4)
  rw [abel 2 (h.congr_fun (term2))]
  push_cast
  ring

theorem moment_three : moment 3 =
    -π^4 / 64 * log 2 + 9*π^2/64 * zetaR 3 - 93/128 * zetaR 5 := by
  have h := ((alternating_sum (k := 3) (by decide)).mul_left (3*π^2/16)).sub
    (((alternating_sum (k := 5) (by decide)).sub
      (zetaR_sum (k := 5) (by decide))).mul_left (3/8))
  rw [abel 3 (h.congr_fun (term3))]
  push_cast
  ring

theorem moment_four : moment 4 =
    -π^5 / 160 * log 2 + 3*π^3/32 * zetaR 3 - 45*π/64 * zetaR 5 := by
  have h := ((alternating_sum (k := 3) (by decide)).mul_left (π^3/8)).sub
    ((alternating_sum (k := 5) (by decide)).mul_left (3*π/4))
  rw [abel 4 (h.congr_fun (term4))]
  push_cast
  ring

end LogSine

end
end

section
/-!
# A polynomial change of variables for the three log-sine integrals

This file uses only Mathlib. The joint transcendence input is an explicit
argument, discharged separately in MO147238.lean.
-/

open Real MeasureTheory MvPolynomial
noncomputable section
namespace LogSine

abbrev K : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

-- These two reductions are automatic in Lean 4.34.
@[local simp] private lemma coord_two {α : Type*} (a b c d : α) :
    ![a,b,c,d] (2 : Fin 4) = c := rfl
@[local simp] private lemma coord_three {α : Type*} (a b c d : α) :
    ![a,b,c,d] (3 : Fin 4) = d := rfl

theorem zetaR_complex {k : ℕ} (hk : 1 < k) : (zetaR k : ℂ) = riemannZeta k := by
  rw [zeta_nat_eq_tsum_of_gt_one hk, zetaR, Complex.ofReal_tsum]
  simp

def periods : Fin 4 → ℂ :=
  ![(π : ℂ), (Real.log 2 : ℝ), (zetaR 3 : ℝ), (zetaR 5 : ℝ)]

def integrals : Fin 4 → ℂ :=
  ![(π : ℂ), (moment 4 : ℝ), (π : ℂ) * moment 3, (π : ℂ)^2 * moment 2]

/-- The moment evaluation matrix with the common powers of π restored. -/
def subst : Fin 4 → MvPolynomial (Fin 4) K :=
  ![X 0,
    C (-1/160 : K) * X 0^5 * X 1 + C (3/32 : K) * X 0^3 * X 2 - C (45/64 : K) * X 0 * X 3,
    C (-1/64 : K) * X 0^5 * X 1 + C (9/64 : K) * X 0^3 * X 2 - C (93/128 : K) * X 0 * X 3,
    C (-1/24 : K) * X 0^5 * X 1 + C (3/16 : K) * X 0^3 * X 2]

theorem subst_periods : (fun i => aeval periods (subst i)) = integrals := by
  funext i
  fin_cases i <;>
    norm_num [subst, periods, integrals, moment_four, moment_three, moment_two,
      ← IntermediateField.algebraMap_apply, _root_.map_ofNat] <;> ring

/-- A rational right inverse on the open set where coordinate zero is nonzero. -/
def preimage (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![v 0, (-1860*v 1 + 1800*v 2 - 420*v 3) / v 0 ^ 5,
    (-(1240/3)*v 1 + 400*v 2 - 88*v 3) / v 0 ^ 3,
    (-40*v 1 + (112/3)*v 2 - 8*v 3) / v 0]

set_option maxHeartbeats 600000 in
theorem subst_preimage (v : Fin 4 → ℂ) (hv : v 0 ≠ 0) :
    (fun i => aeval (preimage v) (subst i)) = v := by
  funext i
  fin_cases i
  all_goals first | change _ = v 0 | change _ = v 1 | change _ = v 2 | change _ = v 3
  all_goals
    norm_num [subst, preimage, ← IntermediateField.algebraMap_apply, _root_.map_ofNat] <;>
      field_simp <;> ring

theorem integrals_independent_of (h : AlgebraicIndependent K periods) :
    AlgebraicIndependent K integrals := by
  rw [← subst_periods]
  apply h.aeval_of_algebraicIndependent
  apply AlgebraicIndependent.of_aeval (x := preimage periods)
  rw [subst_preimage periods (h.ne_zero 0)]
  exact h

theorem coefficients_zero_of (h : AlgebraicIndependent K integrals)
    (a b c : K)
    (e : (a : ℂ) * moment 4 + (b : ℂ) * ((π : ℂ) * moment 3) +
        (c : ℂ) * ((π : ℂ)^2 * moment 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hz := (Fintype.linearIndependent_iff.mp h.linearIndependent) ![0,a,b,c] (by
    simpa [Fin.sum_univ_four, integrals, Algebra.smul_def] using e)
  exact ⟨hz 1, hz 2, hz 3⟩

theorem weighted_integral (a b c : ℝ) :
    (∫ x in (0 : ℝ)..(π / 2),
        (a * x ^ 4 + b * π * x ^ 3 + c * π ^ 2 * x ^ 2) * log (sin x)) =
      a * moment 4 + b * π * moment 3 + c * π ^ 2 * moment 2 := by
  have hi := (moment_integrable 4).const_mul a
  have hj := (moment_integrable 3).const_mul (b*π)
  have hk := (moment_integrable 2).const_mul (c*π^2)
  simp_rw [add_mul, mul_assoc a, mul_assoc (b * π), mul_assoc (c * π ^ 2)]
  rw [intervalIntegral.integral_add (hi.add hj) hk, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rfl

theorem mo147238_of (h : AlgebraicIndependent K periods) : ∀ a b c : ℤ,
    (∫ x in (0 : ℝ)..(π / 2),
        ((a : ℝ) * x ^ 4 + (b : ℝ) * π * x ^ 3 + (c : ℝ) * π ^ 2 * x ^ 2) * log (sin x)) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c he
  rw [weighted_integral] at he
  have hi := integrals_independent_of h
  have h0 := coefficients_zero_of hi a b c (by
    have he' := congrArg (fun x : ℝ => (x : ℂ)) he
    simpa [← IntermediateField.algebraMap_apply, mul_assoc] using he')
  exact_mod_cast h0

end LogSine

end
end

section
/-!
# The two subquestions and the zeta quotient

The propositions in the first and third results follow the split proposed
by @para1lel in lefttosolve2/open-math-agents#256123. No reduction lemma
is imported. Analytic and algebraic parts are proved separately.
-/

open Real MeasureTheory MvPolynomial
noncomputable section
namespace LogSine

theorem zeta_three : riemannZeta 3 = (zetaR 3 : ℂ) := by
  simpa using (zetaR_complex (k := 3) (by decide)).symm

theorem zeta_five : riemannZeta 5 = (zetaR 5 : ℂ) := by
  simpa using (zetaR_complex (k := 5) (by decide)).symm

theorem zeta_two : riemannZeta 2 = (π : ℂ)^2 / 6 := by
  have h : zetaR 2 = π^2 / 6 := (zetaR_sum (k := 2) (by decide)).unique hasSum_zeta_two
  simpa [h] using (zetaR_complex (k := 2) (by decide)).symm

/-- The analytic part, without any transcendence hypothesis. -/
theorem formulas :
    let z₃ := (riemannZeta (3 : ℂ)).re / π ^ 2
    let z₅ := (riemannZeta (5 : ℂ)).re / π ^ 4
    (∫ x in (0 : ℝ)..(π / 2), x ^ 2 * log (sin x)) =
      π ^ 3 * (-log 2 / 24 + 3 / 16 * z₃) ∧
    (∫ x in (0 : ℝ)..(π / 2), x ^ 3 * log (sin x)) =
      π ^ 4 * (-log 2 / 64 + 9 / 64 * z₃ - 93 / 128 * z₅) ∧
    (∫ x in (0 : ℝ)..(π / 2), x ^ 4 * log (sin x)) =
      π ^ 5 * (-log 2 / 160 + 3 / 32 * z₃ - 45 / 64 * z₅) := by
  have moment_eq (k : ℕ) : (∫ x in (0 : ℝ)..π/2, x^k * log (sin x)) = moment k := rfl
  simp only [zeta_three, zeta_five, Complex.ofReal_re, moment_eq, moment_two,
    moment_three, moment_four]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- The exact integer relation tested in the second subquestion. -/
theorem no_relation_of (h : AlgebraicIndependent K periods) :
    let z₃ := (riemannZeta (3 : ℂ)).re / π ^ 2
    let z₅ := (riemannZeta (5 : ℂ)).re / π ^ 4
    ∀ u v w : ℤ, (u : ℝ) * log 2 + (v : ℝ) * z₃ + (w : ℝ) * z₅ = 0 →
      u = 0 ∧ v = 0 ∧ w = 0 := by
  simp only [zeta_three, zeta_five, Complex.ofReal_re]
  intro u v w e
  let p : MvPolynomial (Fin 4) K :=
    C (u : K) * X 0 ^ 4 * X 1 + C (v : K) * X 0 ^ 2 * X 2 + C (w : K) * X 3
  have hp : p = 0 := by
    apply algebraicIndependent_iff.mp h
    have e' : (u : ℝ) * π^4 * log 2 + (v : ℝ) * π^2 * zetaR 3 +
        (w : ℝ) * zetaR 5 = 0 := by
      field_simp at e
      linear_combination e
    simp only [p, map_add, map_mul, map_pow, aeval_X, map_intCast]
    change (u : ℂ) * (π : ℂ)^4 * (Real.log 2 : ℝ) +
      (v : ℂ) * (π : ℂ)^2 * (zetaR 3 : ℝ) + (w : ℂ) * (zetaR 5 : ℝ) = 0
    exact_mod_cast e'
  have hu := congrArg (eval (![1,1,0,0] : Fin 4 → K)) hp
  have hv := congrArg (eval (![1,0,1,0] : Fin 4 → K)) hp
  have hw := congrArg (eval (![1,0,0,1] : Fin 4 → K)) hp
  simp [p, Matrix.cons_val_two, Matrix.cons_val_three] at hu hv hw
  exact ⟨hu, hv, hw⟩

/-- In fact the quotient in the motivation is transcendental. -/
theorem quotient_of (h : AlgebraicIndependent K periods) :
    Transcendental ℚ (riemannZeta 5 / (riemannZeta 2 * riemannZeta 3)) := by
  rw [zeta_two, zeta_three, zeta_five]
  let t := (zetaR 5 : ℂ) / (((π : ℂ)^2 / 6) * (zetaR 3 : ℂ))
  change Transcendental ℚ t
  intro ht
  let a : K := ⟨t, mem_algebraicClosure_iff.mpr ht⟩
  let p : MvPolynomial (Fin 4) K := 6 * X 3 - C a * X 0 ^ 2 * X 2
  have hp : p = 0 := by
    apply algebraicIndependent_iff.mp h
    have hz : (zetaR 3 : ℂ) ≠ 0 := h.ne_zero 2
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    simp only [p, map_sub, map_mul, map_pow, _root_.map_ofNat, aeval_X, aeval_C]
    change 6 * (zetaR 5 : ℂ) - t * (π : ℂ)^2 * (zetaR 3 : ℂ) = 0
    unfold t
    field_simp
    ring
  have he := congrArg (eval (![0,0,0,1] : Fin 4 → K)) hp
  norm_num [p, Matrix.cons_val_two, Matrix.cons_val_three] at he

end LogSine

end
end

section
/-!
# Restriction of the joint input to the four periods
The definition of jointValues is definitionally the upstream baseValues.
The comparison with that definition is checked in MO147238.lean.
-/

open Real
noncomputable section
namespace LogSine

def jointValues : ((Unit ⊕ Nat.Primes) ⊕ ℕ) → ℂ :=
  Sum.elim (Sum.elim (fun _ => Real.pi) (fun p => Real.log (p : ℕ)))
    (fun n => riemannZeta (2 * n + 3))

def indices : Fin 4 → ((Unit ⊕ Nat.Primes) ⊕ ℕ) :=
  ![Sum.inl (Sum.inl ()), Sum.inl (Sum.inr ⟨2, Nat.prime_two⟩),
    Sum.inr 0, Sum.inr 1]

theorem indices_injective : Function.Injective indices := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | cases e

theorem joint_restriction : jointValues ∘ indices = periods := by
  funext i
  fin_cases i
  · rfl
  · change (log (↑(2 : ℕ) : ℝ) : ℂ) = (log 2 : ℝ)
    norm_num
  · change riemannZeta (2 * (↑(0 : ℕ) : ℂ) + 3) = (zetaR 3 : ℂ)
    norm_num [zeta_three]
  · change riemannZeta (2 * (↑(1 : ℕ) : ℂ) + 3) = (zetaR 5 : ℂ)
    norm_num [zeta_five]

theorem periods_of_joint (h : AlgebraicIndependent K jointValues) :
    AlgebraicIndependent K periods :=
  joint_restriction ▸ h.comp indices indices_injective

end LogSine

end
end

section
/-!
# MathOverflow 147238, asked by mathlove

The constants, the integration interval and the integer quantifiers agree
with the statement formalized by @ymontenegro for Left to Solve.
The upstream dependency is openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/

open Real LogSine
section
namespace MO147238

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate in
theorem joint : AlgebraicIndependent K jointValues := by
  change AlgebraicIndependent qbar Elliptic.baseValues
  exact @Elliptic.baseValues_independent OneKummerTheory.assembled
    Exponential.PiAndPrimeLogs.assembled MZVOverOne.assembled

theorem periods_independent : AlgebraicIndependent K periods :=
  periods_of_joint joint

theorem integrals_independent : AlgebraicIndependent K integrals :=
  integrals_independent_of periods_independent

theorem algebraic_coefficients (a b c : K)
    (e : (a : ℂ) * moment 4 + (b : ℂ) * ((π : ℂ) * moment 3) +
        (c : ℂ) * ((π : ℂ)^2 * moment 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 :=
  coefficients_zero_of integrals_independent a b c e

theorem solution : ∀ a b c : ℤ,
    (∫ x in (0 : ℝ)..(π / 2),
        ((a : ℝ) * x ^ 4 + (b : ℝ) * π * x ^ 3 + (c : ℝ) * π ^ 2 * x ^ 2) * log (sin x)) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 :=
  mo147238_of periods_independent

theorem independent_constants :
    let z₃ := (riemannZeta (3 : ℂ)).re / π ^ 2
    let z₅ := (riemannZeta (5 : ℂ)).re / π ^ 4
    ∀ u v w : ℤ, (u : ℝ) * log 2 + (v : ℝ) * z₃ + (w : ℝ) * z₅ = 0 →
      u = 0 ∧ v = 0 ∧ w = 0 :=
  no_relation_of periods_independent

theorem quotient_transcendental :
    Transcendental ℚ (riemannZeta 5 / (riemannZeta 2 * riemannZeta 3)) :=
  quotient_of periods_independent

end MO147238

end
end

open Real

theorem OMA.solution : ∀ a b c : ℤ,
    (∫ x in (0 : ℝ)..(π / 2),
        ((a : ℝ) * x ^ 4 + (b : ℝ) * π * x ^ 3 + (c : ℝ) * π ^ 2 * x ^ 2) * log (sin x)) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 := MO147238.solution

