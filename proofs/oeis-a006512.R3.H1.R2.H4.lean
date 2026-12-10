import OMAReductions.R_oeis_a006512_R3_H1_R2
import Mathlib

-- Credit: @yxchen-leo, specialization to the fifth-power window and assembly.
-- Sieve: https://github.com/lixiang90/chen_theorem/tree/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve
-- The named sections below follow the corresponding files in this directory.
-- The finite sum interchange in Basic.lean is adapted from Mathlib/NumberTheory/SelbergSieve.lean,
-- Copyright (c) 2024 Arend Mellendijk. Apache License, Version 2.0.

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Analysis/PNT/IEANTN/Mertens.lean
section
/-
Adapted from PrimeNumberTheoremAnd/IEANTN/Mertens.lean
Upstream commit: c6c73610b406689c4b58325cbe1342ecca25d755
License: Apache-2.0; see LICENSE and NOTICE in this directory tree.
Blueprint annotations removed; imports localized. See SOURCES.json.
-/



namespace Real

open Filter Asymptotics

theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp


end Real

section Issue1584
open MeasureTheory Set Filter Topology

/- The integrand `log v * exp (-v)` is integrable on `Ioi 0`. -/
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · -- On `Ioc 0 1`: dominate by `|log v|`, which is integrable.
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  · -- On `Ioi 1`: dominate by `2 * exp (-v/2)`, integrable.
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]
      -- `log v ≤ v`
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      -- `v ≤ 2 * exp (v/2)`
      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      -- combine: log v * exp(-v) ≤ v * exp(-v) ≤ 2 exp(v/2) exp(-v) = 2 exp(-v/2)
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep

/- Helper: `∫_0^∞ log t · e^{-t} dt = Γ'(1)` (real). -/
private lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
  -- Step 1: derivative of GammaIntegral at 1.
  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  -- Step 2: simplify the integrand to `↑(log t * exp (-t))` and pull out `ofReal`.
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  -- Step 3: transfer to Complex.Gamma (agrees with GammaIntegral on `{re > 0}`).
  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  -- Step 4: transfer ℂ → ℝ.
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]

/- Core of #1584, stated with explicit qualifiers (outside `namespace Mertens`,
where `Finset` is open and would clash with `Set.Ioi`). -/
private theorem mul_integ_log_log_eq_aux (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def
  -- f 1 = 0
  have hf1 : f 1 = 0 := by simp [hf_def]
  -- ContinuousOn f (Ici 1)
  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  -- Tendsto f atTop atTop
  have hft : Tendsto f atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  -- HasDerivWithinAt f (f' x) (Ioi x) x for x ∈ Ioi 1
  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  -- image facts: f strictly mono on Ici 1
  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi : f '' Ioi 1 = Ioi 0 := by
    ext y
    simp only [Set.mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici : f '' Ici 1 = Ici 0 := by
    ext y
    simp only [Set.mem_image, mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  -- ContinuousOn g (f '' Ioi 1) = ContinuousOn g (Ioi 0)
  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  -- IntegrableOn g (f '' Ici 1) = IntegrableOn g (Ici 0)
  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  -- IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1)
  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by
    -- HasDerivWithinAt f (f' x) (Ici 1) x for x ∈ Ici 1.
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    -- f injective on Ici 1.
    have hinj : InjOn f (Ici 1) := hmono.injOn
    -- transfer hg1 through the integrability change of variables.
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    -- relate to our integrand on Ici 1.
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, Function.comp, abs_of_pos hf'pos]
    ring
  -- Apply change of variables.
  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  -- RHS: ∫ u in Ioi 0, g u = deriv Gamma 1 - log (s-1)
  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2, integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  -- LHS: ∫ x in Ioi 1, (g∘f) x * f' x = (s-1) * ∫ x in Ioi 1, log(log x) * x^(-s)
  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [Function.comp, hf_def, hg_def, hf'_def]
      -- log ((s-1) * log x) - log (s-1) = log (log x)
      rw [Real.log_mul hs1ne hlogne]
      -- exp (-((s-1) * log x)) = x ^ (-(s-1))
      have hexp : Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      -- x ^ (-(s-1)) * ((s-1)/x) = (s-1) * x^(-s)
      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring

end Issue1584

namespace Mertens

/-
\section{Mertens' theorems}

In this section we give explicit versions of Mertens' theorems:
\begin{itemize}
\item Mertens' first theorem (von Mangoldt form): $\sum_{n \leq x} \frac{\Lambda(n)}{n} = \log x + O(1)$.
\item Mertens' first theorem (prime form): $\sum_{p \leq x} \frac{\log p}{p} = \log x + O(1)$.
\item Mertens' second theorem (von Mangoldt form): $\sum_{n \leq x} \frac{\Lambda(n)}{n \log n} = \log \log x + \gamma + O(1/\log x)$.
\item Mertens' second theorem (prime form): $\sum_{p \leq x} \frac{1}{p} = \log \log x + M + O(1/\log x)$, where $M$ is the Meissel-Mertens constant.
\item Mertens' third theorem: $\prod_{p \leq x} (1 - \frac{1}{p}) = e^{-\gamma}/\log x + O(1/\log^2 x)$.
\end{itemize}
We aim to upstreaming these results to Mathlib.  In particular, the arguments here should be self-contained and written for efficiency, coherency, and clarity.  As such, extensive use of AI tools is \emph{strongly discouraged} in this section.

The arguments here are drawn from Leo Goldmakher's ``A quick proof of Mertens' theorem'' from https://web.williams.edu/Mathematics/lg5/mertens.pdf

The unfinished formalization of Mertens' theorems by Arend Mellendijk in https://github.com/FLDutchmann/Analytic/blob/main/Analytic/Mertens.lean may also be relevant here.
-/


open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa




theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)


lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]


theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]




theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]


noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind


theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring


theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring


theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩


theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩





noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind


theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity


theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl


theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq

private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf

private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg

private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq


theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl



theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]


theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]

theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩






noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)


noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa


private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)


private theorem integrable_E₁Λ_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)


theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp


theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind


theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]


theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one


theorem log_zeta_eq_sum (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  -- (II) Euler log product
  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
  -- bridge: prime cpow equals real rpow
  have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  -- the real value of each prime term
  set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz
  -- z p ∈ (0,1)
  have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
  -- each summand is the ofReal of a real number
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  -- (III) S is real: S = (Sr : ℂ) with Sr the real sum
  set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
  have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _
  -- (IV) invert exp: log ζ = S
  have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
    rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  -- relate Real.log ζ.re to S.re = Sr
  have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hζim]
    have : Real.log (riemannZeta (s : ℂ)).re
        = (Complex.log (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this, hlog_zeta, hSre]
  rw [hkey]
  -- now goal: Sr = ∑' n, Λ n / (n^s * log n)
  -- (V) expand each prime term via real Taylor series
  have habs : ∀ p : Nat.Primes, |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : Nat.Primes,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  -- summability of the prime sum ∑ z p
  have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)
  -- summability of ∑ p, -log(1 - z p)
  have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
    have := Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  -- summability of g over the product
  have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  -- pointwise: F (p^(n+1)) = g (p, n)
  have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  -- (VI) reindex via the prime-power equivalence
  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF
  -- support of F is contained in prime powers
  have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_setOf_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
  -- the product sum equals the subtype sum
  have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
    exact (hpoint pk.1 pk.2).symm
  -- assemble
  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp

section
open MeasureTheory Set

-- Helpers for `log_zeta_eq_integ` (#1583): Abel summation / sum-integral interchange.
namespace LogZetaInteg

/- The summatory coefficient `Λ d / (d log d)`. -/
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)

/- The per-index integrand: `c d` times the rpow restricted to `Ici (d:ℝ)`. -/
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x

@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]

/- `c d ≥ 0` for all `d`. -/
private lemma c_nonneg (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity

/- General comparison majorant: `(log n)^a / n^s` is summable for any real `a` and `s > 1`,
since `(log x)^a = o(x^ε)` for every `ε > 0`. All the summability conditions below reduce to
this by domination. -/
private lemma summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop

/- Real summability of `Λ n / n^s` for `s > 1`: dominated by `log n / n^s` via `Λ n ≤ log n`. -/
private lemma summable_vonMangoldt_div_rpow (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log

/- Real summability of `Λ n / (n^s * log n)` for `s > 1` (compare with the previous lemma). -/
private lemma summable_c_term (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Majorise by `(1/(log 2·(s-1)))·(Λ d/d^s)`, summable by `summable_vonMangoldt_div_rpow`.
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  · -- `0 ≤ c d * (d^(1-s)/(s-1))`
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  · -- `c d * (d^(1-s)/(s-1)) ≤ (1/(log 2·(s-1)))·(Λ d/d^s)`
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp
      -- `Λ d / (d^s·log d·(s-1)) ≤ Λ d / (d^s·log 2·(s-1))` since `log 2 ≤ log d`.
      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb

/- The integration-by-parts identity (#1583), with explicit qualifiers. -/
theorem log_zeta_eq_integ_aux (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [Mertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [Mertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp

end LogZetaInteg
end


private theorem log_zeta_eq_integ (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs


private theorem mul_integ_log_log_eq (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs


private theorem mul_integ_gamma_eq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind

-- Integrability helpers for the integral splitting in `log_zeta_eq` (#1319).
-- Each summand of `(log (log x) + γ + E₂Λ x) * x^(-s)` is separately integrable on `Ioi 1`.

/- Comparison test for `x ^ (-s)` decay: if `f` is measurable and dominated by `B * x ^ a` on
`Set.Ioi c` (with `0 < c` and `a + 1 < s`), then `fun x ↦ f x * x ^ (-s)` is integrable there.
This is the integral analogue of the summability of `O(x ^ a / x ^ s)` series and packages the
decay estimate reused for each tail in `log_zeta_eq`. -/
private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]

/- `log (log x) * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`
(log-log singularity at `1` is integrable; `x^(-s)` gives decay). -/
private theorem integrableOn_log_log_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  · -- Near `1`: `log (log x)` is integrable (log-log singularity) and `x^(-s) ≤ 1`.
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  · -- Tail (`Ioi 2`): `|log (log x)| ≤ (1/ε + |log (log 2)|)·x^ε` with `ε = (s-1)/2`, `ε + 1 < s`.
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith

/- `γ * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`. -/
private theorem integrableOn_γ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ

/- `E₂Λ x * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`
(`E₂Λ ~ -log(log x)` near `1`, and `E₂Λ = O(1/log x)` at `∞`). -/
private theorem integrableOn_E₂Λ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  · -- Near `1`: `⌊x⌋₊ = 1`, the sum is `0`, so `E₂Λ x = -log (log x) - γ`.
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2 := (integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  · -- Tail: `|E₂Λ x| ≤ (log 4 + 6)/log x ≤ (log 4 + 6)/log 2` is bounded (`a = 0`), times decay.
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2


private theorem log_zeta_eq (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by
  -- Start from the integration-by-parts identity (#1583).
  rw [log_zeta_eq_integ s hs]
  -- Linearity of the integral: split into the three summands (uses the integrability helpers).
  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  -- Apply sublemmas #1584 and #1585, then finish algebraically.
  rw [key, mul_add, mul_add, mul_integ_log_log_eq s hs, mul_integ_gamma_eq s hs]

private lemma zeta_pole_mul_re_tendsto_one :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (Complex.continuous_re.tendsto (1 : ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hreal


private theorem log_zeta_limit :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      Filter.Tendsto
        (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)

-- Helpers for `deriv_gamma_add_γ_eq_zero` (#1320): take `s → 1⁺` in `log_zeta_eq`.
section
open MeasureTheory Set

/- `E₂Λ` is measurable: its Mangoldt-sum part factors through `⌊·⌋₊` and the rest is
continuous/measurable. -/
private lemma measurable_E₂Λ : Measurable E₂Λ := by fun_prop

/- On `(1,2)` the Mangoldt sum is empty (`⌊x⌋₊ = 1`), so `E₂Λ x = - log (log x) - γ`. -/
private lemma E₂Λ_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp

/- Domination of `|E₂Λ|` near `1`: for `x ∈ (1,2)`, `|E₂Λ x| ≤ |log (x-1)| + log 2 + |γ|`,
the RHS being integrable on `(1,2)` (the `log (x-1)` is integrable across the singularity at `1`). -/
private lemma abs_E₂Λ_le_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith

/- Constant bound on `|E₂Λ|` for `2 ≤ x`, sharpening `E₂Λ.abs_le` via `log 2 ≤ log x`. -/
private lemma abs_E₂Λ_le_const {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)

/- The near-1 dominating function `|log (x-1)| + log 2 + |γ|` is integrable on `(1,2)`
(it dominates `|E₂Λ|` there, handling the log-log singularity at `1`). -/
private lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo

/- `E₂Λ` is integrable on every bounded interval `(1, X)` (`X ≥ 2`): log-log singularity near
`1` plus boundedness on `[2, X]`. -/
private lemma integrableOn_E₂Λ_Ioo {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1

/- The error integral, scaled by `(s-1)`, vanishes as `s → 1⁺` (uses `E₂Λ =o(1)`). -/
private lemma sub_one_mul_integral_E₂Λ_tendsto :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Choose `X ≥ 2` so that `|E₂Λ x| ≤ ε/2` for `x ≥ X` (from `E₂Λ =o(1)`).
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  -- `B` is the (finite) mass of `|E₂Λ|` on `(1, X)`.
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith
  -- `|E₂Λ|·x^(-s)` is integrable on `(1,∞)` and its subintervals.
  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  -- Split `∫_{(1,∞)} = ∫_{(1,X]} + ∫_{(X,∞)}`.
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  -- Piece 1: on `(1,X]`, `x^(-s) ≤ 1`, so the integral is `≤ B`.
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _
  -- Piece 2: on `(X,∞)`, `|E₂Λ| ≤ ε/2`, and `∫_{(X,∞)} x^(-s) = X^(1-s)/(s-1)`.
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  -- Assemble: `(s-1)·∫|E₂Λ|·x^(-s) ≤ (s-1)·B + ε/2`.
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  -- `|(s-1)·∫ E₂Λ·x^(-s)| ≤ (s-1)·∫|E₂Λ|·x^(-s)`.
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]
  -- `(s-1)·B + ε/2 < ε` since `s - 1 < ε/2/(B+1)`.
  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin

end


theorem deriv_gamma_add_γ_eq_zero : deriv Gamma 1 + γ = 0 := by
  -- For `s > 1`, `log_zeta_eq` rearranges to a constant identity.
  have key : ∀ s : ℝ, 1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := log_zeta_eq s hs
    linarith
  -- The LHS is eventually constant, so its limit is that constant.
  have hconst : Filter.Tendsto
      (fun s : ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  -- But the same function tends to `0 - 0` by the two limit lemmas.
  have hlim := log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim

theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]









noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)


theorem M.le : M ≤ (log 4 + 4) / log 2 + 1 - log (log 2) := calc
    _ ≤ (∫ t in Set.Ioi 2, (log 4 + 4) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]


theorem M.ge : M ≥ (-2 - E₁) / log 2 + 1 - log (log 2) := calc
    _ ≥ (∫ t in Set.Ioi 2, (-2 - E₁) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]


noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M



theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)


theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind


theorem E₂p.bound : E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]


theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) := E₂p.bound.trans_isLittleO inv_log_eq_o_one







lemma HasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)

lemma E₂Λ_sub_E₂p_tendsto :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0) := by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'

/- Function used in the proof of `M.eq`, `Λ n / n * log n` restricted to not primes. -/
noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0

lemma E₂Λ_sub_E₂p_eq (x : ℝ) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n - (γ - M) := by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - (γ - M) := by ring
  _ = _ := by
    rw [sum_filter, ← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · ring

lemma M_eq_f.sum_tendsto :
    Tendsto (fun (x : ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n) atTop (nhds (γ - M)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  convert E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp

lemma M_eq_f.sum_tendsto' :
    Tendsto (fun (N : ℕ) ↦ ∑ n ∈ range N, M_eq_f n) atTop (nhds (γ - M)) := by
  have : Tendsto (fun (N : ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N : ℝ)⌋₊, M_eq_f n)) atTop (nhds (γ - M)) := M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
  simp_rw [Nat.floor_natCast] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [Nat.range_eq_Icc_zero_sub_one, ← add_sum_Ioc_eq_sum_Icc] <;> grind

lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr M_eq_f.sum_tendsto'
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

lemma M_eq_f.sum_primes :
    ∑' (p : Nat.Primes), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind

lemma tsum_primes_eq_tsum_ite (f : ℕ → ℝ) :
    ∑' (n : Nat.Primes), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr

lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.sum_primes, zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq, HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, Nat.cast_one, one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(Nat.Prime (n ^ (k + 2))) := by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring


theorem M.eq : M = γ + ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [← tsum_M_eq_f_eq_tsum, M_eq_f.HasSum.tsum_eq]
  ring


noncomputable def E₃ (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log (1 - (1:ℝ) / p) + log (log x) + eulerMascheroniConstant


theorem prod_one_minus_div_prime_eq {x : ℝ} (hx : 1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog : 0 < log x := log_pos hx
  have hpos : ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p := fun {p} hp ↦ by
    have : (2 : ℝ) ≤ p := mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃, exp_add, exp_add, exp_sum, exp_log hlog, exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp

noncomputable abbrev M_eq_summand (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0

lemma M_eq_summand_bound (n : ℕ) :
    |M_eq_summand n| ≤ 2 / n ^ 2 := by
  unfold M_eq_summand
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity

lemma M_eq_summable : Summable M_eq_summand := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)

lemma tsum_M_eq_summand_eq :
    ∑' (n : ℕ), M_eq_summand n = M - γ := by
  rw [M.eq]
  grind

lemma sum_one_div_sq_le {N : ℝ} (hN : 1 ≤ N) :
    ∑' (n : ℕ), (1 : ℝ) / (n + N) ^ 2 ≤ 2 / N := by
  grw [AntitoneOn.tsum_le_integral (f := (fun t ↦ 1 / (t + N) ^ 2))]
  · have hd : ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ -1 / (t + N)) (1 / (x + N) ^ 2) x := by
      intro t ht
      convert! HasDerivAt.fun_div (d' := (1 : ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      · simp at ht
        linarith
    have lim : Tendsto (fun t ↦ -1 / (t + N)) atTop (nhds 0) := by
      exact (tendsto_atTop_add_const_right atTop N tendsto_id).const_div_atTop _
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ (by positivity)) lim]
    ring_nf
    rw [mul_two]
    gcongr
    field_simp
    exact hN
  · unfold AntitoneOn
    intro a ha b hb h
    beta_reduce
    simp at ha hb
    gcongr
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith : -N < 0) using 2
    simp
  · exact fun _ _ ↦ (by positivity)

lemma sum_M_eq_summand_le {N : ℕ} (hN : 0 < N) :
    |∑ n ∈ range N, M_eq_summand n - (M - γ)| ≤ 4 / N := by
  rw [← tsum_M_eq_summand_eq, ← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left, abs_neg]
  rw [← norm_eq_abs]
  have summable := summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [sum_one_div_sq_le (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _

lemma sum_M_eq_summand_le' {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)| ≤ 4 / x := by
  have := sum_M_eq_summand_le (by grind : 0 < ⌊x⌋₊ + 1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by grind), ← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp : M_eq_summand 0 = 0), zero_add] at this
  simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at this
  grw [this]
  gcongr
  exact Nat.lt_floor_add_one _|>.le


theorem E₃.abs_le : ∃ C, ∀ x, 2 ≤ x → |E₃ x| ≤ C / log x := by
  unfold E₃
  refine ⟨4 + (log 4 + 6 + E₁), fun x hx ↦ ?_⟩
  calc
  _ = |(∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)) - E₂p x| := by
    unfold E₂p
    have (n : ℕ) : M_eq_summand n = (if n.Prime then log (1 - 1 / n) else 0) + (if n.Prime then (1 : ℝ) / n else 0) := by
      unfold M_eq_summand
      split_ifs
      · rfl
      · ring
    simp_rw [this]
    rw [sum_filter, sum_filter, sum_add_distrib, γ.eq_eulerMascheroni]
    ring_nf
  _ ≤ _ := by
    grw [abs_sub, E₂p.abs_le hx, sum_M_eq_summand_le' hx]
    have : 4 / x ≤ 4 / log x := by
      gcongr
      · exact log_pos (by linarith)
      · exact log_le_self (by linarith)
    grw [this]
    rw [← add_div]


theorem E₃.bound : E₃ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [isBigO_iff, norm_eq_abs, eventually_atTop]
    obtain ⟨ C, hC ⟩ := E₃.abs_le
    use C, 2
    convert hC using 3 with x hx
    have : 0 < log x := by apply log_pos; linarith
    have : 0 < 1 / log x := by positivity
    grind [abs_of_pos this]


theorem E₃.bound' : E₃ =o[atTop] (fun _ ↦ (1:ℝ)) := E₃.bound.trans_isLittleO inv_log_eq_o_one





end Mertens
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Analysis/MertensProduct.lean
section
open Filter Finset
open scoped Classical

namespace Chen

/-- Euler's prime product at a natural cutoff. -/
noncomputable def primeEulerProduct (y : ℕ) : ℝ :=
  ∏ p ∈ y.primesLE, (1 - (1 : ℝ) / p)

theorem primeEulerProduct_eq_Ioc (y : ℕ) :
    primeEulerProduct y = ∏ p ∈ Ioc 0 y with p.Prime, (1 - (1 : ℝ) / p) := by
  apply prod_congr
  · ext p
    simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  · intro p _; rfl

/-- Mertens' third theorem with its exact exponential remainder, obtained
from the locally included proof. -/
theorem primeEulerProduct_eq (y : ℕ) (hy : 1 < y) :
    primeEulerProduct y = Real.exp (-Real.eulerMascheroniConstant) *
      Real.exp (Mertens.E₃ y) / Real.log y := by
  rw [primeEulerProduct_eq_Ioc]
  simpa only [Nat.floor_natCast] using
    Mertens.prod_one_minus_div_prime_eq (x := (y : ℝ)) (by exact_mod_cast hy)


end Chen
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/AbelTail.lean
section
open Finset MeasureTheory

namespace Chen.LinearSieve

/-- Tail of a finite coefficient sum, written as a difference of prefix
sums so that it is defined for every real argument. -/
noncomputable def coefficientTail (c : ℕ → ℝ) (b t : ℝ) : ℝ :=
  (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - ∑ k ∈ Icc 0 ⌊t⌋₊, c k




end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/AbelRight.lean
section
/-
Copyright (c) 2024 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot

Adapted from Mathlib.NumberTheory.AbelSummation: replace two-sided derivatives
by integrable right derivatives to allow the junctions of the Rosser terms.
-/

open Finset MeasureTheory

namespace Chen.LinearSieve
namespace AbelRight

open intervalIntegral IntervalIntegrable

variable (c : ℕ → ℝ) {f g : ℝ → ℝ} {a b : ℝ}
private theorem sumlocc {m : ℕ} (n : ℕ) :
    ∀ᵐ t, t ∈ Set.Icc (n : ℝ) (n + 1) → ∑ k ∈ Icc m ⌊t⌋₊, c k = ∑ k ∈ Icc m n, c k := by
  filter_upwards [Ico_ae_eq_Icc] with t h ht
  rw [Nat.floor_eq_on_Ico _ _ (h.mpr ht)]

open scoped Interval in
private theorem integralmulsum (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_diff : ∀ t ∈ Set.Ioo a b, HasDerivWithinAt f (g t) (Set.Ioi t) t)
    (hf_int : IntegrableOn (g) (Set.Icc a b)) (t₁ t₂ : ℝ) (n : ℕ) (h : t₁ ≤ t₂)
    (h₁ : n ≤ t₁) (h₂ : t₂ ≤ n + 1) (h₃ : a ≤ t₁) (h₄ : t₂ ≤ b) :
    ∫ t in t₁..t₂, g t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k =
      (f t₂ - f t₁) * ∑ k ∈ Icc 0 n, c k := by
  have h_inc₁ : Ι t₁ t₂ ⊆ Set.Icc n (n + 1) :=
    Set.uIoc_of_le h ▸ Set.Ioc_subset_Icc_self.trans <| Set.Icc_subset_Icc h₁ h₂
  have h_inc₂ : Set.uIcc t₁ t₂ ⊆ Set.Icc a b := Set.uIcc_of_le h ▸ Set.Icc_subset_Icc h₃ h₄
  rw [← integral_eq_sub_of_hasDeriv_right_of_le h
      (hf_cont.mono (Set.Icc_subset_Icc h₃ h₄))
      (fun t ht ↦ hf_diff t ⟨lt_of_le_of_lt h₃ ht.1, lt_of_lt_of_le ht.2 h₄⟩),
      ← intervalIntegral.integral_mul_const]
  · refine integral_congr_ae ?_
    filter_upwards [sumlocc c n] with t h h'
    rw [h (h_inc₁ h')]
  · refine (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (hf_int.mono_set ?_)
    rwa [← Set.uIcc_of_le h]

private theorem ineqofmemIco {k : ℕ} (hk : k ∈ Set.Ico (⌊a⌋₊ + 1) ⌊b⌋₊) :
    a ≤ k ∧ k + 1 ≤ b := by
  constructor
  · have := (Set.mem_Ico.mp hk).1
    exact le_of_lt <| (Nat.floor_lt' (by lia)).mp this
  · rw [← Nat.cast_add_one, ← Nat.le_floor_iff' (Nat.succ_ne_zero k)]
    exact (Set.mem_Ico.mp hk).2

private theorem ineqofmemIco' {k : ℕ} (hk : k ∈ Ico (⌊a⌋₊ + 1) ⌊b⌋₊) :
    a ≤ k ∧ k + 1 ≤ b :=
  ineqofmemIco (by rwa [← Finset.coe_Ico])

/-- Abel's summation formula. -/
theorem sum_mul_eq_sub_sub_integral_of_hasDeriv_right (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_diff : ∀ t ∈ Set.Ioo a b, HasDerivWithinAt f (g t) (Set.Ioi t) t)
    (hf_int : IntegrableOn (g) (Set.Icc a b)) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k =
      f b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - f a * (∑ k ∈ Icc 0 ⌊a⌋₊, c k) -
        ∫ t in Set.Ioc a b, g t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
  rw [← integral_of_le hab]
  have aux1 : ⌊a⌋₊ ≤ a := Nat.floor_le ha
  have aux2 : b ≤ ⌊b⌋₊ + 1 := (Nat.lt_floor_add_one _).le
  -- We consider two cases depending on whether the sum is empty or not
  obtain hb | hb := eq_or_lt_of_le (Nat.floor_le_floor hab)
  · rw [hb, Ioc_eq_empty_of_le le_rfl, sum_empty, ← sub_mul,
      integralmulsum c hf_cont hf_diff hf_int _ _ ⌊b⌋₊ hab (hb ▸ aux1) aux2 le_rfl le_rfl, sub_self]
  have aux3 : a ≤ ⌊a⌋₊ + 1 := (Nat.lt_floor_add_one _).le
  have aux4 : ⌊a⌋₊ + 1 ≤ b := by rwa [← Nat.cast_add_one, ← Nat.le_floor_iff (ha.trans hab)]
  have aux5 : ⌊b⌋₊ ≤ b := Nat.floor_le (ha.trans hab)
  have aux6 : a ≤ ⌊b⌋₊ := Nat.floor_lt ha |>.mp hb |>.le
  simp_rw [← smul_eq_mul, sum_Ioc_by_parts (fun k ↦ f k) _ hb, range_eq_Ico,
    Ico_add_one_right_eq_Icc, smul_eq_mul]
  have : ∑ k ∈ Ioc ⌊a⌋₊ (⌊b⌋₊ - 1), (f ↑(k + 1) - f k) * ∑ n ∈ Icc 0 k, c n =
        ∑ k ∈ Ico (⌊a⌋₊ + 1) ⌊b⌋₊, ∫ t in k..↑(k + 1), g t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n := by
    rw [← Ico_add_one_add_one_eq_Ioc, Nat.sub_add_cancel (by lia), Eq.comm]
    exact sum_congr rfl fun k hk ↦ (integralmulsum c hf_cont hf_diff hf_int _ _ _ (mod_cast k.le_succ)
      le_rfl (mod_cast le_rfl) (ineqofmemIco' hk).1 <| mod_cast (ineqofmemIco' hk).2)
  rw [this, sum_integral_adjacent_intervals_Ico hb, Nat.cast_add, Nat.cast_one,
    ← integral_interval_sub_left (a := a) (c := ⌊a⌋₊ + 1),
    ← integral_add_adjacent_intervals (b := ⌊b⌋₊) (c := b),
    integralmulsum c hf_cont hf_diff hf_int _ _ _ aux3 aux1 le_rfl le_rfl aux4,
    integralmulsum c hf_cont hf_diff hf_int _ _ _ aux5 le_rfl aux2 aux6 le_rfl]
  · ring
  -- now deal with the integrability side goals
  -- (Note we have 5 goals, but the 1st and 3rd are identical. TODO: find a non-hacky way of dealing
  -- with both at once.)
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le aux6]
    exact (integrableOn_mul_sum_Icc c ha hf_int).mono_set (Set.Icc_subset_Icc_right aux5)
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le aux5]
    exact (integrableOn_mul_sum_Icc c ha hf_int).mono_set (Set.Icc_subset_Icc_left aux6)
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le aux6]
    exact (integrableOn_mul_sum_Icc c ha hf_int).mono_set (Set.Icc_subset_Icc_right aux5)
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le aux3]
    exact (integrableOn_mul_sum_Icc c ha hf_int).mono_set (Set.Icc_subset_Icc_right aux4)
  · exact fun k hk ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le (mod_cast k.le_succ)).mpr
      <| (integrableOn_mul_sum_Icc c ha hf_int).mono_set
        <| (Set.Icc_subset_Icc_iff (mod_cast k.le_succ)).mpr <| mod_cast (ineqofmemIco hk)


end AbelRight
theorem integrableOn_mul_coefficientTail (c : ℕ → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (g : ℝ → ℝ) (hf : IntegrableOn (g) (Set.Icc a b)) :
    IntegrableOn (fun t => g t * coefficientTail c b t) (Set.Icc a b) := by
  have hsum := integrableOn_mul_sum_Icc c (m := 0) ha hf
  apply ((hf.mul_const (∑ k ∈ Icc 0 ⌊b⌋₊, c k)).sub hsum).congr
  exact Filter.Eventually.of_forall (fun t => (mul_sub _ _ _).symm)

/-- Abel summation in tail form. This is the useful orientation when
the cumulative tail is bounded above and the test function increases. -/
theorem sum_mul_eq_coefficientTail_integral_of_hasDeriv_right (c : ℕ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (f g : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ t ∈ Set.Ioo a b, HasDerivWithinAt f (g t) (Set.Ioi t) t)
    (hfi : IntegrableOn (g) (Set.Icc a b)) :
    (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) =
      f a * coefficientTail c b a +
        ∫ t in Set.Ioc a b, g t * coefficientTail c b t := by
  have habel := AbelRight.sum_mul_eq_sub_sub_integral_of_hasDeriv_right c ha hab hfc hfd hfi
  have hsum := integrableOn_mul_sum_Icc c (m := 0) ha hfi
  have hFTC : (∫ t in Set.Ioc a b, g t) = f b - f a := by
    rw [← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hfc hfd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hfi)
  have hint : (∫ t in Set.Ioc a b, g t * coefficientTail c b t) =
      (f b - f a) * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) -
        ∫ t in Set.Ioc a b, g t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
    simp only [coefficientTail, mul_sub]
    rw [integral_sub (IntegrableOn.mono_set (hfi.mul_const _) Set.Ioc_subset_Icc_self)
      (hsum.mono_set Set.Ioc_subset_Icc_self), integral_mul_const, hFTC]
  rw [hint, coefficientTail, habel]
  ring

/-- A cumulative upper bound controls every increasing differentiable
test function. Integrability of the proposed majorant is explicit. -/
theorem sum_mul_le_coefficientTail_majorant_of_hasDeriv_right (c : ℕ → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (f g M : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hfd : ∀ t ∈ Set.Ioo a b, HasDerivWithinAt f (g t) (Set.Ioi t) t)
    (hfi : IntegrableOn (g) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hderiv : ∀ t ∈ Set.Icc a b, 0 ≤ g t)
    (hM : ∀ t ∈ Set.Icc a b, coefficientTail c b t ≤ M t)
    (hMi : IntegrableOn (fun t => g t * M t) (Set.Icc a b)) :
    (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) ≤
      f a * M a + ∫ t in Set.Ioc a b, g t * M t := by
  rw [sum_mul_eq_coefficientTail_integral_of_hasDeriv_right c a b ha hab f g hfc hfd hfi]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (hM a ⟨le_rfl, hab⟩) hfa
  · apply setIntegral_mono_on
      ((integrableOn_mul_coefficientTail c a b ha g hfi).mono_set
        Set.Ioc_subset_Icc_self)
      (hMi.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc
    intro t ht
    exact mul_le_mul_of_nonneg_left (hM t ⟨ht.1.le, ht.2⟩)
      (hderiv t ⟨ht.1.le, ht.2⟩)



end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/Rosser.lean
section
open Finset
open scoped Classical

namespace Chen.LinearSieve

/-!
Constructive beta=2 (cubic cutoff) Rosser sieve.

The recursion is Buchstab's identity with alternating bounds. A lower
branch is discarded when its remaining level is at most the square of
its current prime bound. After selecting a prime p this becomes the
usual cubic condition p^3 < D. The lower bound is deliberately zero
when D <= z^2, where the linear sieve has no positive main term.

Reference: T. Tao, "254A, Notes 4: Some sieve theory", Proposition 14 and
the beta-sieve construction, 2015-01-21. The proofs below are local Lean
proofs; the reference is not a mathematical dependency.
-/

/-- The finite local-density product, with an exclusive prime cutoff. -/
noncomputable def sieveProduct (P : Finset ℕ) (w : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∏ p ∈ range z, (1 - if p ∈ P then w p else 0)






















end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/PrimeSequence.lean
section
open Finset
open scoped Classical

namespace Chen.LinearSieve

/-- Local density of a reduced residue class among primes. -/
noncomputable def primeDensity : ArithmeticFunction ℝ :=
  ⟨fun d => (Nat.totient d : ℝ)⁻¹, by simp⟩

@[simp] theorem primeDensity_apply (d : ℕ) :
    primeDensity d = (Nat.totient d : ℝ)⁻¹ := rfl













end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/SieveProduct.lean
section
open Finset Filter
open scoped Classical

namespace Chen.LinearSieve

noncomputable def oddPrimesLE (y : ℕ) : Finset ℕ := y.primesLE.filter (2 < ·)

noncomputable def primeSieveProduct (x y : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesLE y with ¬p ∣ x, (1 - primeDensity p)

noncomputable def twinPartialProduct (y : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesLE y, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)

noncomputable def smallDivisorCorrection (x y : ℕ) : ℝ :=
  ∏ p ∈ x.primeFactors with 2 < p ∧ p ≤ y, ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem oddPrimesLE_prime {p y : ℕ} (hp : p ∈ oddPrimesLE y) : p.Prime :=
  (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

/-- The exact algebraic decomposition of the sieve density product into
the ordinary Euler product, twin-prime factors and divisor corrections. -/
theorem primeSieveProduct_factorization (x y : ℕ) (hx : x ≠ 0) :
    primeSieveProduct x y =
      (∏ p ∈ oddPrimesLE y, (1 - (1 : ℝ) / p)) * twinPartialProduct y *
        smallDivisorCorrection x y := by
  have hset : (oddPrimesLE y).filter (fun p => p ∣ x) =
      x.primeFactors.filter (fun p => 2 < p ∧ p ≤ y) := by
    ext p
    simp only [oddPrimesLE, mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    tauto
  rw [smallDivisorCorrection, ← hset, prod_filter, twinPartialProduct,
    ← prod_mul_distrib, ← prod_mul_distrib, primeSieveProduct, prod_filter]
  apply prod_congr rfl
  intro p hp
  have hpp := oddPrimesLE_prime hp
  have hpR : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
  simp only [primeDensity_apply, Nat.totient_prime hpp, Nat.cast_sub hpp.one_le, Nat.cast_one]
  split_ifs <;> field_simp <;> ring

theorem oddPrimeEulerProduct_eq (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ oddPrimesLE y, (1 - (1 : ℝ) / p)) = 2 * primeEulerProduct y := by
  have h2 : 2 ∈ y.primesLE := Nat.mem_primesLE.mpr ⟨hy, Nat.prime_two⟩
  have hset : oddPrimesLE y = y.primesLE.erase 2 := by
    ext p
    simp only [oddPrimesLE, mem_filter, mem_erase, Nat.mem_primesLE]
    constructor
    · intro h; exact ⟨by omega, h.1⟩
    · rintro ⟨hne, hp, hprime⟩
      exact ⟨⟨hp, hprime⟩, by have := hprime.two_le; omega⟩
  rw [hset, primeEulerProduct, ← prod_erase_mul _ _ h2]
  norm_num
  ring

theorem primeSieveProduct_eq (x y : ℕ) (hx : x ≠ 0) (hy : 2 ≤ y) :
    primeSieveProduct x y = 2 * primeEulerProduct y * twinPartialProduct y *
      smallDivisorCorrection x y := by
  rw [primeSieveProduct_factorization x y hx, oddPrimeEulerProduct_eq y hy]


end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/DensityInterval.lean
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

/-- The density product over every odd prime up to the cutoff. This
dominates the inverse interval product for every reduced sieve family. -/
noncomputable def fullPrimeSieveProduct (y : ℕ) : ℝ :=
  ∏ p ∈ oddPrimesLE y, (1 - primeDensity p)

theorem fullPrimeSieveProduct_pos (y : ℕ) : 0 < fullPrimeSieveProduct y := by
  apply prod_pos
  intro p hp
  exact sub_pos.mpr (primeDensity_bounds (oddPrimesLE_prime hp) (mem_filter.mp hp).2).2

theorem fullPrimeSieveProduct_eq (y : ℕ) : fullPrimeSieveProduct y = primeSieveProduct 1 y := by
  have hs : (oddPrimesLE y).filter (fun p => ¬p ∣ 1) = oddPrimesLE y := by
    apply filter_eq_self.mpr
    intro p hp hd
    have := Nat.le_of_dvd (show 0 < 1 by omega) hd
    have := (oddPrimesLE_prime hp).two_le
    omega
  unfold primeSieveProduct
  rw [hs]
  rfl


/-- A finite inverse density product over the interval `(w,z]`. -/
noncomputable def sieveIntervalProduct (P : Finset ℕ) (w z : ℕ) : ℝ :=
  ∏ p ∈ P with w < p ∧ p ≤ z, (1 - primeDensity p)⁻¹

theorem oddPrimesLE_mono {w z : ℕ} (hwz : w ≤ z) : oddPrimesLE w ⊆ oddPrimesLE z := by
  intro p hp
  obtain ⟨hpw, hodd⟩ := mem_filter.mp hp
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hpw
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle.trans hwz, hprime⟩, hodd⟩

/-- Exact factorization at two cutoffs, before any asymptotic estimate. -/
theorem fullPrimeSieveProduct_interval (w z : ℕ) (hwz : w ≤ z) :
    sieveIntervalProduct (oddPrimesLE z) w z = fullPrimeSieveProduct w / fullPrimeSieveProduct z := by
  have hset : (oddPrimesLE z).filter (fun p => w < p ∧ p ≤ z) =
      oddPrimesLE z \ oddPrimesLE w := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpz, hpw, _⟩ := mem_filter.mp hp
      refine mem_sdiff.mpr ⟨hpz, fun h => ?_⟩
      have := (Nat.mem_primesLE.mp (mem_filter.mp h).1).1
      omega
    · intro hp
      obtain ⟨hpz, hpw⟩ := mem_sdiff.mp hp
      obtain ⟨hpz', hodd⟩ := mem_filter.mp hpz
      obtain ⟨hpzle, hprime⟩ := Nat.mem_primesLE.mp hpz'
      have hwp : w < p := by
        by_contra hwp
        exact hpw (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hprime⟩, hodd⟩)
      exact mem_filter.mpr ⟨hpz, hwp, hpzle⟩
  have hsplit : (∏ p ∈ oddPrimesLE z \ oddPrimesLE w, (1 - primeDensity p)) *
      fullPrimeSieveProduct w = fullPrimeSieveProduct z := prod_sdiff (oddPrimesLE_mono hwz)
  have hw0 := ne_of_gt (fullPrimeSieveProduct_pos w)
  unfold sieveIntervalProduct
  rw [hset, Finset.prod_inv_distrib]
  have hquot : (∏ p ∈ oddPrimesLE z \ oddPrimesLE w, (1 - primeDensity p)) =
      fullPrimeSieveProduct z / fullPrimeSieveProduct w := (eq_div_iff hw0).mpr hsplit
  rw [hquot, inv_div]

/-- Omitting primes can only decrease an inverse density product.
The resulting bound is independent of the omitted residue parameter. -/
theorem sieveIntervalProduct_le_full (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (w z : ℕ) :
    sieveIntervalProduct P w z ≤ sieveIntervalProduct (oddPrimesLE z) w z := by
  apply prod_le_prod_of_subset_of_one_le
  · intro p hp
    obtain ⟨hpP, hpw, hpz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpz, hP p hpP⟩, hodd p hpP⟩,
      hpw, hpz⟩
  · intro p hp
    have hb := primeDensity_bounds (hP p (mem_filter.mp hp).1) (hodd p (mem_filter.mp hp).1)
    exact inv_nonneg.mpr (sub_pos.mpr hb.2).le
  · intro p hp _
    have hpz := (mem_filter.mp hp).1
    have hb := primeDensity_bounds (oddPrimesLE_prime hpz) (mem_filter.mp hpz).2
    simpa only [one_div] using (one_le_div (sub_pos.mpr hb.2)).mpr (sub_le_self 1 hb.1)



end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/DensityRatio.lean
section
open Finset Filter
open scoped Classical

namespace Chen.LinearSieve

/-- The recursive product ignores prime-set entries beyond its exclusive
cutoff. This form also applies inside a Rosser recursion branch. -/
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

/-- The exact ratio needed in normalized Buchstab/Rosser recursions. -/
theorem primeDensity_sieveProduct_ratio (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p)
    (w z : ℕ) (hwz : w ≤ z) :
    sieveProduct P primeDensity (w + 1) / sieveProduct P primeDensity (z + 1) =
      sieveIntervalProduct P w z := by
  have hsub : P.filter (fun p => p ≤ w) ⊆ P.filter (fun p => p ≤ z) := by
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.trans hwz⟩
  have hs : (P.filter (fun p => p ≤ z)) \ (P.filter (fun p => p ≤ w)) =
      P.filter (fun p => w < p ∧ p ≤ z) := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨hpz, hpw⟩ := mem_sdiff.mp hp
      have hpP := (mem_filter.mp hpz).1
      have hpzle := (mem_filter.mp hpz).2
      have hwp : w < p := by
        by_contra hwp
        exact hpw (mem_filter.mpr ⟨hpP, by omega⟩)
      exact mem_filter.mpr ⟨hpP, hwp, hpzle⟩
    · intro hp
      obtain ⟨hpP, hwp, hpz⟩ := mem_filter.mp hp
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpP, hpz⟩, fun hpw => ?_⟩
      have := (mem_filter.mp hpw).2
      omega
  have hsplit := prod_sdiff (f := fun p => 1 - primeDensity p) hsub
  rw [hs] at hsplit
  have hw0 : (∏ p ∈ P with p ≤ w, (1 - primeDensity p)) ≠ 0 := by
    simpa only [sieveProduct_eq_filtered_prod, Nat.lt_succ_iff] using
      ne_of_gt (primeDensity_sieveProduct_pos P hP hodd (w + 1))
  have hquot := (eq_div_iff hw0).mpr hsplit
  simp only [sieveProduct_eq_filtered_prod, Nat.lt_succ_iff]
  unfold sieveIntervalProduct
  rw [prod_inv_distrib, hquot, inv_div]


end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/DensityQuantitative.lean
section
open Finset Filter
open scoped Classical

namespace Chen.LinearSieve

private theorem prod_ratio_eq_inv_sdiff (S T : Finset ℕ) (hST : S ⊆ T)
    (f : ℕ → ℝ) (hS : (∏ p ∈ S, f p) ≠ 0) :
    (∏ p ∈ S, f p) / (∏ p ∈ T, f p) = ∏ p ∈ T \ S, (f p)⁻¹ := by
  have hquot := (eq_div_iff hS).mpr (prod_sdiff (f := f) hST)
  rw [prod_inv_distrib, hquot, inv_div]

theorem twinPartialProduct_pos (y : ℕ) : 0 < twinPartialProduct y := by
  apply prod_pos
  intro p hp
  have hpR : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  have hsq : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hi : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 < 1 := by
    simpa only [one_div] using inv_lt_one_of_one_lt₀ hsq
  linarith

/-- An elementary telescoping product controls every subproduct of
twin-prime correction factors, without an infinite-product tail bound. -/
theorem integer_twin_inverse_product (w z : ℕ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∏ n ∈ Ioc w z, (1 - (1 : ℝ) / ((n : ℝ) - 1) ^ 2)⁻¹) =
      (w : ℝ) * ((z : ℝ) - 1) / (((w : ℝ) - 1) * z) := by
  induction z, hwz using Nat.le_induction with
  | base =>
    have hwR : (2 : ℝ) ≤ w := by exact_mod_cast hw
    have hw0 : (w : ℝ) ≠ 0 := by linarith
    have hwm0 : (w : ℝ) - 1 ≠ 0 := by linarith
    simp only [Ioc_self, prod_empty]
    field_simp
  | succ z hwz ih =>
    have hwR : (2 : ℝ) ≤ w := by exact_mod_cast hw
    have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hw.trans hwz
    have hw0 : (w : ℝ) ≠ 0 := by linarith
    have hwm0 : (w : ℝ) - 1 ≠ 0 := by linarith
    have hz0 : (z : ℝ) ≠ 0 := by linarith
    have hzm0 : (z : ℝ) - 1 ≠ 0 := by linarith
    have hzp0 : (z : ℝ) + 1 ≠ 0 := by linarith
    have hzsq0 : (z : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have he : 1 - (1 : ℝ) / (z : ℝ) ^ 2 = ((z : ℝ) ^ 2 - 1) / (z : ℝ) ^ 2 := by field_simp
    rw [prod_Ioc_succ_top hwz, ih]
    push_cast
    simp only [add_sub_cancel_right]
    rw [he, inv_div]
    field_simp
    ring

theorem twinPartialProduct_ratio_le (w z : ℕ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    twinPartialProduct w / twinPartialProduct z ≤ (w : ℝ) / ((w : ℝ) - 1) := by
  have hsub : oddPrimesLE z \ oddPrimesLE w ⊆ Ioc w z := by
    intro p hp
    obtain ⟨hpz, hpw⟩ := mem_sdiff.mp hp
    obtain ⟨hpz', hodd⟩ := mem_filter.mp hpz
    obtain ⟨hpzle, hprime⟩ := Nat.mem_primesLE.mp hpz'
    have hwp : w < p := by
      by_contra hwp
      exact hpw (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hprime⟩, hodd⟩)
    exact mem_Ioc.mpr ⟨hwp, hpzle⟩
  have hfac (p : ℕ) (hp : p ∈ Ioc w z) :
      0 < 1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ∧
        1 ≤ (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)⁻¹ := by
    have hpR : (2 : ℝ) < p := by exact_mod_cast (show 2 < p by have := (mem_Ioc.mp hp).1; omega)
    have hs : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hi : (1 : ℝ) / ((p : ℝ) - 1) ^ 2 < 1 := by
      simpa only [one_div] using inv_lt_one_of_one_lt₀ hs
    have hpos : 0 < 1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by linarith
    refine ⟨hpos, ?_⟩
    simpa only [one_div] using (one_le_div hpos).mpr (sub_le_self 1 (by positivity))
  calc
    _ = ∏ p ∈ oddPrimesLE z \ oddPrimesLE w, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)⁻¹ :=
      prod_ratio_eq_inv_sdiff _ _ (oddPrimesLE_mono hwz) _ (ne_of_gt (twinPartialProduct_pos w))
    _ ≤ ∏ p ∈ Ioc w z, (1 - (1 : ℝ) / ((p : ℝ) - 1) ^ 2)⁻¹ :=
      prod_le_prod_of_subset_of_one_le hsub
        (fun p hp => inv_nonneg.mpr (hfac p (hsub hp)).1.le) (fun p hp _ => (hfac p hp).2)
    _ = (w : ℝ) * ((z : ℝ) - 1) / (((w : ℝ) - 1) * z) :=
      integer_twin_inverse_product w z hw hwz
    _ ≤ (w : ℝ) / ((w : ℝ) - 1) := by
      have hwR : (2 : ℝ) ≤ w := by exact_mod_cast hw
      have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hw.trans hwz
      have hw0 : (w : ℝ) ≠ 0 := by linarith
      have hwm : (0 : ℝ) < (w : ℝ) - 1 := by linarith
      have hwm0 := ne_of_gt hwm
      have hz0 : (z : ℝ) ≠ 0 := by linarith
      have heq : (w : ℝ) * ((z : ℝ) - 1) / (((w : ℝ) - 1) * z) =
          ((w : ℝ) / ((w : ℝ) - 1)) * (((z : ℝ) - 1) / z) := by field_simp
      rw [heq]
      exact mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith))

theorem fullPrimeSieveProduct_eq_euler_twin (y : ℕ) (hy : 2 ≤ y) :
    fullPrimeSieveProduct y = 2 * primeEulerProduct y * twinPartialProduct y := by
  rw [fullPrimeSieveProduct_eq, primeSieveProduct_eq 1 y (by decide) hy]
  simp [smallDivisorCorrection]

theorem primeEulerProduct_pos (y : ℕ) (hy : 2 ≤ y) : 0 < primeEulerProduct y := by
  have hl : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  rw [primeEulerProduct_eq y (by omega)]
  positivity

theorem primeEulerProduct_ratio_eq (w z : ℕ) (hw : 2 ≤ w) (hz : 2 ≤ z) :
    primeEulerProduct w / primeEulerProduct z = (Real.log z / Real.log w) *
      Real.exp (Mertens.E₃ w - Mertens.E₃ z) := by
  have hlw : Real.log (w : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < w by omega)))
  have hlz : Real.log (z : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < z by omega)))
  rw [primeEulerProduct_eq w (by omega), primeEulerProduct_eq z (by omega), Real.exp_sub]
  field_simp

theorem fullPrimeSieveProduct_ratio_le_exp (w z : ℕ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    fullPrimeSieveProduct w / fullPrimeSieveProduct z ≤
      (Real.log z / Real.log w) * Real.exp (Mertens.E₃ w - Mertens.E₃ z) *
        ((w : ℝ) / ((w : ℝ) - 1)) := by
  have hz := hw.trans hwz
  have he0 := ne_of_gt (primeEulerProduct_pos z hz)
  have ht0 := ne_of_gt (twinPartialProduct_pos z)
  calc
    _ = (primeEulerProduct w / primeEulerProduct z) * (twinPartialProduct w / twinPartialProduct z) := by
      rw [fullPrimeSieveProduct_eq_euler_twin w hw, fullPrimeSieveProduct_eq_euler_twin z hz]
      field_simp
    _ ≤ (primeEulerProduct w / primeEulerProduct z) * ((w : ℝ) / ((w : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left (twinPartialProduct_ratio_le w z hw hwz)
        (div_pos (primeEulerProduct_pos w hw) (primeEulerProduct_pos z hz)).le
    _ = _ := by rw [primeEulerProduct_ratio_eq w z hw hz]

private theorem exp_le_one_add_mul_exp {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    Real.exp t ≤ 1 + t * Real.exp T := by
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_nonneg t)
  have heq : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  rw [heq] at hm
  have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hT) ht
  nlinarith

/-- The quantitative dimension-one condition in its standard form.
One constant works for all cutoffs `2 ≤ w ≤ z` and all finite odd-prime
subsets, including the varying reduced residue sets in Chen's proof. -/
theorem sieveIntervalProduct_dimension_one :
    ∃ K : ℝ, 0 < K ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        sieveIntervalProduct P w z ≤ (1 + K / Real.log w) * (Real.log z / Real.log w) := by
  obtain ⟨c, hc⟩ := Mertens.E₃.abs_le
  let L : ℝ := |c| + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := 2 * L * Real.exp (2 * L / Real.log 2)
  let K : ℝ := A + 2 + 2 * A / Real.log 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro w z hw hwz P hP hodd
  have hwR : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hw.trans hwz
  have hwmpos : (0 : ℝ) < (w : ℝ) - 1 := by linarith
  have hlw : 0 < Real.log (w : ℝ) := Real.log_pos (by linarith)
  have hlz : 0 < Real.log (z : ℝ) := Real.log_pos (by linarith)
  have hl2w : Real.log 2 ≤ Real.log (w : ℝ) := Real.log_le_log (by norm_num) hwR
  have hlwz : Real.log (w : ℝ) ≤ Real.log (z : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast hwz)
  have hE (q : ℕ) (hq : (2 : ℝ) ≤ q) : |Mertens.E₃ q| ≤ L / Real.log q := by
    apply (hc q hq).trans
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by linarith)).le
    dsimp only [L]
    linarith [le_abs_self c]
  have hdiff : Mertens.E₃ w - Mertens.E₃ z ≤ 2 * L / Real.log w := by
    have hd := div_le_div_of_nonneg_left hL.le hlw hlwz
    have hew := hE w hwR
    have hez := hE z hzR
    calc
      _ ≤ L / Real.log w + L / Real.log w := by
        linarith [le_abs_self (Mertens.E₃ w), neg_le_abs (Mertens.E₃ z)]
      _ = _ := by ring
  have hexp : Real.exp (Mertens.E₃ w - Mertens.E₃ z) ≤ 1 + A / Real.log w := by
    have ht0 : 0 ≤ 2 * L / Real.log w := by positivity
    have htT : 2 * L / Real.log w ≤ 2 * L / Real.log 2 :=
      div_le_div_of_nonneg_left (by positivity) hlog2 hl2w
    calc
      _ ≤ Real.exp (2 * L / Real.log w) := Real.exp_le_exp.mpr hdiff
      _ ≤ 1 + (2 * L / Real.log w) * Real.exp (2 * L / Real.log 2) :=
        exp_le_one_add_mul_exp ht0 htT
      _ = _ := by dsimp only [A]; ring
  have htail : (w : ℝ) / ((w : ℝ) - 1) ≤ 1 + 2 / Real.log w := by
    have hwpos : (0 : ℝ) < w := by linarith
    have hwm : (0 : ℝ) < (w : ℝ) - 1 := by linarith
    have hlogw : Real.log (w : ℝ) ≤ w := (Real.log_le_sub_one_of_pos hwpos).trans (by linarith)
    calc
      _ = 1 + 1 / ((w : ℝ) - 1) := by field_simp; ring
      _ ≤ 1 + 2 / (w : ℝ) := by
        apply _root_.add_le_add le_rfl
        apply (div_le_div_iff₀ hwm hwpos).mpr
        linarith
      _ ≤ _ := by gcongr
  have hcross : 2 * A / (Real.log w * Real.log w) ≤ 2 * A / (Real.log 2 * Real.log w) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hlog2 hlw)
      (mul_le_mul_of_nonneg_right hl2w hlw.le)
  have hfactor : (1 + A / Real.log w) * (1 + 2 / Real.log w) ≤ 1 + K / Real.log w := by
    calc
      _ = 1 + (A + 2) / Real.log w + 2 * A / (Real.log w * Real.log w) := by ring
      _ ≤ 1 + (A + 2) / Real.log w + 2 * A / (Real.log 2 * Real.log w) := by linarith only [hcross]
      _ = _ := by dsimp only [K]; ring
  calc
    _ ≤ sieveIntervalProduct (oddPrimesLE z) w z := sieveIntervalProduct_le_full P hP hodd w z
    _ = fullPrimeSieveProduct w / fullPrimeSieveProduct z := fullPrimeSieveProduct_interval w z hwz
    _ ≤ (Real.log z / Real.log w) * Real.exp (Mertens.E₃ w - Mertens.E₃ z) *
        ((w : ℝ) / ((w : ℝ) - 1)) := fullPrimeSieveProduct_ratio_le_exp w z hw hwz
    _ ≤ (Real.log z / Real.log w) * (1 + A / Real.log w) * (1 + 2 / Real.log w) := by
      gcongr
    _ = (Real.log z / Real.log w) * ((1 + A / Real.log w) * (1 + 2 / Real.log w)) := by ring
    _ ≤ (Real.log z / Real.log w) * (1 + K / Real.log w) :=
      mul_le_mul_of_nonneg_left hfactor (div_pos hlz hlw).le
    _ = _ := by ring

theorem primeDensity_sieveProduct_dimension_one :
    ∃ K : ℝ, 0 < K ∧ ∀ w z : ℕ, 2 ≤ w → w ≤ z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        sieveProduct P primeDensity (w + 1) / sieveProduct P primeDensity (z + 1) ≤
          (1 + K / Real.log w) * (Real.log z / Real.log w) := by
  obtain ⟨K, hK, hbound⟩ := sieveIntervalProduct_dimension_one
  refine ⟨K, hK, fun w z hw hwz P hP hodd => ?_⟩
  rw [primeDensity_sieveProduct_ratio P hP hodd w z hwz]
  exact hbound w z hw hwz P hP hodd

end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/BuchstabMeasure.lean
section
open Finset Filter
open scoped Classical

namespace Chen.LinearSieve

theorem sieveProduct_succ (P : Finset ℕ) (g : ℕ → ℝ) (z : ℕ) :
    sieveProduct P g (z + 1) = sieveProduct P g z * (1 - if z ∈ P then g z else 0) := by
  simp only [sieveProduct, prod_range_succ]

/-- The exact mass at a prime step of the local density product. -/
theorem sieveProduct_sub_succ (P : Finset ℕ) (g : ℕ → ℝ) (p : ℕ) :
    sieveProduct P g p - sieveProduct P g (p + 1) =
      if p ∈ P then g p * sieveProduct P g p else 0 := by
  rw [sieveProduct_succ]
  split_ifs <;> ring

/-- Finite Buchstab mass on an arbitrary interval, in a form suitable
for subsequent partial summation against a monotone majorant. -/
theorem sum_buchstab_mass_Ico (P : Finset ℕ) (g : ℕ → ℝ)
    (w z : ℕ) (hwz : w ≤ z) :
    (∑ p ∈ Ico w z, if p ∈ P then g p * sieveProduct P g p else 0) =
      sieveProduct P g w - sieveProduct P g z := by
  induction z, hwz using Nat.le_induction with
  | base => simp
  | succ z hwz ih =>
    rw [sum_Ico_succ_top hwz, ih, ← sieveProduct_sub_succ]
    ring




end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/DensityReal.lean
section
open Finset

namespace Chen.LinearSieve

/-- The floor changes a logarithmic cutoff by at most `log 2`. -/
theorem log_floor_cutoff_bounds (t : ℝ) (ht : 2 ≤ t) :
    0 < Real.log (⌊t⌋₊ : ℝ) ∧
      Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t ∧
      Real.log t ≤ Real.log (⌊t⌋₊ : ℝ) + Real.log 2 ∧
      Real.log t ≤ 2 * Real.log (⌊t⌋₊ : ℝ) := by
  have hn : 2 ≤ ⌊t⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast ht)
  have hnR : (2 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < ⌊t⌋₊ := by linarith
  have hln := Real.log_pos (show (1 : ℝ) < ⌊t⌋₊ by linarith)
  have h2n : Real.log 2 ≤ Real.log (⌊t⌋₊ : ℝ) := Real.log_le_log (by norm_num) hnR
  have hlnt := Real.log_le_log hn0 (Nat.floor_le (show 0 ≤ t by linarith))
  have ht2n : t ≤ 2 * (⌊t⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one t
    linarith
  have hupper := Real.log_le_log (show 0 < t by linarith) ht2n
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne'] at hupper
  exact ⟨hln, hlnt, by linarith, by linarith⟩

/-- The dimension-one bound holds for all real endpoints as well.
The constant absorbs the floor error uniformly, including small cutoffs. -/
theorem primeDensity_sieveProduct_real_dimension_one :
    ∃ K : ℝ, 0 < K ∧ ∀ w z : ℝ, 2 ≤ w → w ≤ z →
      ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 2 < p) →
        sieveProduct P primeDensity (⌊w⌋₊ + 1) /
          sieveProduct P primeDensity (⌊z⌋₊ + 1) ≤
            (1 + K / Real.log w) * (Real.log z / Real.log w) := by
  obtain ⟨K, hK, hbound⟩ := primeDensity_sieveProduct_dimension_one
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨6 * K + 2 * Real.log 2, by positivity, ?_⟩
  intro w z hw hwz P hP hodd
  obtain ⟨hlm, hlmw, hwm, hw2m⟩ := log_floor_cutoff_bounds w hw
  obtain ⟨hln, hlnz, _, _⟩ := log_floor_cutoff_bounds z (hw.trans hwz)
  have hlw : 0 < Real.log w := hlm.trans_le hlmw
  have hlz : 0 < Real.log z := hln.trans_le hlnz
  have hl2w : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hKfloor : K / Real.log (⌊w⌋₊ : ℝ) ≤ 2 * K / Real.log w := by
    apply (div_le_div_iff₀ hlm hlw).mpr
    nlinarith
  have h2floor : Real.log 2 / Real.log (⌊w⌋₊ : ℝ) ≤
      2 * Real.log 2 / Real.log w := by
    apply (div_le_div_iff₀ hlm hlw).mpr
    nlinarith
  have hratio : Real.log w / Real.log (⌊w⌋₊ : ℝ) ≤
      1 + 2 * Real.log 2 / Real.log w := by
    calc
      _ ≤ (Real.log (⌊w⌋₊ : ℝ) + Real.log 2) / Real.log (⌊w⌋₊ : ℝ) :=
        div_le_div_of_nonneg_right hwm hlm.le
      _ = 1 + Real.log 2 / Real.log (⌊w⌋₊ : ℝ) := by rw [add_div, div_self hlm.ne']
      _ ≤ _ := _root_.add_le_add le_rfl h2floor
  have hcross : 4 * K * Real.log 2 / (Real.log w * Real.log w) ≤ 4 * K / Real.log w := by
    apply (div_le_div_iff₀ (mul_pos hlw hlw) hlw).mpr
    nlinarith [mul_nonneg (show 0 ≤ 4 * K * Real.log w by positivity)
      (sub_nonneg.mpr hl2w)]
  have hfactor : (1 + 2 * K / Real.log w) * (1 + 2 * Real.log 2 / Real.log w) ≤
      1 + (6 * K + 2 * Real.log 2) / Real.log w := by
    calc
      _ = 1 + (2 * K + 2 * Real.log 2) / Real.log w +
          4 * K * Real.log 2 / (Real.log w * Real.log w) := by ring
      _ ≤ 1 + (2 * K + 2 * Real.log 2) / Real.log w + 4 * K / Real.log w :=
        _root_.add_le_add le_rfl hcross
      _ = _ := by ring
  calc
    _ ≤ (1 + K / Real.log (⌊w⌋₊ : ℝ)) *
        (Real.log (⌊z⌋₊ : ℝ) / Real.log (⌊w⌋₊ : ℝ)) :=
      hbound ⌊w⌋₊ ⌊z⌋₊ ((Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hw))
        (Nat.floor_mono hwz) P hP hodd
    _ ≤ (1 + 2 * K / Real.log w) * (Real.log z / Real.log (⌊w⌋₊ : ℝ)) := by
      gcongr
    _ = (Real.log z / Real.log w) *
        ((1 + 2 * K / Real.log w) * (Real.log w / Real.log (⌊w⌋₊ : ℝ))) := by
      field_simp
    _ ≤ (Real.log z / Real.log w) *
        ((1 + 2 * K / Real.log w) * (1 + 2 * Real.log 2 / Real.log w)) := by
      apply mul_le_mul_of_nonneg_left _ (div_pos hlz hlw).le
      exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ (Real.log z / Real.log w) * (1 + (6 * K + 2 * Real.log 2) / Real.log w) :=
      mul_le_mul_of_nonneg_left hfactor (div_pos hlz hlw).le
    _ = _ := by ring

end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/WeightedBuchstab.lean
section
open Finset MeasureTheory
open scoped Classical

namespace Chen.LinearSieve

/-- The atoms of the Buchstab measure, normalized at the terminal cutoff. -/
noncomputable def buchstabCoefficient (P : Finset ℕ) (z p : ℕ) : ℝ :=
  if p ∈ P then primeDensity p *
    (sieveProduct P primeDensity p / sieveProduct P primeDensity (z + 1)) else 0

theorem sum_buchstabCoefficient_prefix (P : Finset ℕ) (z m : ℕ) :
    (∑ p ∈ Icc 0 m, buchstabCoefficient P z p) =
      (1 - sieveProduct P primeDensity (m + 1)) /
        sieveProduct P primeDensity (z + 1) := by
  have hset : Icc 0 m = Ico 0 (m + 1) := by
    ext p
    simp only [mem_Icc, mem_Ico]
    omega
  calc
    _ = (∑ p ∈ Icc 0 m, if p ∈ P then
        primeDensity p * sieveProduct P primeDensity p else 0) /
          sieveProduct P primeDensity (z + 1) := by
      rw [sum_div]
      apply sum_congr rfl
      intro p _
      unfold buchstabCoefficient
      split_ifs <;> ring
    _ = _ := by
      rw [hset, sum_buchstab_mass_Ico P primeDensity 0 (m + 1) (by omega)]
      simp [sieveProduct]

/-- Exact tail at a real cutoff, including the floor convention. -/
theorem coefficientTail_buchstab (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hodd : ∀ p ∈ P, 2 < p) (z : ℕ) (t : ℝ) :
    coefficientTail (buchstabCoefficient P z) z t =
      sieveProduct P primeDensity (⌊t⌋₊ + 1) /
        sieveProduct P primeDensity (z + 1) - 1 := by
  unfold coefficientTail
  rw [Nat.floor_natCast, sum_buchstabCoefficient_prefix, sum_buchstabCoefficient_prefix]
  have hz0 := ne_of_gt (primeDensity_sieveProduct_pos P hP hodd (z + 1))
  field_simp
  ring


/-- The continuous dimension-one majorant for the normalized prime tail. -/
noncomputable def buchstabTailMajorant (K z t : ℝ) : ℝ :=
  (1 + K / Real.log t) * (Real.log z / Real.log t) - 1

theorem continuousOn_buchstabTailMajorant (K w z : ℝ) (hw : 2 ≤ w) :
    ContinuousOn (buchstabTailMajorant K z) (Set.Icc w z) := by
  have hlog : ContinuousOn Real.log (Set.Icc w z) :=
    continuousOn_id.log (fun t ht => ne_of_gt (show 0 < id t by dsimp; linarith [ht.1]))
  have hnz : ∀ t ∈ Set.Icc w z, Real.log t ≠ 0 := by
    intro t ht
    exact ne_of_gt (Real.log_pos (by linarith [ht.1]))
  exact (continuousOn_const.add (continuousOn_const.div hlog hnz)).mul
    (continuousOn_const.div hlog hnz) |>.sub continuousOn_const


end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/BuchstabIntegral.lean
section
open Finset MeasureTheory

namespace Chen.LinearSieve

/-- The density obtained by differentiating the continuous tail bound. -/
noncomputable def buchstabDensityMajorant (K z t : ℝ) : ℝ :=
  Real.log z / (t * Real.log t ^ 2) * (1 + 2 * K / Real.log t)

theorem hasDerivAt_buchstabTailMajorant (K z t : ℝ) (ht : 1 < t) :
    HasDerivAt (buchstabTailMajorant K z) (-buchstabDensityMajorant K z t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hlog := Real.hasDerivAt_log ht0
  have hK := (hasDerivAt_const t K).fun_div hlog hlog0
  have hz := (hasDerivAt_const t (Real.log z)).fun_div hlog hlog0
  convert! ((hK.const_add 1).mul hz).sub_const 1 using 1
  dsimp [buchstabDensityMajorant]
  field_simp
  ring

theorem continuousOn_buchstabDensityMajorant (K w z : ℝ) (hw : 2 ≤ w) :
    ContinuousOn (buchstabDensityMajorant K z) (Set.Icc w z) := by
  have ht0 : ∀ t ∈ Set.Icc w z, t ≠ 0 := fun t ht => ne_of_gt (by linarith [ht.1])
  have hlog := continuousOn_id.log ht0
  have hlog0 : ∀ t ∈ Set.Icc w z, Real.log t ≠ 0 :=
    fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
  exact (continuousOn_const.div (continuousOn_id.mul (hlog.pow 2))
    (fun t ht => mul_ne_zero (ht0 t ht) (pow_ne_zero _ (hlog0 t ht)))).mul
      (continuousOn_const.add (continuousOn_const.div hlog hlog0))



end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/BuchstabError.lean
section
open Finset MeasureTheory

namespace Chen.LinearSieve

/-- The dimension-one logarithmic integration kernel. -/
noncomputable def logSieveKernel (t : ℝ) : ℝ := 1 / (t * Real.log t ^ 2)

theorem continuousOn_logSieveKernel (w z : ℝ) (hw : 2 ≤ w) :
    ContinuousOn logSieveKernel (Set.Icc w z) := by
  have ht0 : ∀ t ∈ Set.Icc w z, t ≠ 0 := fun t ht => ne_of_gt (by linarith [ht.1])
  have hlog := continuousOn_id.log ht0
  have hlog0 : ∀ t ∈ Set.Icc w z, Real.log t ≠ 0 :=
    fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
  exact continuousOn_const.div (continuousOn_id.mul (hlog.pow 2))
    (fun t ht => mul_ne_zero (ht0 t ht) (pow_ne_zero _ (hlog0 t ht)))

theorem integral_logSieveKernel (w z : ℝ) (hw : 2 ≤ w) (hwz : w ≤ z) :
    (∫ t in Set.Ioc w z, logSieveKernel t) = 1 / Real.log w - 1 / Real.log z := by
  have hderiv : ∀ t ∈ Set.uIcc w z,
      HasDerivAt (fun t => -(1 / Real.log t)) (logSieveKernel t) t := by
    intro t ht
    rw [Set.uIcc_of_le hwz] at ht
    have ht0 : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    convert! ((hasDerivAt_const t (1 : ℝ)).fun_div (Real.hasDerivAt_log ht0) hlog0).neg using 1
    dsimp [logSieveKernel]
    field_simp
    ring
  have hi : IntegrableOn logSieveKernel (Set.Icc w z) :=
    (continuousOn_logSieveKernel w z hw).integrableOn_Icc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hwz).mpr hi)
  rw [intervalIntegral.integral_of_le hwz] at h
  linarith

/-- Absorb the differentiated density correction using the logarithmic
growth bound on the weight. This retains an explicit `2 K f(z)/log w`. -/
theorem buchstab_density_error_le (K w z : ℝ) (hK : 0 ≤ K)
    (hw : 2 ≤ w) (hwz : w ≤ z) (f : ℝ → ℝ)
    (hfc : ContinuousOn f (Set.Icc w z)) (hfz : 0 ≤ f z)
    (hscale : ∀ t ∈ Set.Icc w z, f t * Real.log z ≤ f z * Real.log t) :
    K * f z / Real.log z + (∫ t in Set.Ioc w z, f t * buchstabDensityMajorant K z t) ≤
      Real.log z * (∫ t in Set.Ioc w z, f t * logSieveKernel t) + 2 * K * f z / Real.log w := by
  have hkc := continuousOn_logSieveKernel w z hw
  have hdc := continuousOn_buchstabDensityMajorant K w z hw
  have hfi : IntegrableOn (fun t => f t * buchstabDensityMajorant K z t) (Set.Icc w z) :=
    (hfc.mul hdc).integrableOn_Icc
  have hmi : IntegrableOn (fun t => Real.log z * (f t * logSieveKernel t) +
      (2 * K * f z) * logSieveKernel t) (Set.Icc w z) :=
    ((continuousOn_const.mul (hfc.mul hkc)).add (continuousOn_const.mul hkc)).integrableOn_Icc
  have hpoint : ∀ t ∈ Set.Ioc w z, f t * buchstabDensityMajorant K z t ≤
      Real.log z * (f t * logSieveKernel t) + (2 * K * f z) * logSieveKernel t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hs := mul_le_mul_of_nonneg_right (hscale t ⟨ht.1.le, ht.2⟩)
      (show 0 ≤ 2 * K / (t * Real.log t ^ 3) by positivity)
    have halgebra : f t * buchstabDensityMajorant K z t =
        Real.log z * (f t * logSieveKernel t) +
          (f t * Real.log z) * (2 * K / (t * Real.log t ^ 3)) := by
      dsimp [buchstabDensityMajorant, logSieveKernel]
      field_simp
    have halgebra' : (f z * Real.log t) * (2 * K / (t * Real.log t ^ 3)) =
        (2 * K * f z) * logSieveKernel t := by
      dsimp [logSieveKernel]
      field_simp
    rw [halgebra'] at hs
    rw [halgebra]
    exact _root_.add_le_add le_rfl hs
  have hint := setIntegral_mono_on (hfi.mono_set Set.Ioc_subset_Icc_self)
    (hmi.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc hpoint
  have hi1 : IntegrableOn (fun t => Real.log z * (f t * logSieveKernel t)) (Set.Icc w z) :=
    (continuousOn_const.mul (hfc.mul hkc)).integrableOn_Icc
  have hi2 : IntegrableOn (fun t => (2 * K * f z) * logSieveKernel t) (Set.Icc w z) :=
    (continuousOn_const.mul hkc).integrableOn_Icc
  rw [integral_add (hi1.mono_set Set.Ioc_subset_Icc_self)
    (hi2.mono_set Set.Ioc_subset_Icc_self), integral_const_mul, integral_const_mul,
    integral_logSieveKernel w z hw hwz] at hint
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hterm : 0 ≤ K * f z / Real.log z := by positivity
  have he : 2 * K * f z * (1 / Real.log w - 1 / Real.log z) =
      2 * K * f z / Real.log w - 2 * (K * f z / Real.log z) := by ring
  rw [he] at hint
  linarith


end Chen.LinearSieve
end

-- Source: https://github.com/lixiang90/chen_theorem/blob/11dcca8fc3ab340358503278c46d72aef072a6e7/formal/ChenTheorem/Lemma9/LinearSieve/BuchstabRight.lean
section
open Finset MeasureTheory Set

namespace Chen.LinearSieve

/-- Integration by parts for continuous weights with integrable right
derivatives. In particular, the weight may have a corner at a sieve cutoff. -/
theorem buchstabTailMajorant_integral_eq_of_hasDeriv_right
    (K w z : ℝ) (hw : 2 ≤ w) (hwz : w ≤ z) (f g : ℝ → ℝ)
    (hfc : ContinuousOn f (Icc w z))
    (hfd : ∀ t ∈ Ioo w z, HasDerivWithinAt f (g t) (Ioi t) t)
    (hgi : IntegrableOn g (Icc w z)) :
    f w * buchstabTailMajorant K z w +
      (∫ t in Ioc w z, g t * buchstabTailMajorant K z t) =
        K * f z / Real.log z +
          ∫ t in Ioc w z, f t * buchstabDensityMajorant K z t := by
  have hMc := continuousOn_buchstabTailMajorant K w z hw
  have hDc := continuousOn_buchstabDensityMajorant K w z hw
  have hleft := hgi.mul_continuousOn hMc isCompact_Icc
  have hright : IntegrableOn (fun t => f t * buchstabDensityMajorant K z t) (Icc w z) :=
    (hfc.mul hDc).integrableOn_Icc
  have hparts := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hwz
    (hfc.mul hMc)
    (fun t ht => (hfd t ht).mul
      (hasDerivAt_buchstabTailMajorant K z t (by linarith [ht.1])).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hwz).mpr
      (hleft.add (hfc.mul hDc.neg).integrableOn_Icc))
  have heq : (fun t => g t * buchstabTailMajorant K z t +
      f t * -buchstabDensityMajorant K z t) =
      (fun t => g t * buchstabTailMajorant K z t - f t * buchstabDensityMajorant K z t) := by
    funext t
    ring
  rw [heq, intervalIntegral.integral_of_le hwz,
    integral_sub (hleft.mono_set Ioc_subset_Icc_self)
      (hright.mono_set Ioc_subset_Icc_self)] at hparts
  have hlz : Real.log z ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hterminal : f z * buchstabTailMajorant K z z = K * f z / Real.log z := by
    simp only [buchstabTailMajorant, div_self hlz, mul_one, add_sub_cancel_left]
    ring
  dsimp only [Pi.mul_apply] at hparts
  rw [hterminal] at hparts
  linarith

/-- The same dimension-one estimate as the smooth version, now admitting
continuous piecewise smooth weights with an integrable right derivative. -/
theorem weighted_buchstab_partial_summation_of_hasDeriv_right :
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
            2 * K * f z / Real.log w := by
  obtain ⟨K, hK, hbound⟩ := primeDensity_sieveProduct_real_dimension_one
  refine ⟨K, hK, ?_⟩
  intro w z hw hwz P hP hodd f g hfc hfd hgi hf hg hscale
  have htail : ∀ t ∈ Icc w (z : ℝ),
      coefficientTail (buchstabCoefficient P z) z t ≤ buchstabTailMajorant K z t := by
    intro t ht
    rw [coefficientTail_buchstab P hP hodd]
    have hb := hbound t z (hw.trans ht.1) ht.2 P hP hodd
    simpa only [Nat.floor_natCast, buchstabTailMajorant] using sub_le_sub_right hb 1
  have hMi := hgi.mul_continuousOn (continuousOn_buchstabTailMajorant K w z hw) isCompact_Icc
  have hb := sum_mul_le_coefficientTail_majorant_of_hasDeriv_right
    (buchstabCoefficient P z) w z (by linarith) hwz f g (buchstabTailMajorant K z)
      hfc hfd hgi (hf w ⟨le_rfl, hwz⟩) hg htail hMi
  rw [buchstabTailMajorant_integral_eq_of_hasDeriv_right K w z hw hwz f g hfc hfd hgi] at hb
  simp only [Nat.floor_natCast] at hb
  exact hb.trans (buchstab_density_error_le K w z hK.le hw hwz f hfc
    (hf z ⟨hwz, le_rfl⟩) hscale)

end Chen.LinearSieve
end

section
/-! Translation between the official R3 window and shifted primes. -/

namespace A006512R3H1

open Finset Real Filter
/-- The sieved prime p in the interval translated back by 2. -/
noncomputable def primes (z : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (z^5 / 2 - 2) (z^5 - 2)).filter fun p : ℕ =>
    p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, z < q

/-- The integers counted in the reduction. -/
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
/-! The actual counting problem as an unweighted Mathlib sieve, including its
exact remainder on every odd sifting modulus. -/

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

-- Source: @William7743, https://github.com/William7743/open-math-agents/tree/6025d0a6c686b4ccc39b78daf04ec5a3f679eff6/research/oeis-a006512 (Absorb).
section
namespace ShiftedSieve

/-- Above binary exponent 24, powers of two dominate the square needed below. -/
private theorem dyadic_square_bound (t : ℕ) :
    (24 * (24 + t + 1))^2 ≤ 2^(24 + t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have step : (24 * (24 + (t + 1) + 1))^2 ≤
        (24 * (24 + t + 1))^2 * 2 := by
      have he : (24 * (24 + t + 1))^2 * 2 =
          (24 * (24 + (t + 1) + 1))^2 + (576*t^2+27648*t+330624) := by ring
      rw [he]
      omega
    calc
      _ ≤ _ := step
      _ ≤ 2^(24+t)*2 := Nat.mul_le_mul_right 2 ih
      _ = _ := by rw [← pow_succ]; congr 1

/-- The small-prime factor and the leading factor together use at most
one sixth of the dyadic exponent scale once the input is large. -/
theorem dyadic_absorb_of_ge (C : ℕ → ℕ) {m : ℕ} (hm : 2^24 ≤ m)
    (h : 4^m < m * ((2*m)^Nat.sqrt (2*m) * 4^(2*m/3) * (2*m)^(C m))) :
    m ≤ 12 * (Nat.log 2 (2*m)+1) * C m := by
  let k := Nat.log 2 (2*m)
  let s := Nat.sqrt (2*m)
  have hk : 24 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hs : 24 * (k+1) ≤ s := by
    apply Nat.le_sqrt'.mpr
    have hpow := dyadic_square_bound (k-24)
    have he : 24 + (k-24) = k := by omega
    rw [he] at hpow
    exact hpow.trans (Nat.pow_log_le_self 2 (by omega))
  have hsq : s*s ≤ 2*m := Nat.sqrt_le _
  have hs1 : 1 ≤ s := by omega
  have hbudget : 6*((k+1)+(k+1)*s) ≤ m := by
    have hmul := Nat.mul_le_mul_right s hs
    have hmul' := Nat.mul_le_mul_left (k+1) hs1
    nlinarith
  have hbase : 2*m ≤ 2^(k+1) :=
    (Nat.lt_pow_succ_log_self (by decide) (2*m)).le
  have hb0 : m ≤ 2^(k+1) := (show m ≤ 2*m by omega).trans hbase
  have hb1 : (2*m)^s ≤ 2^((k+1)*s) := by
    rw [pow_mul]
    gcongr
  have hb2 : (2*m)^(C m) ≤ 2^((k+1)*C m) := by
    rw [pow_mul]
    gcongr
  have hfour (r : ℕ) : 4^r = (2:ℕ)^(2*r) := by rw [pow_mul]; rfl
  have hupper : m*((2*m)^s*4^(2*m/3)*(2*m)^(C m)) ≤
      2^((k+1)+((k+1)*s+2*(2*m/3)+(k+1)*C m)) := by
    rw [pow_add (2:ℕ) (k+1), pow_add (2:ℕ) ((k+1)*s+2*(2*m/3)),
      pow_add (2:ℕ) ((k+1)*s), ← hfour]
    gcongr
  rw [hfour] at h
  have hexp := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (h.trans_le hupper)
  have hC : m ≤ 12 * ((k+1)*C m) := by omega
  simpa [k, Nat.mul_assoc] using hC

end ShiftedSieve
end

-- Source: @William7743, https://github.com/William7743/open-math-agents/tree/6025d0a6c686b4ccc39b78daf04ec5a3f679eff6/research/oeis-a006512 (BinomWindow).
section
/-
Adapted from Mathlib.NumberTheory.Bertrand, particularly
centralBinom_le_of_no_bertrand_prime.
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in Mathlib's LICENSE.
Original authors: Patrick Stevens, Bolton Bailey.
-/

namespace ShiftedSieve

open Nat

/-- The contribution to the central binomial coefficient from the upper half
of the prime window is bounded in terms of its prime count. -/
theorem centralBinom_le_count (m : ℕ) (hm : 2 < m) :
    m.centralBinom ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
      (2 * m) ^ (((Finset.Ioc m (2 * m)).filter Nat.Prime).card) := by
  have hmpos : 0 < m := by omega
  have hbase : 1 ≤ 2 * m := by omega
  let f (x : ℕ) := x ^ m.centralBinom.factorization x
  let S := (Finset.range (2 * m / 3 + 1)).filter Nat.Prime
  let P := (Finset.range (2 * m + 1)).filter Nat.Prime
  have hP : ∏ x ∈ P, f x = m.centralBinom := by
    refine Eq.trans ?_ m.prod_pow_factorization_centralBinom
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    simp [f, factorization_eq_zero_of_not_prime m.centralBinom h]
  have hsmall : ∏ x ∈ P.filter (· ≤ m), f x = ∏ x ∈ S, f x := by
    symm
    apply Finset.prod_subset
    · intro x hx
      obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_range] at hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, by omega⟩
    · intro x hx hn
      obtain ⟨hx, hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hp⟩ := Finset.mem_filter.mp hx
      have hcut : 2 * m < 3 * x := by
        have hx' : ¬ x < 2 * m / 3 + 1 := fun hh =>
          hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hp⟩)
        omega
      simp [f, factorization_centralBinom_of_two_mul_self_lt_three_mul hm hxm hcut]
  have hwindow : P.filter (fun x => ¬ x ≤ m) = (Finset.Ioc m (2 * m)).filter Nat.Prime := by
    ext x
    simp only [P, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hx, hp⟩, hm_lt⟩
      exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨hm_lt, hx⟩, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  rw [← hP, ← Finset.prod_filter_mul_prod_filter_not P (· ≤ m), hsmall, hwindow]
  apply mul_le_mul'
  · rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * m))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * m)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos hmpos)
      have hcard : (Finset.Icc 1 (sqrt (2 * m))).card = sqrt (2 * m) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ hbase ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => pow_factorization_choose_le (mul_pos two_pos hmpos)

end ShiftedSieve
end

-- Source: @William7743, https://github.com/William7743/open-math-agents/tree/6025d0a6c686b4ccc39b78daf04ec5a3f679eff6/research/oeis-a006512 (PrimeWindow).
section
namespace ShiftedSieve

open Finset Filter

/-- The elementary Chebyshev lower bound for the dyadic window, deduced from
the central binomial coefficient while retaining its large prime factors. -/
theorem dyadic_primes_of_ge (m : ℕ) (hm : 2^24 ≤ m) :
    m ≤ 12 * (Nat.log 2 (2*m)+1) * ((Ioc m (2*m)).filter Nat.Prime).card := by
  apply dyadic_absorb_of_ge (fun j => ((Ioc j (2*j)).filter Nat.Prime).card) hm
  exact (Nat.four_pow_lt_mul_centralBinom m (by omega)).trans_le
    (Nat.mul_le_mul_left m (centralBinom_le_count m (by omega)))

/-- The power window with the exact endpoints and numerical constants. -/
theorem fifth_window_prime_count_of_33 (z : ℕ) (hz : 33 ≤ z) :
    z^5 ≤ 216*(Nat.log 2 (z+1)+1)*
      ((Ioc (z^5/2-2) (z^5-2)).filter Nat.Prime).card := by
  let m := z^5/2-1
  let L := Nat.log 2 (z+1)+1
  have hzpos : 0 < z := by omega
  have hzp : z ≤ z^5 := by simpa using Nat.pow_le_pow_right hzpos (show 1 ≤ 5 by decide)
  have high : 33^5 ≤ z^5 := Nat.pow_le_pow_left hz 5
  have hm : 2^24 ≤ m := by dsimp [m]; omega
  have hx : z^5 ≤ 3*m := by dsimp [m]; omega
  have hin : ((Ioc m (2*m)).filter Nat.Prime) ⊆ ((Ioc (z^5/2-2) (z^5-2)).filter Nat.Prime) := by
    intro p h
    obtain ⟨w,hp⟩ := mem_filter.mp h
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp w
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [m] at *; omega, by dsimp [m] at *; omega⟩,hp⟩
  have hzle : z ≤ 2^L := (Nat.le_succ z).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (z+1)).le
  have hmle : 2*m ≤ 2^(L*5) := calc
    _ ≤ z^5 := by dsimp [m]; omega
    _ ≤ (2^L)^5 := Nat.pow_le_pow_left hzle 5
    _ = _ := (pow_mul _ _ _).symm
  have hl := Nat.log_mono_right (b := 2) hmle
  rw [Nat.log_pow (by decide)] at hl
  have hlog : Nat.log 2 (2*m)+1 ≤ 6*L := by dsimp [L] at *; omega
  have hi := dyadic_primes_of_ge m hm
  calc
    z^5 ≤ 3*m := hx
    _ ≤ 3*(12*(Nat.log 2 (2*m)+1)*((Ioc m (2*m)).filter Nat.Prime).card) :=
      Nat.mul_le_mul_left 3 hi
    _ ≤ 3*(12*(6*L)*((Ioc (z^5/2-2) (z^5-2)).filter Nat.Prime).card) := by
      gcongr
    _ = _ := by dsimp [L]; ring

theorem fifth_window_prime_count :
    ∃ c b : ℕ, 0 < c ∧ ∀ z ≥ b, z^5 ≤ c*(Nat.log 2 (z+1)+1)*
      ((Ioc (z^5/2-2) (z^5-2)).filter Nat.Prime).card :=
  ⟨216, 33, by decide, fifth_window_prime_count_of_33⟩

end ShiftedSieve
end

section
/-! Prime mass in the translated half-window, using William7743's elementary estimate.
The three source modules PrimeWindow, BinomWindow, Absorb are from commit
6025d0a6c686b4ccc39b78daf04ec5a3f679eff6 of William7743/open-math-agents. -/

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

private theorem binary_upper (z : ℕ) (hz : 2 ≤ z) :
    ((Nat.log 2 (z+1)+1 : ℕ) : ℝ) ≤ 6 * log (z : ℝ) := by
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hzlog : log 2 ≤ log (z : ℝ) := log_le_log (by norm_num) hz'
  have hpos : 0 < log 2 := log_pos (by norm_num)
  have htwo : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hrough : log (((z+1 : ℕ) : ℝ)) ≤ 2 * log (z : ℝ) := by
    calc
      _ ≤ log ((z : ℝ)^2) := by
        apply log_le_log (by positivity)
        push_cast
        nlinarith [sq_nonneg ((z:ℝ)-2)]
      _ = _ := by rw [log_pow]; norm_num
  have hh := Real.natLog_le_logb (z+1) 2
  rw [Real.logb] at hh
  push_cast
  have hquot : log (((z+1 : ℕ) : ℝ)) / log 2 ≤ 4 * log (z : ℝ) := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left htwo (show 0 ≤ 4 * log (z : ℝ) by linarith)]
  norm_num only [Nat.cast_ofNat] at hh
  linarith

theorem window_mass_lower (z : ℕ) (hz : 33 ≤ z) :
    (z : ℝ)^5 ≤ 1296 * (windowSieve (z^5/2-2) (z^5-2) z).totalMass * log (z : ℝ) := by
  let u := z^5/2-2
  let v := z^5-2
  have huv : u ≤ v := Nat.sub_le_sub_right (Nat.div_le_self _ _) _
  let X := ((windowPrimeSet u v).card : ℝ)
  have H : (z : ℝ)^5 ≤ 216 * ((Nat.log 2 (z+1)+1 : ℕ) : ℝ) * X := by
    dsimp only [X, windowPrimeSet, u, v]
    exact_mod_cast ShiftedSieve.fifth_window_prime_count_of_33 z hz
  have hx0 : 0 ≤ X := by dsimp [X]; positivity
  have hh := mul_le_mul_of_nonneg_right (binary_upper z (by omega)) hx0
  have hX : X = (windowSieve u v z).totalMass := windowPrimeSet_mass u v huv
  change _ ≤ 1296 * (windowSieve u v z).totalMass * _
  rw [← hX]
  nlinarith only [hh, H]

end A006512R3H1
end

theorem OMA.solution : OMA.R_oeis_a006512_R3_H1_R2.H4 := by
  refine ⟨Chen.LinearSieve.primeDensity_sieveProduct_dimension_one,
    Chen.LinearSieve.weighted_buchstab_partial_summation_of_hasDeriv_right, ?_⟩
  intro z hz
  exact A006512R3H1.window_mass_lower z hz
