module
public import PublicSpiralResults
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.RingTheory.Algebraic.LinearIndependent

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section


open Filter Set Topology
open Complex (I normSq)
open scoped Cardinal

namespace Spiral.Size
open OMA.R_mo_488066_R2


open OMA.S_mo_488066 (IsDrawn lineThrough circleThrough)
open OMA.S_mo_506172 (winderCurve)

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 140000

/-! First the lower bound for any compass with the phase operations. -/

theorem pi_transcendental (sc : Schanuel) : Transcendental ℚ Real.pi := by
  intro hp
  let F := (algebraicClosure ℚ ℝ).toSubfield
  have b := angular_bound sc F {Real.pi} (finite_singleton _)
    (LinearIndepOn.singleton Real.pi_ne_zero) (by
      simp only [mem_singleton_iff, forall_eq]
      exact ⟨mem_algebraicClosure_iff.mpr hp, cot_mem (by simp) (by simp)⟩)
  have h0 : Algebra.trdeg ℚ F = 0 :=
    trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic ℚ ℝ)
  have b' := b.trans h0.le
  simp at b'

theorem degree_lower (sc : Schanuel) {F : Subfield ℝ} (h : AngleClosed F) :
    ℵ₀ ≤ Algebra.trdeg ℚ F := by
  apply Cardinal.aleph0_le.mpr
  intro n
  have hp := (show elementaryAngles ≤ F from sInf_le h) pi_mem
  let g : Fin n → ℚ := fun i => (i.val : ℚ)
  have hg : Function.Injective g := fun i j hij =>
    Fin.ext (Nat.cast_injective (R := ℚ) hij)
  let f := (fun a => (Real.pi - (algebraMap ℚ ℝ) a)⁻¹) ∘ g
  have hi : LinearIndependent ℚ f :=
    (pi_transcendental sc).linearIndependent_sub_inv.comp g hg
  have b := angular_bound sc F (range f) (finite_range f) hi.linearIndepOn_id (by
    rintro _ ⟨i,rfl⟩
    have hm : f i ∈ F := by
      simp only [f, Function.comp_apply, g, map_natCast]
      exact F.inv_mem (F.sub_mem hp (natCast_mem F _))
    exact ⟨hm,cot_of_unit (unit_iff.mpr ((h.phase _).mp hm))⟩)
  rwa [ncard_range_of_injective hi.injective,Nat.card_fin] at b

theorem degree_upper (F : Type) [Field F] [Algebra ℚ F] [Countable F] :
    Algebra.trdeg ℚ F ≤ ℵ₀ := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ F
  rw [← hs.cardinalMk_eq_trdeg]
  exact Cardinal.mk_le_aleph0

theorem compass_degree (sc : Schanuel) (E : Compass)
    (h : AngleClosed E.reals) (hc : {z | E.made z}.Countable) :
    Algebra.trdeg ℚ E.reals = ℵ₀ ∧ Algebra.trdeg ℚ E.points = ℵ₀ := by
  have : Countable E.points := hc.to_subtype
  let g : E.reals →ₐ[ℚ] E.points :=
    ((Complex.ofRealHom.comp E.reals.subtype).codRestrict E.points (fun x => x.property)).toRatAlgHom
  have b := trdeg_le_of_injective g g.injective
  exact ⟨le_antisymm (b.trans (degree_upper _)) (degree_lower sc h),
    le_antisymm (degree_upper _) ((degree_lower sc h).trans b)⟩

/-! The upper bound uses real analysis and countability only. -/

theorem isolated {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    {s : Set X} (h : ∀ x ∈ s, ∀ᶠ y in 𝓝[≠] x, y ∉ s) :
    s.Countable := by
  apply IsLindelof.of_coe.countable_of_isDiscrete
  exact isDiscrete_iff_nhdsNE.mpr (fun x hx =>
    (disjoint_principal_right.mpr (show sᶜ ∈ 𝓝[≠] x from h x hx)).eq_bot)

theorem equalizer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (h : f ≠ g) : {t | f t = g t}.Countable := by
  apply isolated
  intro t _
  by_contra hn
  exact h (hf.eq_of_frequently_eq hg (show ∃ᶠ s in 𝓝[≠] t, f s = g s from hn))

variable {a b c d : ℂ} {S T : Set ℂ}

theorem unit_zero : unit 0 = 1 := by simp [unit]
theorem unit_quarter : unit (Real.pi / 2) = I := by
  simp [unit, Complex.exp_pi_div_two_mul_I]
theorem unit_cycle (t : ℝ) : unit (t + 2 * Real.pi) = unit t := by
  unfold unit
  push_cast
  rw [add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

theorem analytic_unit (t : ℝ) : AnalyticAt ℝ unit t := by
  have hi : AnalyticAt ℝ (fun y : ℝ => (y : ℂ) * I) t :=
    (Complex.ofRealCLM.analyticAt t).fun_mul analyticAt_const
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp hi

theorem analytic_wind (a b : ℂ) : AnalyticOnNhd ℝ (wind a b) univ := by
  intro t _
  exact analyticAt_const.fun_add ((analyticAt_const.fun_mul
    (analyticAt_const.fun_sub ((Complex.ofRealCLM.analyticAt t).fun_mul
      analyticAt_const))).fun_mul (analytic_unit t))

theorem deriv_wind (a b : ℂ) (t : ℝ) :
    HasDerivAt (wind a b) ((b-a) * t * unit t) t := by
  have hr : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 t := by
    have e := Complex.ofRealCLM.hasDerivAt (x := t)
    rw [Complex.ofRealCLM_apply,Complex.ofReal_one] at e
    exact e
  have hi : HasDerivAt (fun y : ℝ => (y : ℂ) * I) I t := by
    simpa using hr.mul_const I
  have hu : HasDerivAt unit (unit t * I) t := hi.cexp
  have hd := ((((hi.const_sub 1).const_mul (b-a)).mul hu).const_add a)
  have e : (b-a) * t * unit t = (b-a) * (-I) * unit t +
      (b-a) * (1 - t * I) * (unit t * I) := by
    linear_combination (b-a) * (t : ℂ) * unit t * Complex.I_sq
  rw [e]
  exact hd

/-! Ordinary curves are analytic images and analytic zero sets. -/

theorem ordinary_image (hab : a ≠ b) (hS : IsDrawn a b S) :
    ∃ f : ℝ → ℂ, AnalyticOnNhd ℝ f univ ∧ S = range f := by
  rcases hS with rfl | rfl
  · refine ⟨fun t => a + t * (b - a), fun t _ =>
      analyticAt_const.fun_add ((Complex.ofRealCLM.analyticAt t).fun_mul analyticAt_const),?_⟩
    ext z
    exact exists_congr (fun _ => eq_comm)
  · refine ⟨fun t => a + (b-a) * unit t,fun t _ =>
      analyticAt_const.fun_add (analyticAt_const.fun_mul (analytic_unit t)),?_⟩
    have h : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
    ext z
    change dist z a = dist b a ↔ ∃ t : ℝ, a + (b-a) * unit t = z
    rw [dist_eq_norm,dist_eq_norm]
    constructor
    · intro hz
      obtain ⟨t,ht⟩ := (Complex.norm_eq_one_iff ((z-a)/(b-a))).mp
        (by rw [norm_div,hz,div_self (norm_ne_zero_iff.mpr h)])
      refine ⟨t,?_⟩
      rw [unit,ht,mul_div_cancel₀ _ h]
      ring
    · rintro ⟨t,rfl⟩
      rw [add_sub_cancel_left,norm_mul,(Complex.norm_eq_one_iff (unit t)).mpr ⟨t,rfl⟩,mul_one]

theorem analytic_ordinary {f : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f univ)
    (hab : a ≠ b) (hS : IsDrawn a b S) (hne : ¬ range f ⊆ S) :
    (range f ∩ S).Countable := by
  suffices h : {t | f t ∈ S}.Countable by
    apply (h.image f).mono
    rintro _ ⟨⟨t,rfl⟩,ht⟩
    exact ⟨t,ht,rfl⟩
  have aux (g h : ℝ → ℝ) (hg : AnalyticOnNhd ℝ g univ)
      (hh : AnalyticOnNhd ℝ h univ) (he : ∀ t, f t ∈ S ↔ g t = h t) :
      {t | f t ∈ S}.Countable := by
    simp only [he]
    apply equalizer hg hh
    intro eq
    apply hne
    rintro _ ⟨t,rfl⟩
    exact (he t).mpr (congrFun eq t)
  have hr (t : ℝ) : AnalyticAt ℝ (fun s => (f s).re) t :=
    (Complex.reCLM.analyticAt _).comp (hf t (mem_univ _))
  have hi (t : ℝ) : AnalyticAt ℝ (fun s => (f s).im) t :=
    (Complex.imCLM.analyticAt _).comp (hf t (mem_univ _))
  have hl (u v t : ℝ) : AnalyticAt ℝ (fun s => u * (f s).re + v * (f s).im) t :=
    (analyticAt_const.fun_mul (hr t)).fun_add (analyticAt_const.fun_mul (hi t))
  rcases equations ⊤ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ hab hS with
    ⟨u,v,w,_,_,_,_,e⟩ | ⟨u,v,w,_,_,_,e⟩
  · exact aux _ _ (fun t _ => hl u v t) (fun _ _ => analyticAt_const (v := w))
      (fun _ => e _)
  · exact aux _ _ (fun t _ => ((hr t).fun_pow 2).fun_add ((hi t).fun_pow 2))
      (fun t _ => (hl u v t).fun_add (analyticAt_const (v := w))) (fun _ => e _)

theorem ordinary_pair (hab : a ≠ b) (hcd : c ≠ d)
    (hS : IsDrawn a b S) (hT : IsDrawn c d T) (hne : S ≠ T) :
    (S ∩ T).Countable := by
  by_cases h : S ⊆ T
  · have hn : ¬ T ⊆ S := fun h' => hne (Subset.antisymm h h')
    obtain ⟨f,hf,rfl⟩ := ordinary_image hcd hT
    rw [inter_comm]
    exact analytic_ordinary hf hab hS hn
  · obtain ⟨f,hf,rfl⟩ := ordinary_image hab hS
    exact analytic_ordinary hf hcd hT h

/-- A full turn displaces the point in two independent directions.
The argument works for both instruments, including a translated winder. -/
theorem rotating {f : ℝ → ℂ} {B : ℂ} (hB : B ≠ 0)
    (hf : ∀ t : ℝ, f (t + 2 * Real.pi) = f t + B * unit t)
    (hab : a ≠ b) (hS : IsDrawn a b S) : ¬ range f ⊆ S := by
  intro h
  have hall (t : ℝ) := h (mem_range_self (f := f) t)
  rcases equations ⊤ ⟨trivial,trivial⟩ ⟨trivial,trivial⟩ hab hS with
    ⟨u,v,w,_,_,_,huv,e⟩ | ⟨u,v,w,_,_,_,e⟩
  · have dif (t : ℝ) : u * (B * unit t).re + v * (B * unit t).im = 0 := by
      have h' := (e _).mp (hall (t + 2 * Real.pi))
      rw [hf,Complex.add_re,Complex.add_im] at h'
      linear_combination h' - (e (f t)).mp (hall t)
    have hx := dif 0
    have hy := dif (Real.pi / 2)
    rw [unit_zero,mul_one] at hx
    rw [unit_quarter,Complex.mul_I_re,Complex.mul_I_im] at hy
    have hzero : (u - (v : ℂ) * I) * B = 0 := by
      apply Complex.ext
      · simp [Complex.mul_re]
        linear_combination hx
      · simp [Complex.mul_im]
        linear_combination -hy
    have he := (mul_eq_zero.mp hzero).resolve_right hB
    rcases huv with hu | hv
    · exact hu (by simpa using congrArg Complex.re he)
    · exact hv (by simpa using congrArg Complex.im he)
  · have h0 := (e _).mp (hall 0)
    have h1 := (e _).mp (hall (0 + 2 * Real.pi))
    have h2 := (e _).mp (hall (0 + 2 * Real.pi + 2 * Real.pi))
    rw [hf,unit_zero,mul_one] at h1
    rw [hf,unit_cycle,hf,unit_zero,mul_one] at h2
    simp only [Complex.add_re,Complex.add_im] at h1 h2
    have hq : normSq B = 0 := by
      rw [Complex.normSq_apply]
      linear_combination (h2 - 2*h1 + h0)/2
    exact hB (Complex.normSq_eq_zero.mp hq)

theorem wind_range (a b : ℂ) : winderCurve a b = range (wind a b) := by
  ext z
  rw [wind_iff]
  exact exists_congr (fun _ => eq_comm)

theorem wind_ordinary (hab : a ≠ b) (hcd : c ≠ d) (hS : IsDrawn c d S) :
    (winderCurve a b ∩ S).Countable := by
  rw [wind_range]
  apply analytic_ordinary (analytic_wind a b) hcd hS
  refine rotating (B := -((b-a) * (2 * Real.pi) * I)) ?_ ?_ hcd hS
  · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hab))
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) Complex.I_ne_zero)
  · intro t
    unfold wind arm
    rw [unit_cycle]
    push_cast
    ring

theorem spiral_ordinary (hab : a ≠ b) (hS : IsDrawn a b S) :
    (OMA.S_mo_116925.spiral ∩ S).Countable := by
  let f : ℝ → ℂ := fun t => t * unit t
  have hsub : OMA.S_mo_116925.spiral ⊆ range f := by
    rintro _ ⟨t,_,rfl⟩
    exact mem_range_self (f := f) t
  have hf : AnalyticOnNhd ℝ f univ :=
    fun t _ => (Complex.ofRealCLM.analyticAt t).fun_mul (analytic_unit t)
  apply Countable.mono (inter_subset_inter hsub (Subset.refl S))
  apply analytic_ordinary hf hab hS
  refine rotating (B := 2 * Real.pi)
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) ?_ hab hS
  intro t
  unfold f
  rw [unit_cycle]
  push_cast
  ring

/-! Two winders. Count the transverse pairs in the parameter plane. -/

theorem transverse {f g : ℝ → ℂ} {x y : ℝ} {u v : ℂ}
    (hf : HasDerivAt f u x) (hg : HasDerivAt g v y)
    (hind : ∀ r s : ℝ, r • u = s • v → r = 0 ∧ s = 0) :
    ∀ᶠ p : ℝ × ℝ in 𝓝[≠] (x,y), f p.1 ≠ g p.2 := by
  let D : (ℝ × ℝ) →L[ℝ] ℂ :=
    ((ContinuousLinearMap.toSpanSingleton ℝ u).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) -
    ((ContinuousLinearMap.toSpanSingleton ℝ v).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hd : HasFDerivAt (fun p : ℝ × ℝ => f p.1 - g p.2) D (x,y) :=
    (hf.hasFDerivAt.comp (x,y) hasFDerivAt_fst).sub
      (hg.hasFDerivAt.comp (x,y) hasFDerivAt_snd)
  have hinj : Function.Injective D.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro p hp
    have e : p.1 • u - p.2 • v = 0 := hp
    obtain ⟨h1,h2⟩ := hind _ _ (sub_eq_zero.mp e)
    exact (Submodule.mem_bot ℝ).mpr (Prod.ext h1 h2)
  obtain ⟨K,_,hK⟩ := D.toLinearMap.injective_iff_antilipschitz.mp hinj
  filter_upwards [hd.eventually_ne (c := 0) ⟨K,hK⟩] with p hp
  exact sub_ne_zero.mp hp

theorem independent {x y : ℝ} {B D : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hD : D ≠ 0)
    (hi : (B / D * unit (x-y)).im ≠ 0)
    (r s : ℝ) (h : r • (B * x * unit x) = s • (D * y * unit y)) :
    r = 0 ∧ s = 0 := by
  rw [Complex.real_smul,Complex.real_smul] at h
  have eq : ((r * x : ℝ) : ℂ) * (B / D * unit (x-y)) = ((s*y : ℝ) : ℂ) := by
    rw [unit_sub,Complex.ofReal_mul,Complex.ofReal_mul]
    have he := unit_ne y
    field_simp
    linear_combination h
  have him := congrArg Complex.im eq
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    Complex.ofReal_im] at him
  have hr := (mul_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hi)).resolve_right hx
  have hs : s * y = 0 := by simpa [hr] using eq.symm
  exact ⟨hr,(mul_eq_zero.mp hs).resolve_right hy⟩

def parallel (w : ℂ) : Set ℝ := {t | (w * unit t).im = 0}

theorem parallel_count {w : ℂ} (hw : w ≠ 0) : (parallel w).Countable := by
  let f : ℝ → ℝ := fun t => (w * unit t).im
  have hf : AnalyticOnNhd ℝ f univ := fun t _ =>
    (Complex.imCLM.analyticAt _).comp ((analyticAt_const (v := w)).fun_mul (analytic_unit t))
  apply equalizer hf (fun _ _ => analyticAt_const (v := 0))
  intro h
  have h0 : (w * unit 0).im = 0 := congrFun h 0
  have h1 : (w * unit (Real.pi / 2)).im = 0 := congrFun h (Real.pi / 2)
  rw [unit_zero,mul_one] at h0
  rw [unit_quarter,Complex.mul_I_im] at h1
  exact hw (Complex.ext h1 h0)

theorem shifted (hne : winderCurve a b ≠ winderCurve c d) (u : ℝ) :
    {t | wind a b t = wind c d (t-u)}.Countable := by
  have hg : AnalyticOnNhd ℝ (fun t => wind c d (t-u)) univ := fun t _ =>
    (analytic_wind c d (t-u) (mem_univ _)).comp (f := fun s : ℝ => s-u)
      (analyticAt_id.fun_sub analyticAt_const)
  apply equalizer (analytic_wind a b) hg
  intro h
  apply hne
  rw [wind_range,wind_range,h]
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t-u,rfl⟩
  · rintro ⟨s,rfl⟩
    exact ⟨s+u,by simp⟩

theorem wind_pair (hab : a ≠ b) (hcd : c ≠ d)
    (hne : winderCurve a b ≠ winderCurve c d) :
    (winderCurve a b ∩ winderCurve c d).Countable := by
  let w := (b-a)/(d-c)
  have hd := sub_ne_zero.mpr (Ne.symm hcd)
  have hw : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) hd
  let U : Set (ℝ × ℝ) := {p | wind a b p.1 = wind c d p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
    p.1-p.2 ∉ parallel w}
  have hu : U.Countable := by
    apply isolated
    rintro ⟨x,y⟩ ⟨_,hx,hy,hxy⟩
    have ht := transverse (deriv_wind a b x) (deriv_wind c d y)
      (independent hx hy hd hxy)
    filter_upwards [ht] with p hp
    exact fun h => hp h.1
  let V := ⋃ u ∈ parallel w, {t | wind a b t = wind c d (t-u)}
  have hv : V.Countable := (parallel_count hw).biUnion (fun u _ => shifted hne u)
  apply ((hu.image (fun p => wind a b p.1)).union ((hv.image (wind a b)).union
    ((countable_singleton (wind a b 0)).union (countable_singleton (wind c d 0))))).mono
  rintro z ⟨hz,hz'⟩
  obtain ⟨x,rfl⟩ := wind_iff.mp hz
  obtain ⟨y,he⟩ := wind_iff.mp hz'
  by_cases hx : x = 0
  · exact Or.inr (Or.inr (Or.inl (by rw [hx]; rfl)))
  by_cases hy : y = 0
  · exact Or.inr (Or.inr (Or.inr (by rw [he,hy]; rfl)))
  by_cases hxy : x-y ∈ parallel w
  · refine Or.inr (Or.inl ⟨x,mem_iUnion₂.mpr ⟨x-y,hxy,?_⟩,rfl⟩)
    change wind a b x = wind c d (x-(x-y))
    rwa [sub_sub_cancel]
  · exact Or.inl ⟨(x,y),⟨he,hx,hy,hxy⟩,rfl⟩

theorem drawing_pair (hab : a ≠ b) (hcd : c ≠ d)
    (hs : OMA.S_mo_506172.IsDrawn a b S) (ht : OMA.S_mo_506172.IsDrawn c d T)
    (hne : S ≠ T) : (S ∩ T).Countable := by
  have hh {x y : ℂ} {U : Set ℂ} (h : OMA.S_mo_506172.IsDrawn x y U) :
      IsDrawn x y U ∨ U = winderCurve x y := or_assoc.mpr h
  rcases hh hs with hS | rfl <;> rcases hh ht with hT | rfl
  · exact ordinary_pair hab hcd hS hT hne
  · rw [inter_comm]
    exact wind_ordinary hcd hab hS
  · exact wind_ordinary hab hcd hT
  · exact wind_pair hab hcd hne

/-! Close a countable set under valid drawing operations, one layer at a time. -/

def drawings (A : Set ℂ) : Set (Set ℂ) :=
  {S | ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ OMA.S_mo_506172.IsDrawn a b S}

def basics (A : Set ℂ) : Set (Set ℂ) :=
  {S | ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ IsDrawn a b S}

theorem ordinary_as_drawing (hs : IsDrawn a b S) :
    OMA.S_mo_506172.IsDrawn a b S := by
  rcases hs with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem drawings_count {A : Set ℂ} (h : A.Countable) : (drawings A).Countable := by
  apply ((h.image2 h lineThrough).union ((h.image2 h circleThrough).union
    (h.image2 h winderCurve))).mono
  rintro S ⟨a,ha,b,hb,_,rfl | rfl | rfl⟩
  · exact Or.inl ⟨a,ha,b,hb,rfl⟩
  · exact Or.inr (Or.inl ⟨a,ha,b,hb,rfl⟩)
  · exact Or.inr (Or.inr ⟨a,ha,b,hb,rfl⟩)

theorem basics_count {A : Set ℂ} (h : A.Countable) : (basics A).Countable := by
  apply (drawings_count h).mono
  rintro S ⟨a,ha,b,hb,hne,hs⟩
  exact ⟨a,ha,b,hb,hne,ordinary_as_drawing hs⟩

def extend (A : Set ℂ) : Set ℂ :=
  A ∪ ((⋃ S ∈ drawings A, ⋃ T ∈ drawings A, {z | S ≠ T ∧ z ∈ S ∧ z ∈ T}) ∪
    ⋃ S ∈ basics A, OMA.S_mo_116925.spiral ∩ S)

theorem extend_count {A : Set ℂ} (h : A.Countable) : (extend A).Countable := by
  refine h.union (Countable.union ?_ ?_)
  · apply (drawings_count h).biUnion
    rintro S ⟨a,_,b,_,hab,hs⟩
    apply (drawings_count h).biUnion
    rintro T ⟨c,_,d,_,hcd,ht⟩
    by_cases hne : S ≠ T
    · exact (drawing_pair hab hcd hs ht hne).mono (fun _ hz => hz.2)
    · simp [not_ne_iff.mp hne]
  · apply (basics_count h).biUnion
    rintro S ⟨a,_,b,_,hab,hs⟩
    exact spiral_ordinary hab hs

def layer : ℕ → Set ℂ
  | 0 => {0,1}
  | n+1 => extend (layer n)

theorem layer_count (n : ℕ) : (layer n).Countable := by
  induction n with
  | zero => simp [layer]
  | succ n ih => exact extend_count ih

theorem layers : Monotone layer :=
  monotone_nat_of_le_succ (fun _ _ h => Or.inl h)

def attainable := ⋃ n, layer n

theorem attainable_count : attainable.Countable := countable_iUnion layer_count

theorem join_pair (ha : a ∈ attainable) (hb : b ∈ attainable) :
    ∃ n, a ∈ layer n ∧ b ∈ layer n := by
  obtain ⟨m,hm⟩ := mem_iUnion.mp ha
  obtain ⟨n,hn⟩ := mem_iUnion.mp hb
  exact ⟨max m n,layers (le_max_left m n) hm,layers (le_max_right m n) hn⟩

theorem close_pair {z : ℂ} (ha : a ∈ attainable) (hb : b ∈ attainable)
    (hc : c ∈ attainable) (hd : d ∈ attainable) (hab : a ≠ b) (hcd : c ≠ d)
    (hs : OMA.S_mo_506172.IsDrawn a b S) (ht : OMA.S_mo_506172.IsDrawn c d T)
    (hne : S ≠ T) (hz : z ∈ S) (hw : z ∈ T) : z ∈ attainable := by
  obtain ⟨m,ham,hbm⟩ := join_pair ha hb
  obtain ⟨n,hcn,hdn⟩ := join_pair hc hd
  have p := layers (le_max_left m n)
  have q := layers (le_max_right m n)
  have hS : S ∈ drawings (layer (max m n)) := ⟨a,p ham,b,p hbm,hab,hs⟩
  have hT : T ∈ drawings (layer (max m n)) := ⟨c,q hcn,d,q hdn,hcd,ht⟩
  refine mem_iUnion.mpr ⟨max m n + 1,Or.inr (Or.inl ?_)⟩
  exact mem_iUnion₂.mpr ⟨S,hS,mem_iUnion₂.mpr ⟨T,hT,hne,hz,hw⟩⟩

theorem wind_sub : {z | OMA.S_mo_506172.Constructible z} ⊆ attainable := by
  intro z hz
  change OMA.S_mo_506172.Constructible z at hz
  induction hz with
  | zero => exact mem_iUnion.mpr ⟨0,by simp [layer]⟩
  | one => exact mem_iUnion.mpr ⟨0,by simp [layer]⟩
  | @inter a b c d z S T _ _ _ _ hab hcd hs ht hne hz hw ia ib ic id' =>
    exact close_pair ia ib ic id' hab hcd hs ht hne hz hw

theorem spiral_sub : {z | OMA.S_mo_116925.Constructible z} ⊆ attainable := by
  intro z hz
  change OMA.S_mo_116925.Constructible z at hz
  induction hz with
  | zero => exact mem_iUnion.mpr ⟨0,by simp [layer]⟩
  | one => exact mem_iUnion.mpr ⟨0,by simp [layer]⟩
  | @inter a b c d z S T _ _ _ _ hab hcd hs ht hne hz hw ia ib ic id' =>
    exact close_pair ia ib ic id' hab hcd (ordinary_as_drawing hs)
      (ordinary_as_drawing ht) hne hz hw
  | @spiral_inter a b z S _ _ hab hs hz hw ia ib =>
    obtain ⟨m,ha,hb⟩ := join_pair ia ib
    refine mem_iUnion.mpr ⟨m+1,Or.inr (Or.inr ?_)⟩
    exact mem_iUnion₂.mpr ⟨S,⟨a,ha,b,hb,hab,hs⟩,hw,hz⟩

theorem wind_count : {z | OMA.S_mo_506172.Constructible z}.Countable :=
  attainable_count.mono wind_sub

theorem spiral_count : {z | OMA.S_mo_116925.Constructible z}.Countable :=
  attainable_count.mono spiral_sub

theorem spiral_degree (sc : Schanuel) :
    Algebra.trdeg ℚ spiralCompass.reals = ℵ₀ ∧ Algebra.trdeg ℚ spiralCompass.points = ℵ₀ :=
  compass_degree sc spiralCompass spiral_angles spiral_count

theorem winder_degree (sc : Schanuel) :
    Algebra.trdeg ℚ winderCompass.reals = ℵ₀ ∧ Algebra.trdeg ℚ winderCompass.points = ℵ₀ :=
  compass_degree sc winderCompass winder_angles wind_count

#print axioms wind_count
#print axioms spiral_count
#print axioms spiral_degree
#print axioms winder_degree

/-- A countable compass field containing the two point sets.
No assertion of closure under intersections of a winder with a spiral is needed. -/
def upper : Compass where
  made z := z ∈ attainable
  zero := mem_iUnion.mpr ⟨0,by simp [layer]⟩
  one := mem_iUnion.mpr ⟨0,by simp [layer]⟩
  inter := by
    intro a b c d z S T ha hb hc hd hab hcd hs ht hne hz hw
    exact close_pair ha hb hc hd hab hcd (ordinary_as_drawing hs)
      (ordinary_as_drawing ht) hne hz hw

theorem degree_mono {F K : Subfield ℂ} (h : F ≤ K) :
    Algebra.trdeg ℚ F ≤ Algebra.trdeg ℚ K :=
  trdeg_le_of_injective (Subfield.inclusion h).toRatAlgHom
    (Subfield.inclusion h).toRatAlgHom.injective

theorem upper_count : Countable upper.points := attainable_count.to_subtype

theorem common : complexField elementaryAngles ≤ spiralCompass.points ⊓ winderCompass.points :=
  fun _ h => elementary_common h

theorem upper_bound : spiralCompass.points ⊔ winderCompass.points ≤ upper.points :=
  sup_le spiral_sub wind_sub

theorem interval_degree (sc : Schanuel) (F : Subfield ℂ)
    (h : complexField elementaryAngles ≤ F) (k : F ≤ upper.points) :
    Algebra.trdeg ℚ F = ℵ₀ := by
  have : Countable upper.points := upper_count
  apply le_antisymm ((degree_mono k).trans (degree_upper _))
  let g : elementaryAngles →ₐ[ℚ] F :=
    ((Complex.ofRealHom.comp elementaryAngles.subtype).codRestrict F
      (fun x => h (Pt.real x.property))).toRatAlgHom
  exact (degree_lower sc elementary_closed).trans (trdeg_le_of_injective g g.injective)

/-- This includes both extremes and needs no equality conjecture for the intersection. -/
theorem common_degrees (sc : Schanuel) :
    Algebra.trdeg ℚ elementaryAngles = ℵ₀ ∧
    Algebra.trdeg ℚ (complexField elementaryAngles) = ℵ₀ ∧
    Algebra.trdeg ℚ (spiralCompass.points ⊓ winderCompass.points : Subfield ℂ) = ℵ₀ ∧
    Algebra.trdeg ℚ (spiralCompass.points ⊔ winderCompass.points : Subfield ℂ) = ℵ₀ := by
  have h : spiralCompass.points ⊓ winderCompass.points ≤ upper.points :=
    inf_le_left.trans (le_sup_left.trans upper_bound)
  let g := (Subfield.inclusion (show elementaryAngles ≤ spiralCompass.reals from
    sInf_le spiral_angles)).toRatAlgHom
  have e := (trdeg_le_of_injective g g.injective).trans (spiral_degree sc).1.le
  exact ⟨le_antisymm e (degree_lower sc elementary_closed),
    interval_degree sc _ le_rfl (common.trans h),
    interval_degree sc _ common h,
    interval_degree sc _ (common.trans (inf_le_left.trans le_sup_left)) upper_bound⟩

#print axioms upper_count
#print axioms common_degrees

/-- In the original question, lengths are nonnegative. The signed length field
is exactly the real coordinate field, for either instrument. -/
theorem lengths (E : Compass) (x : ℝ) :
    (∃ a b, E.made a ∧ E.made b ∧ dist a b = x) ↔ 0 ≤ x ∧ x ∈ E.reals := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    refine ⟨dist_nonneg,?_⟩
    have hp : Pt E.reals (a-b) :=
      ⟨E.project_re (E.sub ha hb),E.project_im (E.sub ha hb)⟩
    have ht := E.sqrt hp.sq
    rwa [Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _),← dist_eq_norm] at ht
  · rintro ⟨hx,h⟩
    exact ⟨x,0,h,E.zero,by simp [abs_of_nonneg hx]⟩

theorem signed_lengths (E : Compass) (x : ℝ) :
    x ∈ E.reals ↔ ∃ a b, E.made a ∧ E.made b ∧ dist a b = |x| := by
  rw [lengths,and_iff_right (abs_nonneg x)]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_mem_iff]

#print axioms signed_lengths

end Spiral.Size
