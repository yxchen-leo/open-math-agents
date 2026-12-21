import OMAReductions.R_mo_514693_R1
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

-- Problem: Positive definite Laurent matrices have a rectangular polynomial factor
-- Credit: @yxchen-leo
-- Source: https://mathoverflow.net/questions/514693
-- Source: https://lefttosolve.com/p/mo-514693
-- Source: https://arxiv.org/abs/0903.3639

/-!
# Rectangular factorization in any number of variables

This proves the strict-positive factorization step formulated by @para1lel.
For the known theorem see Dritschel and Rovnyak, The Operator Fejér–Riesz
Theorem, Theorem 5.1. The argument below uses finite sums throughout.

For a box of exponents, each difference a occurs with a different
multiplicity. Divide each Fourier coefficient by the multiplicity relative
to the box volume. Compactness gives a single sufficiently large box for
which this corrected polynomial is positive at every point of the torus.

A finite family of points integrates exactly the characters needed for
this calculation. At each point factor the corrected positive matrix,
multiply its rows by a polynomial with the corresponding phases, and
stack all the rows. Character cancellation isolates each desired
coefficient. The multiplicity from the box cancels its correction.
-/

open OMA.S_mo_514693
open scoped ComplexOrder BigOperators
open Filter Topology
noncomputable section
namespace RectLaurent

variable {d s : ℕ}
abbrev Power (d : ℕ) := Fin d → ℤ
abbrev Point (d : ℕ) := Fin d → ℂ
def OnCircle (z : Point d) : Prop := ∀ i, Complex.normSq (z i) = 1
def charAt (z : Point d) (a : Power d) : ℂ := ∏ i, z i ^ a i
lemma pt_ne {z : Point d} (hz : OnCircle z) (i : Fin d) : z i ≠ 0 := by
  intro h
  have e := hz i
  simp [h] at e

lemma charAt_zero (z : Point d) : charAt z 0 = 1 := by simp [charAt]

lemma charAt_add {z : Point d} (hz : OnCircle z) (a b : Power d) :
    charAt z (a + b) = charAt z a * charAt z b := by
  simp only [charAt, Pi.add_apply, zpow_add₀ (pt_ne hz _), Finset.prod_mul_distrib]

lemma charAt_mul (z w : Point d) (a : Power d) :
    charAt (z * w) a = charAt z a * charAt w a := by
  simp only [charAt, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

lemma onCircle_mul {z w : Point d} (hz : OnCircle z) (hw : OnCircle w) :
    OnCircle (z * w) := by
  intro j
  rw [Pi.mul_apply, map_mul, hz, hw, one_mul]

lemma star_charAt {z : Point d} (hz : OnCircle z) (a : Power d) :
    star (charAt z a) = charAt z (-a) := by
  rw [charAt, star_prod]
  apply Finset.prod_congr rfl
  intro i _
  have h : star (z i) = (z i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm, Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  simp only [star_zpow₀, h, inv_zpow, Pi.neg_apply, zpow_neg]

lemma get_step {a : Power d} (ha : a ≠ 0) :
    ∃ z : Point d, OnCircle z ∧ charAt z a = -1 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have hc : (a i : ℂ) ≠ 0 := by exact_mod_cast hi
  let r : ℝ := Real.pi / (a i : ℝ)
  let w := Complex.exp (r * Complex.I)
  have hw : Complex.normSq w = 1 := by
    simp [Complex.normSq_eq_norm_sq, w, Complex.norm_exp]
  have hw' : w ^ (a i) = -1 := by
    rw [show w = Complex.exp (r * Complex.I) from rfl, ← Complex.exp_int_mul,
      ← mul_assoc, show (a i : ℂ) * r = Real.pi by
        unfold r
        rw [Complex.ofReal_div, Complex.ofReal_intCast]
        field_simp, Complex.exp_pi_mul_I]
  refine ⟨fun j => if j = i then w else 1, ?_, ?_⟩
  · intro j
    by_cases he : j = i <;> simp [he, hw]
  · rw [charAt, Finset.prod_eq_single i]
    · simpa using hw'
    · intro j _ hj
      simp [hj]
    · simp

/-- Double the sample for each nonzero frequency. A phase shift cancels its average. -/
lemma moments (K : Finset (Power d)) :
    ∃ (L : Type) (_ : Fintype L) (_ : Nonempty L) (z : L → Point d),
      (∀ l, OnCircle (z l)) ∧
      ∀ k ∈ K, k ≠ 0 → ∑ l, charAt (z l) k = 0 := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, inferInstance, fun _ _ => 1,
                     by intro l i; simp, by simp⟩
  | @insert a K _ ih =>
    obtain ⟨L, fL, nL, z, hz, h⟩ := ih
    by_cases ha : a = 0
    · refine ⟨L, fL, nL, z, hz, fun k hk hne => h k ?_ hne⟩
      exact (Finset.mem_insert.mp hk).resolve_left (fun hka => hne (hka.trans ha))
    obtain ⟨w, hw, hw'⟩ := get_step ha
    refine ⟨L ⊕ L, inferInstance, inferInstance, Sum.elim z (fun l => w * z l), ?_, ?_⟩
    · rintro (l | l)
      · exact hz l
      · exact onCircle_mul hw (hz l)
    · intro k hk hne
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, charAt_mul, ← Finset.mul_sum]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [hw', neg_one_mul, add_neg_cancel]
      · rw [h k hk hne, mul_zero, add_zero]

def box (d N : ℕ) : Finset (Power d) :=
  Fintype.piFinset fun _ => Finset.Icc 0 (N : ℤ)

def overlap (N : ℕ) (a : Power d) : Finset (Power d) :=
  (box d N).filter fun u => u + a ∈ box d N

lemma overlap_eq (N : ℕ) (a : Power d) :
    overlap N a = Fintype.piFinset fun i =>
      Finset.Icc (max 0 (-a i)) (min (N : ℤ) (N - a i)) := by
  ext u
  simp only [overlap, box, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Icc, Pi.add_apply]
  constructor
  · rintro ⟨h, g⟩ i
    specialize h i
    specialize g i
    omega
  · intro h
    constructor <;> intro i <;> specialize h i <;> omega

lemma overlap_card (N : ℕ) (a : Power d) :
    (overlap N a).card = ∏ i, (N + 1 - (a i).natAbs) := by
  rw [overlap_eq, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Icc]
  omega

/-- Count all pairs with one fixed difference, including empty fibers. -/
lemma pair_count (N : ℕ) (a : Power d) (c : ℂ) :
    (∑ u ∈ box d N, ∑ v ∈ box d N, if v - u = a then c else 0) =
      ((overlap N a).card : ℂ) * c := by
  have h (u v : Power d) : v - u = a ↔ v = u + a := by
    rw [sub_eq_iff_eq_add, add_comm a u]
  simp only [h, Finset.sum_ite_eq']
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

def weight (t : ℝ) (a : Power d) : ℂ :=
  ∏ i, (1 - (t : ℂ) * (a i).natAbs)

def tick (N : ℕ) : ℝ := ((N : ℝ) + 1)⁻¹

def vol (d N : ℕ) : ℂ := ((N : ℂ) + 1) ^ d

lemma vol_ne (d N : ℕ) : vol d N ≠ 0 := by
  exact pow_ne_zero _ (by exact_mod_cast (Nat.succ_ne_zero N))

lemma count_weight {N : ℕ} {a : Power d} (ha : ∀ i, (a i).natAbs ≤ N) :
    ((overlap N a).card : ℂ) = vol d N * weight (tick N) a := by
  rw [overlap_card, Nat.cast_prod, vol, weight, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.cast_sub ((ha i).trans (Nat.le_succ _)), Nat.cast_succ,
    tick, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast,
    mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact_mod_cast (Nat.succ_ne_zero N)

lemma weight_ne {N : ℕ} {a : Power d} (ha : ∀ i, (a i).natAbs ≤ N) :
    weight (tick N) a ≠ 0 := by
  have h : ((overlap N a).card : ℂ) ≠ 0 := by
    rw [overlap_card]
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr (fun i _ => by
      have := ha i
      omega) : (∏ i, (N + 1 - (a i).natAbs)) ≠ 0)
  rw [count_weight ha] at h
  exact right_ne_zero_of_mul h

abbrev Mat (d s : ℕ) := Matrix (Fin s) (Fin s) (Laurent d)
abbrev Num (s : ℕ) := Matrix (Fin s) (Fin s) ℂ

lemma coeff_star (p : Laurent d) (a : Power d) :
    (starLaurent p).coeff a = star (p.coeff (-a)) := by
  unfold starLaurent Finsupp.sum
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, neg_eq_iff_eq_neg]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [Finsupp.notMem_support_iff.mp h, star_zero]

def common (G : Mat d s) : Finset (Power d) :=
  Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (G i j).coeff.support

lemma in_common (G : Mat d s) (i j : Fin s) :
    (G i j).coeff.support ⊆ common G := by
  intro a ha
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, ha⟩⟩

lemma flip_coeff {G : Mat d s} (hG : dagger G = G) (i j : Fin s) (a : Power d) :
    star ((G j i).coeff a) = (G i j).coeff (-a) := by
  have h : starLaurent (G j i) = G i j := congrFun (congrFun hG i) j
  rw [← h, coeff_star, neg_neg]

lemma common_neg {G : Mat d s} (hG : dagger G = G) (a : Power d)
    (ha : a ∈ common G) : -a ∈ common G := by
  obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
  apply in_common G j i
  rw [Finsupp.mem_support_iff, ← flip_coeff hG, star_ne_zero]
  exact Finsupp.mem_support_iff.mp hj

/-- The coefficient correction tends to the identity as the parameter tends to zero. -/
def pert (G : Mat d s) (t : ℝ) (z : Point d) : Num s :=
  fun i j => ∑ a ∈ common G, (G i j).coeff a / weight t a * charAt z a

lemma pert_zero (G : Mat d s) (z : Point d) :
    pert G 0 z = G.map (evalLaurent z) := by
  ext i j
  rw [Matrix.map_apply, evalLaurent,
    Finsupp.sum_of_support_subset _ (in_common G i j) _ (by simp)]
  simp [pert, weight, charAt]

lemma pert_herm {G : Mat d s} (hG : dagger G = G) (t : ℝ)
    {z : Point d} (hz : OnCircle z) : (pert G t z).IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [Matrix.conjTranspose_apply, pert, star_sum]
  apply Finset.sum_bij' (fun a _ => -a) (fun a _ => -a)
    (common_neg hG) (common_neg hG) (fun _ _ => neg_neg _) (fun _ _ => neg_neg _)
  intro a _
  have hw : star (weight t a) = weight t (-a) := by
    simp [weight, star_prod]
  rw [star_mul, star_charAt hz, star_div₀, flip_coeff hG, hw, mul_comm]

lemma compact_circle (d : ℕ) : IsCompact {z : Point d | OnCircle z} := by
  have e : {z : Point d | OnCircle z} =
      {z : Point d | ∀ i, z i ∈ Metric.sphere (0 : ℂ) 1} := by
    ext z
    simp only [Set.mem_ofPred, OnCircle, mem_sphere_zero_iff_norm]
    apply forall_congr'
    intro i
    rw [Complex.normSq_eq_norm_sq]
    constructor
    · intro h
      simpa [Real.sqrt_sq (norm_nonneg (z i))] using congrArg Real.sqrt h
    · intro h
      rw [h, one_pow]
  rw [e]
  exact isCompact_pi_infinite (fun _ => isCompact_sphere _ _)

lemma sphere_pos {M : Num s} (hm : M.IsHermitian)
    (hp : ∀ x : Point s, ‖x‖ = 1 → 0 < (star x ⬝ᵥ M.mulVec x).re) : M.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hm, ?_⟩
  intro x hx
  apply Complex.pos_iff.mpr
  refine ⟨?_, (hm.im_star_dotProduct_mulVec_self x).symm⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h := hp (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
    inv_mul_cancel₀ hn.ne'])
  rw [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_nonneg.mpr hn.le))
    (inv_nonneg.mpr hn.le)

lemma cont_sum_at {X ι : Type} [TopologicalSpace X] {x : X}
    {I : Finset ι} {f : ι → X → ℂ} (h : ∀ i ∈ I, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ I, f i y) x :=
  tendsto_finsetSum (a := fun i => f i x) I h

abbrev Args (d s : ℕ) := ℝ × Point d × Point s

def qform (G : Mat d s) (p : Args d s) : ℝ :=
  (star p.2.2 ⬝ᵥ (pert G p.1 p.2.1).mulVec p.2.2).re

lemma cont_pert (G : Mat d s) {z : Point d} (hz : OnCircle z) (x : Point s)
    (i j : Fin s) :
    ContinuousAt (fun p : Args d s => pert G p.1 p.2.1 i j) (0, z, x) := by
  unfold pert
  refine cont_sum_at fun a _ => ?_
  apply ContinuousAt.mul
  · apply ContinuousAt.div
    · exact continuousAt_const
    · unfold weight
      fun_prop
    · simp [weight]
  · unfold charAt ContinuousAt
    refine tendsto_finsetProd _ fun k _ => ?_
    exact (((continuous_apply k).comp (continuous_fst.comp continuous_snd)).continuousAt.zpow₀
      (a k) (Or.inl (pt_ne hz k)))

lemma cont_qform (G : Mat d s) {z : Point d} (hz : OnCircle z) (x : Point s) :
    ContinuousAt (qform G) (0, z, x) := by
  unfold qform
  apply Complex.continuous_re.continuousAt.comp
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine cont_sum_at fun i _ => .mul (by fun_prop) (cont_sum_at fun j _ => ?_)
  exact (cont_pert G hz x i j).mul (by fun_prop)

/-- Uniform positivity follows by applying the tube lemma to the torus times the unit sphere. -/
lemma choose_bound {G : Mat d s} (hG : dagger G = G)
    (hp : ∀ z : Point d, OnCircle z → (G.map (evalLaurent z)).PosDef) :
    ∃ N : ℕ, (∀ a ∈ common G, ∀ i, (a i).natAbs ≤ N) ∧
      ∀ z : Point d, OnCircle z → (pert G (tick N) z).PosDef := by
  let U := {p : Args d s | 0 < qform G p}
  let K := {z : Point d | OnCircle z} ×ˢ Metric.sphere (0 : Point s) 1
  have hc : IsCompact K := (compact_circle d).prod (isCompact_sphere _ _)
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ interior U := by
    rintro ⟨t, z, x⟩ ⟨ht, hz, hx⟩
    change t = 0 at ht
    subst t
    have hx' : x ≠ 0 := by
      intro e
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      simp [e] at hx1
    have hpos : 0 < qform G (0, z, x) := by
      simp only [qform, pert_zero]
      exact (hp z hz).re_dotProduct_pos hx'
    apply mem_interior_iff_mem_nhds.mpr
    exact (cont_qform G hz x).preimage_mem_nhds (Ioi_mem_nhds hpos)
  obtain ⟨V, W, hv, _, h0, hk, hw⟩ := generalized_tube_lemma
    isCompact_singleton hc isOpen_interior hsub
  have ht : Tendsto tick atTop (𝓝 0) := by
    unfold tick
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hN : ∀ᶠ N : ℕ in atTop, ∀ a ∈ common G, ∀ i, (a i).natAbs ≤ N :=
    (common G).eventually_all.mpr fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨N, hb, hn⟩ := (hN.and (ht.eventually (hv.eventually_mem (h0 rfl)))).exists
  refine ⟨N, hb, fun z hz => sphere_pos (pert_herm hG _ hz) fun x hx => ?_⟩
  change (tick N, z, x) ∈ U
  exact interior_subset (hw (show (tick N, z, x) ∈ V ×ˢ W from
    ⟨hn, hk ⟨hz, mem_sphere_zero_iff_norm.mpr hx⟩⟩))

open scoped MatrixOrder

def scale (m d N : ℕ) : ℝ := ((m : ℝ) * ((N : ℝ) + 1) ^ d)⁻¹

lemma scale_cast (m d N : ℕ) :
    (scale m d N : ℂ) = ((m : ℂ) * vol d N)⁻¹ := by
  simp [scale, vol]

lemma get_root (m d N : ℕ) {M : Num s} (h : M.PosDef) :
    ∃ R : Num s, ∀ i j, (∑ k, star (R k i) * R k j) = (scale m d N : ℂ) * M i j := by
  have hnn : 0 ≤ scale m d N := by unfold scale; positivity
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (h.posSemidef.smul hnn).nonneg
  refine ⟨R, ?_⟩
  intro i j
  have he := congrFun (congrFun hR.symm i) j
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, Complex.real_smul] using he

def freq (G : Mat d s) (N : ℕ) : Finset (Power d) :=
  (box d N).biUnion fun u => (box d N).biUnion fun v =>
    (common G).image fun b => b + -(v - u)

variable {L : Type} [Fintype L]

lemma project_sum (G : Mat d s) (N : ℕ) (z : L → Point d)
    (hz : ∀ l, OnCircle (z l))
    (hh : ∀ k ∈ freq G N, k ≠ 0 → ∑ l, charAt (z l) k = 0)
    {u v : Power d} (hu : u ∈ box d N) (hv : v ∈ box d N)
    {b : Power d} (hb : b ∈ common G) (c : ℂ) :
    (∑ l, charAt (z l) (-(v - u)) * (c * charAt (z l) b)) =
      if b = v - u then c * Fintype.card L else 0 := by
  have hm (l : L) : charAt (z l) (-(v - u)) * (c * charAt (z l) b) =
      c * charAt (z l) (b + -(v - u)) := by
    rw [charAt_add (hz l)]
    ring
  simp_rw [hm]
  rw [← Finset.mul_sum]
  split
  · subst b
    simp [charAt_zero]
  · rename_i he
    have hK : b + -(v - u) ∈ freq G N := Finset.mem_biUnion.mpr ⟨u, hu,
      Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩⟩
    rw [hh _ hK (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr he), mul_zero]

/-- Finite character orthogonality recovers the desired coefficient divided by its multiplicity. -/
lemma sample [Nonempty L] (G : Mat d s) (N : ℕ)
    (hb : ∀ a ∈ common G, ∀ i, (a i).natAbs ≤ N) (z : L → Point d)
    (hz : ∀ l, OnCircle (z l))
    (hh : ∀ k ∈ freq G N, k ≠ 0 → ∑ l, charAt (z l) k = 0)
    {u v : Power d} (hu : u ∈ box d N) (hv : v ∈ box d N) (i j : Fin s) :
    (∑ l, charAt (z l) (-(v - u)) *
      ((scale (Fintype.card L) d N : ℂ) * pert G (tick N) (z l) i j)) =
      (G i j).coeff (v - u) / (overlap N (v - u)).card := by
  let c (b : Power d) :=
    (scale (Fintype.card L) d N : ℂ) * ((G i j).coeff b / weight (tick N) b)
  simp only [pert, Finset.mul_sum, ← mul_assoc (scale (Fintype.card L) d N : ℂ)]
  rw [Finset.sum_comm]
  have h : (∑ b ∈ common G, ∑ l, charAt (z l) (-(v - u)) * (c b * charAt (z l) b)) =
      ∑ b ∈ common G, if b = v - u then c b * Fintype.card L else 0 :=
    Finset.sum_congr rfl fun b hm => project_sum G N z hz hh hu hv hm (c b)
  rw [h, Finset.sum_ite_eq']
  split
  · rename_i hm
    have hL : (Fintype.card L : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold c
    rw [count_weight (hb _ hm), scale_cast]
    have hw := weight_ne (hb _ hm)
    have hv' := vol_ne d N
    field_simp
  · rename_i hm
    have h0 : (G i j).coeff (v - u) = 0 :=
      Finsupp.notMem_support_iff.mp (fun h' => hm (in_common G i j h'))
    rw [h0, zero_div]

/-- Polynomial with all exponents in the nonnegative box. -/
def packet (N : ℕ) (z : Point d) (c : ℂ) : Laurent d :=
  ∑ v ∈ box d N, AddMonoidAlgebra.single v (c * charAt z (-v))

lemma packet_star (N : ℕ) {z : Point d} (hz : OnCircle z) (c : ℂ) :
    starLaurent (packet N z c) =
      ∑ u ∈ box d N, AddMonoidAlgebra.single (-u) (star c * charAt z u) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  rw [coeff_star]
  simp only [packet, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, star_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [neg_eq_iff_eq_neg]
  split
  · rw [star_mul, star_charAt hz, neg_neg, mul_comm]
  · exact star_zero _

lemma packet_product (N : ℕ) {z : Point d} (hz : OnCircle z) (b c : ℂ) (a : Power d) :
    (starLaurent (packet N z b) * packet N z c).coeff a =
      ∑ u ∈ box d N, ∑ v ∈ box d N,
        if v - u = a then charAt z (-(v - u)) * (star b * c) else 0 := by
  rw [packet_star N hz, Finset.sum_mul]
  simp only [packet, Finset.mul_sum, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [show -u + v = v - u by rw [add_comm, sub_eq_add_neg]]
  split
  · rw [neg_sub, sub_eq_add_neg, charAt_add hz]
    ring
  · rfl

lemma regroup {α : Type} [Fintype α] (B : Finset (Power d)) (f : α → Power d → Power d → ℂ) :
    (∑ l, ∑ u ∈ B, ∑ v ∈ B, f l u v) = ∑ u ∈ B, ∑ v ∈ B, ∑ l, f l u v := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def rect {I : Type} (N : ℕ) (z : I → Point d) (R : I → Num s) :
    Matrix (I × Fin s) (Fin s) (Laurent d) :=
  fun k j => packet N (z k.1) (R k.1 k.2 j)

lemma rect_coeff {I : Type} [Fintype I] (N : ℕ) (z : I → Point d)
    (hz : ∀ l, OnCircle (z l)) (R : I → Num s) (i j : Fin s) (a : Power d) :
    ((∑ k, starLaurent (rect N z R k i) * rect N z R k j) : Laurent d).coeff a =
      ∑ u ∈ box d N, ∑ v ∈ box d N, if v - u = a then
        ∑ l, charAt (z l) (-(v - u)) * (∑ k, star (R l k i) * R l k j)
      else 0 := by
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, rect, packet_product N (hz _)]
  rw [regroup]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_prod_type]
  split <;> simp [*, Finset.mul_sum]

/-- Compute the Gram matrix directly in the Laurent ring. -/
lemma assemble {I : Type} [Fintype I] (G : Mat d s) (N : ℕ)
    (hb : ∀ a ∈ common G, ∀ i, (a i).natAbs ≤ N)
    (z : I → Point d) (hz : ∀ l, OnCircle (z l)) (R : I → Num s)
    (h : ∀ u ∈ box d N, ∀ v ∈ box d N, ∀ i j,
      (∑ l, charAt (z l) (-(v - u)) * (∑ k, star (R l k i) * R l k j)) =
        (G i j).coeff (v - u) / (overlap N (v - u)).card) (i j : Fin s) :
    ∑ k, starLaurent (rect N z R k i) * rect N z R k j = G i j := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  rw [rect_coeff N z hz]
  let c := (G i j).coeff a / ((overlap N a).card : ℂ)
  trans ∑ u ∈ box d N, ∑ v ∈ box d N, if v - u = a then c else 0
  · refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
    rw [h u hu v hv i j]
    split
    · rename_i he
      rw [he]
    · rfl
  rw [pair_count]
  unfold c
  by_cases ha : a ∈ common G
  · rw [count_weight (hb _ ha)]
    exact mul_div_cancel₀ _ (mul_ne_zero (vol_ne _ _) (weight_ne (hb _ ha)))
  · have hm : (G i j).coeff a = 0 :=
      Finsupp.notMem_support_iff.mp (fun h' => ha (in_common G i j h'))
    rw [hm, zero_div, mul_zero]

end RectLaurent

open RectLaurent

theorem OMA.solution : OMA.R_mo_514693_R1.H1 := by
  intro d s _ _ G hG hp
  obtain ⟨N, hb, hpos⟩ := choose_bound hG hp
  obtain ⟨L, fL, nL, z, hz, hh⟩ := moments (freq G N)
  choose R hR using fun l => get_root (Fintype.card L) d N (hpos (z l) (hz l))
  let e := (Fintype.equivFin (L × Fin s)).symm
  refine ⟨_, fun k j => rect N z R (e k) j, ?_⟩
  apply Matrix.ext
  intro i j
  change G i j = ∑ k, starLaurent (rect N z R (e k) i) * rect N z R (e k) j
  symm
  refine (e.sum_comp (fun k => starLaurent (rect N z R k i) * rect N z R k j)).trans ?_
  refine assemble G N hb z hz R ?_ i j
  intro u hu v hv i j
  simp_rw [hR]
  exact sample G N hb z hz hh hu hv i j
