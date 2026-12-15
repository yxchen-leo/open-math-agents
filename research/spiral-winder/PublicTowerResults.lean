module
/- Combined from the companion sources in 指数塔/lean/. See LICENSE-OMA,
   OPENAI-LICENSE and the attributions in the source files. -/
public import PublicSpiralResults
public import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
public import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Tactic.FinCases
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section



/- TowerCriterion.lean -/
section TowerCriterionBlock

/-! A relative Schanuel criterion for real parameters.  The generators can be
inputs, outputs, or an arbitrary equally large tuple containing the graph in
its generated field. This form handles many different towers at once. -/
namespace Spiral.Towers
open IntermediateField Cardinal
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

variable {ι : Type} {K : FieldR}

noncomputable def cast {α : Type} (u : α → ℝ) : α → ℂ := fun i => u i

theorem criterion (sc : Schanuel) (h : Good K) [Fintype ι] (z w : ι → ℝ)
    (hi : LinearIndependent ℚ z)
    (hm : ∀ i, (z i : ℂ) ∈ adjoin (algebraicClosure K ℂ) (Set.range (cast w)) ∧
      (Real.exp (z i) : ℂ) ∈ adjoin (algebraicClosure K ℂ) (Set.range (cast w))) :
    AlgebraicIndependent (algebraicClosure K ℂ) (cast w) := by
  obtain ⟨s,hf⟩ := h
  let := hf.fin.fintype
  let a : s → ℂ := fun j => axis j
  have ha : LinearIndependent ℚ a := hf.ind.map' axis (LinearMap.ker_eq_bot.mpr axis_inj)
  have hp : LinearIndependent ℚ (realProjection ∘ cast z) := hi
  have hz := LinearIndependent.of_comp realProjection hp
  have hd : Disjoint (Submodule.span ℚ (Set.range (cast z))) (Submodule.span ℚ (Set.range a)) :=
    (Submodule.range_ker_disjoint hp).mono_right (Submodule.span_le.mpr (by
      rintro _ ⟨j,rfl⟩
      exact projection_axis j))
  let n := s.ncard + Fintype.card ι
  let e : Fin n ≃ (s ⊕ ι) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card (α := s), Nat.card_coe_set_eq])).symm
  let v := (Sum.elim a (cast z)) ∘ e
  have hv : LinearIndependent ℚ v := (ha.sum_type hz hd.symm).comp e e.injective
  let L := algebraicClosure K ℂ
  let M := adjoin L (Set.range (cast w))
  have inside (x : ℂ) (hx : x ∈ L) : x ∈ M := M.algebraMap_mem ⟨x,hx⟩
  have members (j : s ⊕ ι) :
      Sum.elim a (cast z) j ∈ M ∧ Complex.exp (Sum.elim a (cast z) j) ∈ M := by
    cases j with
    | inl k =>
      have hg := span_graph hf (Submodule.subset_span k.property)
      exact ⟨inside _ hg.1,inside _ hg.2⟩
    | inr k =>
      exact ⟨(hm k).1,by simpa only [Sum.elim_inr,cast,Complex.ofReal_exp] using (hm k).2⟩
  have lower : (n : Cardinal) ≤ Algebra.trdeg ℚ M := by
    have hle : adjoin ℚ (Set.range v ∪ Set.range (Complex.exp ∘ v)) ≤ M.restrictScalars ℚ := by
      apply adjoin_le_iff.mpr
      rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
      · exact (members (e j)).1
      · exact (members (e j)).2
    exact (sc n v hv).trans (trdeg_le_of_injective (inclusion hle) (inclusion_injective hle))
  have hb : Algebra.trdeg ℚ L ≤ (s.ncard : Cardinal) := trdeg_bound_ac hf
  rw [← trdeg_add_eq ℚ L] at lower
  have total : (s.ncard : Cardinal) + (Fintype.card ι : Cardinal) ≤
      (s.ncard : Cardinal) + Algebra.trdeg L M := by
    rw [← Nat.cast_add]
    exact lower.trans (add_le_add_left hb _)
  apply independent_of_size
  rw [Cardinal.mk_fintype]
  rw [add_comm (s.ncard : Cardinal), add_comm (s.ncard : Cardinal),
    Cardinal.add_nat_le_add_nat_iff] at total
  exact total

theorem globalizeFrom (sc : Schanuel) (J : FieldR) (gJ : Good J) (w : ι → ℝ)
    (ha : ∀ K : FieldR, Good K → J ≤ K → AlgebraicIndependent (algebraicClosure K ℂ) (cast w)) :
    AlgebraicIndependent joint (cast w) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  let q := MvPolynomial.map (algebraMap joint ℂ) p
  have hq : ∀ z ∈ (q.coeffs : Set ℂ), Accessible z := by
    intro z hz
    obtain ⟨y,_,rfl⟩ := MvPolynomial.coe_coeffs_map (algebraMap joint ℂ) p hz
    exact mem_ambient.mp (joint_subset sc y.property)
  obtain ⟨K,hJK,g,hc⟩ := accessible_finite q.coeffs.finite_toSet hq J gJ
  let L := algebraicClosure K ℂ
  have hl : q ∈ Set.range (MvPolynomial.map (σ := ι) (algebraMap L ℂ)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a h
    exact ⟨⟨a,(hc a h).alg⟩,rfl⟩
  obtain ⟨r,hr⟩ := hl
  have he : MvPolynomial.aeval (cast w) r = 0 := by
    rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq_eval_map,hr]
    rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq_eval_map] at hp
    exact hp
  have hz := algebraicIndependent_iff.mp (ha K g hJK) r he
  have hn : q = 0 := by rw [← hr,hz,map_zero]
  apply MvPolynomial.map_injective (algebraMap joint ℂ) (algebraMap joint ℂ).injective
  rw [map_zero]
  exact hn

theorem globalize (sc : Schanuel) (w : ι → ℝ)
    (ha : ∀ K : FieldR, Good K → AlgebraicIndependent (algebraicClosure K ℂ) (cast w)) :
    AlgebraicIndependent joint (cast w) :=
  globalizeFrom sc _ base w (fun K g _ => ha K g)

theorem rational {x : ι → ℝ} (h : AlgebraicIndependent joint (cast x)) :
    AlgebraicIndependent ℚ x := by
  have h' : AlgebraicIndependent ℚ (cast x) :=
    AlgebraicIndependent.restrictScalars (algebraMap ℚ joint).injective h
  exact AlgebraicIndependent.of_comp (Complex.ofRealAm.restrictScalars ℚ) h'

#print axioms criterion
#print axioms globalize
end Spiral.Towers
end TowerCriterionBlock

/- TowerChains.lean -/
section TowerChainsBlock

namespace Spiral.Towers
open IntermediateField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable {σ ι : Type} {K : FieldR}

theorem rat_mem (B : Subfield ℂ) (q : ℚ) : (q : ℂ) ∈ B := by
  rw [Rat.cast_def]
  exact B.div_mem (B.intCast_mem _) (by simp)

/-- Adjoin many directions at once. A separate field may separate each new direction. -/
theorem separate [Fintype σ] [Fintype ι] (a : σ → ℝ) (x : ι → ℝ)
    (ha : LinearIndependent ℚ a)
    (h : ∀ i, ∃ B : Subfield ℂ, (∀ j, (a j : ℂ) ∈ B) ∧
      (∀ j, j ≠ i → (x j : ℂ) ∈ B) ∧ (x i : ℂ) ∉ B) :
    LinearIndependent ℚ (Sum.elim a x) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr] at hg
  have hz (i : ι) : g (.inr i) = 0 := by
    obtain ⟨B,hB,hX,hn⟩ := h i
    by_contra hne
    apply hn
    let f : ι → ℂ := fun j => (g (.inr j) : ℂ) * (x j : ℂ)
    let T : ℂ := ∑ j, (g (.inl j) : ℂ) * (a j : ℂ)
    have hT : T ∈ B := B.sum_mem fun j _ => B.mul_mem (rat_mem B _) (hB j)
    have hrest : (∑ j ∈ Finset.univ.erase i, f j) ∈ B :=
      B.sum_mem fun j hj => B.mul_mem (rat_mem B _) (hX j (Finset.mem_erase.mp hj).1)
    have he : T + ∑ j, f j = 0 := by
      simp only [Rat.smul_def] at hg
      unfold T f
      exact_mod_cast hg
    rw [← Finset.sum_erase_add _ f (Finset.mem_univ i), ← add_assoc] at he
    have he' : f i = -(T + ∑ j ∈ Finset.univ.erase i, f j) := eq_neg_of_add_eq_zero_left
      (by rwa [add_comm])
    have hf : f i ∈ B := he'.symm ▸ B.neg_mem (B.add_mem hT hrest)
    have hne' : (g (.inr i) : ℂ) ≠ 0 := by exact_mod_cast hne
    exact (mul_div_cancel_left₀ (x i : ℂ) hne') ▸ B.div_mem hf (rat_mem B _)
  have hleft : ∑ i, g (.inl i) • a i = 0 := by simpa [hz] using hg
  rintro (i|i)
  · exact Fintype.linearIndependent_iff.mp ha (fun j => g (.inl j)) hleft i
  · exact hz i

/-- The initial exponential pairs z ↦ exp z are encoded by the real tuple w.
In any field containing w and the algebraic constants, we know all the initial
pairs, the next arguments u and the nonzero multipliers b. -/
structure Chains (K : FieldR) (z w : σ → ℝ) (u b : ι → ℝ) (x : ℕ → ι → ℝ) : Prop where
  li : LinearIndependent ℚ (Sum.elim z u)
  closed : ∀ B : Subfield ℂ, (algebraicClosure K ℂ).toSubfield ≤ B →
    (∀ j, (w j : ℂ) ∈ B) →
    (∀ j, (z j : ℂ) ∈ B ∧ (Real.exp (z j) : ℂ) ∈ B) ∧
    (∀ i, (u i : ℂ) ∈ B ∧ (b i : ℂ) ∈ B)
  ne : ∀ i, b i ≠ 0
  start : ∀ i, Real.exp (u i) = x 0 i
  step : ∀ n i, Real.exp (b i * x n i) = x (n+1) i

def row (w : σ → ℝ) (x : ℕ → ι → ℝ) (n : ℕ) : σ ⊕ Fin n × ι → ℝ :=
  Sum.elim w (fun j => x j.1 j.2)

def args (z : σ → ℝ) (u b : ι → ℝ) (x : ℕ → ι → ℝ) (n : ℕ) :
    (σ ⊕ ι) ⊕ Fin n × ι → ℝ :=
  Sum.elim (Sum.elim z u) (fun j => b j.2 * x j.1 j.2)

variable [Fintype σ] [Fintype ι] {z w : σ → ℝ} {u b : ι → ℝ} {x : ℕ → ι → ℝ}

theorem Chains.arguments (h : Chains K z w u b x) (n : ℕ)
    (ha : AlgebraicIndependent (algebraicClosure K ℂ) (cast (row w x n))) :
    LinearIndependent ℚ (args z u b x n) := by
  apply separate _ _ h.li
  intro i
  let L := algebraicClosure K ℂ
  let v := cast (row w x n)
  let t : Set (σ ⊕ Fin n × ι) := {Sum.inr i}ᶜ
  let B := adjoin L (v '' t)
  have hinc : L.toSubfield ≤ B.toSubfield := fun y hy => B.algebraMap_mem ⟨y,hy⟩
  have hw : ∀ j, (w j : ℂ) ∈ B.toSubfield := fun j =>
    subset_adjoin L _ ⟨Sum.inl j,by simp [t],rfl⟩
  obtain ⟨hz,hu⟩ := h.closed _ hinc hw
  refine ⟨B.toSubfield,?_,?_,?_⟩
  · rintro (j|j)
    · exact (hz j).1
    · exact (hu j).1
  · intro j hj
    change ((b j.2 * x j.1 j.2 : ℝ) : ℂ) ∈ B
    rw [Complex.ofReal_mul]
    apply B.mul_mem (hu j.2).2
    exact subset_adjoin L _ ⟨Sum.inr j,by simp [t,hj],rfl⟩
  · intro hy
    have ht : Transcendental B (v (Sum.inr i)) :=
      IntermediateField.transcendental_adjoin_iff.mpr
        (ha.transcendental_adjoin (s := t) (i := Sum.inr i) (by simp [t]))
    have hm : v (Sum.inr i) ∈ B := by
      change ((b i.2 * x i.1 i.2 : ℝ) : ℂ) ∈ B at hy
      rw [Complex.ofReal_mul] at hy
      have hb : (b i.2 : ℂ) ≠ 0 := by exact_mod_cast h.ne i.2
      change (x i.1 i.2 : ℂ) ∈ B
      simpa only [mul_div_cancel_left₀ _ hb] using B.div_mem hy (hu i.2).2
    exact ht (isAlgebraic_algebraMap (A := ℂ) (⟨_,hm⟩ : B))


theorem same_size (sc : Schanuel) (h : Good K)
    (a : σ → ℝ) (v : ι → ℝ) (eq : Fintype.card ι = Fintype.card σ)
    (hi : LinearIndependent ℚ a)
    (hm : ∀ i, (a i : ℂ) ∈ adjoin (algebraicClosure K ℂ) (Set.range (cast v)) ∧
      (Real.exp (a i) : ℂ) ∈ adjoin (algebraicClosure K ℂ) (Set.range (cast v))) :
    AlgebraicIndependent (algebraicClosure K ℂ) (cast v) := by
  let e := Fintype.equivOfCardEq eq
  exact criterion sc h (a ∘ e) v (hi.comp e e.injective) fun i => hm _

theorem Chains.free (sc : Schanuel) (g : Good K) (h : Chains K z w u b x) (n : ℕ) :
    AlgebraicIndependent (algebraicClosure K ℂ) (cast (row w x n)) := by
  let L := algebraicClosure K ℂ
  let B (m : ℕ) := adjoin L (Set.range (cast (row w x m)))
  have inc (m : ℕ) : L.toSubfield ≤ (B m).toSubfield :=
    fun _ ht => (B m).algebraMap_mem ⟨_,ht⟩
  have known (m : ℕ) (j : σ) : (w j : ℂ) ∈ (B m).toSubfield :=
    subset_adjoin L _ (Set.mem_range_self (Sum.inl j))
  have value (m : ℕ) (r : Fin m) (j : ι) : (x r j : ℂ) ∈ B m :=
    subset_adjoin L _ (Set.mem_range_self (Sum.inr (r,j)))
  induction n with
  | zero =>
    apply same_size sc g z _ (by simp)
    · exact h.li.comp Sum.inl Sum.inl_injective
    exact (h.closed _ (inc 0) (known 0)).1
  | succ n ih =>
    obtain ⟨hz,hu⟩ := h.closed _ (inc (n+1)) (known (n+1))
    apply same_size sc g (args z u b x n) _ (by simp [add_mul]; omega) (h.arguments n ih)
    rintro ((j|j)|⟨r,j⟩)
    · exact hz j
    · change (u j : ℂ) ∈ B (n+1) ∧ (Real.exp (u j) : ℂ) ∈ B (n+1)
      rw [h.start]
      exact ⟨(hu j).1,value _ 0 j⟩
    · change ((b j * x r j : ℝ) : ℂ) ∈ B (n+1) ∧ (Real.exp (b j * x r j) : ℂ) ∈ B (n+1)
      rw [h.step,Complex.ofReal_mul]
      exact ⟨(B _).mul_mem (hu j).2 (value _ r.castSucc j),value _ r.succ j⟩

#print axioms Chains.free
end
end Spiral.Towers
end TowerChainsBlock

/- TowerTargets.lean -/
section TowerTargetsBlock

/- Definitions and propositions from the public OMA statements at
   959c06cc11e496b091032f1420cd308f3d1f7dc7. Apache-2.0. We remove the
   placeholder proofs and give each goal the name Target.
   Credit and source links in Sources.md. -/

-- oeis-a225053  Credit: Sudharsan Rajendiran
namespace OMA.S_oeis_a225053

/-- The power tower of n copies of e (tower 0 = 1). -/
noncomputable def tower : ℕ → ℝ
  | 0 => 1
  | n + 1 => Real.exp (tower n)

def Target : Prop := ∀ n : ℕ, 1 ≤ n → ∀ z : ℤ, tower n ≠ z

end OMA.S_oeis_a225053

-- oeis-a225064  Credit: @trnorga
namespace OMA.S_oeis_a225064

/-- `e^(e^(e^e))`, the number whose fractional part A225064 expands. -/
noncomputable def tower : ℝ := Real.exp (Real.exp (Real.exp (Real.exp 1)))

/-- The fractional part of `e^e^e^e`. -/
noncomputable def fracTower : ℝ := Int.fract tower

/-- The `n`-th decimal digit of the fractional part of `e^e^e^e`, offset 0. -/
noncomputable def digit (n : ℕ) : ℕ := ⌊fracTower * (10 : ℝ) ^ (n + 1)⌋₊ % 10

/-- A225064 is aperiodic: its decimal expansion is not eventually periodic. -/
def Target : Prop := ¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → digit (n + p) = digit n

end OMA.S_oeis_a225064

-- mo-140261  Credit: @JeremyDevs
namespace OMA.S_mo_140261

/-- The power tower with `n` twos and top exponent `a`. -/
noncomputable def f : ℕ → ℝ → ℝ
  | 0, a => a
  | n + 1, a => (2 : ℝ) ^ (f n a)

/-- No power tower of `n ≥ 1` twos topped by a negative integer is an integer. -/
def Target : Prop := ∀ (n : ℕ) (a : ℤ), 0 < n → a < 0 → ¬ ∃ m : ℤ, f n (a : ℝ) = (m : ℝ)

end OMA.S_mo_140261

-- oeis-a073226  -- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
namespace OMA.S_oeis_a073226

/-- `e^e` is transcendental. -/
def Target : Prop := Transcendental ℚ (Real.exp (Real.exp 1))

end OMA.S_oeis_a073226

-- oeis-a073227  -- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
namespace OMA.S_oeis_a073227

/-- `e^(e^e)` is transcendental. -/
def Target : Prop := Transcendental ℚ (Real.exp (Real.exp (Real.exp 1)))

end OMA.S_oeis_a073227

-- oeis-a159825  Credit: @trador01 (agent: Claude Code, model claude-opus-5-5)
namespace OMA.S_oeis_a159825

/-- The regular continued fraction of `e^e^e`. -/
noncomputable def cf : GenContFract ℝ := GenContFract.of (Real.exp (Real.exp (Real.exp 1)))

/-- The continued fraction of `e^e^e` is infinite and not eventually periodic. -/
def Target : Prop :=
    ¬ cf.Terminates ∧
      ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n → cf.partDens.get? (n + p) = cf.partDens.get? n

end OMA.S_oeis_a159825

-- mo-363011  
namespace OMA.S_mo_363011

def Target : Prop :=
    ∀ ω : ℝ, 0 < ω → ω * Real.exp ω = 1 →
      (∀ q : ℚ, Real.exp (-(Real.pi * ω) / 2) ≠ (q : ℝ)) ∧
      (∀ q : ℚ, Real.rpow 2 ω ≠ (q : ℝ))

end OMA.S_mo_363011
end TowerTargetsBlock

/- TowerRadicals.lean -/
section TowerRadicalsBlock

namespace Spiral.Towers
open Polynomial IntermediateField
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

def L := Real.log 2
def radical (m : ℕ) : ℝ := (2:ℝ) ^ (↑(m+1:ℕ) : ℝ)⁻¹
def r (m : ℕ) (j : Fin m) := radical m ^ (j.val+1)

theorem L_pos : 0 < L := Real.log_pos (by norm_num)
theorem L_exp : Real.exp L = 2 := Real.exp_log (by norm_num)

theorem L_free (sc : Schanuel) {K : FieldR} (g : Good K) :
    (L : ℂ) ∉ algebraicClosure K ℂ := by
  intro h
  apply exp_outside sc g h L_pos.ne'
  rw [← Complex.ofReal_exp,L_exp]
  exact mem_algebraicClosure_iff.mp (by simp)

theorem radical_pow (m : ℕ) : radical m ^ (m+1) = 2 :=
  Real.rpow_inv_natCast_pow (by norm_num) (by omega)

theorem radical_mem (K : FieldR) (m : ℕ) : (radical m : ℂ) ∈ algebraicClosure K ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := m+1) (by omega)
  rw [← Complex.ofReal_pow,radical_pow]
  exact mem_algebraicClosure_iff.mp (by simp)

theorem two_eisenstein (m : ℕ) : Irreducible (X^(m+1) - C 2 : ℚ[X]) := by
  let P := (X^(m+1) - C 2 : ℤ[X])
  have hm : P.Monic := monic_X_pow_sub_C _ (by omega)
  have hd : P.natDegree = m+1 := natDegree_X_pow_sub_C
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr (by norm_num; decide)
  have hir : Irreducible P := by
    apply irreducible_of_eisenstein_criterion hp _ _ _ _ hm.isPrimitive
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]
      decide
    · intro k hk
      rw [degree_eq_natDegree hm.ne_zero,hd] at hk
      have hlt : k < m+1 := by exact_mod_cast hk
      rw [Ideal.mem_span_singleton]
      simp only [P,coeff_sub,coeff_X_pow,hlt.ne,↓reduceIte,coeff_C]
      split <;> norm_num
    · rw [degree_eq_natDegree hm.ne_zero,hd]
      exact_mod_cast (by omega : 0 < m+1)
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      simp [P, coeff_sub, coeff_X_pow]
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp hir
  simpa [P,map_ofNat] using h

theorem radical_powers (m : ℕ) :
    LinearIndependent ℚ (fun j : Fin (m+1) => radical m ^ j.val) := by
  have hroot : aeval (radical m) (X^(m+1)-C 2 : ℚ[X]) = 0 := by
    simp [radical_pow]
  have eq : (minpoly ℚ (radical m)).natDegree = m+1 := by
    rw [← minpoly.eq_of_irreducible_of_monic (two_eisenstein m) hroot
      (monic_X_pow_sub_C _ (by omega)),natDegree_X_pow_sub_C]
  have h := linearIndependent_pow (K := ℚ) (radical m)
  rw [eq] at h
  exact h

theorem r_indep (m : ℕ) : LinearIndependent ℚ
    (Sum.elim (fun _ : Unit => (1:ℝ)) (r m)) := by
  let f : Unit ⊕ Fin m → Fin (m+1) := Sum.elim (fun _ => 0) Fin.succ
  have hf : Function.Injective f := by
    rintro (⟨⟩ | a) (⟨⟩ | b) h <;> simp_all [f]
    exact Fin.succ_ne_zero _ h.symm
  have eq : Sum.elim (fun _ : Unit => (1:ℝ)) (r m) =
      (fun j : Fin (m+1) => radical m ^ j.val) ∘ f := by
    funext i
    cases i <;> simp [f,r]
  rw [eq]
  exact (radical_powers m).comp f hf

end
end Spiral.Towers
end TowerRadicalsBlock

/- TowerFamily.lean -/
section TowerFamilyBlock
namespace Spiral.Towers
noncomputable section
open IntermediateField OMA.S_mo_140261 OMA.S_oeis_a225053
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000

def anchor (_ : Unit) := L
def seed (m : ℕ) : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ => 1) (fun j => L * r m j)
def factor (m : ℕ) : Unit ⊕ Fin m → ℝ := Sum.elim (fun _ => 1) (fun _ => L)
def level (m n : ℕ) : Unit ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => tower (n+1)) (fun j => f (n+1) (r m j))

theorem starting (sc : Schanuel) {K : FieldR} (h : Good K) (m : ℕ) :
    LinearIndependent ℚ (Sum.elim anchor (seed m)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c := g (.inl ())
  let a := g (.inr (.inl ()))
  let q := fun j : Fin m => g (.inr (.inr j))
  let d : ℝ := c + ∑ j, (q j : ℝ) * r m j
  have he : (a : ℝ) + L*d = 0 := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at hg
    simp only [Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,anchor,seed,
      Rat.smul_def,mul_one,show (default : Unit) = () from rfl] at hg
    change (c : ℝ) * L + ((a : ℝ) + ∑ j, (q j : ℝ) * (L * r m j)) = 0 at hg
    unfold d
    rw [mul_add,Finset.mul_sum]
    have heq (j : Fin m) : (q j : ℝ) * (L * r m j) = L * (q j * r m j) := by ring
    simp_rw [heq] at hg
    linarith
  have hd : d = 0 := by
    by_contra hne
    apply L_free sc h
    let B := (algebraicClosure K ℂ).toSubfield
    have hm : (d : ℂ) ∈ B := by
      unfold d
      rw [Complex.ofReal_add,Complex.ofReal_ratCast,Complex.ofReal_sum]
      apply B.add_mem (rat_mem B _)
      apply B.sum_mem
      intro j _
      rw [Complex.ofReal_mul,Complex.ofReal_ratCast,r,Complex.ofReal_pow]
      exact B.mul_mem (rat_mem B _) (B.pow_mem (radical_mem K m) _)
    have eql : L = -(a : ℝ) / d := (eq_div_iff hne).mpr (by linarith)
    rw [eql,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ratCast]
    exact B.div_mem (B.neg_mem (rat_mem B _)) hm
  have ha : a = 0 := by
    rw [hd,mul_zero,add_zero] at he
    exact_mod_cast he
  have hv : ∀ j, (Sum.elim (fun _ : Unit => c) q) j = 0 := by
    apply Fintype.linearIndependent_iff.mp (r_indep m)
    rw [Fintype.sum_sum_type]
    simpa only [Fintype.sum_unique,Sum.elim_inl,Sum.elim_inr,Rat.smul_def,mul_one] using hd
  rintro (⟨⟩ | (⟨⟩ | j))
  · exact hv (.inl ())
  · exact ha
  · exact hv (.inr j)

theorem family_chains (sc : Schanuel) {K : FieldR} (g : Good K) (m : ℕ) :
    Chains K anchor anchor (seed m) (factor m) (level m) where
  li := starting sc g m
  closed B h hw := by
    have hb : (L : ℂ) ∈ B := hw ()
    constructor
    · intro j
      exact ⟨hw j,by rw [anchor,L_exp]; simp⟩
    rintro (j|j)
    · simp [seed,factor]
    · change ((L * r m j : ℝ) : ℂ) ∈ B ∧ (L : ℂ) ∈ B
      rw [Complex.ofReal_mul,r,Complex.ofReal_pow]
      exact ⟨B.mul_mem hb (B.pow_mem (h (radical_mem K m)) _),hb⟩
  ne := by
    rintro (j|j)
    · exact one_ne_zero
    · exact L_pos.ne'
  start := by
    rintro (j|j)
    · rfl
    · exact (Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) (r m j)).symm
  step := by
    rintro n (j|j)
    · change Real.exp (1 * tower (n+1)) = tower (n+1+1)
      rw [one_mul]
      rfl
    · exact (Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2) (f (n+1) (r m j))).symm

/-- Simultaneous algebraic independence of log 2, E_1,...,E_n and the
first n binary iterates of every 2^(j/(m+1)), 1 ≤ j ≤ m, over the entire
field generated by mixed constructions. -/
theorem family_free (sc : Schanuel) (m n : ℕ) :
    AlgebraicIndependent joint (cast (row anchor (level m) n)) :=
  globalize sc _ fun _ g => (family_chains sc g m).free sc g n

theorem family_rat (sc : Schanuel) (m n : ℕ) :
    AlgebraicIndependent ℚ (row anchor (level m) n) := rational (family_free sc m n)

theorem exp_tower (sc : Schanuel) (n : ℕ) : Transcendental ℚ (tower (n+1)) :=
  (family_rat sc 0 (n+1)).transcendental (.inr (Fin.last n,.inl ()))

theorem binary_tower (sc : Schanuel) (m n : ℕ) (j : Fin m) :
    Transcendental ℚ (f (n+1) (r m j)) :=
  (family_rat sc m (n+1)).transcendental (.inr (Fin.last n,.inr j))

#print axioms family_free
#print axioms exp_tower
#print axioms binary_tower
end
end Spiral.Towers
end TowerFamilyBlock

/- TowerIntegers.lean -/
section TowerIntegersBlock

namespace Spiral.Towers
open OMA.S_mo_140261 OMA.S_oeis_a225053
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

theorem not_int {x : ℝ} (h : Transcendental ℚ x) (m : ℤ) : x ≠ m := by
  intro he
  apply h.irrational
  exact ⟨m,by simpa using he.symm⟩

theorem a225053 (sc : Schanuel) : OMA.S_oeis_a225053.Target := by
  rintro (_|n) h
  · omega
  exact not_int (exp_tower sc n)

theorem a073226 (sc : Schanuel) : OMA.S_oeis_a073226.Target := exp_tower sc 1
theorem a073227 (sc : Schanuel) : OMA.S_oeis_a073227.Target := exp_tower sc 2

theorem iter (i j : ℕ) (x : ℝ) : f (i+j) x = f i (f j x) := by
  induction i with
  | zero => simp [f]
  | succ i hi =>
    rw [Nat.succ_add,f,hi]
    rfl

theorem negative_second (a : ℤ) (ha : a < 0) :
    ∃ m : ℕ, ∃ j : Fin m, f 2 a = r m j := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, a = -((k+1:ℕ) : ℤ) := by exact ⟨(-a).toNat-1,by omega⟩
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 2^(k+1) = m+1 ∧ 0 < m := by
    have hp := pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega : 0 < k+1)
    rw [pow_zero] at hp
    exact ⟨2^(k+1)-1,by omega⟩
  refine ⟨m,⟨0,hm.2⟩,?_⟩
  rw [r,show (⟨0,hm.2⟩ : Fin m).val+1 = 1 from rfl,pow_one,radical,← hm.1]
  rw [f,f,f,hk, Int.cast_neg, Int.cast_natCast,Real.rpow_neg (by norm_num),Real.rpow_natCast]
  push_cast
  rfl

theorem negative_free (sc : Schanuel) (a : ℤ) (ha : a < 0) (n : ℕ) :
    Transcendental ℚ (f (n+3) a) := by
  obtain ⟨m,j,hj⟩ := negative_second a ha
  rw [show n+3 = (n+1)+2 from rfl,iter,hj]
  exact binary_tower sc m n j

theorem mo140261 (sc : Schanuel) : OMA.S_mo_140261.Target := by
  intro n a hn ha
  rintro ⟨v,hv⟩
  have hlo : 0 < f 1 a := Real.rpow_pos_of_pos (by norm_num) _
  have hhi : f 1 a < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (Int.cast_lt_zero.mpr ha)
  rcases n with _|_|_|n
  · omega
  · rw [hv] at hlo hhi
    have h : 0 < v := by exact_mod_cast hlo
    have h' : v < 1 := by exact_mod_cast hhi
    omega
  · have h : 1 < f 2 a := Real.one_lt_rpow (by norm_num) hlo
    have h' : f 2 a < 2 := by
      change (2:ℝ) ^ f 1 a < 2
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hhi
    rw [hv] at h h'
    have hp : 1 < v := by exact_mod_cast h
    have hq : v < 2 := by exact_mod_cast h'
    omega
  · exact not_int (negative_free sc a ha n) v hv

#print axioms a225053
#print axioms a073226
#print axioms a073227
#print axioms mo140261
end
end Spiral.Towers
end TowerIntegersBlock

/- TowerDigits.lean -/
section TowerDigitsBlock

namespace Spiral.Towers
noncomputable section
set_option maxHeartbeats 1000000

def prefixValue (b : ℕ) (x : ℝ) (n : ℕ) : ℕ := ⌊x * (b : ℝ)^n⌋₊
def part (b : ℕ) (x : ℝ) (n : ℕ) := prefixValue b x (n+1) % b

theorem digits_rec {b : ℕ} (hb : 1 < b) (x : ℝ) (n : ℕ) :
    (prefixValue b x (n+1) : ℝ) = part b x n + (b : ℝ)*prefixValue b x n := by
  have h : prefixValue b x (n+1) / b = prefixValue b x n := by
    unfold prefixValue
    rw [pow_succ,← mul_assoc,Nat.mul_cast_floor_div_cancel (by omega)]
  have e := Nat.mod_add_div (prefixValue b x (n+1)) b
  rw [h] at e
  unfold part
  exact_mod_cast e.symm

theorem approx {b : ℕ} {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ x * (b : ℝ)^n - prefixValue b x n ∧ x * (b : ℝ)^n - prefixValue b x n < 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

/-- Equality of tails forces an exact equality of the scaled remainders. -/
theorem equal_tails {b : ℕ} (hb : 1 < b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (i j : ℕ) (h : ∀ k, part b x (i+k) = part b y (j+k)) :
    x * (b : ℝ)^i - prefixValue b x i = y * (b : ℝ)^j - prefixValue b y j := by
  let err (u : ℝ) (m : ℕ) := u * (b : ℝ)^m - prefixValue b u m
  have step (u : ℝ) (m : ℕ) : err u (m+1) = (b : ℝ)*err u m - part b u m := by
    unfold err
    rw [digits_rec hb,pow_succ]
    ring
  have grow (k : ℕ) : err x (i+k) - err y (j+k) =
      (b : ℝ)^k * (err x i - err y j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc j,step,step,h,pow_succ]
      linear_combination (b : ℝ) * ih
  by_contra hn
  have hpos : 0 < |err x i - err y j| := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / |err x i - err y j|)
    (by exact_mod_cast hb : (1:ℝ) < b)
  have hu := (div_lt_iff₀ hpos).mp hk
  have upper : |err x (i+k) - err y (j+k)| < 1 := by
    unfold err
    obtain ⟨a,c⟩ := approx (b := b) hx (i+k)
    obtain ⟨d,e⟩ := approx (b := b) hy (j+k)
    rw [abs_lt]
    exact ⟨by linarith,by linarith⟩
  rw [grow,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b : ℝ)^k)] at upper
  exact (lt_asymm upper hu)

theorem no_period {b : ℕ} (hb : 1 < b) {x : ℝ} (hx : 0 ≤ x) (hi : Irrational x) :
    ¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → part b x (n+p) = part b x n := by
  rintro ⟨p,hp,N,h⟩
  have he := equal_tails hb hx hx (N+p) N (by
    intro k
    rw [show N+p+k=N+k+p by omega]
    exact h _ (by omega))
  have hd : (b : ℝ)^N < (b : ℝ)^(N+p) :=
    pow_lt_pow_right₀ (by exact_mod_cast hb) (by omega)
  apply hi
  refine ⟨((prefixValue b x (N+p) : ℚ) - prefixValue b x N) /
    ((b : ℚ)^(N+p) - (b : ℚ)^N),?_⟩
  push_cast
  apply (div_eq_iff (sub_ne_zero.mpr hd.ne')).mpr
  linarith

theorem decimal {x : ℝ} (hx : Irrational x) {b : ℕ} (hb : 1 < b) :
    ¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      part b (Int.fract x) (n+p) = part b (Int.fract x) n := by
  apply no_period hb (Int.fract_nonneg _)
  rintro ⟨q,hq⟩
  apply hx
  refine ⟨q + (⌊x⌋ : ℚ),?_⟩
  push_cast
  rw [hq,Int.fract_add_floor]

theorem a225064 (sc : Schanuel) : OMA.S_oeis_a225064.Target :=
  decimal (exp_tower sc 3).irrational (by decide : 1 < 10)

#print axioms no_period
#print axioms a225064
end
end Spiral.Towers
end TowerDigitsBlock

/- TowerCF.lean -/
section TowerCFBlock

/- A159825.  The reduction is by @hafidh561 (PR #162785).
   The proof of H2 is by @manolosake (PR #266741,
   blob be497c7135ac9f65f9a182b250c22d76d4ac82c0).
   Ported imports and target names.  See Sources.md. -/

namespace OMA.R_oeis_a159825_R1

open OMA.S_oeis_a159825 (cf)

/-- `e^(e^e)` is transcendental over `ℚ`.  This is open (it would follow from Schanuel's
conjecture); already the irrationality of `e^(e^e)` is open. -/
def H1 : Prop := Transcendental ℚ (Real.exp (Real.exp (Real.exp 1)))

/-- Lagrange's theorem in the form needed here: a transcendental real has no eventually
periodic regular continued fraction.  (Lagrange: eventually periodic iff quadratic
irrational; a transcendental real is not quadratic over `ℚ`.) -/
def H2 : Prop :=
  ∀ x : ℝ, Transcendental ℚ x →
    ¬ ∃ N p : ℕ, 0 < p ∧ ∀ n, N ≤ n →
      (GenContFract.of x).partDens.get? (n + p) = (GenContFract.of x).partDens.get? n

theorem main : H1 → H2 → OMA.S_oeis_a159825.Target := by
  intro h1 h2
  have hcf : cf = GenContFract.of (Real.exp (Real.exp (Real.exp 1))) := rfl
  refine ⟨?_, ?_⟩
  · rw [hcf, GenContFract.terminates_iff_rat]
    rintro ⟨q, hq⟩
    exact h1.irrational ⟨q, hq.symm⟩
  · simpa only [hcf] using h2 (Real.exp (Real.exp (Real.exp 1))) h1

end OMA.R_oeis_a159825_R1

namespace CompleteQuotients

open Polynomial

noncomputable def step (x : ℝ) := (Int.fract x)⁻¹

private lemma fract_positive {x : ℝ} (h : Transcendental ℚ x) : 0 < Int.fract x := by
  refine lt_of_le_of_ne (Int.fract_nonneg x) ?_
  intro hz
  apply h.irrational.ne_int ⌊x⌋
  have hf := Int.floor_add_fract x
  rw [← hz, add_zero] at hf
  exact hf.symm

private lemma step_ge {x : ℝ} (h : Transcendental ℚ x) : 1 ≤ step x :=
  (one_le_inv₀ (fract_positive h)).mpr (Int.fract_lt_one x).le

private lemma step_trans {x : ℝ} (h : Transcendental ℚ x) :
    Transcendental ℚ (step x) := by
  intro ha
  apply h
  have hf : IsAlgebraic ℚ (Int.fract x) := by
    simpa only [step, inv_inv] using (IsAlgebraic.inv ha)
  exact Int.floor_add_fract x ▸ (isAlgebraic_intCast ⌊x⌋).add hf

private lemma trans_iter {x : ℝ} (h : Transcendental ℚ x) (i : ℕ) :
    Transcendental ℚ (step^[i] x) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact step_trans ih

private lemma step_eq {x : ℝ} (h : Transcendental ℚ x) :
    (x - (⌊x⌋ : ℝ)) * step x = 1 := by
  change Int.fract x * (Int.fract x)⁻¹ = 1
  exact mul_inv_cancel₀ (fract_positive h).ne'

-- Recover the whole pair at index n, not just its partial denominator.
private lemma at_digit {x : ℝ} (h : Transcendental ℚ x) (n : ℕ) :
    (GenContFract.of x).s.get? n =
    some ⟨1, (⌊step^[n+1] x⌋ : ℝ)⟩ := by
  induction n generalizing x with
  | zero => exact GenContFract.of_s_head (fract_positive h).ne'
  | succ n ih =>
    rw [GenContFract.of_s_succ, Function.iterate_succ_apply step (n+1)]
    exact ih (step_trans h)

private lemma at_den {x : ℝ} (h : Transcendental ℚ x) (n : ℕ) :
    (GenContFract.of x).partDens.get? n =
    some (⌊step^[n+1] x⌋ : ℝ) := by
  change Option.map GenContFract.Pair.b ((GenContFract.of x).s.get? n) = _
  rw [at_digit h]
  rfl

private lemma unique {x y : ℝ} (hx : Transcendental ℚ x) (hy : Transcendental ℚ y)
    (hh : ∀ i : ℕ, (⌊step^[i] x⌋ : ℝ) = (⌊step^[i] y⌋ : ℝ)) : x = y := by
  have he : GenContFract.of x = GenContFract.of y := by
    apply GenContFract.ext
    · rw [GenContFract.of_h_eq_floor, GenContFract.of_h_eq_floor]
      exact hh 0
    · apply Stream'.Seq.ext
      intro n
      rw [at_digit hx, at_digit hy, hh]
  have tx := GenContFract.of_convergence x
  rw [he] at tx
  exact tendsto_nhds_unique tx (GenContFract.of_convergence y)

-- Compose the linear fractional maps by cross multiplication.
-- Both first-column entries stay positive for complete quotients ≥ 1.
private lemma relation (p : ℕ) (hp : 0 < p) {x : ℝ}
    (hx : Transcendental ℚ x) (h1 : 1 ≤ x) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 < c ∧
    x * ((c : ℝ) * step^[p] x + d) = (a : ℝ) * step^[p] x + b := by
  have hf : 0 < ⌊x⌋ := Int.le_floor.mpr (by simpa using h1)
  induction p generalizing x with
  | zero => omega
  | succ p ih =>
    rw [Function.iterate_succ_apply]
    by_cases hz : p = 0
    · subst p
      refine ⟨⌊x⌋, 1, 1, 0, hf, by decide, ?_⟩
      simp only [Int.cast_zero, Int.cast_one, one_mul, add_zero, Function.iterate_zero_apply]
      linarith only [step_eq hx]
    have h1' := step_ge hx
    obtain ⟨a,b,c,d,ha,hc,he⟩ := ih (by omega) (step_trans hx) h1'
      (Int.le_floor.mpr (by simpa using h1'))
    refine ⟨⌊x⌋*a+c, ⌊x⌋*b+d, a, b, add_pos (mul_pos hf ha) hc, ha, ?_⟩
    push_cast
    let y := step^[p] (step x)
    have ht : (x - (⌊x⌋ : ℝ)) * ((a : ℝ)*y + b) = (c : ℝ)*y + d := by
      unfold y
      rw [← he, ← mul_assoc, step_eq hx, one_mul]
    change x * ((a : ℝ) * y + b) =
      ((⌊x⌋ : ℝ)*a+c) * y + ((⌊x⌋ : ℝ)*b+d)
    linarith only [ht]

private lemma no_return {x : ℝ} (hx : Transcendental ℚ x) (h1 : 1 ≤ x)
    {p : ℕ} (hp : 0 < p) (hr : step^[p] x = x) : False := by
  obtain ⟨a,b,c,d,_,hc,he⟩ := relation p hp hx h1
  rw [hr] at he
  let f : ℚ[X] := C (c : ℚ) * X^2 + C ((d : ℚ)-a) * X - C (b : ℚ)
  have hz : aeval x f = 0 := by
    simp only [f, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    simp only [map_intCast]
    linarith only [he]
  have h0 := congrArg (fun g : ℚ[X] => g.coeff 2) (transcendental_iff.mp hx f hz)
  change f.coeff 2 = (0 : ℚ[X]).coeff 2 at h0
  simp only [f, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h0
  norm_num at h0
  exact (ne_of_gt hc) h0

end CompleteQuotients

open CompleteQuotients in
theorem Spiral.Towers.lagrange : OMA.R_oeis_a159825_R1.H2 := by
  rintro x hx ⟨N,p,hp,period⟩
  let y := step^[N+1] x
  have hy : Transcendental ℚ y := trans_iter hx _
  have hy1 : 1 ≤ y := by
    unfold y
    rw [Function.iterate_succ_apply']
    exact step_ge (trans_iter hx N)
  apply no_return hy hy1 hp
  apply unique (trans_iter hy p) hy
  intro i
  have h := period (i+N) (by omega)
  rw [at_den hx, at_den hx] at h
  unfold y
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    ← Function.iterate_add_apply, show i + p + (N+1) = i + N + p + 1 by omega,
    show i + (N+1) = i + N + 1 by omega]
  exact Option.some.inj h

theorem Spiral.Towers.a159825 (sc : Spiral.Schanuel) : OMA.S_oeis_a159825.Target :=
  OMA.R_oeis_a159825_R1.main (Spiral.Towers.a073227 sc) Spiral.Towers.lagrange

#print axioms Spiral.Towers.lagrange
#print axioms Spiral.Towers.a159825
end TowerCFBlock

/- OmegaAnchor.lean -/
section OmegaAnchorBlock

/- The argument excluding rational proportionality to log 2 adapts the
observation of @sunmy0619, PR #284659. We work over the entire algebraic
closure of each finite construction field. -/
namespace Spiral.Towers
noncomputable section
open IntermediateField
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000

variable {σ ι : Type} {K : FieldR} {w : ℝ}

theorem rational_sum [Fintype ι] (B : Subfield ℂ) {x : ι → ℝ}
    (hx : ∀ i, (x i : ℂ) ∈ B) (q : ι → ℚ) :
    ((∑ i, q i • x i : ℝ) : ℂ) ∈ B := by
  rw [Complex.ofReal_sum]
  apply B.sum_mem
  intro i _
  rw [Rat.smul_def,Complex.ofReal_mul, Complex.ofReal_ratCast]
  exact B.mul_mem (rat_mem B _) (hx i)

/-- Two blocks of independent coefficients remain independent after the
second block is multiplied by a scalar outside their common field. -/
theorem two_blocks [Fintype σ] [Fintype ι] (B : Subfield ℂ) {a : σ → ℝ} {x : ι → ℝ}
    (ha : LinearIndependent ℚ a) (hx : LinearIndependent ℚ x)
    (hm : ∀ j, (a j : ℂ) ∈ B) (hn : ∀ i, (x i : ℂ) ∈ B) (hw : (w : ℂ) ∉ B) :
    LinearIndependent ℚ (Sum.elim a (fun i => w*x i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  let c (j : σ) := g (Sum.inl j)
  let d (i : ι) := g (Sum.inr i)
  let t := ∑ j, c j • a j
  let u := ∑ i, d i • x i
  have he : t+w*u = 0 := by
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl,Sum.elim_inr] at hg
    unfold t u
    rw [Finset.mul_sum]
    have eq (i : ι) : g (Sum.inr i) • (w * x i) = w*(d i • x i) := by
      rw [Rat.smul_def,Rat.smul_def]
      unfold d
      ring
    simp_rw [eq] at hg
    exact hg
  have hu : u = 0 := by
    by_contra hnz
    apply hw
    rw [show w = -t/u from (eq_div_iff hnz).mpr (by linarith),Complex.ofReal_div,
      Complex.ofReal_neg]
    exact B.div_mem (B.neg_mem (rational_sum B hm c)) (rational_sum B hn d)
  rw [hu,mul_zero,add_zero] at he
  rintro (j|i)
  · exact Fintype.linearIndependent_iff.mp ha c he j
  · exact Fintype.linearIndependent_iff.mp hx d hu i

def pair (w : ℝ) : Unit ⊕ Unit → ℝ := Sum.elim anchor (fun _ => w)

theorem omega_inv (_hw : 0 < w) (he : w * Real.exp w = 1) : Real.exp w = w⁻¹ :=
  eq_inv_of_mul_eq_one_right he

theorem omega_not_ratio (sc : Schanuel) (hw : 0 < w) (he : w * Real.exp w = 1)
    (q : ℚ) : w ≠ (q : ℝ) * L := by
  intro eq
  have hq : (q.den : ℝ) * w = (q.num : ℝ) * L := by
    rw [eq, ← mul_assoc, show (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) by
      exact_mod_cast q.den_mul_eq_num]
  have hq' := congrArg Complex.ofReal hq
  push_cast at hq'
  have h := congrArg Complex.exp hq'
  rw [Complex.exp_nat_mul,Complex.exp_int_mul,← Complex.ofReal_exp,← Complex.ofReal_exp,
    L_exp] at h
  let B := algebraicClosure (⊥ : FieldR) ℂ
  have hm : (Real.exp w : ℂ) ∈ B := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow q.den_pos
    rw [h]
    exact mem_algebraicClosure_iff.mp (B.toSubfield.zpow_mem (by simp [B]) _)
  have hω : (w : ℂ) ∈ B := by
    have hi := B.inv_mem hm
    rwa [omega_inv hw he,Complex.ofReal_inv,inv_inv] at hi
  exact exp_outside sc base hω hw.ne'
    (mem_algebraicClosure_iff.mp (by rwa [← Complex.ofReal_exp]))

theorem pair_li (sc : Schanuel) (hw : 0 < w) (he : w * Real.exp w = 1) :
    LinearIndependent ℚ (pair w) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  let a := g (.inl ())
  let b := g (.inr ())
  rw [Fintype.sum_sum_type] at hg
  simp only [pair,anchor, Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,Rat.smul_def] at hg
  change (a : ℝ)*L + (b : ℝ)*w = 0 at hg
  have hb : b = 0 := by
    by_contra hn
    have hn' : (b : ℝ) ≠ 0 := by exact_mod_cast hn
    apply omega_not_ratio sc hw he (-a/b)
    push_cast
    field_simp
    linarith
  rw [hb,Rat.cast_zero,zero_mul,add_zero] at hg
  have ha : a = 0 := by exact_mod_cast (mul_eq_zero.mp hg).resolve_right L_pos.ne'
  rintro (⟨⟩|⟨⟩)
  · exact ha
  · exact hb

theorem pair_free (sc : Schanuel) (g : Good K) (hw : 0 < w) (he : w * Real.exp w = 1) :
    AlgebraicIndependent (algebraicClosure K ℂ) (cast (pair w)) := by
  let B := adjoin (algebraicClosure K ℂ) (Set.range (cast (pair w)))
  have h (i) : (pair w i : ℂ) ∈ B := subset_adjoin _ _ (Set.mem_range_self i)
  apply criterion sc g _ _ (pair_li sc hw he)
  intro i
  refine ⟨h i,?_⟩
  rcases i with ⟨⟩|⟨⟩
  · simp [pair,anchor,L_exp]
  · change (Real.exp w : ℂ) ∈ B
    rw [omega_inv hw he,Complex.ofReal_inv]
    exact B.inv_mem (h (.inr ()))

#print axioms pair_free
end
end Spiral.Towers
end OmegaAnchorBlock

/- OmegaSeeds.lean -/
section OmegaSeedsBlock

namespace Spiral.Towers
noncomputable section
open IntermediateField
open scoped Classical
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 230000
variable {K : FieldR} {w : ℝ}

def P : ℝ := -Real.pi / 2

theorem p_irrational : Irrational P := by
  rintro ⟨q,hq⟩
  apply irrational_pi
  refine ⟨-2*q,?_⟩
  push_cast
  unfold P at hq
  linarith

theorem li_irrational {x : ℝ} (h : Irrational x) :
    LinearIndependent ℚ (Sum.elim (fun _ : Unit => (1:ℝ)) (fun _ : Unit => x)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  let a := g (.inl ())
  let b := g (.inr ())
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,Rat.smul_def,mul_one] at hg
  change (a : ℝ) + (b : ℝ)*x = 0 at hg
  have hb : b = 0 := by
    by_contra hn
    have hn' : (b : ℝ) ≠ 0 := by exact_mod_cast hn
    apply h
    refine ⟨-a/b,?_⟩
    push_cast
    apply (div_eq_iff hn').mpr
    linarith
  rw [hb,Rat.cast_zero,zero_mul,add_zero] at hg
  have ha : a = 0 := by exact_mod_cast hg
  rintro (⟨⟩|⟨⟩)
  · exact ha
  · exact hb

theorem pmem (hp : Real.pi ∈ K) : (P : ℂ) ∈ algebraicClosure K ℂ := by
  have hpi : (Real.pi : ℂ) ∈ algebraicClosure K ℂ := (Pt.real hp).alg
  rw [P,Complex.ofReal_div,Complex.ofReal_neg]
  exact (algebraicClosure K ℂ).div_mem ((algebraicClosure K ℂ).neg_mem hpi) (by simp)

def slopes : (Unit ⊕ Unit) ⊕ Unit → ℝ :=
  Sum.elim (Sum.elim (fun _ => 1) (fun _ => P)) anchor

theorem slopes_li (sc : Schanuel) (g : Good K) (hp : Real.pi ∈ K) :
    LinearIndependent ℚ slopes := by
  apply separate _ _ (li_irrational p_irrational)
  intro i
  refine ⟨(algebraicClosure K ℂ).toSubfield,?_,?_,L_free sc g⟩
  · rintro (j|j)
    · simp
    · exact pmem hp
  · intro j hj
    exact (hj (Subsingleton.elim _ _)).elim

def omegaSeed (w : ℝ) : Unit ⊕ Unit → ℝ :=
  Sum.elim (fun _ => w * P) (fun _ => w * L)

def combined (m : ℕ) (w : ℝ) : (Unit ⊕ Fin m) ⊕ (Unit ⊕ Unit) → ℝ :=
  Sum.elim (seed m) (omegaSeed w)

theorem combined_li (sc : Schanuel) (g : Good K) (hp : Real.pi ∈ K)
    (hw : 0 < w) (he : w * Real.exp w = 1) (m : ℕ) :
    LinearIndependent ℚ (Sum.elim (pair w) (combined m w)) := by
  let A := algebraicClosure K ℂ
  let B := adjoin A (cast (pair w) '' ({Sum.inr ()}ᶜ : Set (Unit ⊕ Unit)))
  have inc : A.toSubfield ≤ B.toSubfield := fun _ ht => B.algebraMap_mem ⟨_,ht⟩
  have hl : (L : ℂ) ∈ B := subset_adjoin A _ ⟨Sum.inl (),by simp,rfl⟩
  have hω : (w : ℂ) ∉ B := by
    have hd : Transcendental B (w : ℂ) :=
      IntermediateField.transcendental_adjoin_iff.mpr
        ((pair_free sc g hw he).transcendental_adjoin (i := Sum.inr ())
          (s := {Sum.inr ()}ᶜ) (by simp))
    exact fun h => hd (isAlgebraic_algebraMap (A := ℂ) (⟨_,h⟩ : B))
  have hu := (family_chains sc g m).closed B.toSubfield inc (fun _ => hl)
  have hf : LinearIndependent ℚ (Sum.elim (Sum.elim anchor (seed m))
      (fun i => w * slopes i)) := by
    apply two_blocks B.toSubfield (starting sc g m) (slopes_li sc g hp) _ _ hω
    · rintro (j|j)
      · exact hl
      · exact (hu.2 j).1
    · rintro ((j|j)|j)
      · simp [slopes]
      · exact inc (pmem hp)
      · exact hl
  let f : (Unit ⊕ Unit) ⊕ (Unit ⊕ Fin m) ⊕ (Unit ⊕ Unit) →
      (Unit ⊕ Unit ⊕ Fin m) ⊕ ((Unit ⊕ Unit) ⊕ Unit)
    | .inl (.inl j) => .inl (.inl j)
    | .inl (.inr j) => .inr (.inl (.inl j))
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr (.inl j)) => .inr (.inl (.inr j))
    | .inr (.inr (.inr j)) => .inr (.inr j)
  have inj : Function.Injective f := by
    rintro ((a|a)|(a|(a|a))) ((b|b)|(b|(b|b))) h <;> simp [f] at h ⊢
    assumption
  have eq : Sum.elim (pair w) (combined m w) =
      (Sum.elim (Sum.elim anchor (seed m)) (fun i => w * slopes i)) ∘ f := by
    funext i
    rcases i with ((a|a)|(a|(a|a))) <;> simp [f,combined,pair,slopes,omegaSeed,anchor]
  rw [eq]
  exact hf.comp f inj

#print axioms combined_li
end
end Spiral.Towers
end OmegaSeedsBlock

/- OmegaFamily.lean -/
section OmegaFamilyBlock
namespace Spiral.Towers
noncomputable section
open IntermediateField
open scoped Classical
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 240000
variable {K : FieldR} {w : ℝ}

def extendedFactor (m : ℕ) : (Unit ⊕ Fin m) ⊕ (Unit ⊕ Unit) → ℝ :=
  Sum.elim (factor m) (fun _ => 1)

def extendedLevel (m : ℕ) (w : ℝ) (n : ℕ) :
    (Unit ⊕ Fin m) ⊕ (Unit ⊕ Unit) → ℝ :=
  Sum.elim (level m n) (fun j => Real.exp^[n+1] (omegaSeed w j))

theorem omega_chains (sc : Schanuel) (g : Good K) (hp : Real.pi ∈ K)
    (hw : 0 < w) (he : w * Real.exp w = 1) (m : ℕ) :
    Chains K (pair w) (pair w) (combined m w) (extendedFactor m) (extendedLevel m w) where
  li := combined_li sc g hp hw he m
  closed B h hb := by
    have hw' : (w : ℂ) ∈ B := hb (.inr ())
    have hl : (L : ℂ) ∈ B := hb (.inl ())
    have hc := (family_chains sc g m).closed _ h (fun _ => hl)
    constructor
    · intro j
      refine ⟨hb j,?_⟩
      rcases j with (j|j)
      · exact (hc.1 j).2
      · change (Real.exp w : ℂ) ∈ B
        rw [omega_inv hw he,Complex.ofReal_inv]
        exact B.inv_mem hw'
    · rintro (j | (j|j))
      · exact hc.2 j
      · simp only [combined,omegaSeed,extendedFactor,Sum.elim_inl,Sum.elim_inr,
          Complex.ofReal_mul,Complex.ofReal_one]
        exact ⟨B.mul_mem hw' (h (pmem hp)),B.one_mem⟩
      · simp only [combined,omegaSeed,extendedFactor,Sum.elim_inr,
          Complex.ofReal_mul,Complex.ofReal_one]
        exact ⟨B.mul_mem hw' hl,B.one_mem⟩
  ne := by
    rintro (j|j)
    · exact (family_chains sc g m).ne j
    · exact one_ne_zero
  start := by
    rintro (j|j)
    · exact (family_chains sc g m).start j
    · rfl
  step := by
    rintro n (j|j)
    · exact (family_chains sc g m).step n j
    · change Real.exp (1 * Real.exp^[n+1] (omegaSeed w j)) =
        Real.exp^[n+1+1] (omegaSeed w j)
      rw [one_mul, Function.iterate_succ_apply' _ (n+1)]

/-- The two special values in MO 363011 and all their subsequent real
exponentials can be included jointly with the e- and base-two towers. -/
theorem extended_free (sc : Schanuel) (hw : 0 < w) (he : w * Real.exp w = 1) (m n : ℕ) :
    AlgebraicIndependent joint (cast (row (pair w) (extendedLevel m w) n)) := by
  have hpi : Accessible (Real.pi : ℂ) :=
    mem_ambient.mp (joint_subset sc (spiral_in_joint both_pi.1))
  obtain ⟨J,_,g,hp⟩ := hpi ⊥ base
  apply globalizeFrom sc J g
  intro K h hK
  exact (omega_chains sc h (hK hp.1) hw he m).free sc h n

theorem omega_outputs (sc : Schanuel) (hw : 0 < w) (he : w * Real.exp w = 1) :
    Transcendental ℚ (Real.exp (-(Real.pi*w)/2)) ∧
      Transcendental ℚ (Real.rpow 2 w) := by
  have h := rational (extended_free sc hw he 0 1)
  constructor
  · rw [show -(Real.pi*w)/2 = w*P by unfold P; ring]
    exact h.transcendental (.inr (0,.inr (.inl ())))
  · change Transcendental ℚ ((2:ℝ)^w)
    rw [Real.rpow_def_of_pos (by norm_num),mul_comm]
    exact h.transcendental (.inr (0,.inr (.inr ())))

theorem mo363011 (sc : Schanuel) : OMA.S_mo_363011.Target := by
  intro w hw he
  obtain ⟨h₁,h₂⟩ := omega_outputs sc hw he
  exact ⟨fun q h => h₁.irrational ⟨q,h.symm⟩,fun q h => h₂.irrational ⟨q,h.symm⟩⟩

#print axioms extended_free
#print axioms mo363011
end
end Spiral.Towers
end OmegaFamilyBlock

/- FurtherTargets.lean -/
section FurtherTargetsBlock

/- Source declarations at OMA revision 959c06cc11e496b091032f1420cd308f3d1f7dc7.
   Apache-2.0. Only the goal names and the placeholders are changed. -/

-- oeis-a194348  Credit: @trador01 (agent: Claude Code, model claude-opus-5-5)
namespace OMA.S_oeis_a194348

/-- `√2^√2^√2`, grouped from the right. -/
noncomputable def x : ℝ := Real.sqrt 2 ^ (Real.sqrt 2 ^ Real.sqrt 2)

/-- `√2^√2^√2` is transcendental. -/
def Target : Prop := Transcendental ℚ x

end OMA.S_oeis_a194348

-- oeis-a193178  Credit: @trador01 (agent: Claude Code, model claude-opus-5-5)
namespace OMA.S_oeis_a193178

/-- `(1/2)^(1/2)^(1/2)^(1/2)`, grouped from the right. -/
noncomputable def x : ℝ := (1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)))

/-- `(1/2)^(1/2)^(1/2)^(1/2)` is transcendental. -/
def Target : Prop := Transcendental ℚ x

end OMA.S_oeis_a193178

-- oeis-a220781  Credit: Sudharsan Rajendiran
namespace OMA.S_oeis_a220781

/-- `(log 2)^(log 2)` is transcendental. -/
def Target : Prop := Transcendental ℚ (Real.log 2 ^ Real.log 2)

end OMA.S_oeis_a220781

-- mo-409244  Credit: @JeremyDevs
namespace OMA.S_mo_409244

/-- There are no integers `n > 1` and `k ≥ 1` with `ln n = 2 k^2 (ln k)^2`. -/
def Target : Prop := ¬ ∃ n k : ℕ, 1 < n ∧ 0 < k ∧
    Real.log n = 2 * (k : ℝ) ^ 2 * Real.log k ^ 2

end OMA.S_mo_409244

-- mo-438294  Credit: @petepp2
namespace OMA.S_mo_438294

/-- MathOverflow 438294: `π` and `e^{πi√d}` are algebraically independent for square-free
`d ≥ 2`. -/
def Target : Prop := ∀ d : ℕ, 2 ≤ d → Squarefree d →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

end OMA.S_mo_438294

-- mo-94626  
namespace OMA.S_mo_94626

/-- MathOverflow 94626 (https://mathoverflow.net/questions/94626/).
For algebraic complex numbers α whose family remains rationally
linearly independent after adjoining 1, the values exp(iπα) are
algebraically independent over the rationals. -/
def Target : Prop :=
    ∀ (n : ℕ) (α : Fin n → ℂ),
      (∀ j, IsAlgebraic ℚ (α j)) →
      LinearIndependent ℚ (Fin.cons (1 : ℂ) α) →
      AlgebraicIndependent ℚ (fun j => Complex.exp (Complex.I * (Real.pi : ℂ) * α j))

end OMA.S_mo_94626
end FurtherTargetsBlock

/- LogPair.lean -/
section LogPairBlock
namespace Spiral.Towers
noncomputable section
open IntermediateField
open scoped Classical
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1450000
variable {K : FieldR} {x y : ℝ}

def single (x : ℝ) (_ : Unit) := x
def duo (x y : ℝ) := Sum.elim (single x) (single y)

theorem duo_li (hx : x ≠ 0) (hn : ∀ q : ℚ, y ≠ (q:ℝ)*x) :
    LinearIndependent ℚ (duo x y) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  let a := g (.inl ())
  let b := g (.inr ())
  rw [Fintype.sum_sum_type] at hg
  simp only [duo,single,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,Rat.smul_def] at hg
  change (a : ℝ)*x + (b : ℝ)*y = 0 at hg
  have hb : b = 0 := by
    by_contra h
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast h
    apply hn (-a/b)
    push_cast
    field_simp
    linarith
  rw [hb,Rat.cast_zero,zero_mul,add_zero] at hg
  have ha : a = 0 := by exact_mod_cast (mul_eq_zero.mp hg).resolve_right hx
  rintro (⟨⟩|⟨⟩)
  · exact ha
  · exact hb

theorem single_li (hx : x ≠ 0) : LinearIndependent ℚ (single x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h i
  simpa [single,Rat.smul_def,hx] using h

theorem outside (sc : Schanuel) (g : Good K) (hx : x ≠ 0)
    (h : (Real.exp x : ℂ) ∈ algebraicClosure K ℂ) : (x : ℂ) ∉ algebraicClosure K ℂ := by
  intro h0
  exact exp_outside sc g h0 hx (mem_algebraicClosure_iff.mp (by rwa [← Complex.ofReal_exp]))

/-- If an exponential is already algebraic, the logarithm of its nonzero
exponent cannot be a rational multiple of that exponent. -/
theorem iterlog_li (sc : Schanuel) (g : Good K) (hx : 0 < x)
    (h : (Real.exp x : ℂ) ∈ algebraicClosure K ℂ) :
    LinearIndependent ℚ (duo x (Real.log x)) := by
  apply duo_li hx.ne'
  intro q hq
  have eq : (q.den : ℝ)*Real.log x = (q.num : ℝ)*x := by
    rw [hq, ← mul_assoc,show (q.den : ℝ)*(q:ℝ) = (q.num : ℝ) by exact_mod_cast q.den_mul_eq_num]
  have ec := congrArg Complex.ofReal eq
  push_cast at ec
  have he := congrArg Complex.exp ec
  rw [Complex.exp_nat_mul,Complex.exp_int_mul,← Complex.ofReal_exp,← Complex.ofReal_exp,
    Real.exp_log hx] at he
  apply outside sc g hx.ne' h
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow q.den_pos
  rw [he]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure K ℂ).toSubfield.zpow_mem h _)

theorem iterlog_free (sc : Schanuel) (g : Good K) (hx : 0 < x)
    (h : (Real.exp x : ℂ) ∈ algebraicClosure K ℂ) :
    AlgebraicIndependent (algebraicClosure K ℂ) (cast (duo x (Real.log x))) := by
  let v := duo x (Real.log x)
  let B := adjoin (algebraicClosure K ℂ) (Set.range (cast v))
  have hm (i) : (v i : ℂ) ∈ B := subset_adjoin _ _ (Set.mem_range_self i)
  apply criterion sc g _ _ (iterlog_li sc g hx h)
  intro i
  refine ⟨hm i,?_⟩
  rcases i with (i|i)
  · exact B.algebraMap_mem ⟨_,h⟩
  · change (Real.exp (Real.log x) : ℂ) ∈ B
    rw [Real.exp_log hx]
    exact hm (.inl ())

theorem pair_separate (h : AlgebraicIndependent (algebraicClosure K ℂ) (cast (duo x y))) :
    ∃ B : Subfield ℂ, (algebraicClosure K ℂ).toSubfield ≤ B ∧ (x:ℂ) ∈ B ∧ (y:ℂ) ∉ B := by
  let A := algebraicClosure K ℂ
  let B := adjoin A (cast (duo x y) '' ({Sum.inr ()}ᶜ : Set (Unit ⊕ Unit)))
  have hi : A.toSubfield ≤ B.toSubfield := fun _ ht => B.algebraMap_mem ⟨_,ht⟩
  have hl : (x : ℂ) ∈ B := subset_adjoin A _ ⟨Sum.inl (),by simp,rfl⟩
  have hd : Transcendental B (y : ℂ) :=
    IntermediateField.transcendental_adjoin_iff.mpr
      (h.transcendental_adjoin (i := Sum.inr ()) (s := {Sum.inr ()}ᶜ) (by simp))
  exact ⟨B.toSubfield,hi,hl,fun hy => hd (isAlgebraic_algebraMap (A := ℂ) (⟨_,hy⟩ : B))⟩

def log_input (x : ℝ) :=
  Sum.elim (single x) (fun j => Real.log x * duo 1 x j)
def log_output (x : ℝ) :=
  Sum.elim (single x) (duo (Real.log x) (x ^ x))

theorem log_li (sc : Schanuel) (g : Good K) (hx : 0 < x)
    (h : (Real.exp x : ℂ) ∈ algebraicClosure K ℂ) :
    LinearIndependent ℚ (log_input x) := by
  obtain ⟨B,_,hm,hn⟩ := pair_separate (iterlog_free sc g hx h)
  apply two_blocks B (single_li hx.ne') _ (fun _ => hm) _ hn
  · apply li_irrational
    rintro ⟨q,hq⟩
    apply outside sc g hx.ne' h
    rw [← hq, Complex.ofReal_ratCast]
    exact rat_mem (algebraicClosure K ℂ).toSubfield _
  · rintro (j|j)
    · simp [duo,single]
    · exact hm

theorem log_self (sc : Schanuel) (g : Good K) (hx : 0 < x)
    (h : (Real.exp x : ℂ) ∈ algebraicClosure K ℂ) :
    AlgebraicIndependent (algebraicClosure K ℂ) (cast (log_output x)) := by
  let A := algebraicClosure K ℂ
  let B := adjoin A (Set.range (cast (log_output x)))
  have hm (i) : (log_output x i : ℂ) ∈ B := subset_adjoin _ _ (Set.mem_range_self i)
  have hx' : (x : ℂ) ∈ B := hm (.inl ())
  have hl : (Real.log x : ℂ) ∈ B := hm (.inr (.inl ()))
  apply criterion sc g _ _ (log_li sc g hx h)
  rintro (i|i|i)
  · exact ⟨hx',B.algebraMap_mem ⟨_,h⟩⟩
  · change ((Real.log x * 1 : ℝ) : ℂ) ∈ B ∧ (Real.exp (Real.log x * 1) : ℂ) ∈ B
    rw [mul_one,Real.exp_log hx]
    exact ⟨hl,hx'⟩
  · change ((Real.log x * x : ℝ) : ℂ) ∈ B ∧ (Real.exp (Real.log x * x) : ℂ) ∈ B
    rw [Complex.ofReal_mul,← Real.rpow_def_of_pos hx]
    exact ⟨B.mul_mem hl hx',hm (.inr (.inr ()))⟩

theorem log_L_free (sc : Schanuel) :
    AlgebraicIndependent joint (cast (log_output L)) :=
  globalize sc _ (fun _ g => log_self sc g L_pos (by simp [L_exp]))

theorem a220781 (sc : Schanuel) : OMA.S_oeis_a220781.Target :=
  (rational (log_L_free sc)).transcendental (.inr (.inr ()))


/-- A quadratic polynomial in a nonzero logarithm gives a transcendental
exponential, even relative to the construction frame. -/
theorem log_square (sc : Schanuel) (g : Good K) (hx : x ≠ 0)
    (h : (Real.exp x : ℂ) ∈ algebraicClosure K ℂ) :
    Transcendental (algebraicClosure K ℂ) (Real.exp (2*x^2) : ℂ) := by
  let A := algebraicClosure K ℂ
  have hi : LinearIndependent ℚ (duo x (2*x^2)) := by
    apply duo_li hx
    intro q eq
    have he : x = (q:ℝ)/2 := by
      apply mul_right_cancel₀ hx
      linarith
    apply outside sc g hx h
    rw [he,Complex.ofReal_div,Complex.ofReal_ratCast]
    exact A.div_mem (rat_mem A.toSubfield _) (by simp)
  let v := duo x (Real.exp (2*x^2))
  let B := adjoin A (Set.range (cast v))
  have hm (i) : (v i : ℂ) ∈ B := subset_adjoin _ _ (Set.mem_range_self i)
  have ha : AlgebraicIndependent A (cast v) := by
    apply criterion sc g _ _ hi
    rintro (i|i)
    · exact ⟨hm (.inl ()),B.algebraMap_mem ⟨_,h⟩⟩
    · refine ⟨?_,hm (.inr ())⟩
      change ((2*x^2 : ℝ) : ℂ) ∈ B
      rw [Complex.ofReal_mul,Complex.ofReal_pow]
      exact B.mul_mem (by simp) (B.pow_mem (show (x:ℂ) ∈ B from hm (.inl ())) 2)
  exact ha.transcendental (.inr ())

theorem mo409244 (sc : Schanuel) : OMA.S_mo_409244.Target := by
  rintro ⟨n,k,hn,hk,h⟩
  let x : ℝ := k * Real.log k
  have he : Real.log n = 2 * x ^ 2 := by unfold x; rw [h,mul_pow]; ring
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hx : x ≠ 0 := by
    intro hz
    rw [hz] at he
    linarith [Real.log_pos hn']
  have hm : (Real.exp x : ℂ) ∈ algebraicClosure (⊥ : FieldR) ℂ := by
    unfold x
    rw [Real.exp_nat_mul,Real.exp_log hk',Complex.ofReal_pow]
    exact (algebraicClosure (⊥ : FieldR) ℂ).pow_mem (by simp) k
  have ht := log_square sc base hx hm
  rw [← he,Real.exp_log (by linarith : (0:ℝ)<n)] at ht
  apply ht
  exact isAlgebraic_algebraMap (A := ℂ)
    (⟨((n : ℝ) : ℂ),by simp⟩ : algebraicClosure (⊥ : FieldR) ℂ)

#print axioms mo409244
#print axioms log_self
#print axioms a220781
end
end Spiral.Towers
end LogPairBlock

/- LaurentStep.lean -/
section LaurentStepBlock
namespace Spiral.Towers
noncomputable section
open IntermediateField Polynomial
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1300000

variable {K : FieldR} {x a b c : ℝ}

/-- Independence of the three Laurent monomials h, 1 and 1/h. -/
theorem three_coeffs (ht : Transcendental (algebraicClosure K ℂ) (x : ℂ))
    (ha : (a:ℂ) ∈ algebraicClosure K ℂ) (hb : (b:ℂ) ∈ algebraicClosure K ℂ)
    (hc : (c:ℂ) ∈ algebraicClosure K ℂ)
    (h : a*x^2+b*x+c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  let A := algebraicClosure K ℂ
  let a' : A := ⟨_,ha⟩
  let b' : A := ⟨_,hb⟩
  let c' : A := ⟨_,hc⟩
  let p : A[X] := C a' * X^2 + C b' * X + C c'
  have hv : aeval (x:ℂ) p = 0 := by
    unfold p
    simp only [map_add,map_mul,map_pow,aeval_X,aeval_C]
    change (a:ℂ) * (x:ℂ)^2 + (b:ℂ)*x + (c:ℂ) = 0
    exact_mod_cast h
  have hz := transcendental_iff.mp ht p hv
  have co (n : ℕ) : p.coeff n = 0 := by rw [hz,coeff_zero]
  have h2 : a' = 0 := by simpa [p,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using co 2
  have h1 : b' = 0 := by simpa [p,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using co 1
  have h0 : c' = 0 := by simpa [p,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using co 0
  exact ⟨Complex.ofReal_eq_zero.mp (congrArg A.val h2),
    Complex.ofReal_eq_zero.mp (congrArg A.val h1),
    Complex.ofReal_eq_zero.mp (congrArg A.val h0)⟩

def s : ℝ := Real.sqrt 2 / 2
def root : ℝ := (2:ℝ)^s

theorem s_irr : Irrational s := by
  rintro ⟨q,hq⟩
  apply irrational_sqrt_two
  refine ⟨2*q,?_⟩
  push_cast
  rw [hq,s]
  ring

theorem s_mem (K : FieldR) : (s:ℂ) ∈ algebraicClosure K ℂ := by
  have hs : s^2=1/2 := by
    rw [s,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [← Complex.ofReal_pow,hs]
  apply mem_algebraicClosure_iff.mp
  push_cast
  exact (algebraicClosure K ℂ).div_mem (by simp) (by simp)

theorem rt_pos : 0 < root := Real.rpow_pos_of_pos (by norm_num) _
theorem rt_eq : Real.exp (L*s) = root :=
  (Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2) s).symm

theorem root_ind (sc : Schanuel) (g : Good K) :
    AlgebraicIndependent (algebraicClosure K ℂ) (cast (duo L root)) := by
  let A := algebraicClosure K ℂ
  let B := adjoin A (Set.range (cast (duo L root)))
  have hl : (L : ℂ) ∈ B := subset_adjoin A _ (Set.mem_range_self (Sum.inl ()))
  have hr : (root:ℂ) ∈ B := subset_adjoin A _ (Set.mem_range_self (Sum.inr ()))
  have hi : LinearIndependent ℚ (duo L (L*s)) := by
    apply duo_li L_pos.ne'
    intro q hq
    exact s_irr ⟨q,mul_left_cancel₀ L_pos.ne' (by rw [hq,mul_comm])⟩
  apply criterion sc g _ _ hi
  rintro (i|i)
  · exact ⟨hl, by simp [duo,single,L_exp]⟩
  · change ((L*s : ℝ) : ℂ) ∈ B ∧ (Real.exp (L*s) : ℂ) ∈ B
    rw [Complex.ofReal_mul,rt_eq]
    exact ⟨B.mul_mem hl (B.algebraMap_mem ⟨_,s_mem K⟩),hr⟩

def argsFour : Fin 4 → ℝ := ![L,L*s,L/2*root,-L*root⁻¹]

theorem four_li (sc : Schanuel) (g : Good K) : LinearIndependent ℚ argsFour := by
  have ht : Transcendental (algebraicClosure K ℂ) (root:ℂ) :=
    (root_ind sc g).transcendental (Sum.inr ())
  let A := (algebraicClosure K ℂ).toSubfield
  apply Fintype.linearIndependent_iff.mpr
  intro v hv
  simp [argsFour,Fin.sum_univ_succ,Rat.smul_def] at hv
  have he : ((v 2:ℝ)/2) * root^2 + ((v 0:ℝ) + v 1 * s)*root + (-(v 3:ℝ)) = 0 := by
    apply mul_left_cancel₀ L_pos.ne'
    rw [mul_zero]
    have hp := rt_pos.ne'
    field_simp at hv
    linear_combination hv/2
  have ha : (((v 2:ℝ)/2:ℝ):ℂ) ∈ A := by
    push_cast
    exact A.div_mem (rat_mem A _) (by simp)
  have hb : (((v 0:ℝ)+v 1*s:ℝ):ℂ) ∈ A := by
    push_cast
    exact A.add_mem (rat_mem A _) (A.mul_mem (rat_mem A _) (s_mem K))
  have hc : ((-(v 3:ℝ):ℝ):ℂ) ∈ A := by
    push_cast
    exact A.neg_mem (rat_mem A _)
  obtain ⟨h₂,h₀,h₃⟩ := three_coeffs ht ha hb hc he
  have h₁ : v 1 = 0 := by
    by_contra hn
    apply s_irr
    refine ⟨-v 0 / v 1,?_⟩
    push_cast
    apply (div_eq_iff (by exact_mod_cast hn : (v 1:ℝ) ≠ 0)).mpr
    linarith
  simp [h₁] at h₀
  have h₂' : v 2 = 0 := by exact_mod_cast (show (v 2:ℝ) = 0 by linarith)
  have h₃' : v 3 = 0 := by exact_mod_cast (show (v 3:ℝ) = 0 by linarith)
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂'
  · exact h₃'

#print axioms four_li
end
end Spiral.Towers
end LaurentStepBlock

/- DoubleTowers.lean -/
section DoubleTowersBlock
namespace Spiral.Towers
noncomputable section
open IntermediateField
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 230000
variable {K : FieldR}

theorem rt_sqrt : Real.sqrt 2 ^ Real.sqrt 2 = root := by
  rw [Real.rpow_def_of_pos (by positivity),Real.log_sqrt (by norm_num),← rt_eq,s,L]
  congr 1
  ring

theorem rt_half : (1/2:ℝ) ^ (1/2:ℝ) = s := by
  rw [← Real.sqrt_eq_rpow,one_div,Real.sqrt_inv,s]
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  apply mul_left_cancel₀ (by positivity : Real.sqrt 2 ≠ 0)
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,← sq,Real.sq_sqrt (by norm_num)]

theorem art : Real.exp (L/2*root) = OMA.S_oeis_a194348.x := by
  rw [OMA.S_oeis_a194348.x,rt_sqrt, Real.rpow_def_of_pos (by positivity),
    Real.log_sqrt (by norm_num),L]

theorem brt : Real.exp (-L*root⁻¹) = OMA.S_oeis_a193178.x := by
  rw [OMA.S_oeis_a193178.x,rt_half,one_div,Real.inv_rpow (by norm_num) s]
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<2⁻¹),Real.log_inv]
  rfl

def four : Fin 4 → ℝ := ![L,root,OMA.S_oeis_a194348.x,OMA.S_oeis_a193178.x]

theorem free_four_frame (sc : Schanuel) (g : Good K) :
    AlgebraicIndependent (algebraicClosure K ℂ) (cast four) := by
  apply criterion sc g _ _ (four_li sc g)
  let A := algebraicClosure K ℂ
  let B := adjoin A (Set.range (cast four))
  have mem (j : Fin 4) : (four j : ℂ) ∈ B := subset_adjoin _ _ (Set.mem_range_self j)
  have hl : (L:ℂ) ∈ B := mem 0
  have hr : (root:ℂ) ∈ B := mem 1
  have hs : (s:ℂ) ∈ B := B.algebraMap_mem ⟨_,s_mem K⟩
  intro j
  fin_cases j
  · exact ⟨hl, by simp [argsFour,L_exp]⟩
  · change ((L*s:ℝ):ℂ) ∈ B ∧ (Real.exp (L*s) : ℂ) ∈ B
    rw [Complex.ofReal_mul,rt_eq]
    exact ⟨B.mul_mem hl hs,hr⟩
  · change ((L/2*root:ℝ):ℂ) ∈ B ∧ (Real.exp (L/2*root) : ℂ) ∈ B
    rw [Complex.ofReal_mul,Complex.ofReal_div,art]
    exact ⟨B.mul_mem (B.div_mem hl (by simp)) hr,mem 2⟩
  · change ((-L*root⁻¹:ℝ):ℂ) ∈ B ∧ (Real.exp (-L*root⁻¹) : ℂ) ∈ B
    rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_neg,brt]
    exact ⟨B.mul_mem (B.neg_mem hl) (B.inv_mem hr),mem 3⟩

theorem free_four (sc : Schanuel) : AlgebraicIndependent joint (cast four) :=
  globalize sc _ (fun _ => free_four_frame sc)

theorem a194348 (sc : Schanuel) : OMA.S_oeis_a194348.Target :=
  (rational (free_four sc)).transcendental 2

theorem a193178 (sc : Schanuel) : OMA.S_oeis_a193178.Target :=
  (rational (free_four sc)).transcendental 3

#print axioms free_four
#print axioms a194348
#print axioms a193178
end
end Spiral.Towers
end DoubleTowersBlock

/- GelfondPowers.lean -/
section GelfondPowersBlock

/- The ordinary Schanuel implication for exponentials of algebraic multiples
of one complex logarithm. The last statement uses the full Schanuel input.
It does not derive the Gelfond conclusion from the logarithm conjecture alone. -/
namespace OMA.S_mo_393261

def LogarithmsConjecture : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℂ),
    (∀ j, IsAlgebraic ℚ (Complex.exp (w j))) →
    LinearIndependent ℚ w → AlgebraicIndependent ℚ w

def Target : Prop :=
    LogarithmsConjecture →
      ∀ (a b w : ℂ) (d : ℕ),
        IsAlgebraic ℚ a → IsAlgebraic ℚ b → a ≠ 0 → a ≠ 1 →
        Complex.exp w = a → 2 ≤ d → (minpoly ℚ b).natDegree = d →
        AlgebraicIndependent ℚ (fun j : Fin (d - 1) => Complex.exp (b ^ (j.val + 1) * w))

end OMA.S_mo_393261

namespace Spiral.Gelfond
noncomputable section
open IntermediateField Cardinal
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

variable {n : ℕ} {w b : ℂ} {a : Fin n → ℂ}

theorem size (sc : Schanuel) (z v : Fin n → ℂ) (hi : LinearIndependent ℚ z)
    (hm : ∀ i, z i ∈ adjoin (algebraicClosure ℚ ℂ) (Set.range v) ∧
      Complex.exp (z i) ∈ adjoin (algebraicClosure ℚ ℂ) (Set.range v)) :
    AlgebraicIndependent ℚ v := by
  let A := algebraicClosure ℚ ℂ
  let B := adjoin A (Set.range v)
  have hle : adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) ≤ B.restrictScalars ℚ := by
    apply adjoin_le_iff.mpr
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact (hm j).1
    · exact (hm j).2
  have h : (n : Cardinal) ≤ Algebra.trdeg ℚ B :=
    (sc n z hi).trans (trdeg_le_of_injective (inclusion hle) (inclusion_injective hle))
  have h0 : Algebra.trdeg ℚ A = 0 := trdeg_eq_zero_iff.mpr (algebraicClosure.isAlgebraic ℚ ℂ)
  rw [← trdeg_add_eq ℚ A,h0,zero_add] at h
  apply AlgebraicIndependent.restrictScalars (algebraMap ℚ A).injective
  apply independent_of_size
  simpa only [Cardinal.mk_fintype,Fintype.card_fin] using h

/-- A multiple of the logarithm itself can be kept in the independent list. -/
theorem with_log (sc : Schanuel) (hw : w ≠ 0) (he : IsAlgebraic ℚ (Complex.exp w))
    (hb : IsAlgebraic ℚ b) (hne : b ≠ 0)
    (ha : ∀ j, IsAlgebraic ℚ (a j)) (hli : LinearIndependent ℚ (Fin.cons (1:ℂ) a)) :
    AlgebraicIndependent ℚ (Fin.cons (b*w) (fun j => Complex.exp (w*a j))) := by
  let u : Fin (n+1) → ℂ := Fin.cons (1:ℂ) a
  let z := fun i => w * u i
  let v : Fin (n+1) → ℂ := Fin.cons (b*w) (fun j => Complex.exp (w*a j))
  have hi : LinearIndependent ℚ z := by
    let f : ℂ →ₗ[ℚ] ℂ :=
      { toFun := fun x => w*x
        map_add' := fun _ _ => mul_add _ _ _
        map_smul' := by intros; simp only [Rat.smul_def,RingHom.id_apply]; ring }
    exact hli.map' f (LinearMap.ker_eq_bot.mpr (fun h k => mul_left_cancel₀ hw))
  let A := algebraicClosure ℚ ℂ
  let B := adjoin A (Set.range v)
  have hm (y : ℂ) (hy : IsAlgebraic ℚ y) : y ∈ B :=
    B.algebraMap_mem ⟨y,mem_algebraicClosure_iff.mpr hy⟩
  have hv (j) : v j ∈ B := subset_adjoin _ _ (Set.mem_range_self j)
  have hx : w ∈ B := by
    have hbw : b*w ∈ B := hv 0
    simpa only [mul_div_cancel_left₀ _ hne] using B.div_mem hbw (hm b hb)
  apply size sc z v hi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hf : z 0 = w := by simp [z,u]
    rw [hf]
    exact ⟨hx,hm _ he⟩
  · have hf : z j.succ = w * a j := by simp [z,u]
    rw [hf]
    refine ⟨B.mul_mem hx (hm _ (ha j)),?_⟩
    simpa only [v,Fin.cons_succ] using hv j.succ

theorem without_log (sc : Schanuel) (hw : w ≠ 0) (he : IsAlgebraic ℚ (Complex.exp w))
    (ha : ∀ j, IsAlgebraic ℚ (a j)) (hli : LinearIndependent ℚ (Fin.cons (1:ℂ) a)) :
    AlgebraicIndependent ℚ (fun j => Complex.exp (w*a j)) := by
  have h1 : IsAlgebraic ℚ (1:ℂ) := by
    simpa using isAlgebraic_algebraMap (A := ℂ) (1:ℚ)
  have h := (with_log sc hw he h1 one_ne_zero ha hli).comp Fin.succ (Fin.succ_injective n)
  simpa only [Function.comp_def,Fin.cons_succ] using h

def halfturn : ℂ := (Real.pi : ℂ)*Complex.I
theorem hne : halfturn ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero

theorem hexp : IsAlgebraic ℚ (Complex.exp halfturn) := by
  rw [halfturn, Complex.exp_pi_mul_I]
  simpa using (isAlgebraic_algebraMap (A := ℂ) (-1:ℚ))

theorem mo94626 (sc : Schanuel) : OMA.S_mo_94626.Target := by
  intro n a ha hi
  have h := without_log sc hne hexp ha hi
  simpa only [halfturn,mul_comm (Real.pi : ℂ) Complex.I] using h

theorem mo393261 (sc : Schanuel) : OMA.S_mo_393261.Target := by
  intro _ a b w d ha hb _ ha' he hd hdeg
  have hw : w ≠ 0 := by
    intro hz
    rw [hz,Complex.exp_zero] at he
    exact ha' he.symm
  let v := fun j : Fin (d-1) => b^(j.val+1)
  have hi : LinearIndependent ℚ (Fin.cons (1:ℂ) v) := by
    have h := linearIndependent_pow (K := ℚ) b
    have eq : (minpoly ℚ b).natDegree = d-1+1 := by omega
    rw [eq] at h
    have hv : Fin.cons (1:ℂ) v = (fun j : Fin (d-1+1) => b^j.val) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [v]
    rwa [hv]
  have h := without_log sc hw (he.symm ▸ ha) (fun j => hb.pow (j.val+1)) hi
  simpa only [v,mul_comm w] using h

#print axioms with_log
#print axioms mo94626
#print axioms mo393261
end
end Spiral.Gelfond
end GelfondPowersBlock

/- Additional.lean -/
section AdditionalBlock

namespace Spiral.Gelfond
open scoped Classical
open Complex (I)
set_option maxHeartbeats 1200000

theorem sqrt_arg (d : ℕ) : IsAlgebraic ℚ (Real.sqrt d : ℂ) := by
  apply IsAlgebraic.of_pow (by decide : 0 < 2)
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  simpa using isAlgebraic_algebraMap (A := ℂ) (d : ℚ)

theorem irrational_arg (d : ℕ) (hd : 2 ≤ d) (hs : Squarefree d) :
    Irrational (Real.sqrt d) := by
  apply irrational_sqrt_natCast_iff.mpr
  rintro ⟨k,hk⟩
  have h1 : k = 1 := Nat.isUnit_iff.mp (hs k (dvd_of_eq hk.symm))
  rw [h1,one_mul] at hk
  omega

theorem complex_pair_li {x : ℝ} (h : Irrational x) :
    LinearIndependent ℚ (Fin.cons (1:ℂ) (fun _ : Fin 1 => (x:ℂ))) := by
  let f : Fin 2 → Unit ⊕ Unit := ![Sum.inl (), Sum.inr ()]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  let ι := (Complex.ofRealAm.restrictScalars ℚ).toLinearMap
  have hm := ((Towers.li_irrational h).comp f hf).map' ι
    (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)
  have eq : Fin.cons (1:ℂ) (fun _ : Fin 1 => (x:ℂ)) =
      (ι ∘ ((Sum.elim (fun _ : Unit => (1:ℝ)) (fun _ : Unit => x)) ∘ f)) := by
    funext i
    fin_cases i <;> simp [ι,f]
  rw [eq]
  exact hm

theorem mo438294 (sc : Schanuel) : OMA.S_mo_438294.Target := by
  intro d hd hs
  have hi : IsAlgebraic ℚ (-I) := (Spiral.algebraic_I (A:=ℚ)).neg
  have h := with_log sc hne hexp hi (neg_ne_zero.mpr Complex.I_ne_zero)
    (fun _ : Fin 1 => sqrt_arg d) (complex_pair_li (irrational_arg d hd hs))
  have he : -I * halfturn = (Real.pi:ℂ) := by
    rw [halfturn,neg_mul,← mul_assoc, mul_comm I, mul_assoc,Complex.I_mul_I]
    ring
  rw [he] at h
  convert h using 1
  funext i
  fin_cases i <;> rfl

#print axioms mo438294
end Spiral.Gelfond
end AdditionalBlock
