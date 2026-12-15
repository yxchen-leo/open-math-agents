module
public import PublicTowerResults
public import PublicCountResults
public import PublicSizeResults
public import OAI.NumberTheory.Transcendence.Schanuel

@[expose] public section


/- Final entry point, using OpenAI's proof at the pinned revision in Sources.md.
   Reference templates and audit programs are not imported. No hypothesis is
   inserted for the external theorem. -/
namespace Verified
open Spiral
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 280000

theorem sc : Spiral.Schanuel := OAI.NumberTheory.Transcendence.schanuel

theorem mo116925 : ¬ OMA.S_mo_116925.Target := archimedean_disproof sc

theorem mo506172 : ¬ OMA.S_mo_506172.Target := winder_disproof sc

/-- Ethant35's existing implication instantiated with the upstream theorem. -/
theorem mo488066 : OMA.S_mo_488066.Target := quadratrix sc

open scoped Cardinal in
theorem spiralDegree :
    Algebra.trdeg ℚ spiralCompass.reals = ℵ₀ ∧ Algebra.trdeg ℚ spiralCompass.points = ℵ₀ :=
  Spiral.Size.spiral_degree sc

open scoped Cardinal in
theorem winderDegree :
    Algebra.trdeg ℚ winderCompass.reals = ℵ₀ ∧ Algebra.trdeg ℚ winderCompass.points = ℵ₀ :=
  Spiral.Size.winder_degree sc

open scoped Cardinal in
theorem commonDegrees :
    Algebra.trdeg ℚ elementaryAngles = ℵ₀ ∧
    Algebra.trdeg ℚ (complexField elementaryAngles) = ℵ₀ ∧
    Algebra.trdeg ℚ (spiralCompass.points ⊓ winderCompass.points : Subfield ℂ) = ℵ₀ ∧
    Algebra.trdeg ℚ (spiralCompass.points ⊔ winderCompass.points : Subfield ℂ) = ℵ₀ :=
  Spiral.Size.common_degrees sc

theorem noRoot {z : ℂ} (hz : z ∈ joint) : z^3 ≠ 2 := joint_no_root sc hz

theorem noLength {x y : ℂ} (hx : x ∈ joint) (hy : y ∈ joint) :
    dist x y ^ 3 ≠ 2 := joint_distance sc hx hy

theorem expOne : Transcendental joint (Complex.exp 1) := e_transcendental sc

theorem exponentials {ι : Type} (x : ι → ℂ)
    (ha : ∀ j, IsAlgebraic joint (x j))
    (hi : LinearIndependent ℚ (fun j => (x j).re)) :
    AlgebraicIndependent joint (Complex.exp ∘ x) := joint_exponentials sc x ha hi

theorem classification (z : ℂ) :
    (OMA.S_mo_116925.Constructible z ∧ IsAlgebraic ℚ z ↔ Pt polygonal z) ∧
    (OMA.S_mo_506172.Constructible z ∧ IsAlgebraic ℚ z ↔ Pt polygonal z) ∧
    (z ∈ joint ∧ IsAlgebraic ℚ z ↔ Pt polygonal z) ∧
    (Pt elementaryAngles z ∧ IsAlgebraic ℚ z ↔ Pt polygonal z) :=
  ⟨classify_spiral sc,classify_winder sc,classify_joint sc,classify_elementary sc⟩

theorem cut :
    joint ⊓ (algebraicClosure (complexField elementaryAngles) ℂ).toSubfield =
    complexField elementaryAngles := elementary_cut sc

theorem notH1 : ¬ OMA.R_mo_506172_R1.H1 := Conjugates.refute_H1 sc
theorem notH2 : ¬ OMA.R_mo_506172_R1.H2 := Conjugates.refute_H2 sc

open Polynomial in
theorem examples (n : ℕ) :
    ∃ p : ℚ[X], Irreducible p ∧ p.natDegree = 2*3^(n+1) ∧
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 1 < y ∧ y < 2 ∧ aeval x p = 0 ∧ aeval y p = 0 ∧
      OMA.S_mo_116925.Constructible (x : ℂ) ∧ OMA.S_mo_506172.Constructible (x : ℂ) ∧
      (y : ℂ) ∉ joint := IteratedCubic.family sc n

open Spiral.Automorphisms in
theorem finiteCriterion (N : IntermediateField ℚ ℂ) [Normal ℚ N] [FiniteDimensional ℚ N]
    {x : ℝ} (a : N) (ha : (a : ℂ) = (x : ℂ)) :
    (OMA.S_mo_116925.Constructible (x : ℂ) ↔
      ∀ g ∈ Series.level (restrict N cc) (Nat.card Gal(N/ℚ)), g a = a) ∧
    (OMA.S_mo_506172.Constructible (x : ℂ) ↔
      ∀ g ∈ Series.level (restrict N cc) (Nat.card Gal(N/ℚ)), g a = a) ∧
    ((x : ℂ) ∈ joint ↔
      ∀ g ∈ Series.level (restrict N cc) (Nat.card Gal(N/ℚ)), g a = a) :=
  instruments N sc a ha

open Spiral.Count Polynomial

theorem leastDegree :
    IsLeast (degrees OMA.S_mo_116925.Constructible) 6 ∧
    IsLeast (degrees OMA.S_mo_506172.Constructible) 6 ∧
    IsLeast (degrees (· ∈ joint)) 6 := least_instruments sc

theorem winderCount {p : ℚ[X]} (hp : Irreducible p)
    (hpos : 0 < (includedRoots p OMA.S_mo_506172.Constructible).ncard)
    (hlt : (includedRoots p OMA.S_mo_506172.Constructible).ncard < p.natDegree) :
    3 ≤ Nat.gcd p.natDegree (includedRoots p OMA.S_mo_506172.Constructible).ncard :=
  winder_count sc hp hpos hlt

theorem spiralCount {p : ℚ[X]} (hp : Irreducible p)
    (hpos : 0 < (includedRoots p OMA.S_mo_116925.Constructible).ncard)
    (hlt : (includedRoots p OMA.S_mo_116925.Constructible).ncard < p.natDegree) :
    3 ≤ Nat.gcd p.natDegree (includedRoots p OMA.S_mo_116925.Constructible).ncard :=
  spiral_count sc hp hpos hlt

theorem towers (m n : ℕ) :
    AlgebraicIndependent joint (Towers.cast (Towers.row Towers.anchor (Towers.level m) n)) :=
  Towers.family_free sc m n

theorem omegaTowers {w : ℝ} (hw : 0 < w) (he : w * Real.exp w = 1) (m n : ℕ) :
    AlgebraicIndependent joint
      (Towers.cast (Towers.row (Towers.pair w) (Towers.extendedLevel m w) n)) :=
  Towers.extended_free sc hw he m n

theorem four : AlgebraicIndependent joint (Towers.cast Towers.four) :=
  Towers.free_four sc

theorem logTwo : AlgebraicIndependent joint (Towers.cast (Towers.log_output Towers.L)) :=
  Towers.log_L_free sc

theorem negative (a : ℤ) (ha : a < 0) (n : ℕ) :
    Transcendental ℚ (OMA.S_mo_140261.f (n+3) a) := Towers.negative_free sc a ha n

theorem a225053 : OMA.S_oeis_a225053.Target := Towers.a225053 sc
theorem a225064 : OMA.S_oeis_a225064.Target := Towers.a225064 sc
theorem mo140261 : OMA.S_mo_140261.Target := Towers.mo140261 sc
theorem a073226 : OMA.S_oeis_a073226.Target := Towers.a073226 sc
theorem a073227 : OMA.S_oeis_a073227.Target := Towers.a073227 sc
theorem a159825 : OMA.S_oeis_a159825.Target := Towers.a159825 sc
theorem mo363011 : OMA.S_mo_363011.Target := Towers.mo363011 sc
theorem a194348 : OMA.S_oeis_a194348.Target := Towers.a194348 sc
theorem a193178 : OMA.S_oeis_a193178.Target := Towers.a193178 sc
theorem a220781 : OMA.S_oeis_a220781.Target := Towers.a220781 sc
theorem mo409244 : OMA.S_mo_409244.Target := Towers.mo409244 sc
theorem mo438294 : OMA.S_mo_438294.Target := Gelfond.mo438294 sc
theorem mo94626 : OMA.S_mo_94626.Target := Gelfond.mo94626 sc
/-- A consequence of full Schanuel. The proof does not isolate the weaker logarithm hypothesis. -/
theorem mo393261 : OMA.S_mo_393261.Target := Gelfond.mo393261 sc

#print axioms sc
#print axioms mo116925
#print axioms mo506172
#print axioms mo488066
#print axioms spiralDegree
#print axioms winderDegree
#print axioms commonDegrees
#print axioms noRoot
#print axioms noLength
#print axioms expOne
#print axioms exponentials
#print axioms classification
#print axioms cut
#print axioms notH1
#print axioms notH2
#print axioms examples
#print axioms finiteCriterion
#print axioms leastDegree
#print axioms winderCount
#print axioms spiralCount
#print axioms towers
#print axioms omegaTowers
#print axioms four
#print axioms logTwo
#print axioms negative
#print axioms a225053
#print axioms a225064
#print axioms mo140261
#print axioms a073226
#print axioms a073227
#print axioms a159825
#print axioms mo363011
#print axioms a194348
#print axioms a193178
#print axioms a220781
#print axioms mo409244
#print axioms mo438294
#print axioms mo94626
#print axioms mo393261
end Verified
