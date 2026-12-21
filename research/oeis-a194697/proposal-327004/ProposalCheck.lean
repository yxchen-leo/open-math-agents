import DyadicTraps
import DyadicTopTwo

/-!
Copy the proposed definitions in a fresh namespace to check the exact
two types. Source: Qwert-ly, https://github.com/lefttosolve2/open-math-agents/pull/327004
-/
open OMA.S_oeis_a194697
namespace LocalProposal327004

def H1 : Prop :=
  ∀ k : ℕ,
    let h : ℤ := (2 ^ k : ℕ)
    let S := (step narrowActive)^[2 ^ (k+1) - 1] narrowSeed
    ∀ v u d : Point, narrowActive v = true → neighbors S v = {u} →
      d ∈ branchDirs (v.1-u.1, v.2-u.2) →
      v ≠ (2*h,h) → v ≠ (h,2*h) →
      let e := mkEdge v (v.1+d.1, v.2+d.2)
      isDiag e = true ∧ oppDiag e ∈ S

/-- The top two levels are occupied throughout the wedge. There is no old
edge above the front or along its top level. Both extreme tips point out. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let h : ℤ := (2 ^ k : ℕ)
    let S := (step narrowActive)^[2 ^ (k+1) - 1] narrowSeed
    neighbors S (2*h,h) = {(2*h-1,h)} ∧ neighbors S (h,2*h) = {(h,2*h-1)} ∧
    (∀ p q : Point, q ∈ neighbors S p →
      p.1+p.2 ≤ 3*h ∧ p.1+p.2+q.1+q.2 < 6*h) ∧
    (∀ p : Point, narrowActive p = true → 3*h-1 ≤ p.1+p.2 → p.1+p.2 ≤ 3*h →
      (neighbors S p).Nonempty)

theorem both : H1 ∧ H2 := ⟨ForkCorner.all_dyadic_traps, DyadicTopTwo.dyadic_top_two⟩

#print axioms ForkCorner.shift_not_back
#print axioms ForkCorner.one_only
#print axioms ForkCorner.tips_only
#print axioms ForkCorner.dyadic_traps
#print axioms ForkCorner.all_dyadic_traps
#print axioms DyadicTopTwo.dyadic_top_two
#print axioms both

end LocalProposal327004
