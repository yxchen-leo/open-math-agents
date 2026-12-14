import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2
import OAI.NumberTheory.ABC.Main
import Mathlib.RingTheory.Radical.NatInt

/-!
# The small-summand step from a single fixed power bound

For review with the external dependency only. Requires the port of
OpenAI's openai/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
Only the value 2/3 of the real parameter is used.
-/

open Filter UniqueFactorizationMonoid

theorem OMA.solution : OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.H1 := by
  obtain ⟨L,hL⟩ := ((OAI.NumberTheory.ABC.abc (2/3) (by norm_num)).image
    (fun q : ℕ × ℕ × ℕ => q.2.2)).bddAbove
  unfold OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R2.H1
  filter_upwards [eventually_gt_atTop L] with c hc
  intro a b ha hb hab he _
  have hc0 : 0 < c := by omega
  have hp : ({a,b,c} : Set ℕ).Pairwise Nat.Coprime := by
    have hac : a.Coprime c := he ▸ (Nat.coprime_self_add_right.mpr hab)
    have hbc : b.Coprime c := he ▸ (Nat.coprime_add_self_right.mpr hab.symm)
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | contradiction | assumption | exact hab.symm | exact hac.symm | exact hbc.symm
  have h : (c:ℝ) ≤ ((radical (a*b*c) : ℕ) : ℝ)^(1+2/3:ℝ) := by
    by_contra! hu
    rw [Nat.radical_eq_prod_primeFactors] at hu
    exact hc.not_ge (hL ⟨(a,b,c), ⟨ha,hb,hc0,hp,he,hu⟩,rfl⟩)
  have hpow := pow_le_pow_left₀ (by positivity) h 3
  rw [←Real.rpow_mul_natCast (by positivity),
    show (1+2/3:ℝ)*((3:ℕ):ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hpow
  exact_mod_cast hpow
