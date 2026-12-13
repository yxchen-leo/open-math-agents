import High
import ChooseMany

/-!
# Unified bound

Once n is sufficiently large, uniformly in m and k, the numerical
condition n^(64*k) ≤ 2^n suffices. The exceptional threshold is
ineffective. The powers here are natural powers throughout.
-/

namespace E137Proof.Elementary
open Finset Filter
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

-- Uses unique_multiple and transfer_factor from @FelixDou's R2.
/-- Distinct good rows give distinct prime witnesses in the full product. -/
lemma from_witness_rows {m n k : ℕ} (h : k ≤ (witnessRows m n).card) :
    ∃ P : Finset ℕ, P.card = k ∧ ∀ p ∈ P, p.Prime ∧
      p ∣ (∏ x ∈ Ioc m (m+n), x) ∧ ¬ p^2 ∣ (∏ x ∈ Ioc m (m+n), x) := by
  obtain ⟨s,hs,hc⟩ := exists_subset_card_eq h
  have hw : ∀ x ∈ s, ∃ p : ℕ, n < p ∧ p.Prime ∧ p ∣ x ∧ ¬p^2 ∣ x :=
    fun _ hx => (mem_witnessRows.mp (hs hx)).2
  have hi : s ⊆ Ioc m (m+n) := fun _ hx => (mem_witnessRows.mp (hs hx)).1
  choose! p hn hp hd hn2 using hw
  refine ⟨s.image p,?_,?_⟩
  · rw [card_image_of_injOn, hc]
    intro x hx y hy e
    exact unique_multiple (Or.inl (hn x hx).le) (hi hx) (hi hy) (hd x hx)
      (e.symm ▸ hd y hy)
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact ⟨hp _ hx, transfer_factor (Or.inl (hn _ hx).le) (hi hx) (hp _ hx)
      (hd _ hx) (hn2 _ hx)⟩

def Uniform : Prop := ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
    ∀ k : ℕ, n^(64*k) ≤ 2^n → HasPrimes m n k

theorem uniform_of_abc (habc : FiniteABC) : Uniform := by
  filter_upwards [low,high habc,eventually_ge_atTop 2] with n hlo hhi hn
  intro m hm k hk
  by_cases h : m+n ≤ n^2
  · exact hlo m hm h k hk
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hn (64*k)).trans hk)
  have hw := hhi m (lt_of_not_ge h)
  exact from_witness_rows (by omega)

lemma eventually_bound (k : ℕ) : ∀ᶠ n : ℕ in atTop, n^(64*k) ≤ 2^n := by
  filter_upwards [negligible,eventually_ge_atTop ((2*k)^2),eventually_ge_atTop 1]
    with n h hn hn'
  have hsmall : 2*k ≤ small n := Nat.le_sqrt'.mpr (by omega)
  exact (Nat.pow_le_pow_right hn' (by omega : 64*k ≤ 32*(small n+1))).trans h.le

theorem fixed_of_uniform (h : Uniform) : Goal := by
  intro k
  filter_upwards [h,eventually_bound k] with n hw hn
  intro m hm
  exact hw m hm k hn

theorem elementary_of_abc (habc : FiniteABC) : Goal :=
  fixed_of_uniform (uniform_of_abc habc)

end E137Proof.Elementary
