import Ramanujan

/-!
# Counting the Ramanujan primes

These supplementary checks include primality and strict growth for
positive indices, and give the two exact integer-valued minima.
-/

namespace E137Proof.Sharp
open Finset Filter

noncomputable def ramCount (n : ℕ) :=
  ((Ioc 0 n).filter (fun k => ram k ≤ n)).card

noncomputable def minimumAll (n : ℕ) := min (count 0 n) (worst n)

lemma all_minimum {n k : ℕ} : AllOffsets n k ↔ k ≤ minimumAll n := by
  rw [minimumAll,le_min_iff,←count_iff,←covers_worst]
  refine ⟨fun h => ⟨h 0,fun m _ => h m⟩,?_⟩
  rintro ⟨h₀,h₁⟩ m
  by_cases hm : m=0
  · exact hm.symm ▸ h₀
  exact h₁ m (by omega)

lemma ramCount_eq {n M : ℕ} (h : ∀ k : ℕ, k ≤ M ↔ ram k ≤ n) : ramCount n = M := by
  have hM := (k_le_ram M).trans ((h M).mp le_rfl)
  have he : (Ioc 0 n).filter (fun k => ram k ≤ n) = Ioc 0 M := by
    ext k
    rw [mem_filter,mem_Ioc,mem_Ioc,←h]
    omega
  simp only [ramCount,he,Nat.card_Ioc,Nat.sub_zero]

lemma ram_prev {k : ℕ} (hk : 0 < k) : halfCount (ram k-1) < k := by
  have h0 := ram_spec k
  have h1 : 1 < ram k := by
    by_contra! h
    have hu := h0.2 1 h
    have : halfCount 1 = 0 := by simp [halfCount]
    omega
  by_contra! hc
  have hr : ram k ≤ ram k - 1 := by
    apply (ram_le (by omega)).mpr
    intro u hu
    rcases hu.eq_or_lt with rfl|hlt
    · exact hc
    exact h0.2 u (by omega)
  omega

lemma ram_value {k : ℕ} (hk : 0 < k) : (ram k).Prime ∧ halfCount (ram k) = k := by
  let r := ram k-1
  have hpos := (ram_spec k).1
  have he : ram k = r+1 := by unfold r;omega
  have h₁ : halfCount r < k := ram_prev hk
  have h₂ : k ≤ halfCount (r+1) := (ram_spec k).2 (r+1) he.le
  have h₃ := Nat.monotone_primeCounting (show r/2 ≤ (r+1)/2 by omega)
  rw [he]
  have hπ : Nat.primeCounting (r+1) = Nat.primeCounting r +
      if (r+1).Prime then 1 else 0 := by
    rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting,Nat.primesLE_succ]
    split
    · exact card_insert_of_notMem (Nat.notMem_primesLE r)
    · simp
  unfold halfCount at *
  by_cases hp : (r+1).Prime
  · rw [if_pos hp] at hπ
    exact ⟨hp,by omega⟩
  · rw [if_neg hp] at hπ
    omega

lemma ram_strict {i j : ℕ} (hi : 0 < i) (hij : i < j) : ram i < ram j := by
  have h := (ram_value hi).2
  exact lt_of_not_ge fun he => hij.not_ge (((ram_spec j).2 _ he).trans h.le)

theorem exact_minima (habc : FiniteABC) :
    ∀ᶠ n : ℕ in atTop, worst n = ramCount (n+1) ∧ minimumAll n = ramCount n := by
  filter_upwards [covers_eventually habc,all_eventually habc] with n hc ha
  exact ⟨(ramCount_eq fun k => covers_worst.symm.trans (hc k)).symm,
    (ramCount_eq fun k => all_minimum.symm.trans (ha k)).symm⟩

theorem least_thresholds (habc : FiniteABC) :
    ∀ᶠ k : ℕ in atTop,
      IsLeast {n : ℕ | ∀ t ≥ n, Covers t k} (ram k-1) ∧
      IsLeast {n : ℕ | ∀ t ≥ n, AllOffsets t k} (ram k) := by
  filter_upwards [threshold habc] with k h
  constructor
  · refine ⟨fun t ht => (h t).1.mpr (by omega),?_⟩
    intro t ht
    have := (h t).1.mp (ht t le_rfl)
    omega
  · exact ⟨fun t ht => (h t).2.mpr ht,fun t ht => (h t).2.mp (ht t le_rfl)⟩

end E137Proof.Sharp
