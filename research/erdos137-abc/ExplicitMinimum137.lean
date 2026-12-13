import ExplicitFrontier137
import ExplicitTail137

/-!
# A numerical threshold for the exact minima and their inverses

The estimates of the periodic tables replace every use of a limiting
prime-counting estimate in this argument. For n at least cutoffBase, we
may allow any starting offset at least a, where 100 a ≤ n.
-/

namespace E137Proof.Explicit
open Real E137Proof.Sharp E137Proof.Elementary

lemma large_at {n : ℕ} (hn : cutoffBase ≤ n) : Periodic.large n :=
  Periodic.of_pow ((base_large (by decide : 16384 ≤ 2^40)).trans hn)

lemma count_upper {n y : ℕ} (hn : Periodic.large n) (hy : n ≤ y)
    (h : 100*y ≤ 101*n) : 64*halfCount y ≤ n := by
  have hu := Periodic.half_upper hn hy h
  have he := mul_le_mul_of_nonneg_left hn.2 (Nat.cast_nonneg (α:=ℝ) (halfCount y))
  have hh : 64 * (halfCount y:ℝ) ≤ n := by
    linarith only [he,hu,Nat.cast_nonneg (α:=ℝ) n]
  exact_mod_cast hh

theorem exact_necessity {n a k : ℕ} (hn : Periodic.large n) (ha : 100*a ≤ n)
    (h : From a n k) : ram k ≤ a+n := by
  have hb := hn.mature.floor
  apply (ram_le (by omega)).mpr
  intro u hu
  let m := u-n
  have hm : a ≤ m := by unfold m;omega
  have he : m+n = u := by unfold m;omega
  by_cases hs : 2*m ≤ n
  · have hc := count_lb (h m hm)
    rwa [eq_half hs,he] at hc
  have hh := count_lb (h a le_rfl)
  rw [eq_half (by omega : 2*a ≤ n)] at hh
  exact hh.trans (Periodic.far_half hn (by omega : n ≤ a+n) (by omega) (by omega : 3*n ≤ 2*u)).le

theorem exact_sufficiency {n a k : ℕ} (hb : cutoffBase ≤ n) (ha : 100*a ≤ n)
    (hr : ram k ≤ a+n) : SeparatedFrom a n k := by
  have hn := large_at hb
  have h₀ := hn.mature.floor
  have hy : n ≤ a+n := by omega
  have h' : 100*(a+n) ≤ 101*n := by omega
  have hk := (ram_spec k).2 _ hr
  intro m hm
  by_cases hs : 4*(m+n) ≤ n^2
  · apply separated_low hs
    by_cases he : m ≤ n
    · exact count_iff.mpr (((ram_spec k).2 (m+n) (by omega)).trans (Sharp.half_lower he))
    have ht := Periodic.rival hn hy h' (by omega : n ≤ m) (by omega)
    exact transfer (hk.trans ht.le) (le_refl _) (le_refl _) (by omega) (.inl le_rfl)
  have he : 8*n ≤ n^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  have hmn : n ≤ m := by omega
  have hw := rows_quarter_at explicit_control (by omega : cutoffBase ≤ 2*m)
    (base_bound.trans (hb.trans hmn)) (by have := hn.1;omega : 61280 ≤ n) (lt_of_not_ge hs)
  have hh := count_upper hn hy h'
  exact separated_rows (by omega)

theorem exact_all {n a : ℕ} (hn : cutoffBase ≤ n) (ha : 100*a ≤ n) (k : ℕ) :
    (From a n k ↔ ram k ≤ a+n) ∧ (SeparatedFrom a n k ↔ ram k ≤ a+n) := by
  have h : SeparatedFrom a n k → From a n k :=
    fun H m hm => separated_implies (H m hm)
  have h₁ := exact_necessity (k:=k) (large_at hn) ha
  have h₂ := exact_sufficiency (k:=k) hn ha
  exact ⟨⟨h₁,h ∘ h₂⟩,⟨h₁ ∘ h,h₂⟩⟩

theorem moving_minimum {n a : ℕ} (hn : cutoffBase ≤ n) (ha : 100*a ≤ n) :
    worstFrom a n = ramCount (a+n) :=
  (ramCount_eq fun k => from_iff.symm.trans (exact_all hn ha k).1).symm

theorem exact_base {n : ℕ} (hn : cutoffBase ≤ n) (k : ℕ) :
    (Covers n k ↔ ram k ≤ n+1) ∧ (AllOffsets n k ↔ ram k ≤ n) := by
  have hb := (large_at hn).mature.floor
  constructor
  · have he := (exact_all hn (by omega : 100*1 ≤ n) k).1
    rw [Nat.add_comm 1] at he
    exact he
  · have he := (exact_all hn (by omega : 100*0 ≤ n) k).1
    rw [zero_add] at he
    exact ⟨fun h => he.mp (fun m _ => h m),fun h m => he.mpr h m (Nat.zero_le _)⟩

theorem exact_minima {n : ℕ} (hn : cutoffBase ≤ n) :
    worst n = ramCount (n+1) ∧ minimumAll n = ramCount n :=
  ⟨(ramCount_eq fun k => covers_worst.symm.trans (exact_base hn k).1).symm,
    (ramCount_eq fun k => all_minimum.symm.trans (exact_base hn k).2).symm⟩

theorem endpoint_minimum {n : ℕ} (hn : cutoffBase ≤ n) (k : ℕ) :
    Inclusive n k ↔ ram k ≤ n+1 :=
  (inclusive_iff n k).trans (exact_base (hn.trans (Nat.le_succ n)) k).2

theorem moving_threshold {a k : ℕ} (hk : 0 < k) (ha : 101*a ≤ ram k)
    (hb : cutoffBase+a ≤ ram k) :
    IsLeast {n : ℕ | ∀ t ≥ n, From a t k} (ram k-a) ∧
    IsLeast {n : ℕ | ∀ t ≥ n, SeparatedFrom a t k} (ram k-a) ∧
    count a (ram k-a-1) = k-1 := by
  have h₀ : 1024 ≤ cutoffBase := (large_at le_rfl).mature.floor
  have he : count a (ram k-a-1) = k-1 := by
    rw [eq_half (by omega),show a+(ram k-a-1) = ram k-1 by omega,previous_value hk]
  have hupper (t : ℕ) (ht : ram k-a ≤ t) : SeparatedFrom a t k :=
    exact_sufficiency (by omega) (by omega) (by omega)
  have hlower {n : ℕ} (hn : ∀ t ≥ n, From a t k) : ram k-a ≤ n := by
    by_contra! ht
    have hc := count_lb (hn (ram k-a-1) (by omega) a le_rfl)
    omega
  exact ⟨⟨fun t ht m hm => separated_implies (hupper t ht m hm),fun _ h => hlower h⟩,
    ⟨hupper,fun _ h => hlower fun t ht m hm => separated_implies (h t ht m hm)⟩,he⟩

theorem exact_thresholds {k : ℕ} (hk : 0 < k) (hb : cutoffBase < ram k) :
    IsLeast {n : ℕ | ∀ t ≥ n, Covers t k} (ram k-1) ∧
    IsLeast {n : ℕ | ∀ t ≥ n, AllOffsets t k} (ram k) ∧
    IsLeast {n : ℕ | ∀ t ≥ n, Inclusive t k} (ram k-1) := by
  have hf : 1024 ≤ cutoffBase := (large_at le_rfl).mature.floor
  have h₁ := (moving_threshold (a:=1) hk (by omega) (by omega)).1
  have h₀ := (moving_threshold (a:=0) hk (by omega) (by omega)).1
  rw [Nat.sub_zero] at h₀
  have hz : IsLeast {n : ℕ | ∀ t ≥ n, AllOffsets t k} (ram k) :=
    ⟨fun t ht m => h₀.1 t ht m (Nat.zero_le _), fun _ h => h₀.2 (fun t ht m _ => h t ht m)⟩
  refine ⟨h₁,hz,⟨fun t ht => (inclusive_iff t k).mpr (hz.1 _ (by omega)),?_⟩⟩
  intro n hn
  have he : ram k ≤ n+1 := by
    apply hz.2
    rintro (_|t) ht
    · omega
    · exact (inclusive_iff t k).mp (hn t (by omega))
  omega

end E137Proof.Explicit
