import Outer420
import ExplicitMinimum137
import Transition137

/-!
# Explicit tests for the least length with a variable lower offset
-/

namespace E137Proof.Explicit
open Real E137Proof.Sharp E137Proof.Elementary

lemma stable_log {n t k : ℕ} (hn : Periodic.large n)
    (hs : k * log n ≤ 0.89 * n) (ht : n ≤ t) :
    k * log t ≤ 0.89 * t := by
  have h₀ := hn.mature.floor
  have hr : (n:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk : (k:ℝ) ≤ 0.89*n :=
    (le_mul_of_one_le_right (Nat.cast_nonneg k) (by linarith only [hn.2] : 1 ≤ log n)).trans hs
  have he := log_le_sub_one_of_pos (div_pos (hp.trans_le hr) hp)
  rw [log_div (hp.trans_le hr).ne' hp.ne'] at he
  have h₁ := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) k)
  have h₂ : (k:ℝ)*(t / (n:ℝ) - 1) ≤ 0.89*((t:ℝ)-n) := calc
    _ ≤ (0.89*n) * (t / (n:ℝ) - 1) :=
      mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr ((one_le_div hp).mpr hr))
    _ = _ := by rw [mul_assoc,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one]
  linarith only [h₁,h₂,hs]

lemma useful_log {n y k : ℕ} (hn : Periodic.large n) (h : n ≤ y) (hy : 200*y ≤ 301*n)
    (hk : k ≤ halfCount y) : k * log n ≤ 0.89 * n := by
  have hb := hn.mature.floor
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr := log_le_log hp (Nat.cast_le.mpr h)
  have hc := (Periodic.weighted_half (by omega : 0 < y)).1.trans
    (Periodic.theta_limits (hn.mature.mono h)).2.1
  have h₁ : 0.9999 * log n ≤ log y - log 2 := by
    linarith only [hr,hn.2,Real.log_two_lt_d9]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) (halfCount y))
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hk) (log_natCast_nonneg n)
  have hu : 200*(y:ℝ) ≤ 301*n := by exact_mod_cast hy
  linarith only [hc,h₂,h₃,hu,hp]

theorem outer_rows {n m k : ℕ} (hn : cutoffBase ≤ n) (hm : n ≤ m)
    (hs : k * log n ≤ 0.89 * n) : Separated m n k := by
  have hl := large_at hn
  by_cases h : 4*(m+n) ≤ n^2
  · apply separated_low h
    apply count_iff.mpr
    have hu := Periodic.outer_effective hl hm (by omega)
    exact (Nat.cast_le (α:=ℝ)).mp (le_of_mul_le_mul_right (hs.trans hu) (by linarith only [hl.2]))
  have ht := mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg (α:=ℝ) k)
  have hk : 64*k ≤ n := by
    have hv : 64*(k:ℝ) ≤ n := by linarith only [hs,ht,Nat.cast_nonneg (α:=ℝ) n]
    exact_mod_cast hv
  have hw := rows_quarter_at explicit_control (by omega : cutoffBase ≤ 2*m)
    (base_bound.trans (hn.trans hm)) (by have := hl.1;omega : 61280 ≤ n) (lt_of_not_ge h)
  exact separated_rows (by omega)

theorem last_failure_test {n a k : ℕ} (hn : cutoffBase ≤ n) (ha : a ≤ n)
    (hs : k * log n ≤ 0.89 * n) :
    ((∀ t ≥ n, From a t k) ↔ edge a k ≤ a+n) ∧
    ((∀ t ≥ n, SeparatedFrom a t k) ↔ edge a k ≤ a+n) := by
  have hl := large_at hn
  have h₀ := hl.mature.floor
  have lift : (∀ t ≥ n, SeparatedFrom a t k) → ∀ t ≥ n, From a t k :=
    fun h t ht m hm => separated_implies (h t ht m hm)
  have lo : (∀ t ≥ n, From a t k) → edge a k ≤ a+n := by
    intro he
    exact (edge_correct ha (by omega)).mpr (fun t ht => count_lb (he t ht a le_rfl))
  have hi : edge a k ≤ a+n → ∀ t ≥ n, SeparatedFrom a t k := by
    intro he t ht m hm
    by_cases hu : m ≤ t
    · have he' : 8*t ≤ t^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
      exact separated_low (by omega) (count_iff.mpr (edge_low (by omega) he t ht m hm hu))
    exact outer_rows (hn.trans ht) (by omega) (stable_log hl hs ht)
  exact ⟨⟨lo,lift ∘ hi⟩,⟨lo ∘ lift,hi⟩⟩

theorem three_radius {n a : ℕ} (hn : cutoffBase ≤ n) (ha : 2*a ≤ n) (k : ℕ) :
    ((∀ t ≥ n, From a t k) ↔ ram k ≤ a+n) ∧
    ((∀ t ≥ n, SeparatedFrom a t k) ↔ ram k ≤ a+n) := by
  have hl := large_at hn
  have h₀ := hl.mature.floor
  have lift : (∀ t ≥ n, SeparatedFrom a t k) → ∀ t ≥ n, From a t k :=
    fun h t ht m hm => separated_implies (h t ht m hm)
  have lo : (∀ t ≥ n, From a t k) → ram k ≤ a+n := by
    intro he
    apply (ram_le (by omega)).mpr
    intro y hy
    have h := count_lb (he (y-a) (by omega) a le_rfl)
    rwa [eq_half (by omega),show a+(y-a)=y by omega] at h
  have hi : ram k ≤ a+n → ∀ t ≥ n, SeparatedFrom a t k := by
    intro he
    have hs := useful_log hl (by omega : n ≤ a+n) (by omega) ((ram_spec k).2 _ he)
    exact (last_failure_test hn (by omega : a ≤ n) hs).2.mpr ((edge_le a k).trans he)
  exact ⟨⟨lo,lift ∘ hi⟩,⟨lo ∘ lift,hi⟩⟩

theorem shift_rule {k a : ℕ} (hk : 0 < k) (ha : 3*a < ram k)
    (hb : cutoffBase+a ≤ ram k) :
    IsLeast {n : ℕ | ∀ t ≥ n, From a t k} (ram k-a) ∧
    IsLeast {n : ℕ | ∀ t ≥ n, SeparatedFrom a t k} (ram k-a) ∧
    count a (ram k-a-1) = k-1 := by
  have hh := three_radius (by omega : cutoffBase ≤ ram k-a) (by omega : 2*a ≤ ram k-a) k
  have he : count a (ram k-a-1) = k-1 := by
    rw [eq_half (by omega),show a+(ram k-a-1) = ram k-1 by omega,previous_value hk]
  have hlower {n : ℕ} (hn : ∀ t ≥ n, From a t k) : ram k-a ≤ n := by
    by_contra! ht
    have hc := count_lb (hn (ram k-a-1) (by omega) a le_rfl)
    omega
  exact ⟨⟨hh.1.mpr (by omega),fun _ h => hlower h⟩,
    ⟨hh.2.mpr (by omega),fun _ h => hlower fun t ht m hm => separated_implies (h t ht m hm)⟩,he⟩

lemma first_nat {P : ℕ → Prop} {r : ℕ} (hp : 0 < r) (h : ∀ t ≥ r, P t) :
    IsLeast {n : ℕ | ∀ t ≥ n, P t} r ↔ ¬∀ t ≥ r-1, P t := by
  constructor
  · intro he h'
    have : r ≤ r-1 := he.2 h'
    omega
  intro he
  refine ⟨h,?_⟩
  intro m hm
  by_contra! hlt
  exact he (fun t ht => hm t (by omega))

theorem first_change {a k : ℕ} (hk : 0 < k) (hb : 2*cutoffBase ≤ ram k)
    (ha : 200*a ≤ 67*ram k) :
    (IsLeast {n : ℕ | ∀ t ≥ n, From a t k} (ram k-a) ↔
       ∀ p : ℕ, p.Prime → p ≤ a → 3*p < ram k) ∧
    (IsLeast {n : ℕ | ∀ t ≥ n, SeparatedFrom a t k} (ram k-a) ↔
       ∀ p : ℕ, p.Prime → p ≤ a → 3*p < ram k) := by
  have h₀ : 1024 ≤ cutoffBase := (large_at le_rfl).mature.floor
  let r := ram k-a
  have hn : cutoffBase ≤ r-1 := by unfold r;omega
  have hr : 0 < r := by omega
  have h₁ : a ≤ r-1 := by unfold r;omega
  have he : a+r=ram k := by unfold r;omega
  have hs := useful_log (large_at hn) (by omega : r-1 ≤ ram k)
    (by unfold r;omega) (ram_value hk).2.ge
  have ht := last_failure_test hn h₁ hs
  have hu := last_failure_test (by omega : cutoffBase ≤ r) (by omega : a ≤ r)
    (stable_log (large_at hn) hs (by omega : r-1 ≤ r))
  have hv := edge_le a k
  have hw : edge a k ≤ a+r := by omega
  have hp : (¬edge a k ≤ a+(r-1)) ↔ edge a k = ram k := by omega
  exact ⟨(first_nat hr (hu.1.mpr hw)).trans ((not_congr ht.1).trans (hp.trans (edge_boundary hk))),
    (first_nat hr (hu.2.mpr hw)).trans ((not_congr ht.2).trans (hp.trans (edge_boundary hk)))⟩

end E137Proof.Explicit
