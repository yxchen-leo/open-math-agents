import Outer137
import Transition137

/-!
# The exact moving threshold until the offset approaches the length

The finite maximum in edge gives the last failing endpoint, with no
unbounded search over starting points. This applies to every lower
offset a with a ≤ (3/8-c) R_k, for any fixed c>0 and all large k.
The k witnesses can be required on k separate entries.
-/

namespace E137Proof.Sharp
open Filter Finset Real

lemma count_le_pi (m n : ℕ) : count m n ≤ Nat.primeCounting (m+n) := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply card_le_card
  intro p h
  obtain ⟨hp,hd,_⟩ := mem_simples.mp h
  obtain ⟨x,hx,hpx⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp hd
  obtain ⟨hx1,hx2⟩ := mem_Ioc.mp hx
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega : 0 < x) hpx).trans hx2,hp⟩

lemma separated_to_diagonal :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, a ≤ n → ∀ k : ℕ, SeparatedFrom a n k ↔ From a n k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (E137Proof.Short.sparse_primes 10)
  filter_upwards [separated_iff,eventually_ge_atTop N] with n h hn
  intro a ha k
  refine ⟨fun hh m hm => separated_implies (hh m hm),?_⟩
  intro hf m hm
  have hx := (count_lb (hf a le_rfl)).trans (count_le_pi _ _)
  have := hN (a+n) (by omega)
  exact (h m k (by omega)).mpr (hf m hm)

lemma margin_grows {δ : ℝ} {a n t : ℕ}
    (ha : (a:ℝ)+δ*n ≤ n) (hn : 0 < n) (ht : n ≤ t) : (a:ℝ)+δ*t ≤ t := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht' : (n:ℝ) ≤ t := by exact_mod_cast ht
  have hδ : δ ≤ 1 := by
    apply le_of_mul_le_mul_right _ hn'
    linarith only [ha,Nat.cast_nonneg (α:=ℝ) a]
  linarith only [ha,mul_le_mul_of_nonneg_right hδ (sub_nonneg.mpr ht')]

theorem all_tails {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ, (a:ℝ)+δ*n ≤ n → ∀ k : ℕ,
      ((∀ t ≥ n, From a t k) ↔ edge a k ≤ a+n) ∧
      ((∀ t ≥ n, SeparatedFrom a t k) ↔ edge a k ≤ a+n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((away_diagonal hδ).and separated_to_diagonal)
  filter_upwards [eventually_ge_atTop (N+6)] with n hn
  intro a ha k
  have ha' : a ≤ n := by exact_mod_cast (show (a:ℝ) ≤ n by
    linarith only [ha,mul_nonneg hδ.le (Nat.cast_nonneg (α:=ℝ) n)])
  have h : (∀ t ≥ n, From a t k) ↔ edge a k ≤ a+n := by
    refine ⟨fun hf => (edge_correct ha' (by omega)).mpr
      (fun t ht => count_lb (hf t ht a le_rfl)),?_⟩
    intro he t ht m hm
    apply count_iff.mpr
    rcases le_total m t with hmt|hmt
    · exact edge_low (by omega) he t ht m hm hmt
    have hl := (edge_correct ha' (by omega)).mp he t ht
    exact hl.trans ((hN t (by omega)).1 a (margin_grows ha (by omega) ht) m hmt).le
  refine ⟨h,?_⟩
  rw [←h]
  exact forall_congr' fun t => forall_congr' fun ht =>
    (hN t (by omega)).2 a (by omega) k

lemma near_floor {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ, 8*(a:ℝ)+δ*ram k ≤ 3*ram k →
      ∃ n ≥ N, (a:ℝ)+(δ/8)*n ≤ n ∧ a+n < edge a k := by
  have he : 0 < δ/8 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((first_two he).and (half_est he))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (absorb_const hδ 14)
  filter_upwards [eventually_ge_atTop (B+3*(N+M)+32)] with k hk
  intro a ha
  let r := ram k
  let n := 3*r/8
  change 8*(a:ℝ)+δ*r ≤ 3*r at ha
  have hr : k ≤ r := k_le_ram k
  have hn : N ≤ n ∧ M ≤ n ∧ 6 ≤ n ∧ r ≤ 3*n ∧ 2*n ≤ r ∧
      8*n ≤ 3*r ∧ 3*r ≤ 8*n+7 := by unfold n;omega
  have hd' : 14 ≤ δ*r := hB r (by omega)
  have hl : 8*(n:ℝ) ≤ 3*r := by exact_mod_cast hn.2.2.2.2.2.1
  have hu : 3*(r:ℝ) ≤ 8*n+7 := by exact_mod_cast hn.2.2.2.2.2.2
  have hδn : 0 < δ*(n:ℝ) := mul_pos hδ (by exact_mod_cast (show 0 < n by omega))
  have hδr := mul_le_mul_of_nonneg_left (show 2*(n:ℝ) ≤ r by
    exact_mod_cast hn.2.2.2.2.1) hδ.le
  have ham : (a:ℝ)+(δ/8)*n ≤ n := by linarith only [hd',ha,hu,hδr]
  refine ⟨n,hn.1,ham,?_⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have han : a ≤ n := by exact_mod_cast (show (a:ℝ) ≤ n by linarith only [ham,hδn])
  have h₁ := (abs_le.mp ((hM n (by omega)).1 a han)).2
  have h₂ := (abs_le.mp ((hM n (by omega)).2 r (by omega) (by omega))).1
  have hv : halfCount r = k := (ram_value (by omega : 0 < k)).2
  rw [hv] at h₂
  have hb : max (3*((n:ℝ)+a)) ((n:ℝ)+7*a) ≤ 8*n-3*(δ/8)*n := by
    apply max_le <;> linarith only [ham,hδn,hn']
  by_contra! hbad
  have hh := (edge_correct han (by omega)).mp hbad n le_rfl
  have hlc := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh : (k:ℝ) ≤ count a n)
    (log_nonneg (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n))
  linarith only [h₁,h₂,hb,hlc,hl,hδn]

theorem diagonal_law {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ, 8*(a:ℝ)+δ*ram k ≤ 3*ram k →
      IsLeast {n : ℕ | ∀ t ≥ n, From a t k} (edge a k-a) ∧
      IsLeast {n : ℕ | ∀ t ≥ n, SeparatedFrom a t k} (edge a k-a) ∧
      count a (edge a k-a-1) + 1 = k ∧
      (edge a k-a = ram k-a ↔ ∀ p : ℕ, p.Prime → p ≤ a → 3*p < ram k) := by
  have he : 0 < δ/8 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (all_tails he)
  filter_upwards [near_floor hδ (M+6),eventually_ge_atTop 1] with k h hk
  intro a ha
  obtain ⟨n,hn,hm,hlt⟩ := h a ha
  have he' := edge_le a k
  have han : a ≤ n := by
    exact_mod_cast (show (a:ℝ) ≤ n by
      linarith only [hm,mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) n)])
  let N := edge a k - a
  have hN : n < N := by unfold N;omega
  have hx : edge a k ≤ a+N := by unfold N;omega
  have hy := hM N (by omega) a (margin_grows hm (by omega) hN.le) k
  have hw : count a (N-1) + 1 = k := by
    rw [count_exact (by omega) (by omega),show a+(N-1) = edge a k-1 by unfold N;omega]
    exact edge_previous (by omega)
  have hfail : ¬ E137Proof.Elementary.HasPrimes a (N-1) k := by rw [count_iff];omega
  have hi : IsLeast {n : ℕ | ∀ t ≥ n, From a t k} N := by
    refine ⟨hy.1.mpr hx,?_⟩
    intro s hs
    by_contra! hh
    exact hfail (hs (N-1) (by omega) a le_rfl)
  refine ⟨hi,⟨hy.2.mpr hx,?_⟩,hw,?_⟩
  · intro s hs
    exact hi.2 (show ∀ t ≥ s, From a t k from
      fun t ht m hm' => separated_implies (hs t ht m hm'))
  · rw [← edge_boundary hk]
    omega

end E137Proof.Sharp

#print axioms E137Proof.Sharp.separated_to_diagonal
#print axioms E137Proof.Sharp.all_tails
#print axioms E137Proof.Sharp.diagonal_law
