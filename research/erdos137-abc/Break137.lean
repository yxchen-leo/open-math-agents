import Average137

/-!
# First departure from R_k-a and jumps of the true least safe length

The first change occurs when the lower offset reaches the first prime
p with 3p ≥ R_k. For every sufficiently large k there is a single prime
offset where increasing a by one saves at least 1+(6-ε) log R_k terms.
-/

namespace E137Proof.Sharp
open Finset Filter Real

noncomputable def cutPrime (k : ℕ) := sInf {p : ℕ | p.Prime ∧ ram k ≤ 3*p}

noncomputable def leastWidth (a k : ℕ) := sInf {n : ℕ | ∀ t ≥ n, From a t k}

lemma cutPrime_mem (k : ℕ) : (cutPrime k).Prime ∧ ram k ≤ 3*cutPrime k := by
  obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (ram k)
  have hne : {p : ℕ | p.Prime ∧ ram k ≤ 3*p}.Nonempty := ⟨p,hp,by omega⟩
  exact Nat.sInf_mem hne

lemma cutPrime_test (a k : ℕ) :
    a < cutPrime k ↔ ∀ p : ℕ, p.Prime → p ≤ a → 3*p < ram k := by
  constructor
  · intro ha p hp hpa
    by_contra! h
    have hc : cutPrime k ≤ p := Nat.sInf_le ⟨hp,h⟩
    omega
  · intro h
    obtain ⟨hp,hr⟩ := cutPrime_mem k
    by_contra! hh
    exact hr.not_gt (h _ hp hh)

theorem first_break :
    ∀ᶠ k : ℕ in atTop, cutPrime k ≤ lastCut k ∧
      ∀ a ≤ lastCut k, a < edge a k ∧ leastWidth a k = edge a k-a ∧
        (leastWidth a k = ram k-a ↔ a < cutPrime k) ∧
        IsLeast {n : ℕ | ∀ t ≥ n, SeparatedFrom a t k} (leastWidth a k) ∧
        count a (leastWidth a k-1) + 1 = k := by
  have hd : (0:ℝ)<1/5 := by norm_num
  filter_upwards [jump_average (by norm_num : (0:ℝ)<1),diagonal_law hd,near_floor hd 6,
    eventually_ge_atTop 600] with k h hm hf hk
  obtain ⟨p,hp⟩ := h.1
  obtain ⟨h₁,h₂,h₃⟩ := strip_aux hp
  have h₄ : ram k ≤ 3*p := by unfold startCut at h₁;omega
  have h₅ : cutPrime k ≤ p := Nat.sInf_le ⟨h₃,h₄⟩
  refine ⟨h₅.trans h₂,?_⟩
  intro a ha
  have h₆ := (cut_bounds hk).2.2.2.2.2.2
  have h₇ : 8*(a:ℝ)+(1/5:ℝ)*ram k ≤ 3*ram k := by
    linarith only [h₆,(Nat.cast_le.mpr ha : (a:ℝ) ≤ lastCut k)]
  obtain ⟨n,_,_,hn⟩ := hf a h₇
  obtain ⟨hl,hs,hw,he⟩ := hm a h₇
  have heq : leastWidth a k = edge a k-a := by
    apply Nat.le_antisymm
    · exact Nat.sInf_le hl.1
    · exact hl.2 (Nat.sInf_mem ⟨_,hl.1⟩)
  rw [heq,cutPrime_test]
  exact ⟨by omega,rfl,he,hs,hw⟩

theorem drop_at_prime {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ ram k ≤ 3*p ∧ 20*p ≤ 7*ram k ∧
      1+(6-ε)*log (ram k) ≤ (leastWidth (p-1) k:ℝ)-leastWidth p k := by
  filter_upwards [jump_average hε,first_break] with k h hb
  let f : ℕ → ℝ := fun p => (edge (p-1) k:ℝ)-edge p k
  obtain ⟨p,hp,hmax⟩ := (steps k).exists_max_image f h.1
  have hs : (∑ q ∈ steps k, f q) ≤ (steps k).card * f p := by
    refine (sum_le_sum hmax).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  have hl := (abs_le.mp h.2).1
  change -(ε*(steps k).card*log (ram k)) ≤
    (∑ p ∈ steps k, f p) - 6*((steps k).card:ℝ)*log (ram k) at hl
  have he : (6-ε)*log (ram k) ≤ f p := by
    have hc : (0:ℝ) < (steps k).card := by exact_mod_cast card_pos.mpr h.1
    apply le_of_mul_le_mul_left _ hc
    linarith only [hs,hl]
  obtain ⟨ha,hu,hprime⟩ := strip_aux hp
  have hp' := hprime.pos
  refine ⟨p,hprime,by unfold startCut at ha;omega,by unfold lastCut at hu;omega,?_⟩
  obtain ⟨h₁,h₂,_⟩ := hb.2 (p-1) (by omega)
  obtain ⟨h₃,h₄,_⟩ := hb.2 p hu
  rw [h₂,h₄,Nat.cast_sub h₁.le,Nat.cast_sub h₃.le,Nat.cast_sub hp',Nat.cast_one]
  unfold f at he
  linarith only [he]

end E137Proof.Sharp

#print axioms E137Proof.Sharp.first_break
#print axioms E137Proof.Sharp.drop_at_prime
