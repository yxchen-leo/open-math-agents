import Jumps137

/-!
# Jumps in the least safe length

Consider increasing the lower offset one by one. Between R_k/3 and
7 R_k/20 the optimum decreases by one at every step, with an extra
decrease possible only at primes. Averaged over the primes in this
range, the extra decrease is asymptotic to 6 log R_k.
-/

namespace E137Proof.Sharp
open Filter Finset Real

noncomputable def startCut (k : ℕ) := (ram k-1)/3
noncomputable def lastCut (k : ℕ) := 7*ram k/20
noncomputable def steps (k : ℕ) := strip (startCut k) (lastCut k)

lemma cut_bounds {k : ℕ} (hk : 600 ≤ k) :
    startCut k ≤ lastCut k ∧ lastCut k ≤ ram k ∧
    100*startCut k + ram k ≤ 100*lastCut k ∧ ram k ≤ 3*lastCut k ∧
    3*startCut k < ram k ∧ ram k ≤ 3*startCut k+3 ∧
    8*(lastCut k:ℝ)+(1/5:ℝ)*ram k ≤ 3*ram k := by
  have := k_le_ram k
  have h : 20*lastCut k ≤ 7*ram k := by unfold lastCut;omega
  have hr : 20*(lastCut k:ℝ) ≤ 7*ram k := by exact_mod_cast h
  have hr' : 8*(lastCut k:ℝ)+(1/5:ℝ)*ram k ≤ 3*ram k := by linarith only [hr]
  refine ⟨?_,?_,?_,?_,?_,?_,hr'⟩ <;> simp only [startCut,lastCut] <;> omega

lemma step_weight {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, |(steps k).card * log (ram k) -
      ((lastCut k:ℝ)-startCut k)| ≤ ε*ram k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (strip_est (by positivity : 0 < ε/2))
  obtain ⟨M,hM⟩ := exists_nat_gt (6/ε)
  have hmr := (div_lt_iff₀ hε).mp hM
  obtain ⟨B,hB⟩ := eventually_atTop.mp (E137Proof.Short.sparse_primes M)
  filter_upwards [eventually_ge_atTop (2*N+B+600)] with k hk
  let n := ram k/2
  have hkr := k_le_ram k
  obtain ⟨hab,hbr,_,_,_,hra,_⟩ := cut_bounds (show 600 ≤ k by omega)
  have hn : N ≤ n ∧ 1 ≤ n ∧ n ≤ ram k ∧ ram k ≤ 3*n ∧ n ≤ 3*startCut k := by
    unfold n;omega
  have he := hN n (by omega) (startCut k) (lastCut k) (by omega) hab (by omega)
  have hc : (steps k).card ≤ Nat.primeCounting (ram k) := by
    rw [steps,exact_strip]
    exact (Nat.sub_le _ _).trans (Nat.monotone_primeCounting hbr)
  have hcnt : (M:ℝ)*(steps k).card ≤ ram k := by
    exact_mod_cast (Nat.mul_le_mul_left M hc).trans (hB (ram k) (by omega))
  have hsmall : 3*((steps k).card:ℝ) ≤ ε/2*ram k := by
    have h₁ := mul_le_mul_of_nonneg_left hcnt hε.le
    have h₂ := mul_le_mul_of_nonneg_right hmr.le (Nat.cast_nonneg (α:=ℝ) (steps k).card)
    linarith only [h₁,h₂]
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnr : (n:ℝ) ≤ ram k := by exact_mod_cast (show n ≤ ram k by omega)
  have hru : (ram k:ℝ) ≤ 3*n := by exact_mod_cast (show ram k ≤ 3*n by omega)
  have hll := log_le_log hnp hnr
  have hlu := log_le_log (hnp.trans_le hnr) hru
  rw [log_mul (by norm_num) hnp.ne'] at hlu
  have hgap : log (ram k) - log n ≤ 3 := by
    linarith only [hlu,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h₁ := mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg (α:=ℝ) (steps k).card)
  have h₂ := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg (α:=ℝ) (steps k).card)
  change |(steps k).card * log n - ((lastCut k:ℝ)-startCut k)| ≤ ε/2*n at he
  rw [abs_le] at he ⊢
  have h₃ := mul_le_mul_of_nonneg_left hnr hε.le
  constructor <;> linarith only [he,h₁,h₂,h₃,hsmall]

theorem jump_average {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (steps k).Nonempty ∧
      |(∑ p ∈ steps k, ((edge (p-1) k:ℝ)-edge p k)) -
        6*((steps k).card:ℝ)*log (ram k)| ≤ ε*(steps k).card*log (ram k) := by
  let η := min (1/400:ℝ) (ε/4096)
  have hη : 0 < η := by unfold η;positivity
  have hη' : η ≤ 1/400 := min_le_left _ _
  have hη'' : η ≤ ε/4096 := min_le_right _ _
  obtain ⟨B,hB⟩ := eventually_atTop.mp (absorb_const hη 6)
  filter_upwards [step_weight hη,edge_profile (by norm_num : (0:ℝ)<1/5) hη,
    eventually_ge_atTop (B+600)] with k hs h hk
  have hkr := k_le_ram k
  obtain ⟨hab,_,hw,hbl,hal,har,hb⟩ := cut_bounds (show 600 ≤ k by omega)
  have he := h _ hbl hb
  have h₀ : edge (startCut k) k = ram k := (edge_boundary (by omega : 0 < k)).mpr
    (fun p _ hp => by omega)
  have h₁ : 100*(startCut k:ℝ)+ram k ≤ 100*lastCut k := by exact_mod_cast hw
  have h₂ : 3*(startCut k:ℝ) ≤ ram k := by exact_mod_cast hal.le
  have h₃ : (ram k:ℝ) ≤ 3*startCut k+3 := by exact_mod_cast har
  have h₄ := hB (ram k) (by omega)
  have h₅ := mul_le_mul_of_nonneg_right hη' (Nat.cast_nonneg (α:=ℝ) (ram k))
  have h₆ := mul_le_mul_of_nonneg_right hη'' (Nat.cast_nonneg (α:=ℝ) (ram k))
  rw [abs_le] at hs he
  have hlarge : (ram k:ℝ) ≤ 200*((steps k).card:ℝ)*log (ram k) := by
    linarith only [h₁,h₅,hs.1,h₄]
  have hnon : (steps k).Nonempty := by
    apply card_pos.mp
    by_contra! hz
    rw [show (steps k).card=0 by omega,Nat.cast_zero,mul_zero,zero_mul] at hlarge
    have : (0:ℝ) < ram k := by exact_mod_cast (ram_spec k).1
    linarith only [this,hlarge]
  refine ⟨hnon,?_⟩
  have hsum : (∑ p ∈ steps k, ((edge (p-1) k:ℝ)-edge p k)) =
      (ram k:ℝ)-edge (lastCut k) k := (edge_sum hab k).trans (by rw [h₀])
  rw [hsum,abs_le]
  have h₇ := mul_le_mul_of_nonneg_left hlarge hε.le
  constructor <;> linarith only [hs,he,h₂,h₃,h₄,h₆,h₇]

end E137Proof.Sharp

#print axioms E137Proof.Sharp.step_weight
#print axioms E137Proof.Sharp.jump_average
