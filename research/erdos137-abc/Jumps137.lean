import Moving137

/-!
# How the exact threshold changes with the first admissible offset

Writing R = R_k, we have T(a,k)=R up to the first prime at least R/3.
For R/3 ≤ a ≤ (3/8-c)R the new endpoint is 3R-6a+o(R), uniformly.
Only primes change T. The changes telescope exactly over any interval.
-/

namespace E137Proof.Sharp
open Filter Finset Real

lemma arithmetic_edge {a k : ℕ} (h : 0 < edge a k) :
    halfCount (ram k) =
      halfCount (edge a k) + (strip ((edge a k-1)/3) a).card := by
  obtain ⟨j,hj,hy,hh⟩ := edge_index h
  have hk : 0 < k := by omega
  rw [hy,(ram_value hk).2,(ram_value hj).2,exact_strip]
  exact hh.symm

theorem edge_profile {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ a : ℕ, ram k ≤ 3*a → 8*(a:ℝ)+δ*ram k ≤ 3*ram k →
      |(edge a k:ℝ)+6*a-3*ram k| ≤ ε*ram k := by
  have he : 0 < ε/16 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((half_est he).and (strip_est he))
  obtain ⟨B,hB⟩ := eventually_atTop.mp (absorb_const hε 12)
  filter_upwards [near_floor hδ 6,eventually_ge_atTop (2*M+B+100)] with k h hk
  intro a ha ha'
  obtain ⟨q,hq,hq',hqe⟩ := h a ha'
  have haq : a ≤ q := by
    have hd := mul_nonneg (by positivity : 0 ≤ δ/8) (Nat.cast_nonneg (α:=ℝ) q)
    exact_mod_cast (show (a:ℝ) ≤ q by linarith only [hq',hd])
  let r := ram k
  let y := edge a k
  let n := r/2
  let u := (y-1)/3
  have hr : k ≤ r := k_le_ram k
  have hy : 2*a < y ∧ y ≤ r := ⟨by unfold y;omega,edge_le a k⟩
  change r ≤ 3*a at ha
  have hn : M ≤ n ∧ n ≤ y ∧ n ≤ r ∧ r ≤ 3*n ∧ n ≤ 3*u ∧ u ≤ a ∧
      a ≤ 65536*n ∧ 3*u ≤ y ∧ y ≤ 3*u+3 := by unfold n u;omega
  have hh := hM n hn.1
  have h₁ := hh.1 r (by omega) (by omega)
  have h₂ := hh.1 y (by omega) (by omega)
  have h₃ := hh.2 u a (by omega) (by omega) (by omega)
  have hx : halfCount r = halfCount y + (strip u a).card :=
    arithmetic_edge (show 0 < y by omega)
  have hfull := congrArg (fun z : ℕ => (z:ℝ)*log n) hx
  simp only [Nat.cast_add,add_mul] at hfull
  have ht : 3*(u:ℝ) ≤ y := by exact_mod_cast (show 3*u ≤ y by omega)
  have ht' : (y:ℝ) ≤ 3*u+3 := by exact_mod_cast (show y ≤ 3*u+3 by omega)
  have hnr := mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ r by exact_mod_cast
    (show n ≤ r by omega)) hε.le
  have hεr := hB r (by omega)
  change |(y:ℝ)+6*a-3*r| ≤ ε*r
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,hfull,ht,ht',hnr,hεr]

lemma edge_antitone (k : ℕ) : Antitone (fun a => edge a k) := by
  intro a b hab
  apply edge_tail.mpr
  intro y hy
  have hh := (edge_tail (a:=a) (k:=k)).mp le_rfl y hy
  exact hh.trans (Nat.add_le_add_left (excess_mono hab) _)

lemma edge_stable (k b : ℕ) (hb : ¬(b+1).Prime) : edge (b+1) k = edge b k := by
  have he : Nat.primeCounting (b+1) = Nat.primeCounting b := by
    rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_succ,if_neg hb]
  unfold edge
  congr 1
  funext j
  have h' : excess (b+1) (ram j-1) = excess b (ram j-1) := by unfold excess;rw [he]
  by_cases ht : j + excess b (ram j-1) ≤ k
  · rw [if_pos (by rw [h'];exact ht),if_pos ht]
  · rw [if_neg (by rw [h'];exact ht),if_neg ht]

theorem edge_sum {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    ∑ p ∈ strip a b, ((edge (p-1) k:ℝ)-edge p k) = (edge a k:ℝ)-edge b k := by
  induction b, hab using Nat.le_induction with
  | base => simp [strip]
  | succ b hb ih =>
    by_cases hp : (b+1).Prime
    · have he : strip a (b+1) = insert (b+1) (strip a b) := by
        ext p
        rw [mem_insert,mem_strip,mem_strip]
        by_cases he : p=b+1
        · subst p
          simp [hp,show a < b+1 by omega]
        · simp only [he,false_or]
          have h : p ≤ b+1 ↔ p ≤ b := by omega
          rw [h]
      have hn : b+1 ∉ strip a b := fun h => (Nat.lt_succ_self b).not_ge (strip_aux h).2.1
      rw [he,sum_insert hn,ih,Nat.add_sub_cancel]
      ring
    · have he : strip a (b+1) = strip a b := by
        unfold strip
        rw [Nat.primesLE_succ,if_neg hp]
      rw [he,ih,edge_stable k b hp]

end E137Proof.Sharp

#print axioms E137Proof.Sharp.edge_profile
#print axioms E137Proof.Sharp.edge_antitone
#print axioms E137Proof.Sharp.edge_sum
