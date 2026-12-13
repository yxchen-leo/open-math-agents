import Half

/-!
# The exact threshold in terms of Ramanujan primes

Ramanujan primes are defined by the minimum r such that all intervals
(u/2,u] for u ≥ r contain k primes. Integer u suffices because both
prime counting functions are constant for u in [j,j+1).
See S. Venkat, Theorem 1.1, https://hexagonmath.org/pdf/2611.00598v1 .
The two offsets in the conclusions matter: the Lean target omits m=0.
-/

namespace E137Proof.Sharp
open Finset Filter
open E137Proof.Elementary

noncomputable def ram (k : ℕ) := sInf {r : ℕ | 0 < r ∧ ∀ u ≥ r, k ≤ halfCount u}

def Covers (n k : ℕ) := ∀ m : ℕ, 0 < m → HasPrimes m n k

def AllOffsets (n k : ℕ) := ∀ m : ℕ, HasPrimes m n k

lemma count_iff {m n k : ℕ} : HasPrimes m n k ↔ k ≤ count m n := by
  refine ⟨count_lb,fun h => ?_⟩
  obtain ⟨P,hP,hc⟩ := exists_subset_card_eq (show k ≤ (simples m n).card from h)
  exact ⟨P,hc,fun p hp => mem_simples.mp (hP hp)⟩

lemma ram_exists (k : ℕ) : {r : ℕ | 0 < r ∧ ∀ u ≥ r, k ≤ halfCount u}.Nonempty := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (low.and (eventually_bound k))
  refine ⟨N+3,by omega,?_⟩
  intro u hu
  have h : 2 ≤ u-1 := by omega
  obtain ⟨h₁,h₂⟩ := hN (u-1) (by omega)
  have hs : 1+(u-1) ≤ (u-1)^2 := by nlinarith
  have hc := count_lb (h₁ 1 (by decide) hs k h₂)
  rwa [one_half (by omega),show 1+(u-1)=u by omega] at hc

lemma ram_spec (k : ℕ) : 0 < ram k ∧ ∀ u ≥ ram k, k ≤ halfCount u :=
  Nat.sInf_mem (ram_exists k)

lemma ram_le {n k : ℕ} (hn : 0 < n) :
    ram k ≤ n ↔ ∀ u ≥ n, k ≤ halfCount u := by
  refine ⟨fun h u hu => (ram_spec k).2 u (h.trans hu),fun h => ?_⟩
  exact Nat.sInf_le ⟨hn,h⟩

lemma half_le (n : ℕ) : halfCount n ≤ n := by
  rw [←strip_half]
  have hsub : strip (n/2) n ⊆ Ioc 0 n := by
    intro p hp
    obtain ⟨_,hu,hp⟩ := strip_aux hp
    exact mem_Ioc.mpr ⟨hp.pos,hu⟩
  exact (card_le_card hsub).trans_eq (by simp)

lemma k_le_ram (k : ℕ) : k ≤ ram k :=
  ((ram_spec k).2 _ le_rfl).trans (half_le _)

lemma covers_worst {n k : ℕ} : Covers n k ↔ k ≤ worst n := by
  constructor
  · intro hc
    obtain ⟨m,hm,he⟩ := worst_attained n
    exact (count_lb (hc m hm)).trans he.le
  · intro hk m hm
    exact count_iff.mpr (hk.trans (worst_le m n hm))

theorem covers_eventually (habc : FiniteABC) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, Covers n k ↔ ram k ≤ n+1 := by
  filter_upwards [near habc,distant,eventually_ge_atTop 6] with n hn hd hn'
  intro k
  rw [ram_le (by omega)]
  constructor
  · intro h u hu
    let m := u-n
    have hm : 0 < m := by unfold m;omega
    have he : m+n = u := by unfold m;omega
    by_cases hsmall : 2*m ≤ n
    · have h' := count_lb (h m hm)
      rwa [eq_half hsmall,he] at h'
    · have hx := hd (u-1) (by omega)
      rw [one_half (by omega : 1 ≤ u-1),show 1+(u-1)=u by omega] at hx
      exact (count_lb (h 1 (by decide))).trans hx.le
  · intro h
    apply covers_worst.mpr
    obtain ⟨m,hm,he⟩ := worst_attained n
    have hmn := (hn m hm (he.le.trans (worst_le 1 n (by decide)))).1
    have hb : (band m n).card = halfCount (m+n) := by
      rw [←strip_half,band,show cutAt m n = (m+n)/2 by unfold cutAt;omega]
      rfl
    rw [←he]
    refine (h (m+n) (by omega)).trans ?_
    rw [←hb]
    exact card_le_card (band_sub m n)

theorem all_eventually (habc : FiniteABC) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, AllOffsets n k ↔ ram k ≤ n := by
  filter_upwards [covers_eventually habc,eventually_ge_atTop 1] with n h hn
  intro k
  have he : count 0 n = halfCount n := by simpa using eq_half (m:=0) (n:=n) (by omega)
  constructor
  · intro ha
    have hc := (h k).mp (fun m _ => ha m)
    apply (ram_le hn).mpr
    intro u hu
    rcases hu.eq_or_lt with rfl|hlt
    · exact (count_lb (ha 0)).trans he.le
    exact (ram_spec k).2 u (hc.trans (by omega))
  · intro hr m
    by_cases hm : m = 0
    · rw [hm,count_iff,he]
      exact (ram_spec k).2 n hr
    exact (h k).mpr (by omega) m (by omega)

theorem threshold (habc : FiniteABC) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (Covers n k ↔ ram k ≤ n+1) ∧
      (AllOffsets n k ↔ ram k ≤ n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((covers_eventually habc).and (all_eventually habc))
  filter_upwards [eventually_ge_atTop (N+2)] with k hk
  intro n
  by_cases hn : N ≤ n
  · exact ⟨(hN n hn).1 k,(hN n hn).2 k⟩
  have hr := k_le_ram k
  have hcnt : count 1 n ≤ n+1 := by
    by_cases h : 1 ≤ n
    · rw [one_half h,add_comm]
      exact half_le _
    rw [show n=0 by omega]
    simp [count,simples,block]
  have hfail : ¬ HasPrimes 1 n k := by rw [count_iff];omega
  exact ⟨iff_of_false (fun hc => hfail (hc 1 (by decide))) (by omega),
    iff_of_false (fun ha => hfail (ha 1)) (by omega)⟩

end E137Proof.Sharp
