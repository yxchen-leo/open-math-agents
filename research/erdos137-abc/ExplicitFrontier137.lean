import ExplicitPair137
import Pell137
import ThreeTerms

/-!
# An effective joint finiteness theorem and the sharp length in the height aspect

There are k simple primes on distinct terms for all m ≥ height k and
all n ≥ k+2. The endpoint k+2 is best possible for this stronger assertion.
The two bounds also put all exceptional pairs in an explicit finite box.
-/

namespace E137Proof.Explicit
open Finset E137Proof.Fold E137Proof.Elementary E137Proof.Sharp
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2_H2_R1

def modest (k : ℕ) := max (2^35) (lengthPart k)

noncomputable def height (k : ℕ) :=
  max cutoffBase (max (tripleLimit (k+2)) ((4^(modest k))^9+1))

lemma modest_le (k : ℕ) : modest k ≤ cutoff k := by
  have hb : 2^35 ≤ cutoffBase := le_trans
    (Nat.pow_le_pow_right (by decide) (by decide : 35 ≤ 2048)) base_bound
  exact max_le_max hb le_rfl

lemma long {m n k : ℕ} (hp : 0 < m) (hn : modest k ≤ n)
    (h : cutoffBase ≤ m+n) : Separated m n k := by
  have hb : 2^35 ≤ n := le_trans (le_max_left _ _) hn
  have hk := power_at (k:=k) (le_trans (le_max_right _ _) hn)
  by_cases he : 4*(m+n) ≤ n^2
  · exact separated_low he (low_at hb m hp (by omega) k hk)
  have hd : 8*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have hm : cutoffBase ≤ 2*m := by omega
  have hw := rows_quarter_at explicit_control hm (half_base (by decide : 2048 < 2^40) hm)
    (by omega : 61280 ≤ n) (lt_of_not_ge he)
  have hkn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (by omega : 2 ≤ n) (64*k)).trans hk)
  exact separated_rows (by omega)

lemma short_rows {m n D : ℕ} (hn : D ≤ n) (ht : tripleLimit D ≤ m)
    (hb : (4^n)^9 < m) : D ≤ (witnessRows m n).card + 2 := by
  have hw := two_small (H:=1) (B:=n) ht (by rw [mul_one]; exact hb)
  have hs : Ioc m (m+D) ⊆ witnessRows m n ∪ weak m D n 1 := by
    intro x hx
    by_cases h : Witness n x
    · have hmx := mem_Ioc.mp hx
      have hx' : x ∈ Ioc m (m+n) := mem_Ioc.mpr ⟨hmx.1,by omega⟩
      exact mem_union_left _ (mem_witnessRows.mpr ⟨hx',h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,(no_witness h).le⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at hc
  omega

theorem frontier {k m n : ℕ} (hm : height k ≤ m) (hn : k+2 ≤ n) :
    Separated m n k := by
  have hb : cutoffBase ≤ m := le_trans (le_max_left _ _) hm
  have hp := base_bound.trans hb
  by_cases hw : modest k ≤ n
  · exact long (by omega) hw (by omega)
  have ht : tripleLimit (k+2) ≤ m := le_trans
    (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have h1 : (4^(modest k))^9+1 ≤ m := le_trans
    (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have h2 : (4^n)^9 ≤ (4^(modest k))^9 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (le_of_not_ge hw)) 9
  have := short_rows hn ht (by omega)
  exact separated_rows (by omega)

theorem sharp_height {k : ℕ} (hk : 0 < k) (a : ℕ) :
    (∀ m ≥ height k, ∀ n ≥ a, Separated m n k) ↔ k+2 ≤ a := by
  refine ⟨?_,fun h _ hm _ hn => frontier hm (h.trans hn)⟩
  intro h
  by_contra! ha
  obtain ⟨m,hm,hx,hy⟩ := prescribed (by decide : 0<1) (by decide : 1<2)
    (by omega : 2 ≤ k+1) (height k)
  have hh := miss_two (by decide : 0<1) (by decide : 1<2) (by omega : 2 ≤ k+1) hx hy
  have hc := separated_card (h m hm (k+1) (by omega))
  omega

theorem separated_all {k m n : ℕ} (hm : 0 < m) (hn : cutoff k ≤ n) :
    Separated m n k :=
  long hm ((modest_le k).trans hn) ((le_trans (le_max_left _ _) hn).trans (Nat.le_add_left _ _))

theorem separated_zero {k m n : ℕ} (hn : cutoff k < n) : Separated m n k := by
  by_cases hm : 0 < m
  · exact separated_all hm hn.le
  have h : 2^35 ≤ n := le_trans (le_max_left _ _) ((modest_le k).trans hn.le)
  have h4 : 4*n ≤ n^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  apply separated_low (by omega)
  have hs := allow_zero (k:=k) (n:=n-1) (by omega) m
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hs
  exact hs

theorem bad_box {k m n : ℕ} (hn : k+2 ≤ n) (h : ¬Separated m n k) :
    m < height k ∧ n ≤ cutoff k := by
  exact ⟨lt_of_not_ge (fun hm => h (frontier hm hn)),
    le_of_not_gt (fun he => h (separated_zero he))⟩

theorem ordinary_box {k m n : ℕ} (hn : k+2 ≤ n) (h : count m n < k) :
    m < height k ∧ n ≤ cutoff k :=
  bad_box hn (fun hs => h.not_ge (count_lb (separated_implies hs)))

open UniqueFactorizationMonoid

lemma weak_radical {n x : ℕ} (hx : 0 < x) (hw : ¬Witness n x) :
    radical x ^ 2 ≤ x * 4^n := by
  have hs := single_bound n hx
  rw [no_witness hw,mul_one] at hs
  exact (radical_sq_le_single x hx.ne').trans (Nat.mul_le_mul_left _ (hs.trans (crude n x)))

theorem one_in_three {t n : ℕ} (ht : cutoffBase ≤ 2*t) (hn : 2^(12*n) ≤ t) :
    ∃ x ∈ Ioc t (t+3), Witness n x := by
  let R := radical ((t+1)*(t+2)*(t+3))
  have hc : cutoffBase ≤ (t+2)^2 := ht.trans (by nlinarith)
  have hp : Primitive ((t+1)*(t+3)) 1 ((t+2)^2) :=
    ⟨by positivity,by decide,by positivity,Nat.coprime_one_right _,by ring⟩
  have ha := explicit_control _ _ _ hp hc
  have ef : radical ((t+1)*(t+3)*1*(t+2)^2) = R := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact E137Proof.factors t
  rw [ef] at ha
  by_contra! hw
  have h₁ := weak_radical (by omega : 0 < t+1)
    (hw (t+1) (mem_Ioc.mpr ⟨by omega,by omega⟩))
  have h₂ := weak_radical (by omega : 0 < t+2)
    (hw (t+2) (mem_Ioc.mpr ⟨by omega,by omega⟩))
  have h₃ := weak_radical (by omega : 0 < t+3)
    (hw (t+3) (mem_Ioc.mpr ⟨by omega,by omega⟩))
  have hR : R ≤ radical (t+1) * radical (t+2) * radical (t+3) :=
    (rad_mul _ _).trans (Nat.mul_le_mul_right _ (rad_mul _ _))
  have hR2 : R^2 ≤ (t+2)^3 * (4^n)^3 := calc
    _ ≤ (radical (t+1) * radical (t+2) * radical (t+3))^2 :=
      Nat.pow_le_pow_left hR _
    _ = radical (t+1)^2 * radical (t+2)^2 * radical (t+3)^2 := by rw [mul_pow,mul_pow]
    _ ≤ (t+1)*4^n * ((t+2)*4^n) * ((t+3)*4^n) := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
    _ = (t+1)*(t+2)*(t+3) * (4^n)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith)
  have hf : ((4^n)^3)^2 ≤ t+2 := calc
    _ = 2^(12*n) := by
      rw [show (4:ℕ) = 2^2 by decide,←pow_mul,←pow_mul,←pow_mul]
      ring
    _ ≤ _ := hn.trans (by omega)
  have hR4 : R^4 ≤ (t+2)^7 := calc
    _ = (R^2)^2 := pow_mul _ 2 2
    _ ≤ ((t+2)^3 * (4^n)^3)^2 := Nat.pow_le_pow_left hR2 _
    _ = ((t+2)^3)^2 * ((4^n)^3)^2 := by rw [mul_pow]
    _ ≤ ((t+2)^3)^2 * (t+2) := Nat.mul_le_mul_left _ hf
    _ = _ := by rw [←pow_mul,←pow_succ]
  have hu : (t+2)^128 ≤ (t+2)^126 := calc
    _ = ((t+2)^2)^64 := pow_mul _ 2 64
    _ ≤ R^72 := ha
    _ = (R^4)^18 := pow_mul _ 4 18
    _ ≤ ((t+2)^7)^18 := Nat.pow_le_pow_left hR4 _
    _ = _ := by rw [←pow_mul]
  exact (Nat.pow_lt_pow_right (by omega : 1 < t+2) (by decide : 126 < 128)).not_ge hu

theorem disjoint_triples {m n j : ℕ} (hm : cutoffBase ≤ 2*m)
    (hn : 2^(12*n) ≤ m) (hj : 3*j ≤ n) : j ≤ (witnessRows m n).card := by
  let s (r : ℕ) := (witnessRows m n).filter (fun x => x ≤ m+3*r)
  have aux (r : ℕ) (hr : 3*r ≤ n) : r ≤ (s r).card := by
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      obtain ⟨x,hx,hw⟩ := one_in_three (t:=m+3*r) (n:=n) (by omega) (by omega)
      obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
      have hs : x ∉ s r := fun h => hx₁.not_ge (mem_filter.mp h).2
      have hi : insert x (s r) ⊆ s (r+1) := by
        intro y hy
        rcases mem_insert.mp hy with rfl|hy
        · exact mem_filter.mpr ⟨mem_witnessRows.mpr
            ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hw⟩,by omega⟩
        obtain ⟨ha,hb⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨ha,by omega⟩
      have hh := card_le_card hi
      rw [card_insert_of_notMem hs] at hh
      exact (Nat.succ_le_succ (ih (by omega))).trans hh
  exact (aux j hj).trans (card_le_card (filter_subset _ _))

lemma modest_one : modest 1 = 2^35 := by decide +kernel

theorem short_endpoint {m n : ℕ} (h : cutoffBase ≤ m+n) (hn : n ≤ 2^35)
    {j : ℕ} (hj : 3*j ≤ n) : Separated m n j := by
  have he := (base_large (by decide : 37 ≤ 2^40)).trans h
  have hm : cutoffBase ≤ 2*m := by omega
  have hw : 2^(12*n) ≤ m := half_base (by omega) hm
  exact separated_rows (disjoint_triples hm hw hj)

theorem one_endpoint {m n : ℕ} (h : cutoffBase ≤ m+n) (hn : 3 ≤ n) :
    Separated m n 1 := by
  by_cases hs : n ≤ 2^35
  · exact short_endpoint h hs (by omega)
  by_cases hp : 0 < m
  · exact long hp (by rw [modest_one];omega) h
  have he : m = 0 := by omega
  subst m
  have hl := long (by decide : 0 < 1) (k:=1) (n:=n-1)
    (by rw [modest_one];omega) (by omega)
  have hw := separated_implies hl
  have hi : Ioc 0 (0+n) = insert 1 (Ioc 1 (1+(n-1))) := by
    ext x
    simp only [mem_Ioc,mem_insert]
    omega
  have h4 : 4*n ≤ n^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  apply separated_low (by omega)
  unfold HasPrimes
  rw [hi,prod_insert (by simp : 1 ∉ Ioc 1 (1+(n-1))),one_mul]
  exact hw

theorem powerful_endpoint {m n : ℕ} (hn : 3 ≤ n)
    (h : ∀ p ∈ (block m n).primeFactors, p^2 ∣ block m n) :
    m+n < cutoffBase := by
  by_contra! hu
  have hc := count_lb (separated_implies (one_endpoint hu hn))
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (simples m n).card from hc)
  exact (mem_filter.mp hp).2 (h p (mem_filter.mp hp).1)

end E137Proof.Explicit

#print axioms E137Proof.Explicit.root_bound
#print axioms E137Proof.Explicit.low_at
#print axioms E137Proof.Explicit.power_at
#print axioms E137Proof.Explicit.cutoff_value
#print axioms E137Proof.Explicit.explicit_control
#print axioms E137Proof.Explicit.at_high
#print axioms E137Proof.Explicit.sufficient
#print axioms E137Proof.Explicit.all_lengths
#print axioms E137Proof.Explicit.allow_zero
#print axioms E137Proof.Explicit.inclusive
#print axioms E137Proof.Explicit.solution
#print axioms E137Proof.Explicit.level_value
#print axioms E137Proof.Explicit.power_abc
#print axioms E137Proof.Explicit.triple_at
#print axioms E137Proof.Explicit.two_small
#print axioms E137Proof.Explicit.long
#print axioms E137Proof.Explicit.frontier
#print axioms E137Proof.Explicit.sharp_height
#print axioms E137Proof.Explicit.separated_all
#print axioms E137Proof.Explicit.separated_zero
#print axioms E137Proof.Explicit.bad_box
#print axioms E137Proof.Explicit.ordinary_box
#print axioms E137Proof.Explicit.one_in_three
#print axioms E137Proof.Explicit.disjoint_triples
#print axioms E137Proof.Explicit.short_endpoint
#print axioms E137Proof.Explicit.one_endpoint
#print axioms E137Proof.Explicit.powerful_endpoint
