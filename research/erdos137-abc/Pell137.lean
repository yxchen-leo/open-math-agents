import Positions137

/-!
# Sharp obstructions at any two prescribed positions

Use u² - 8v² = 1. If the gap between the positions is d, put 8dv²
and du² on those positions. Primes dividing d divide both terms,
and each other prime factor already occurs with exponent at least two.
This construction does not use abc.
-/

namespace E137Proof.Fold
open Finset Filter E137Proof.Elementary E137Proof.Sharp
open OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R2

noncomputable def occupied (m n : ℕ) : Finset ℕ := by
  classical
  exact (Ioc m (m+n)).filter fun x => ∃ p ∈ simples m n, p ∣ x

lemma mem_occupied {x m n : ℕ} : x ∈ occupied m n ↔
    x ∈ Ioc m (m+n) ∧ ∃ p ∈ simples m n, p ∣ x := by
  classical
  exact mem_filter

lemma occupy {m n : ℕ} : witnessRows m n ⊆ occupied m n := by
  intro x hx
  obtain ⟨hi,p,hp,hp',hd,hs⟩ := mem_witnessRows.mp hx
  exact mem_occupied.mpr ⟨hi,p,mem_simples.mpr
    ⟨hp',transfer_factor (Or.inl hp.le) hi hp' hd hs⟩,hd⟩

lemma separated_card {m n k : ℕ} (h : Separated m n k) : k ≤ (occupied m n).card := by
  obtain ⟨s,hc,hs,hsep⟩ := h
  have hall : ∀ p ∈ s, ∃ x ∈ Ioc m (m+n), p ∣ x := by
    intro p hp
    obtain ⟨_,hp',hd,_⟩ := hs p hp
    exact (hp'.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp hd
  choose! f hmem hd using hall
  have ht : s.image f ⊆ occupied m n := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact mem_occupied.mpr ⟨hmem p hp,p,mem_simples.mpr (hs p hp).2,hd p hp⟩
  have hi : Set.InjOn f ↑s := by
    intro p hp q hq he
    exact hsep (f p) (hmem p hp) p hp q hq (hd p hp) (he.symm ▸ hd q hq)
  have hv := card_le_card ht
  rwa [card_image_of_injOn hi,hc] at hv

lemma pell (T : ℕ) : ∃ u v : ℕ, T ≤ v ∧ 8*v^2+1=u^2 := by
  induction T with
  | zero => exact ⟨1,0,by decide,by decide⟩
  | succ T ih =>
    obtain ⟨u,v,hv,he⟩ := ih
    have hu : 0 < u := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn] at he
      simp at he
    refine ⟨3*u+8*v,u+3*v,by omega,?_⟩
    nlinarith only [he]

lemma repeated {x y m n p : ℕ} (hx : x ∈ Ioc m (m+n)) (hy : y ∈ Ioc m (m+n))
    (he : x ≠ y) (hd : p ∣ x) (he' : p ∣ y) : p^2 ∣ block m n := by
  have hs : ({x,y} : Finset ℕ) ⊆ Ioc m (m+n) := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hs)
  rw [prod_insert (by simpa using he),prod_singleton,sq]
  exact mul_dvd_mul hd he'

lemma missed {x y d A B m n : ℕ} (hx : x ∈ Ioc m (m+n)) (hy : y ∈ Ioc m (m+n))
    (hne : x ≠ y) (hx' : x = d*A) (hy' : y = d*B)
    (ha : ∀ p : ℕ, p.Prime → p ∣ A → p^2 ∣ A) : x ∉ occupied m n := by
  intro hh
  obtain ⟨_,p,hp,hd⟩ := mem_occupied.mp hh
  obtain ⟨hp,_,hs⟩ := mem_simples.mp hp
  apply hs
  rw [hx'] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact repeated hx hy hne (hx'.symm ▸ dvd_mul_of_dvd_left h A)
      (hy'.symm ▸ dvd_mul_of_dvd_left h B)
  · have hpx : p^2 ∣ x := hx'.symm ▸ dvd_mul_of_dvd_right (ha p hp h) d
    exact dvd_trans hpx (dvd_prod_of_mem (fun t : ℕ => t) hx)

theorem prescribed {i j n : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ n) (T : ℕ) :
    ∃ m : ℕ, T ≤ m ∧ m+i ∉ occupied m n ∧ m+j ∉ occupied m n := by
  obtain ⟨u,v,hv,he⟩ := pell (T+i)
  let d := j-i
  have hd : 0 < d := by unfold d;omega
  have hu : v ≤ d*(8*v^2) :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) v).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans (Nat.le_mul_of_pos_left _ hd))
  let m := d*(8*v^2)-i
  have hm : T ≤ m := by unfold m;omega
  have h₁ : m+i = d*(8*v^2) := by unfold m;omega
  have h₂ : m+j = d*u^2 := by
    rw [←he,mul_add,mul_one]
    have hd' : i+d=j := by unfold d;omega
    omega
  have hx : m+i ∈ Ioc m (m+n) := mem_Ioc.mpr ⟨by omega,by omega⟩
  have hy : m+j ∈ Ioc m (m+n) := mem_Ioc.mpr ⟨by omega,by omega⟩
  refine ⟨m,hm,missed hx hy (by omega) h₁ h₂ ?_,missed hy hx (by omega) h₂ h₁ ?_⟩
  · intro p hp h
    rcases hp.dvd_mul.mp h with h|h
    · have h₂ : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 from h)
      have : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂
      rw [this]
      exact dvd_mul_of_dvd_left (by decide : 2^2 ∣ 8) _
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _
  · intro p hp h
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2

lemma miss_two {i j m n : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ n)
    (hx : m+i ∉ occupied m n) (hy : m+j ∉ occupied m n) :
    (occupied m n).card ≤ n-2 := by
  let I := Ioc m (m+n)
  have h : insert (m+i) (insert (m+j) (occupied m n)) ⊆ I := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl|rfl|h
    · exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · exact mem_Ioc.mpr ⟨by omega,by omega⟩
    exact (mem_occupied.mp h).1
  have he := card_le_card h
  have hn : m+i ∉ insert (m+j) (occupied m n) := by
    rw [mem_insert];simp only [hx,or_false];omega
  unfold I at he
  rw [card_insert_of_notMem hn,card_insert_of_notMem hy,Nat.card_Ioc,
    Nat.add_sub_cancel_left] at he
  omega

end E137Proof.Fold

#print axioms E137Proof.Fold.prescribed
#print axioms E137Proof.Fold.miss_two
