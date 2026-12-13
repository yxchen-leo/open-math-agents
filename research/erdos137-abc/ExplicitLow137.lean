import ChooseMany

/-!
# A numerical form of the elementary part

This module uses neither form of ABC. It also converts the variable
condition n^(64*k) ≤ 2^n into an explicit lower bound on the length.
-/

namespace E137Proof.Explicit
open Finset E137Proof.Elementary

lemma root_bound (y : ℕ) (hy : 2^34 ≤ y) :
    ∃ j : ℕ, 6 ≤ j ∧ y < 2^j ∧ j*(32*(small y+1)) ≤ y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases h : y < 2^36
    · have hs : small y < 2^23 := Nat.sqrt_lt'.mpr (by omega)
      exact ⟨36,by decide,h,by omega⟩
    let z := y/4
    obtain ⟨j,hj,hz,hc⟩ := ih z (by unfold z;omega) (by unfold z;omega)
    have hu : y < 4*(z+1) := by unfold z;omega
    have hl : 4*z ≤ y := by unfold z;omega
    have hs : 1024*z < (small z+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
    have hb : small y < 3*(small z+1) := by
      apply Nat.sqrt_lt'.mpr
      rw [mul_pow]
      omega
    refine ⟨j+2,by omega,?_,?_⟩
    · rw [pow_add]
      omega
    · calc
        _ ≤ (j+2)*(3*(32*(small z+1))) := Nat.mul_le_mul_left _ (by omega)
        _ = (3*(j+2))*(32*(small z+1)) := by ring
        _ ≤ (4*j)*(32*(small z+1)) := Nat.mul_le_mul_right _ (by omega)
        _ = 4*(j*(32*(small z+1))) := by rw [mul_assoc]
        _ ≤ _ := (Nat.mul_le_mul_left 4 hc).trans hl

lemma small_exp {n : ℕ} (hn : 2^34 ≤ n) : n^(32*(small n+1)) < 2^n := by
  obtain ⟨j,_,he,hj⟩ := root_bound n hn
  calc
    _ < (2^j)^(32*(small n+1)) := Nat.pow_lt_pow_left he (by omega)
    _ ≤ _ := by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) hj

theorem supply_at {n : ℕ} (h0 : 2^34 ≤ n) : ∀ N : ℕ, 2*n ≤ N → N ≤ n^2 →
    ∀ k : ℕ, n^(32*k) ≤ 2^n → k ≤ (tailFactors N n).card := by
  have hn : 4 ≤ n := by omega
  have h := small_exp h0
  intro N hl hu k hk
  have hh := tail_bound hn hl hu
  by_contra! hbad
  have slow : (2^n)^2 < (2^n)^2 := calc
    _ ≤ (n^(8 + 16 * ((tailFactors N n).card + small n)))^2 := Nat.pow_le_pow_left hh _
    _ ≤ n^(32*k) * n^(32*(small n+1)) := by
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ 2^n * n^(32*(small n+1)) := Nat.mul_le_mul_right _ hk
    _ < _ := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  exact slow.false

theorem low_at {n : ℕ} (hn : 2^35 ≤ n) : ∀ m : ℕ, 0 < m → m+n ≤ n^2 →
    ∀ k : ℕ, n^(64*k) ≤ 2^n → HasPrimes m n k := by
  have hB : ∀ b ≥ 2^34, ∀ N : ℕ, 2*b ≤ N → N ≤ b^2 →
      ∀ k : ℕ, b^(32*k) ≤ 2^b → k ≤ (tailFactors N b).card :=
    fun _ h => supply_at h
  intro m hm hu k hk
  by_cases h : n ≤ m
  · exact transfer (hB n (by omega) (m+n) (by omega) hu k
        ((Nat.pow_le_pow_right (by omega) (show 32*k ≤ 64*k by omega)).trans hk))
        le_rfl le_rfl hu (Or.inl le_rfl)
  let b := (m+n)/2
  have hb : b ≤ n := by unfold b; omega
  have h₁ : n ≤ 2*b := by unfold b; omega
  have h₂ : 2 ≤ b := by omega
  have h₃ : b+b ≤ b^2 := by nlinarith
  have h₄ : b^(32*k) ≤ 2^b := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = b^(64*k) := by rw [←pow_mul,show 32*k*2=64*k by ring]
      _ ≤ n^(64*k) := Nat.pow_le_pow_left hb _
      _ ≤ 2^n := hk
      _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  exact transfer (hB b (by omega) (b+b) (by omega) h₃ k h₄)
    (by unfold b; omega) (by unfold b; omega) h₃ (Or.inr (by unfold b; omega))

lemma log_margin (L : ℕ) (hL : 3 ≤ L) : 2*L+1 ≤ 2^L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ n _ h =>
    rw [pow_succ]
    omega

lemma binary_exp {D L : ℕ} (hL : 3 ≤ L) (hD : D ≤ 2^L) (q : ℕ) (hq : 2*L ≤ q) :
    D*(q+1) ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base =>
    calc
      _ ≤ 2^L * 2^L := Nat.mul_le_mul hD (log_margin L hL)
      _ = _ := by rw [←pow_add,two_mul]
  | succ t _ h =>
    calc
      _ ≤ D*((t+1)+(t+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = D*(t+1)+D*(t+1) := by rw [mul_add]
      _ ≤ _ := by rw [pow_succ];omega

lemma power_cutoff {n D L : ℕ} (hL : 3 ≤ L) (hD : D ≤ 2^L) (hn : 2*D*L ≤ n) :
    n^D ≤ 2^n := by
  by_cases hz : D=0
  · rw [hz,pow_zero]
    exact Nat.succ_le_of_lt (by positivity)
  have hd : 0 < D := by omega
  have hq : 2*L ≤ n/D := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_right_comm 2];exact hn)
  have hx : n < D*(n/D+1) := by
    rw [mul_add,mul_one]
    have hmd := Nat.mod_add_div n D
    have hmt := Nat.mod_lt n hd
    omega
  calc
    _ ≤ (2^(n/D))^D := Nat.pow_le_pow_left
      (hx.le.trans (binary_exp hL hD _ hq)) _
    _ ≤ _ := by
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)

def lengthPart (k : ℕ) := 128*k*max 3 (Nat.clog 2 (64*k))

theorem power_at {n k : ℕ} (hn : lengthPart k ≤ n) : n^(64*k) ≤ 2^n := by
  apply power_cutoff (le_max_left 3 (Nat.clog 2 (64*k)))
  · exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  · rw [←mul_assoc 2];exact hn

end E137Proof.Explicit
