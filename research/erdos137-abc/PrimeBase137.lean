import Transition137

/-!
# A small exact prime count certificate

Above 128 and through 16384, primality is equivalent to coprimality
with 128!. We run the segment counter by kernel reduction. The recurrence
below proves its equality to the usual prime counting function.
-/

namespace E137Proof.FiniteTest
open Finset E137Proof.Sharp

lemma prime_test {n : ℕ} (hn : 128 < n) (hu : n ≤ 16384) :
    n.Prime ↔ Nat.gcd n (Nat.factorial 128) = 1 := by
  constructor
  · intro h
    exact h.coprime_iff_not_dvd.mpr (fun hd => hn.not_ge (h.dvd_factorial.mp hd))
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega,?_⟩
    intro d hd hs hdv
    have hsq : Nat.sqrt n < 129 := Nat.sqrt_lt'.mpr (by omega)
    have hdf := Nat.dvd_factorial (by omega : 0 < d) (by omega : d ≤ 128)
    have he := Nat.dvd_gcd hdv hdf
    rw [h] at he
    have hle := Nat.le_of_dvd (by decide : 0 < 1) he
    omega

def tally (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally a n + if Nat.gcd (a+n+1) (Nat.factorial 128) = 1 then 1 else 0

lemma pc_segment {a n : ℕ} (hl : 128 ≤ a) (hu : a+n ≤ 16384) :
    Nat.primeCounting (a+n) = Nat.primeCounting a + tally a n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have hs : Nat.primeCounting (a+n+1) = Nat.primeCounting (a+n) +
        if (a+n+1).Prime then 1 else 0 := by
      rw [←Nat.primesLE_card_eq_primeCounting,←Nat.primesLE_card_eq_primeCounting,
        Nat.primesLE_succ]
      split
      · exact card_insert_of_notMem (Nat.notMem_primesLE _)
      · simp
    rw [← Nat.add_assoc,hs,ih (by omega),tally,Nat.add_assoc (Nat.primeCounting a)]
    by_cases hp : (a+n+1).Prime
    · rw [if_pos hp,if_pos ((prime_test (by omega) (by omega)).mp hp)]
    · rw [if_neg hp,if_neg (mt (prime_test (n:=a+n+1) (by omega) (by omega)).mpr hp)]

lemma pc_advance (a n b c : ℕ) (ha : Nat.primeCounting a = b)
    (hl : 128 ≤ a) (hu : a+n ≤ 16384) (hv : b+tally a n=c) :
    Nat.primeCounting (a+n) = c := by
  rw [pc_segment hl hu,ha,hv]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
lemma pc128 : Nat.primeCounting 128 = 31 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
lemma pc503 : Nat.primeCounting 503 = 96 :=
  pc_advance 128 375 31 96 pc128 (by decide) (by decide) (by decide +kernel)

end E137Proof.FiniteTest

#print axioms E137Proof.FiniteTest.pc503
