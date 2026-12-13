import Tail137
import ThreeBands137
import PrimeTable137

/-!
# A checked warning against extrapolation to arbitrary k

R_100 = 1439. At a = 503 the maximum defining edge equals 941,
although the resulting candidate length 438 has only 93 simple primes.
Length 493 still has only 99 of them. The argument uses integer
arithmetic and an elementary tail estimate.
-/

namespace E137Proof.FiniteTest
open E137Proof.Sharp

lemma half_tile {l t r : ℕ} (hl : l ≤ t) (hr : t ≤ r)
    (ht : 100 ≤ Nat.primeCounting l - Nat.primeCounting (r/2)) :
    100 ≤ halfCount t := by
  have h₁ := Nat.monotone_primeCounting hl
  have h₂ := Nat.monotone_primeCounting (show t/2 ≤ r/2 by omega)
  unfold halfCount
  omega

lemma model_tile {l t r : ℕ} (hl : l ≤ t) (hr : t ≤ r)
    (ht : 100 ≤ Nat.primeCounting l - Nat.primeCounting (r/2) +
       (Nat.primeCounting 503 - Nat.primeCounting (r/3))) :
    100 ≤ halfCount t + excess 503 t := by
  have h₁ := Nat.monotone_primeCounting hl
  have h₂ := Nat.monotone_primeCounting (show t/2 ≤ r/2 by omega)
  have h₃ := Nat.monotone_primeCounting (show t/3 ≤ r/3 by omega)
  unfold halfCount excess
  omega

set_option maxHeartbeats 2000000 in
lemma half_hundred (t : ℕ) (ht : 1439 ≤ t) : 100 ≤ halfCount t := by
  by_cases hv : t ≤ 1453
  · exact half_tile (l:=1439) (by omega) hv (by
      rewrite [show 1453/2=726 by decide,pc1439,pc726]
      decide)
  by_cases hv : t ≤ 1485
  · exact half_tile (l:=1454) (by omega) hv (by
      rewrite [show 1485/2=742 by decide,pc1454,pc742]
      decide)
  by_cases hv : t ≤ 1537
  · exact half_tile (l:=1486) (by omega) hv (by
      rewrite [show 1537/2=768 by decide,pc1486,pc768]
      decide)
  by_cases hv : t ≤ 1645
  · exact half_tile (l:=1538) (by omega) hv (by
      rewrite [show 1645/2=822 by decide,pc1538,pc822]
      decide)
  by_cases hv : t ≤ 1881
  · exact half_tile (l:=1646) (by omega) hv (by
      rewrite [show 1881/2=940 by decide,pc1646,pc940]
      decide)
  by_cases hv : t ≤ 2301
  · exact half_tile (l:=1882) (by omega) hv (by
      rewrite [show 2301/2=1150 by decide,pc1882,pc1150]
      decide)
  by_cases hv : t ≤ 3085
  · exact half_tile (l:=2302) (by omega) hv (by
      rewrite [show 3085/2=1542 by decide,pc2302,pc1542]
      decide)
  by_cases hv : t ≤ 4593
  · exact half_tile (l:=3086) (by omega) hv (by
      rewrite [show 4593/2=2296 by decide,pc3086,pc2296]
      decide)
  by_cases hv : t ≤ 7477
  · exact half_tile (l:=4594) (by omega) hv (by
      rewrite [show 7477/2=3738 by decide,pc4594,pc3738]
      decide)
  by_cases hv : t ≤ 13105
  · exact half_tile (l:=7478) (by omega) hv (by
      rewrite [show 13105/2=6552 by decide,pc7478,pc6552]
      decide)
  by_cases hv : t ≤ 16383
  · exact half_tile (l:=13106) (by omega) hv (by
      rewrite [show 16383/2=8191 by decide,pc13106,pc8191]
      decide)
  exact tail_hundred (by omega)

set_option maxHeartbeats 2000000 in
lemma model_hundred (t : ℕ) (ht : 941 ≤ t) : 100 ≤ halfCount t + excess 503 t := by
  by_cases hv : t ≤ 950
  · exact model_tile (l:=941) (by omega) hv (by
      rewrite [show 950/2=475 by decide,pc941,pc475,show 950/3=316 by decide,pc503,pc316]
      decide)
  by_cases hv : t ≤ 957
  · exact model_tile (l:=951) (by omega) hv (by
      rewrite [show 957/2=478 by decide,pc951,pc478,show 957/3=319 by decide,pc503,pc319]
      decide)
  by_cases hv : t ≤ 973
  · exact model_tile (l:=958) (by omega) hv (by
      rewrite [show 973/2=486 by decide,pc958,pc486,show 973/3=324 by decide,pc503,pc324]
      decide)
  by_cases hv : t ≤ 992
  · exact model_tile (l:=974) (by omega) hv (by
      rewrite [show 992/2=496 by decide,pc974,pc496,show 992/3=330 by decide,pc503,pc330]
      decide)
  by_cases hv : t ≤ 1010
  · exact model_tile (l:=993) (by omega) hv (by
      rewrite [show 1010/2=505 by decide,pc993,pc505,show 1010/3=336 by decide,pc503,pc336]
      decide)
  by_cases hv : t ≤ 1040
  · exact model_tile (l:=1011) (by omega) hv (by
      rewrite [show 1040/2=520 by decide,pc1011,pc520,show 1040/3=346 by decide,pc503,pc346]
      decide)
  by_cases hv : t ≤ 1081
  · exact model_tile (l:=1041) (by omega) hv (by
      rewrite [show 1081/2=540 by decide,pc1041,pc540,show 1081/3=360 by decide,pc503,pc360]
      decide)
  by_cases hv : t ≤ 1125
  · exact model_tile (l:=1082) (by omega) hv (by
      rewrite [show 1125/2=562 by decide,pc1082,pc562,show 1125/3=375 by decide,pc503,pc375]
      decide)
  by_cases hv : t ≤ 1185
  · exact model_tile (l:=1126) (by omega) hv (by
      rewrite [show 1185/2=592 by decide,pc1126,pc592,show 1185/3=395 by decide,pc503,pc395]
      decide)
  by_cases hv : t ≤ 1225
  · exact model_tile (l:=1186) (by omega) hv (by
      rewrite [show 1225/2=612 by decide,pc1186,pc612,show 1225/3=408 by decide,pc503,pc408]
      decide)
  by_cases hv : t ≤ 1262
  · exact model_tile (l:=1226) (by omega) hv (by
      rewrite [show 1262/2=631 by decide,pc1226,pc631,show 1262/3=420 by decide,pc503,pc420]
      decide)
  by_cases hv : t ≤ 1298
  · exact model_tile (l:=1263) (by omega) hv (by
      rewrite [show 1298/2=649 by decide,pc1263,pc649,show 1298/3=432 by decide,pc503,pc432]
      decide)
  by_cases hv : t ≤ 1345
  · exact model_tile (l:=1299) (by omega) hv (by
      rewrite [show 1345/2=672 by decide,pc1299,pc672,show 1345/3=448 by decide,pc503,pc448]
      decide)
  by_cases hv : t ≤ 1382
  · exact model_tile (l:=1346) (by omega) hv (by
      rewrite [show 1382/2=691 by decide,pc1346,pc691,show 1382/3=460 by decide,pc503,pc460]
      decide)
  by_cases hv : t ≤ 1417
  · exact model_tile (l:=1383) (by omega) hv (by
      rewrite [show 1417/2=708 by decide,pc1383,pc708,show 1417/3=472 by decide,pc503,pc472]
      decide)
  by_cases hv : t ≤ 1437
  · exact model_tile (l:=1418) (by omega) hv (by
      rewrite [show 1437/2=718 by decide,pc1418,pc718,show 1437/3=479 by decide,pc503,pc479]
      decide)
  by_cases hv : t ≤ 1438
  · exact model_tile (l:=1438) (by omega) hv (by
      rewrite [show 1438/2=719 by decide,pc1438,pc719,show 1438/3=479 by decide,pc503,pc479]
      decide)
  exact (half_hundred t (by omega)).trans (Nat.le_add_right _ _)

theorem ram_hundred : ram 100 = 1439 := by
  refine Nat.le_antisymm ((ram_le (by decide)).mpr half_hundred) ?_
  by_contra! h
  have hf := (ram_spec 100).2 1438 (by omega)
  rw [halfCount,show 1438/2=719 by decide,pc1438,pc719] at hf
  omega

theorem edge_hundred : edge 503 100 = 941 := by
  refine Nat.le_antisymm (edge_tail.mpr model_hundred) ?_
  by_contra! h
  have he : edge 503 100 ≤ 940 := by omega
  have hf := edge_tail.mp he 940 le_rfl
  rw [halfCount,excess,show 940/2=470 by decide,show 940/3=313 by decide,
    pc940,pc470,pc503,pc313] at hf
  omega

theorem first_failure : count 503 438 = 93 := by
  rewrite [count_next (by decide) (by decide) (by decide),show 503+438=941 by decide,
    show 941/2=470 by decide,show 941/3=313 by decide,show 941/4=235 by decide,
    show 503/2=251 by decide,pc941,pc503,pc470,pc313,pc251,pc235]
  decide

theorem later_failure : count 503 493 = 99 := by
  rewrite [count_next (by decide) (by decide) (by decide),show 503+493=996 by decide,
    show 996/2=498 by decide,show 996/3=332 by decide,show 996/4=249 by decide,
    show 503/2=251 by decide,pc996,pc503,pc498,pc332,pc251,pc249]
  decide

theorem small_failure :
    20*503 ≤ 7*ram 100 ∧ edge 503 100 - 503 = 438 ∧
    ¬ From 503 438 100 ∧ ∀ N : ℕ, (∀ t ≥ N, From 503 t 100) → 494 ≤ N := by
  refine ⟨by rewrite [ram_hundred];decide,by rewrite [edge_hundred];decide,?_,?_⟩
  · intro h
    have := count_lb (h _ le_rfl)
    rw [first_failure] at this
    omega
  · intro N h
    by_contra! hh
    have := count_lb (h 493 (by omega) _ le_rfl)
    rw [later_failure] at this
    omega

end E137Proof.FiniteTest

#print axioms E137Proof.FiniteTest.ram_hundred
#print axioms E137Proof.FiniteTest.edge_hundred
#print axioms E137Proof.FiniteTest.first_failure
#print axioms E137Proof.FiniteTest.later_failure
#print axioms E137Proof.FiniteTest.small_failure
