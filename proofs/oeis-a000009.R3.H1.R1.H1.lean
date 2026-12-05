import OMAReductions.R_oeis_a000009_R3_H1_R1

/-! The 100th strict partition count is prime and lies in the required interval. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a000009_R3_H1_R1.H1 := by
  refine ⟨444793, ⟨100, by decide, ?_⟩, ?_, by decide, by decide⟩
  · rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 100 100 le_rfl]
    decide +kernel
  · intro s _ hs hdouble hd
    have hp : Nat.Prime 444793 := by norm_num
    rcases hp.eq_one_or_self_of_dvd s hd with h | h <;> omega
