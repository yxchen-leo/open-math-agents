import CornerIndependence

open OMA.S_oeis_a194697
namespace ForkCorner

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem stair_witness : cornerCountWith 4 9 = 15 ∧ cornerCount 9 = 13 := by
  decide +kernel

end ForkCorner
