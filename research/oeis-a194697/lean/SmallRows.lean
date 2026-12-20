import CornerIndependence

open OMA.S_oeis_a194697
namespace ForkCorner

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem small_four :
    narrowCount 5 = 2 * cornerCount 1 ∧
    narrowCount 6 = 2 * cornerCount 2 ∧
    narrowCount 7 = 2 * cornerCount 3 - 1 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem small_eight :
    narrowCount 9 = 2 * cornerCount 1 ∧
    narrowCount 10 = 2 * cornerCount 2 ∧
    narrowCount 11 = 2 * cornerCount 3 ∧
    narrowCount 12 = 2 * cornerCount 4 ∧
    narrowCount 13 = 2 * cornerCount 5 - 8 := by
  decide +kernel

end ForkCorner
