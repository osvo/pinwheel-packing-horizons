import Packing.Data13
import Packing.Data17
import Packing.Data19
import Packing.Data20
import Packing.Data21
import Packing.Data22
import Packing.Data23
import Packing.Data24

/-! Generated from windows.json. Every tree is verified by kernel reduction. -/
namespace Packing.FiniteCheck

set_option maxRecDepth 50000
set_option maxHeartbeats 128000000
set_option Elab.async false

theorem data (n : ℕ) (low : 0 < n) (high : n ≤ 24) :
    ∀ k, 0 < k → k ≤ cap n → Verified n k := by
  interval_cases n
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16
  · exact at17
  · exact at18
  · exact at19
  · exact at20
  · exact at21
  · exact at22
  · exact at23
  · exact at24

end Packing.FiniteCheck
