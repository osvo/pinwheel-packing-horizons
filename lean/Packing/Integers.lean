import Packing.Integer2
import Packing.Integer3
import Packing.Integer4
import Packing.Integer5
import Packing.Integer6
import Packing.Integer7
import Packing.Integer8

/-! Generated from integers.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Small
open Rational

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

theorem verified {k : ℕ} (low : 2 ≤ k) (high : k ≤ 8) : Verified k := by
  have hh : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
#print axioms verified

end Packing.Small
