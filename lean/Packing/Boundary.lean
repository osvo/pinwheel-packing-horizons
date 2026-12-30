import Packing.Anchors
import Packing.Partition

/-! The boundary estimates and short negative cases used by the window theorem. -/
namespace Packing
open Rims

theorem no23 (p : ℕ) : ¬ Pack [2,3,p] (p+2) :=
  fun h => Nat.lt_irrefl (p+2) (upper (p:=p) (t:=[]) central23 h)

namespace Boundary

theorem pack23 {n p : ℕ} (hn : 7 ≤ n) (hp : n-1 ≤ p) : Pack [2,3,p] n :=
  both (anchors23 hn) (by omega) (by omega) (by omega) (by omega)

theorem pack344 {n p : ℕ} (hn : 11 ≤ n) (hp : n-3 ≤ p) : Pack [3,4,4,p] n :=
  both (anchors344 hn) (by omega) (by omega) (by omega) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem other_failures :
    ¬ Pack [1,1] 1 ∧
    ¬ Pack [1,2] 2 ∧ ¬ Pack [2,2,2] 2 ∧
    ¬ Pack [1,3] 3 ∧ ¬ Pack [2,2,3] 3 ∧ ¬ Pack [3,3,3,3] 3 ∧
    ¬ Pack [2,3,3] 4 ∧ ¬ Pack [3,3,4,4] 5 ∧ ¬ Pack [2,3,5] 6 ∧
    ¬ Pack [3,4,4,7] 9 := by
  repeat' apply And.intro
  all_goals apply Ages.failure
  all_goals decide +kernel

end Boundary
end Packing

