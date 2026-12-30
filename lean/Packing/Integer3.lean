import Packing.IntWords3Part0

/-! Generated from integers.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Small
open Rational

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

private def t3 : Tree 3 := (.cut 1 2 .mass (.cut 0 4 (.cut 1 3 (.cut 2 4 (.cut 0 2 (.root [2, 3]) (.word c3_0)) (.cut 0 2 (.root [2, 3]) (.word c3_0))) (.word c3_1)) (.word c3_0)))
theorem ok3 : Verified 3 := ⟨t3, by decide +kernel⟩
#print axioms ok3

end Packing.Small
