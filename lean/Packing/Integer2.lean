import Packing.IntWords2Part0

/-! Generated from integers.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Small
open Rational

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

private def t2 : Tree 2 := (.word c2_0)
theorem ok2 : Verified 2 := ⟨t2, by decide +kernel⟩
#print axioms ok2

end Packing.Small
