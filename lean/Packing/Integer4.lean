import Packing.IntWords4Part0

/-! Generated from integers.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Small
open Rational

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

private def t4 : Tree 4 := (.cut 1 2 .mass (.cut 1 4 (.cut 2 3 .mass (.cut 0 2 (.cut 2 6 .mass (.cut 2 12 (.cut 1 3 .mass (.cut 3 10 .mass (.cut 3 20 (.cut 2 8 .mass (.cut 3 13 (.cut 2 10 .mass (.cut 3 11 .mass (.cut 2 11 .mass (.word c4_0)))) (.cut 2 10 .mass (.cut 3 16 (.cut 2 11 .mass (.word c4_0)) (.word c4_1))))) (.cut 2 8 .mass (.word c4_1))))) (.cut 1 3 (.root [2, 3]) (.word c4_0)))) (.cut 2 6 (.cut 3 5 (.cut 0 3 (.cut 1 3 .mass (.cut 2 4 (.root [3, 4, 4]) (.row [3, 4, 5, 7]))) (.word c4_2)) (.cut 0 3 (.cut 3 10 (.cut 1 3 (.cut 2 4 .mass (.cut 3 7 (.cut 2 5 .mass (.word c4_3)) (.cut 2 5 .mass (.word c4_3)))) (.cut 2 4 (.root [3, 4, 4]) (.cut 3 7 (.cut 2 5 (.row [3, 4, 5, 7]) (.word c4_4)) (.word c4_5)))) (.cut 1 3 (.cut 2 4 .mass (.cut 3 20 (.cut 2 5 .mass (.word c4_3)) (.cut 2 5 .mass (.word c4_6)))) (.cut 2 4 (.root [3, 4, 4]) (.word c4_7)))) (.word c4_2))) (.word c4_3)))) (.cut 0 6 (.cut 0 2 (.cut 2 8 (.cut 3 6 (.cut 2 5 .mass (.cut 1 5 .mass (.word c4_8))) (.cut 3 12 (.cut 1 5 (.cut 2 5 .mass (.cut 3 7 .mass (.cut 2 6 .mass (.cut 3 9 (.cut 2 7 .mass (.word c4_9)) (.cut 2 7 .mass (.word c4_9)))))) (.word c4_8)) (.cut 1 5 (.cut 2 5 .mass (.cut 3 24 (.cut 2 6 .mass (.cut 3 16 (.cut 2 7 .mass (.word c4_9)) (.cut 2 7 .mass (.word c4_1)))) (.cut 2 6 .mass (.cut 3 95 (.cut 2 7 .mass (.word c4_1)) (.cut 2 7 .mass (.word c4_1)))))) (.word c4_10)))) (.word c4_11)) (.word c4_12)) (.word c4_2))))
theorem ok4 : Verified 4 := ⟨t4, by decide +kernel⟩
#print axioms ok4

end Packing.Small
