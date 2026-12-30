import Packing.Band9Group0Part0
import Packing.Band9Group0Part1
import Packing.Band9Group0Part2
import Packing.Band9Group0Part3
import Packing.Band9Group0Part4
import Packing.Band9Group0Part5
import Packing.Band9Group0Part6
import Packing.Band9Group0Part7
import Packing.Band9Group0Part8
import Packing.Band9Group0Part9
import Packing.Band9Group0Part10
import Packing.Band9Group0Part11
import Packing.Band9Group0Part12

/-! Generated from cover.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Rational.Cert

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

theorem four : BaseCase [] (1/4) 9 := by
  have aux := complete_bands (g:=g9_0) (n:=8) (R:=30442140388624164222265150363328141354481477370884382788000)
    (by decide +kernel) (by decide) (by decide +kernel) ((((((((((((b9_0_0.join b9_0_1).join b9_0_2).join b9_0_3).join b9_0_4).join b9_0_5).join b9_0_6).join b9_0_7).join b9_0_8).join b9_0_9).join b9_0_10).join b9_0_11).join b9_0_12)
  have pref : g9_0.prefix = [] := by decide +kernel
  have lim : g9_0.bound = (1/4) := by decide +kernel
  rw [pref,lim] at aux
  exact aux

#print axioms four

end Packing.Rational.Cert
