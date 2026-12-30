import Packing.Band8Group0Part9
import Packing.Band8Group1Part9
import Packing.Band8Group2Part9
import Packing.Band8Group3Part9

/-! Generated from cover.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Rational.Cert

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

theorem two : BaseCase [1/2] (1/4) 8 := by
  have aux := complete_bands (g:=g8_0) (n:=7) (R:=32335239646168214924693769413580811083076149809052000)
    (by decide +kernel) (by decide) (by decide +kernel) (((((((((b8_0_0.join b8_0_1).join b8_0_2).join b8_0_3).join b8_0_4).join b8_0_5).join b8_0_6).join b8_0_7).join b8_0_8).join b8_0_9)
  have pref : g8_0.prefix = [1/2] := by decide +kernel
  have lim : g8_0.bound = (1/4) := by decide +kernel
  rw [pref,lim] at aux
  exact aux

#print axioms two
theorem threes : BaseCase [1/3,1/3] (1/3) 8 := by
  have aux := complete_bands (g:=g8_1) (n:=7) (R:=32335239646168214924693769413580811083076149809052000)
    (by decide +kernel) (by decide) (by decide +kernel) (((((((((b8_1_0.join b8_1_1).join b8_1_2).join b8_1_3).join b8_1_4).join b8_1_5).join b8_1_6).join b8_1_7).join b8_1_8).join b8_1_9)
  have pref : g8_1.prefix = [1/3,1/3] := by decide +kernel
  have lim : g8_1.bound = (1/3) := by decide +kernel
  rw [pref,lim] at aux
  exact aux

#print axioms threes
theorem threeFour : BaseCase [1/3,1/4] (21/100) 8 := by
  have aux := complete_bands (g:=g8_2) (n:=7) (R:=32335239646168214924693769413580811083076149809052000)
    (by decide +kernel) (by decide) (by decide +kernel) (((((((((b8_2_0.join b8_2_1).join b8_2_2).join b8_2_3).join b8_2_4).join b8_2_5).join b8_2_6).join b8_2_7).join b8_2_8).join b8_2_9)
  have pref : g8_2.prefix = [1/3,1/4] := by decide +kernel
  have lim : g8_2.bound = (21/100) := by decide +kernel
  rw [pref,lim] at aux
  exact aux

#print axioms threeFour
theorem three : BaseCase [1/3] (21/100) 8 := by
  have aux := complete_bands (g:=g8_3) (n:=7) (R:=32335239646168214924693769413580811083076149809052000)
    (by decide +kernel) (by decide) (by decide +kernel) (((((((((b8_3_0.join b8_3_1).join b8_3_2).join b8_3_3).join b8_3_4).join b8_3_5).join b8_3_6).join b8_3_7).join b8_3_8).join b8_3_9)
  have pref : g8_3.prefix = [1/3] := by decide +kernel
  have lim : g8_3.bound = (21/100) := by decide +kernel
  rw [pref,lim] at aux
  exact aux

#print axioms three

end Packing.Rational.Cert
