import Packing.Library8

/-! Generated from cover.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Rational.Cert

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

private def pb8_0_0 : Plan 7 := .node w8_0 [(1,.node w8_1 [(2,.node w8_2 [(3,.node w8_3 [(2,.node w8_4 []),(6,.node w8_5 [])]),(4,.node w8_3 [(2,.node w8_6 []),(5,.node w8_5 []),(6,.node w8_5 [])])]),(4,.node w8_7 [(2,.node w8_3 []),(5,.node w8_8 [])])]),(2,.node w8_9 [(1,.node w8_10 [(1,.node w8_2 [(3,.node w8_4 []),(4,.node w8_6 [])]),(2,.node w8_11 [(1,.node w8_12 [(4,.node w8_13 [])])]),(3,.node w8_14 []),(4,.node w8_15 []),(5,.node w8_15 [(2,.node w8_16 []),(5,.node w8_17 [])]),(6,.node w8_15 [(1,.node w8_2 []),(2,.node w8_11 [(1,.node w8_2 [])]),(3,.node w8_18 []),(5,.node w8_16 [])])]),(3,.node w8_19 []),(4,.node w8_20 [(1,.node w8_21 []),(2,.node w8_22 []),(3,.node w8_23 []),(5,.node w8_24 [])]),(5,.node w8_25 [(1,.node w8_17 [(2,.node w8_16 [])]),(3,.node w8_26 [(1,.node w8_27 []),(2,.node w8_27 [])]),(4,.node w8_24 [(1,.node w8_28 [])])])]),(5,.node w8_29 [(1,.node w8_30 []),(2,.node w8_24 [(1,.node w8_31 [])]),(3,.node w8_24 [(1,.node w8_32 []),(3,.node w8_33 [(1,.node w8_32 [])])])])]
theorem b8_0_0 : Covered g8_0 7 0 3233523964616821492469376941358081108307614980905200 := by
  apply cover_band (tree:=pb8_0_0) (fuel:=6)
  all_goals decide +kernel

private def pb8_0_1 : Plan 7 := .node w8_0 [(1,.node w8_1 [(2,.node w8_5 [(2,.node w8_2 [])]),(4,.node w8_8 [(3,.node w8_34 []),(6,.node w8_34 [])])]),(2,.node w8_27 [(1,.node w8_35 [(2,.node w8_36 []),(3,.node w8_18 []),(4,.node w8_17 [(4,.node w8_37 [])])]),(3,.node w8_38 [(1,.node w8_39 [])]),(4,.node w8_22 [(3,.node w8_26 [(2,.node w8_24 [])]),(5,.node w8_24 [])])]),(5,.node w8_29 [(1,.node w8_30 []),(2,.node w8_24 []),(3,.node w8_24 [(3,.node w8_40 [])])])]
theorem b8_0_1 : Covered g8_0 7 3233523964616821492469376941358081108307614980905200 5389206607694702487448961568930135180512691634842000 := by
  apply cover_band (tree:=pb8_0_1) (fuel:=5)
  all_goals decide +kernel

private def pb8_0_2 : Plan 7 := .node w8_41 [(1,.node w8_42 [(1,.node w8_43 [(3,.node w8_34 [])]),(2,.node w8_30 [(2,.node w8_17 []),(3,.node w8_44 []),(6,.node w8_45 [])]),(4,.node w8_30 [(6,.node w8_46 [])])]),(2,.node w8_22 []),(3,.node w8_47 [(2,.node w8_38 []),(5,.node w8_48 [])]),(4,.node w8_24 [(1,.node w8_29 []),(3,.node w8_47 [])])]
theorem b8_0_2 : Covered g8_0 7 5389206607694702487448961568930135180512691634842000 8083809911542053731173442353395202770769037452263000 := by
  apply cover_band (tree:=pb8_0_2) (fuel:=4)
  all_goals decide +kernel

private def pb8_0_3 : Plan 7 := .node w8_29 [(1,.node w8_42 [(2,.node w8_44 [])]),(2,.node w8_22 []),(3,.node w8_33 [(1,.node w8_47 [(5,.node w8_49 [])]),(4,.node w8_47 [])])]
theorem b8_0_3 : Covered g8_0 7 8083809911542053731173442353395202770769037452263000 10778413215389404974897923137860270361025383269684000 := by
  apply cover_band (tree:=pb8_0_3) (fuel:=4)
  all_goals decide +kernel

private def pb8_0_4 : Plan 7 := .node w8_50 [(2,.node w8_51 [(1,.node w8_49 [(1,.node w8_52 []),(2,.node w8_53 [(1,.node w8_31 []),(6,.node w8_31 [])]),(4,.node w8_33 [(1,.node w8_54 []),(6,.node w8_52 [])])]),(5,.node w8_55 [(4,.node w8_56 [(1,.node w8_57 [])])])])]
theorem b8_0_4 : Covered g8_0 7 10778413215389404974897923137860270361025383269684000 12934095858467285969877507765432324433230459923620800 := by
  apply cover_band (tree:=pb8_0_4) (fuel:=5)
  all_goals decide +kernel

private def pb8_0_5 : Plan 7 := .node w8_50 [(2,.node w8_55 [(4,.node w8_56 [])])]
theorem b8_0_5 : Covered g8_0 7 12934095858467285969877507765432324433230459923620800 16167619823084107462346884706790405541538074904526000 := by
  apply cover_band (tree:=pb8_0_5) (fuel:=3)
  all_goals decide +kernel

private def pb8_0_6 : Plan 7 := .node w8_58 []
theorem b8_0_6 : Covered g8_0 7 16167619823084107462346884706790405541538074904526000 18477279797810408528396439664903320618900657033744000 := by
  apply cover_band (tree:=pb8_0_6) (fuel:=1)
  all_goals decide +kernel

private def pb8_0_7 : Plan 7 := .node w8_58 []
theorem b8_0_7 : Covered g8_0 7 18477279797810408528396439664903320618900657033744000 21556826430778809949795846275720540722050766539368000 := by
  apply cover_band (tree:=pb8_0_7) (fuel:=1)
  all_goals decide +kernel

private def pb8_0_8 : Plan 7 := .node w8_58 []
theorem b8_0_8 : Covered g8_0 7 21556826430778809949795846275720540722050766539368000 25868191716934571939755015530864648866460919847241600 := by
  apply cover_band (tree:=pb8_0_8) (fuel:=1)
  all_goals decide +kernel

private def pb8_0_9 : Plan 7 := .node w8_58 []
theorem b8_0_9 : Covered g8_0 7 25868191716934571939755015530864648866460919847241600 32335239646168214924693769413580811083076149809052000 := by
  apply cover_band (tree:=pb8_0_9) (fuel:=1)
  all_goals decide +kernel


end Packing.Rational.Cert
