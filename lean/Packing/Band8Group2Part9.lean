import Packing.Library8

/-! Generated from cover.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Rational.Cert

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

private def pb8_2_0 : Plan 7 := .node w8_65 [(2,.node w8_66 [(2,.node w8_67 [(3,.node w8_68 [])]),(3,.node w8_69 [(3,.node w8_70 []),(5,.node w8_71 [(4,.node w8_72 [])])]),(5,.node w8_73 [])]),(3,.node w8_74 [(2,.node w8_75 [(2,.node w8_69 [(3,.node w8_70 [])]),(5,.node w8_76 []),(6,.node w8_77 [])]),(4,.node w8_78 [(2,.node w8_77 [(4,.node w8_79 [])]),(5,.node w8_80 [])]),(5,.node w8_81 [(2,.node w8_82 []),(4,.node w8_83 [])])]),(4,.node w8_84 [(2,.node w8_85 [(2,.node w8_66 []),(3,.node w8_77 []),(5,.node w8_86 [])]),(3,.node w8_87 [(2,.node w8_77 [(3,.node w8_88 []),(4,.node w8_79 [])])]),(5,.node w8_89 [(2,.node w8_90 [(2,.node w8_86 []),(3,.node w8_83 [])]),(5,.node w8_91 [])])]),(5,.node w8_83 [(2,.node w8_81 [(4,.node w8_86 [])]),(4,.node w8_89 [(5,.node w8_91 [])])])]
theorem b8_2_0 : Covered g8_2 7 0 3233523964616821492469376941358081108307614980905200 := by
  apply cover_band (tree:=pb8_2_0) (fuel:=5)
  all_goals decide +kernel

private def pb8_2_1 : Plan 7 := .node w8_92 [(2,.node w8_73 [(2,.node w8_93 []),(3,.node w8_94 [(3,.node w8_95 []),(4,.node w8_69 []),(6,.node w8_96 [])])]),(3,.node w8_81 [(2,.node w8_77 [(2,.node w8_95 []),(3,.node w8_82 []),(5,.node w8_97 [(2,.node w8_98 []),(3,.node w8_82 []),(4,.node w8_99 [])])]),(3,.node w8_82 []),(4,.node w8_87 [(2,.node w8_100 []),(5,.node w8_101 [])])]),(5,.node w8_83 [(2,.node w8_81 []),(4,.node w8_101 [])])]
theorem b8_2_1 : Covered g8_2 7 3233523964616821492469376941358081108307614980905200 5389206607694702487448961568930135180512691634842000 := by
  apply cover_band (tree:=pb8_2_1) (fuel:=5)
  all_goals decide +kernel

private def pb8_2_2 : Plan 7 := .node w8_92 [(2,.node w8_102 [(3,.node w8_96 [])]),(3,.node w8_103 [(2,.node w8_97 [(3,.node w8_82 []),(4,.node w8_100 [])]),(4,.node w8_104 [(2,.node w8_80 [(2,.node w8_100 []),(5,.node w8_83 [])]),(5,.node w8_105 [])])]),(5,.node w8_90 [(2,.node w8_106 []),(3,.node w8_105 [])])]
theorem b8_2_2 : Covered g8_2 7 5389206607694702487448961568930135180512691634842000 8083809911542053731173442353395202770769037452263000 := by
  apply cover_band (tree:=pb8_2_2) (fuel:=5)
  all_goals decide +kernel

private def pb8_2_3 : Plan 7 := .node w8_107 [(2,.node w8_92 []),(3,.node w8_105 [(2,.node w8_103 [(2,.node w8_97 []),(4,.node w8_92 [(3,.node w8_108 []),(5,.node w8_108 [])])]),(3,.node w8_103 []),(4,.node w8_101 []),(6,.node w8_109 [(2,.node w8_110 [(4,.node w8_111 [])]),(4,.node w8_112 [(2,.node w8_111 [])])])])]
theorem b8_2_3 : Covered g8_2 7 8083809911542053731173442353395202770769037452263000 10778413215389404974897923137860270361025383269684000 := by
  apply cover_band (tree:=pb8_2_3) (fuel:=5)
  all_goals decide +kernel

private def pb8_2_4 : Plan 7 := .node w8_109 [(2,.node w8_107 [(3,.node w8_103 [])]),(4,.node w8_91 [(2,.node w8_113 [(5,.node w8_112 [])])])]
theorem b8_2_4 : Covered g8_2 7 10778413215389404974897923137860270361025383269684000 12934095858467285969877507765432324433230459923620800 := by
  apply cover_band (tree:=pb8_2_4) (fuel:=4)
  all_goals decide +kernel

private def pb8_2_5 : Plan 7 := .node w8_91 []
theorem b8_2_5 : Covered g8_2 7 12934095858467285969877507765432324433230459923620800 16167619823084107462346884706790405541538074904526000 := by
  apply cover_band (tree:=pb8_2_5) (fuel:=1)
  all_goals decide +kernel

private def pb8_2_6 : Plan 7 := .node w8_58 []
theorem b8_2_6 : Covered g8_2 7 16167619823084107462346884706790405541538074904526000 18477279797810408528396439664903320618900657033744000 := by
  apply cover_band (tree:=pb8_2_6) (fuel:=1)
  all_goals decide +kernel

private def pb8_2_7 : Plan 7 := .node w8_58 []
theorem b8_2_7 : Covered g8_2 7 18477279797810408528396439664903320618900657033744000 21556826430778809949795846275720540722050766539368000 := by
  apply cover_band (tree:=pb8_2_7) (fuel:=1)
  all_goals decide +kernel

private def pb8_2_8 : Plan 7 := .node w8_58 []
theorem b8_2_8 : Covered g8_2 7 21556826430778809949795846275720540722050766539368000 25868191716934571939755015530864648866460919847241600 := by
  apply cover_band (tree:=pb8_2_8) (fuel:=1)
  all_goals decide +kernel

private def pb8_2_9 : Plan 7 := .node w8_58 []
theorem b8_2_9 : Covered g8_2 7 25868191716934571939755015530864648866460919847241600 32335239646168214924693769413580811083076149809052000 := by
  apply cover_band (tree:=pb8_2_9) (fuel:=1)
  all_goals decide +kernel


end Packing.Rational.Cert
