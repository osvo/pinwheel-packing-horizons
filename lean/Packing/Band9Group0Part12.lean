import Packing.Library9

/-! Generated from cover.json. See the FGOW attribution in the provenance note. -/
namespace Packing.Rational.Cert

set_option maxRecDepth 60000
set_option maxHeartbeats 256000000
set_option Elab.async false

private def pb9_0_12 : Plan 8 := .node w9_2715 [(0,.node w9_2752 [(0,.node w9_2724 []),(1,.node w9_2661 []),(2,.node w9_2620 []),(6,.node w9_2620 []),(7,.node w9_2620 [])]),(1,.node w9_2753 [(2,.node w9_2740 []),(3,.node w9_2714 []),(4,.node w9_2661 []),(5,.node w9_2661 [])]),(5,.node w9_2621 []),(7,.node w9_2621 [])]
theorem b9_0_12 : Covered g9_0 8 24353712310899331377812120290662513083585181896707506230400 30442140388624164222265150363328141354481477370884382788000 := by
  apply cover_band (tree:=pb9_0_12) (fuel:=3)
  all_goals decide +kernel


end Packing.Rational.Cert
