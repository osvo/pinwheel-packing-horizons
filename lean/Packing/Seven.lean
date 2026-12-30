import Packing.Partition

/-! Additional seven-day check for the sharp bound at exact lifetime six. -/
namespace Packing.FiniteCheck

def seven : Row := ⟨16,15,[[2,3,5],[3,3,5,5]]⟩

def SevenVerified (k : ℕ) : Prop :=
  ∃ t, check seven 7 k (fun _ => 1) (fun _ => 7) t = true

private def s1 : Tree := (.word 127)
private theorem ok1 : SevenVerified 1 := ⟨s1, by decide +kernel⟩

private def s2 : Tree := (.cut 0 1 .high (.word 180388626517))
private theorem ok2 : SevenVerified 2 := ⟨s2, by decide +kernel⟩

private def s3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 1 3 (.cut 0 2 (.cut 2 3 .high (.cut 2 4 .high (.cut 2 5 (.exceptional [2,3,5]) (.word 1199038364877020201002)))) (.word 664082786730853269577)) (.word 313594649545120153642)) (.word 664082786730853269577)))))
private theorem ok3 : SevenVerified 3 := ⟨s3, by decide +kernel⟩

private def s4 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 2 3 .high (.cut 0 2 (.cut 1 4 (.cut 2 4 .high (.cut 1 3 .high (.cut 2 5 .high (.word 2535301200493352291175185252437)))) (.cut 2 5 (.cut 3 5 .high (.word 5149830563500968919943914455082)) (.word 5149830563500968919943914455082))) (.cut 1 4 (.cut 2 4 (.cut 1 3 (.cut 3 4 .high (.cut 3 5 .high (.word 5149830563574755896247342596132))) (.cut 3 4 .high (.word 2614529364225101737633559609362))) (.cut 1 3 (.cut 2 5 (.cut 3 5 (.exceptional [3,3,5,5]) (.word 5149830563574755896247342596132)) (.word 5149830563574755896247342596132)) (.word 5229058726236594186387613286436))) (.word 5229058726089020233832296611876)))) (.word 633825301368493297906630000657)))))
private theorem ok4 : SevenVerified 4 := ⟨s4, by decide +kernel⟩

private def s5 : Tree := (.cut 2 1 .high (.cut 0 1 .high (.cut 2 2 .high (.cut 1 3 .high (.cut 0 2 .high (.cut 2 4 (.cut 3 4 .high (.cut 0 3 .high (.cut 3 5 .high (.word 680564736377178128637586614942206787592)))) (.cut 1 5 (.cut 0 3 (.cut 3 5 .high (.word 22118353850019456450443026063465734209572)) (.cut 3 5 (.cut 0 4 (.cut 1 4 (.cut 4 5 .high (.word 10889035746699089556843220695358336139272)) (.word 11229318113620028020306595302785809383432)) (.word 5444517871368840715601895396234949034017)) (.word 680564736377178127678355923328353435656))) (.word 22118353850019456450295452110910417535012))))))))
private theorem ok5 : SevenVerified 5 := ⟨s5, by decide +kernel⟩

private def s6 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 .high (.cut 0 2 .high (.cut 2 5 (.cut 0 3 .high (.cut 4 5 .high (.cut 0 4 .high (.cut 3 6 (.cut 4 6 .high (.word 1461501648219938664902774389559503714975613976592)) (.word 2923003285550841582948002897247258059444458618896))))) (.cut 0 3 (.cut 3 6 .high (.word 1461501638011467657116164160703523793164677677092)) (.word 94997606427189254417398303704132498653300752646152)))))))))
private theorem ok6 : SevenVerified 6 := ⟨s6, by decide +kernel⟩

private def s7 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 0 2 .high (.cut 3 4 .high (.cut 1 5 .high (.cut 0 3 .high (.cut 3 6 .high (.word 6277101738309684039858724732369392336596485424806577045512)))))))))))
private theorem ok7 : SevenVerified 7 := ⟨s7, by decide +kernel⟩

theorem seven_verified (k : ℕ) (lo : 0 < k) (hi : k ≤ 7) : SevenVerified k := by
  interval_cases k
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7

end Packing.FiniteCheck
