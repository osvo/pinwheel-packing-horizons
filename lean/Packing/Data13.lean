import Packing.Partition

/-! Generated from windows.json. Every tree is verified by kernel reduction. -/
namespace Packing.FiniteCheck

set_option maxRecDepth 50000
set_option maxHeartbeats 128000000
set_option Elab.async false

private def w1_1 : Tree := (.word 1)
private theorem v1_1 : Verified 1 1 :=
  ⟨w1_1, by decide +kernel⟩

private def w1_2 : Tree := (.exceptional [1,1])
private theorem v1_2 : Verified 1 2 :=
  ⟨w1_2, by decide +kernel⟩

theorem at1 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 1) : Verified 1 k := by
  change k ≤ 2 at hi
  interval_cases k
  · exact v1_1
  · exact v1_2

private def w2_1 : Tree := (.word 3)
private theorem v2_1 : Verified 2 1 :=
  ⟨w2_1, by decide +kernel⟩

private def w2_2 : Tree := (.cut 0 1 (.cut 1 1 .high (.exceptional [1,2])) (.word 8589934593))
private theorem v2_2 : Verified 2 2 :=
  ⟨w2_2, by decide +kernel⟩

private def w2_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.exceptional [2,2,2])))
private theorem v2_3 : Verified 2 3 :=
  ⟨w2_3, by decide +kernel⟩

theorem at2 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 2) : Verified 2 k := by
  change k ≤ 3 at hi
  interval_cases k
  · exact v2_1
  · exact v2_2
  · exact v2_3

private def w3_1 : Tree := (.word 7)
private theorem v3_1 : Verified 3 1 :=
  ⟨w3_1, by decide +kernel⟩

private def w3_2 : Tree := (.cut 0 1 (.cut 1 1 .high (.cut 1 2 .high (.exceptional [1,3]))) (.word 8589934597))
private theorem v3_2 : Verified 3 2 :=
  ⟨w3_2, by decide +kernel⟩

private def w3_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 (.cut 2 2 .high (.exceptional [2,2,3])) (.word 18446744090889420802))))
private theorem v3_3 : Verified 3 3 :=
  ⟨w3_3, by decide +kernel⟩

private def w3_4 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 2 .high (.exceptional [3,3,3,3])))))
private theorem v3_4 : Verified 3 4 :=
  ⟨w3_4, by decide +kernel⟩

theorem at3 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 3) : Verified 3 k := by
  change k ≤ 4 at hi
  interval_cases k
  · exact v3_1
  · exact v3_2
  · exact v3_3
  · exact v3_4

private def w4_1 : Tree := (.word 15)
private theorem v4_1 : Verified 4 1 :=
  ⟨w4_1, by decide +kernel⟩

private def w4_2 : Tree := (.cut 0 1 .high (.word 42949672965))
private theorem v4_2 : Verified 4 2 :=
  ⟨w4_2, by decide +kernel⟩

private def w4_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 2 (.cut 1 3 (.cut 2 3 (.exceptional [2,3,3]) (.word 18446744090889420810)) (.word 18446744090889420810)) (.word 73786976303428141065)))))
private theorem v4_3 : Verified 4 3 :=
  ⟨w4_3, by decide +kernel⟩

private def w4_4 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 2 .high (.cut 1 3 (.cut 2 3 .high (.word 79228162661838290191810297860)) (.word 79228162551157825775322791940))))))
private theorem v4_4 : Verified 4 4 :=
  ⟨w4_4, by decide +kernel⟩

theorem at4 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 4) : Verified 4 k := by
  change k ≤ 4 at hi
  interval_cases k
  · exact v4_1
  · exact v4_2
  · exact v4_3
  · exact v4_4

private def w5_1 : Tree := (.word 31)
private theorem v5_1 : Verified 5 1 :=
  ⟨w5_1, by decide +kernel⟩

private def w5_2 : Tree := (.cut 0 1 .high (.word 42949672981))
private theorem v5_2 : Verified 5 2 :=
  ⟨w5_2, by decide +kernel⟩

private def w5_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 0 2 (.cut 1 3 (.cut 2 3 (.exceptional [2,3,3]) (.word 313594649270242246666)) (.word 313594649270242246666)) (.word 73786976372147617801)) (.word 73786976372147617801)))))
private theorem v5_3 : Verified 5 3 :=
  ⟨w5_3, by decide +kernel⟩

private def w5_4 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 2 3 .high (.cut 0 2 (.cut 1 4 (.cut 1 3 .high (.cut 2 4 .high (.word 79228162809412242790076645386))) (.word 79228162588051313957101633546)) (.cut 1 4 (.cut 1 3 (.cut 2 4 (.cut 3 4 (.exceptional [3,3,4,4]) (.word 79228162661838290260529774596)) (.word 79228162661838290260529774596)) (.word 1346878762779387227272025997316)) (.word 158456325176102627845483790340)))) (.word 633825300187901677051779743761)))))
private theorem v5_4 : Verified 5 4 :=
  ⟨w5_4, by decide +kernel⟩

private def w5_5 : Tree := (.cut 2 1 .high (.cut 0 1 .high (.cut 2 2 .high (.cut 1 3 .high (.cut 0 2 .high (.cut 2 4 (.cut 0 3 .high (.cut 3 4 .high (.word 340282368188589063728497497093070389256))) (.word 340282367079394788787051187832568676356)))))))
private theorem v5_5 : Verified 5 5 :=
  ⟨w5_5, by decide +kernel⟩

theorem at5 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 5) : Verified 5 k := by
  change k ≤ 5 at hi
  interval_cases k
  · exact v5_1
  · exact v5_2
  · exact v5_3
  · exact v5_4
  · exact v5_5

private def w6_1 : Tree := (.word 63)
private theorem v6_1 : Verified 6 1 :=
  ⟨w6_1, by decide +kernel⟩

private def w6_2 : Tree := (.cut 0 1 .high (.word 180388626453))
private theorem v6_2 : Verified 6 2 :=
  ⟨w6_2, by decide +kernel⟩

private def w6_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 0 2 (.cut 1 3 (.cut 2 3 .high (.cut 2 4 .high (.cut 2 5 (.exceptional [2,3,5]) (.word 18446744159608897578)))) (.word 313594649270242246698)) (.word 664082786730853269513)) (.word 664082786730853269513)))))
private theorem v6_3 : Verified 6 3 :=
  ⟨w6_3, by decide +kernel⟩

private def w6_4 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 2 3 .high (.cut 0 2 (.cut 1 4 .high (.cut 2 5 .high (.word 79228162588051313957101633578))) (.cut 1 4 (.cut 2 4 (.cut 1 3 .high (.cut 3 4 .high (.word 1267650600855418700020007829513))) (.word 158456325323676580521059549193)) (.word 158456325176102627845483790372)))) (.word 633825300187901677189218697233)))))
private theorem v6_4 : Verified 6 4 :=
  ⟨w6_4, by decide +kernel⟩

private def w6_5 : Tree := (.cut 2 1 .high (.cut 0 1 .high (.cut 2 2 .high (.cut 1 3 .high (.cut 0 2 .high (.cut 2 4 .high (.cut 0 4 (.cut 0 3 (.cut 2 5 .high (.word 340282367079394788787051187832568676388)) (.word 11229318108549425619615038625631971573768)) (.word 5444517871368840715601895395960071127073))))))))
private theorem v6_5 : Verified 6 5 :=
  ⟨w6_5, by decide +kernel⟩

private def w6_6 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 0 2 .high (.cut 1 4 .high (.cut 0 3 .high (.cut 2 5 .high (.word 1461501638011467652362474410290385395321069895688)))))))))
private theorem v6_6 : Verified 6 6 :=
  ⟨w6_6, by decide +kernel⟩

theorem at6 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 6) : Verified 6 k := by
  change k ≤ 6 at hi
  interval_cases k
  · exact v6_1
  · exact v6_2
  · exact v6_3
  · exact v6_4
  · exact v6_5
  · exact v6_6

private def w7_1 : Tree := (.word 127)
private theorem v7_1 : Verified 7 1 :=
  ⟨w7_1, by decide +kernel⟩

private def w7_2 : Tree := (.cut 0 1 .high (.word 180388626517))
private theorem v7_2 : Verified 7 2 :=
  ⟨w7_2, by decide +kernel⟩

private def w7_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 1 3 (.cut 0 2 (.cut 2 3 .high (.cut 2 4 .high (.cut 2 5 (.exceptional [2,3,5]) (.word 1199038364877020201002)))) (.word 664082786730853269577)) (.word 313594649545120153642)) (.word 664082786730853269577)))))
private theorem v7_3 : Verified 7 3 :=
  ⟨w7_3, by decide +kernel⟩

private def w7_4 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 2 3 .high (.cut 0 2 (.cut 1 4 .high (.cut 2 5 .high (.word 5149830563500968919943914455082))) (.cut 1 4 (.cut 2 4 (.cut 1 3 .high (.cut 3 4 .high (.word 2614529364225101737633559609362))) (.cut 1 3 (.cut 2 5 (.cut 3 5 .high (.word 5149830563574755896247342596132)) (.word 5149830563574755896247342596132)) (.word 5229058726236594186387613286436))) (.word 5229058726089020233832296611876)))) (.word 633825301368493297906630000657)))))
private theorem v7_4 : Verified 7 4 :=
  ⟨w7_4, by decide +kernel⟩

private def w7_5 : Tree := (.cut 2 1 .high (.cut 0 1 .high (.cut 2 2 .high (.cut 1 3 .high (.cut 0 2 .high (.cut 2 4 .high (.cut 1 5 (.cut 0 3 (.cut 3 5 .high (.word 22118353850019456450443026063465734209572)) (.cut 3 5 (.cut 0 4 (.cut 1 4 .high (.word 11229318113620028020306595302785809383432)) (.word 5444517871368840715601895396234949034017)) (.word 680564736377178127678355923328353435656))) (.word 22118353850019456450295452110910417535012))))))))
private theorem v7_5 : Verified 7 5 :=
  ⟨w7_5, by decide +kernel⟩

private def w7_6 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 .high (.cut 0 2 .high (.cut 2 5 (.cut 0 3 .high (.cut 4 5 .high (.cut 0 4 .high (.cut 3 6 .high (.word 2923003285550841582948002897247258059444458618896))))) (.cut 0 3 .high (.word 94997606427189254417398303704132498653300752646152)))))))))
private theorem v7_6 : Verified 7 6 :=
  ⟨w7_6, by decide +kernel⟩

private def w7_7 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 0 2 .high (.cut 3 4 .high (.cut 1 5 .high (.cut 0 3 .high (.cut 3 6 .high (.word 6277101738309684039858724732369392336596485424806577045512)))))))))))
private theorem v7_7 : Verified 7 7 :=
  ⟨w7_7, by decide +kernel⟩

theorem at7 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 7) : Verified 7 k := by
  change k ≤ 7 at hi
  interval_cases k
  · exact v7_1
  · exact v7_2
  · exact v7_3
  · exact v7_4
  · exact v7_5
  · exact v7_6
  · exact v7_7

private def w8_1 : Tree := (.word 255)
private theorem v8_1 : Verified 8 1 :=
  ⟨w8_1, by decide +kernel⟩

private def w8_2 : Tree := (.cut 0 1 .high (.word 730144440405))
private theorem v8_2 : Verified 8 2 :=
  ⟨w8_2, by decide +kernel⟩

private def w8_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 1 3 (.cut 0 2 (.cut 2 3 .high (.cut 2 4 .high (.cut 2 5 .high (.cut 2 6 (.exceptional [2,3,6]) (.word 2379629985663150981210))))) (.word 664082787280609083465)) (.word 313594649545120153770)) (.word 664082787280609083465)))))
private theorem v8_3 : Verified 8 3 :=
  ⟨w8_3, by decide +kernel⟩

private def w8_4 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 2 3 .high (.cut 1 4 (.cut 0 2 (.cut 2 4 .high (.cut 1 3 .high (.cut 2 5 .high (.cut 2 6 .high (.word 158456325618824486129909104725))))) (.cut 2 4 (.cut 1 3 .high (.cut 3 4 .high (.word 5229058728450203475271414186020))) (.cut 1 3 (.cut 2 5 (.cut 3 5 .high (.word 5149830563574755896797098410020)) (.word 5149830563574755896797098410020)) (.word 5229058726236594186937369100324)))) (.cut 0 2 (.cut 2 5 .high (.word 5149830563500968919943914455210)) (.word 5229058726089020233832296611876)))) (.word 10775030103194328509880255643665)))))
private theorem v8_4 : Verified 8 4 :=
  ⟨w8_4, by decide +kernel⟩

private def w8_5 : Tree := (.cut 2 1 .high (.cut 0 1 .high (.cut 2 2 .high (.cut 1 3 .high (.cut 0 2 (.cut 2 4 .high (.cut 2 5 .high (.cut 1 6 .high (.cut 2 7 .high (.word 340282367237851113815579863260174745770))))) (.cut 2 4 (.cut 3 4 .high (.cut 0 3 .high (.cut 3 5 .high (.cut 3 6 .high (.word 680564736377178128637586615453307895825))))) (.cut 1 5 (.cut 0 3 (.cut 3 5 .high (.cut 2 6 (.cut 1 4 (.cut 3 6 .high (.word 680564738912479328134814726613817622564)) (.word 22118353860160661252121287322884043178020)) (.word 680564735109527528335570237661766484004))) (.cut 3 5 (.cut 0 4 (.cut 1 4 .high (.cut 4 5 .high (.word 10889035746699089559204403936754504040465))) (.word 5444517871368840717963078637669771640865)) (.word 10889035741786943482102529897639704526865))) (.word 22118353860160661252121287322884043178020))))))))
private theorem v8_5 : Verified 8 5 :=
  ⟨w8_5, by decide +kernel⟩

private def w8_6 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 (.cut 0 2 .high (.cut 3 4 .high (.cut 3 5 .high (.cut 0 3 .high (.cut 2 6 .high (.word 2923003276022935306626424720923114893333871198225)))))) (.cut 0 2 .high (.cut 2 5 (.cut 0 3 .high (.cut 4 5 .high (.cut 3 6 .high (.word 2923003285550841582948002899608441300879281225745)))) (.cut 0 3 (.cut 3 6 .high (.word 188533711216367041187187822748387750309124043178020)) (.cut 1 6 (.cut 3 6 (.cut 0 4 (.cut 4 6 .high (.word 2923003296439877319664343977735894075746631549064)) (.word 94997606470745397383278427027444448404532723974160)) (.word 2923003276022935309161725920789277885453175881864)) (.word 2923003276022935305358774120104589681169224695944))))))))))
private theorem v8_6 : Verified 8 6 :=
  ⟨w8_6, by decide +kernel⟩

private def w8_7 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 .high (.cut 0 2 .high (.cut 3 5 .high (.cut 2 6 (.cut 0 3 .high (.cut 4 6 .high (.cut 0 5 .high (.word 809746123867804821831256712913453311654497024553838054473760)))) (.cut 0 3 .high (.cut 0 5 (.cut 3 7 .high (.word 6277101738309684039858724729834091137025470337282509635720)) (.word 809746123867804821810839770898513916497784623126433872478240))))))))))))
private theorem v8_7 : Verified 8 7 :=
  ⟨w8_7, by decide +kernel⟩

private def w8_8 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 .high (.cut 0 2 .high (.cut 3 5 .high (.cut 2 6 .high (.cut 0 3 .high (.cut 0 5 .high (.cut 3 7 .high (.word 26959946679704843271286383166737080138375929096323839140869311561760)))))))))))))
private theorem v8_8 : Verified 8 8 :=
  ⟨w8_8, by decide +kernel⟩

theorem at8 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 8) : Verified 8 k := by
  change k ≤ 8 at hi
  interval_cases k
  · exact v8_1
  · exact v8_2
  · exact v8_3
  · exact v8_4
  · exact v8_5
  · exact v8_6
  · exact v8_7
  · exact v8_8

private def w9_1 : Tree := (.word 511)
private theorem v9_1 : Verified 9 1 :=
  ⟨w9_1, by decide +kernel⟩

private def w9_2 : Tree := (.cut 0 1 .high (.word 730144440661))
private theorem v9_2 : Verified 9 2 :=
  ⟨w9_2, by decide +kernel⟩

private def w9_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 1 3 (.cut 0 2 (.cut 2 3 .high (.cut 2 5 .high (.cut 2 6 .high (.cut 2 7 (.exceptional [2,3,7]) (.word 4740813227304132018346))))) (.word 5386449270150254297161)) (.word 5035961132414765367466)) (.word 5386449270150254297161)))))
private theorem v9_3 : Verified 9 3 :=
  ⟨w9_3, by decide +kernel⟩

private def w9_4 : Tree := (.cut 1 1 .high (.cut 0 2 (.cut 2 2 .high (.cut 0 1 .high (.cut 1 3 .high (.cut 2 5 .high (.cut 1 6 (.cut 1 4 (.cut 2 6 .high (.word 5070602400986704583454177099946)) (.word 5149830568223335402813559668906)) (.word 316912650352205255828406534314)))))) (.cut 1 3 (.cut 2 3 .high (.cut 2 5 .high (.word 5149830563574755896797098410276))) (.cut 1 5 (.cut 2 4 (.cut 3 5 (.cut 0 3 .high (.word 10775030103194328509880255643921)) (.cut 0 3 (.cut 3 6 .high (.cut 3 7 (.exceptional [3,4,4,7]) (.word 10141204806880243088324661608521))) (.word 10775030103194328509880255643921))) (.word 5229058726236594186937369100580)) (.word 10299661127001937839819109433636)))))
private theorem v9_4 : Verified 9 4 :=
  ⟨w9_4, by decide +kernel⟩

private def w9_5 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 0 4 (.cut 2 5 (.cut 0 2 .high (.cut 3 4 .high (.cut 1 3 .high (.cut 0 3 (.cut 3 6 .high (.cut 1 4 .high (.word 87792850668137424776442077738187985256521))) (.cut 3 6 (.cut 1 4 .high (.cut 4 5 .high (.word 22118353860319117581872182480940776292386))) (.word 21778071483256974314221789420177869242641)))))) (.cut 0 2 (.cut 1 3 .high (.cut 1 6 .high (.cut 2 7 .high (.word 87452568298998097760439479365792836878506)))) (.cut 1 3 .high (.cut 1 6 (.cut 0 3 (.cut 3 6 (.cut 1 4 .high (.word 22118353860160661252121287322884043178276)) (.cut 1 4 (.cut 2 7 (.cut 3 7 .high (.word 680564738912479328134814726613817622820)) (.word 680564735109527528335570237661766484260)) (.word 44236707704792602651299190524775076200740))) (.word 22118353870460322379123225163149829210146)) (.word 44236707700355825550647961572332449825060))))) (.word 5444517891651250321614749061617022926881))))))
private theorem v9_5 : Verified 9 5 :=
  ⟨w9_5, by decide +kernel⟩

private def w9_6 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 (.cut 3 5 .high (.cut 0 2 .high (.cut 0 3 .high (.cut 2 6 .high (.cut 3 7 .high (.word 375605920794722614713456529535830010478585666601096)))))) (.cut 0 2 .high (.cut 2 6 (.cut 3 5 .high (.cut 0 3 .high (.cut 4 6 (.cut 0 5 .high (.word 46768052400033411253886755367245318508369313529921)) (.cut 0 5 (.cut 0 4 (.cut 3 7 (.cut 1 5 .high (.word 188533711237464547951814727335912786138228286554146)) (.word 375605920794722614714724180136722322666512575365256)) (.word 93536104790538916243019244274845123481180693332001)) (.word 46768052400033411253886755367245318508369313529921))))) (.cut 0 3 (.cut 3 7 .high (.word 2923003277384064781916082176145989731525767201060)) (.word 377067422432734082366769741896291567924737206124680)))))))))
private theorem v9_6 : Verified 9 6 :=
  ⟨w9_6, by decide +kernel⟩

private def w9_7 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 .high (.cut 0 2 .high (.cut 3 6 .high (.cut 0 5 (.cut 0 3 .high (.cut 2 7 (.cut 1 5 .high (.cut 4 7 .high (.word 1613215145997299959581820817073531994858799479207599412347016))) (.word 1613215145997299959581820817070996693659228464120075344937096))) (.word 809746124241949240967550917963094010772918861395463329808416))))))))))
private theorem v9_7 : Verified 9 7 :=
  ⟨w9_7, by decide +kernel⟩

private def w9_8 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 .high (.cut 0 2 .high (.cut 3 6 .high (.cut 0 5 .high (.cut 2 7 .high (.word 6928706293470268630706042245443762532584414298866978068318124133842976)))))))))))
private theorem v9_8 : Verified 9 8 :=
  ⟨w9_8, by decide +kernel⟩

theorem at9 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 9) : Verified 9 k := by
  change k ≤ 8 at hi
  interval_cases k
  · exact v9_1
  · exact v9_2
  · exact v9_3
  · exact v9_4
  · exact v9_5
  · exact v9_6
  · exact v9_7
  · exact v9_8

private def w10_1 : Tree := (.word 1023)
private theorem v10_1 : Verified 10 1 :=
  ⟨w10_1, by decide +kernel⟩

private def w10_2 : Tree := (.cut 0 1 .high (.word 2929167696213))
private theorem v10_2 : Verified 10 2 :=
  ⟨w10_2, by decide +kernel⟩

private def w10_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 1 4 (.cut 0 2 (.cut 2 3 .high (.cut 2 5 (.cut 1 3 .high (.word 5035961132414765367978)) (.cut 1 3 (.cut 2 7 .high (.cut 2 8 (.exceptional [2,3,8]) (.word 9463179710517374615898))) (.word 295147905471410602666)))) (.word 5386449270150254297673)) (.word 1254378598180480615082)) (.word 5386449270150254297673)))))
private theorem v10_3 : Verified 10 3 :=
  ⟨w10_3, by decide +kernel⟩

private def w10_4 : Tree := (.cut 1 1 .high (.cut 0 2 (.cut 2 2 .high (.cut 0 1 .high (.cut 1 3 .high (.cut 2 5 .high (.cut 1 6 (.cut 1 4 (.cut 2 7 .high (.word 20361637766461082667012205839018)) (.cut 2 7 (.cut 3 6 .high (.cut 1 5 (.cut 3 8 .high (.word 158456325618824486129909104981)) (.word 5070602405709071065220015719082))) (.word 316912651237648972259818209962))) (.word 20599322254003875679775657820842)))))) (.cut 1 4 (.cut 2 3 .high (.cut 2 5 (.cut 0 3 (.cut 3 4 .high (.cut 1 3 .high (.cut 3 6 (.cut 2 4 .high (.word 5229058735681327152676659527972)) (.cut 2 4 (.cut 3 8 (.cut 3 7 .high (.word 20361637776274750514242867167378)) (.word 40644047371330238200116345307428)) (.word 5070602410652798477489571627300))))) (.word 10775030103194328512079278899473)) (.word 5149830573019488862536388837668))) (.word 5229058728450203477466142474532))))
private theorem v10_4 : Verified 10 4 :=
  ⟨w10_4, by decide +kernel⟩

private def w10_5 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 4 (.cut 3 3 .high (.cut 0 2 .high (.cut 1 3 .high (.cut 3 5 .high (.cut 0 3 .high (.cut 3 7 .high (.word 87452568299948835720387425775998606508168))))))) (.cut 0 3 (.cut 0 2 (.cut 1 5 .high (.cut 2 7 .high (.word 87452568298998097761324923081124736926378))) (.cut 1 5 (.cut 3 6 .high (.cut 1 3 .high (.cut 2 7 (.cut 1 4 (.cut 2 5 .high (.cut 3 8 (.cut 4 7 .high (.word 174905136602432972621382613731679141888292)) (.word 680564738912479328134814726613817622820))) (.word 43896425333434887096629319930648561975588)) (.word 174905136598630020821583369242727090749732)))) (.word 22118353860160661261566020288623333605668))) (.cut 1 6 (.cut 3 5 (.cut 0 4 (.cut 4 6 .high (.word 87792850707434593381690961521511877312648)) (.word 179669089755171743614862548066682347192353)) (.cut 0 4 (.cut 3 7 (.cut 1 4 (.cut 4 6 .high (.word 87792850668137424783746988391600305995912)) (.word 44236707702257301455565098206850338259012)) (.word 87792850668137424783746988391600305995912)) (.word 179669089755171743614862548066682347192353))) (.word 175585701332471897747919822646922683875464)))))))
private theorem v10_5 : Verified 10 5 :=
  ⟨w10_5, by decide +kernel⟩

private def w10_6 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 4 .high (.cut 0 3 (.cut 3 6 .high (.cut 0 2 .high (.cut 1 4 .high (.cut 2 7 (.cut 1 5 .high (.cut 4 8 .high (.word 2923003318217948807358095399249740314962695291172))) (.cut 1 6 (.cut 3 8 (.cut 1 5 .high (.word 751211841590806358897132114127150569810093827686692)) (.word 2923003277384064776845479776413663748455388938532)) (.word 751211841590806358893329162326465881605809876500772)))))) (.cut 2 6 (.cut 3 5 .high (.cut 0 4 (.cut 4 7 .high (.cut 1 4 .high (.word 187072209753260710128701679412956944572985984942148))) (.cut 4 7 (.cut 1 5 (.cut 5 6 .high (.cut 3 6 .high (.word 93536104791900045720844202939969190088053746565153))) (.cut 5 6 .high (.word 93536104833414494485357151807381846916828663644193))) (.word 5846006592879754659611097567682747825787775221793)))) (.cut 1 7 (.cut 0 4 (.cut 1 4 (.cut 3 8 (.cut 4 7 .high (.word 375605920968947186576977022829077809483650990866568)) (.word 2923003280106323727424794685088525992818171183240)) (.word 188533711303479327114511292294655568766386296586308)) (.word 189995212941490794766556854054888896811264471203873)) (.word 751211841589445229425645408470841495745006686699656))))))))
private theorem v10_6 : Verified 10 6 :=
  ⟨w10_6, by decide +kernel⟩

private def w10_7 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 .high (.cut 0 2 .high (.cut 3 6 .high (.cut 0 5 (.cut 2 7 (.cut 0 3 .high (.cut 4 8 (.cut 1 5 .high (.cut 5 7 .high (.cut 0 4 .high (.word 803469022135341144342082729346776968182597950852200388362273)))) (.word 12554203476619368164107476456060921220346540947131651326088))) (.cut 0 3 (.cut 3 8 .high (.cut 1 6 .high (.word 3220153190256290235125144038878575399436237318552022119612708))) (.cut 3 8 (.cut 0 4 (.cut 1 5 .high (.word 1613215146745588797895243111190015677409737140782484823212168)) (.word 1619492247735609643621679541800830784796253934459488158351393)) (.word 12554203476619368087884226280982512598730092452300787286152)))) (.cut 2 7 (.cut 4 8 (.cut 5 7 (.cut 1 6 .high (.word 809746124241949241141775489822177726965515431448086027698208)) (.word 1619492247916835846823574946049487666390506381688149578350608)) (.word 25108407128618932720811017159733173309222772320732664823840)) (.word 3226430291994599919163641634141993387318456928240081970397216)))))))))))
private theorem v10_7 : Verified 10 7 :=
  ⟨w10_7, by decide +kernel⟩

private def w10_8 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 2 3 .high (.cut 0 1 .high (.cut 1 4 .high (.cut 3 6 .high (.cut 0 2 .high (.cut 0 5 (.cut 2 7 .high (.cut 0 3 .high (.cut 4 8 .high (.cut 1 6 .high (.word 13830452640260832418140798107805178012028113058173825950488366805942408))))) (.cut 2 7 (.cut 5 8 .high (.word 53919894137770302092973587277317155909836979729965545385991677673488)) (.word 6928706296684144719224022796527686717266739503911384055883709804445728)))))))))))
private theorem v10_8 : Verified 10 8 :=
  ⟨w10_8, by decide +kernel⟩

private def w10_9 : Tree := (.cut 4 1 .high (.cut 1 1 .high (.cut 4 2 .high (.cut 2 3 .high (.cut 0 1 .high (.cut 4 5 .high (.cut 0 2 .high (.cut 1 4 .high (.cut 3 7 .high (.cut 0 5 .high (.cut 2 8 .high (.word 59401341778797128145651324995999469495077309847352425051881165603527291480047648))))))))))))
private theorem v10_9 : Verified 10 9 :=
  ⟨w10_9, by decide +kernel⟩

theorem at10 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 10) : Verified 10 k := by
  change k ≤ 9 at hi
  interval_cases k
  · exact v10_1
  · exact v10_2
  · exact v10_3
  · exact v10_4
  · exact v10_5
  · exact v10_6
  · exact v10_7
  · exact v10_8
  · exact v10_9

private def w11_1 : Tree := (.word 2047)
private theorem v11_1 : Verified 11 1 :=
  ⟨w11_1, by decide +kernel⟩

private def w11_2 : Tree := (.cut 0 1 .high (.word 2929167697237))
private theorem v11_2 : Verified 11 2 :=
  ⟨w11_2, by decide +kernel⟩

private def w11_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 1 4 (.cut 0 2 (.cut 2 3 .high (.cut 2 5 .high (.cut 1 3 (.cut 2 7 .high (.cut 2 9 (.cut 2 8 .high (.exceptional [2,3,9])) (.word 18907912677012579287722))) (.word 5017514392739102327466)))) (.word 5386449274548300808777)) (.word 1254378598180480615082)) (.word 5386449274548300808777)))))
private theorem v11_3 : Verified 11 3 :=
  ⟨w11_3, by decide +kernel⟩

private def w11_4 : Tree := (.cut 1 1 .high (.cut 0 2 (.cut 2 2 .high (.cut 0 1 .high (.cut 1 3 .high (.cut 2 5 .high (.cut 1 6 (.cut 2 7 (.cut 1 4 .high (.cut 3 6 .high (.cut 1 5 (.cut 3 8 .high (.word 20282409622836284260897242743466)) (.word 5070602405709071069618062230186)))) (.word 20361637766461082671410252350122)) (.word 20599322254003875679775657820842)))))) (.cut 1 4 (.cut 2 3 .high (.cut 2 5 (.cut 0 3 (.cut 3 4 .high (.cut 1 3 .high (.cut 3 6 .high (.cut 2 4 (.cut 3 8 .high (.word 40644047390219704131594926162212)) (.word 5070602410652798477489571627300))))) (.word 10775030122083794443557859754257)) (.word 5149830573019488866934435348772))) (.word 5229058728450203477466142474532))))
private theorem v11_4 : Verified 11 4 :=
  ⟨w11_4, by decide +kernel⟩

private def w11_5 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 4 (.cut 3 3 .high (.cut 0 2 .high (.cut 1 3 .high (.cut 3 5 .high (.cut 0 3 .high (.cut 3 7 .high (.word 87452568299948835720387425780396653019272))))))) (.cut 0 3 (.cut 1 5 (.cut 0 2 .high (.cut 3 6 .high (.cut 1 3 (.cut 2 7 .high (.cut 3 9 .high (.word 2722258975932326916190929333091171303716))) (.cut 2 7 (.cut 1 4 (.cut 3 8 (.cut 2 5 .high (.cut 4 7 .high (.word 174905136602432972640272079663157722743076))) (.word 349129708465953465924075145702483756581156)) (.word 43896425414564525511236001626437567119652)) (.word 174905136598630020821583369242727090749732))))) (.cut 0 2 (.cut 2 7 .high (.word 43556142966513948632907690906038831154517)) (.word 22118353860160661261566020293021380116772))) (.cut 1 6 (.cut 3 5 (.cut 0 4 (.cut 4 6 .high (.cut 1 4 .high (.word 175585701352754307352198682373640962441352))) (.word 179669089755171743614862548066682347193377)) (.cut 3 7 (.cut 0 4 (.cut 1 4 (.cut 4 6 .high (.word 87792850668137424783746988395998352507016)) (.word 88473415401979301710673737606455252484232)) (.word 179669089755171743614862548066682347193377)) (.word 87792850668137424783746988395998352507016))) (.word 175585701332471897747919822646922683875464)))))))
private theorem v11_5 : Verified 11 5 :=
  ⟨w11_5, by decide +kernel⟩

private def w11_6 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 4 .high (.cut 0 3 (.cut 3 6 .high (.cut 0 2 .high (.cut 1 5 (.cut 1 3 .high (.cut 2 7 .high (.cut 3 9 (.cut 1 4 .high (.cut 4 8 .high (.word 1499500679904228653017418748477887475876130312945956))) (.word 2923003280106323747707204289330492227416185897252)))) (.cut 2 8 (.cut 4 7 .high (.cut 2 7 (.cut 3 8 (.cut 1 6 .high (.word 751211841631640243004337591054497366156407245635876)) (.word 751211841590806358902202716544886918011514204979492)) (.word 751211841590806358897132114127150569814491874197796))) (.word 751211841590806358897132114127150569814491874197796))))) (.cut 2 6 (.cut 4 5 .high (.cut 1 5 (.cut 4 7 (.cut 0 4 .high (.cut 3 5 .high (.cut 5 6 .high (.cut 3 6 .high (.cut 2 5 .high (.word 188533711304159891929482807636188999677038838153282)))))) (.cut 0 4 (.cut 3 5 .high (.cut 3 8 (.cut 1 4 .high (.word 375605921143852323175607043658630172165627902427272)) (.cut 1 4 (.cut 2 5 .high (.word 751211841593528617847711429035825432061053679698056)) (.word 1499500679912395429838733078802640414628030615388296)))) (.cut 3 5 .high (.word 1502423683219724342881803432560977293198285456015426)))) (.cut 4 7 (.cut 0 4 .high (.cut 5 6 .high (.word 188533711304159891888917988447479976853313259831362))) (.word 751211841609862171460233387950718788589899292344456)))) (.cut 1 7 (.cut 0 4 (.cut 3 8 (.cut 1 4 (.cut 4 7 .high (.word 375605920968947186576977022829077809488049037377672)) (.word 93536104794622304676652576571375765150713497256072)) (.word 751211841593528617847711429035825432061053679698056)) (.word 188533711304159891929482807636188999677038838153282)) (.word 751211841937894373152686395057337093755137335230600))))))))
private theorem v11_6 : Verified 11 6 :=
  ⟨w11_6, by decide +kernel⟩

private def w11_7 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 .high (.cut 3 6 (.cut 0 2 .high (.cut 4 5 .high (.cut 0 3 .high (.cut 5 7 .high (.cut 1 5 .high (.cut 0 4 .high (.cut 4 8 .high (.word 25108407128618932720811017195861215425319617181786392494146)))))))) (.cut 0 2 .high (.cut 0 5 (.cut 2 7 (.cut 0 3 .high (.cut 4 8 (.cut 1 5 .high (.cut 5 7 .high (.cut 0 4 .high (.cut 1 6 (.cut 5 9 .high (.word 6434029278774270786251263237062899925753295202837524218118672)) (.word 1613215146181449166059739156707409638388106817479862780952642))))) (.cut 1 5 (.cut 0 4 .high (.cut 2 5 .high (.word 6440306380512580470288399702854831207976696981267468861309456))) (.word 3226430291994599919248031661138386126274197261478452317388936)))) (.cut 0 3 (.cut 3 9 (.cut 1 6 .high (.cut 4 8 .high (.word 3220153191752867911751988627119148668137711130679697043620132))) (.word 6434029278774270786209068223564703556281327994324090764656932)) (.cut 3 9 (.cut 1 6 (.cut 5 8 .high (.word 3220153190627511651354281394361668579677044417693965034193032)) (.word 1613215146745588798243692254917056663995642442982394205044872)) (.word 12554203476619368087884226280982512598730092452300787286152)))) (.cut 2 8 (.cut 4 7 (.cut 1 6 (.cut 5 8 .high (.word 25108407315691142563225707416650127736606775810717781065760)) (.word 809746124241949241141775489903307365380122113143875032842272)) (.word 803469022152879164318085766077005864954181616557475487547457)) (.word 25108406953238736175768452531541410794343862510046800773152)))))))))))
private theorem v11_7 : Verified 11 7 :=
  ⟨w11_7, by decide +kernel⟩

private def w11_8 : Tree := (.cut 3 1 .high (.cut 2 2 .high (.cut 0 1 .high (.cut 3 4 .high (.cut 1 3 .high (.cut 2 6 .high (.cut 0 2 .high (.cut 0 4 (.cut 4 8 .high (.cut 1 5 .high (.cut 0 3 .high (.word 13830452646688584595176759209973026381392763468263228221429759413846152)))) (.cut 3 8 (.cut 5 7 .high (.cut 0 5 (.cut 5 9 .high (.word 13803492693593681779838324264367676046392885593569575497946247169310852)) (.cut 1 7 (.cut 5 9 (.cut 6 8 .high (.cut 3 7 .high (.word 13857412588522366900220259713448942717449551556250224173253233454612512))) (.word 53919894137770302092973587277317155990966618143668336622310648709152)) (.word 6928706296684144720720600473154531305503509820810992588186658243870752)))) (.cut 1 7 (.cut 0 5 (.cut 4 9 .high (.word 27633945333841959993010309832283005666748914340900991050370393795723792)) (.word 13857412586940537261412084490925636690274114910440138153022757026136096)) (.word 27660905280521664836281596215447020487951922762288427301030438715261456)))))))))))
private theorem v11_8 : Verified 11 8 :=
  ⟨w11_8, by decide +kernel⟩

private def w11_9 : Tree := (.cut 4 1 .high (.cut 1 1 .high (.cut 4 2 .high (.cut 2 3 .high (.cut 0 1 .high (.cut 4 5 .high (.cut 0 2 .high (.cut 1 6 .high (.cut 4 8 .high (.cut 0 4 .high (.cut 2 9 (.cut 0 7 (.cut 5 9 .high (.word 59285549696407638403671462316851777222945826930204708156848274583526173908664452)) (.word 59401341806404113532813580145738492944250745871596807571341950072321506168275072)) (.word 118686891468303020202519669320447678315940652960418923809252620628141203431358992))))))))))))
private theorem v11_9 : Verified 11 9 :=
  ⟨w11_9, by decide +kernel⟩

private def w11_10 : Tree := (.cut 4 1 .high (.cut 2 2 .high (.cut 0 1 .high (.cut 4 4 .high (.cut 1 3 .high (.cut 3 6 .high (.cut 0 2 .high (.cut 1 7 .high (.cut 0 4 .high (.cut 4 9 .high (.cut 0 8 (.cut 0 5 .high (.word 509756317320262892387849276528057322446420836308777650902811998813656405812402410823352352)) (.word 509756317320262892387849276528057322446070075915818234202444382104404726117086483716243712))))))))))))
private theorem v11_10 : Verified 11 10 :=
  ⟨w11_10, by decide +kernel⟩

theorem at11 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 11) : Verified 11 k := by
  change k ≤ 10 at hi
  interval_cases k
  · exact v11_1
  · exact v11_2
  · exact v11_3
  · exact v11_4
  · exact v11_5
  · exact v11_6
  · exact v11_7
  · exact v11_8
  · exact v11_9
  · exact v11_10

private def w12_1 : Tree := (.word 4095)
private theorem v12_1 : Verified 12 1 :=
  ⟨w12_1, by decide +kernel⟩

private def w12_2 : Tree := (.cut 0 1 .high (.word 11725260719445))
private theorem v12_2 : Verified 12 2 :=
  ⟨w12_2, by decide +kernel⟩

private def w12_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 1 4 (.cut 0 2 (.cut 2 3 .high (.cut 2 5 .high (.cut 1 3 (.cut 2 7 .high (.cut 2 9 .high (.cut 2 10 (.exceptional [2,3,10]) (.word 37797378609934269154650)))) (.word 5017514392739102329514)))) (.word 43165381137505462518345)) (.word 20143844529659061471914)) (.word 43165381137505462518345)))))
private theorem v12_3 : Verified 12 3 :=
  ⟨w12_3, by decide +kernel⟩

private def w12_4 : Tree := (.cut 1 1 .high (.cut 0 2 (.cut 2 2 .high (.cut 0 1 .high (.cut 1 3 .high (.cut 2 5 .high (.cut 1 6 (.cut 2 7 (.cut 1 4 .high (.cut 3 6 .high (.cut 3 8 .high (.word 40723275570701097196981573387605)))) (.word 20361637766461082671410252352170)) (.word 20599322272893341611254238677674)))))) (.cut 1 4 (.cut 2 3 .high (.cut 2 5 (.cut 0 3 (.cut 3 4 .high (.cut 1 3 .high (.cut 3 6 .high (.cut 2 4 (.cut 3 8 .high (.word 81288094779922899429130279846500)) (.word 5070602410652798481887618140452))))) (.word 173034306951297157835135870042385)) (.word 5149830573019488866934435350820))) (.word 86358697143056885173255147620644))))
private theorem v12_4 : Verified 12 4 :=
  ⟨w12_4, by decide +kernel⟩

private def w12_5 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 4 (.cut 3 3 .high (.cut 0 2 .high (.cut 1 3 .high (.cut 3 5 .high (.cut 0 3 .high (.cut 3 7 .high (.word 87452568299948835720387425780396653021320))))))) (.cut 0 3 (.cut 1 5 (.cut 0 2 .high (.cut 3 6 .high (.cut 1 3 (.cut 2 7 .high (.cut 3 9 .high (.word 2722258975932326916190929333091171305764))) (.cut 2 7 (.cut 3 8 (.cut 1 4 .high (.cut 2 5 .high (.word 44236707781485463966158533729726087825700))) (.cut 1 4 (.cut 2 5 .high (.word 174905136598630020821601815991198846814500)) (.word 349129708465953465916844022027273239529764))) (.word 174905136598630020821583369247125137262884))))) (.cut 0 2 (.cut 2 7 .high (.cut 2 9 (.cut 3 8 .high (.word 174905136597996195522649846171045566874965)) (.word 1361129472754356259488782523050296871594))) (.word 22118353860160661261566020293021380118820))) (.cut 1 6 (.cut 3 5 (.cut 0 4 (.cut 4 6 .high (.cut 1 4 .high (.cut 4 8 .high (.cut 4 10 .high (.word 174224571947343889272372778639588350492945))))) (.word 179669089755171743614862548075478440215585)) (.cut 3 7 (.cut 0 4 (.cut 1 4 (.cut 4 6 .high (.cut 2 6 (.cut 4 8 .high (.word 349129708625677441545600926616081181704465)) (.word 87792850707434593381672514781836214274184))) (.word 707787323236750648513671609229131909169425)) (.word 179669089755171743614862548075478440215585)) (.word 87792850668137424783746988395998352509064))) (.word 175585701413601536162526504342711689021576)))))))
private theorem v12_5 : Verified 12 5 :=
  ⟨w12_5, by decide +kernel⟩

private def w12_6 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 4 .high (.cut 0 3 (.cut 3 6 .high (.cut 0 2 (.cut 1 5 .high (.cut 2 8 .high (.cut 1 9 .high (.word 1498039178265536620627728357989452414600371555535530)))) (.cut 1 5 (.cut 1 3 .high (.cut 3 8 .high (.cut 2 6 .high (.cut 1 4 (.cut 2 9 .high (.word 748288838335200365603860521350322820992496086025380)) (.word 1499500679904228653022489350877619801861399714466084))))) (.cut 2 8 (.cut 4 7 .high (.cut 4 9 (.cut 2 7 (.cut 1 6 .high (.word 187072209928165846727331700266563861528055109386825)) (.word 377067422781183226092543077883739528162953375253065)) (.word 5846006636435897686972275030693170352316313764425))) (.word 751211841590806358897132114127150569814491874199844))))) (.cut 2 6 (.cut 4 5 .high (.cut 1 5 (.cut 4 7 .high (.cut 0 4 (.cut 3 5 .high (.cut 3 8 (.cut 1 4 .high (.cut 4 9 .high (.word 748288838316144553220448720090548695340274199560465))) (.cut 1 4 (.cut 4 10 .high (.word 2923003285550841598159810109652104776684446681224)) (.cut 4 10 (.cut 2 5 (.cut 5 9 .high (.word 748288838662552002583704799103649022552378580140305)) (.word 751211841937894373156489346895800713822893844201745)) (.word 2923003285550841598159810120056068431834272237704))))) (.cut 3 5 .high (.cut 3 8 (.cut 4 9 (.cut 2 5 (.cut 3 6 .high (.word 187072209583800091441688405865328558877675217749025)) (.word 1502423683219724343044062709386519754518061394166288)) (.word 1499500679923284465724715278060667145456054903505424)) (.word 1499500679912395429823521271601082253429653716861456))))) (.cut 4 7 (.cut 0 4 .high (.cut 5 6 .high (.word 377067422608319783777835976894959953706630814630020))) (.word 1502423683219724342920466775901437577179807174623505)))) (.cut 1 7 (.cut 0 4 (.cut 3 8 (.cut 1 4 (.cut 4 7 .high (.word 751211841937894373153954045658155618976098074755345)) (.cut 4 7 (.cut 1 5 .high (.word 189995213028603080779446739116119478016251927724305)) (.word 377067422781183226093810728482787165937066877913224))) (.word 751211841593528617847711429035825432061053679700104)) (.word 377067422782544355561494482336640664366793950756996)) (.word 751211841937894373152686395057337093755137335232648))))))))
private theorem v12_6 : Verified 12 6 :=
  ⟨w12_6, by decide +kernel⟩

private def w12_7 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 (.cut 4 5 .high (.cut 0 2 .high (.cut 3 6 .high (.cut 0 3 .high (.cut 4 8 .high (.cut 2 5 .high (.cut 3 9 .high (.cut 2 7 .high (.word 6440306380512580470255732595665915332291193738014531845619985))))))))) (.cut 3 6 (.cut 0 2 .high (.cut 4 5 .high (.cut 0 3 .high (.cut 5 7 .high (.cut 1 5 .high (.cut 0 4 .high (.cut 4 8 .high (.word 3226430292000445925797355272888527552238169000885174610690180)))))))) (.cut 0 2 .high (.cut 0 5 (.cut 2 8 (.cut 0 3 (.cut 4 7 .high (.cut 1 5 .high (.cut 4 9 .high (.cut 2 7 .high (.word 6440306380512580470331955845816908379501095130253120860324425))))) (.cut 4 7 .high (.cut 1 5 (.cut 4 9 (.cut 0 4 .high (.cut 2 5 .high (.cut 5 8 .high (.word 6440306383505735823542088879333442444179796889274257718116880)))) (.cut 0 4 (.cut 2 5 .high (.word 6440306380512580470419068131752471577984411762383675260403985)) (.word 6434029281767426139470924176851952616807470396132964016587280))) (.cut 4 9 (.cut 0 4 (.cut 2 7 (.cut 5 8 .high (.cut 1 6 .high (.word 3226430294987755272458164694730345401649046496746924589187345))) (.cut 5 8 .high (.word 3226430292362898332118117183784876246093146773138424773740680))) (.cut 2 7 (.cut 5 8 .high (.word 1606938044270682288990419588886587424063564499659759042953745)) (.word 1613215146745588798245053384384740417850086237231138637611140))) (.word 6440306380512580470288399702854831207985698992383238783107345))))) (.cut 0 3 (.cut 1 6 (.cut 4 10 .high (.word 12554203482465374974767945924156400483704673905995556063524)) (.word 3220153191752867911751988627119148668137711130679697043622180)) (.cut 1 6 (.cut 4 10 (.cut 0 4 (.cut 5 9 .high (.word 6440306380512580470255732595630421115488345089627663923939464)) (.word 6440306383505735823509421772111567652888931530640445077979664)) (.word 25108406988314775798381194807460169303461360508100828727432)) (.word 3226430293491177595793208481315398862529542461665858614724744)))) (.cut 2 8 (.cut 4 7 (.cut 5 8 (.cut 1 6 .high (.cut 6 7 .high (.word 803469022506562560377939700480099699001798689562230721085505))) (.word 1606938044282374302090427941735711786035595742839015441694785)) (.word 803469022152879164318085766077005864991960548420432649257025)) (.word 3238984495471219287259692637213866615838749850075632471377952)))))))))))
private theorem v12_7 : Verified 12 7 :=
  ⟨w12_7, by decide +kernel⟩

private def w12_8 : Tree := (.cut 3 1 .high (.cut 2 2 .high (.cut 0 1 .high (.cut 3 4 .high (.cut 1 3 .high (.cut 2 6 (.cut 0 2 .high (.cut 5 5 .high (.cut 4 7 .high (.cut 0 4 .high (.cut 3 5 .high (.cut 5 9 .high (.cut 1 5 .high (.cut 3 8 .high (.word 27660905280521664836281596215479687595176332854818099899396216336679440))))))))) (.cut 0 2 .high (.cut 0 4 (.cut 4 8 .high (.cut 1 5 .high (.cut 3 9 (.cut 0 3 .high (.cut 1 7 .high (.cut 5 10 .high (.word 107839789882478649193226288145959581550474948683484514332337984505992)))) (.cut 0 3 (.cut 1 8 .high (.cut 4 10 .high (.word 53919893384518093495811502830469167191800383292340047311706735511844))) (.word 27660905280521664836281596215479687595196615264384562933776219491008785))))) (.cut 3 8 (.cut 5 7 .high (.cut 0 5 (.cut 5 9 .high (.cut 1 5 .high (.cut 4 7 .high (.word 55267890667683919986383072070645853328756763636086574503030617446285840)))) (.cut 5 9 (.cut 1 7 (.cut 6 8 .high (.cut 3 7 .high (.cut 0 6 .high (.word 13857412588522366900220259714145841004894759975223702245543342713602080)))) (.cut 6 8 .high (.word 13857412588522366900220259714145841004894759975221912911368467765002305))) (.word 107839788275540604185947174554634311981933236287336673244621297418305)))) (.cut 1 7 (.cut 4 10 (.cut 0 5 (.cut 5 9 .high (.word 27633945346697464347082232036618702405478215161078615000632736478134800)) (.word 6901746347594032809587635026248023204329604833211809307549813461483585)) (.word 53919893359409686577648805972420456159805060545913648213008756769296)) (.word 27660905293377169190353518419782717226681223582466051251292781397672464)))))))))))
private theorem v12_8 : Verified 12 8 :=
  ⟨w12_8, by decide +kernel⟩

private def w12_9 : Tree := (.cut 4 1 .high (.cut 1 1 .high (.cut 4 2 .high (.cut 2 3 .high (.cut 0 1 .high (.cut 4 5 .high (.cut 0 2 .high (.cut 1 6 (.cut 3 7 .high (.cut 1 4 .high (.cut 0 3 .high (.cut 5 9 .high (.cut 2 5 .high (.cut 0 4 .high (.cut 4 10 .high (.cut 2 8 .high (.word 237257990847314804316256357969379171997322619036052250174994770954441741987480080))))))))) (.cut 4 8 .high (.cut 0 4 (.cut 3 9 .high (.cut 0 3 .high (.cut 2 10 .high (.word 231584178582472177616178157008998820757692302151995348946452907962835717326984)))) (.cut 2 9 (.cut 0 7 (.cut 5 10 (.cut 2 7 .high (.cut 6 9 .high (.word 118686891523516990976844179619925725214233079830210479898827778421855698259280400))) (.word 237257990847314804316256357969519476154245048858481216040307699417179728958718480)) (.word 59401341806404113545669084499810415148586442610326108391519574022583848850686080)) (.word 118686891523516990976844179619925725214156856580027795586615713069441397221753360))))))))))))
private theorem v12_9 : Verified 12 9 :=
  ⟨w12_9, by decide +kernel⟩

private def w12_10 : Tree := (.cut 4 1 .high (.cut 2 2 .high (.cut 0 1 .high (.cut 4 4 .high (.cut 1 3 .high (.cut 3 6 .high (.cut 0 2 .high (.cut 2 8 .high (.cut 0 4 .high (.cut 1 9 (.cut 5 10 .high (.cut 0 6 .high (.word 994646473282741641475708854539006828607558281420145709736362059292315905012697747423296))) (.cut 0 6 (.cut 5 10 .high (.word 1019015311403884413954960698630401862710410367982568511466909293593117281580590852097442320)) (.word 509756317557405091145872844755530699743862911199151827261561812698356349504998106197917760))))))))))))
private theorem v12_10 : Verified 12 10 :=
  ⟨w12_10, by decide +kernel⟩

private def w12_11 : Tree := (.cut 5 1 .high (.cut 2 1 .high (.cut 5 2 .high (.cut 1 3 .high (.cut 0 1 .high (.cut 5 5 .high (.cut 3 6 .high (.cut 0 2 .high (.cut 2 8 .high (.cut 0 4 .high (.cut 5 10 .high (.cut 0 6 .high (.word 4376637436602939405300682217582887991675480573137389083902908400137464580183824802902062013880467520)))))))))))))
private theorem v12_11 : Verified 12 11 :=
  ⟨w12_11, by decide +kernel⟩

theorem at12 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 12) : Verified 12 k := by
  change k ≤ 11 at hi
  interval_cases k
  · exact v12_1
  · exact v12_2
  · exact v12_3
  · exact v12_4
  · exact v12_5
  · exact v12_6
  · exact v12_7
  · exact v12_8
  · exact v12_9
  · exact v12_10
  · exact v12_11

private def w13_1 : Tree := (.word 8191)
private theorem v13_1 : Verified 13 1 :=
  ⟨w13_1, by decide +kernel⟩

private def w13_2 : Tree := (.cut 0 1 .high (.word 11725260723541))
private theorem v13_2 : Verified 13 2 :=
  ⟨w13_2, by decide +kernel⟩

private def w13_3 : Tree := (.cut 1 1 .high (.cut 0 1 .high (.cut 1 2 .high (.cut 0 3 (.cut 1 4 (.cut 2 3 .high (.cut 0 2 (.cut 2 5 .high (.cut 1 3 (.cut 2 7 .high (.cut 2 9 .high (.cut 2 11 (.cut 2 10 .high (.exceptional [2,3,11])) (.word 75576310475846368365226)))) (.word 5017514392739102329514))) (.word 43165381137505462522441))) (.word 20143844529659061471914)) (.word 43165381137505462522441)))))
private theorem v13_3 : Verified 13 3 :=
  ⟨w13_3, by decide +kernel⟩

private def w13_4 : Tree := (.cut 1 1 .high (.cut 0 2 (.cut 2 2 .high (.cut 0 1 .high (.cut 1 3 .high (.cut 2 5 .high (.cut 1 6 (.cut 2 7 (.cut 1 4 .high (.cut 3 7 .high (.word 81446551141420641138036856326826))) (.word 20361637842018946397324575771306)) (.word 20599322272893341611254238677674)))))) (.cut 1 4 (.cut 2 3 .high (.cut 2 5 (.cut 0 3 (.cut 3 4 .high (.cut 1 3 .high (.cut 3 6 .high (.cut 2 4 (.cut 3 8 .high (.cut 3 10 .high (.word 162338505072671940727117327631506))) (.word 5070602410652798481887618140452))))) (.word 173034306951297157835135870046481)) (.word 329668384231446215650090455927076))) (.word 86358697218614748899169471039780))))
private theorem v13_4 : Verified 13 4 :=
  ⟨w13_4, by decide +kernel⟩

private def w13_5 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 4 (.cut 3 3 .high (.cut 0 2 .high (.cut 1 3 .high (.cut 3 5 .high (.cut 0 3 .high (.cut 3 7 .high (.word 87452568624467389378814152563552673597576))))))) (.cut 0 3 (.cut 1 5 (.cut 0 2 .high (.cut 3 6 .high (.cut 1 3 (.cut 2 8 .high (.word 174564854555593810716432606722143987697956)) (.cut 2 8 (.cut 3 8 (.cut 1 4 (.cut 2 5 .high (.cut 4 7 .high (.cut 2 7 .high (.word 174905136923148574480010096030281157839140)))) (.cut 2 5 .high (.word 175585701336274849586383442715228948661394))) (.cut 1 4 (.cut 2 5 .high (.word 87112286256912625643533968662243982705811)) (.word 349129708465953465992401885753187562948900))) (.word 174905136598630020821583369247125137262884))))) (.cut 0 2 (.cut 2 7 .high (.cut 2 9 (.cut 3 8 .high (.word 87112285933027897265815381829674143320746)) (.word 1395157704380918302605471174563572890995370))) (.word 1415914928768324607607548412333543974242596))) (.cut 1 6 (.cut 3 5 (.cut 4 6 .high (.cut 0 4 .high (.word 179669089755171743690420411801392763634721))) (.cut 3 7 (.cut 0 4 (.cut 1 4 (.cut 4 6 .high (.cut 2 6 (.cut 4 8 .high (.cut 2 5 (.cut 3 6 .high (.word 87112286258814101515246965964290836662408)) (.word 21778071503539383934549316495992734876194))) (.word 87792850707434593457230378507750537693320))) (.word 707787323205851665140413428217291107992645)) (.word 179669089755171743690420411801392763634721)) (.word 87792850668137424783746988395998352509064))) (.word 175585701413601536238084368068626012440712)))))))
private theorem v13_5 : Verified 13 5 :=
  ⟨w13_5, by decide +kernel⟩

private def w13_6 : Tree := (.cut 2 1 .high (.cut 1 2 .high (.cut 0 1 .high (.cut 2 4 .high (.cut 0 3 (.cut 3 6 .high (.cut 0 2 (.cut 1 5 .high (.cut 2 8 .high (.cut 3 10 .high (.word 1496577676713956874172650427998449916903632473688746)))) (.cut 1 5 (.cut 1 3 .high (.cut 3 8 .high (.cut 2 6 .high (.cut 3 10 (.cut 1 4 .high (.word 1499500681298025227930653297223602193901922308589860)) (.word 5989233709787484676710000279095225740742513928440100))))) (.cut 2 8 (.cut 4 8 (.cut 2 7 .high (.cut 1 6 .high (.word 751211841939255502944888702571388206399096545610020))) (.word 749750341347272030887092375657240109426673226615076)) (.word 751211842984602933805296060473132961855014468323620))))) (.cut 2 6 (.cut 4 5 .high (.cut 4 7 (.cut 1 5 .high (.cut 0 4 .high (.cut 5 6 .high (.word 1508269690433279134802354073623130064264775291896336)))) (.cut 1 5 (.cut 3 8 (.cut 0 4 (.cut 3 5 .high (.cut 1 4 .high (.cut 4 9 .high (.cut 2 5 .high (.word 748288838316144553220448720090548695340274199564561))))) (.cut 3 5 .high (.cut 4 9 (.cut 2 5 (.cut 3 6 .high (.word 187072210977596666349852352211310950918197811872801)) (.word 1502423683197946271561122647726062818007219349488144)) (.word 1499500679923284465724715278136225009181969226924560)))) (.cut 0 4 (.cut 1 4 (.cut 4 10 .high (.word 5989233709792929194560452884915547353287384142710920)) (.cut 4 10 (.cut 2 5 .high (.word 1499500679912395429823521271603443436672222410836104)) (.word 5989233709792929194560452884925951316942533968267400))) (.word 1499500679912395429823521271676640117155568040280592))) (.word 93536105138988060124555147773453338811296133419281)))) (.cut 1 7 (.cut 0 4 (.cut 3 8 (.cut 1 4 (.cut 4 7 .high (.cut 4 9 .high (.word 5992156713143814250649265349799399782819239416562210))) (.cut 4 7 (.cut 1 5 .high (.word 93536106193863397496433270194891809075448690772241)) (.word 377067422781183226418329282141213892720222898489480))) (.word 751211841593528617847711429111383295786968003119240)) (.word 93536106193863397496433270190132549113236309410321)) (.word 751211841937894373477204948715763820538293355808904))))))))
private theorem v13_6 : Verified 13 6 :=
  ⟨w13_6, by decide +kernel⟩

private def w13_7 : Tree := (.cut 3 1 .high (.cut 1 1 .high (.cut 3 2 .high (.cut 0 1 .high (.cut 2 3 .high (.cut 1 4 (.cut 4 5 .high (.cut 0 2 .high (.cut 3 7 .high (.cut 0 3 .high (.cut 2 5 .high (.cut 4 9 .high (.cut 2 8 .high (.word 6434029284763504495993830641298771508462723988982103759913506)))))))) (.cut 3 6 (.cut 0 2 .high (.cut 4 5 .high (.cut 0 3 .high (.cut 5 7 .high (.cut 1 5 .high (.cut 0 4 .high (.cut 4 8 .high (.cut 5 10 .high (.word 25723562913111195446847687716038988421007335231423662178435600))))))))) (.cut 0 2 .high (.cut 2 8 (.cut 0 5 (.cut 0 3 (.cut 4 8 .high (.cut 1 5 .high (.cut 4 10 .high (.cut 2 7 .high (.word 25723562911626309783471936851519237547545704775427814619875620))))) (.cut 4 8 (.cut 2 7 (.cut 1 5 .high (.cut 5 7 .high (.cut 0 4 .high (.cut 5 9 (.cut 1 6 .high (.word 3226430293491177596490106769093999389358617647971914819305736)) (.word 25736117115459535551234619184879054719928510515483906054029840))))) (.cut 0 4 (.cut 1 5 .high (.cut 5 9 .high (.word 25736117115459535551583068328606095706478998069066064078045730))) (.cut 1 5 .high (.word 3226430293491177597187005056226098110073620129276598446719240)))) (.cut 1 5 (.cut 4 10 (.cut 0 4 .high (.cut 2 5 .high (.word 1606938050256992995846247085575921485419984195238565158847521))) (.word 12861781455813154891997305283557434814990066574322654961992226)) (.cut 4 10 (.cut 0 4 (.cut 2 7 (.cut 5 9 .high (.cut 1 6 (.cut 3 8 .high (.word 3213876088892124970246079849938355916632098503474191278277701)) (.word 25736117115272463341392204494695027675006760324485982279696930))) (.word 12880612767011471647084177758666884888359556885062567040385570)) (.word 6452860589975510544916329389302234478306752954359368323695120)) (.word 25723562911620463776835500953914662561575594441476210767693960))))) (.cut 4 7 (.cut 5 8 (.cut 1 6 .high (.cut 6 8 .high (.word 1606938045013125120755879400960199398003597379124461442171010))) (.word 3220153196251369951807679212016302029369325592687455173083266)) (.cut 4 9 (.cut 1 6 (.cut 5 8 (.cut 2 7 .high (.word 1613215146748511801519715190545666341173945530053606523273346)) (.word 3220153191761636922972492878475705183024390950334822346653826)) (.word 1613215146748511801519715190383407064419699734568925476683906)) (.word 25736117115272463341392204494618334813664470672849816076159008)))) (.cut 0 5 (.cut 0 3 (.cut 3 10 (.cut 1 6 .high (.word 3220153191752867913145785202027312614483693522720219637745956)) (.word 25723562911626309783319490351214716151927806715385985630210340)) (.cut 3 10 (.cut 1 6 (.cut 0 4 (.cut 5 9 .high (.word 6440306386498891176763110948592714190294240338138363619969160)) (.word 6440306383505735823509421772111567652888931530640445077979664)) (.word 3226430293491177595793208481315398862529542461665858614724744)) (.word 25108406988314775471710122639418280392315501463405538052232))) (.word 3238984501457529993767070990176159690644645098586332167407648)))))))))))
private theorem v13_7 : Verified 13 7 :=
  ⟨w13_7, by decide +kernel⟩

private def w13_8 : Tree := (.cut 3 1 .high (.cut 2 2 .high (.cut 0 1 .high (.cut 3 4 .high (.cut 1 3 .high (.cut 2 6 (.cut 0 2 .high (.cut 5 5 .high (.cut 4 7 .high (.cut 0 4 .high (.cut 5 9 .high (.cut 3 5 .high (.cut 1 5 .high (.cut 3 8 .high (.word 27633945359565522904630773609042283370478357289089151252564444098593296))))))))) (.cut 0 2 .high (.cut 0 4 (.cut 4 8 .high (.cut 1 7 (.cut 0 3 .high (.cut 3 10 (.cut 1 4 .high (.cut 5 9 .high (.cut 1 5 .high (.cut 2 8 .high (.cut 5 11 .high (.word 53919893359409687279169591548249231036197206681276750616201055438984)))))) (.cut 1 4 .high (.word 110481861442008430285533742602143490837653256308945007678790747602028680)))) (.cut 3 10 (.cut 0 3 .high (.cut 5 9 .high (.word 27633945346710018550558851404771920846503380448514309876637099339285026))) (.word 110481861442033538692451905299088651834586588263932580471754923494607140)))) (.cut 3 8 (.cut 5 7 .high (.cut 5 9 (.cut 0 5 .high (.cut 1 7 (.cut 6 8 .high (.cut 3 7 .high (.cut 0 6 .high (.word 6901746346890997418205790121200544756284655666866563688287932432515201)))) (.cut 6 8 .high (.word 13830452641855216260425592699058821374545641384457799065670245297422466)))) (.cut 0 5 (.cut 1 5 .high (.cut 4 7 .high (.cut 4 10 (.cut 1 7 (.cut 6 11 .high (.word 53919893359409686905025172429649709147891858724072357549436720644624)) (.word 27660905306232673544787893030865209399755270582803988384250740365853200)) (.word 110481861442008430285674046759327257517801443878185884963385131266998800)))) (.word 27633945333879622604165072749321572855635891842232111509697903361785986)))) (.cut 1 9 (.cut 0 6 (.cut 4 10 (.cut 1 5 .high (.cut 6 9 (.cut 1 7 .high (.word 27660905293377169196339829126290095579643516657271946499803481093702160)) (.word 27633945346710018556545162111203075948969879512849405927322386073387536))) (.word 110481861442008430285533742602404827695377548615272098530813396337558032)) (.word 13857412593368289441441200946309062611024766750098967364288563078234176)) (.word 55267890693394928694164464073226515775199748484123663261008527703933456)))))))))))
private theorem v13_8 : Verified 13 8 :=
  ⟨w13_8, by decide +kernel⟩

private def w13_9 : Tree := (.cut 4 1 .high (.cut 1 1 .high (.cut 4 2 .high (.cut 2 3 .high (.cut 0 1 .high (.cut 4 5 .high (.cut 0 2 .high (.cut 1 6 (.cut 3 7 .high (.cut 1 4 .high (.cut 0 3 .high (.cut 5 9 .high (.cut 2 5 .high (.cut 4 10 .high (.cut 0 4 .high (.cut 2 8 (.cut 0 5 .high (.cut 5 11 .high (.word 474400189605338372543729735267218775332952799666876433104919096402055437196724256))) (.word 237257990957742745864905378568335265793755026275269993729720955837042129568268816))))))))) (.cut 4 8 .high (.cut 0 4 (.cut 3 10 .high (.cut 0 3 .high (.cut 1 8 (.cut 5 11 .high (.word 231584178582472177616178157336375187606926841801945817386086238320986219874440)) (.word 474515981694629608632562932752594669387838661778588070720400935370415505351379080)))) (.cut 2 9 (.cut 5 10 (.cut 0 7 (.cut 2 7 .high (.cut 7 9 .high (.cut 0 5 .high (.cut 7 11 (.cut 1 8 .high (.word 118686891482052593015621999975786088921158295177787120440711506647287870926094466)) (.word 59285549717112877456911212241198703916984843949233555369375658341700847917858946))))) (.cut 7 9 .high (.word 118802683571289909211045570960794776829011565162470587341317854298874224222142496))) (.word 237373782936606040408202997917003437387267760378378392202600766115130431925911816)) (.word 118686891523516991002555188328069569622828250057486397226970960969966082586575376))))))))))))
private theorem v13_9 : Verified 13 9 :=
  ⟨w13_9, by decide +kernel⟩

private def w13_10 : Tree := (.cut 4 1 .high (.cut 2 2 .high (.cut 0 1 .high (.cut 4 4 .high (.cut 1 3 .high (.cut 3 6 .high (.cut 0 2 .high (.cut 2 8 (.cut 0 4 .high (.cut 6 8 .high (.cut 1 5 .high (.cut 5 10 .high (.cut 0 6 .high (.cut 3 7 .high (.cut 4 11 .high (.word 994646473282741641475708852932068783600279167907765949131218793623809322760148862632000)))))))) (.cut 0 4 .high (.cut 4 10 (.cut 0 6 .high (.cut 6 9 .high (.cut 7 11 .high (.word 994646473282741668867014668364056861497515299557582285737903539956741622116480331022400)))) (.cut 0 6 (.cut 1 5 .high (.cut 3 11 (.cut 1 7 .high (.word 1019015311878168811471007835085348617304546228925667673070500559500439021715317545152545296)) (.word 2037533299571127457089183542835090943234741523243731637090804449959408838673042030731461136))) (.word 1019512634640525784775698553056114644892841672617555301805631603530916542184471866801913920))))))))))))
private theorem v13_10 : Verified 13 10 :=
  ⟨w13_10, by decide +kernel⟩

private def w13_11 : Tree := (.cut 5 1 .high (.cut 2 1 .high (.cut 5 2 .high (.cut 1 3 .high (.cut 0 1 .high (.cut 5 5 .high (.cut 3 7 .high (.cut 0 2 .high (.cut 0 5 .high (.cut 5 9 .high (.cut 2 10 (.cut 1 7 .high (.cut 6 11 .high (.cut 3 8 .high (.word 8751138886168963254045686671818130722385033311011583648467220114847942758358068602490940349843769376)))) (.cut 0 7 (.cut 5 11 .high (.cut 1 7 .high (.word 8751138886168963254045686671818130722378705992461659121523831062370075487446433103860633078067103776))) (.word 4376637438639975381635168303851333680081745291726655874285831511292927420487415636120314165485109376)))))))))))))
private theorem v13_11 : Verified 13 11 :=
  ⟨w13_11, by decide +kernel⟩

private def w13_12 : Tree := (.cut 5 1 .high (.cut 3 2 .high (.cut 1 1 .high (.cut 5 4 .high (.cut 0 1 .high (.cut 1 3 .high (.cut 4 6 .high (.cut 0 4 .high (.cut 3 8 .high (.cut 1 6 .high (.cut 5 10 .high (.cut 1 9 .high (.cut 0 6 .high (.cut 4 11 .high (.word 37585855318849563906351963945321956312469397564421847593590534156981960529528846090605670565872664599353884736)))))))))))))))
private theorem v13_12 : Verified 13 12 :=
  ⟨w13_12, by decide +kernel⟩

theorem at13 (k : ℕ) (lo : 0 < k) (hi : k ≤ cap 13) : Verified 13 k := by
  change k ≤ 12 at hi
  interval_cases k
  · exact v13_1
  · exact v13_2
  · exact v13_3
  · exact v13_4
  · exact v13_5
  · exact v13_6
  · exact v13_7
  · exact v13_8
  · exact v13_9
  · exact v13_10
  · exact v13_11
  · exact v13_12


end Packing.FiniteCheck
