import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_10009.SharedMask
abbrev Pattern := Nat × Nat
def Fits (s : Nat) (p : Pattern) : Prop := (s &&& p.1) = p.2
def agree (p q : Pattern) : Bool := (p.2 &&& q.1) == (q.2 &&& p.1)
theorem fitPair {s : Nat} {p q : Pattern} (hp : Fits s p) (hq : Fits s q) :
    agree p q = true := by
  unfold agree
  apply beq_iff_eq.mpr
  unfold Fits at hp hq
  rw [← hp, ← hq]
  rw [Nat.and_assoc, Nat.and_assoc, Nat.and_comm p.1 q.1]
def explore (old : List Pattern) : List (List Pattern) → Bool
  | [] => true
  | menu :: rest => menu.any fun p =>
      old.all (agree p) && explore (p :: old) rest
theorem exploreOfFits (s : Nat) (menus : List (List Pattern)) (old : List Pattern)
    (ho : ∀ p ∈ old, Fits s p) (hm : ∀ a ∈ menus, ∃ p ∈ a, Fits s p) :
    explore old menus = true := by
  induction menus generalizing old with
  | nil => rfl
  | cons menu rest ih =>
    obtain ⟨p,mem,fit⟩ := hm _ (List.mem_cons_self ..)
    apply List.any_eq_true.mpr
    refine ⟨p,mem,?_⟩
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro q hq
      exact fitPair fit (ho _ hq)
    · apply ih
      · intro q hq
        rcases List.mem_cons.mp hq with eq | tail
        · simpa [eq] using fit
        · exact ho q tail
      · exact fun a ha => hm a (List.mem_cons_of_mem _ ha)
def rowMenus : List (List Pattern) := [
  [(34243968, 33024), (34243968, 131072), (34243968, 131456), (34243968, 132224), (34243968, 163968), (34243968, 165120), (34243968, 524288), (34243968, 557056), (34243968, 688128), (34243968, 33555712), (34243968, 33685632), (34243968, 33686528), (34243968, 34078720), (34243968, 34209792)],
  [(571868176, 1024), (571868176, 263168), (571868176, 394240), (571868176, 1048592), (571868176, 1180672), (571868176, 33555472), (571868176, 33685504), (571868176, 33686528), (571868176, 33817616), (571868176, 34865152), (571868176, 536871936), (571868176, 537003008), (571868176, 537133072), (571868176, 537920512), (571868176, 537920528)],
  [(93324305, 1), (93324305, 17), (93324305, 1040), (93324305, 1048576), (93324305, 1048593), (93324305, 9437200), (93324305, 9438208), (93324305, 16777217), (93324305, 17825793), (93324305, 26214400), (93324305, 68158480), (93324305, 76546048), (93324305, 83887104), (93324305, 84934656)],
  [(210075652, 294912), (210075652, 327680), (210075652, 8454144), (210075652, 67108864), (210075652, 67141632), (210075652, 67141636), (210075652, 67371012), (210075652, 67436544), (210075652, 75497476), (210075652, 75759616), (210075652, 134250496), (210075652, 142606336), (210075652, 201392132), (210075652, 201424896), (210075652, 209715204)],
  [(285933577, 1), (285933577, 589824), (285933577, 589833), (285933577, 655361), (285933577, 655369), (285933577, 16777216), (285933577, 16777225), (285933577, 16842761), (285933577, 17432577), (285933577, 268435457), (285933577, 268435465), (285933577, 268500992), (285933577, 268500993), (285933577, 268566528), (285933577, 268566529)],
  [(754983048, 8200), (754983048, 8320), (754983048, 16777216), (754983048, 16777224), (754983048, 16777344), (754983048, 16785536), (754983048, 67108872), (754983048, 83894272), (754983048, 150994952), (754983048, 150995072), (754983048, 218103808), (754983048, 536871040), (754983048, 553648136), (754983048, 620765184), (754983048, 687865856), (754983048, 738197504)]
]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem rowReject : explore [] rowMenus = false := by decide +kernel
theorem rowImpossible (s : Nat) (h : ∀ a ∈ rowMenus, ∃ p ∈ a, Fits s p) : False := by
  have e := exploreOfFits s rowMenus [] (by simp) h
  rw [rowReject] at e
  contradiction
def colMenus : List (List Pattern) := [
  [(1150288080, 144), (1150288080, 1048704), (1150288080, 8388608), (1150288080, 8388688), (1150288080, 9437312), (1150288080, 67108928), (1150288080, 75497472), (1150288080, 75497600), (1150288080, 1073741840), (1150288080, 1082130432), (1150288080, 1082130496), (1150288080, 1083179024)],
  [(546309764, 128), (546309764, 640), (546309764, 1028), (546309764, 1048576), (546309764, 1049092), (546309764, 1049600), (546309764, 1049604), (546309764, 1050240), (546309764, 8388736), (546309764, 9437312), (546309764, 9437696), (546309764, 537919488), (546309764, 537919492), (546309764, 546308096)],
  [(1749291072, 64), (1749291072, 266240), (1749291072, 4194368), (1749291072, 4460608), (1749291072, 134217792), (1749291072, 536875072), (1749291072, 537133120), (1749291072, 671088640), (1749291072, 1073745920), (1749291072, 1077936128), (1749291072, 1077936192), (1749291072, 1207959616), (1749291072, 1212153920)],
  [(646201600, 262400), (646201600, 33570816), (646201600, 33816576), (646201600, 75497472), (646201600, 536870912), (646201600, 536871168), (646201600, 536887552), (646201600, 537133312), (646201600, 545259520), (646201600, 545521664), (646201600, 570441984), (646201600, 603996160), (646201600, 637534208)],
  [(33561109, 4), (33561109, 17), (33561109, 20), (33561109, 512), (33561109, 517), (33561109, 532), (33561109, 2049), (33561109, 2052), (33561109, 2564), (33561109, 4100), (33561109, 4101), (33561109, 4116), (33561109, 33554436), (33561109, 33554437), (33561109, 33556480), (33561109, 33558532)]
]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem colReject : explore [] colMenus = false := by decide +kernel
theorem colImpossible (s : Nat) (h : ∀ a ∈ colMenus, ∃ p ∈ a, Fits s p) : False := by
  have e := exploreOfFits s colMenus [] (by simp) h
  rw [colReject] at e
  contradiction
end PEqualNP.Outside.L_meta_10009.SharedMask

namespace PEqualNP.Outside.L_meta_10009.FreeException
open PEqualNP.Outside.L_meta_10009.SharedMask
abbrev H := Fin 24
def menus (h : H) : List Pattern := ([
 [(27332674,2), (27332674,4162), (27332674,65602), (27332674,2097152), (27332674,2101250), (27332674,2162688), (27332674,2162690), (27332674,8388610), (27332674,8388674), (27332674,10489856), (27332674,16777218), (27332674,16781376), (27332674,16842754), (27332674,25165826)],
 [(874645506,2), (874645506,131074), (874645506,133122), (874645506,2228224), (874645506,67110914), (874645506,69208064), (874645506,268566528), (874645506,268566530), (874645506,270532608), (874645506,270532610), (874645506,335544322), (874645506,536870914), (874645506,536872962), (874645506,538968066), (874645506,603979778)],
 [(33561109,4), (33561109,17), (33561109,20), (33561109,512), (33561109,517), (33561109,532), (33561109,2049), (33561109,2052), (33561109,2564), (33561109,4100), (33561109,4101), (33561109,4116), (33561109,33554436), (33561109,33554437), (33561109,33556480), (33561109,33558532)],
 [(1351098373,4), (1351098373,8193), (1351098373,8196), (1351098373,524288), (1351098373,532484), (1351098373,8388612), (1351098373,8912900), (1351098373,268443653), (1351098373,268959744), (1351098373,276824069), (1351098373,1073741825), (1351098373,1074266117), (1351098373,1082130436), (1351098373,1342177284), (1351098373,1342185476)],
 [(285474876,8), (285474876,12), (285474876,28), (285474876,32), (285474876,56), (285474876,262160), (285474876,262188), (285474876,16777240), (285474876,16777256), (285474876,17039360), (285474876,268435468), (285474876,268435488), (285474876,268697608), (285474876,285212680)],
 [(1749291072,64), (1749291072,266240), (1749291072,4194368), (1749291072,4460608), (1749291072,134217792), (1749291072,536875072), (1749291072,537133120), (1749291072,671088640), (1749291072,1073745920), (1749291072,1077936128), (1749291072,1077936192), (1749291072,1207959616), (1749291072,1212153920)],
 [(854402,256), (854402,258), (854402,2306), (854402,2432), (854402,65538), (854402,65920), (854402,262144), (854402,262530), (854402,264192), (854402,327936), (854402,524416), (854402,524672), (854402,526592), (854402,589824), (854402,590080)],
 [(71369741,5), (71369741,1024), (71369741,1029), (71369741,1032), (71369741,66564), (71369741,66568), (71369741,4195328), (71369741,4195329), (71369741,4195336), (71369741,4259840), (71369741,4260865), (71369741,67108868), (71369741,67109888), (71369741,67109896), (71369741,67174401)],
 [(136323489,129), (136323489,289), (136323489,416), (136323489,8192), (136323489,8352), (136323489,8448), (136323489,8449), (136323489,2097152), (136323489,2105376), (136323489,2105473), (136323489,2105600), (136323489,134217760), (136323489,134225920), (136323489,134225921), (136323489,134226048), (136323489,136323072)],
 [(1073963552,32), (1073963552,8192), (1073963552,16384), (1073963552,16416), (1073963552,24608), (1073963552,73728), (1073963552,74240), (1073963552,82432), (1073963552,139296), (1073963552,139776), (1073963552,204800), (1073963552,1073750016), (1073963552,1073750528), (1073963552,1073831936), (1073963552,1073872928), (1073963552,1073881088)],
 [(136331681,129), (136331681,257), (136331681,416), (136331681,16384), (136331681,16544), (136331681,16640), (136331681,16673), (136331681,2097152), (136331681,2097184), (136331681,2113665), (136331681,2113792), (136331681,134234112), (136331681,134234113), (136331681,134234144), (136331681,134234240), (136331681,136331264)],
 [(27349056,16384), (27349056,20544), (27349056,65600), (27349056,2097152), (27349056,2101248), (27349056,2179072), (27349056,8404992), (27349056,8405056), (27349056,10506240), (27349056,16777216), (27349056,16797760), (27349056,16842752), (27349056,16859136), (27349056,25182208)],
 [(1073988128,32768), (1073988128,32800), (1073988128,49152), (1073988128,49184), (1073988128,65536), (1073988128,98816), (1073988128,115200), (1073988128,131104), (1073988128,164352), (1073988128,229376), (1073988128,1073741824), (1073988128,1073775104), (1073988128,1073823744), (1073988128,1073872928), (1073988128,1073905664)],
 [(33823249,2049), (33823249,4097), (33823249,4112), (33823249,262144), (33823249,262160), (33823249,262161), (33823249,262656), (33823249,262657), (33823249,262672), (33823249,264192), (33823249,264704), (33823249,266240), (33823249,33554432), (33823249,33816577), (33823249,33818624), (33823249,33820672)],
 [(71630861,5), (71630861,8), (71630861,65544), (71630861,262144), (71630861,262149), (71630861,327684), (71630861,4194305), (71630861,4456448), (71630861,4456456), (71630861,4521984), (71630861,4521985), (71630861,67371008), (71630861,67371012), (71630861,67371016), (71630861,67436545)],
 [(137363873,416), (137363873,1048576), (137363873,1048705), (137363873,1048736), (137363873,1048832), (137363873,1048833), (137363873,1048865), (137363873,2097281), (137363873,3145728), (137363873,3145760), (137363873,3145984), (137363873,134217729), (137363873,134217856), (137363873,135266304), (137363873,135266336), (137363873,137363456)],
 [(546309764,128), (546309764,640), (546309764,1028), (546309764,1048576), (546309764,1049092), (546309764,1049600), (546309764,1049604), (546309764,1050240), (546309764,8388736), (546309764,9437312), (546309764,9437696), (546309764,537919488), (546309764,537919492), (546309764,546308096)],
 [(269537416,128), (269537416,16512), (269537416,32768), (269537416,1048576), (269537416,1052680), (269537416,1064968), (269537416,1069056), (269537416,1081352), (269537416,1081472), (269537416,1097728), (269537416,268439680), (269537416,269484032), (269537416,269488128), (269537416,269500544), (269537416,269516808)],
 [(1113620486,2097154), (1113620486,4194304), (1113620486,4194308), (1113620486,4227072), (1113620486,6291458), (1113620486,6291460), (1113620486,37748740), (1113620486,37781504), (1113620486,39845888), (1113620486,1073741824), (1113620486,1073774592), (1113620486,1077936130), (1113620486,1077968900), (1113620486,1107329024)],
 [(1150288080,144), (1150288080,1048704), (1150288080,8388608), (1150288080,8388688), (1150288080,9437312), (1150288080,67108928), (1150288080,75497472), (1150288080,75497600), (1150288080,1073741840), (1150288080,1082130432), (1150288080,1082130496), (1150288080,1083179024)],
 [(1090732576,16416), (1090732576,65536), (1090732576,82432), (1090732576,16777216), (1090732576,16777248), (1090732576,16793600), (1090732576,16793632), (1090732576,16843264), (1090732576,16908320), (1090732576,16908800), (1090732576,16973824), (1090732576,1073742336), (1090732576,1073872896), (1090732576,1090519040), (1090732576,1090600960), (1090732576,1090650144)],
 [(201353284,2052), (201353284,18432), (201353284,24576), (201353284,67108864), (201353284,67108928), (201353284,67119108), (201353284,67125312), (201353284,67133440), (201353284,134217792), (201353284,201326596), (201353284,201328640), (201353284,201334784)],
 [(646201600,262400), (646201600,33570816), (646201600,33816576), (646201600,75497472), (646201600,536870912), (646201600,536871168), (646201600,536887552), (646201600,537133312), (646201600,545259520), (646201600,545521664), (646201600,570441984), (646201600,603996160), (646201600,637534208)],
 [(1292403200,557056), (1292403200,16777216), (1292403200,16777728), (1292403200,134250496), (1292403200,1073741824), (1292403200,1074298880), (1292403200,1090551808), (1292403200,1091043328), (1292403200,1140850688), (1292403200,1141374976), (1292403200,1157628416), (1292403200,1207960064), (1292403200,1208484352), (1292403200,1275068416)]] : List (List Pattern)).getD h.val []
def clash (i j : H) : Bool := (([1835104, 6553664, 2441360, 11355024, 1204364, 15493121, 4252931, 2424860, 2097224, 10488840, 7475776, 8000032, 8784896, 4194416, 6553724, 524352, 4718732, 531472, 8409263, 14911529, 8391697, 13127598, 2714722, 3936808] : List Nat).getD i.val 0).testBit j.val
def core0 : List H := [19, 5, 22, 21, 18, 12]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test0 : explore [] (core0.map menus)=false := by decide +kernel
def core1 : List H := [21, 5, 14, 9, 23, 18, 0]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test1 : explore [] (core1.map menus)=false := by decide +kernel
def core2 : List H := [19, 15, 5, 11, 20, 18]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test2 : explore [] (core2.map menus)=false := by decide +kernel
def core3 : List H := [19, 5, 13, 18, 23, 11, 20]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test3 : explore [] (core3.map menus)=false := by decide +kernel
def core4 : List H := [19, 16, 21, 10, 20, 11, 6, 14, 18]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test4 : explore [] (core4.map menus)=false := by decide +kernel
def core5 : List H := [19, 21, 22, 13, 11, 23, 18, 0]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test5 : explore [] (core5.map menus)=false := by decide +kernel
def core6 : List H := [21, 22, 5, 14, 11, 10]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test6 : explore [] (core6.map menus)=false := by decide +kernel
def core7 : List H := [19, 21, 22, 13, 10, 11, 14, 18]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test7 : explore [] (core7.map menus)=false := by decide +kernel
def core8 : List H := [19, 21, 3, 10, 6, 11, 13]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test8 : explore [] (core8.map menus)=false := by decide +kernel
def core9 : List H := [21, 2, 5, 14, 12, 23]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test9 : explore [] (core9.map menus)=false := by decide +kernel
def core10 : List H := [11, 20, 23, 18, 1, 3, 14]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test10 : explore [] (core10.map menus)=false := by decide +kernel
def core11 : List H := [21, 22, 5, 3, 18, 12]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test11 : explore [] (core11.map menus)=false := by decide +kernel
def core12 : List H := [21, 2, 5, 22, 3, 10]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test12 : explore [] (core12.map menus)=false := by decide +kernel
def core13 : List H := [21, 2, 5, 22, 3, 18]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test13 : explore [] (core13.map menus)=false := by decide +kernel
def core14 : List H := [19, 22, 10, 8, 9, 3, 14, 2]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test14 : explore [] (core14.map menus)=false := by decide +kernel
def core15 : List H := [19, 21, 3, 6, 14, 18, 13]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test15 : explore [] (core15.map menus)=false := by decide +kernel
def core16 : List H := [19, 17, 11, 4, 20, 23, 18]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem test16 : explore [] (core16.map menus)=false := by decide +kernel
theorem forced {s : Nat} {skip : H→Prop} (cs : List H)
    (bad : explore [] (cs.map menus)=false)
    (supply : ∀ h, skip h ∨ ∃ p ∈ menus h, Fits s p) : ∃ h ∈ cs,skip h := by
  classical
  by_contra no
  have ok := exploreOfFits s (cs.map menus) [] (by simp) (by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact (supply v).resolve_left (fun yes => no ⟨v,hv,yes⟩))
  rw [bad] at ok
  contradiction
theorem excluded (s : Nat) (skip : H → Prop)
    (indep : ∀ i j,clash i j=true → skip i → skip j → False)
    (supply : ∀ h, skip h ∨ ∃ p ∈ menus h, Fits s p) : False := by
  obtain ⟨z0,mem0,s0⟩ := forced core1 test1 supply
  change z0 ∈ ([21, 5, 14, 9, 23, 18, 0] : List H) at mem0
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem0
  rcases mem0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·
    obtain ⟨z1,mem1,s1⟩ := forced core14 test14 supply
    change z1 ∈ ([19, 22, 10, 8, 9, 3, 14, 2] : List H) at mem1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem1
    rcases mem1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact indep 21 19 (by decide +kernel) s0 s1
    · exact indep 21 22 (by decide +kernel) s0 s1
    · exact indep 21 10 (by decide +kernel) s0 s1
    · exact indep 21 8 (by decide +kernel) s0 s1
    · exact indep 21 9 (by decide +kernel) s0 s1
    · exact indep 21 3 (by decide +kernel) s0 s1
    · exact indep 21 14 (by decide +kernel) s0 s1
    · exact indep 21 2 (by decide +kernel) s0 s1
  ·
    obtain ⟨z1,mem1,s1⟩ := forced core5 test5 supply
    change z1 ∈ ([19, 21, 22, 13, 11, 23, 18, 0] : List H) at mem1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem1
    rcases mem1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact indep 5 19 (by decide +kernel) s0 s1
    · exact indep 5 21 (by decide +kernel) s0 s1
    · exact indep 5 22 (by decide +kernel) s0 s1
    · exact indep 5 13 (by decide +kernel) s0 s1
    · exact indep 5 11 (by decide +kernel) s0 s1
    · exact indep 5 23 (by decide +kernel) s0 s1
    · exact indep 5 18 (by decide +kernel) s0 s1
    · exact indep 5 0 (by decide +kernel) s0 s1
  ·
    obtain ⟨z1,mem1,s1⟩ := forced core13 test13 supply
    change z1 ∈ ([21, 2, 5, 22, 3, 18] : List H) at mem1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem1
    rcases mem1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact indep 14 21 (by decide +kernel) s0 s1
    · exact indep 14 2 (by decide +kernel) s0 s1
    · exact indep 14 5 (by decide +kernel) s0 s1
    · exact indep 14 22 (by decide +kernel) s0 s1
    · exact indep 14 3 (by decide +kernel) s0 s1
    · exact indep 14 18 (by decide +kernel) s0 s1
  ·
    obtain ⟨z1,mem1,s1⟩ := forced core6 test6 supply
    change z1 ∈ ([21, 22, 5, 14, 11, 10] : List H) at mem1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem1
    rcases mem1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact indep 9 21 (by decide +kernel) s0 s1
    ·
      obtain ⟨z2,mem2,s2⟩ := forced core8 test8 supply
      change z2 ∈ ([19, 21, 3, 10, 6, 11, 13] : List H) at mem2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem2
      rcases mem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact indep 22 19 (by decide +kernel) s1 s2
      · exact indep 9 21 (by decide +kernel) s0 s2
      · exact indep 9 3 (by decide +kernel) s0 s2
      · exact indep 9 10 (by decide +kernel) s0 s2
      · exact indep 22 6 (by decide +kernel) s1 s2
      · exact indep 9 11 (by decide +kernel) s0 s2
      · exact indep 22 13 (by decide +kernel) s1 s2
    ·
      obtain ⟨z2,mem2,s2⟩ := forced core7 test7 supply
      change z2 ∈ ([19, 21, 22, 13, 10, 11, 14, 18] : List H) at mem2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem2
      rcases mem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact indep 5 19 (by decide +kernel) s1 s2
      · exact indep 9 21 (by decide +kernel) s0 s2
      · exact indep 5 22 (by decide +kernel) s1 s2
      · exact indep 5 13 (by decide +kernel) s1 s2
      · exact indep 9 10 (by decide +kernel) s0 s2
      · exact indep 9 11 (by decide +kernel) s0 s2
      · exact indep 5 14 (by decide +kernel) s1 s2
      · exact indep 5 18 (by decide +kernel) s1 s2
    ·
      obtain ⟨z2,mem2,s2⟩ := forced core12 test12 supply
      change z2 ∈ ([21, 2, 5, 22, 3, 10] : List H) at mem2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem2
      rcases mem2 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact indep 9 21 (by decide +kernel) s0 s2
      · exact indep 14 2 (by decide +kernel) s1 s2
      · exact indep 14 5 (by decide +kernel) s1 s2
      · exact indep 14 22 (by decide +kernel) s1 s2
      · exact indep 9 3 (by decide +kernel) s0 s2
      · exact indep 9 10 (by decide +kernel) s0 s2
    · exact indep 9 11 (by decide +kernel) s0 s1
    · exact indep 9 10 (by decide +kernel) s0 s1
  ·
    obtain ⟨z1,mem1,s1⟩ := forced core11 test11 supply
    change z1 ∈ ([21, 22, 5, 3, 18, 12] : List H) at mem1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem1
    rcases mem1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact indep 23 21 (by decide +kernel) s0 s1
    ·
      obtain ⟨z2,mem2,s2⟩ := forced core15 test15 supply
      change z2 ∈ ([19, 21, 3, 6, 14, 18, 13] : List H) at mem2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem2
      rcases mem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact indep 23 19 (by decide +kernel) s0 s2
      · exact indep 23 21 (by decide +kernel) s0 s2
      · exact indep 23 3 (by decide +kernel) s0 s2
      · exact indep 22 6 (by decide +kernel) s1 s2
      · exact indep 22 14 (by decide +kernel) s1 s2
      · exact indep 23 18 (by decide +kernel) s0 s2
      · exact indep 22 13 (by decide +kernel) s1 s2
    · exact indep 23 5 (by decide +kernel) s0 s1
    · exact indep 23 3 (by decide +kernel) s0 s1
    · exact indep 23 18 (by decide +kernel) s0 s1
    · exact indep 23 12 (by decide +kernel) s0 s1
  ·
    obtain ⟨z1,mem1,s1⟩ := forced core9 test9 supply
    change z1 ∈ ([21, 2, 5, 14, 12, 23] : List H) at mem1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem1
    rcases mem1 with rfl | rfl | rfl | rfl | rfl | rfl
    ·
      obtain ⟨z2,mem2,s2⟩ := forced core14 test14 supply
      change z2 ∈ ([19, 22, 10, 8, 9, 3, 14, 2] : List H) at mem2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem2
      rcases mem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact indep 21 19 (by decide +kernel) s1 s2
      · exact indep 21 22 (by decide +kernel) s1 s2
      · exact indep 21 10 (by decide +kernel) s1 s2
      · exact indep 21 8 (by decide +kernel) s1 s2
      · exact indep 21 9 (by decide +kernel) s1 s2
      · exact indep 18 3 (by decide +kernel) s0 s2
      · exact indep 18 14 (by decide +kernel) s0 s2
      · exact indep 18 2 (by decide +kernel) s0 s2
    · exact indep 18 2 (by decide +kernel) s0 s1
    · exact indep 18 5 (by decide +kernel) s0 s1
    · exact indep 18 14 (by decide +kernel) s0 s1
    · exact indep 18 12 (by decide +kernel) s0 s1
    · exact indep 18 23 (by decide +kernel) s0 s1
  ·
    obtain ⟨z1,mem1,s1⟩ := forced core0 test0 supply
    change z1 ∈ ([19, 5, 22, 21, 18, 12] : List H) at mem1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem1
    rcases mem1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact indep 0 19 (by decide +kernel) s0 s1
    · exact indep 0 5 (by decide +kernel) s0 s1
    ·
      obtain ⟨z2,mem2,s2⟩ := forced core4 test4 supply
      change z2 ∈ ([19, 16, 21, 10, 20, 11, 6, 14, 18] : List H) at mem2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem2
      rcases mem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact indep 0 19 (by decide +kernel) s0 s2
      · exact indep 22 16 (by decide +kernel) s1 s2
      · exact indep 22 21 (by decide +kernel) s1 s2
      · exact indep 22 10 (by decide +kernel) s1 s2
      · exact indep 0 20 (by decide +kernel) s0 s2
      · exact indep 22 11 (by decide +kernel) s1 s2
      · exact indep 0 6 (by decide +kernel) s0 s2
      · exact indep 22 14 (by decide +kernel) s1 s2
      · exact indep 0 18 (by decide +kernel) s0 s2
    ·
      obtain ⟨z2,mem2,s2⟩ := forced core10 test10 supply
      change z2 ∈ ([11, 20, 23, 18, 1, 3, 14] : List H) at mem2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem2
      rcases mem2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact indep 21 11 (by decide +kernel) s1 s2
      · exact indep 0 20 (by decide +kernel) s0 s2
      · exact indep 21 23 (by decide +kernel) s1 s2
      · exact indep 0 18 (by decide +kernel) s0 s2
      · exact indep 21 1 (by decide +kernel) s1 s2
      · exact indep 21 3 (by decide +kernel) s1 s2
      · exact indep 21 14 (by decide +kernel) s1 s2
    · exact indep 0 18 (by decide +kernel) s0 s1
    ·
      obtain ⟨z2,mem2,s2⟩ := forced core2 test2 supply
      change z2 ∈ ([19, 15, 5, 11, 20, 18] : List H) at mem2
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem2
      rcases mem2 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact indep 0 19 (by decide +kernel) s0 s2
      ·
        obtain ⟨z3,mem3,s3⟩ := forced core3 test3 supply
        change z3 ∈ ([19, 5, 13, 18, 23, 11, 20] : List H) at mem3
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem3
        rcases mem3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact indep 0 19 (by decide +kernel) s0 s3
        · exact indep 0 5 (by decide +kernel) s0 s3
        ·
          obtain ⟨z4,mem4,s4⟩ := forced core16 test16 supply
          change z4 ∈ ([19, 17, 11, 4, 20, 23, 18] : List H) at mem4
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mem4
          rcases mem4 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact indep 0 19 (by decide +kernel) s0 s4
          · exact indep 12 17 (by decide +kernel) s1 s4
          · exact indep 12 11 (by decide +kernel) s1 s4
          · exact indep 13 4 (by decide +kernel) s3 s4
          · exact indep 0 20 (by decide +kernel) s0 s4
          · exact indep 12 23 (by decide +kernel) s1 s4
          · exact indep 0 18 (by decide +kernel) s0 s4
        · exact indep 0 18 (by decide +kernel) s0 s3
        · exact indep 12 23 (by decide +kernel) s1 s3
        · exact indep 12 11 (by decide +kernel) s1 s3
        · exact indep 0 20 (by decide +kernel) s0 s3
      · exact indep 0 5 (by decide +kernel) s0 s2
      · exact indep 12 11 (by decide +kernel) s1 s2
      · exact indep 0 20 (by decide +kernel) s0 s2
      · exact indep 0 18 (by decide +kernel) s0 s2
end PEqualNP.Outside.L_meta_10009.FreeException
