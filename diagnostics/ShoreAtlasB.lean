import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_9743_aux.Interval78
abbrev Bits := Fin 21 → Bool
structure Panel where
  support : Nat
  apart : Nat
  missed : Nat
  privateSets : List Nat
  size : Nat
  deriving Inhabited
def pc (a : Nat) := ((List.range 21).filter (fun i=>a.testBit i)).length
def check (p : Panel) (lo hi : Nat) :=
  decide (78 + pc (hi &&& p.missed) + 2*p.size ≤ 83 + pc (lo &&& p.apart) +
    (p.privateSets.filter (fun a=>(a &&& hi) != a)).length)
def compatible (lo hi : Nat) (x : Bits) : Prop :=
  (∀i : Fin 21,lo.testBit i.val=true → x i=true) ∧
    (∀i : Fin 21,x i=true → hi.testBit i.val=true)
def Covered (P : Array Panel) (x : Bits) : Prop :=
  (∃ z,compatible 0 z x ∧ pc z≤5) ∨
    ∃ i lo hi, i<P.size ∧ compatible lo hi x ∧ check P[i]! lo hi=true
inductive Tree
  | cap
  | leaf (i : Nat)
  | fork (v : Fin 21) (off on : Tree)
def audit (P : Array Panel) : Tree → Nat → Nat → Bool
  | .cap,_,hi => decide (pc hi≤5)
  | .leaf i,lo,hi => decide (i<P.size) && check P[i]! lo hi
  | .fork v a b,lo,hi =>
    audit P a lo (hi ^^^ (1 <<< v.val)) && audit P b (lo ||| (1 <<< v.val)) hi &&
      hi.testBit v.val
theorem singleBit : ∀ i v : Fin 21, ((1 : Nat) <<< v.val).testBit i.val = decide (v.val = i.val) := by decide +kernel
theorem works (P : Array Panel) (t : Tree) (lo hi : Nat) (h : audit P t lo hi=true)
    (x : Bits) (ok : compatible lo hi x) : Covered P x := by
  induction t generalizing lo hi with
  | cap =>
    exact Or.inl ⟨hi,⟨fun i e=>by simp at e,ok.2⟩,of_decide_eq_true h⟩
  | leaf i =>
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp h
    exact Or.inr ⟨i,lo,hi,of_decide_eq_true b,ok,c⟩
  | fork v a b ia ib =>
    obtain ⟨b0,member⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a0,a1⟩ := Bool.and_eq_true_iff.mp b0
    cases e : x v with
    | false =>
      apply ia _ _ a0 ⟨ok.1,?_⟩
      intro i hI
      have ne : v.val ≠ i.val := by
        intro eq; have f : v=i := Fin.ext eq; rw [←f,e] at hI; contradiction
      rw [Nat.testBit_xor,singleBit i v]
      simp [ne,ok.2 i hI]
    | true =>
      apply ib _ _ a1 ⟨?_,ok.2⟩
      intro i p
      by_cases same : v.val=i.val
      · exact Fin.ext same ▸ e
      · rw [Nat.testBit_or,singleBit i v] at p
        simp [same] at p
        exact ok.1 i p
namespace Points
def atlas : Array Panel := #[
  ⟨2594177024,1396222,700928,[1],6⟩,
  ⟨5188354048,695295,1401856,[],6⟩,
  ⟨5421137920,16,1,[81922,655496,1311008,9732,38976],5⟩,
  ⟨10376708096,1390590,706561,[],6⟩,
  ⟨10842275840,32,0,[163846,1310992,524865,19464,77952],5⟩,
  ⟨12618563584,98238,1998912,[1],6⟩,
  ⟨20753416192,684029,1413122,[],6⟩,
  ⟨21684551680,64,0,[327692,524833,1049730,38928,155904],5⟩,
  ⟨25237127168,196478,1900673,[],6⟩,
  ⟨26392657920,750586,1346564,[1],6⟩,
  ⟨30339497984,260598,1836552,[1],6⟩,
  ⟨34458304512,1032958,1064192,[1],6⟩,
  ⟨39470497792,383966,1713184,[1],6⟩,
  ⟨41506832384,1368058,729093,[],6⟩,
  ⟨43369103360,128,0,[655384,1049666,2309,77856,311808],5⟩,
  ⟨50474254336,392956,1704195,[],6⟩,
  ⟨52785315840,1501174,595977,[],6⟩,
  ⟨60678995968,521198,1575953,[],6⟩,
  ⟨68916609024,2065918,31233,[],6⟩,
  ⟨71158464512,773566,1323584,[1],6⟩,
  ⟨75768004608,647034,1450116,[1],6⟩,
  ⟨78940995584,767934,1329217,[],6⟩,
  ⟨83013664768,638965,1458186,[],6⟩,
  ⟨86738206720,256,0,[1310768,2181,4618,155712,623616],5⟩,
  ⟨87046488064,780150,1317000,[1],6⟩,
  ⟨100948508672,785912,1311239,[],6⟩,
  ⟨103316193280,1951730,145420,[1],6⟩,
  ⟨105570631680,905197,1191954,[],6⟩,
  ⟨121357991936,1042396,1054755,[],6⟩,
  ⟨137833218048,2034685,62466,[],6⟩,
  ⟨139806638080,1789690,307460,[1],6⟩,
  ⟨142316929024,1547134,550017,[],6⟩,
  ⟨151536009216,1294070,803081,[],6⟩,
  ⟨156097314816,1273814,823336,[1],6⟩,
  ⟨157881991168,1535868,561283,[],6⟩,
  ⟨166027329536,1277930,819221,[],6⟩,
  ⟨172106973184,1559478,537672,[1],6⟩,
  ⟨173476413440,512,0,[524385,4362,9236,311424,1247232],5⟩,
  ⟨174092976128,1560302,536849,[],6⟩,
  ⟨201897017344,1571824,525327,[],6⟩,
  ⟨206632386560,1806311,290840,[],6⟩,
  ⟨211141263360,1810394,286757,[],6⟩,
  ⟨214758850560,65536,1,[16402,262220,12448,558336,1182208],5⟩,
  ⟨242715983872,2084792,12359,[],6⟩,
  ⟨275666436096,1972219,124932,[],6⟩,
  ⟨279613276160,1482231,614920,[],6⟩,
  ⟨281335037952,515198,1581952,[1],6⟩,
  ⟨284633858048,997117,1100034,[],6⟩,
  ⟨293678874624,489310,1607840,[1],6⟩,
  ⟨300817580032,1537522,559628,[1],6⟩,
  ⟨303072018432,490989,1606162,[],6⟩,
  ⟨312194629632,450479,1646672,[],6⟩,
  ⟨315763982336,974585,1122566,[],6⟩,
  ⟨318907613184,521910,1575240,[1],6⟩,
  ⟨332054659072,458709,1638442,[],6⟩,
  ⟨344213946368,1021807,1075344,[],6⟩,
  ⟨346952826880,1024,0,[1048770,8724,18472,622848,397313],5⟩,
  ⟨348185952256,1023453,1073698,[],6⟩,
  ⟨378512867328,1038234,1058916,[1],6⟩,
  ⟨403794034688,1046497,1050654,[],6⟩,
  ⟨413264773120,1515471,581680,[],6⟩,
  ⟨415036866560,1531706,565444,[1],6⟩,
  ⟨422282526720,1523637,573514,[],6⟩,
  ⟨429517701120,131072,0,[32806,524440,24896,1116672,267265],5⟩,
  ⟨451107880960,1564370,532780,[1],6⟩,
  ⟨485431967744,2072433,24718,[],6⟩,
  ⟨550433193984,2,1,[81936,163876,1049792,4872,796672],5⟩,
  ⟨551332872192,1847287,249864,[],6⟩,
  ⟨553054633984,880254,1216896,[1],6⟩,
  ⟨559226552320,867311,1229840,[],6⟩,
  ⟨562670075904,1030398,1066753,[],6⟩,
  ⟨567231381504,1010142,1087008,[1],6⟩,
  ⟨569267716096,1994234,102917,[],6⟩,
  ⟨587357749248,978622,1118529,[],6⟩,
  ⟨597069660160,916210,1180940,[1],6⟩,
  ⟨601635160064,977895,1119256,[],6⟩,
  ⟨606144036864,981978,1115173,[],6⟩,
  ⟨624389259264,900958,1196193,[],6⟩,
  ⟨631527964672,1949170,147981,[],6⟩,
  ⟨637815226368,1043822,1053329,[],6⟩,
  ⟨654179303424,913302,1183848,[1],6⟩,
  ⟨664109318144,917418,1179733,[],6⟩,
  ⟨688427892736,2043614,53537,[],6⟩,
  ⟨693905653760,2048,0,[389,17448,36944,1245696,794626],5⟩,
  ⟨696371904512,2046906,50245,[],6⟩,
  ⟨704477396992,2059122,38028,[1],6⟩,
  ⟨757025734656,2076470,20681,[],6⟩,
  ⟨807588069376,2092994,4157,[],6⟩,
  ⟨826529546240,933791,1163360,[],6⟩,
  ⟨830073733120,966263,1130888,[],6⟩,
  ⟨835390013440,1014970,1082180,[1],6⟩,
  ⟨844565053440,950123,1147028,[],6⟩,
  ⟨859035402240,262144,0,[65612,1048880,49792,136193,534530],5⟩,
  ⟨902215761920,1031591,1065560,[],6⟩,
  ⟨914830131200,1047890,1049260,[1],6⟩,
  ⟨970863935488,2047715,49436,[],6⟩,
  ⟨1100159647744,1921918,175232,[1],6⟩,
  ⟨1100866387968,4,0,[163874,327752,2433,9744,1593344],5⟩,
  ⟨1102665744384,1597423,499728,[],6⟩,
  ⟨1106109267968,1760510,336641,[],6⟩,
  ⟨1109378727936,1668854,428296,[1],6⟩,
  ⟨1118453104640,1734622,362529,[],6⟩,
  ⟨1125340151808,2060796,36355,[],6⟩,
  ⟨1134462763008,2020286,76865,[],6⟩,
  ⟨1138535432192,1891317,205834,[],6⟩,
  ⟨1153200816128,16384,1,[65554,3112,139584,295552,1576964],5⟩,
  ⟨1172930822144,1695190,401960,[1],6⟩,
  ⟨1174715498496,1957244,139907,[],6⟩,
  ⟨1194139320320,1832422,264729,[],6⟩,
  ⟨1203270320128,1955790,141361,[],6⟩,
  ⟨1212288073728,1963956,133195,[],6⟩,
  ⟨1237774761984,1792926,304224,[1],6⟩,
  ⟨1241318948864,1825398,271752,[1],6⟩,
  ⟨1248778518528,1801916,295235,[],6⟩,
  ⟨1263055929344,1801189,295962,[],6⟩,
  ⟨1275630452736,2087644,9507,[],6⟩,
  ⟨1308358606848,1826606,270545,[],6⟩,
  ⟨1328218636288,1834836,262315,[],6⟩,
  ⟨1374551015424,2053342,43808,[1],6⟩,
  ⟨1376855785472,1990077,107074,[],6⟩,
  ⟨1387811307520,4096,0,[778,34896,73888,394241,1589252],5⟩,
  ⟨1392743809024,1996661,100490,[],6⟩,
  ⟨1408954793984,2021095,76056,[],6⟩,
  ⟨1443148857344,2086198,10952,[1],6⟩,
  ⟨1514051469312,2055789,41362,[],6⟩,
  ⟨1615176138752,2088837,8314,[],6⟩,
  ⟨1653059092480,1867582,229569,[],6⟩,
  ⟨1658161463296,1931702,165448,[1],6⟩,
  ⟨1660147466240,1932526,164625,[],6⟩,
  ⟨1670780026880,2029942,67209,[],6⟩,
  ⟨1689130106880,1900246,196905,[],6⟩,
  ⟨1718070804480,524288,0,[131224,609,99584,272386,1069060],5⟩,
  ⟨1804431523840,2063182,33969,[],6⟩,
  ⟨1829660262400,2095782,1369,[],6⟩,
  ⟨1941727870976,1998279,98872,[],6⟩,
  ⟨2062660141056,2063894,33256,[1],6⟩,
  ⟨2200319295488,1746687,350464,[],6⟩,
  ⟨2201732775936,8,0,[327748,655504,4866,19488,1089537],5⟩,
  ⟨2205331488768,1097695,999456,[],6⟩,
  ⟨2212218535936,1423869,673282,[],6⟩,
  ⟨2214191955968,1178874,918276,[1],6⟩,
  ⟨2216251359232,1565054,532096,[1],6⟩,
  ⟨2218757455872,1240559,856592,[],6⟩,
  ⟨2234601439232,1435358,661792,[1],6⟩,
  ⟨2236906209280,1372093,725058,[],6⟩,
  ⟨2242545451008,1438650,658500,[1],6⟩,
  ⟨2250680303616,2024441,72710,[],6⟩,
  ⟨2268925526016,1943421,153730,[],6⟩,
  ⟨2277070864384,1685483,411668,[],6⟩,
  ⟨2285075693568,1828314,268836,[1],6⟩,
  ⟨2306401632256,32768,0,[131110,6224,279168,591104,1056777],5⟩,
  ⟨2339689725952,1306174,790976,[1],6⟩,
  ⟨2345861644288,1293231,803920,[],6⟩,
  ⟨2349430996992,1817337,279814,[],6⟩,
  ⟨2358476013568,1309530,787620,[1],6⟩,
  ⟨2388278640640,1567693,529458,[],6⟩,
  ⟨2406540640256,1814429,282722,[],6⟩,
  ⟨2424576147456,1830761,266390,[],6⟩,
  ⟨2474238803968,1,0,[81938,524896,2436,398336,1089544],5⟩,
  ⟨2475549523968,1488703,608448,[],6⟩,
  ⟨2482637897728,1553647,543504,[],6⟩,
  ⟨2497557037056,1506681,590470,[],6⟩,
  ⟨2526111858688,1505227,591924,[],6⟩,
  ⟨2551260905472,2078137,19014,[],6⟩,
  ⟨2616717213696,1556061,541090,[],6⟩,
  ⟨2656437272576,1572521,524630,[],6⟩,
  ⟨2749102030848,2009535,87616,[],6⟩,
  ⟨2753711570944,1883003,214148,[],6⟩,
  ⟨2775622615040,8192,0,[1556,69792,147776,788482,1081353],5⟩,
  ⟨2785487618048,1896171,200980,[],6⟩,
  ⟨2817909587968,1945039,152112,[],6⟩,
  ⟨2819681681408,1961274,135876,[1],6⟩,
  ⟨2886297714688,2075247,21904,[],6⟩,
  ⟨2920596635648,2091674,5476,[1],6⟩,
  ⟨3028102938624,2014427,82724,[],6⟩,
  ⟨3230352277504,2080523,16628,[],6⟩,
  ⟨3306118184960,1638013,459138,[],6⟩,
  ⟨3307147886592,1831102,266048,[1],6⟩,
  ⟨3316322926592,1766255,330896,[],6⟩,
  ⟨3320294932480,1767901,329250,[],6⟩,
  ⟨3341560053760,1962733,134418,[],6⟩,
  ⟨3368867069952,1701662,395488,[1],6⟩,
  ⟨3378260213760,1703341,393810,[],6⟩,
  ⟨3436141608960,1048576,0,[262448,1218,199168,544772,40969],5⟩,
  ⟨3608863047680,2029213,67938,[],6⟩,
  ⟨3659320524800,2094413,2738,[],6⟩,
  ⟨3852596150272,1964126,133024,[1],6⟩,
  ⟨3883455741952,1899407,197744,[],6⟩,
  ⟨4125320282112,2030639,66512,[],6⟩
]
def n0 : Tree := (.fork 4 ((.fork 5 ((.fork 7 (.leaf 4) (.leaf 14))) (.leaf 4))) ((.fork 2 ((.fork 5 (.leaf 2) ((.fork 6 (.leaf 2) ((.fork 8 (.leaf 2) ((.fork 11 (.leaf 2) ((.fork 12 (.leaf 2) ((.fork 15 (.leaf 2) ((.fork 18 (.leaf 2) ((.fork 20 (.leaf 2) (.leaf 39))))))))))))))))) ((.fork 9 (.leaf 97) ((.fork 10 (.leaf 97) ((.fork 8 (.leaf 56) ((.fork 13 (.leaf 56) ((.fork 15 (.leaf 56) ((.fork 16 (.leaf 56) ((.fork 19 (.leaf 56) ((.fork 5 (.leaf 117) (.leaf 110))))))))))))))))))))
theorem a0 : audit atlas n0 0 2097140=true := by decide +kernel
def n1 : Tree := (.fork 4 (.leaf 137) ((.fork 5 (.leaf 137) ((.fork 7 (.leaf 137) ((.fork 10 (.leaf 137) ((.fork 8 (.leaf 56) ((.fork 11 (.leaf 56) ((.fork 14 (.leaf 56) ((.fork 15 (.leaf 56) ((.fork 6 (.leaf 43) (.leaf 25))))))))))))))))))
theorem a1 : audit atlas n1 8 2097144=true := by decide +kernel
def n2 : Tree := (.fork 6 (.leaf 97) ((.fork 8 (.leaf 7) ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) ((.fork 18 (.leaf 7) ((.fork 5 (.leaf 137) ((.fork 7 (.leaf 4) (.leaf 17))))))))))))))))))
theorem a2 : audit atlas n2 12 2097132=true := by decide +kernel
def n3 : Tree := (.fork 9 (.leaf 97) ((.fork 10 (.leaf 97) ((.fork 12 (.leaf 97) ((.fork 13 (.leaf 97) ((.fork 14 (.leaf 97) ((.fork 19 (.leaf 97) ((.fork 20 (.leaf 97) (.leaf 113))))))))))))))
theorem a3 : audit atlas n3 28 2097084=true := by decide +kernel
def n4 : Tree := (.fork 11 (.leaf 7) ((.fork 12 (.leaf 7) ((.fork 15 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) ((.fork 5 (.leaf 115) (.leaf 15))))))))))))
theorem a4 : audit atlas n4 92 2096892=true := by decide +kernel
def n5 : Tree := (.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 28))))))))))
theorem a5 : audit atlas n5 348 2095100=true := by decide +kernel
def n6 : Tree := (.fork 12 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) (.leaf 34))))))))) ((.fork 13 ((.fork 15 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 107))))))) ((.fork 14 ((.fork 15 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 77))))))) ((.fork 15 ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) (.leaf 34))))) ((.fork 16 ((.fork 17 (.leaf 7) (.leaf 8))) ((.fork 5 (.leaf 117) (.leaf 15))))))))))))
theorem a6 : audit atlas n6 2396 2097148=true := by decide +kernel
def n7 := Tree.fork 11 n5 n6
theorem a7 : audit atlas n7 348 2097148=true := by
  change (audit atlas n5 348 2095100 && audit atlas n6 2396 2097148 && _) = true
  rw [a5,a6]
  decide
def n8 := Tree.fork 8 n4 n7
theorem a8 : audit atlas n8 92 2097148=true := by
  change (audit atlas n4 92 2096892 && audit atlas n7 348 2097148 && _) = true
  rw [a4,a7]
  decide
def n9 := Tree.fork 6 n3 n8
theorem a9 : audit atlas n9 28 2097148=true := by
  change (audit atlas n3 28 2097084 && audit atlas n8 92 2097148 && _) = true
  rw [a3,a8]
  decide
def n10 := Tree.fork 4 n2 n9
theorem a10 : audit atlas n10 12 2097148=true := by
  change (audit atlas n2 12 2097132 && audit atlas n9 28 2097148 && _) = true
  rw [a2,a9]
  decide
def n11 := Tree.fork 2 n1 n10
theorem a11 : audit atlas n11 8 2097148=true := by
  change (audit atlas n1 8 2097144 && audit atlas n10 12 2097148 && _) = true
  rw [a1,a10]
  decide
def n12 := Tree.fork 3 n0 n11
theorem a12 : audit atlas n12 0 2097148=true := by
  change (audit atlas n0 0 2097140 && audit atlas n11 8 2097148 && _) = true
  rw [a0,a11]
  decide
def n13 : Tree := (.fork 4 ((.fork 5 (.leaf 120) (.leaf 4))) ((.fork 5 ((.fork 6 (.leaf 2) ((.fork 11 (.leaf 2) ((.fork 12 (.leaf 2) (.leaf 120))))))) ((.fork 7 (.leaf 4) ((.fork 8 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 49))))))))))))))))))
theorem a13 : audit atlas n13 2 2097138=true := by decide +kernel
def n14 : Tree := (.fork 5 (.leaf 137) ((.fork 7 (.leaf 4) ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 35))))))))))))))))
theorem a14 : audit atlas n14 10 2097130=true := by decide +kernel
def n15 : Tree := (.fork 7 (.leaf 137) ((.fork 8 (.leaf 137) ((.fork 9 (.leaf 137) ((.fork 12 (.leaf 137) ((.fork 6 (.leaf 120) ((.fork 11 (.leaf 120) ((.fork 10 (.leaf 76) (.leaf 41))))))))))))))
theorem a15 : audit atlas n15 26 2097114=true := by decide +kernel
def n16 : Tree := (.fork 8 (.leaf 4) ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 61))))))))))))
theorem a16 : audit atlas n16 58 2097018=true := by decide +kernel
def n17 : Tree := (.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) (.leaf 90))))))))))
theorem a17 : audit atlas n17 186 2096890=true := by decide +kernel
def n18 : Tree := (.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 84))))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 6 (.leaf 21) (.leaf 3))))))))) ((.fork 12 ((.fork 14 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 72))))) ((.fork 13 ((.fork 14 (.leaf 4) (.leaf 13))) ((.fork 14 ((.fork 16 (.leaf 4) (.leaf 78))) ((.fork 6 (.leaf 5) (.leaf 13))))))))))))
theorem a18 : audit atlas n18 442 2097146=true := by decide +kernel
def n19 := Tree.fork 8 n17 n18
theorem a19 : audit atlas n19 186 2097146=true := by
  change (audit atlas n17 186 2096890 && audit atlas n18 442 2097146 && _) = true
  rw [a17,a18]
  decide
def n20 := Tree.fork 7 n16 n19
theorem a20 : audit atlas n20 58 2097146=true := by
  change (audit atlas n16 58 2097018 && audit atlas n19 186 2097146 && _) = true
  rw [a16,a19]
  decide
def n21 := Tree.fork 5 n15 n20
theorem a21 : audit atlas n21 26 2097146=true := by
  change (audit atlas n15 26 2097114 && audit atlas n20 58 2097146 && _) = true
  rw [a15,a20]
  decide
def n22 := Tree.fork 4 n14 n21
theorem a22 : audit atlas n22 10 2097146=true := by
  change (audit atlas n14 10 2097130 && audit atlas n21 26 2097146 && _) = true
  rw [a14,a21]
  decide
def n23 := Tree.fork 3 n13 n22
theorem a23 : audit atlas n23 2 2097146=true := by
  change (audit atlas n13 2 2097138 && audit atlas n22 10 2097146 && _) = true
  rw [a13,a22]
  decide
def n24 : Tree := (.fork 5 (.leaf 97) ((.fork 7 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 6 (.leaf 133) (.leaf 108))))))))))))))))
theorem a24 : audit atlas n24 6 2097126=true := by decide +kernel
def n25 : Tree := (.fork 9 (.leaf 97) ((.fork 10 (.leaf 97) ((.fork 12 (.leaf 97) ((.fork 13 (.leaf 97) ((.fork 14 (.leaf 97) ((.fork 19 (.leaf 97) ((.fork 20 (.leaf 97) (.leaf 130))))))))))))))
theorem a25 : audit atlas n25 22 2097110=true := by decide +kernel
def n26 : Tree := (.fork 8 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) ((.fork 6 (.leaf 86) (.leaf 129))))))))))))
theorem a26 : audit atlas n26 54 2097014=true := by decide +kernel
def n27 : Tree := (.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 32))))))))))
theorem a27 : audit atlas n27 182 2096886=true := by decide +kernel
def n28 : Tree := (.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 16))))))))) ((.fork 13 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 36))))))))) ((.fork 15 ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 127))))) ((.fork 16 ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 16))))) ((.fork 6 ((.fork 9 (.leaf 10) (.leaf 21))) (.leaf 10))))))))))
theorem a28 : audit atlas n28 438 2097142=true := by decide +kernel
def n29 := Tree.fork 8 n27 n28
theorem a29 : audit atlas n29 182 2097142=true := by
  change (audit atlas n27 182 2096886 && audit atlas n28 438 2097142 && _) = true
  rw [a27,a28]
  decide
def n30 := Tree.fork 7 n26 n29
theorem a30 : audit atlas n30 54 2097142=true := by
  change (audit atlas n26 54 2097014 && audit atlas n29 182 2097142 && _) = true
  rw [a26,a29]
  decide
def n31 := Tree.fork 5 n25 n30
theorem a31 : audit atlas n31 22 2097142=true := by
  change (audit atlas n25 22 2097110 && audit atlas n30 54 2097142 && _) = true
  rw [a25,a30]
  decide
def n32 := Tree.fork 4 n24 n31
theorem a32 : audit atlas n32 6 2097142=true := by
  change (audit atlas n24 6 2097126 && audit atlas n31 22 2097142 && _) = true
  rw [a24,a31]
  decide
def n33 : Tree := (.fork 6 (.leaf 97) ((.fork 12 (.leaf 97) ((.fork 14 (.leaf 97) ((.fork 16 (.leaf 97) ((.fork 18 (.leaf 97) ((.fork 19 (.leaf 97) ((.fork 20 (.leaf 97) (.leaf 109))))))))))))))
theorem a33 : audit atlas n33 14 2097102=true := by decide +kernel
def n34 : Tree := (.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 6 (.leaf 116) (.leaf 79))))))))))))
theorem a34 : audit atlas n34 46 2097006=true := by decide +kernel
def n35 : Tree := (.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 17))))))))))
theorem a35 : audit atlas n35 174 2096110=true := by decide +kernel
def n36 : Tree := (.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 17))))))))))) ((.fork 12 ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 38))))))) ((.fork 13 ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 38))))))) ((.fork 14 ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 21))))))) ((.fork 6 ((.fork 8 (.leaf 56) (.leaf 5))) (.leaf 128))))))))))
theorem a36 : audit atlas n36 1198 2097134=true := by decide +kernel
def n37 := Tree.fork 10 n35 n36
theorem a37 : audit atlas n37 174 2097134=true := by
  change (audit atlas n35 174 2096110 && audit atlas n36 1198 2097134 && _) = true
  rw [a35,a36]
  decide
def n38 := Tree.fork 7 n34 n37
theorem a38 : audit atlas n38 46 2097134=true := by
  change (audit atlas n34 46 2097006 && audit atlas n37 174 2097134 && _) = true
  rw [a34,a37]
  decide
def n39 := Tree.fork 5 n33 n38
theorem a39 : audit atlas n39 14 2097134=true := by
  change (audit atlas n33 14 2097102 && audit atlas n38 46 2097134 && _) = true
  rw [a33,a38]
  decide
def n40 : Tree := (.fork 9 (.leaf 97) ((.fork 10 (.leaf 97) ((.fork 8 (.leaf 56) ((.fork 12 (.leaf 23) ((.fork 15 (.leaf 23) ((.fork 16 (.leaf 23) (.leaf 181))))))))))))
theorem a40 : audit atlas n40 30 2097054=true := by decide +kernel
def n41 : Tree := (.fork 9 ((.fork 12 (.leaf 97) ((.fork 14 (.leaf 97) ((.fork 16 (.leaf 97) ((.fork 18 (.leaf 97) ((.fork 11 (.leaf 92) (.leaf 186))))))))))) ((.fork 10 ((.fork 12 (.leaf 97) ((.fork 14 (.leaf 97) ((.fork 16 (.leaf 97) ((.fork 7 ((.fork 11 (.leaf 2) (.leaf 12))) (.leaf 12))))))))) ((.fork 7 ((.fork 8 (.leaf 56) ((.fork 13 (.leaf 56) ((.fork 11 (.leaf 48) (.leaf 77))))))) ((.fork 14 ((.fork 17 (.leaf 14) ((.fork 19 (.leaf 14) (.leaf 82))))) ((.fork 15 ((.fork 17 (.leaf 14) (.leaf 101))) ((.fork 8 (.leaf 143) ((.fork 11 (.leaf 28) (.leaf 12))))))))))))))
theorem a41 : audit atlas n41 94 2097118=true := by decide +kernel
def n42 := Tree.fork 6 n40 n41
theorem a42 : audit atlas n42 30 2097118=true := by
  change (audit atlas n40 30 2097054 && audit atlas n41 94 2097118 && _) = true
  rw [a40,a41]
  decide
def n43 : Tree := (.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 46))))))))))
theorem a43 : audit atlas n43 62 2096766=true := by decide +kernel
def n44 : Tree := (.fork 10 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 31))))))))) ((.fork 11 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 18))))))))) ((.fork 14 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 31))))))) ((.fork 15 ((.fork 18 (.leaf 4) (.leaf 126))) ((.fork 6 ((.fork 9 (.leaf 19) (.leaf 8))) (.leaf 8))))))))))
theorem a44 : audit atlas n44 318 2097022=true := by decide +kernel
def n45 := Tree.fork 8 n43 n44
theorem a45 : audit atlas n45 62 2097022=true := by
  change (audit atlas n43 62 2096766 && audit atlas n44 318 2097022 && _) = true
  rw [a43,a44]
  decide
def n46 : Tree := (.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 70))))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 21))))))))) ((.fork 12 ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 73))))) ((.fork 13 ((.fork 14 (.leaf 4) (.leaf 99))) ((.fork 14 ((.fork 15 (.leaf 4) (.leaf 32))) ((.fork 6 (.leaf 5) (.leaf 15))))))))))))
theorem a46 : audit atlas n46 190 2096894=true := by decide +kernel
def n47 : Tree := (.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 18))))))))) ((.fork 13 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 103))))) ((.fork 15 ((.fork 16 (.leaf 4) ((.fork 6 (.leaf 5) (.leaf 3))))) ((.fork 16 ((.fork 17 (.leaf 4) (.leaf 103))) ((.fork 6 (.leaf 21) (.leaf 10))))))))))
theorem a47 : audit atlas n47 446 2096126=true := by decide +kernel
def n48 : Tree := (.fork 11 ((.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 18))))) ((.fork 6 ((.fork 9 (.leaf 56) (.leaf 21))) ((.fork 9 ((.fork 13 (.leaf 18) (.leaf 3))) (.leaf 3))))))) ((.fork 6 ((.fork 9 ((.fork 12 (.leaf 14) ((.fork 13 (.leaf 14) (.leaf 5))))) ((.fork 12 ((.fork 13 (.leaf 19) (.leaf 5))) (.leaf 5))))) ((.fork 9 ((.fork 12 (.leaf 0) ((.fork 13 (.leaf 0) ((.fork 14 (.leaf 3) (.leaf 0))))))) ((.fork 12 ((.fork 13 (.leaf 0) ((.fork 14 (.leaf 3) (.leaf 0))))) ((.fork 13 (.leaf 13) (.leaf 3))))))))))
theorem a48 : audit atlas n48 1470 2097150=true := by decide +kernel
def n49 := Tree.fork 10 n47 n48
theorem a49 : audit atlas n49 446 2097150=true := by
  change (audit atlas n47 446 2096126 && audit atlas n48 1470 2097150 && _) = true
  rw [a47,a48]
  decide
def n50 := Tree.fork 8 n46 n49
theorem a50 : audit atlas n50 190 2097150=true := by
  change (audit atlas n46 190 2096894 && audit atlas n49 446 2097150 && _) = true
  rw [a46,a49]
  decide
def n51 := Tree.fork 7 n45 n50
theorem a51 : audit atlas n51 62 2097150=true := by
  change (audit atlas n45 62 2097022 && audit atlas n50 190 2097150 && _) = true
  rw [a45,a50]
  decide
def n52 := Tree.fork 5 n42 n51
theorem a52 : audit atlas n52 30 2097150=true := by
  change (audit atlas n42 30 2097118 && audit atlas n51 62 2097150 && _) = true
  rw [a42,a51]
  decide
def n53 := Tree.fork 4 n39 n52
theorem a53 : audit atlas n53 14 2097150=true := by
  change (audit atlas n39 14 2097134 && audit atlas n52 30 2097150 && _) = true
  rw [a39,a52]
  decide
def n54 := Tree.fork 3 n32 n53
theorem a54 : audit atlas n54 6 2097150=true := by
  change (audit atlas n32 6 2097142 && audit atlas n53 14 2097150 && _) = true
  rw [a32,a53]
  decide
def n55 := Tree.fork 2 n23 n54
theorem a55 : audit atlas n55 2 2097150=true := by
  change (audit atlas n23 2 2097146 && audit atlas n54 6 2097150 && _) = true
  rw [a23,a54]
  decide
def n56 := Tree.fork 1 n12 n55
theorem a56 : audit atlas n56 0 2097150=true := by
  change (audit atlas n12 0 2097148 && audit atlas n55 2 2097150 && _) = true
  rw [a12,a55]
  decide
def n57 : Tree := (.fork 5 (.leaf 158) ((.fork 6 (.leaf 158) ((.fork 9 (.leaf 158) ((.fork 10 (.leaf 158) ((.fork 8 (.leaf 56) ((.fork 12 (.leaf 56) ((.fork 15 (.leaf 56) ((.fork 16 (.leaf 56) ((.fork 17 (.leaf 56) (.leaf 59))))))))))))))))))
theorem a57 : audit atlas n57 1 2097137=true := by decide +kernel
def n58 : Tree := (.fork 5 (.leaf 137) ((.fork 10 (.leaf 137) ((.fork 11 (.leaf 137) ((.fork 9 (.leaf 83) ((.fork 14 (.leaf 83) ((.fork 16 (.leaf 83) ((.fork 17 (.leaf 83) ((.fork 20 (.leaf 83) (.leaf 157))))))))))))))))
theorem a58 : audit atlas n58 9 2097129=true := by decide +kernel
def n59 : Tree := (.fork 7 (.leaf 137) ((.fork 9 (.leaf 14) ((.fork 14 (.leaf 14) ((.fork 15 (.leaf 14) ((.fork 17 (.leaf 14) ((.fork 18 (.leaf 14) ((.fork 19 (.leaf 14) ((.fork 6 (.leaf 184) (.leaf 52))))))))))))))))
theorem a59 : audit atlas n59 25 2097113=true := by decide +kernel
def n60 : Tree := (.fork 10 (.leaf 137) ((.fork 11 (.leaf 137) ((.fork 13 (.leaf 137) ((.fork 14 (.leaf 137) ((.fork 15 (.leaf 137) ((.fork 20 (.leaf 137) (.leaf 161))))))))))))
theorem a60 : audit atlas n60 57 2097017=true := by decide +kernel
def n61 : Tree := (.fork 12 (.leaf 14) ((.fork 13 (.leaf 14) ((.fork 16 (.leaf 14) ((.fork 17 (.leaf 14) ((.fork 19 (.leaf 14) (.leaf 163))))))))))
theorem a61 : audit atlas n61 185 2096633=true := by decide +kernel
def n62 : Tree := (.fork 12 ((.fork 14 (.leaf 14) ((.fork 15 (.leaf 14) ((.fork 17 (.leaf 14) ((.fork 18 (.leaf 14) (.leaf 146))))))))) ((.fork 13 ((.fork 14 (.leaf 14) ((.fork 15 (.leaf 14) ((.fork 17 (.leaf 14) (.leaf 52))))))) ((.fork 14 ((.fork 16 (.leaf 14) ((.fork 17 (.leaf 14) (.leaf 153))))) ((.fork 15 ((.fork 16 (.leaf 14) ((.fork 17 (.leaf 14) ((.fork 6 (.leaf 37) (.leaf 9))))))) ((.fork 16 ((.fork 17 (.leaf 14) (.leaf 52))) ((.fork 6 (.leaf 165) (.leaf 153))))))))))))
theorem a62 : audit atlas n62 697 2097145=true := by decide +kernel
def n63 := Tree.fork 9 n61 n62
theorem a63 : audit atlas n63 185 2097145=true := by
  change (audit atlas n61 185 2096633 && audit atlas n62 697 2097145 && _) = true
  rw [a61,a62]
  decide
def n64 := Tree.fork 7 n60 n63
theorem a64 : audit atlas n64 57 2097145=true := by
  change (audit atlas n60 57 2097017 && audit atlas n63 185 2097145 && _) = true
  rw [a60,a63]
  decide
def n65 := Tree.fork 5 n59 n64
theorem a65 : audit atlas n65 25 2097145=true := by
  change (audit atlas n59 25 2097113 && audit atlas n64 57 2097145 && _) = true
  rw [a59,a64]
  decide
def n66 := Tree.fork 4 n58 n65
theorem a66 : audit atlas n66 9 2097145=true := by
  change (audit atlas n58 9 2097129 && audit atlas n65 25 2097145 && _) = true
  rw [a58,a65]
  decide
def n67 := Tree.fork 3 n57 n66
theorem a67 : audit atlas n67 1 2097145=true := by
  change (audit atlas n57 1 2097137 && audit atlas n66 9 2097145 && _) = true
  rw [a57,a66]
  decide
def n68 : Tree := (.fork 7 (.leaf 97) ((.fork 8 (.leaf 97) ((.fork 11 (.leaf 97) ((.fork 9 (.leaf 83) ((.fork 16 (.leaf 83) ((.fork 17 (.leaf 83) ((.fork 20 (.leaf 83) ((.fork 5 (.leaf 125) (.leaf 114))))))))))))))))
theorem a68 : audit atlas n68 5 2097125=true := by decide +kernel
def n69 : Tree := (.fork 9 (.leaf 97) ((.fork 10 (.leaf 97) ((.fork 12 (.leaf 97) ((.fork 13 (.leaf 97) ((.fork 14 (.leaf 97) ((.fork 19 (.leaf 97) ((.fork 20 (.leaf 97) (.leaf 121))))))))))))))
theorem a69 : audit atlas n69 21 2097013=true := by decide +kernel
def n70 : Tree := (.fork 8 (.leaf 14) ((.fork 9 (.leaf 14) ((.fork 11 (.leaf 14) ((.fork 14 (.leaf 14) ((.fork 15 (.leaf 14) ((.fork 18 (.leaf 14) (.leaf 54))))))))))))
theorem a70 : audit atlas n70 149 2097109=true := by decide +kernel
def n71 : Tree := (.fork 8 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 62))))))))))
theorem a71 : audit atlas n71 181 2097077=true := by decide +kernel
def n72 : Tree := (.fork 8 ((.fork 9 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 22))))))))))) ((.fork 9 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 139))))))))) ((.fork 12 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 29))))))) ((.fork 13 ((.fork 18 (.leaf 4) (.leaf 104))) ((.fork 10 ((.fork 11 (.leaf 97) (.leaf 22))) (.leaf 22))))))))))
theorem a72 : audit atlas n72 245 2097141=true := by decide +kernel
def n73 := Tree.fork 6 n71 n72
theorem a73 : audit atlas n73 181 2097141=true := by
  change (audit atlas n71 181 2097077 && audit atlas n72 245 2097141 && _) = true
  rw [a71,a72]
  decide
def n74 := Tree.fork 5 n70 n73
theorem a74 : audit atlas n74 149 2097141=true := by
  change (audit atlas n70 149 2097109 && audit atlas n73 181 2097141 && _) = true
  rw [a70,a73]
  decide
def n75 := Tree.fork 7 n69 n74
theorem a75 : audit atlas n75 21 2097141=true := by
  change (audit atlas n69 21 2097013 && audit atlas n74 149 2097141 && _) = true
  rw [a69,a74]
  decide
def n76 := Tree.fork 4 n68 n75
theorem a76 : audit atlas n76 5 2097141=true := by
  change (audit atlas n68 5 2097125 && audit atlas n75 21 2097141 && _) = true
  rw [a68,a75]
  decide
def n77 : Tree := (.fork 7 (.leaf 97) ((.fork 8 (.leaf 97) ((.fork 10 (.leaf 23) ((.fork 11 (.leaf 23) ((.fork 15 (.leaf 23) ((.fork 16 (.leaf 23) ((.fork 19 (.leaf 23) (.leaf 182))))))))))))))
theorem a77 : audit atlas n77 13 2097069=true := by decide +kernel
def n78 : Tree := (.fork 8 (.leaf 7) ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 155))))))))))))
theorem a78 : audit atlas n78 77 2097101=true := by decide +kernel
def n79 : Tree := (.fork 9 (.leaf 4) ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 124))))))))))
theorem a79 : audit atlas n79 109 2097005=true := by decide +kernel
def n80 : Tree := (.fork 9 ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) (.leaf 50))))))))) ((.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 180))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 47))))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 27))) ((.fork 13 ((.fork 14 (.leaf 4) (.leaf 27))) ((.fork 8 ((.fork 16 (.leaf 7) (.leaf 15))) (.leaf 50))))))))))))
theorem a80 : audit atlas n80 237 2097133=true := by decide +kernel
def n81 := Tree.fork 7 n79 n80
theorem a81 : audit atlas n81 109 2097133=true := by
  change (audit atlas n79 109 2097005 && audit atlas n80 237 2097133 && _) = true
  rw [a79,a80]
  decide
def n82 := Tree.fork 5 n78 n81
theorem a82 : audit atlas n82 77 2097133=true := by
  change (audit atlas n78 77 2097101 && audit atlas n81 109 2097133 && _) = true
  rw [a78,a81]
  decide
def n83 := Tree.fork 6 n77 n82
theorem a83 : audit atlas n83 13 2097133=true := by
  change (audit atlas n77 13 2097069 && audit atlas n82 77 2097133 && _) = true
  rw [a77,a82]
  decide
def n84 : Tree := (.fork 9 (.leaf 97) ((.fork 10 (.leaf 37) ((.fork 11 (.leaf 37) ((.fork 13 (.leaf 37) ((.fork 16 (.leaf 37) ((.fork 17 (.leaf 37) ((.fork 20 (.leaf 37) (.leaf 156))))))))))))))
theorem a84 : audit atlas n84 29 2096957=true := by decide +kernel
def n85 : Tree := (.fork 9 (.leaf 97) ((.fork 10 (.leaf 97) ((.fork 12 (.leaf 97) ((.fork 13 (.leaf 97) ((.fork 14 (.leaf 97) (.leaf 184))))))))))
theorem a85 : audit atlas n85 157 2096829=true := by decide +kernel
def n86 : Tree := (.fork 5 ((.fork 10 (.leaf 23) ((.fork 11 (.leaf 23) ((.fork 15 (.leaf 23) ((.fork 16 (.leaf 23) (.leaf 156))))))))) ((.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 139))))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 163))))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 144))) ((.fork 9 (.leaf 119) ((.fork 13 (.leaf 119) (.leaf 62))))))))))))
theorem a86 : audit atlas n86 413 2097085=true := by decide +kernel
def n87 := Tree.fork 8 n85 n86
theorem a87 : audit atlas n87 157 2097085=true := by
  change (audit atlas n85 157 2096829 && audit atlas n86 413 2097085 && _) = true
  rw [a85,a86]
  decide
def n88 := Tree.fork 7 n84 n87
theorem a88 : audit atlas n88 29 2097085=true := by
  change (audit atlas n84 29 2096957 && audit atlas n87 157 2097085 && _) = true
  rw [a84,a87]
  decide
def n89 : Tree := (.fork 11 (.leaf 7) ((.fork 12 (.leaf 7) ((.fork 15 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 164))))))))))
theorem a89 : audit atlas n89 93 2096861=true := by decide +kernel
def n90 : Tree := (.fork 11 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 28))))))))))) ((.fork 12 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) (.leaf 155))))))))) ((.fork 13 ((.fork 15 (.leaf 7) ((.fork 16 (.leaf 7) (.leaf 57))))) ((.fork 14 ((.fork 15 (.leaf 7) ((.fork 16 (.leaf 7) (.leaf 57))))) ((.fork 7 ((.fork 10 (.leaf 23) ((.fork 15 (.leaf 23) (.leaf 54))))) (.leaf 179))))))))))
theorem a90 : audit atlas n90 349 2097117=true := by decide +kernel
def n91 := Tree.fork 8 n89 n90
theorem a91 : audit atlas n91 93 2097117=true := by
  change (audit atlas n89 93 2096861 && audit atlas n90 349 2097117 && _) = true
  rw [a89,a90]
  decide
def n92 : Tree := (.fork 8 ((.fork 9 (.leaf 4) ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) (.leaf 176))))))))) ((.fork 9 ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 107))))))))) ((.fork 10 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 29))))))) ((.fork 11 ((.fork 18 (.leaf 4) (.leaf 147))) ((.fork 14 ((.fork 18 (.leaf 4) (.leaf 147))) ((.fork 12 (.leaf 6) (.leaf 176))))))))))))
theorem a92 : audit atlas n92 125 2097021=true := by decide +kernel
def n93 : Tree := (.fork 9 ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) (.leaf 15))))))))))) ((.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 47))))))) ((.fork 11 ((.fork 12 (.leaf 4) (.leaf 47))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 6))) ((.fork 13 (.leaf 52) (.leaf 15))))))))))
theorem a93 : audit atlas n93 253 2096893=true := by decide +kernel
def n94 : Tree := (.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) (.leaf 139))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 47))))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 6))) ((.fork 13 (.leaf 57) (.leaf 50))))))))
theorem a94 : audit atlas n94 509 2096637=true := by decide +kernel
def n95 : Tree := (.fork 10 ((.fork 12 ((.fork 18 (.leaf 4) (.leaf 29))) ((.fork 11 ((.fork 13 (.leaf 23) ((.fork 14 (.leaf 23) (.leaf 102))))) ((.fork 13 (.leaf 1) (.leaf 139))))))) ((.fork 11 ((.fork 12 ((.fork 18 (.leaf 4) (.leaf 147))) ((.fork 13 ((.fork 18 (.leaf 4) (.leaf 44))) (.leaf 47))))) ((.fork 12 (.leaf 6) ((.fork 13 ((.fork 14 (.leaf 1) (.leaf 6))) (.leaf 6))))))))
theorem a95 : audit atlas n95 1021 2097149=true := by decide +kernel
def n96 := Tree.fork 9 n94 n95
theorem a96 : audit atlas n96 509 2097149=true := by
  change (audit atlas n94 509 2096637 && audit atlas n95 1021 2097149 && _) = true
  rw [a94,a95]
  decide
def n97 := Tree.fork 8 n93 n96
theorem a97 : audit atlas n97 253 2097149=true := by
  change (audit atlas n93 253 2096893 && audit atlas n96 509 2097149 && _) = true
  rw [a93,a96]
  decide
def n98 := Tree.fork 7 n92 n97
theorem a98 : audit atlas n98 125 2097149=true := by
  change (audit atlas n92 125 2097021 && audit atlas n97 253 2097149 && _) = true
  rw [a92,a97]
  decide
def n99 := Tree.fork 5 n91 n98
theorem a99 : audit atlas n99 93 2097149=true := by
  change (audit atlas n91 93 2097117 && audit atlas n98 125 2097149 && _) = true
  rw [a91,a98]
  decide
def n100 := Tree.fork 6 n88 n99
theorem a100 : audit atlas n100 29 2097149=true := by
  change (audit atlas n88 29 2097085 && audit atlas n99 93 2097149 && _) = true
  rw [a88,a99]
  decide
def n101 := Tree.fork 4 n83 n100
theorem a101 : audit atlas n101 13 2097149=true := by
  change (audit atlas n83 13 2097133 && audit atlas n100 29 2097149 && _) = true
  rw [a83,a100]
  decide
def n102 := Tree.fork 3 n76 n101
theorem a102 : audit atlas n102 5 2097149=true := by
  change (audit atlas n76 5 2097141 && audit atlas n101 13 2097149 && _) = true
  rw [a76,a101]
  decide
def n103 := Tree.fork 2 n67 n102
theorem a103 : audit atlas n103 1 2097149=true := by
  change (audit atlas n67 1 2097145 && audit atlas n102 5 2097149 && _) = true
  rw [a67,a102]
  decide
def n104 : Tree := (.fork 5 (.leaf 158) ((.fork 6 (.leaf 4) ((.fork 7 (.leaf 4) ((.fork 9 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 95))))))))))))))))
theorem a104 : audit atlas n104 3 2097123=true := by decide +kernel
def n105 : Tree := (.fork 10 (.leaf 158) ((.fork 12 (.leaf 158) ((.fork 6 (.leaf 120) ((.fork 11 (.leaf 120) ((.fork 15 (.leaf 120) ((.fork 17 (.leaf 120) ((.fork 18 (.leaf 120) ((.fork 7 (.leaf 94) (.leaf 64))))))))))))))))
theorem a105 : audit atlas n105 19 2097107=true := by decide +kernel
def n106 : Tree := (.fork 7 (.leaf 4) ((.fork 8 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) ((.fork 9 (.leaf 14) (.leaf 62))))))))))))))))
theorem a106 : audit atlas n106 51 2097075=true := by decide +kernel
def n107 : Tree := (.fork 8 (.leaf 4) ((.fork 9 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 20 (.leaf 4) ((.fork 10 (.leaf 85) (.leaf 65))))))))))))
theorem a107 : audit atlas n107 115 2097011=true := by decide +kernel
def n108 : Tree := (.fork 9 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 74))))))))))
theorem a108 : audit atlas n108 243 2096883=true := by decide +kernel
def n109 : Tree := (.fork 9 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 49))))))))) ((.fork 12 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 26))))))) ((.fork 13 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 44))))) ((.fork 16 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 44))))) ((.fork 18 ((.fork 19 (.leaf 4) (.leaf 9))) ((.fork 10 (.leaf 39) (.leaf 49))))))))))))
theorem a109 : audit atlas n109 499 2097139=true := by decide +kernel
def n110 := Tree.fork 8 n108 n109
theorem a110 : audit atlas n110 243 2097139=true := by
  change (audit atlas n108 243 2096883 && audit atlas n109 499 2097139 && _) = true
  rw [a108,a109]
  decide
def n111 := Tree.fork 7 n107 n110
theorem a111 : audit atlas n111 115 2097139=true := by
  change (audit atlas n107 115 2097011 && audit atlas n110 243 2097139 && _) = true
  rw [a107,a110]
  decide
def n112 := Tree.fork 6 n106 n111
theorem a112 : audit atlas n112 51 2097139=true := by
  change (audit atlas n106 51 2097075 && audit atlas n111 115 2097139 && _) = true
  rw [a106,a111]
  decide
def n113 := Tree.fork 5 n105 n112
theorem a113 : audit atlas n113 19 2097139=true := by
  change (audit atlas n105 19 2097107 && audit atlas n112 51 2097139 && _) = true
  rw [a105,a112]
  decide
def n114 := Tree.fork 4 n104 n113
theorem a114 : audit atlas n114 3 2097139=true := by
  change (audit atlas n104 3 2097123 && audit atlas n113 19 2097139 && _) = true
  rw [a104,a113]
  decide
def n115 : Tree := (.fork 8 (.leaf 137) ((.fork 9 (.leaf 137) ((.fork 12 (.leaf 137) ((.fork 10 (.leaf 120) ((.fork 17 (.leaf 120) ((.fork 18 (.leaf 120) ((.fork 6 (.leaf 175) (.leaf 162))))))))))))))
theorem a115 : audit atlas n115 11 2097099=true := by decide +kernel
def n116 : Tree := (.fork 7 (.leaf 4) ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 81))))))))))))))
theorem a116 : audit atlas n116 43 2097067=true := by decide +kernel
def n117 : Tree := (.fork 9 (.leaf 4) ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 91))))))))))
theorem a117 : audit atlas n117 107 2097003=true := by decide +kernel
def n118 : Tree := (.fork 9 ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 35))))))))))))) ((.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 69))))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) (.leaf 148))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 169))) ((.fork 13 ((.fork 14 (.leaf 4) (.leaf 98))) ((.fork 8 (.leaf 95) (.leaf 35))))))))))))
theorem a118 : audit atlas n118 235 2097131=true := by decide +kernel
def n119 := Tree.fork 7 n117 n118
theorem a119 : audit atlas n119 107 2097131=true := by
  change (audit atlas n117 107 2097003 && audit atlas n118 235 2097131 && _) = true
  rw [a117,a118]
  decide
def n120 := Tree.fork 6 n116 n119
theorem a120 : audit atlas n120 43 2097131=true := by
  change (audit atlas n116 43 2097067 && audit atlas n119 107 2097131 && _) = true
  rw [a116,a119]
  decide
def n121 := Tree.fork 5 n115 n120
theorem a121 : audit atlas n121 11 2097131=true := by
  change (audit atlas n115 11 2097099 && audit atlas n120 43 2097131 && _) = true
  rw [a115,a120]
  decide
def n122 : Tree := (.fork 8 (.leaf 137) ((.fork 9 (.leaf 137) ((.fork 11 (.leaf 37) ((.fork 12 (.leaf 37) ((.fork 16 (.leaf 37) ((.fork 17 (.leaf 37) ((.fork 20 (.leaf 37) (.leaf 154))))))))))))))
theorem a122 : audit atlas n122 27 2096987=true := by decide +kernel
def n123 : Tree := (.fork 9 (.leaf 14) ((.fork 14 (.leaf 14) ((.fork 15 (.leaf 14) ((.fork 17 (.leaf 14) ((.fork 18 (.leaf 14) ((.fork 19 (.leaf 14) (.leaf 58))))))))))))
theorem a123 : audit atlas n123 155 2097051=true := by decide +kernel
def n124 : Tree := (.fork 8 ((.fork 10 (.leaf 7) ((.fork 11 (.leaf 7) ((.fork 12 (.leaf 7) ((.fork 15 (.leaf 7) (.leaf 174))))))))) ((.fork 10 ((.fork 11 (.leaf 7) ((.fork 12 (.leaf 7) ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) (.leaf 76))))))))) ((.fork 11 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 17 (.leaf 7) (.leaf 149))))))) ((.fork 12 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 17 (.leaf 7) (.leaf 72))))))) ((.fork 13 ((.fork 15 (.leaf 7) (.leaf 41))) ((.fork 9 (.leaf 174) (.leaf 138))))))))))))
theorem a124 : audit atlas n124 219 2097115=true := by decide +kernel
def n125 := Tree.fork 6 n123 n124
theorem a125 : audit atlas n125 155 2097115=true := by
  change (audit atlas n123 155 2097051 && audit atlas n124 219 2097115 && _) = true
  rw [a123,a124]
  decide
def n126 := Tree.fork 7 n122 n125
theorem a126 : audit atlas n126 27 2097115=true := by
  change (audit atlas n122 27 2096987 && audit atlas n125 155 2097115 && _) = true
  rw [a122,a125]
  decide
def n127 : Tree := (.fork 8 (.leaf 4) ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 61))))))))))))
theorem a127 : audit atlas n127 59 2096955=true := by decide +kernel
def n128 : Tree := (.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) (.leaf 90))))))))))
theorem a128 : audit atlas n128 187 2096827=true := by decide +kernel
def n129 : Tree := (.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 84))))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 163))))))) ((.fork 12 ((.fork 14 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 43))))))) ((.fork 13 ((.fork 14 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 13))))) ((.fork 14 ((.fork 16 (.leaf 4) (.leaf 84))) ((.fork 9 (.leaf 90) (.leaf 5))))))))))))
theorem a129 : audit atlas n129 443 2097083=true := by decide +kernel
def n130 := Tree.fork 8 n128 n129
theorem a130 : audit atlas n130 187 2097083=true := by
  change (audit atlas n128 187 2096827 && audit atlas n129 443 2097083 && _) = true
  rw [a128,a129]
  decide
def n131 := Tree.fork 7 n127 n130
theorem a131 : audit atlas n131 59 2097083=true := by
  change (audit atlas n127 59 2096955 && audit atlas n130 187 2097083 && _) = true
  rw [a127,a130]
  decide
def n132 : Tree := (.fork 8 ((.fork 9 (.leaf 4) ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 12 (.leaf 7) (.leaf 20))))))))))))) ((.fork 9 ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 161))))))))) ((.fork 10 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 167))))) ((.fork 11 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 44))))) ((.fork 14 ((.fork 18 (.leaf 4) (.leaf 167))) ((.fork 12 ((.fork 13 (.leaf 7) (.leaf 91))) (.leaf 20))))))))))))
theorem a132 : audit atlas n132 123 2097019=true := by decide +kernel
def n133 : Tree := (.fork 9 ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) (.leaf 140))))))))) ((.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 153))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 47))))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 30))) ((.fork 13 (.leaf 52) ((.fork 14 (.leaf 95) (.leaf 52))))))))))))
theorem a133 : audit atlas n133 251 2096891=true := by decide +kernel
def n134 : Tree := (.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 139))))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 49))))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 72))) ((.fork 13 ((.fork 14 (.leaf 4) (.leaf 13))) ((.fork 14 (.leaf 78) (.leaf 25))))))))))
theorem a134 : audit atlas n134 507 2096635=true := by decide +kernel
def n135 : Tree := (.fork 10 ((.fork 12 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 146))))) ((.fork 11 ((.fork 13 (.leaf 7) (.leaf 9))) ((.fork 13 (.leaf 1) (.leaf 167))))))) ((.fork 11 ((.fork 12 ((.fork 18 (.leaf 4) (.leaf 44))) (.leaf 44))) ((.fork 12 ((.fork 14 ((.fork 18 (.leaf 4) (.leaf 44))) ((.fork 13 (.leaf 13) (.leaf 6))))) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 44) (.leaf 13))))))))))
theorem a135 : audit atlas n135 1019 2097147=true := by decide +kernel
def n136 := Tree.fork 9 n134 n135
theorem a136 : audit atlas n136 507 2097147=true := by
  change (audit atlas n134 507 2096635 && audit atlas n135 1019 2097147 && _) = true
  rw [a134,a135]
  decide
def n137 := Tree.fork 8 n133 n136
theorem a137 : audit atlas n137 251 2097147=true := by
  change (audit atlas n133 251 2096891 && audit atlas n136 507 2097147 && _) = true
  rw [a133,a136]
  decide
def n138 := Tree.fork 7 n132 n137
theorem a138 : audit atlas n138 123 2097147=true := by
  change (audit atlas n132 123 2097019 && audit atlas n137 251 2097147 && _) = true
  rw [a132,a137]
  decide
def n139 := Tree.fork 6 n131 n138
theorem a139 : audit atlas n139 59 2097147=true := by
  change (audit atlas n131 59 2097083 && audit atlas n138 123 2097147 && _) = true
  rw [a131,a138]
  decide
def n140 := Tree.fork 5 n126 n139
theorem a140 : audit atlas n140 27 2097147=true := by
  change (audit atlas n126 27 2097115 && audit atlas n139 59 2097147 && _) = true
  rw [a126,a139]
  decide
def n141 := Tree.fork 4 n121 n140
theorem a141 : audit atlas n141 11 2097147=true := by
  change (audit atlas n121 11 2097131 && audit atlas n140 27 2097147 && _) = true
  rw [a121,a140]
  decide
def n142 := Tree.fork 3 n114 n141
theorem a142 : audit atlas n142 3 2097147=true := by
  change (audit atlas n114 3 2097139 && audit atlas n141 11 2097147 && _) = true
  rw [a114,a141]
  decide
def n143 : Tree := (.fork 7 (.leaf 97) ((.fork 8 (.leaf 97) ((.fork 11 (.leaf 97) ((.fork 12 (.leaf 97) ((.fork 14 (.leaf 97) ((.fork 19 (.leaf 97) ((.fork 20 (.leaf 97) (.leaf 134))))))))))))))
theorem a143 : audit atlas n143 7 2097095=true := by decide +kernel
def n144 : Tree := (.fork 7 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 93))))))))))))
theorem a144 : audit atlas n144 39 2097063=true := by decide +kernel
def n145 : Tree := (.fork 9 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 8 (.leaf 7) ((.fork 10 (.leaf 23) (.leaf 40))))))))))))
theorem a145 : audit atlas n145 103 2096999=true := by decide +kernel
def n146 : Tree := (.fork 9 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 93))))))))))) ((.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 40))))))) ((.fork 13 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 122))))) ((.fork 15 ((.fork 16 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 69))))) ((.fork 16 ((.fork 17 (.leaf 4) (.leaf 75))) ((.fork 17 ((.fork 19 (.leaf 4) (.leaf 22))) ((.fork 8 (.leaf 32) (.leaf 17))))))))))))))
theorem a146 : audit atlas n146 231 2097127=true := by decide +kernel
def n147 := Tree.fork 7 n145 n146
theorem a147 : audit atlas n147 103 2097127=true := by
  change (audit atlas n145 103 2096999 && audit atlas n146 231 2097127 && _) = true
  rw [a145,a146]
  decide
def n148 := Tree.fork 6 n144 n147
theorem a148 : audit atlas n148 39 2097127=true := by
  change (audit atlas n144 39 2097063 && audit atlas n147 103 2097127 && _) = true
  rw [a144,a147]
  decide
def n149 := Tree.fork 5 n143 n148
theorem a149 : audit atlas n149 7 2097127=true := by
  change (audit atlas n143 7 2097095 && audit atlas n148 39 2097127 && _) = true
  rw [a143,a148]
  decide
def n150 : Tree := (.fork 9 (.leaf 97) ((.fork 10 (.leaf 37) ((.fork 11 (.leaf 37) ((.fork 13 (.leaf 37) ((.fork 16 (.leaf 37) ((.fork 17 (.leaf 37) ((.fork 20 (.leaf 37) (.leaf 135))))))))))))))
theorem a150 : audit atlas n150 23 2096983=true := by decide +kernel
def n151 : Tree := (.fork 8 (.leaf 14) ((.fork 9 (.leaf 14) ((.fork 11 (.leaf 14) ((.fork 14 (.leaf 14) ((.fork 15 (.leaf 14) ((.fork 18 (.leaf 14) (.leaf 80))))))))))))
theorem a151 : audit atlas n151 151 2097047=true := by decide +kernel
def n152 : Tree := (.fork 8 ((.fork 10 (.leaf 7) ((.fork 11 (.leaf 7) ((.fork 12 (.leaf 7) ((.fork 15 (.leaf 7) ((.fork 20 (.leaf 7) (.leaf 130))))))))))) ((.fork 10 ((.fork 11 (.leaf 7) ((.fork 12 (.leaf 7) ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 15 (.leaf 7) (.leaf 10))))))))))) ((.fork 11 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 17 (.leaf 7) ((.fork 20 (.leaf 7) (.leaf 16))))))))) ((.fork 12 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) (.leaf 33))))) ((.fork 13 ((.fork 15 (.leaf 7) (.leaf 45))) ((.fork 9 (.leaf 134) (.leaf 54))))))))))))
theorem a152 : audit atlas n152 215 2097111=true := by decide +kernel
def n153 := Tree.fork 6 n151 n152
theorem a153 : audit atlas n153 151 2097111=true := by
  change (audit atlas n151 151 2097047 && audit atlas n152 215 2097111 && _) = true
  rw [a151,a152]
  decide
def n154 := Tree.fork 7 n150 n153
theorem a154 : audit atlas n154 23 2097111=true := by
  change (audit atlas n150 23 2096983 && audit atlas n153 151 2097111 && _) = true
  rw [a150,a153]
  decide
def n155 : Tree := (.fork 8 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) ((.fork 9 (.leaf 123) (.leaf 86))))))))))))
theorem a155 : audit atlas n155 55 2096951=true := by decide +kernel
def n156 : Tree := (.fork 8 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 53))))))))))) ((.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 36))))))))) ((.fork 13 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 45))))))) ((.fork 15 ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 62))))) ((.fork 16 ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 45))))) ((.fork 9 (.leaf 93) ((.fork 10 (.leaf 152) (.leaf 21))))))))))))))
theorem a156 : audit atlas n156 183 2097079=true := by decide +kernel
def n157 := Tree.fork 7 n155 n156
theorem a157 : audit atlas n157 55 2097079=true := by
  change (audit atlas n155 55 2096951 && audit atlas n156 183 2097079 && _) = true
  rw [a155,a156]
  decide
def n158 : Tree := (.fork 8 ((.fork 9 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 89))))))))) ((.fork 9 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 45))))))))) ((.fork 15 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 67))))))) ((.fork 17 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 67))))))) ((.fork 18 ((.fork 19 (.leaf 4) (.leaf 24))) ((.fork 10 ((.fork 13 (.leaf 23) (.leaf 75))) (.leaf 89))))))))))))
theorem a158 : audit atlas n158 119 2097015=true := by decide +kernel
def n159 : Tree := (.fork 9 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 10))))))))))) ((.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 136))))))) ((.fork 13 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 122))))) ((.fork 15 ((.fork 16 (.leaf 4) (.leaf 100))) ((.fork 10 ((.fork 11 (.leaf 7) (.leaf 32))) (.leaf 32))))))))))
theorem a159 : audit atlas n159 247 2096887=true := by decide +kernel
def n160 : Tree := (.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 45))))))) ((.fork 13 ((.fork 15 (.leaf 4) (.leaf 45))) ((.fork 15 ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 49))))) ((.fork 10 (.leaf 10) (.leaf 45))))))))
theorem a160 : audit atlas n160 503 2096631=true := by decide +kernel
def n161 : Tree := (.fork 12 ((.fork 15 ((.fork 18 (.leaf 4) (.leaf 67))) ((.fork 17 ((.fork 18 (.leaf 4) (.leaf 67))) ((.fork 10 (.leaf 75) (.leaf 16))))))) ((.fork 10 ((.fork 11 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 17 (.leaf 7) (.leaf 9))))))) ((.fork 13 (.leaf 1) ((.fork 14 (.leaf 1) (.leaf 10))))))) ((.fork 11 ((.fork 13 ((.fork 19 (.leaf 7) (.leaf 44))) ((.fork 14 (.leaf 3) (.leaf 16))))) ((.fork 13 (.leaf 45) (.leaf 22))))))))
theorem a161 : audit atlas n161 1015 2097143=true := by decide +kernel
def n162 := Tree.fork 9 n160 n161
theorem a162 : audit atlas n162 503 2097143=true := by
  change (audit atlas n160 503 2096631 && audit atlas n161 1015 2097143 && _) = true
  rw [a160,a161]
  decide
def n163 := Tree.fork 8 n159 n162
theorem a163 : audit atlas n163 247 2097143=true := by
  change (audit atlas n159 247 2096887 && audit atlas n162 503 2097143 && _) = true
  rw [a159,a162]
  decide
def n164 := Tree.fork 7 n158 n163
theorem a164 : audit atlas n164 119 2097143=true := by
  change (audit atlas n158 119 2097015 && audit atlas n163 247 2097143 && _) = true
  rw [a158,a163]
  decide
def n165 := Tree.fork 6 n157 n164
theorem a165 : audit atlas n165 55 2097143=true := by
  change (audit atlas n157 55 2097079 && audit atlas n164 119 2097143 && _) = true
  rw [a157,a164]
  decide
def n166 := Tree.fork 5 n154 n165
theorem a166 : audit atlas n166 23 2097143=true := by
  change (audit atlas n154 23 2097111 && audit atlas n165 55 2097143 && _) = true
  rw [a154,a165]
  decide
def n167 := Tree.fork 4 n149 n166
theorem a167 : audit atlas n167 7 2097143=true := by
  change (audit atlas n149 7 2097127 && audit atlas n166 23 2097143 && _) = true
  rw [a149,a166]
  decide
def n168 : Tree := (.fork 7 (.leaf 97) ((.fork 8 (.leaf 14) ((.fork 9 (.leaf 14) ((.fork 11 (.leaf 14) ((.fork 14 (.leaf 14) ((.fork 15 (.leaf 14) (.leaf 187))))))))))))
theorem a168 : audit atlas n168 15 2097039=true := by decide +kernel
def n169 : Tree := (.fork 8 (.leaf 7) ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 132))))))))))))
theorem a169 : audit atlas n169 79 2096975=true := by decide +kernel
def n170 : Tree := (.fork 8 ((.fork 10 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) ((.fork 20 (.leaf 7) ((.fork 9 (.leaf 14) (.leaf 60))))))))))) ((.fork 10 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) (.leaf 155))))))))) ((.fork 13 ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 60))))) ((.fork 14 ((.fork 16 (.leaf 7) (.leaf 170))) ((.fork 16 ((.fork 17 (.leaf 7) (.leaf 134))) ((.fork 9 (.leaf 170) ((.fork 11 (.leaf 109) (.leaf 60))))))))))))))
theorem a170 : audit atlas n170 207 2097103=true := by decide +kernel
def n171 := Tree.fork 7 n169 n170
theorem a171 : audit atlas n171 79 2097103=true := by
  change (audit atlas n169 79 2096975 && audit atlas n170 207 2097103 && _) = true
  rw [a169,a170]
  decide
def n172 := Tree.fork 6 n168 n171
theorem a172 : audit atlas n172 15 2097103=true := by
  change (audit atlas n168 15 2097039 && audit atlas n171 79 2097103 && _) = true
  rw [a168,a171]
  decide
def n173 : Tree := (.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 188))))))))))
theorem a173 : audit atlas n173 47 2096943=true := by decide +kernel
def n174 : Tree := (.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 152))))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 160))))))))) ((.fork 12 ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 51))))))) ((.fork 13 ((.fork 14 (.leaf 4) (.leaf 51))) ((.fork 14 ((.fork 15 (.leaf 4) (.leaf 93))) ((.fork 8 (.leaf 188) (.leaf 51))))))))))))
theorem a174 : audit atlas n174 175 2097071=true := by decide +kernel
def n175 := Tree.fork 7 n173 n174
theorem a175 : audit atlas n175 47 2097071=true := by
  change (audit atlas n173 47 2096943 && audit atlas n174 175 2097071 && _) = true
  rw [a173,a174]
  decide
def n176 : Tree := (.fork 9 ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 79))))))))))) ((.fork 10 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 172))))))) ((.fork 11 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 55))))) ((.fork 14 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 55))))) ((.fork 15 ((.fork 19 (.leaf 4) (.leaf 91))) ((.fork 17 ((.fork 19 (.leaf 4) (.leaf 27))) ((.fork 8 (.leaf 38) (.leaf 8))))))))))))))
theorem a176 : audit atlas n176 111 2097007=true := by decide +kernel
def n177 : Tree := (.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 160))))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) (.leaf 160))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 142))) ((.fork 13 ((.fork 14 (.leaf 4) (.leaf 98))) ((.fork 8 (.leaf 128) (.leaf 50))))))))))
theorem a177 : audit atlas n177 239 2096623=true := by decide +kernel
def n178 : Tree := (.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 75))))))) ((.fork 13 ((.fork 15 (.leaf 4) ((.fork 8 (.leaf 14) (.leaf 1))))) ((.fork 8 ((.fork 16 (.leaf 7) (.leaf 69))) (.leaf 69))))))
theorem a178 : audit atlas n178 751 2096111=true := by decide +kernel
def n179 : Tree := (.fork 11 ((.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 136))))) ((.fork 13 ((.fork 15 (.leaf 4) (.leaf 55))) ((.fork 8 (.leaf 160) (.leaf 148))))))) ((.fork 8 ((.fork 16 ((.fork 19 (.leaf 7) (.leaf 98))) ((.fork 12 (.leaf 38) ((.fork 13 (.leaf 38) (.leaf 69))))))) ((.fork 12 ((.fork 13 (.leaf 27) (.leaf 142))) (.leaf 98))))))
theorem a179 : audit atlas n179 1775 2097135=true := by decide +kernel
def n180 := Tree.fork 10 n178 n179
theorem a180 : audit atlas n180 751 2097135=true := by
  change (audit atlas n178 751 2096111 && audit atlas n179 1775 2097135 && _) = true
  rw [a178,a179]
  decide
def n181 := Tree.fork 9 n177 n180
theorem a181 : audit atlas n181 239 2097135=true := by
  change (audit atlas n177 239 2096623 && audit atlas n180 751 2097135 && _) = true
  rw [a177,a180]
  decide
def n182 := Tree.fork 7 n176 n181
theorem a182 : audit atlas n182 111 2097135=true := by
  change (audit atlas n176 111 2097007 && audit atlas n181 239 2097135 && _) = true
  rw [a176,a181]
  decide
def n183 := Tree.fork 6 n175 n182
theorem a183 : audit atlas n183 47 2097135=true := by
  change (audit atlas n175 47 2097071 && audit atlas n182 111 2097135 && _) = true
  rw [a175,a182]
  decide
def n184 := Tree.fork 5 n172 n183
theorem a184 : audit atlas n184 15 2097135=true := by
  change (audit atlas n172 15 2097103 && audit atlas n183 47 2097135 && _) = true
  rw [a172,a183]
  decide
def n185 : Tree := (.fork 9 (.leaf 97) ((.fork 10 (.leaf 97) ((.fork 12 (.leaf 97) ((.fork 13 (.leaf 97) ((.fork 14 (.leaf 97) ((.fork 19 (.leaf 97) (.leaf 181))))))))))))
theorem a185 : audit atlas n185 31 2096927=true := by decide +kernel
def n186 : Tree := (.fork 8 ((.fork 9 (.leaf 14) ((.fork 14 (.leaf 14) ((.fork 15 (.leaf 14) ((.fork 17 (.leaf 14) ((.fork 18 (.leaf 14) (.leaf 184))))))))))) ((.fork 9 ((.fork 11 (.leaf 14) ((.fork 17 (.leaf 14) ((.fork 19 (.leaf 14) ((.fork 10 (.leaf 23) (.leaf 88))))))))) ((.fork 11 ((.fork 14 (.leaf 14) ((.fork 15 (.leaf 14) ((.fork 17 (.leaf 14) ((.fork 18 (.leaf 14) (.leaf 58))))))))) ((.fork 14 ((.fork 17 (.leaf 14) (.leaf 88))) ((.fork 15 ((.fork 17 (.leaf 14) (.leaf 88))) ((.fork 10 (.leaf 187) ((.fork 12 (.leaf 80) (.leaf 51))))))))))))))
theorem a186 : audit atlas n186 159 2097055=true := by decide +kernel
def n187 := Tree.fork 7 n185 n186
theorem a187 : audit atlas n187 31 2097055=true := by
  change (audit atlas n185 31 2096927 && audit atlas n186 159 2097055 && _) = true
  rw [a185,a186]
  decide
def n188 : Tree := (.fork 11 (.leaf 7) ((.fork 12 (.leaf 7) ((.fork 15 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 164))))))))))
theorem a188 : audit atlas n188 95 2096735=true := by decide +kernel
def n189 : Tree := (.fork 11 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) (.leaf 48))))))))) ((.fork 12 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) (.leaf 71))))))))) ((.fork 13 ((.fork 15 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 12))))))) ((.fork 14 ((.fork 15 (.leaf 7) (.leaf 77))) ((.fork 15 ((.fork 16 (.leaf 7) (.leaf 48))) ((.fork 9 (.leaf 179) (.leaf 8))))))))))))
theorem a189 : audit atlas n189 351 2096991=true := by decide +kernel
def n190 := Tree.fork 8 n188 n189
theorem a190 : audit atlas n190 95 2096991=true := by
  change (audit atlas n188 95 2096735 && audit atlas n189 351 2096991 && _) = true
  rw [a188,a189]
  decide
def n191 : Tree := (.fork 10 ((.fork 11 (.leaf 7) ((.fork 12 (.leaf 7) ((.fork 15 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 12))))))))))) ((.fork 11 ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) ((.fork 20 (.leaf 7) (.leaf 118))))))) ((.fork 12 ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 82))))) ((.fork 15 ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 60))))) ((.fork 9 (.leaf 174) (.leaf 138))))))))))
theorem a191 : audit atlas n191 223 2096863=true := by decide +kernel
def n192 : Tree := (.fork 11 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) ((.fork 16 (.leaf 7) ((.fork 17 (.leaf 7) (.leaf 71))))))))) ((.fork 12 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) (.leaf 71))))) ((.fork 9 ((.fork 17 (.leaf 14) (.leaf 179))) ((.fork 13 (.leaf 1) (.leaf 138))))))))
theorem a192 : audit atlas n192 479 2096095=true := by decide +kernel
def n193 : Tree := (.fork 11 ((.fork 13 ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) ((.fork 20 (.leaf 7) (.leaf 18))))))) ((.fork 14 ((.fork 16 (.leaf 7) ((.fork 9 (.leaf 23) (.leaf 3))))) ((.fork 9 ((.fork 17 (.leaf 14) (.leaf 101))) (.leaf 101))))))) ((.fork 9 ((.fork 17 ((.fork 20 (.leaf 14) (.leaf 138))) ((.fork 12 ((.fork 15 (.leaf 56) (.leaf 57))) (.leaf 57))))) ((.fork 12 ((.fork 13 ((.fork 16 (.leaf 7) (.leaf 60))) (.leaf 138))) (.leaf 138))))))
theorem a193 : audit atlas n193 1503 2097119=true := by decide +kernel
def n194 := Tree.fork 10 n192 n193
theorem a194 : audit atlas n194 479 2097119=true := by
  change (audit atlas n192 479 2096095 && audit atlas n193 1503 2097119 && _) = true
  rw [a192,a193]
  decide
def n195 := Tree.fork 8 n191 n194
theorem a195 : audit atlas n195 223 2097119=true := by
  change (audit atlas n191 223 2096863 && audit atlas n194 479 2097119 && _) = true
  rw [a191,a194]
  decide
def n196 := Tree.fork 7 n190 n195
theorem a196 : audit atlas n196 95 2097119=true := by
  change (audit atlas n190 95 2096991 && audit atlas n195 223 2097119 && _) = true
  rw [a190,a195]
  decide
def n197 := Tree.fork 6 n187 n196
theorem a197 : audit atlas n197 31 2097119=true := by
  change (audit atlas n187 31 2097055 && audit atlas n196 95 2097119 && _) = true
  rw [a187,a196]
  decide
def n198 : Tree := (.fork 8 ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 151))))))))))) ((.fork 10 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 159))))))))) ((.fork 11 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 159))))) ((.fork 14 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 159))))) ((.fork 15 ((.fork 18 (.leaf 4) (.leaf 126))) ((.fork 17 ((.fork 18 (.leaf 4) (.leaf 126))) ((.fork 9 (.leaf 19) (.leaf 8))))))))))))))
theorem a198 : audit atlas n198 63 2096959=true := by decide +kernel
def n199 : Tree := (.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 177))))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 21))))))))) ((.fork 12 ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 73))))) ((.fork 13 ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 51))))) ((.fork 14 ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 21))))) ((.fork 9 (.leaf 90) (.leaf 5))))))))))))
theorem a199 : audit atlas n199 191 2096831=true := by decide +kernel
def n200 : Tree := (.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 166))))) ((.fork 13 ((.fork 15 (.leaf 4) ((.fork 9 (.leaf 120) (.leaf 1))))) ((.fork 15 ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 69))))) ((.fork 9 (.leaf 166) (.leaf 152))))))))
theorem a200 : audit atlas n200 447 2096063=true := by decide +kernel
def n201 : Tree := (.fork 11 ((.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 18))))))) ((.fork 13 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 21))))) ((.fork 9 ((.fork 16 (.leaf 14) (.leaf 21))) (.leaf 21))))))) ((.fork 12 ((.fork 14 ((.fork 15 (.leaf 4) (.leaf 166))) ((.fork 9 (.leaf 19) (.leaf 144))))) ((.fork 9 ((.fork 13 (.leaf 119) ((.fork 14 (.leaf 88) (.leaf 5))))) ((.fork 13 (.leaf 51) (.leaf 5))))))))
theorem a201 : audit atlas n201 1471 2097087=true := by decide +kernel
def n202 := Tree.fork 10 n200 n201
theorem a202 : audit atlas n202 447 2097087=true := by
  change (audit atlas n200 447 2096063 && audit atlas n201 1471 2097087 && _) = true
  rw [a200,a201]
  decide
def n203 := Tree.fork 8 n199 n202
theorem a203 : audit atlas n203 191 2097087=true := by
  change (audit atlas n199 191 2096831 && audit atlas n202 447 2097087 && _) = true
  rw [a199,a202]
  decide
def n204 := Tree.fork 7 n198 n203
theorem a204 : audit atlas n204 63 2097087=true := by
  change (audit atlas n198 63 2096959 && audit atlas n203 191 2097087 && _) = true
  rw [a198,a203]
  decide
def n205 : Tree := (.fork 9 ((.fork 10 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 46))))))))) ((.fork 10 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 172))))))) ((.fork 11 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 136))))) ((.fork 14 ((.fork 15 (.leaf 4) (.leaf 89))) ((.fork 12 (.leaf 68) (.leaf 176))))))))))
theorem a205 : audit atlas n205 127 2096767=true := by decide +kernel
def n206 : Tree := (.fork 10 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 141))))))) ((.fork 11 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 18))))))) ((.fork 14 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 45))))) ((.fork 12 ((.fork 13 (.leaf 0) (.leaf 79))) ((.fork 13 (.leaf 46) (.leaf 8))))))))))
theorem a206 : audit atlas n206 383 2096511=true := by decide +kernel
def n207 : Tree := (.fork 10 ((.fork 15 ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 96))))) ((.fork 11 ((.fork 12 (.leaf 37) (.leaf 178))) ((.fork 12 ((.fork 13 (.leaf 1) (.leaf 167))) (.leaf 1))))))) ((.fork 11 ((.fork 15 ((.fork 18 (.leaf 4) ((.fork 12 (.leaf 56) (.leaf 3))))) ((.fork 12 (.leaf 147) (.leaf 55))))) ((.fork 12 ((.fork 13 ((.fork 16 (.leaf 7) ((.fork 14 (.leaf 29) (.leaf 0))))) ((.fork 14 (.leaf 67) (.leaf 6))))) ((.fork 13 ((.fork 14 (.leaf 1) (.leaf 8))) (.leaf 8))))))))
theorem a207 : audit atlas n207 895 2097023=true := by decide +kernel
def n208 := Tree.fork 9 n206 n207
theorem a208 : audit atlas n208 383 2097023=true := by
  change (audit atlas n206 383 2096511 && audit atlas n207 895 2097023 && _) = true
  rw [a206,a207]
  decide
def n209 := Tree.fork 8 n205 n208
theorem a209 : audit atlas n209 127 2097023=true := by
  change (audit atlas n205 127 2096767 && audit atlas n208 383 2097023 && _) = true
  rw [a205,a208]
  decide
def n210 : Tree := (.fork 10 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 70))))))) ((.fork 11 ((.fork 12 (.leaf 4) ((.fork 13 (.leaf 4) (.leaf 160))))) ((.fork 12 ((.fork 14 (.leaf 4) ((.fork 13 (.leaf 0) (.leaf 142))))) ((.fork 13 (.leaf 99) ((.fork 14 (.leaf 70) (.leaf 99))))))))))
theorem a210 : audit atlas n210 255 2096383=true := by decide +kernel
def n211 : Tree := (.fork 10 ((.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 11))))) ((.fork 11 ((.fork 16 (.leaf 7) ((.fork 18 (.leaf 7) (.leaf 11))))) ((.fork 13 (.leaf 1) ((.fork 14 (.leaf 1) ((.fork 15 (.leaf 69) (.leaf 1))))))))))) ((.fork 11 ((.fork 12 (.leaf 136) ((.fork 13 ((.fork 15 (.leaf 4) (.leaf 122))) (.leaf 47))))) ((.fork 12 ((.fork 13 ((.fork 14 (.leaf 56) (.leaf 30))) (.leaf 136))) ((.fork 13 ((.fork 14 (.leaf 1) (.leaf 52))) ((.fork 14 (.leaf 32) (.leaf 15))))))))))
theorem a211 : audit atlas n211 767 2096895=true := by decide +kernel
def n212 := Tree.fork 9 n210 n211
theorem a212 : audit atlas n212 255 2096895=true := by
  change (audit atlas n210 255 2096383 && audit atlas n211 767 2096895 && _) = true
  rw [a210,a211]
  decide
def n213 : Tree := (.fork 10 ((.fork 12 ((.fork 15 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 166))))) ((.fork 11 ((.fork 13 (.leaf 7) ((.fork 14 (.leaf 7) (.leaf 102))))) ((.fork 13 (.leaf 1) (.leaf 139))))))) ((.fork 11 ((.fork 12 ((.fork 15 (.leaf 4) (.leaf 18))) ((.fork 13 ((.fork 15 (.leaf 4) (.leaf 18))) ((.fork 14 (.leaf 3) ((.fork 15 (.leaf 3) (.leaf 108))))))))) ((.fork 12 ((.fork 13 (.leaf 0) (.leaf 142))) ((.fork 13 (.leaf 45) ((.fork 14 (.leaf 45) (.leaf 50))))))))))
theorem a213 : audit atlas n213 511 2096639=true := by decide +kernel
def n214 : Tree := (.fork 10 ((.fork 11 ((.fork 12 ((.fork 14 (.leaf 14) ((.fork 13 (.leaf 11) (.leaf 146))))) ((.fork 13 (.leaf 1) ((.fork 14 (.leaf 1) (.leaf 9))))))) ((.fork 12 ((.fork 13 (.leaf 1) ((.fork 14 (.leaf 1) (.leaf 6))))) (.leaf 1))))) ((.fork 11 ((.fork 12 ((.fork 13 ((.fork 14 (.leaf 18) ((.fork 15 (.leaf 0) (.leaf 11))))) (.leaf 136))) ((.fork 13 (.leaf 44) (.leaf 3))))) ((.fork 12 ((.fork 13 ((.fork 14 (.leaf 1) (.leaf 0))) (.leaf 6))) ((.fork 13 (.leaf 1) (.leaf 138))))))))
theorem a214 : audit atlas n214 1023 2097151=true := by decide +kernel
def n215 := Tree.fork 9 n213 n214
theorem a215 : audit atlas n215 511 2097151=true := by
  change (audit atlas n213 511 2096639 && audit atlas n214 1023 2097151 && _) = true
  rw [a213,a214]
  decide
def n216 := Tree.fork 8 n212 n215
theorem a216 : audit atlas n216 255 2097151=true := by
  change (audit atlas n212 255 2096895 && audit atlas n215 511 2097151 && _) = true
  rw [a212,a215]
  decide
def n217 := Tree.fork 7 n209 n216
theorem a217 : audit atlas n217 127 2097151=true := by
  change (audit atlas n209 127 2097023 && audit atlas n216 255 2097151 && _) = true
  rw [a209,a216]
  decide
def n218 := Tree.fork 6 n204 n217
theorem a218 : audit atlas n218 63 2097151=true := by
  change (audit atlas n204 63 2097087 && audit atlas n217 127 2097151 && _) = true
  rw [a204,a217]
  decide
def n219 := Tree.fork 5 n197 n218
theorem a219 : audit atlas n219 31 2097151=true := by
  change (audit atlas n197 31 2097119 && audit atlas n218 63 2097151 && _) = true
  rw [a197,a218]
  decide
def n220 := Tree.fork 4 n184 n219
theorem a220 : audit atlas n220 15 2097151=true := by
  change (audit atlas n184 15 2097135 && audit atlas n219 31 2097151 && _) = true
  rw [a184,a219]
  decide
def n221 := Tree.fork 3 n167 n220
theorem a221 : audit atlas n221 7 2097151=true := by
  change (audit atlas n167 7 2097143 && audit atlas n220 15 2097151 && _) = true
  rw [a167,a220]
  decide
def n222 := Tree.fork 2 n142 n221
theorem a222 : audit atlas n222 3 2097151=true := by
  change (audit atlas n142 3 2097147 && audit atlas n221 7 2097151 && _) = true
  rw [a142,a221]
  decide
def n223 := Tree.fork 1 n103 n222
theorem a223 : audit atlas n223 1 2097151=true := by
  change (audit atlas n103 1 2097149 && audit atlas n222 3 2097151 && _) = true
  rw [a103,a222]
  decide
def n224 := Tree.fork 0 n56 n223
theorem a224 : audit atlas n224 0 2097151=true := by
  change (audit atlas n56 0 2097150 && audit atlas n223 1 2097151 && _) = true
  rw [a56,a223]
  decide
theorem exhaustive (x : Bits) : Covered atlas x := works atlas n224 0 2097151 a224 x ⟨fun i e=>by simp at e,fun i _=>(by decide +kernel : ∀v : Fin 21,(2097151 : Nat).testBit v.val=true) i⟩
end Points
namespace Lines
def atlas : Array Panel := #[
  ⟨1369,1224700,872450,[1],6⟩,
  ⟨2437,128,1,[1179680,524806,20552,41232,330752],5⟩,
  ⟨2738,352251,1744900,[],6⟩,
  ⟨4157,1712062,385088,[1],6⟩,
  ⟨4874,256,0,[262211,1049612,41104,82464,661504],5⟩,
  ⟨5476,704502,1392649,[],6⟩,
  ⟨8314,1326975,770176,[],6⟩,
  ⟨9507,1488882,608268,[1],6⟩,
  ⟨9748,512,0,[524422,2073,82208,164928,1323008],5⟩,
  ⟨10952,1409004,688147,[],6⟩,
  ⟨12359,1981414,115736,[1],6⟩,
  ⟨16628,556799,1540352,[],6⟩,
  ⟨19014,880615,1216536,[],6⟩,
  ⟨19496,1024,0,[1048844,4146,164416,329856,548865],5⟩,
  ⟨20681,1736172,360978,[1],6⟩,
  ⟨21904,720857,1376294,[],6⟩,
  ⟨24718,1865679,231472,[],6⟩,
  ⟨31233,2064288,32862,[1],6⟩,
  ⟨33256,1113598,983553,[],6⟩,
  ⟨33969,1236730,860420,[1],6⟩,
  ⟨36355,1560546,536604,[1],6⟩,
  ⟨38028,1761230,335921,[],6⟩,
  ⟨38992,2048,0,[537,8292,328832,659712,1097730],5⟩,
  ⟨41362,1375195,721956,[],6⟩,
  ⟨43808,1441714,655437,[],6⟩,
  ⟨49436,1634207,462944,[],6⟩,
  ⟨50245,1765094,332056,[1],6⟩,
  ⟨53537,1768882,328268,[1],6⟩,
  ⟨62466,2031427,65724,[],6⟩,
  ⟨66512,130045,1967106,[],6⟩,
  ⟨67209,1300460,796690,[1],6⟩,
  ⟨67938,376311,1720840,[],6⟩,
  ⟨72710,1023943,1073208,[],6⟩,
  ⟨76056,1425309,671842,[],6⟩,
  ⟨76865,1556196,540954,[1],6⟩,
  ⟨77984,4096,0,[1074,16584,657664,1319424,98309],5⟩,
  ⟨81939,1,0,[1179808,262466,2584,549888,102404],5⟩,
  ⟨82724,653239,1443912,[],6⟩,
  ⟨87616,786277,1310874,[],6⟩,
  ⟨98872,1171263,925888,[],6⟩,
  ⟨100490,1433039,664112,[],6⟩,
  ⟨102917,1825702,271448,[1],6⟩,
  ⟨107074,1440615,656536,[],6⟩,
  ⟨124932,1965703,131448,[],6⟩,
  ⟨133024,260090,1837061,[],6⟩,
  ⟨133195,1519086,578064,[1],6⟩,
  ⟨134418,503771,1593380,[],6⟩,
  ⟨135876,752622,1344529,[],6⟩,
  ⟨139907,1537002,560148,[1],6⟩,
  ⟨141361,1523386,573764,[1],6⟩,
  ⟨145420,2047886,49265,[],6⟩,
  ⟨147981,1796014,301136,[1],6⟩,
  ⟨152112,753467,1343684,[],6⟩,
  ⟨153730,1015243,1081908,[],6⟩,
  ⟨155968,8192,0,[2148,33168,1315328,541697,196618],5⟩,
  ⟨163878,2,0,[262465,524932,5168,1099776,204808],5⟩,
  ⟨164625,1305530,791620,[1],6⟩,
  ⟨165448,1306478,790673,[],6⟩,
  ⟨175232,1572554,524597,[],6⟩,
  ⟨196905,1291710,805440,[1],6⟩,
  ⟨197744,245375,1851776,[],6⟩,
  ⟨200980,768927,1328224,[],6⟩,
  ⟨205834,1554255,542896,[],6⟩,
  ⟨214148,784079,1313072,[],6⟩,
  ⟨229569,1308910,788240,[1],6⟩,
  ⟨249864,1834255,262896,[],6⟩,
  ⟨262315,1463806,633344,[1],6⟩,
  ⟨264729,1527740,569410,[1],6⟩,
  ⟨266048,520180,1576971,[],6⟩,
  ⟨266390,941023,1156128,[],6⟩,
  ⟨268836,1007542,1089609,[],6⟩,
  ⟨270545,1473276,623874,[1],6⟩,
  ⟨271752,1505244,591907,[],6⟩,
  ⟨279814,976855,1120296,[],6⟩,
  ⟨282722,949623,1147528,[],6⟩,
  ⟨286757,1996470,100680,[1],6⟩,
  ⟨290840,1998621,98530,[],6⟩,
  ⟨295235,1501686,595464,[1],6⟩,
  ⟨295962,1494879,602272,[],6⟩,
  ⟨304224,1506934,590217,[],6⟩,
  ⟨307460,2030486,66665,[],6⟩,
  ⟨311936,16384,0,[4296,66336,533505,1083394,393236],5⟩,
  ⟨327756,4,0,[524930,1049864,10336,102401,409616],5⟩,
  ⟨329250,513911,1583240,[],6⟩,
  ⟨330896,515805,1581346,[],6⟩,
  ⟨336641,1569716,527434,[1],6⟩,
  ⟨350464,1047957,1049194,[],6⟩,
  ⟨362529,1563830,533320,[1],6⟩,
  ⟨393810,486271,1610880,[],6⟩,
  ⟨395488,490750,1606401,[],6⟩,
  ⟨398337,131072,1,[1048736,34368,530688,73738,278548],5⟩,
  ⟨401960,1537854,559297,[],6⟩,
  ⟨411668,1011359,1085792,[],6⟩,
  ⟨428296,1568158,528993,[],6⟩,
  ⟨459138,520671,1576480,[],6⟩,
  ⟨499728,1571359,525792,[],6⟩,
  ⟨524630,830463,1266688,[],6⟩,
  ⟨524897,32,1,[1179776,5138,10308,82688,819208],5⟩,
  ⟨525327,2000878,96272,[1],6⟩,
  ⟨529458,958331,1138820,[],6⟩,
  ⟨532096,1040360,1056791,[],6⟩,
  ⟨532780,1882046,215105,[],6⟩,
  ⟨536849,2014136,83014,[1],6⟩,
  ⟨537672,2015084,82067,[],6⟩,
  ⟨541090,849403,1247748,[],6⟩,
  ⟨543504,913337,1183814,[],6⟩,
  ⟨550017,2029288,67862,[1],6⟩,
  ⟨559628,1953710,143441,[],6⟩,
  ⟨561283,2021866,75284,[1],6⟩,
  ⟨565444,1899246,197905,[],6⟩,
  ⟨573514,1895791,201360,[],6⟩,
  ⟨581680,1900091,197060,[],6⟩,
  ⟨590470,906223,1190928,[],6⟩,
  ⟨591924,892607,1204544,[],6⟩,
  ⟨595977,2071980,25170,[1],6⟩,
  ⟨608448,916717,1180434,[],6⟩,
  ⟨614920,1963821,133330,[],6⟩,
  ⟨623872,32768,0,[8592,132672,1067010,69637,786472],5⟩,
  ⟨655512,8,0,[1049860,2577,20672,204802,819232],5⟩,
  ⟨658500,1027822,1069329,[],6⟩,
  ⟨661792,1031610,1065541,[],6⟩,
  ⟨673282,1042283,1054868,[],6⟩,
  ⟨700928,2095914,1237,[],6⟩,
  ⟨706561,2092202,4948,[1],6⟩,
  ⟨725058,1030511,1066640,[],6⟩,
  ⟨729093,2077358,19792,[1],6⟩,
  ⟨787620,972542,1124609,[],6⟩,
  ⟨790976,981500,1115651,[],6⟩,
  ⟨796674,262144,0,[323,68736,1061376,147476,557096],5⟩,
  ⟨803081,2024892,72258,[1],6⟩,
  ⟨803920,978557,1118594,[],6⟩,
  ⟨819221,2017982,79168,[1],6⟩,
  ⟨823336,2022718,74433,[],6⟩,
  ⟨856592,1039165,1057986,[],6⟩,
  ⟨918276,1041342,1055809,[],6⟩,
  ⟨999456,1045567,1051584,[],6⟩,
  ⟨1049260,1660926,436225,[],6⟩,
  ⟨1049794,64,0,[262403,10276,20616,165376,1638416],5⟩,
  ⟨1050654,1904607,192544,[],6⟩,
  ⟨1053329,1793016,304134,[1],6⟩,
  ⟨1054755,2039282,57868,[1],6⟩,
  ⟨1058916,1916662,180489,[],6⟩,
  ⟨1064192,2080720,16431,[],6⟩,
  ⟨1065560,1666941,430210,[],6⟩,
  ⟨1066753,1828848,268302,[1],6⟩,
  ⟨1073698,1931123,166028,[],6⟩,
  ⟨1075344,1933017,164134,[],6⟩,
  ⟨1082180,1698806,398345,[],6⟩,
  ⟨1087008,1826674,270477,[],6⟩,
  ⟨1089545,1048576,1,[131232,1292,274944,51202,589904],5⟩,
  ⟨1100034,1961427,135724,[],6⟩,
  ⟨1115173,1808118,289032,[1],6⟩,
  ⟨1118529,1817076,280074,[1],6⟩,
  ⟨1119256,1810269,286882,[],6⟩,
  ⟨1122566,1946583,150568,[],6⟩,
  ⟨1130888,1701341,395810,[],6⟩,
  ⟨1147028,1694431,402720,[],6⟩,
  ⟨1163360,1703031,394120,[],6⟩,
  ⟨1179733,1780478,316672,[1],6⟩,
  ⟨1180940,1812446,284705,[],6⟩,
  ⟨1183848,1785214,311937,[],6⟩,
  ⟨1191954,2046811,50340,[],6⟩,
  ⟨1196193,1799418,297732,[1],6⟩,
  ⟨1216896,1833434,263717,[],6⟩,
  ⟨1229840,1830491,266660,[],6⟩,
  ⟨1247744,65536,0,[17184,265344,36869,139274,1572944],5⟩,
  ⟨1311024,16,0,[2569,5154,41344,409604,1638464],5⟩,
  ⟨1311239,2049014,48136,[1],6⟩,
  ⟨1317000,2055644,41507,[],6⟩,
  ⟨1323584,2063220,33931,[],6⟩,
  ⟨1329217,2059508,37642,[1],6⟩,
  ⟨1346564,2084566,12585,[],6⟩,
  ⟨1401856,2094677,2474,[],6⟩,
  ⟨1413122,2087255,9896,[],6⟩,
  ⟨1450116,2061022,36129,[],6⟩,
  ⟨1458186,2057567,39584,[],6⟩,
  ⟨1575240,1945084,152067,[],6⟩,
  ⟨1575953,2068216,28934,[1],6⟩,
  ⟨1581952,1963000,134151,[],6⟩,
  ⟨1593348,524288,0,[646,137472,25601,294952,1114192],5⟩,
  ⟨1606162,1952635,144516,[],6⟩,
  ⟨1607840,1957114,140037,[],6⟩,
  ⟨1638442,1938815,158336,[],6⟩,
  ⟨1646672,1948285,148866,[],6⟩,
  ⟨1704195,2073082,24068,[1],6⟩,
  ⟨1713184,2078330,18821,[],6⟩,
  ⟨1836552,2082684,14467,[],6⟩,
  ⟨1900673,2085116,12034,[1],6⟩,
  ⟨1998912,2091134,6017,[],6⟩
]
def n0 : Tree := (.fork 5 ((.fork 8 (.leaf 179) (.leaf 4))) ((.fork 8 ((.fork 3 (.leaf 97) ((.fork 7 (.leaf 97) ((.fork 15 (.leaf 97) ((.fork 17 (.leaf 97) ((.fork 18 (.leaf 97) ((.fork 19 (.leaf 97) (.leaf 179))))))))))))) ((.fork 9 (.leaf 4) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 1 (.leaf 17) (.leaf 122))))))))))))))))))))
theorem a0 : audit atlas n0 0 2097130=true := by decide +kernel
def n1 : Tree := (.fork 6 (.leaf 166) ((.fork 7 (.leaf 166) ((.fork 8 (.leaf 166) ((.fork 13 (.leaf 166) ((.fork 9 (.leaf 54) ((.fork 12 (.leaf 54) ((.fork 15 (.leaf 54) ((.fork 18 (.leaf 54) ((.fork 20 (.leaf 54) (.leaf 142))))))))))))))))))
theorem a1 : audit atlas n1 16 2097144=true := by decide +kernel
def n2 : Tree := (.fork 5 (.leaf 55) ((.fork 10 (.leaf 55) ((.fork 11 (.leaf 55) ((.fork 12 (.leaf 55) ((.fork 14 (.leaf 55) ((.fork 15 (.leaf 55) ((.fork 20 (.leaf 55) ((.fork 6 (.leaf 24) (.leaf 148))))))))))))))))
theorem a2 : audit atlas n2 18 2097138=true := by decide +kernel
def n3 : Tree := (.fork 11 (.leaf 55) ((.fork 13 (.leaf 55) ((.fork 14 (.leaf 55) ((.fork 15 (.leaf 55) ((.fork 16 (.leaf 55) ((.fork 17 (.leaf 55) ((.fork 20 (.leaf 55) (.leaf 163))))))))))))))
theorem a3 : audit atlas n3 26 2097114=true := by decide +kernel
def n4 : Tree := (.fork 11 (.leaf 55) ((.fork 8 (.leaf 22) ((.fork 12 (.leaf 22) ((.fork 14 (.leaf 22) ((.fork 15 (.leaf 22) ((.fork 17 (.leaf 22) ((.fork 19 (.leaf 22) (.leaf 108))))))))))))))
theorem a4 : audit atlas n4 58 2096122=true := by decide +kernel
def n5 : Tree := (.fork 7 (.leaf 13) ((.fork 11 (.leaf 13) ((.fork 12 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 18 (.leaf 13) (.leaf 49))))))))))
theorem a5 : audit atlas n5 1082 2097082=true := by decide +kernel
def n6 : Tree := (.fork 7 ((.fork 9 (.leaf 13) ((.fork 12 (.leaf 13) ((.fork 15 (.leaf 13) ((.fork 17 (.leaf 13) (.leaf 185))))))))) ((.fork 9 ((.fork 11 (.leaf 13) ((.fork 12 (.leaf 13) ((.fork 16 (.leaf 13) (.leaf 181))))))) ((.fork 8 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 15 (.leaf 8) (.leaf 19))))))) ((.fork 11 ((.fork 13 (.leaf 4) (.leaf 44))) ((.fork 12 ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 0) (.leaf 44))))) ((.fork 13 (.leaf 2) (.leaf 44))))))))))))
theorem a6 : audit atlas n6 1146 2097146=true := by decide +kernel
def n7 := Tree.fork 6 n5 n6
theorem a7 : audit atlas n7 1082 2097146=true := by
  change (audit atlas n5 1082 2097082 && audit atlas n6 1146 2097146 && _) = true
  rw [a5,a6]
  decide
def n8 := Tree.fork 10 n4 n7
theorem a8 : audit atlas n8 58 2097146=true := by
  change (audit atlas n4 58 2096122 && audit atlas n7 1082 2097146 && _) = true
  rw [a4,a7]
  decide
def n9 := Tree.fork 5 n3 n8
theorem a9 : audit atlas n9 26 2097146=true := by
  change (audit atlas n3 26 2097114 && audit atlas n8 58 2097146 && _) = true
  rw [a3,a8]
  decide
def n10 := Tree.fork 3 n2 n9
theorem a10 : audit atlas n10 18 2097146=true := by
  change (audit atlas n2 18 2097138 && audit atlas n9 26 2097146 && _) = true
  rw [a2,a9]
  decide
def n11 := Tree.fork 1 n1 n10
theorem a11 : audit atlas n11 16 2097146=true := by
  change (audit atlas n1 16 2097144 && audit atlas n10 18 2097146 && _) = true
  rw [a1,a10]
  decide
def n12 := Tree.fork 4 n0 n11
theorem a12 : audit atlas n12 0 2097146=true := by
  change (audit atlas n0 0 2097130 && audit atlas n11 16 2097146 && _) = true
  rw [a0,a11]
  decide
def n13 : Tree := (.fork 4 (.leaf 82) ((.fork 5 (.leaf 82) ((.fork 6 (.leaf 82) ((.fork 11 (.leaf 82) ((.fork 13 (.leaf 82) ((.fork 14 (.leaf 82) ((.fork 8 (.leaf 81) ((.fork 9 (.leaf 81) ((.fork 7 (.leaf 169) (.leaf 68))))))))))))))))))
theorem a13 : audit atlas n13 4 2097140=true := by decide +kernel
def n14 : Tree := (.fork 5 (.leaf 82) ((.fork 6 (.leaf 82) ((.fork 8 (.leaf 82) ((.fork 10 (.leaf 82) ((.fork 11 (.leaf 82) ((.fork 13 (.leaf 82) ((.fork 9 (.leaf 54) ((.fork 7 (.leaf 103) (.leaf 9))))))))))))))))
theorem a14 : audit atlas n14 12 2097132=true := by decide +kernel
def n15 : Tree := (.fork 8 (.leaf 82) ((.fork 10 (.leaf 82) ((.fork 14 (.leaf 82) ((.fork 6 (.leaf 81) ((.fork 7 (.leaf 81) ((.fork 12 (.leaf 81) ((.fork 9 (.leaf 168) (.leaf 72))))))))))))))
theorem a15 : audit atlas n15 28 2097116=true := by decide +kernel
def n16 : Tree := (.fork 8 (.leaf 82) ((.fork 10 (.leaf 82) ((.fork 7 (.leaf 13) ((.fork 11 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 18 (.leaf 13) (.leaf 67))))))))))))
theorem a16 : audit atlas n16 60 2097084=true := by decide +kernel
def n17 : Tree := (.fork 11 (.leaf 82) ((.fork 7 (.leaf 22) ((.fork 10 (.leaf 22) ((.fork 9 (.leaf 13) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) (.leaf 71))))))))))))
theorem a17 : audit atlas n17 124 2096892=true := by decide +kernel
def n18 : Tree := (.fork 10 ((.fork 11 (.leaf 82) ((.fork 12 (.leaf 22) ((.fork 13 (.leaf 22) ((.fork 17 (.leaf 22) (.leaf 127))))))))) ((.fork 7 ((.fork 9 (.leaf 13) ((.fork 15 (.leaf 13) ((.fork 17 (.leaf 13) (.leaf 186))))))) ((.fork 9 ((.fork 11 (.leaf 13) ((.fork 16 (.leaf 13) (.leaf 176))))) ((.fork 11 ((.fork 15 (.leaf 13) ((.fork 12 (.leaf 0) (.leaf 30))))) ((.fork 12 (.leaf 0) ((.fork 13 ((.fork 14 (.leaf 0) (.leaf 9))) (.leaf 0))))))))))))
theorem a18 : audit atlas n18 380 2097148=true := by decide +kernel
def n19 := Tree.fork 8 n17 n18
theorem a19 : audit atlas n19 124 2097148=true := by
  change (audit atlas n17 124 2096892 && audit atlas n18 380 2097148 && _) = true
  rw [a17,a18]
  decide
def n20 := Tree.fork 6 n16 n19
theorem a20 : audit atlas n20 60 2097148=true := by
  change (audit atlas n16 60 2097084 && audit atlas n19 124 2097148 && _) = true
  rw [a16,a19]
  decide
def n21 := Tree.fork 5 n15 n20
theorem a21 : audit atlas n21 28 2097148=true := by
  change (audit atlas n15 28 2097116 && audit atlas n20 60 2097148 && _) = true
  rw [a15,a20]
  decide
def n22 := Tree.fork 4 n14 n21
theorem a22 : audit atlas n22 12 2097148=true := by
  change (audit atlas n14 12 2097132 && audit atlas n21 28 2097148 && _) = true
  rw [a14,a21]
  decide
def n23 := Tree.fork 3 n13 n22
theorem a23 : audit atlas n23 4 2097148=true := by
  change (audit atlas n13 4 2097140 && audit atlas n22 12 2097148 && _) = true
  rw [a13,a22]
  decide
def n24 : Tree := (.fork 7 (.leaf 55) ((.fork 9 (.leaf 55) ((.fork 11 (.leaf 55) ((.fork 14 (.leaf 55) ((.fork 15 (.leaf 55) ((.fork 19 (.leaf 55) ((.fork 20 (.leaf 55) ((.fork 5 (.leaf 81) (.leaf 26))))))))))))))))
theorem a24 : audit atlas n24 6 2097126=true := by decide +kernel
def n25 : Tree := (.fork 7 (.leaf 55) ((.fork 9 (.leaf 55) ((.fork 11 (.leaf 55) ((.fork 14 (.leaf 55) ((.fork 15 (.leaf 55) ((.fork 19 (.leaf 55) ((.fork 20 (.leaf 55) (.leaf 80))))))))))))))
theorem a25 : audit atlas n25 22 2097110=true := by decide +kernel
def n26 : Tree := (.fork 10 (.leaf 55) ((.fork 6 (.leaf 13) ((.fork 9 (.leaf 13) ((.fork 12 (.leaf 13) ((.fork 15 (.leaf 13) ((.fork 17 (.leaf 13) (.leaf 79))))))))))))
theorem a26 : audit atlas n26 54 2097014=true := by decide +kernel
def n27 : Tree := (.fork 9 ((.fork 10 (.leaf 55) ((.fork 11 (.leaf 13) ((.fork 12 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 18 (.leaf 13) (.leaf 87))))))))))) ((.fork 10 ((.fork 11 (.leaf 55) ((.fork 14 (.leaf 55) ((.fork 15 (.leaf 55) ((.fork 19 (.leaf 55) (.leaf 147))))))))) ((.fork 6 ((.fork 11 (.leaf 13) ((.fork 12 (.leaf 13) ((.fork 16 (.leaf 13) (.leaf 70))))))) ((.fork 11 ((.fork 12 (.leaf 13) ((.fork 15 (.leaf 13) (.leaf 151))))) ((.fork 8 ((.fork 12 ((.fork 15 (.leaf 8) (.leaf 26))) (.leaf 141))) ((.fork 12 ((.fork 13 (.leaf 4) (.leaf 5))) (.leaf 5))))))))))))
theorem a27 : audit atlas n27 182 2097142=true := by decide +kernel
def n28 := Tree.fork 7 n26 n27
theorem a28 : audit atlas n28 54 2097142=true := by
  change (audit atlas n26 54 2097014 && audit atlas n27 182 2097142 && _) = true
  rw [a26,a27]
  decide
def n29 := Tree.fork 5 n25 n28
theorem a29 : audit atlas n29 22 2097142=true := by
  change (audit atlas n25 22 2097110 && audit atlas n28 54 2097142 && _) = true
  rw [a25,a28]
  decide
def n30 := Tree.fork 4 n24 n29
theorem a30 : audit atlas n30 6 2097142=true := by
  change (audit atlas n24 6 2097126 && audit atlas n29 22 2097142 && _) = true
  rw [a24,a29]
  decide
def n31 : Tree := (.fork 11 (.leaf 55) ((.fork 13 (.leaf 55) ((.fork 14 (.leaf 55) ((.fork 15 (.leaf 55) ((.fork 16 (.leaf 55) ((.fork 17 (.leaf 55) ((.fork 20 (.leaf 55) (.leaf 57))))))))))))))
theorem a31 : audit atlas n31 14 2097006=true := by decide +kernel
def n32 : Tree := (.fork 11 (.leaf 55) ((.fork 13 (.leaf 55) ((.fork 5 (.leaf 54) ((.fork 6 (.leaf 54) ((.fork 16 (.leaf 54) ((.fork 8 (.leaf 64) (.leaf 45))))))))))))
theorem a32 : audit atlas n32 142 2096622=true := by decide +kernel
def n33 : Tree := (.fork 13 (.leaf 55) ((.fork 12 (.leaf 54) ((.fork 6 (.leaf 35) ((.fork 14 (.leaf 35) ((.fork 18 (.leaf 35) ((.fork 5 (.leaf 16) (.leaf 48))))))))))))
theorem a33 : audit atlas n33 654 2095086=true := by decide +kernel
def n34 : Tree := (.fork 13 ((.fork 14 (.leaf 55) ((.fork 15 (.leaf 55) ((.fork 19 (.leaf 55) ((.fork 5 (.leaf 21) (.leaf 107))))))))) ((.fork 5 ((.fork 12 (.leaf 54) ((.fork 16 (.leaf 54) ((.fork 6 (.leaf 50) ((.fork 8 (.leaf 58) (.leaf 47))))))))) ((.fork 6 ((.fork 12 (.leaf 54) ((.fork 8 (.leaf 35) ((.fork 17 (.leaf 35) (.leaf 47))))))) ((.fork 8 ((.fork 19 (.leaf 82) (.leaf 109))) ((.fork 10 (.leaf 47) ((.fork 12 (.leaf 45) (.leaf 9))))))))))))
theorem a34 : audit atlas n34 2702 2097134=true := by decide +kernel
def n35 := Tree.fork 11 n33 n34
theorem a35 : audit atlas n35 654 2097134=true := by
  change (audit atlas n33 654 2095086 && audit atlas n34 2702 2097134 && _) = true
  rw [a33,a34]
  decide
def n36 := Tree.fork 9 n32 n35
theorem a36 : audit atlas n36 142 2097134=true := by
  change (audit atlas n32 142 2096622 && audit atlas n35 654 2097134 && _) = true
  rw [a32,a35]
  decide
def n37 := Tree.fork 7 n31 n36
theorem a37 : audit atlas n37 14 2097134=true := by
  change (audit atlas n31 14 2097006 && audit atlas n36 142 2097134 && _) = true
  rw [a31,a36]
  decide
def n38 : Tree := (.fork 11 (.leaf 55) ((.fork 8 (.leaf 22) ((.fork 10 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 132))))))))))))))
theorem a38 : audit atlas n38 30 2096990=true := by decide +kernel
def n39 : Tree := (.fork 11 (.leaf 55) ((.fork 13 (.leaf 55) ((.fork 8 (.leaf 54) ((.fork 15 (.leaf 54) ((.fork 16 (.leaf 54) (.leaf 93))))))))))
theorem a39 : audit atlas n39 158 2096606=true := by decide +kernel
def n40 : Tree := (.fork 6 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) ((.fork 19 (.leaf 8) ((.fork 20 (.leaf 8) (.leaf 50))))))))))) ((.fork 10 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) (.leaf 174))))))) ((.fork 12 ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) (.leaf 159))))) ((.fork 13 ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) (.leaf 21))))) ((.fork 15 ((.fork 18 (.leaf 8) (.leaf 174))) ((.fork 8 ((.fork 11 (.leaf 13) (.leaf 58))) (.leaf 72))))))))))))
theorem a40 : audit atlas n40 670 2097118=true := by decide +kernel
def n41 := Tree.fork 9 n39 n40
theorem a41 : audit atlas n41 158 2097118=true := by
  change (audit atlas n39 158 2096606 && audit atlas n40 670 2097118 && _) = true
  rw [a39,a40]
  decide
def n42 := Tree.fork 7 n38 n41
theorem a42 : audit atlas n42 30 2097118=true := by
  change (audit atlas n38 30 2096990 && audit atlas n41 158 2097118 && _) = true
  rw [a38,a41]
  decide
def n43 : Tree := (.fork 11 (.leaf 55) ((.fork 13 (.leaf 55) ((.fork 14 (.leaf 55) ((.fork 15 (.leaf 55) ((.fork 16 (.leaf 55) (.leaf 188))))))))))
theorem a43 : audit atlas n43 62 2095998=true := by decide +kernel
def n44 : Tree := (.fork 6 ((.fork 8 (.leaf 13) ((.fork 12 (.leaf 13) ((.fork 20 (.leaf 13) ((.fork 9 (.leaf 132) (.leaf 91))))))))) ((.fork 8 ((.fork 9 (.leaf 13) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 15 (.leaf 8) (.leaf 60))))))))) ((.fork 9 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) (.leaf 160))))) ((.fork 11 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 91))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 57))) ((.fork 13 ((.fork 14 (.leaf 3) (.leaf 39))) (.leaf 6))))))))))))
theorem a44 : audit atlas n44 1086 2097022=true := by decide +kernel
def n45 := Tree.fork 10 n43 n44
theorem a45 : audit atlas n45 62 2097022=true := by
  change (audit atlas n43 62 2095998 && audit atlas n44 1086 2097022 && _) = true
  rw [a43,a44]
  decide
def n46 : Tree := (.fork 10 ((.fork 11 (.leaf 55) ((.fork 13 (.leaf 55) ((.fork 14 (.leaf 55) ((.fork 15 (.leaf 55) ((.fork 6 (.leaf 82) (.leaf 18))))))))))) ((.fork 8 ((.fork 11 (.leaf 13) ((.fork 12 (.leaf 13) ((.fork 16 (.leaf 13) (.leaf 89))))))) ((.fork 11 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 59))))) ((.fork 12 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 18))))) ((.fork 6 ((.fork 13 (.leaf 3) (.leaf 18))) (.leaf 18))))))))))
theorem a46 : audit atlas n46 190 2096638=true := by decide +kernel
def n47 : Tree := (.fork 8 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) ((.fork 19 (.leaf 8) (.leaf 75))))))))) ((.fork 12 ((.fork 14 (.leaf 8) ((.fork 16 (.leaf 8) (.leaf 134))))) ((.fork 10 ((.fork 11 (.leaf 35) ((.fork 13 (.leaf 3) ((.fork 14 (.leaf 3) (.leaf 47))))))) ((.fork 11 (.leaf 101) (.leaf 3))))))))
theorem a47 : audit atlas n47 702 2097086=true := by decide +kernel
def n48 : Tree := (.fork 10 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) (.leaf 71))))))) ((.fork 12 ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) (.leaf 119))))) ((.fork 11 (.leaf 126) ((.fork 13 (.leaf 19) (.leaf 11))))))))
theorem a48 : audit atlas n48 766 2096894=true := by decide +kernel
def n49 : Tree := (.fork 10 ((.fork 11 ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) (.leaf 134))))) ((.fork 12 ((.fork 13 (.leaf 4) (.leaf 96))) ((.fork 13 ((.fork 14 (.leaf 3) (.leaf 47))) (.leaf 47))))))) ((.fork 11 ((.fork 12 ((.fork 15 (.leaf 13) (.leaf 98))) (.leaf 136))) ((.fork 12 ((.fork 13 ((.fork 14 (.leaf 0) (.leaf 67))) (.leaf 0))) ((.fork 13 (.leaf 3) (.leaf 5))))))))
theorem a49 : audit atlas n49 1022 2097150=true := by decide +kernel
def n50 := Tree.fork 8 n48 n49
theorem a50 : audit atlas n50 766 2097150=true := by
  change (audit atlas n48 766 2096894 && audit atlas n49 1022 2097150 && _) = true
  rw [a48,a49]
  decide
def n51 := Tree.fork 6 n47 n50
theorem a51 : audit atlas n51 702 2097150=true := by
  change (audit atlas n47 702 2097086 && audit atlas n50 766 2097150 && _) = true
  rw [a47,a50]
  decide
def n52 := Tree.fork 9 n46 n51
theorem a52 : audit atlas n52 190 2097150=true := by
  change (audit atlas n46 190 2096638 && audit atlas n51 702 2097150 && _) = true
  rw [a46,a51]
  decide
def n53 := Tree.fork 7 n45 n52
theorem a53 : audit atlas n53 62 2097150=true := by
  change (audit atlas n45 62 2097022 && audit atlas n52 190 2097150 && _) = true
  rw [a45,a52]
  decide
def n54 := Tree.fork 5 n42 n53
theorem a54 : audit atlas n54 30 2097150=true := by
  change (audit atlas n42 30 2097118 && audit atlas n53 62 2097150 && _) = true
  rw [a42,a53]
  decide
def n55 := Tree.fork 4 n37 n54
theorem a55 : audit atlas n55 14 2097150=true := by
  change (audit atlas n37 14 2097134 && audit atlas n54 30 2097150 && _) = true
  rw [a37,a54]
  decide
def n56 := Tree.fork 3 n30 n55
theorem a56 : audit atlas n56 6 2097150=true := by
  change (audit atlas n30 6 2097142 && audit atlas n55 14 2097150 && _) = true
  rw [a30,a55]
  decide
def n57 := Tree.fork 1 n23 n56
theorem a57 : audit atlas n57 4 2097150=true := by
  change (audit atlas n23 4 2097148 && audit atlas n56 6 2097150 && _) = true
  rw [a23,a56]
  decide
def n58 := Tree.fork 2 n12 n57
theorem a58 : audit atlas n58 0 2097150=true := by
  change (audit atlas n12 0 2097146 && audit atlas n57 4 2097150 && _) = true
  rw [a12,a57]
  decide
def n59 : Tree := (.fork 5 (.leaf 36) ((.fork 7 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 20 (.leaf 36) ((.fork 4 ((.fork 6 (.leaf 17) (.leaf 137))) ((.fork 6 (.leaf 166) (.leaf 144))))))))))))))))))))
theorem a59 : audit atlas n59 1 2097137=true := by decide +kernel
def n60 : Tree := (.fork 5 (.leaf 36) ((.fork 7 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 20 (.leaf 36) ((.fork 6 (.leaf 118) (.leaf 106))))))))))))))))))
theorem a60 : audit atlas n60 9 2097129=true := by decide +kernel
def n61 : Tree := (.fork 9 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 11 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 6 (.leaf 81) (.leaf 15))))))))))))))
theorem a61 : audit atlas n61 25 2097113=true := by decide +kernel
def n62 : Tree := (.fork 9 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 6 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 15 (.leaf 13) ((.fork 17 (.leaf 13) (.leaf 130))))))))))))))
theorem a62 : audit atlas n62 57 2097017=true := by decide +kernel
def n63 : Tree := (.fork 10 (.leaf 36) ((.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 18 (.leaf 13) (.leaf 105))))))))))))
theorem a63 : audit atlas n63 185 2096633=true := by decide +kernel
def n64 : Tree := (.fork 10 ((.fork 11 (.leaf 36) ((.fork 8 (.leaf 22) ((.fork 12 (.leaf 22) ((.fork 17 (.leaf 22) ((.fork 19 (.leaf 22) (.leaf 102))))))))))) ((.fork 6 ((.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 105))))))) ((.fork 11 ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 15 (.leaf 13) ((.fork 17 (.leaf 13) (.leaf 15))))))))) ((.fork 13 ((.fork 15 (.leaf 13) ((.fork 16 (.leaf 13) (.leaf 177))))) ((.fork 14 ((.fork 15 (.leaf 13) ((.fork 8 (.leaf 54) (.leaf 0))))) ((.fork 8 (.leaf 146) (.leaf 15))))))))))))
theorem a64 : audit atlas n64 697 2097145=true := by decide +kernel
def n65 := Tree.fork 9 n63 n64
theorem a65 : audit atlas n65 185 2097145=true := by
  change (audit atlas n63 185 2096633 && audit atlas n64 697 2097145 && _) = true
  rw [a63,a64]
  decide
def n66 := Tree.fork 7 n62 n65
theorem a66 : audit atlas n66 57 2097145=true := by
  change (audit atlas n62 57 2097017 && audit atlas n65 185 2097145 && _) = true
  rw [a62,a65]
  decide
def n67 := Tree.fork 5 n61 n66
theorem a67 : audit atlas n67 25 2097145=true := by
  change (audit atlas n61 25 2097113 && audit atlas n66 57 2097145 && _) = true
  rw [a61,a66]
  decide
def n68 := Tree.fork 4 n60 n67
theorem a68 : audit atlas n68 9 2097145=true := by
  change (audit atlas n60 9 2097129 && audit atlas n67 25 2097145 && _) = true
  rw [a60,a67]
  decide
def n69 := Tree.fork 3 n59 n68
theorem a69 : audit atlas n69 1 2097145=true := by
  change (audit atlas n59 1 2097137 && audit atlas n68 9 2097145 && _) = true
  rw [a59,a68]
  decide
def n70 : Tree := (.fork 10 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 4 (.leaf 81) (.leaf 86))))))))))))))))
theorem a70 : audit atlas n70 5 2097109=true := by decide +kernel
def n71 : Tree := (.fork 10 (.leaf 36) ((.fork 6 (.leaf 13) ((.fork 9 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 15 (.leaf 13) ((.fork 17 (.leaf 13) (.leaf 38))))))))))))))
theorem a71 : audit atlas n71 37 2097013=true := by decide +kernel
def n72 : Tree := (.fork 12 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 20 (.leaf 36) ((.fork 4 (.leaf 117) ((.fork 6 (.leaf 85) (.leaf 152))))))))))))))
theorem a72 : audit atlas n72 165 2096117=true := by decide +kernel
def n73 : Tree := (.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 18 (.leaf 13) ((.fork 19 (.leaf 13) (.leaf 86))))))))))))
theorem a73 : audit atlas n73 1189 2097077=true := by decide +kernel
def n74 : Tree := (.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 18 (.leaf 13) (.leaf 115))))))))))
theorem a74 : audit atlas n74 1253 2096629=true := by decide +kernel
def n75 : Tree := (.fork 8 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) (.leaf 34))))))))) ((.fork 4 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 14 (.leaf 4) (.leaf 38))))))) ((.fork 11 ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 37))))))) ((.fork 12 ((.fork 13 (.leaf 4) (.leaf 68))) ((.fork 13 ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 2) (.leaf 29))))) ((.fork 14 (.leaf 5) (.leaf 29))))))))))))
theorem a75 : audit atlas n75 1765 2097141=true := by decide +kernel
def n76 := Tree.fork 9 n74 n75
theorem a76 : audit atlas n76 1253 2097141=true := by
  change (audit atlas n74 1253 2096629 && audit atlas n75 1765 2097141 && _) = true
  rw [a74,a75]
  decide
def n77 := Tree.fork 6 n73 n76
theorem a77 : audit atlas n77 1189 2097141=true := by
  change (audit atlas n73 1189 2097077 && audit atlas n76 1253 2097141 && _) = true
  rw [a73,a76]
  decide
def n78 := Tree.fork 10 n72 n77
theorem a78 : audit atlas n78 165 2097141=true := by
  change (audit atlas n72 165 2096117 && audit atlas n77 1189 2097141 && _) = true
  rw [a72,a77]
  decide
def n79 := Tree.fork 7 n71 n78
theorem a79 : audit atlas n79 37 2097141=true := by
  change (audit atlas n71 37 2097013 && audit atlas n78 165 2097141 && _) = true
  rw [a71,a78]
  decide
def n80 := Tree.fork 5 n70 n79
theorem a80 : audit atlas n80 5 2097141=true := by
  change (audit atlas n70 5 2097109 && audit atlas n79 37 2097141 && _) = true
  rw [a70,a79]
  decide
def n81 : Tree := (.fork 10 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 6 (.leaf 65) (.leaf 63))))))))))))))))
theorem a81 : audit atlas n81 13 2097101=true := by decide +kernel
def n82 : Tree := (.fork 10 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) (.leaf 116))))))))))))
theorem a82 : audit atlas n82 45 2097005=true := by decide +kernel
def n83 : Tree := (.fork 12 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 20 (.leaf 36) ((.fork 6 (.leaf 82) ((.fork 8 (.leaf 64) (.leaf 30))))))))))))))
theorem a83 : audit atlas n83 173 2096109=true := by decide +kernel
def n84 : Tree := (.fork 12 ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 20 (.leaf 36) ((.fork 6 (.leaf 51) (.leaf 14))))))))))))) ((.fork 13 ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 6 (.leaf 114) (.leaf 30))))))))) ((.fork 14 ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 6 (.leaf 54) (.leaf 34))))))))) ((.fork 15 ((.fork 17 (.leaf 36) ((.fork 6 (.leaf 82) (.leaf 14))))) ((.fork 6 ((.fork 9 (.leaf 54) (.leaf 116))) (.leaf 115))))))))))
theorem a84 : audit atlas n84 1197 2097133=true := by decide +kernel
def n85 := Tree.fork 10 n83 n84
theorem a85 : audit atlas n85 173 2097133=true := by
  change (audit atlas n83 173 2096109 && audit atlas n84 1197 2097133 && _) = true
  rw [a83,a84]
  decide
def n86 := Tree.fork 7 n82 n85
theorem a86 : audit atlas n86 45 2097133=true := by
  change (audit atlas n82 45 2097005 && audit atlas n85 173 2097133 && _) = true
  rw [a82,a85]
  decide
def n87 := Tree.fork 5 n81 n86
theorem a87 : audit atlas n87 13 2097133=true := by
  change (audit atlas n81 13 2097101 && audit atlas n86 45 2097133 && _) = true
  rw [a81,a86]
  decide
def n88 : Tree := (.fork 10 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) (.leaf 155))))))))))))
theorem a88 : audit atlas n88 29 2096605=true := by decide +kernel
def n89 : Tree := (.fork 11 (.leaf 8) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) ((.fork 20 (.leaf 8) (.leaf 33))))))))))
theorem a89 : audit atlas n89 541 2097053=true := by decide +kernel
def n90 : Tree := (.fork 10 ((.fork 11 (.leaf 8) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) ((.fork 20 (.leaf 8) (.leaf 183))))))))))) ((.fork 11 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) (.leaf 72))))))))) ((.fork 12 ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) ((.fork 7 (.leaf 22) (.leaf 84))))))) ((.fork 13 ((.fork 15 (.leaf 8) (.leaf 84))) ((.fork 15 ((.fork 18 (.leaf 8) (.leaf 76))) ((.fork 7 (.leaf 153) (.leaf 15))))))))))))
theorem a90 : audit atlas n90 605 2097117=true := by decide +kernel
def n91 := Tree.fork 6 n89 n90
theorem a91 : audit atlas n91 541 2097117=true := by
  change (audit atlas n89 541 2097053 && audit atlas n90 605 2097117 && _) = true
  rw [a89,a90]
  decide
def n92 := Tree.fork 9 n88 n91
theorem a92 : audit atlas n92 29 2097117=true := by
  change (audit atlas n88 29 2096605 && audit atlas n91 541 2097117 && _) = true
  rw [a88,a91]
  decide
def n93 : Tree := (.fork 10 (.leaf 36) ((.fork 8 (.leaf 13) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 76))))))))))))))
theorem a93 : audit atlas n93 61 2096509=true := by decide +kernel
def n94 : Tree := (.fork 10 ((.fork 11 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) (.leaf 133))))))))) ((.fork 6 ((.fork 8 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 19 (.leaf 13) (.leaf 76))))))))) ((.fork 8 ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 130))))) ((.fork 11 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 143))))) ((.fork 12 (.leaf 143) ((.fork 13 (.leaf 153) (.leaf 6))))))))))))
theorem a94 : audit atlas n94 573 2097021=true := by decide +kernel
def n95 := Tree.fork 9 n93 n94
theorem a95 : audit atlas n95 61 2097021=true := by
  change (audit atlas n93 61 2096509 && audit atlas n94 573 2097021 && _) = true
  rw [a93,a94]
  decide
def n96 : Tree := (.fork 12 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 20 (.leaf 36) (.leaf 187))))))))))
theorem a96 : audit atlas n96 189 2095613=true := by decide +kernel
def n97 : Tree := (.fork 8 ((.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 16 (.leaf 13) (.leaf 115))))))))) ((.fork 11 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 129))))))) ((.fork 12 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 176))))) ((.fork 13 ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 114))))) ((.fork 15 ((.fork 17 (.leaf 4) (.leaf 14))) ((.fork 6 (.leaf 33) (.leaf 18))))))))))))
theorem a97 : audit atlas n97 1213 2096637=true := by decide +kernel
def n98 := Tree.fork 10 n96 n97
theorem a98 : audit atlas n98 189 2096637=true := by
  change (audit atlas n96 189 2095613 && audit atlas n97 1213 2096637 && _) = true
  rw [a96,a97]
  decide
def n99 : Tree := (.fork 8 ((.fork 11 (.leaf 8) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) ((.fork 20 (.leaf 8) (.leaf 33))))))))))) ((.fork 11 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 14 (.leaf 8) ((.fork 16 (.leaf 8) (.leaf 29))))))))) ((.fork 12 ((.fork 14 (.leaf 8) ((.fork 16 (.leaf 8) (.leaf 67))))) ((.fork 13 ((.fork 14 (.leaf 8) (.leaf 133))) ((.fork 10 (.leaf 29) (.leaf 33))))))))))
theorem a99 : audit atlas n99 701 2097085=true := by decide +kernel
def n100 : Tree := (.fork 10 ((.fork 11 (.leaf 8) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) (.leaf 29))))))) ((.fork 11 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) (.leaf 60))))))))) ((.fork 12 ((.fork 15 (.leaf 8) (.leaf 130))) ((.fork 13 (.leaf 84) (.leaf 11))))))))
theorem a100 : audit atlas n100 765 2096893=true := by decide +kernel
def n101 : Tree := (.fork 10 ((.fork 11 ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) (.leaf 29))))) ((.fork 12 ((.fork 13 (.leaf 4) (.leaf 29))) (.leaf 29))))) ((.fork 11 ((.fork 13 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 30))))) ((.fork 12 ((.fork 14 (.leaf 0) (.leaf 143))) ((.fork 14 ((.fork 15 (.leaf 4) (.leaf 0))) (.leaf 29))))))) ((.fork 12 ((.fork 13 ((.fork 14 (.leaf 0) (.leaf 67))) (.leaf 0))) ((.fork 13 ((.fork 14 (.leaf 153) (.leaf 2))) (.leaf 29))))))))
theorem a101 : audit atlas n101 1021 2097149=true := by decide +kernel
def n102 := Tree.fork 8 n100 n101
theorem a102 : audit atlas n102 765 2097149=true := by
  change (audit atlas n100 765 2096893 && audit atlas n101 1021 2097149 && _) = true
  rw [a100,a101]
  decide
def n103 := Tree.fork 6 n99 n102
theorem a103 : audit atlas n103 701 2097149=true := by
  change (audit atlas n99 701 2097085 && audit atlas n102 765 2097149 && _) = true
  rw [a99,a102]
  decide
def n104 := Tree.fork 9 n98 n103
theorem a104 : audit atlas n104 189 2097149=true := by
  change (audit atlas n98 189 2096637 && audit atlas n103 701 2097149 && _) = true
  rw [a98,a103]
  decide
def n105 := Tree.fork 7 n95 n104
theorem a105 : audit atlas n105 61 2097149=true := by
  change (audit atlas n95 61 2097021 && audit atlas n104 189 2097149 && _) = true
  rw [a95,a104]
  decide
def n106 := Tree.fork 5 n92 n105
theorem a106 : audit atlas n106 29 2097149=true := by
  change (audit atlas n92 29 2097117 && audit atlas n105 61 2097149 && _) = true
  rw [a92,a105]
  decide
def n107 := Tree.fork 4 n87 n106
theorem a107 : audit atlas n107 13 2097149=true := by
  change (audit atlas n87 13 2097133 && audit atlas n106 29 2097149 && _) = true
  rw [a87,a106]
  decide
def n108 := Tree.fork 3 n80 n107
theorem a108 : audit atlas n108 5 2097149=true := by
  change (audit atlas n80 5 2097141 && audit atlas n107 13 2097149 && _) = true
  rw [a80,a107]
  decide
def n109 := Tree.fork 2 n69 n108
theorem a109 : audit atlas n109 1 2097149=true := by
  change (audit atlas n69 1 2097145 && audit atlas n108 5 2097149 && _) = true
  rw [a69,a108]
  decide
def n110 : Tree := (.fork 6 (.leaf 36) ((.fork 8 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 18 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 4 (.leaf 28) (.leaf 150))))))))))))))))
theorem a110 : audit atlas n110 3 2097107=true := by decide +kernel
def n111 : Tree := (.fork 7 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 20 (.leaf 36) ((.fork 4 (.leaf 55) (.leaf 27))))))))))))))))
theorem a111 : audit atlas n111 35 2097075=true := by decide +kernel
def n112 : Tree := (.fork 8 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 18 (.leaf 36) ((.fork 19 (.leaf 36) (.leaf 145))))))))))))
theorem a112 : audit atlas n112 99 2097011=true := by decide +kernel
def n113 : Tree := (.fork 10 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 20 (.leaf 36) ((.fork 4 (.leaf 26) (.leaf 162))))))))))))))
theorem a113 : audit atlas n113 227 2096883=true := by decide +kernel
def n114 : Tree := (.fork 17 (.leaf 36) ((.fork 18 (.leaf 36) ((.fork 20 (.leaf 36) ((.fork 4 (.leaf 137) ((.fork 9 (.leaf 128) ((.fork 11 (.leaf 7) ((.fork 12 (.leaf 8) (.leaf 7))))))))))))))
theorem a114 : audit atlas n114 483 2096115=true := by decide +kernel
def n115 : Tree := (.fork 13 ((.fork 17 (.leaf 36) ((.fork 18 (.leaf 36) ((.fork 20 (.leaf 36) ((.fork 4 (.leaf 20) (.leaf 140))))))))) ((.fork 14 ((.fork 17 (.leaf 36) ((.fork 18 (.leaf 36) ((.fork 4 (.leaf 54) (.leaf 7))))))) ((.fork 17 ((.fork 18 (.leaf 36) ((.fork 4 (.leaf 12) (.leaf 104))))) ((.fork 18 ((.fork 19 (.leaf 36) ((.fork 4 (.leaf 54) (.leaf 27))))) ((.fork 4 ((.fork 9 (.leaf 53) (.leaf 12))) ((.fork 9 (.leaf 74) (.leaf 7))))))))))))
theorem a115 : audit atlas n115 1507 2097139=true := by decide +kernel
def n116 := Tree.fork 10 n114 n115
theorem a116 : audit atlas n116 483 2097139=true := by
  change (audit atlas n114 483 2096115 && audit atlas n115 1507 2097139 && _) = true
  rw [a114,a115]
  decide
def n117 := Tree.fork 8 n113 n116
theorem a117 : audit atlas n117 227 2097139=true := by
  change (audit atlas n113 227 2096883 && audit atlas n116 483 2097139 && _) = true
  rw [a113,a116]
  decide
def n118 := Tree.fork 7 n112 n117
theorem a118 : audit atlas n118 99 2097139=true := by
  change (audit atlas n112 99 2097011 && audit atlas n117 227 2097139 && _) = true
  rw [a112,a117]
  decide
def n119 := Tree.fork 6 n111 n118
theorem a119 : audit atlas n119 35 2097139=true := by
  change (audit atlas n111 35 2097075 && audit atlas n118 99 2097139 && _) = true
  rw [a111,a118]
  decide
def n120 := Tree.fork 5 n110 n119
theorem a120 : audit atlas n120 3 2097139=true := by
  change (audit atlas n110 3 2097107 && audit atlas n119 35 2097139 && _) = true
  rw [a110,a119]
  decide
def n121 : Tree := (.fork 6 (.leaf 36) ((.fork 8 (.leaf 36) ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 53))))))))))))))
theorem a121 : audit atlas n121 11 2097099=true := by decide +kernel
def n122 : Tree := (.fork 7 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 18 (.leaf 13) (.leaf 123))))))))))))))
theorem a122 : audit atlas n122 43 2097067=true := by decide +kernel
def n123 : Tree := (.fork 8 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 9 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 121))))))))))
theorem a123 : audit atlas n123 107 2097003=true := by decide +kernel
def n124 : Tree := (.fork 10 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 20 (.leaf 36) (.leaf 106))))))))))))
theorem a124 : audit atlas n124 235 2096875=true := by decide +kernel
def n125 : Tree := (.fork 9 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 53))))))))) ((.fork 11 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 48))))))) ((.fork 12 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 10 (.leaf 8) (.leaf 2))))))) ((.fork 10 ((.fork 13 (.leaf 8) ((.fork 14 (.leaf 8) (.leaf 23))))) ((.fork 13 (.leaf 2) ((.fork 14 ((.fork 15 (.leaf 2) (.leaf 46))) (.leaf 2))))))))))))
theorem a125 : audit atlas n125 491 2097131=true := by decide +kernel
def n126 := Tree.fork 8 n124 n125
theorem a126 : audit atlas n126 235 2097131=true := by
  change (audit atlas n124 235 2096875 && audit atlas n125 491 2097131 && _) = true
  rw [a124,a125]
  decide
def n127 := Tree.fork 7 n123 n126
theorem a127 : audit atlas n127 107 2097131=true := by
  change (audit atlas n123 107 2097003 && audit atlas n126 235 2097131 && _) = true
  rw [a123,a126]
  decide
def n128 := Tree.fork 6 n122 n127
theorem a128 : audit atlas n128 43 2097131=true := by
  change (audit atlas n122 43 2097067 && audit atlas n127 107 2097131 && _) = true
  rw [a122,a127]
  decide
def n129 := Tree.fork 5 n121 n128
theorem a129 : audit atlas n129 11 2097131=true := by
  change (audit atlas n121 11 2097099 && audit atlas n128 43 2097131 && _) = true
  rw [a121,a128]
  decide
def n130 : Tree := (.fork 9 (.leaf 36) ((.fork 11 (.leaf 8) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) ((.fork 20 (.leaf 8) ((.fork 7 (.leaf 95) (.leaf 23))))))))))))))
theorem a130 : audit atlas n130 27 2097051=true := by decide +kernel
def n131 : Tree := (.fork 9 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 11 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) (.leaf 164))))))))))
theorem a131 : audit atlas n131 91 2096859=true := by decide +kernel
def n132 : Tree := (.fork 7 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 161))))))))) ((.fork 11 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 9 (.leaf 94) (.leaf 23))))))))) ((.fork 12 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 46))))) ((.fork 13 ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 69))))) ((.fork 9 ((.fork 10 (.leaf 23) (.leaf 53))) (.leaf 23))))))))))
theorem a132 : audit atlas n132 347 2097115=true := by decide +kernel
def n133 := Tree.fork 8 n131 n132
theorem a133 : audit atlas n133 91 2097115=true := by
  change (audit atlas n131 91 2096859 && audit atlas n132 347 2097115 && _) = true
  rw [a131,a132]
  decide
def n134 := Tree.fork 6 n130 n133
theorem a134 : audit atlas n134 27 2097115=true := by
  change (audit atlas n130 27 2097051 && audit atlas n133 91 2097115 && _) = true
  rw [a130,a133]
  decide
def n135 : Tree := (.fork 9 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 12 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 52))))))))))
theorem a135 : audit atlas n135 59 2096955=true := by decide +kernel
def n136 : Tree := (.fork 10 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 19 (.leaf 36) ((.fork 8 (.leaf 123) (.leaf 27))))))))))))
theorem a136 : audit atlas n136 187 2096571=true := by decide +kernel
def n137 : Tree := (.fork 8 ((.fork 11 (.leaf 8) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) (.leaf 49))))))))) ((.fork 11 ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 37))))))))) ((.fork 12 ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) (.leaf 56))))) ((.fork 10 ((.fork 13 (.leaf 35) ((.fork 14 (.leaf 55) (.leaf 23))))) ((.fork 13 (.leaf 2) (.leaf 52))))))))))
theorem a137 : audit atlas n137 699 2097083=true := by decide +kernel
def n138 := Tree.fork 9 n136 n137
theorem a138 : audit atlas n138 187 2097083=true := by
  change (audit atlas n136 187 2096571 && audit atlas n137 699 2097083 && _) = true
  rw [a136,a137]
  decide
def n139 := Tree.fork 7 n135 n138
theorem a139 : audit atlas n139 59 2097083=true := by
  change (audit atlas n135 59 2096955 && audit atlas n138 187 2097083 && _) = true
  rw [a135,a138]
  decide
def n140 : Tree := (.fork 8 ((.fork 9 (.leaf 36) ((.fork 10 (.leaf 36) ((.fork 11 (.leaf 36) ((.fork 14 (.leaf 22) ((.fork 15 (.leaf 22) (.leaf 111))))))))))) ((.fork 9 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 99))))))))) ((.fork 11 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 121))))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 180))) ((.fork 10 ((.fork 13 (.leaf 35) (.leaf 161))) (.leaf 99))))))))))
theorem a140 : audit atlas n140 123 2097019=true := by decide +kernel
def n141 : Tree := (.fork 9 ((.fork 10 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 17 (.leaf 36) (.leaf 162))))))))) ((.fork 10 ((.fork 11 (.leaf 8) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) (.leaf 23))))))))) ((.fork 11 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 15 (.leaf 8) (.leaf 44))))))) ((.fork 12 ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) (.leaf 19))))) ((.fork 13 (.leaf 2) (.leaf 11))))))))))
theorem a141 : audit atlas n141 251 2096891=true := by decide +kernel
def n142 : Tree := (.fork 11 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 104))))) ((.fork 12 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 46))))))) ((.fork 10 ((.fork 14 (.leaf 22) ((.fork 13 (.leaf 2) (.leaf 23))))) ((.fork 13 (.leaf 2) (.leaf 104))))))))
theorem a142 : audit atlas n142 507 2096635=true := by decide +kernel
def n143 : Tree := (.fork 10 ((.fork 11 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 14 (.leaf 8) (.leaf 23))))))) ((.fork 12 ((.fork 14 (.leaf 8) (.leaf 180))) ((.fork 13 (.leaf 2) (.leaf 23))))))) ((.fork 11 ((.fork 12 ((.fork 14 (.leaf 8) ((.fork 13 (.leaf 2) (.leaf 44))))) ((.fork 13 (.leaf 2) (.leaf 44))))) ((.fork 12 ((.fork 13 (.leaf 2) (.leaf 46))) (.leaf 2))))))
theorem a143 : audit atlas n143 1019 2097147=true := by decide +kernel
def n144 := Tree.fork 9 n142 n143
theorem a144 : audit atlas n144 507 2097147=true := by
  change (audit atlas n142 507 2096635 && audit atlas n143 1019 2097147 && _) = true
  rw [a142,a143]
  decide
def n145 := Tree.fork 8 n141 n144
theorem a145 : audit atlas n145 251 2097147=true := by
  change (audit atlas n141 251 2096891 && audit atlas n144 507 2097147 && _) = true
  rw [a141,a144]
  decide
def n146 := Tree.fork 7 n140 n145
theorem a146 : audit atlas n146 123 2097147=true := by
  change (audit atlas n140 123 2097019 && audit atlas n145 251 2097147 && _) = true
  rw [a140,a145]
  decide
def n147 := Tree.fork 6 n139 n146
theorem a147 : audit atlas n147 59 2097147=true := by
  change (audit atlas n139 59 2097083 && audit atlas n146 123 2097147 && _) = true
  rw [a139,a146]
  decide
def n148 := Tree.fork 5 n134 n147
theorem a148 : audit atlas n148 27 2097147=true := by
  change (audit atlas n134 27 2097115 && audit atlas n147 59 2097147 && _) = true
  rw [a134,a147]
  decide
def n149 := Tree.fork 4 n129 n148
theorem a149 : audit atlas n149 11 2097147=true := by
  change (audit atlas n129 11 2097131 && audit atlas n148 27 2097147 && _) = true
  rw [a129,a148]
  decide
def n150 := Tree.fork 3 n120 n149
theorem a150 : audit atlas n150 3 2097147=true := by
  change (audit atlas n120 3 2097139 && audit atlas n149 11 2097147 && _) = true
  rw [a120,a149]
  decide
def n151 : Tree := (.fork 10 (.leaf 36) ((.fork 7 (.leaf 13) ((.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 18 (.leaf 13) (.leaf 43))))))))))))))
theorem a151 : audit atlas n151 7 2097047=true := by decide +kernel
def n152 : Tree := (.fork 10 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 9 (.leaf 35) ((.fork 13 (.leaf 35) ((.fork 15 (.leaf 35) ((.fork 16 (.leaf 35) ((.fork 18 (.leaf 35) (.leaf 43))))))))))))))
theorem a152 : audit atlas n152 71 2096855=true := by decide +kernel
def n153 : Tree := (.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 32))))))))))
theorem a153 : audit atlas n153 327 2097095=true := by decide +kernel
def n154 : Tree := (.fork 7 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 173))))))))) ((.fork 11 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 73))))))) ((.fork 12 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 73))))))) ((.fork 13 ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 32))))) ((.fork 15 ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 69))))) ((.fork 9 (.leaf 31) (.leaf 154))))))))))))
theorem a154 : audit atlas n154 343 2097111=true := by decide +kernel
def n155 := Tree.fork 4 n153 n154
theorem a155 : audit atlas n155 327 2097111=true := by
  change (audit atlas n153 327 2097095 && audit atlas n154 343 2097111 && _) = true
  rw [a153,a154]
  decide
def n156 := Tree.fork 8 n152 n155
theorem a156 : audit atlas n156 71 2097111=true := by
  change (audit atlas n152 71 2096855 && audit atlas n155 327 2097111 && _) = true
  rw [a152,a155]
  decide
def n157 := Tree.fork 6 n151 n156
theorem a157 : audit atlas n157 7 2097111=true := by
  change (audit atlas n151 7 2097047 && audit atlas n156 71 2097111 && _) = true
  rw [a151,a156]
  decide
def n158 : Tree := (.fork 10 (.leaf 36) ((.fork 4 (.leaf 13) ((.fork 12 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 19 (.leaf 13) ((.fork 8 (.leaf 135) (.leaf 37))))))))))))))
theorem a158 : audit atlas n158 39 2096951=true := by decide +kernel
def n159 : Tree := (.fork 12 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 20 (.leaf 36) ((.fork 4 (.leaf 41) ((.fork 8 (.leaf 87) (.leaf 41))))))))))))))
theorem a159 : audit atlas n159 167 2096055=true := by decide +kernel
def n160 : Tree := (.fork 4 ((.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 8 (.leaf 43) (.leaf 12))))))))))) ((.fork 11 ((.fork 12 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 37))))))) ((.fork 12 ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 8 (.leaf 54) (.leaf 12))))))))) ((.fork 13 ((.fork 16 (.leaf 13) ((.fork 18 (.leaf 13) (.leaf 70))))) ((.fork 14 ((.fork 16 (.leaf 13) (.leaf 31))) ((.fork 8 ((.fork 9 (.leaf 54) (.leaf 11))) (.leaf 37))))))))))))
theorem a160 : audit atlas n160 1191 2097079=true := by decide +kernel
def n161 := Tree.fork 10 n159 n160
theorem a161 : audit atlas n161 167 2097079=true := by
  change (audit atlas n159 167 2096055 && audit atlas n160 1191 2097079 && _) = true
  rw [a159,a160]
  decide
def n162 := Tree.fork 7 n158 n161
theorem a162 : audit atlas n162 39 2097079=true := by
  change (audit atlas n158 39 2096951 && audit atlas n161 167 2097079 && _) = true
  rw [a158,a161]
  decide
def n163 : Tree := (.fork 10 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 15 (.leaf 36) (.leaf 157))))))))))
theorem a163 : audit atlas n163 103 2096759=true := by decide +kernel
def n164 : Tree := (.fork 9 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 74))))))))) ((.fork 11 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 83))))))) ((.fork 12 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 12))))))) ((.fork 14 ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 10))))))) ((.fork 4 (.leaf 42) ((.fork 10 (.leaf 42) (.leaf 74))))))))))))
theorem a164 : audit atlas n164 359 2097015=true := by decide +kernel
def n165 := Tree.fork 8 n163 n164
theorem a165 : audit atlas n165 103 2097015=true := by
  change (audit atlas n163 103 2096759 && audit atlas n164 359 2097015 && _) = true
  rw [a163,a164]
  decide
def n166 : Tree := (.fork 12 (.leaf 36) ((.fork 9 (.leaf 35) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) ((.fork 19 (.leaf 8) ((.fork 20 (.leaf 8) (.leaf 10))))))))))))
theorem a166 : audit atlas n166 231 2095863=true := by decide +kernel
def n167 : Tree := (.fork 12 ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 4 (.leaf 26) ((.fork 9 (.leaf 55) (.leaf 26))))))))))) ((.fork 4 ((.fork 9 (.leaf 35) ((.fork 13 (.leaf 35) ((.fork 15 (.leaf 35) ((.fork 11 (.leaf 55) (.leaf 26))))))))) ((.fork 9 ((.fork 15 (.leaf 35) ((.fork 11 (.leaf 55) (.leaf 31))))) ((.fork 13 ((.fork 15 (.leaf 8) (.leaf 151))) ((.fork 11 ((.fork 14 (.leaf 54) (.leaf 11))) (.leaf 11))))))))))
theorem a167 : audit atlas n167 1255 2096887=true := by decide +kernel
def n168 := Tree.fork 10 n166 n167
theorem a168 : audit atlas n168 231 2096887=true := by
  change (audit atlas n166 231 2095863 && audit atlas n167 1255 2096887 && _) = true
  rw [a166,a167]
  decide
def n169 : Tree := (.fork 9 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 10))))))))))) ((.fork 11 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 12))))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 12))) ((.fork 14 ((.fork 17 (.leaf 4) (.leaf 10))) ((.fork 10 (.leaf 42) (.leaf 12))))))))))
theorem a169 : audit atlas n169 487 2097127=true := by decide +kernel
def n170 : Tree := (.fork 11 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 31))))))) ((.fork 12 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 31))))) ((.fork 10 ((.fork 13 ((.fork 17 (.leaf 1) (.leaf 173))) (.leaf 31))) (.leaf 31))))))
theorem a170 : audit atlas n170 503 2096631=true := by decide +kernel
def n171 : Tree := (.fork 11 ((.fork 13 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 83))))) ((.fork 14 ((.fork 15 (.leaf 4) (.leaf 154))) ((.fork 10 ((.fork 12 (.leaf 54) (.leaf 37))) (.leaf 37))))))) ((.fork 12 ((.fork 13 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 12))))) ((.fork 10 (.leaf 96) (.leaf 12))))) ((.fork 10 ((.fork 13 ((.fork 14 (.leaf 8) (.leaf 69))) ((.fork 14 (.leaf 5) (.leaf 29))))) ((.fork 13 ((.fork 14 (.leaf 5) (.leaf 2))) (.leaf 5))))))))
theorem a171 : audit atlas n171 1015 2097143=true := by decide +kernel
def n172 := Tree.fork 9 n170 n171
theorem a172 : audit atlas n172 503 2097143=true := by
  change (audit atlas n170 503 2096631 && audit atlas n171 1015 2097143 && _) = true
  rw [a170,a171]
  decide
def n173 := Tree.fork 4 n169 n172
theorem a173 : audit atlas n173 487 2097143=true := by
  change (audit atlas n169 487 2097127 && audit atlas n172 503 2097143 && _) = true
  rw [a169,a172]
  decide
def n174 := Tree.fork 8 n168 n173
theorem a174 : audit atlas n174 231 2097143=true := by
  change (audit atlas n168 231 2096887 && audit atlas n173 487 2097143 && _) = true
  rw [a168,a173]
  decide
def n175 := Tree.fork 7 n165 n174
theorem a175 : audit atlas n175 103 2097143=true := by
  change (audit atlas n165 103 2097015 && audit atlas n174 231 2097143 && _) = true
  rw [a165,a174]
  decide
def n176 := Tree.fork 6 n162 n175
theorem a176 : audit atlas n176 39 2097143=true := by
  change (audit atlas n162 39 2097079 && audit atlas n175 103 2097143 && _) = true
  rw [a162,a175]
  decide
def n177 := Tree.fork 5 n157 n176
theorem a177 : audit atlas n177 7 2097143=true := by
  change (audit atlas n157 7 2097111 && audit atlas n176 39 2097143 && _) = true
  rw [a157,a176]
  decide
def n178 : Tree := (.fork 10 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) (.leaf 65))))))))))))
theorem a178 : audit atlas n178 15 2097039=true := by decide +kernel
def n179 : Tree := (.fork 10 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 15 (.leaf 36) (.leaf 63))))))))))
theorem a179 : audit atlas n179 79 2096847=true := by decide +kernel
def n180 : Tree := (.fork 10 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 69))))))))))) ((.fork 11 ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) ((.fork 7 (.leaf 62) (.leaf 16))))))) ((.fork 12 ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) ((.fork 7 (.leaf 22) (.leaf 40))))))) ((.fork 17 ((.fork 18 (.leaf 4) (.leaf 40))) ((.fork 18 ((.fork 19 (.leaf 4) (.leaf 21))) ((.fork 7 (.leaf 62) (.leaf 32))))))))))))
theorem a180 : audit atlas n180 335 2097103=true := by decide +kernel
def n181 := Tree.fork 8 n179 n180
theorem a181 : audit atlas n181 79 2097103=true := by
  change (audit atlas n179 79 2096847 && audit atlas n180 335 2097103 && _) = true
  rw [a179,a180]
  decide
def n182 := Tree.fork 6 n178 n181
theorem a182 : audit atlas n182 15 2097103=true := by
  change (audit atlas n178 15 2097039 && audit atlas n181 79 2097103 && _) = true
  rw [a178,a181]
  decide
def n183 : Tree := (.fork 10 (.leaf 36) ((.fork 8 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 19 (.leaf 13) ((.fork 20 (.leaf 13) (.leaf 65))))))))))))
theorem a183 : audit atlas n183 47 2096943=true := by decide +kernel
def n184 : Tree := (.fork 12 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 20 (.leaf 36) (.leaf 125))))))))))
theorem a184 : audit atlas n184 175 2096047=true := by decide +kernel
def n185 : Tree := (.fork 8 ((.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 16 (.leaf 13) ((.fork 18 (.leaf 13) (.leaf 43))))))))))) ((.fork 9 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 19 (.leaf 4) (.leaf 65))))))))) ((.fork 11 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 51))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 107))) ((.fork 13 ((.fork 14 (.leaf 3) (.leaf 39))) ((.fork 14 (.leaf 50) ((.fork 15 (.leaf 9) (.leaf 25))))))))))))))
theorem a185 : audit atlas n185 1199 2097071=true := by decide +kernel
def n186 := Tree.fork 10 n184 n185
theorem a186 : audit atlas n186 175 2097071=true := by
  change (audit atlas n184 175 2096047 && audit atlas n185 1199 2097071 && _) = true
  rw [a184,a185]
  decide
def n187 := Tree.fork 7 n183 n186
theorem a187 : audit atlas n187 47 2097071=true := by
  change (audit atlas n183 47 2096943 && audit atlas n186 175 2097071 && _) = true
  rw [a183,a186]
  decide
def n188 : Tree := (.fork 8 ((.fork 10 (.leaf 36) ((.fork 9 (.leaf 13) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 15 (.leaf 8) (.leaf 60))))))))))) ((.fork 10 ((.fork 12 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) (.leaf 124))))))) ((.fork 9 ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 110))))) ((.fork 12 ((.fork 14 (.leaf 8) ((.fork 15 (.leaf 8) (.leaf 57))))) ((.fork 11 ((.fork 13 (.leaf 35) (.leaf 62))) ((.fork 13 ((.fork 14 (.leaf 6) (.leaf 39))) (.leaf 6))))))))))))
theorem a188 : audit atlas n188 111 2097007=true := by decide +kernel
def n189 : Tree := (.fork 10 ((.fork 12 (.leaf 36) ((.fork 15 (.leaf 36) ((.fork 16 (.leaf 36) ((.fork 17 (.leaf 36) (.leaf 64))))))))) ((.fork 9 ((.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 115))))))) ((.fork 12 ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) (.leaf 119))))) ((.fork 13 ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) (.leaf 63))))) ((.fork 11 (.leaf 63) (.leaf 11))))))))))
theorem a189 : audit atlas n189 239 2096879=true := by decide +kernel
def n190 : Tree := (.fork 10 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 124))))))) ((.fork 11 ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) ((.fork 12 (.leaf 45) (.leaf 16))))))) ((.fork 12 ((.fork 18 (.leaf 4) (.leaf 45))) ((.fork 13 (.leaf 40) ((.fork 14 (.leaf 31) (.leaf 14))))))))))
theorem a190 : audit atlas n190 495 2096623=true := by decide +kernel
def n191 : Tree := (.fork 10 ((.fork 11 ((.fork 14 (.leaf 4) (.leaf 112))) ((.fork 12 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 12))))) ((.fork 13 (.leaf 112) (.leaf 47))))))) ((.fork 11 ((.fork 14 ((.fork 18 (.leaf 4) (.leaf 98))) ((.fork 12 ((.fork 13 (.leaf 81) (.leaf 12))) (.leaf 16))))) ((.fork 12 ((.fork 13 ((.fork 14 (.leaf 22) (.leaf 12))) (.leaf 12))) ((.fork 13 ((.fork 14 (.leaf 32) (.leaf 2))) ((.fork 14 (.leaf 6) (.leaf 9))))))))))
theorem a191 : audit atlas n191 1007 2097135=true := by decide +kernel
def n192 := Tree.fork 9 n190 n191
theorem a192 : audit atlas n192 495 2097135=true := by
  change (audit atlas n190 495 2096623 && audit atlas n191 1007 2097135 && _) = true
  rw [a190,a191]
  decide
def n193 := Tree.fork 8 n189 n192
theorem a193 : audit atlas n193 239 2097135=true := by
  change (audit atlas n189 239 2096879 && audit atlas n192 495 2097135 && _) = true
  rw [a189,a192]
  decide
def n194 := Tree.fork 7 n188 n193
theorem a194 : audit atlas n194 111 2097135=true := by
  change (audit atlas n188 111 2097007 && audit atlas n193 239 2097135 && _) = true
  rw [a188,a193]
  decide
def n195 := Tree.fork 6 n187 n194
theorem a195 : audit atlas n195 47 2097135=true := by
  change (audit atlas n187 47 2097071 && audit atlas n194 111 2097135 && _) = true
  rw [a187,a194]
  decide
def n196 := Tree.fork 5 n182 n195
theorem a196 : audit atlas n196 15 2097135=true := by
  change (audit atlas n182 15 2097103 && audit atlas n195 47 2097135 && _) = true
  rw [a182,a195]
  decide
def n197 : Tree := (.fork 10 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 8 (.leaf 35) ((.fork 11 (.leaf 35) ((.fork 15 (.leaf 35) ((.fork 16 (.leaf 35) (.leaf 65))))))))))))
theorem a197 : audit atlas n197 31 2096543=true := by decide +kernel
def n198 : Tree := (.fork 7 ((.fork 11 (.leaf 8) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) (.leaf 95))))))))) ((.fork 11 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) ((.fork 19 (.leaf 8) ((.fork 20 (.leaf 8) (.leaf 16))))))))))) ((.fork 12 ((.fork 19 (.leaf 8) ((.fork 8 (.leaf 92) (.leaf 25))))) ((.fork 13 ((.fork 19 (.leaf 8) ((.fork 8 (.leaf 35) (.leaf 61))))) ((.fork 8 ((.fork 15 (.leaf 35) (.leaf 61))) (.leaf 61))))))))))
theorem a198 : audit atlas n198 543 2097055=true := by decide +kernel
def n199 := Tree.fork 9 n197 n198
theorem a199 : audit atlas n199 31 2097055=true := by
  change (audit atlas n197 31 2096543 && audit atlas n198 543 2097055 && _) = true
  rw [a197,a198]
  decide
def n200 : Tree := (.fork 9 ((.fork 10 (.leaf 36) ((.fork 7 (.leaf 13) ((.fork 11 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 12 (.leaf 36) (.leaf 11))))))))))))) ((.fork 10 ((.fork 11 (.leaf 36) ((.fork 14 (.leaf 22) ((.fork 15 (.leaf 22) (.leaf 156))))))) ((.fork 7 ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) ((.fork 15 (.leaf 13) (.leaf 164))))))) ((.fork 11 ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 63))))) ((.fork 12 ((.fork 13 (.leaf 36) (.leaf 92))) ((.fork 13 (.leaf 84) (.leaf 11))))))))))))
theorem a200 : audit atlas n200 95 2096863=true := by decide +kernel
def n201 : Tree := (.fork 10 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) ((.fork 18 (.leaf 4) (.leaf 69))))))))) ((.fork 11 ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 175))))) ((.fork 12 ((.fork 18 (.leaf 4) (.leaf 78))) ((.fork 17 ((.fork 18 (.leaf 4) (.leaf 6))) ((.fork 9 ((.fork 13 (.leaf 13) (.leaf 65))) (.leaf 78))))))))))
theorem a201 : audit atlas n201 351 2096991=true := by decide +kernel
def n202 : Tree := (.fork 11 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 94))))) ((.fork 12 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 96))))) ((.fork 9 ((.fork 14 (.leaf 22) (.leaf 69))) (.leaf 69))))))
theorem a202 : audit atlas n202 479 2096095=true := by decide +kernel
def n203 : Tree := (.fork 11 ((.fork 13 ((.fork 18 (.leaf 4) ((.fork 20 (.leaf 4) (.leaf 138))))) ((.fork 15 ((.fork 18 (.leaf 4) (.leaf 16))) ((.fork 9 (.leaf 94) (.leaf 73))))))) ((.fork 9 ((.fork 13 ((.fork 16 (.leaf 13) (.leaf 40))) ((.fork 14 ((.fork 16 (.leaf 13) (.leaf 31))) ((.fork 12 (.leaf 25) (.leaf 18))))))) ((.fork 12 (.leaf 138) ((.fork 13 (.leaf 69) ((.fork 14 (.leaf 6) (.leaf 11))))))))))
theorem a203 : audit atlas n203 1503 2097119=true := by decide +kernel
def n204 := Tree.fork 10 n202 n203
theorem a204 : audit atlas n204 479 2097119=true := by
  change (audit atlas n202 479 2096095 && audit atlas n203 1503 2097119 && _) = true
  rw [a202,a203]
  decide
def n205 := Tree.fork 7 n201 n204
theorem a205 : audit atlas n205 351 2097119=true := by
  change (audit atlas n201 351 2096991 && audit atlas n204 479 2097119 && _) = true
  rw [a201,a204]
  decide
def n206 := Tree.fork 8 n200 n205
theorem a206 : audit atlas n206 95 2097119=true := by
  change (audit atlas n200 95 2096863 && audit atlas n205 351 2097119 && _) = true
  rw [a200,a205]
  decide
def n207 := Tree.fork 6 n199 n206
theorem a207 : audit atlas n207 31 2097119=true := by
  change (audit atlas n199 31 2097055 && audit atlas n206 95 2097119 && _) = true
  rw [a199,a206]
  decide
def n208 : Tree := (.fork 9 ((.fork 10 (.leaf 36) ((.fork 12 (.leaf 36) ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) (.leaf 135))))))))) ((.fork 8 ((.fork 11 (.leaf 8) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) (.leaf 95))))))))) ((.fork 10 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 14 (.leaf 4) (.leaf 39))))))) ((.fork 11 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 39))))) ((.fork 12 ((.fork 14 (.leaf 4) (.leaf 39))) (.leaf 39))))))))))
theorem a208 : audit atlas n208 63 2096959=true := by decide +kernel
def n209 : Tree := (.fork 10 ((.fork 12 (.leaf 36) ((.fork 8 (.leaf 35) ((.fork 11 (.leaf 4) ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 61))))))))))) ((.fork 12 ((.fork 13 (.leaf 36) ((.fork 14 (.leaf 36) ((.fork 17 (.leaf 36) ((.fork 19 (.leaf 36) (.leaf 92))))))))) ((.fork 8 ((.fork 15 (.leaf 35) ((.fork 16 (.leaf 35) (.leaf 113))))) ((.fork 11 ((.fork 13 (.leaf 4) (.leaf 59))) ((.fork 13 ((.fork 14 (.leaf 3) (.leaf 39))) ((.fork 14 (.leaf 31) (.leaf 18))))))))))))
theorem a209 : audit atlas n209 191 2096575=true := by decide +kernel
def n210 : Tree := (.fork 11 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) ((.fork 19 (.leaf 8) (.leaf 75))))))))) ((.fork 12 ((.fork 19 (.leaf 8) ((.fork 10 (.leaf 131) (.leaf 92))))) ((.fork 10 ((.fork 14 (.leaf 22) ((.fork 13 (.leaf 35) (.leaf 11))))) (.leaf 113))))))
theorem a210 : audit atlas n210 703 2096831=true := by decide +kernel
def n211 : Tree := (.fork 10 ((.fork 11 ((.fork 13 (.leaf 4) ((.fork 14 (.leaf 4) (.leaf 134))))) ((.fork 12 ((.fork 13 (.leaf 4) (.leaf 96))) ((.fork 13 ((.fork 14 (.leaf 3) (.leaf 39))) (.leaf 61))))))) ((.fork 11 ((.fork 13 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 37))))) ((.fork 12 ((.fork 14 (.leaf 8) (.leaf 25))) (.leaf 37))))) ((.fork 12 ((.fork 13 ((.fork 14 (.leaf 3) (.leaf 25))) (.leaf 25))) ((.fork 13 (.leaf 3) ((.fork 14 (.leaf 3) (.leaf 11))))))))))
theorem a211 : audit atlas n211 959 2097087=true := by decide +kernel
def n212 := Tree.fork 8 n210 n211
theorem a212 : audit atlas n212 703 2097087=true := by
  change (audit atlas n210 703 2096831 && audit atlas n211 959 2097087 && _) = true
  rw [a210,a211]
  decide
def n213 := Tree.fork 9 n209 n212
theorem a213 : audit atlas n213 191 2097087=true := by
  change (audit atlas n209 191 2096575 && audit atlas n212 703 2097087 && _) = true
  rw [a209,a212]
  decide
def n214 := Tree.fork 7 n208 n213
theorem a214 : audit atlas n214 63 2097087=true := by
  change (audit atlas n208 63 2096959 && audit atlas n213 191 2097087 && _) = true
  rw [a208,a213]
  decide
def n215 : Tree := (.fork 9 ((.fork 10 (.leaf 36) ((.fork 12 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 135))))))))) ((.fork 10 ((.fork 11 (.leaf 8) ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) (.leaf 60))))))) ((.fork 11 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) (.leaf 60))))) ((.fork 12 ((.fork 15 (.leaf 8) (.leaf 60))) (.leaf 60))))))))
theorem a215 : audit atlas n215 127 2096767=true := by decide +kernel
def n216 : Tree := (.fork 10 ((.fork 11 (.leaf 4) ((.fork 12 (.leaf 4) ((.fork 17 (.leaf 4) (.leaf 124))))))) ((.fork 11 ((.fork 18 (.leaf 4) (.leaf 182))) ((.fork 12 ((.fork 18 (.leaf 4) (.leaf 110))) ((.fork 13 (.leaf 182) (.leaf 6))))))))
theorem a216 : audit atlas n216 383 2096511=true := by decide +kernel
def n217 : Tree := (.fork 10 ((.fork 11 ((.fork 14 (.leaf 4) ((.fork 16 (.leaf 4) (.leaf 88))))) ((.fork 12 (.leaf 88) ((.fork 13 ((.fork 14 (.leaf 6) (.leaf 39))) (.leaf 6))))))) ((.fork 11 ((.fork 14 ((.fork 18 (.leaf 4) (.leaf 6))) ((.fork 12 ((.fork 15 (.leaf 8) (.leaf 78))) (.leaf 83))))) ((.fork 12 ((.fork 13 (.leaf 78) (.leaf 6))) (.leaf 6))))))
theorem a217 : audit atlas n217 895 2097023=true := by decide +kernel
def n218 := Tree.fork 9 n216 n217
theorem a218 : audit atlas n218 383 2097023=true := by
  change (audit atlas n216 383 2096511 && audit atlas n217 895 2097023 && _) = true
  rw [a216,a217]
  decide
def n219 := Tree.fork 8 n215 n218
theorem a219 : audit atlas n219 127 2097023=true := by
  change (audit atlas n215 127 2096767 && audit atlas n218 383 2097023 && _) = true
  rw [a215,a218]
  decide
def n220 : Tree := (.fork 10 ((.fork 12 (.leaf 36) ((.fork 14 (.leaf 35) ((.fork 15 (.leaf 35) ((.fork 16 (.leaf 35) (.leaf 64))))))))) ((.fork 11 ((.fork 12 (.leaf 13) ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 11))))))) ((.fork 12 ((.fork 13 (.leaf 13) ((.fork 14 (.leaf 13) (.leaf 11))))) ((.fork 13 ((.fork 14 (.leaf 22) (.leaf 11))) (.leaf 11))))))))
theorem a220 : audit atlas n220 255 2096383=true := by decide +kernel
def n221 : Tree := (.fork 10 ((.fork 11 ((.fork 12 (.leaf 8) ((.fork 13 (.leaf 8) ((.fork 18 (.leaf 8) (.leaf 174))))))) ((.fork 12 ((.fork 19 (.leaf 8) (.leaf 96))) ((.fork 13 (.leaf 156) (.leaf 11))))))) ((.fork 11 ((.fork 12 ((.fork 15 (.leaf 8) ((.fork 17 (.leaf 8) (.leaf 126))))) ((.fork 13 (.leaf 126) (.leaf 11))))) ((.fork 12 ((.fork 13 ((.fork 14 (.leaf 55) (.leaf 11))) (.leaf 11))) (.leaf 11))))))
theorem a221 : audit atlas n221 767 2096895=true := by decide +kernel
def n222 := Tree.fork 9 n220 n221
theorem a222 : audit atlas n222 255 2096895=true := by
  change (audit atlas n220 255 2096383 && audit atlas n221 767 2096895 && _) = true
  rw [a220,a221]
  decide
def n223 : Tree := (.fork 10 ((.fork 11 ((.fork 13 (.leaf 4) ((.fork 15 (.leaf 4) (.leaf 94))))) ((.fork 12 ((.fork 13 (.leaf 4) (.leaf 96))) ((.fork 13 ((.fork 17 (.leaf 4) (.leaf 69))) ((.fork 14 (.leaf 31) (.leaf 18))))))))) ((.fork 11 ((.fork 13 ((.fork 18 (.leaf 4) (.leaf 66))) ((.fork 12 ((.fork 14 (.leaf 13) (.leaf 104))) (.leaf 104))))) ((.fork 12 ((.fork 13 ((.fork 18 (.leaf 4) (.leaf 138))) ((.fork 14 (.leaf 31) (.leaf 18))))) ((.fork 13 ((.fork 14 (.leaf 31) (.leaf 2))) (.leaf 18))))))))
theorem a223 : audit atlas n223 511 2096639=true := by decide +kernel
def n224 : Tree := (.fork 10 ((.fork 11 ((.fork 13 ((.fork 14 (.leaf 4) (.leaf 112))) ((.fork 12 (.leaf 96) ((.fork 14 (.leaf 96) (.leaf 29))))))) ((.fork 12 (.leaf 96) ((.fork 13 (.leaf 69) (.leaf 29))))))) ((.fork 11 ((.fork 12 ((.fork 14 ((.fork 15 (.leaf 8) (.leaf 96))) ((.fork 13 (.leaf 136) (.leaf 73))))) ((.fork 13 (.leaf 136) ((.fork 14 (.leaf 6) (.leaf 11))))))) ((.fork 12 ((.fork 13 (.leaf 138) (.leaf 96))) ((.fork 13 (.leaf 2) (.leaf 6))))))))
theorem a224 : audit atlas n224 1023 2097151=true := by decide +kernel
def n225 := Tree.fork 9 n223 n224
theorem a225 : audit atlas n225 511 2097151=true := by
  change (audit atlas n223 511 2096639 && audit atlas n224 1023 2097151 && _) = true
  rw [a223,a224]
  decide
def n226 := Tree.fork 8 n222 n225
theorem a226 : audit atlas n226 255 2097151=true := by
  change (audit atlas n222 255 2096895 && audit atlas n225 511 2097151 && _) = true
  rw [a222,a225]
  decide
def n227 := Tree.fork 7 n219 n226
theorem a227 : audit atlas n227 127 2097151=true := by
  change (audit atlas n219 127 2097023 && audit atlas n226 255 2097151 && _) = true
  rw [a219,a226]
  decide
def n228 := Tree.fork 6 n214 n227
theorem a228 : audit atlas n228 63 2097151=true := by
  change (audit atlas n214 63 2097087 && audit atlas n227 127 2097151 && _) = true
  rw [a214,a227]
  decide
def n229 := Tree.fork 5 n207 n228
theorem a229 : audit atlas n229 31 2097151=true := by
  change (audit atlas n207 31 2097119 && audit atlas n228 63 2097151 && _) = true
  rw [a207,a228]
  decide
def n230 := Tree.fork 4 n196 n229
theorem a230 : audit atlas n230 15 2097151=true := by
  change (audit atlas n196 15 2097135 && audit atlas n229 31 2097151 && _) = true
  rw [a196,a229]
  decide
def n231 := Tree.fork 3 n177 n230
theorem a231 : audit atlas n231 7 2097151=true := by
  change (audit atlas n177 7 2097143 && audit atlas n230 15 2097151 && _) = true
  rw [a177,a230]
  decide
def n232 := Tree.fork 2 n150 n231
theorem a232 : audit atlas n232 3 2097151=true := by
  change (audit atlas n150 3 2097147 && audit atlas n231 7 2097151 && _) = true
  rw [a150,a231]
  decide
def n233 := Tree.fork 1 n109 n232
theorem a233 : audit atlas n233 1 2097151=true := by
  change (audit atlas n109 1 2097149 && audit atlas n232 3 2097151 && _) = true
  rw [a109,a232]
  decide
def n234 := Tree.fork 0 n58 n233
theorem a234 : audit atlas n234 0 2097151=true := by
  change (audit atlas n58 0 2097150 && audit atlas n233 1 2097151 && _) = true
  rw [a58,a233]
  decide
theorem exhaustive (x : Bits) : Covered atlas x := works atlas n234 0 2097151 a234 x ⟨fun i e=>by simp at e,fun i _=>(by decide +kernel : ∀v : Fin 21,(2097151 : Nat).testBit v.val=true) i⟩
end Lines
end PEqualNP.Outside.L_meta_9743_aux.Interval78
