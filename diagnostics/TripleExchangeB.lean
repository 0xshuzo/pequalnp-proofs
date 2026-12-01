import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9348_exchange
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
abbrev V := Fin 21
abbrev T := Fin 14
abbrev B := Finset V × Finset V
abbrev C := V × V
def board : List Nat := [1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480]
def shore : List Nat := [133137, 1064192, 1073698, 330272, 803081, 4157, 66512, 214148, 270528, 725058, 567820, 1082181, 295962, 1607840]
def opposite : List Nat := [577860, 16431, 166028, 1581128, 72258, 385088, 1967106, 1313072, 623875, 1066640, 131153, 267272, 602272, 140037]

abbrev M (p j : V) := (board.getD p.val 0).testBit j.val
abbrev row (t : T) (p : V) := (shore.getD t.val 0).testBit p.val
abbrev col (t : T) (j : V) := (opposite.getD t.val 0).testBit j.val
abbrev safe (r : B) := ∀ p∈r.1, ∀ j∈r.2, M p j=false
abbrev retained (d : Nat) (x : C) := ∃ t : T, d.testBit t.val=false ∧ row t x.1=true ∧ col t x.2=true
abbrev missed (d : Nat) (x : C) := M x.1 x.2=false ∧ ¬retained d x
abbrev clash (x y : C) := M x.1 y.2=true ∨ M y.1 x.2=true
def extend (d : Nat) : Prop := ∃ U : Fin 3 → B, (∀ t, safe (U t)) ∧ ∀ p j, M p j=false →
  retained d (p,j) ∨ ∃ t, p∈(U t).1 ∧ j∈(U t).2

private theorem colorOf {d n : Nat} (P : Fin n → C) (miss : ∀ i,missed d (P i)) (H : extend d) :
    ∃ f : Fin n → Fin 3, ∀ i j, clash (P i) (P j) → f i≠f j := by
  classical
  obtain ⟨U,good,cover⟩ := H
  have picked (i : Fin n) : ∃ t, (P i).1∈(U t).1 ∧ (P i).2∈(U t).2 :=
    (cover _ _ (miss i).1).resolve_left (miss i).2
  choose f sites using picked
  refine ⟨f,?_⟩
  intro i j clash eq
  have s := sites j
  rw [←eq] at s
  rcases clash with h | h
  · have no := good (f i) _ (sites i).1 _ s.2
    rw [h] at no
    contradiction
  · have no := good (f i) _ s.1 _ (sites i).2
    rw [h] at no
    contradiction

def point (code : Nat) (i : Fin n) : C :=
  let v := (code / 512^i.val) % 512
  (⟨(v / 21) % 21,Nat.mod_lt _ (by decide)⟩,⟨v % 21,Nat.mod_lt _ (by decide)⟩)
abbrev good4 (d code : Nat) := (∀ i : Fin 4, missed d (point code i)) ∧
  ∀ i j : Fin 4, i≠j → clash (point code i) (point code j)

private theorem clique {d code : Nat} (h : good4 d code) : ¬extend d := by
  intro H
  obtain ⟨f,ok⟩ := colorOf (n:=4) (point code) h.1 H
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact ok i j (h.2 i j ne) eq
  have bad := Fintype.card_le_of_injective f inj
  simpa using bad

private def table0 : List (Nat × Nat) := []
private theorem cert0 : table0.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table1 : List (Nat × Nat) := []
private theorem cert1 : table1.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table2 : List (Nat × Nat) := [(7,22572715012)]
private theorem cert2 : table2.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table3 : List (Nat × Nat) := [(11,51230583812), (13,48005401602), (14,51230559236)]
private theorem cert3 : table3.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table4 : List (Nat × Nat) := [(19,28232166404), (21,47932525570), (25,48004628482), (22,28231355396), (26,56571555844), (28,51230559236)]
private theorem cert4 : table4.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table5 : List (Nat × Nat) := [(35,56599294980), (37,47994662402), (41,48004625410), (49,47932534274), (38,34526219268), (42,53491592708), (50,52272623108), (44,51169217540), (52,47930158593), (56,52276557316)]
private theorem cert5 : table5.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table6 : List (Nat × Nat) := [(67,28223253508), (69,48004090882), (73,48004647426), (81,47943024642), (97,47953243650), (70,22570880004), (74,33855416836), (82,28232165892), (98,47947491844), (76,47938030596), (84,47953227265), (100,16531082244), (88,51230583300), (104,51168193028), (112,47953243649)]
private theorem cert6 : table6.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table7 : List (Nat × Nat) := [(131,45812329476), (133,48005925890), (137,48007370242), (145,47998074882), (161,47994138114), (193,48006744578), (134,56565976068), (138,56538193412), (146,51986849284), (162,56536882692), (194,22854524420), (140,51230559236), (148,48005131777), (164,48619080708), (196,47938030596), (152,48005214212), (168,51176861188), (200,16665304580), (176,47994138113), (208,47994183169), (224,15994215940)]
private theorem cert7 : table7.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table8 : List (Nat × Nat) := [(259,51852127236), (261,16935570436), (265,48004668418), (273,24058047492), (289,47952981506), (321,48004144130), (385,47994182658), (262,34527005700), (266,52138407940), (274,52255325188), (290,51853454852), (322,31708462084), (386,22850067972), (268,51230559236), (276,23386934276), (292,50766564356), (324,16933735428), (388,48619867140), (280,47991591945), (296,52142338564), (328,51230583300), (392,52154923012), (304,50962166276), (336,24058046980), (400,23393795076), (352,50765539844), (416,50812743172), (448,16933740036)]
private theorem cert8 : table8.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table9 : List (Nat × Nat) := [(515,22572716548), (517,48007633410), (521,48005403138), (529,47932527106), (545,48005672450), (577,48004092418), (641,48005927426), (769,48005716994), (518,34806451204), (522,56599269892), (530,28231356932), (546,37344793092), (578,22570881540), (642,56599269892), (770,37345579524), (524,51230559236), (532,48005656065), (548,37613228548), (580,47938030596), (644,17881390596), (772,51875957764), (536,33735641604), (552,46102540804), (584,47938032132), (648,34794921476), (776,47991591966), (560,47947461121), (592,47942218241), (656,47994125825), (784,23386935812), (608,16531083780), (672,46068424196), (800,50766565892), (704,47938032132), (832,16933736964), (896,46069734916)]
private theorem cert9 : table9.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table10 : List (Nat × Nat) := [(1027,22841152516), (1029,47994664450), (1033,51230569986), (1041,47932536322), (1057,47938303492), (1089,48004101634), (1153,47998083074), (1281,47938303492), (1537,47936721410), (1030,56516692996), (1034,56538190852), (1042,51986846724), (1058,56599279108), (1090,56532947972), (1154,45812831236), (1282,50778895876), (1538,56516694532), (1036,51153488900), (1044,47931207169), (1060,47994664452), (1092,11419536388), (1156,30886611972), (1284,51824577540), (1540,34773421060), (1048,51230569988), (1064,51230569988), (1096,16665302020), (1160,40163628036), (1288,52109014532), (1544,47936721412), (1072,51991866884), (1104,47943032833), (1168,47998083073), (1296,51854472708), (1552,47931210753), (1120,47938041348), (1184,25398369796), (1312,51857649156), (1568,47936721412), (1216,40155763716), (1344,47938041348), (1600,11419537924), (1408,52136801796), (1664,47936721412), (1792,51824579076)]
private theorem cert10 : table10.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table11 : List (Nat × Nat) := [(2051,47960599556), (2053,47994657282), (2057,48005448194), (2065,47932529154), (2081,47949573634), (2113,47942228482), (2177,47994176002), (2561,48005667330), (3073,47936723458), (2054,56599268356), (2058,57775552516), (2066,57768762372), (2082,57775549956), (2114,47960599044), (2178,58054966276), (2306,58889197572), (2562,57768694276), (3074,56599279108), (2060,51230559236), (2068,47927537153), (2084,57792589316), (2116,47938030595), (2180,58847677444), (2308,47994717699), (2564,58858687492), (3076,47994664451), (2072,57779515396), (2088,57818017284), (2120,51230583300), (2184,57746160644), (2312,58889140228), (2568,58050017284), (3080,51230569988), (2096,47947481098), (2128,47942228481), (2192,47999251457), (2320,58888641540), (2576,47927540737), (3088,47936723457), (2144,47947491844), (2208,58021965316), (2336,58889138692), (2592,57745887748), (3104,47949586445), (2240,47994158083), (2368,48008349187), (2624,47938032131), (3136,47938041347), (2432,48005203459), (2688,58049985540), (3200,47998083075), (2816,48005727747), (3584,47936721411)]
private theorem cert11 : table11.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table12 : List (Nat × Nat) := [(4099,22572708868), (4101,15593387012), (4105,48005395458), (4113,47932519426), (4129,47939612162), (4161,47953228802), (4225,48005919746), (4353,47952966658), (4609,48006214146), (5121,47939614210), (6145,47949558786), (4102,22577951748), (4106,33855386628), (4114,28231349252), (4130,56536871940), (4162,22570873860), (4226,56599262212), (4354,51852096516), (4610,22583456772), (5122,56516686852), (6146,56599262212), (4108,47944053764), (4116,47939072001), (4132,26337883140), (4164,15054681092), (4228,15593135620), (4356,16941855748), (4612,17881379844), (5124,15043408900), (6148,58887785476), (4120,33735609348), (4136,47947461636), (4168,16665293828), (4232,16795590148), (4360,52109019140), (4616,54524916740), (5128,16654021636), (6152,58819884036), (4144,47947461633), (4176,47953228801), (4240,48005136897), (4368,23386928132), (4624,47939072513), (5136,47931215873), (6160,47927545857), (4192,15994205188), (4256,47947461636), (4384,50765509636), (4640,47947461636), (5152,25398359044), (6176,47947461636), (4288,47938024452), (4416,16933729284), (4672,47938024452), (5184,11419530244), (6208,47938024451), (4480,16935312900), (4736,56255602180), (5248,42162738180), (6272,57731480580), (4864,16929280516), (5376,51824571396), (6400,47958504963), (5632,17861981188), (6656,58893808644), (7168,47939614211)]
private theorem cert12 : table12.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def table13 : List (Nat × Nat) := [(8195,28215651332), (8197,14116998148), (8201,51230583812), (8209,57625065476), (8225,58209907716), (8257,47406427140), (8321,14115429892), (8449,52104047620), (8705,14116999684), (9217,15323386884), (10241,55391312403), (12289,14116992004), (8198,34521500676), (8202,57490601988), (8210,56551334404), (8226,57490600452), (8258,22578244100), (8322,56533212676), (8450,52138398212), (8706,37340074500), (9218,56535569412), (10242,57775542788), (12290,56533201924), (8204,51230559236), (8212,23383526404), (8228,57496629764), (8260,14115163140), (8324,48614362116), (8452,52104023044), (8708,34792033284), (9220,15183137796), (10244,47994716163), (12292,26336310276), (8216,57511077380), (8232,57511047684), (8264,57611954692), (8328,57611935236), (8456,48004677774), (8712,58209882628), (9224,57611932676), (10248,48005464193), (12296,57477706756), (8240,58209923588), (8272,23786203652), (8336,23786184196), (8464,58161953796), (8720,23383527940), (9232,25413607940), (10256,57759293956), (12304,23383520260), (8288,47947491844), (8352,57611148804), (8480,58209923588), (8736,58209882628), (9248,57494794756), (10272,58209923588), (12320,47947461636), (8384,14115167748), (8512,52104055300), (8768,14115164676), (9280,15323124740), (10304,47957745155), (12352,14115156996), (8576,52154913284), (8832,58209882628), (9344,40161006596), (10368,47994191875), (12416,15184977412), (8960,58149327364), (9472,52106393092), (10496,58209945217), (12544,52104038404), (9728,57590436356), (10752,48005726211), (12800,57555039236), (11264,57743277572), (13312,15311844356), (14336,55391302659)]
private theorem cert13 : table13.all (fun x => decide (good4 x.1 x.2)) = true := by decide +kernel
private def tables : List (Nat × Nat) := table0 ++ table1 ++ table2 ++ table3 ++ table4 ++ table5 ++ table6 ++ table7 ++ table8 ++ table9 ++ table10 ++ table11 ++ table12 ++ table13
private theorem certAll : tables.all (fun x => decide (good4 x.1 x.2))=true := by
  decide +kernel
private theorem records {x : Nat × Nat} (mem : x∈tables) : good4 x.1 x.2 :=
  of_decide_eq_true (List.all_eq_true.mp certAll x mem)
private theorem palette : ∀ x : Fin 3, x=0 ∨ x=1 ∨ x=2 := by decide +kernel
private theorem exceptional0 : ¬extend 2305 := by
  have miss : ∀ i : Fin 8, missed 2305 (point 4046659648821172717148 i) := by decide +kernel
  have impossible : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Fin 3, ¬(x0≠x2 ∧ x0≠x3 ∧ x0≠x6 ∧ x1≠x2 ∧ x1≠x3 ∧ x1≠x4 ∧ x1≠x5 ∧ x1≠x7 ∧ x2≠x3 ∧ x2≠x4 ∧ x2≠x5 ∧ x4≠x6 ∧ x5≠x7 ∧ x6≠x7) := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 h
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩ := h
    rcases palette x1 with h1 | h1 | h1
    · rcases palette x2 with h2 | h2 | h2
      · exact e3 (h1.trans h2.symm)
      · rcases palette x3 with h3 | h3 | h3
        · exact e4 (h1.trans h3.symm)
        · exact e8 (h2.trans h3.symm)
        · rcases palette x0 with h0 | h0 | h0
          · rcases palette x4 with h4 | h4 | h4
            · exact e5 (h1.trans h4.symm)
            · exact e9 (h2.trans h4.symm)
            · rcases palette x5 with h5 | h5 | h5
              · exact e6 (h1.trans h5.symm)
              · exact e10 (h2.trans h5.symm)
              · rcases palette x6 with h6 | h6 | h6
                · exact e2 (h0.trans h6.symm)
                · rcases palette x7 with h7 | h7 | h7
                  · exact e7 (h1.trans h7.symm)
                  · exact e13 (h6.trans h7.symm)
                  · exact e12 (h5.trans h7.symm)
                · exact e11 (h4.trans h6.symm)
          · exact e0 (h0.trans h2.symm)
          · exact e1 (h0.trans h3.symm)
      · rcases palette x3 with h3 | h3 | h3
        · exact e4 (h1.trans h3.symm)
        · rcases palette x0 with h0 | h0 | h0
          · rcases palette x4 with h4 | h4 | h4
            · exact e5 (h1.trans h4.symm)
            · rcases palette x5 with h5 | h5 | h5
              · exact e6 (h1.trans h5.symm)
              · rcases palette x6 with h6 | h6 | h6
                · exact e2 (h0.trans h6.symm)
                · exact e11 (h4.trans h6.symm)
                · rcases palette x7 with h7 | h7 | h7
                  · exact e7 (h1.trans h7.symm)
                  · exact e12 (h5.trans h7.symm)
                  · exact e13 (h6.trans h7.symm)
              · exact e10 (h2.trans h5.symm)
            · exact e9 (h2.trans h4.symm)
          · exact e1 (h0.trans h3.symm)
          · exact e0 (h0.trans h2.symm)
        · exact e8 (h2.trans h3.symm)
    · rcases palette x2 with h2 | h2 | h2
      · rcases palette x3 with h3 | h3 | h3
        · exact e8 (h2.trans h3.symm)
        · exact e4 (h1.trans h3.symm)
        · rcases palette x0 with h0 | h0 | h0
          · exact e0 (h0.trans h2.symm)
          · rcases palette x4 with h4 | h4 | h4
            · exact e9 (h2.trans h4.symm)
            · exact e5 (h1.trans h4.symm)
            · rcases palette x5 with h5 | h5 | h5
              · exact e10 (h2.trans h5.symm)
              · exact e6 (h1.trans h5.symm)
              · rcases palette x6 with h6 | h6 | h6
                · rcases palette x7 with h7 | h7 | h7
                  · exact e13 (h6.trans h7.symm)
                  · exact e7 (h1.trans h7.symm)
                  · exact e12 (h5.trans h7.symm)
                · exact e2 (h0.trans h6.symm)
                · exact e11 (h4.trans h6.symm)
          · exact e1 (h0.trans h3.symm)
      · exact e3 (h1.trans h2.symm)
      · rcases palette x3 with h3 | h3 | h3
        · rcases palette x0 with h0 | h0 | h0
          · exact e1 (h0.trans h3.symm)
          · rcases palette x4 with h4 | h4 | h4
            · rcases palette x5 with h5 | h5 | h5
              · rcases palette x6 with h6 | h6 | h6
                · exact e11 (h4.trans h6.symm)
                · exact e2 (h0.trans h6.symm)
                · rcases palette x7 with h7 | h7 | h7
                  · exact e12 (h5.trans h7.symm)
                  · exact e7 (h1.trans h7.symm)
                  · exact e13 (h6.trans h7.symm)
              · exact e6 (h1.trans h5.symm)
              · exact e10 (h2.trans h5.symm)
            · exact e5 (h1.trans h4.symm)
            · exact e9 (h2.trans h4.symm)
          · exact e0 (h0.trans h2.symm)
        · exact e4 (h1.trans h3.symm)
        · exact e8 (h2.trans h3.symm)
    · rcases palette x2 with h2 | h2 | h2
      · rcases palette x3 with h3 | h3 | h3
        · exact e8 (h2.trans h3.symm)
        · rcases palette x0 with h0 | h0 | h0
          · exact e0 (h0.trans h2.symm)
          · exact e1 (h0.trans h3.symm)
          · rcases palette x4 with h4 | h4 | h4
            · exact e9 (h2.trans h4.symm)
            · rcases palette x5 with h5 | h5 | h5
              · exact e10 (h2.trans h5.symm)
              · rcases palette x6 with h6 | h6 | h6
                · rcases palette x7 with h7 | h7 | h7
                  · exact e13 (h6.trans h7.symm)
                  · exact e12 (h5.trans h7.symm)
                  · exact e7 (h1.trans h7.symm)
                · exact e11 (h4.trans h6.symm)
                · exact e2 (h0.trans h6.symm)
              · exact e6 (h1.trans h5.symm)
            · exact e5 (h1.trans h4.symm)
        · exact e4 (h1.trans h3.symm)
      · rcases palette x3 with h3 | h3 | h3
        · rcases palette x0 with h0 | h0 | h0
          · exact e1 (h0.trans h3.symm)
          · exact e0 (h0.trans h2.symm)
          · rcases palette x4 with h4 | h4 | h4
            · rcases palette x5 with h5 | h5 | h5
              · rcases palette x6 with h6 | h6 | h6
                · exact e11 (h4.trans h6.symm)
                · rcases palette x7 with h7 | h7 | h7
                  · exact e12 (h5.trans h7.symm)
                  · exact e13 (h6.trans h7.symm)
                  · exact e7 (h1.trans h7.symm)
                · exact e2 (h0.trans h6.symm)
              · exact e10 (h2.trans h5.symm)
              · exact e6 (h1.trans h5.symm)
            · exact e9 (h2.trans h4.symm)
            · exact e5 (h1.trans h4.symm)
        · exact e8 (h2.trans h3.symm)
        · exact e4 (h1.trans h3.symm)
      · exact e3 (h1.trans h2.symm)
  intro H
  obtain ⟨f,edge⟩ := colorOf (n:=8) (point 4046659648821172717148) miss H
  apply impossible (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
  exact ⟨edge 0 2 (by decide +kernel), edge 0 3 (by decide +kernel), edge 0 6 (by decide +kernel), edge 1 2 (by decide +kernel), edge 1 3 (by decide +kernel), edge 1 4 (by decide +kernel), edge 1 5 (by decide +kernel), edge 1 7 (by decide +kernel), edge 2 3 (by decide +kernel), edge 2 4 (by decide +kernel), edge 2 5 (by decide +kernel), edge 4 6 (by decide +kernel), edge 5 7 (by decide +kernel), edge 6 7 (by decide +kernel)⟩
private theorem exceptional1 : ¬extend 3328 := by
  have miss : ∀ i : Fin 7, missed 3328 (point 7904158580994332240 i) := by decide +kernel
  have impossible : ∀ x0 x1 x2 x3 x4 x5 x6 : Fin 3, ¬(x0≠x3 ∧ x0≠x4 ∧ x0≠x5 ∧ x1≠x2 ∧ x1≠x5 ∧ x1≠x6 ∧ x2≠x4 ∧ x2≠x6 ∧ x3≠x4 ∧ x3≠x5 ∧ x5≠x6) := by
    intro x0 x1 x2 x3 x4 x5 x6 h
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := h
    rcases palette x5 with h5 | h5 | h5
    · rcases palette x0 with h0 | h0 | h0
      · exact e2 (h0.trans h5.symm)
      · rcases palette x3 with h3 | h3 | h3
        · exact e9 (h3.trans h5.symm)
        · exact e0 (h0.trans h3.symm)
        · rcases palette x4 with h4 | h4 | h4
          · rcases palette x1 with h1 | h1 | h1
            · exact e4 (h1.trans h5.symm)
            · rcases palette x2 with h2 | h2 | h2
              · exact e6 (h2.trans h4.symm)
              · exact e3 (h1.trans h2.symm)
              · rcases palette x6 with h6 | h6 | h6
                · exact e10 (h5.trans h6.symm)
                · exact e5 (h1.trans h6.symm)
                · exact e7 (h2.trans h6.symm)
            · rcases palette x2 with h2 | h2 | h2
              · exact e6 (h2.trans h4.symm)
              · rcases palette x6 with h6 | h6 | h6
                · exact e10 (h5.trans h6.symm)
                · exact e7 (h2.trans h6.symm)
                · exact e5 (h1.trans h6.symm)
              · exact e3 (h1.trans h2.symm)
          · exact e1 (h0.trans h4.symm)
          · exact e8 (h3.trans h4.symm)
      · rcases palette x3 with h3 | h3 | h3
        · exact e9 (h3.trans h5.symm)
        · rcases palette x4 with h4 | h4 | h4
          · rcases palette x1 with h1 | h1 | h1
            · exact e4 (h1.trans h5.symm)
            · rcases palette x2 with h2 | h2 | h2
              · exact e6 (h2.trans h4.symm)
              · exact e3 (h1.trans h2.symm)
              · rcases palette x6 with h6 | h6 | h6
                · exact e10 (h5.trans h6.symm)
                · exact e5 (h1.trans h6.symm)
                · exact e7 (h2.trans h6.symm)
            · rcases palette x2 with h2 | h2 | h2
              · exact e6 (h2.trans h4.symm)
              · rcases palette x6 with h6 | h6 | h6
                · exact e10 (h5.trans h6.symm)
                · exact e7 (h2.trans h6.symm)
                · exact e5 (h1.trans h6.symm)
              · exact e3 (h1.trans h2.symm)
          · exact e8 (h3.trans h4.symm)
          · exact e1 (h0.trans h4.symm)
        · exact e0 (h0.trans h3.symm)
    · rcases palette x0 with h0 | h0 | h0
      · rcases palette x3 with h3 | h3 | h3
        · exact e0 (h0.trans h3.symm)
        · exact e9 (h3.trans h5.symm)
        · rcases palette x4 with h4 | h4 | h4
          · exact e1 (h0.trans h4.symm)
          · rcases palette x1 with h1 | h1 | h1
            · rcases palette x2 with h2 | h2 | h2
              · exact e3 (h1.trans h2.symm)
              · exact e6 (h2.trans h4.symm)
              · rcases palette x6 with h6 | h6 | h6
                · exact e5 (h1.trans h6.symm)
                · exact e10 (h5.trans h6.symm)
                · exact e7 (h2.trans h6.symm)
            · exact e4 (h1.trans h5.symm)
            · rcases palette x2 with h2 | h2 | h2
              · rcases palette x6 with h6 | h6 | h6
                · exact e7 (h2.trans h6.symm)
                · exact e10 (h5.trans h6.symm)
                · exact e5 (h1.trans h6.symm)
              · exact e6 (h2.trans h4.symm)
              · exact e3 (h1.trans h2.symm)
          · exact e8 (h3.trans h4.symm)
      · exact e2 (h0.trans h5.symm)
      · rcases palette x3 with h3 | h3 | h3
        · rcases palette x4 with h4 | h4 | h4
          · exact e8 (h3.trans h4.symm)
          · rcases palette x1 with h1 | h1 | h1
            · rcases palette x2 with h2 | h2 | h2
              · exact e3 (h1.trans h2.symm)
              · exact e6 (h2.trans h4.symm)
              · rcases palette x6 with h6 | h6 | h6
                · exact e5 (h1.trans h6.symm)
                · exact e10 (h5.trans h6.symm)
                · exact e7 (h2.trans h6.symm)
            · exact e4 (h1.trans h5.symm)
            · rcases palette x2 with h2 | h2 | h2
              · rcases palette x6 with h6 | h6 | h6
                · exact e7 (h2.trans h6.symm)
                · exact e10 (h5.trans h6.symm)
                · exact e5 (h1.trans h6.symm)
              · exact e6 (h2.trans h4.symm)
              · exact e3 (h1.trans h2.symm)
          · exact e1 (h0.trans h4.symm)
        · exact e9 (h3.trans h5.symm)
        · exact e0 (h0.trans h3.symm)
    · rcases palette x0 with h0 | h0 | h0
      · rcases palette x3 with h3 | h3 | h3
        · exact e0 (h0.trans h3.symm)
        · rcases palette x4 with h4 | h4 | h4
          · exact e1 (h0.trans h4.symm)
          · exact e8 (h3.trans h4.symm)
          · rcases palette x1 with h1 | h1 | h1
            · rcases palette x2 with h2 | h2 | h2
              · exact e3 (h1.trans h2.symm)
              · rcases palette x6 with h6 | h6 | h6
                · exact e5 (h1.trans h6.symm)
                · exact e7 (h2.trans h6.symm)
                · exact e10 (h5.trans h6.symm)
              · exact e6 (h2.trans h4.symm)
            · rcases palette x2 with h2 | h2 | h2
              · rcases palette x6 with h6 | h6 | h6
                · exact e7 (h2.trans h6.symm)
                · exact e5 (h1.trans h6.symm)
                · exact e10 (h5.trans h6.symm)
              · exact e3 (h1.trans h2.symm)
              · exact e6 (h2.trans h4.symm)
            · exact e4 (h1.trans h5.symm)
        · exact e9 (h3.trans h5.symm)
      · rcases palette x3 with h3 | h3 | h3
        · rcases palette x4 with h4 | h4 | h4
          · exact e8 (h3.trans h4.symm)
          · exact e1 (h0.trans h4.symm)
          · rcases palette x1 with h1 | h1 | h1
            · rcases palette x2 with h2 | h2 | h2
              · exact e3 (h1.trans h2.symm)
              · rcases palette x6 with h6 | h6 | h6
                · exact e5 (h1.trans h6.symm)
                · exact e7 (h2.trans h6.symm)
                · exact e10 (h5.trans h6.symm)
              · exact e6 (h2.trans h4.symm)
            · rcases palette x2 with h2 | h2 | h2
              · rcases palette x6 with h6 | h6 | h6
                · exact e7 (h2.trans h6.symm)
                · exact e5 (h1.trans h6.symm)
                · exact e10 (h5.trans h6.symm)
              · exact e3 (h1.trans h2.symm)
              · exact e6 (h2.trans h4.symm)
            · exact e4 (h1.trans h5.symm)
        · exact e0 (h0.trans h3.symm)
        · exact e9 (h3.trans h5.symm)
      · exact e2 (h0.trans h5.symm)
  intro H
  obtain ⟨f,edge⟩ := colorOf (n:=7) (point 7904158580994332240) miss H
  apply impossible (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6)
  exact ⟨edge 0 3 (by decide +kernel), edge 0 4 (by decide +kernel), edge 0 5 (by decide +kernel), edge 1 2 (by decide +kernel), edge 1 5 (by decide +kernel), edge 1 6 (by decide +kernel), edge 2 4 (by decide +kernel), edge 2 6 (by decide +kernel), edge 3 4 (by decide +kernel), edge 3 5 (by decide +kernel), edge 5 6 (by decide +kernel)⟩
def erase (a b c : T) : Nat := 2^a.val + 2^b.val + 2^c.val
private def seen (d : Nat) : Bool := tables.any (fun x => x.1 == d)
private theorem lookup : ∀ a b c : T, a < b → b < c → seen (erase a b c)=true ∨ erase a b c=2305 ∨ erase a b c=3328 := by decide +kernel
theorem triple_arbitrary (a b c : T) (ab : a < b) (bc : b < c) : ¬extend (erase a b c) := by
  rcases lookup a b c ab bc with h | h | h
  · obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp h
    have e : x.1 = erase a b c := by simpa using eq
    rw [← e]
    exact clique (records hx)
  · rw [h]
    exact exceptional0
  · rw [h]
    exact exceptional1

private theorem maximal : ∀ t : T, ∀ j : V, col t j=false → ∃ q : V, row t q=true ∧ M q j=true := by decide +kernel

theorem physical (a b c : T) (ab : a < b) (bc : b < c) (old : T → B) (U : Fin 3 → B)
    (shape : ∀ t p, p∈(old t).1 ↔ row t p=true)
    (goodOld : ∀ t, safe (old t)) (goodNew : ∀ u,safe (U u)) :
    ¬ ∀ p j, M p j=false →
      (∃ t : T, (erase a b c).testBit t.val=false ∧ p∈(old t).1 ∧ j∈(old t).2) ∨
      ∃ u : Fin 3, p∈(U u).1 ∧ j∈(U u).2 := by
  intro cover
  apply triple_arbitrary a b c ab bc
  refine ⟨U,goodNew,?_⟩
  intro p j hz
  rcases cover p j hz with ⟨t,kept,pr,jc⟩ | fresh
  · left
    refine ⟨t,kept,(shape t p).mp pr,?_⟩
    cases hj : col t j with
    | true => rfl
    | false =>
      obtain ⟨q,rq,mq⟩ := maximal t j hj
      have no := goodOld t q ((shape t q).mpr rq) j jc
      rw [mq] at no
      contradiction
  · exact Or.inr fresh

end PEqualNP.Outside.L_meta_9348_exchange
