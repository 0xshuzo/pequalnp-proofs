import Mathlib

namespace PEqualNP.Outside.L_lib_29253

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 7], [16, 17], [8, 9], [9, 18], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [7, 8, 17], [7, 8], [9, 10], [0, 10], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 20 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 21).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 21) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 21) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 21 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 21 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 3 && b.testBit 20 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 20 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(19, [0, 623, 609, 624, 610, 611, 612, 613, 614, 615, 0, 625, 616, 626, 617, 618, 619, 620, 621, 0, 622]), (19, [0, 131, 609, 133, 610, 611, 612, 613, 614, 615, 0, 135, 616, 137, 617, 618, 619, 620, 621, 0, 622]), (9, [597, 598, 599, 600, 600, 600, 600, 600, 600, 0, 0, 601, 602, 603, 604, 605, 600, 606, 607, 0, 608]), (7, [582, 583, 584, 585, 585, 585, 585, 0, 0, 0, 594, 586, 587, 588, 589, 590, 585, 591, 595, 593, 596]), (7, [582, 583, 584, 585, 585, 585, 585, 0, 0, 0, 212, 586, 587, 588, 589, 590, 585, 591, 592, 593, 221]), (10, [0, 405, 579, 492, 492, 492, 492, 492, 492, 492, 0, 409, 410, 411, 412, 580, 492, 415, 581, 417, 0]), (4, [564, 565, 566, 567, 0, 0, 568, 569, 510, 570, 571, 572, 573, 574, 575, 0, 576, 577, 519, 578, 521]), (14, [492, 492, 0, 0, 556, 494, 561, 302, 496, 408, 497, 492, 498, 492, 0, 562, 563, 560, 502, 503, 492]), (14, [492, 492, 0, 0, 556, 494, 557, 302, 496, 408, 497, 492, 498, 492, 0, 558, 559, 560, 502, 503, 492]), (12, [479, 0, 0, 548, 549, 480, 550, 482, 483, 484, 548, 485, 0, 551, 552, 553, 554, 555, 490, 491, 479]), (8, [536, 90, 537, 287, 538, 287, 538, 287, 0, 0, 539, 540, 541, 542, 543, 544, 295, 545, 0, 546, 547]), (18, [522, 523, 524, 525, 525, 526, 525, 527, 527, 0, 0, 528, 529, 530, 531, 532, 533, 534, 0, 535, 527]), (4, [504, 505, 506, 507, 0, 0, 508, 509, 510, 511, 512, 513, 514, 515, 516, 0, 517, 518, 519, 520, 521]), (14, [492, 492, 0, 0, 493, 494, 495, 302, 496, 408, 497, 492, 498, 492, 0, 499, 500, 501, 502, 503, 492]), (12, [479, 0, 0, 251, 197, 480, 481, 482, 483, 484, 251, 485, 0, 255, 486, 487, 488, 489, 490, 491, 479]), (8, [469, 184, 470, 186, 471, 186, 186, 186, 0, 0, 472, 473, 474, 475, 476, 471, 186, 477, 0, 478, 477]), (18, [457, 458, 459, 460, 460, 461, 461, 462, 461, 0, 0, 463, 464, 465, 466, 460, 467, 461, 0, 468, 461]), (17, [443, 444, 445, 446, 446, 447, 447, 0, 0, 448, 449, 450, 451, 452, 453, 446, 454, 0, 455, 456, 447]), (18, [425, 441, 427, 428, 426, 428, 432, 428, 435, 0, 0, 429, 442, 431, 441, 434, 437, 438, 0, 441, 441]), (18, [425, 434, 427, 428, 426, 428, 434, 428, 434, 0, 0, 429, 439, 431, 434, 434, 440, 434, 0, 434, 434]), (18, [425, 435, 427, 428, 428, 428, 428, 428, 428, 0, 0, 429, 436, 431, 435, 434, 437, 438, 0, 435, 435]), (18, [425, 432, 427, 428, 428, 428, 428, 428, 428, 0, 0, 429, 433, 431, 432, 434, 428, 432, 0, 432, 432]), (18, [425, 426, 427, 428, 428, 428, 428, 428, 428, 0, 0, 429, 430, 431, 426, 426, 428, 426, 0, 426, 426]), (12, [418, 0, 0, 144, 252, 144, 419, 144, 420, 144, 254, 421, 0, 151, 106, 257, 422, 423, 424, 144, 418]), (10, [0, 405, 406, 407, 408, 407, 408, 407, 408, 407, 0, 409, 410, 411, 412, 413, 414, 415, 416, 417, 0]), (8, [125, 355, 356, 398, 398, 398, 398, 398, 0, 0, 399, 400, 125, 401, 402, 403, 398, 404, 0, 130, 125]), (4, [111, 341, 342, 343, 0, 0, 388, 389, 390, 391, 392, 393, 111, 394, 351, 0, 395, 396, 397, 124, 111]), (12, [98, 0, 0, 58, 58, 278, 58, 385, 58, 103, 104, 105, 0, 66, 106, 68, 386, 387, 317, 110, 98]), (17, [306, 375, 306, 376, 306, 376, 306, 0, 0, 377, 378, 379, 306, 380, 381, 306, 382, 0, 383, 384, 306]), (15, [203, 362, 203, 363, 363, 0, 0, 364, 365, 366, 367, 368, 203, 369, 370, 0, 371, 372, 373, 374, 203]), (8, [89, 355, 356, 357, 357, 357, 357, 357, 0, 0, 358, 359, 89, 360, 96, 361, 357, 89, 0, 97, 89]), (4, [73, 341, 342, 343, 0, 0, 344, 345, 346, 347, 348, 349, 73, 350, 351, 0, 352, 353, 354, 88, 73])],
    [(17, [299, 331, 299, 332, 299, 332, 299, 0, 0, 333, 334, 335, 299, 336, 337, 299, 338, 0, 339, 340, 299]), (15, [196, 318, 196, 319, 319, 0, 0, 320, 321, 322, 323, 324, 196, 325, 326, 0, 327, 328, 329, 330, 196]), (12, [57, 0, 0, 58, 58, 312, 58, 313, 58, 63, 64, 65, 0, 66, 314, 68, 315, 316, 317, 72, 57]), (10, [0, 299, 300, 301, 302, 301, 302, 301, 301, 301, 0, 303, 304, 305, 306, 307, 308, 309, 310, 311, 0]), (8, [285, 90, 286, 287, 288, 287, 288, 287, 0, 0, 289, 290, 291, 292, 293, 294, 295, 296, 0, 297, 298]), (19, [0, 277, 38, 279, 258, 279, 279, 279, 279, 279, 0, 280, 281, 282, 138, 260, 279, 283, 284, 0, 262]), (12, [98, 0, 0, 251, 252, 278, 100, 101, 102, 103, 254, 105, 0, 255, 106, 257, 107, 108, 109, 110, 98]), (18, [263, 264, 265, 266, 267, 266, 267, 266, 266, 0, 0, 268, 269, 270, 271, 272, 273, 274, 0, 275, 276]), (19, [0, 131, 41, 133, 258, 133, 259, 133, 259, 133, 0, 135, 136, 137, 138, 260, 139, 140, 261, 0, 262]), (12, [57, 0, 0, 251, 252, 253, 60, 61, 62, 63, 254, 65, 0, 255, 256, 257, 69, 70, 71, 72, 57]), (9, [238, 239, 240, 241, 241, 242, 241, 241, 241, 0, 0, 243, 244, 245, 246, 247, 241, 248, 249, 0, 250]), (4, [222, 223, 224, 225, 0, 0, 226, 227, 228, 229, 230, 231, 222, 232, 233, 0, 234, 235, 236, 237, 222]), (7, [207, 208, 209, 210, 210, 211, 210, 0, 0, 0, 212, 213, 214, 215, 216, 217, 210, 218, 219, 220, 221]), (10, [0, 196, 197, 198, 199, 198, 198, 198, 198, 198, 0, 200, 201, 202, 203, 199, 198, 204, 205, 206, 0]), (8, [183, 184, 185, 186, 187, 186, 186, 186, 0, 0, 188, 189, 190, 191, 192, 187, 186, 193, 0, 194, 195]), (18, [171, 172, 173, 174, 175, 174, 174, 174, 174, 0, 0, 176, 177, 178, 179, 175, 174, 180, 0, 181, 182]), (17, [157, 158, 159, 160, 161, 160, 160, 0, 0, 162, 163, 164, 165, 166, 167, 161, 160, 0, 168, 169, 170]), (12, [143, 0, 0, 144, 145, 144, 146, 147, 148, 149, 150, 143, 0, 151, 106, 152, 153, 154, 155, 156, 143]), (19, [0, 131, 132, 133, 134, 133, 134, 133, 134, 133, 0, 135, 136, 137, 138, 134, 139, 140, 141, 0, 142]), (8, [125, 90, 91, 92, 92, 92, 92, 92, 0, 0, 126, 127, 125, 128, 129, 125, 92, 125, 0, 130, 125]), (4, [111, 74, 75, 112, 0, 0, 113, 114, 115, 116, 117, 118, 111, 119, 120, 0, 121, 122, 123, 124, 111]), (12, [98, 0, 0, 58, 58, 99, 100, 101, 102, 103, 104, 105, 0, 66, 106, 68, 107, 108, 109, 110, 98]), (8, [89, 90, 91, 92, 92, 92, 92, 92, 0, 0, 93, 94, 89, 95, 96, 89, 92, 89, 0, 97, 89]), (4, [73, 74, 75, 76, 0, 0, 77, 78, 79, 80, 81, 82, 73, 83, 84, 0, 85, 86, 87, 88, 73]), (12, [57, 0, 0, 58, 58, 59, 60, 61, 62, 63, 64, 65, 0, 66, 67, 68, 69, 70, 71, 72, 57])]]

def leaves : List (List (Nat × Nat)) := [
  [(75770, 1052673), (73721, 1064966), (40986, 1577633), (40986, 1708737), (336250, 1577601), (204922, 1577729), (336378, 1577473), (336378, 1053697), (75770, 1054721), (81913, 1064966), (75770, 1069057), (106489, 1064966), (139386, 1643137), (336250, 1708673), (204922, 1839617), (75770, 1576961), (75754, 1052693), (8218, 1150949), (28, 1075203), (24, 1091591), (336218, 1610405), (336234, 1577621), (270618, 1610405), (336362, 1577493), (9242, 1610405), (10266, 1610405), (8216, 1610405), (75754, 1069077), (336154, 1610405), (336234, 1708693), (204906, 1839637), (75754, 1576981)],
  [(9898, 1216853), (8618, 1478229), (66044, 1075203), (66040, 1075203), (9642, 2003541), (10666, 2003541), (8616, 2003541), (9898, 1233237), (9898, 1741141), (83960, 1052673), (378200, 1577633), (49176, 1708737), (345464, 1577601), (213112, 1577729), (345592, 1577473), (344568, 1053697), (83960, 1054721), (547497, 1484118), (411000, 1643137), (345464, 1708673), (213112, 1839617), (83960, 1576961), (83944, 1052693), (24, 1159143), (345432, 1610405), (345448, 1577621), (279832, 1610405), (345576, 1577493), (17432, 1610405), (10266, 1429989), (8216, 1429989), (16408, 1610405)],
  [(345368, 1610405), (345448, 1708693), (213096, 1839637), (83944, 1576981), (18088, 1216853), (17832, 2003541), (10666, 1495125), (8616, 1495125), (16808, 2003541), (18088, 1741141), (533162, 1480021), (623580, 1069091), (524968, 1480021), (623576, 1069091), (535210, 1480021), (537258, 1477973), (533160, 1480021), (541352, 1480021), (590504, 1480021), (656040, 1414485), (885720, 1069091), (363869, 1589922), (60, 1054721), (531113, 1492310), (44, 1155025), (60, 1122241), (60, 1056641), (60, 1056513), (60, 1056257), (60, 1055745), (539305, 1492310), (60, 1155009)],
  [(60, 1122177), (60, 1187713), (60, 1318401), (60, 1579009), (231517, 1328546), (204906, 1087253), (196716, 1087249), (196712, 1087253), (229464, 1054629), (756317, 1328546), (559901, 1197154), (206954, 1087253), (209002, 1085205), (204904, 1087253), (213096, 1087253), (559901, 1459298), (755805, 1328546), (36637, 1196130), (362845, 1066658), (336362, 1086485), (328172, 1086481), (328168, 1086485), (360792, 1054373), (338410, 1086485), (340458, 1084437), (336360, 1086485), (344552, 1086485), (459240, 1086485), (887133, 1066658), (35869, 1458530), (100701, 1066658), (74218, 1347093)],
  [(66028, 1351185), (66024, 1355287), (98648, 1060519), (821789, 1197410), (76266, 1349141), (78314, 1347093), (74216, 1349141), (82408, 1349141), (197096, 1349141), (624989, 1066658), (298525, 1196386), (75754, 1085461), (67564, 1085457), (67560, 1091607), (361816, 1583783), (77802, 1085461), (79850, 1083413), (75752, 1085461), (83944, 1085461), (198632, 1085461), (329704, 1085461), (591848, 1085461), (100573, 1066530), (8362, 1216341), (98524, 1076771), (98520, 1076771), (168, 1224535), (625501, 1066146), (10410, 1218389), (12458, 1216341), (8360, 1218389), (16552, 1218389)],
  [(98520, 1066530), (131240, 1152853), (625501, 1328290), (624861, 1066530), (102237, 1065122), (32808, 1052693), (32808, 1067031), (28, 1142755), (24, 1142755), (32808, 1120213), (32808, 1054613), (32808, 1054485), (32808, 1054229), (32808, 1053717), (32808, 1050645), (8216, 1097762), (32808, 1069077), (32808, 1120149), (32808, 1185685), (32808, 1316373), (32808, 1576981), (101341, 1590306), (8874, 1477973), (99292, 1599523), (99288, 1599523), (680, 1486167), (10922, 1480021), (12970, 1477973), (8872, 1480021), (17064, 1480021), (99288, 1590306), (131752, 1414485)],
  [(361432, 1590306), (363869, 1065634), (73705, 1097750), (524972, 1480017), (40986, 1052705), (590844, 1053697), (81897, 1097750), (336250, 1593985), (524988, 1480001), (331117, 1622674), (590824, 1099799), (331133, 1622658), (852968, 1099799), (331133, 1589890), (330109, 1066626), (270762, 1217621), (328060, 1066626), (262568, 1217621), (328056, 1066626), (272810, 1217621), (274858, 1215573), (270760, 1217621), (278952, 1217621), (360824, 1066626), (328104, 1217621), (459128, 1066626), (854397, 1066626), (199805, 1327490), (599018, 1101845), (116696, 1052705), (590824, 1101845), (601066, 1101845)],
  [(603114, 1099797), (599016, 1101845), (721896, 1101845), (852968, 1101845), (67965, 1066626), (65916, 1076867), (424, 1486423), (65912, 1076867), (985725, 1066370), (10666, 1480277), (12714, 1478229), (8616, 1480277), (16808, 1480277), (98680, 1066626), (65960, 1480277), (196984, 1066626), (592253, 1066626), (462461, 1065346), (10154, 1216597), (329084, 1593987), (1960, 1222743), (329080, 1600131), (12202, 1216597), (14250, 1214549), (10152, 1216597), (18344, 1216597), (361848, 1593987), (67496, 1216597), (460152, 1593987), (264104, 1216597), (526248, 1216597), (108506, 1052705)],
  [(75642, 1052801), (336378, 1593857), (141178, 1118337), (75642, 1183873), (335865, 1064966), (40986, 1643333), (32792, 1643333), (75626, 1085589), (42778, 1183941), (336362, 1610261), (42010, 1643333), (43034, 1643333), (40984, 1643333), (75754, 1101845), (108314, 1183941), (75626, 1216661), (303130, 1643333), (75754, 1609749), (204922, 1577733), (196728, 1577733), (270762, 1741397), (205946, 1577733), (206970, 1577733), (204920, 1577733), (10154, 1232981), (10154, 1282133), (467066, 1577733), (10154, 1740885), (8218, 1083429), (28, 1076739), (24, 1091623), (75738, 1085477)],
  [(75626, 1052821), (10010, 1216709), (9754, 1216709), (9242, 1676101), (10266, 1676101), (8216, 1676101), (16408, 1676101), (75546, 1216709), (75626, 1183893), (270362, 1676101), (74234, 1314309), (66044, 1076739), (66040, 1320967), (75258, 1839621), (76282, 1839621), (74232, 1839621), (98808, 1839621), (40986, 1397061), (32792, 1397061), (83816, 1085589), (50968, 1183941), (345576, 1610261), (50200, 1643333), (43034, 1397061), (40984, 1397061), (49176, 1643333), (116504, 1183941), (83816, 1216661), (312344, 1643333), (83944, 1609749), (204922, 1331461), (196728, 1331461)],
  [(279976, 1741397), (214136, 1577733), (206970, 1331461), (204920, 1331461), (213112, 1577733), (18344, 1282133), (476280, 1577733), (18344, 1740885), (83832, 1052801), (149368, 1118337), (83832, 1183873), (83928, 1085477), (83816, 1052821), (18200, 1216709), (17944, 1216709), (17432, 1676101), (10266, 1429829), (8216, 1429829), (83736, 1216709), (83816, 1183893), (279576, 1676101), (66040, 1322503), (83448, 1839621), (76282, 1331205), (74232, 1331205), (82424, 1839621), (98808, 1331205), (197112, 1331205), (9898, 1478997), (329212, 1593859), (1704, 1485143), (329208, 1600003)],
  [(11946, 1478997), (13994, 1476949), (9896, 1478997), (18088, 1478997), (361976, 1593859), (67240, 1478997), (132776, 1413461), (329208, 1593859), (525992, 1478997), (590844, 1052673), (524988, 1447233), (590588, 1316097), (590844, 1054721), (656124, 1381633), (590588, 1447169), (590844, 1315841), (330237, 1590274), (3757, 2015570), (328188, 1590274), (328184, 1590274), (330236, 1590274), (3757, 2019666), (336376, 1590274), (3773, 1982786), (3773, 1986882), (3773, 2015554), (69373, 1851650), (69373, 1855746), (134909, 1917186), (69373, 1982722), (3773, 2019650), (3773, 1950018)],
  [(69629, 1851394), (69629, 1855490), (239707, 1312160), (237658, 1312160), (229468, 1312160), (229464, 1312160), (44827, 1179744), (764507, 1312160), (568091, 1180768), (239706, 1312160), (241754, 1312160), (237656, 1312160), (245848, 1312160), (44827, 1245280), (568091, 1442912), (763995, 1312160), (371035, 1050272), (368986, 1050272), (360796, 1050272), (360792, 1050272), (44059, 1442144), (44059, 1376736), (371034, 1050272), (373082, 1050272), (368984, 1050272), (377176, 1050272), (44059, 1376608), (895323, 1050272), (108891, 1050272), (98652, 1050272), (98648, 1050272), (829979, 1181024)],
  [(108890, 1050272), (110938, 1050272), (106840, 1050272), (115032, 1050272), (306715, 1180000), (633179, 1050272), (67580, 1052673), (361820, 1577633), (1724, 1446209), (329084, 1577601), (67324, 1315073), (329212, 1577473), (67580, 1054721), (90089, 1089558), (67580, 1085441), (132860, 1380609), (67324, 1446145), (67580, 1314817), (67580, 1576961), (67576, 1075203), (69613, 1097746), (361816, 1600163), (1720, 1468739), (67320, 1337603), (592893, 1065986), (67576, 1079299), (67576, 1107971), (132856, 1403139), (67320, 1468675), (67576, 1337347), (67576, 1599491), (10267, 1116128)],
  [(8218, 1116128), (28, 1116128), (24, 1116128), (34472, 1446229), (11931, 1442144), (100072, 1315093), (11803, 1442144), (11291, 1442144), (10266, 1442144), (12314, 1442144), (8216, 1442144), (16408, 1442144), (77467, 1442144), (143003, 1376608), (100328, 1314837), (534555, 1442144), (100328, 1052693), (338299, 1050240), (336250, 1050240), (328060, 1050240), (328056, 1050240), (240731, 1311136), (207995, 1311104), (338298, 1050240), (340346, 1050240), (336248, 1050240), (344440, 1050240), (360824, 1050240), (142459, 1376640), (459128, 1050240), (862587, 1050240), (76155, 1050240)],
  [(65916, 1050240), (65912, 1050240), (993915, 1049984), (76154, 1050240), (78202, 1050240), (74104, 1050240), (82296, 1050240), (98680, 1050240), (196984, 1050240), (600443, 1050240), (470651, 1048960), (8105, 1228886), (1964, 1216593), (1980, 1183809), (16297, 1228886), (24489, 1220694), (1980, 1216577), (1980, 1249281), (67580, 1183745), (4013, 1228882), (1976, 1206339), (1976, 1239107), (1976, 1271811), (67576, 1206275), (4029, 1196098), (4029, 1228866), (4029, 1261570), (10267, 1050496), (8218, 1050496), (28, 1050496), (24, 1050496), (34728, 1183829)],
  [(361832, 1577621), (11803, 1311104), (11291, 1311104), (10266, 1311104), (12314, 1311104), (8216, 1311104), (16408, 1311104), (34728, 1249301), (100328, 1183765), (534555, 1311104), (67580, 1069059), (100344, 1069059), (329720, 1069059), (76027, 1050112), (73978, 1050112), (65788, 1050112), (65784, 1050112), (76026, 1050112), (78074, 1050112), (73976, 1050112), (82168, 1050112), (98552, 1050112), (196856, 1050112), (102237, 1327266), (600315, 1050112), (592765, 1066114), (69501, 1327234), (69501, 1065090), (68605, 1590274), (8874, 1476949), (66556, 1599491), (66552, 1599491)],
  [(10922, 1478997), (12970, 1476949), (8872, 1478997), (17064, 1478997), (99320, 1590274), (339323, 1180288), (328696, 1590274), (339451, 1049088), (11947, 1999188), (11947, 1999184), (372059, 1573536), (11963, 1966400), (339323, 1573504), (77563, 1835264), (339451, 1573376), (11947, 2003284), (11947, 2015572), (11963, 1999168), (143099, 1900800), (77563, 1966336), (77819, 1835008), (77819, 1572864), (533162, 1478997), (524968, 1478997), (535210, 1478997), (533160, 1478997)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 57 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 57
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 21) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 21, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 21, w ≠ v → w ∉ g v →
      (∀ u < 21, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (21, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

private def g_s1 : Graph := extend g_0 20 3

private def g_s2 : Graph := extend g_s1 14 0

private def g_s3 : Graph := extend g_s2 19 20

private def g_s4 : Graph := extend g_s3 10 1

private def g_s5 : Graph := extend g_s4 18 1

private def g_s6 : Graph := extend g_s5 17 1

private def g_s7 : Graph := extend g_s6 15 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 56 (extend g_s7 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 55 (extend g_s7 2 15) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 75770) (b := 1052677) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 40986) (b := 1577637) sub' (by decide)
  · exact good_sound (a := 40986) (b := 1708741) sub' (by decide)
  · exact good_sound (a := 336250) (b := 1577605) sub' (by decide)
  · exact good_sound (a := 204922) (b := 1577733) sub' (by decide)
  · exact good_sound (a := 336378) (b := 1577477) sub' (by decide)
  · exact good_sound (a := 336378) (b := 1053701) sub' (by decide)
  · exact good_sound (a := 75770) (b := 1050629) sub' (by decide)
  · exact good_sound (a := 75770) (b := 1052677) sub' (by decide)
  · exact good_sound (a := 83962) (b := 1060869) sub' (by decide)
  · exact good_sound (a := 75770) (b := 1069061) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_1
  · exact good_sound (a := 139386) (b := 1643141) sub' (by decide)
  · exact good_sound (a := 336250) (b := 1708677) sub' (by decide)
  · exact good_sound (a := 204922) (b := 1839621) sub' (by decide)
  · exact good_sound (a := 75770) (b := 1576965) sub' (by decide)
  · exact good_sound (a := 75770) (b := 1052677) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 32792) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 336234) (b := 1610389) sub' (by decide)
  · exact good_sound (a := 204906) (b := 1610517) sub' (by decide)
  · exact good_sound (a := 336362) (b := 1610261) sub' (by decide)
  · exact good_sound (a := 336362) (b := 1086485) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1083413) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 40984) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1101845) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 139370) (b := 1675925) sub' (by decide)
  · exact good_sound (a := 336234) (b := 1741461) sub' (by decide)
  · exact good_sound (a := 204906) (b := 1872405) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1609749) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 54 (extend g_s5 17 18) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10154) (b := 1216597) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 10154) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 10154) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 10154) (b := 1216597) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 270762) (b := 1741397) sub' (by decide)
  · exact good_sound (a := 270762) (b := 1217621) sub' (by decide)
  · exact good_sound (a := 10154) (b := 1214549) sub' (by decide)
  · exact good_sound (a := 10154) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 204920) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 10154) (b := 1232981) sub' (by decide)
  · exact good_sound (a := 10154) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 10154) (b := 1282133) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 54 _ sub' cert_2
  · exact good_sound (a := 10154) (b := 1740885) sub' (by decide)
  · exact good_sound (a := 10154) (b := 1216597) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9898) (b := 1476949) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 336376) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1495381) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1413461) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9898) (b := 2003285) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)

private def g_s8 : Graph := extend g_s3 10 14

private def g_s9 : Graph := extend g_s8 18 14

private def g_s10 : Graph := extend g_s9 17 14

private def g_s11 : Graph := extend g_s10 15 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 53 (extend g_s11 2 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 52 (extend g_s11 2 15) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 83960) (b := 1052677) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1058823) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 378200) (b := 1577637) sub' (by decide)
  · exact good_sound (a := 49176) (b := 1708741) sub' (by decide)
  · exact good_sound (a := 345464) (b := 1577605) sub' (by decide)
  · exact good_sound (a := 213112) (b := 1577733) sub' (by decide)
  · exact good_sound (a := 345592) (b := 1577477) sub' (by decide)
  · exact good_sound (a := 344568) (b := 1053701) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1050629) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1052677) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1060869) sub' (by decide)
  · exact sound deg 2 53 _ sub' cert_3
  · exact sound deg 2 52 _ sub' cert_4
  · exact good_sound (a := 411000) (b := 1643141) sub' (by decide)
  · exact good_sound (a := 345464) (b := 1708677) sub' (by decide)
  · exact good_sound (a := 213112) (b := 1839621) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1576965) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1052677) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1091607) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 32792) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 345448) (b := 1610389) sub' (by decide)
  · exact good_sound (a := 213096) (b := 1610517) sub' (by decide)
  · exact good_sound (a := 345576) (b := 1610261) sub' (by decide)
  · exact good_sound (a := 344552) (b := 1086485) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1083413) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 40984) (b := 1069059) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 410984) (b := 1675925) sub' (by decide)
  · exact good_sound (a := 345448) (b := 1741461) sub' (by decide)
  · exact good_sound (a := 213096) (b := 1872405) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1609749) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 51 (extend g_s9 17 18) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18344) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 18344) (b := 1222743) sub' (by decide)
  · exact good_sound (a := 18344) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 18344) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 18344) (b := 1216597) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 279976) (b := 1741397) sub' (by decide)
  · exact good_sound (a := 278952) (b := 1217621) sub' (by decide)
  · exact good_sound (a := 18344) (b := 1214549) sub' (by decide)
  · exact good_sound (a := 18344) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 204920) (b := 1069059) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 18344) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 18344) (b := 1282133) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 51 _ sub' cert_5
  · exact good_sound (a := 18344) (b := 1740885) sub' (by decide)
  · exact good_sound (a := 18344) (b := 1216597) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1485143) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18088) (b := 1476949) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 336376) (b := 1069059) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1413461) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18088) (b := 2003285) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 67580) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 67576) (b := 1075203) sub' (by decide)
  · exact good_sound (a := 67576) (b := 1075203) sub' (by decide)
  · exact good_sound (a := 67576) (b := 1075203) sub' (by decide)
  · exact good_sound (a := 67576) (b := 1075203) sub' (by decide)
  · exact good_sound (a := 67576) (b := 1075203) sub' (by decide)
  · exact good_sound (a := 67576) (b := 1075203) sub' (by decide)
  · exact good_sound (a := 67576) (b := 1075203) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 69628) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 71676) (b := 1067011) sub' (by decide)
  · exact good_sound (a := 75768) (b := 1069059) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 100344) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 67576) (b := 1075203) sub' (by decide)
  · exact good_sound (a := 198648) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 329720) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 591864) (b := 1069059) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 533162) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 590844) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 524968) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 590840) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 524968) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 590840) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 524968) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 590840) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 524968) (b := 1480021) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 535210) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 537258) (b := 1477973) sub' (by decide)
  · exact good_sound (a := 533160) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 541352) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 623608) (b := 1069059) sub' (by decide)
  · exact good_sound (a := 590504) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 656040) (b := 1414485) sub' (by decide)
  · exact good_sound (a := 852984) (b := 1069059) sub' (by decide)
  · exact absurd rfl hne
  · exact node_3 deg sub'

private def g_s12 : Graph := extend g_s1 14 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 50 (extend g_s12 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 49 (extend g_s12 5 2) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 5 4

private def g_s14 : Graph := extend g_s13 2 5

private def g_s15 : Graph := extend g_s14 3 20

private def g_s16 : Graph := extend g_s15 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 48 (extend g_s16 15 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 47 (extend g_s16 15 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 46 (extend g_s16 15 18) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 45 (extend g_s16 15 20) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34845) (b := 1132514) sub' (by decide)
  · exact good_sound (a := 40986) (b := 1118181) sub' (by decide)
  · exact good_sound (a := 32796) (b := 1142755) sub' (by decide)
  · exact good_sound (a := 32792) (b := 1126375) sub' (by decide)
  · exact good_sound (a := 32792) (b := 1126375) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 559773) (b := 1459554) sub' (by decide)
  · exact sound deg 2 48 _ sub' cert_8
  · exact good_sound (a := 559645) (b := 1459554) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_9
  · exact good_sound (a := 43034) (b := 1120229) sub' (by decide)
  · exact good_sound (a := 36888) (b := 1118181) sub' (by decide)
  · exact good_sound (a := 40984) (b := 1120229) sub' (by decide)
  · exact good_sound (a := 49176) (b := 1120229) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 625309) (b := 1459554) sub' (by decide)
  · exact good_sound (a := 690845) (b := 1394018) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_10
  · exact good_sound (a := 559133) (b := 1459554) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_11

private theorem node_15 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 56) (b := 1054721) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 531113) (b := 1492310) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 531113) (b := 1492310) sub' (by decide)
  · exact good_sound (a := 56) (b := 1122241) sub' (by decide)
  · exact good_sound (a := 56) (b := 1056641) sub' (by decide)
  · exact good_sound (a := 56) (b := 1056513) sub' (by decide)
  · exact good_sound (a := 56) (b := 1056257) sub' (by decide)
  · exact good_sound (a := 56) (b := 1055745) sub' (by decide)
  · exact good_sound (a := 56) (b := 1054721) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 539305) (b := 1492310) sub' (by decide)
  · exact good_sound (a := 547497) (b := 1484118) sub' (by decide)
  · exact good_sound (a := 56) (b := 1155009) sub' (by decide)
  · exact good_sound (a := 56) (b := 1122177) sub' (by decide)
  · exact good_sound (a := 56) (b := 1187713) sub' (by decide)
  · exact good_sound (a := 56) (b := 1318401) sub' (by decide)
  · exact good_sound (a := 56) (b := 1579009) sub' (by decide)
  · exact good_sound (a := 56) (b := 1054721) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2061) (b := 1065010) sub' (by decide)
  · exact good_sound (a := 8202) (b := 1050677) sub' (by decide)
  · exact good_sound (a := 12) (b := 1075251) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 69581) (b := 1065010) sub' (by decide)
  · exact good_sound (a := 526989) (b := 1459554) sub' (by decide)
  · exact good_sound (a := 3853) (b := 1065010) sub' (by decide)
  · exact good_sound (a := 526861) (b := 1459554) sub' (by decide)
  · exact good_sound (a := 3085) (b := 1065010) sub' (by decide)
  · exact good_sound (a := 10250) (b := 1152981) sub' (by decide)
  · exact good_sound (a := 12298) (b := 1150933) sub' (by decide)
  · exact good_sound (a := 8200) (b := 1152981) sub' (by decide)
  · exact good_sound (a := 16392) (b := 1152981) sub' (by decide)
  · exact good_sound (a := 102349) (b := 1065010) sub' (by decide)
  · exact good_sound (a := 592525) (b := 1459554) sub' (by decide)
  · exact good_sound (a := 658061) (b := 1394018) sub' (by decide)
  · exact good_sound (a := 265741) (b := 1065010) sub' (by decide)
  · exact good_sound (a := 526349) (b := 1459554) sub' (by decide)
  · exact node_15 deg sub'

private theorem node_13 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 56) (b := 1058823) sub' (by decide)
  · exact good_sound (a := 56) (b := 1058823) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 56) (b := 1126343) sub' (by decide)
  · exact good_sound (a := 56) (b := 1060743) sub' (by decide)
  · exact good_sound (a := 56) (b := 1060615) sub' (by decide)
  · exact good_sound (a := 56) (b := 1060359) sub' (by decide)
  · exact good_sound (a := 56) (b := 1059847) sub' (by decide)
  · exact good_sound (a := 56) (b := 1058823) sub' (by decide)
  · exact good_sound (a := 56) (b := 1062919) sub' (by decide)
  · exact good_sound (a := 56) (b := 1058823) sub' (by decide)
  · exact good_sound (a := 56) (b := 1075207) sub' (by decide)
  · exact good_sound (a := 56) (b := 1159111) sub' (by decide)
  · exact good_sound (a := 56) (b := 1126279) sub' (by decide)
  · exact good_sound (a := 56) (b := 1191815) sub' (by decide)
  · exact good_sound (a := 56) (b := 1322503) sub' (by decide)
  · exact good_sound (a := 56) (b := 1583111) sub' (by decide)
  · exact good_sound (a := 56) (b := 1058823) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 44 (extend g_s12 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 43 (extend g_s12 5 15) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 42 (extend g_s12 5 19) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 50 _ sub' cert_6
  · exact good_sound (a := 8234) (b := 1150933) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_7
  · exact good_sound (a := 40) (b := 1159127) sub' (by decide)
  · exact node_13 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 625373) (b := 1328418) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_12
  · exact good_sound (a := 625629) (b := 1066018) sub' (by decide)
  · exact good_sound (a := 10282) (b := 1152981) sub' (by decide)
  · exact good_sound (a := 12330) (b := 1150933) sub' (by decide)
  · exact good_sound (a := 8232) (b := 1152981) sub' (by decide)
  · exact good_sound (a := 16424) (b := 1152981) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_13
  · exact good_sound (a := 690909) (b := 1393954) sub' (by decide)
  · exact good_sound (a := 625373) (b := 1459490) sub' (by decide)
  · exact good_sound (a := 625629) (b := 1328162) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_14
  · exact good_sound (a := 102365) (b := 1064994) sub' (by decide)

private def g_s17 : Graph := extend g_s1 14 7

private def g_s18 : Graph := extend g_s17 17 1

private def g_s19 : Graph := extend g_s18 10 1

private def g_s20 : Graph := extend g_s19 5 20

private def g_s21 : Graph := extend g_s20 3 20

private def g_s22 : Graph := extend g_s21 15 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 40 (extend g_s22 18 1) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact sound deg 3 40 _ sub' cert_15
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328056) (b := 1066626) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328056) (b := 1066626) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328168) (b := 1099799) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9898) (b := 1476949) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 336248) (b := 1066626) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1495381) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1413461) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 9898) (b := 2003285) sub' (by decide)
  · exact good_sound (a := 9898) (b := 1478997) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 32792) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 337258) (b := 1610389) sub' (by decide)
  · exact good_sound (a := 204906) (b := 1610517) sub' (by decide)
  · exact good_sound (a := 337386) (b := 1610261) sub' (by decide)
  · exact good_sound (a := 204906) (b := 1086485) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1083413) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 40984) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1101845) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 139370) (b := 1675925) sub' (by decide)
  · exact good_sound (a := 337258) (b := 1741461) sub' (by decide)
  · exact good_sound (a := 204906) (b := 1872405) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1609749) sub' (by decide)
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)

private theorem node_20 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2061) (b := 1066882) sub' (by decide)
  · exact good_sound (a := 8202) (b := 1050677) sub' (by decide)
  · exact good_sound (a := 12) (b := 1077123) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 75722) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 10122) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 271626) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 9738) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 9226) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 10250) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 12298) (b := 1739477) sub' (by decide)
  · exact good_sound (a := 8200) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 16392) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 108490) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 337162) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 139274) (b := 1675989) sub' (by decide)
  · exact good_sound (a := 271370) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 533514) (b := 1052725) sub' (by decide)
  · exact node_21 deg sub'

private theorem node_19 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2109) (b := 1066882) sub' (by decide)
  · exact good_sound (a := 8234) (b := 1150933) sub' (by decide)
  · exact good_sound (a := 60) (b := 1077123) sub' (by decide)
  · exact good_sound (a := 56) (b := 1077123) sub' (by decide)
  · exact good_sound (a := 56) (b := 1077123) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 271658) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 526909) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 9258) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 10282) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 12330) (b := 1739477) sub' (by decide)
  · exact good_sound (a := 8232) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 16424) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 32824) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 337194) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 139306) (b := 1675989) sub' (by decide)
  · exact good_sound (a := 271402) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 526397) (b := 1328514) sub' (by decide)
  · exact node_20 deg sub'

private theorem node_18 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_19 deg sub'
  · exact good_sound (a := 329084) (b := 1593987) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1222743) sub' (by decide)
  · exact good_sound (a := 329080) (b := 1600131) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1222743) sub' (by decide)
  · exact good_sound (a := 329080) (b := 1600131) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1222743) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1222743) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1222743) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 331132) (b := 1593987) sub' (by decide)
  · exact good_sound (a := 333180) (b := 1591939) sub' (by decide)
  · exact good_sound (a := 337272) (b := 1593987) sub' (by decide)
  · exact good_sound (a := 18344) (b := 1222743) sub' (by decide)
  · exact good_sound (a := 361848) (b := 1593987) sub' (by decide)
  · exact good_sound (a := 67496) (b := 1230935) sub' (by decide)
  · exact good_sound (a := 460152) (b := 1593987) sub' (by decide)
  · exact good_sound (a := 329080) (b := 1593987) sub' (by decide)
  · exact good_sound (a := 526248) (b := 1230935) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 39 (extend g_s17 17 10) = true := by
  decide +kernel

private def g_s23 : Graph := extend g_s17 17 14

private def g_s24 : Graph := extend g_s23 10 14

private def g_s25 : Graph := extend g_s24 5 20

private def g_s26 : Graph := extend g_s25 3 20

private def g_s27 : Graph := extend g_s26 15 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 37 (extend g_s27 18 14) = true := by
  decide +kernel

private theorem node_27 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 336362) (b := 1101845) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328168) (b := 1101845) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328168) (b := 1101845) sub' (by decide)
  · exact good_sound (a := 328168) (b := 1101845) sub' (by decide)
  · exact good_sound (a := 328168) (b := 1101845) sub' (by decide)
  · exact good_sound (a := 328168) (b := 1101845) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 338410) (b := 1101845) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 336360) (b := 1101845) sub' (by decide)
  · exact sound deg 3 37 _ sub' cert_17
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)
  · exact good_sound (a := 328168) (b := 1101845) sub' (by decide)
  · exact good_sound (a := 459240) (b := 1101845) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 18088) (b := 2003285) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1478997) sub' (by decide)

private theorem node_26 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1091607) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 32792) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 345448) (b := 1610389) sub' (by decide)
  · exact good_sound (a := 213096) (b := 1610517) sub' (by decide)
  · exact good_sound (a := 345576) (b := 1610261) sub' (by decide)
  · exact good_sound (a := 213096) (b := 1086485) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1083413) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 40984) (b := 1328514) sub' (by decide)
  · exact node_27 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 410984) (b := 1675925) sub' (by decide)
  · exact good_sound (a := 345448) (b := 1741461) sub' (by decide)
  · exact good_sound (a := 213096) (b := 1872405) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1609749) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)

private theorem node_25 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2061) (b := 1066882) sub' (by decide)
  · exact good_sound (a := 8202) (b := 1050677) sub' (by decide)
  · exact good_sound (a := 12) (b := 1077123) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 83912) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 18312) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 279816) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 17928) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 17416) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 10250) (b := 1298517) sub' (by decide)
  · exact good_sound (a := 12298) (b := 1296469) sub' (by decide)
  · exact good_sound (a := 8200) (b := 1298517) sub' (by decide)
  · exact good_sound (a := 16392) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 116680) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 345352) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 410888) (b := 1675989) sub' (by decide)
  · exact good_sound (a := 279560) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 541704) (b := 1052725) sub' (by decide)
  · exact node_26 deg sub'

private theorem node_24 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2109) (b := 1066882) sub' (by decide)
  · exact good_sound (a := 8234) (b := 1150933) sub' (by decide)
  · exact good_sound (a := 60) (b := 1077123) sub' (by decide)
  · exact good_sound (a := 56) (b := 1077123) sub' (by decide)
  · exact good_sound (a := 56) (b := 1077123) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 279848) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 526909) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 17448) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 10282) (b := 1298517) sub' (by decide)
  · exact good_sound (a := 12330) (b := 1296469) sub' (by decide)
  · exact good_sound (a := 8232) (b := 1298517) sub' (by decide)
  · exact good_sound (a := 16424) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 32824) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 345384) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 410920) (b := 1675989) sub' (by decide)
  · exact good_sound (a := 279592) (b := 1741525) sub' (by decide)
  · exact good_sound (a := 526397) (b := 1328514) sub' (by decide)
  · exact node_25 deg sub'

private theorem node_23 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 10154) (b := 1232981) sub' (by decide)
  · exact good_sound (a := 329084) (b := 1593987) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1239127) sub' (by decide)
  · exact good_sound (a := 329080) (b := 1600131) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1239127) sub' (by decide)
  · exact good_sound (a := 329080) (b := 1600131) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1239127) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1239127) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1239127) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12202) (b := 1232981) sub' (by decide)
  · exact good_sound (a := 14250) (b := 1230933) sub' (by decide)
  · exact good_sound (a := 10152) (b := 1232981) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 361848) (b := 1593987) sub' (by decide)
  · exact good_sound (a := 67496) (b := 1232981) sub' (by decide)
  · exact good_sound (a := 460152) (b := 1593987) sub' (by decide)
  · exact good_sound (a := 264104) (b := 1232981) sub' (by decide)
  · exact good_sound (a := 526248) (b := 1232981) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 36 (extend g_s17 17 18) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 35 (extend g_s17 17 20) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 198781) (b := 1328514) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 196732) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1328514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 723581) (b := 1328514) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_16
  · exact good_sound (a := 198780) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 200828) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 204920) (b := 1328514) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 229496) (b := 1328514) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1328514) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 36 _ sub' cert_18
  · exact good_sound (a := 723069) (b := 1328514) sub' (by decide)
  · exact sound deg 2 35 _ sub' cert_19

private def g_s28 : Graph := extend g_s1 14 9

private def g_s29 : Graph := extend g_s28 18 1

private def g_s30 : Graph := extend g_s29 10 1

private def g_s31 : Graph := extend g_s30 7 20

private def g_s32 : Graph := extend g_s31 5 20

private def g_s33 : Graph := extend g_s32 3 20

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 34 (extend g_s33 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 33 (extend g_s33 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 32 (extend g_s33 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 31 (extend g_s33 2 15) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 30 (extend g_s33 2 18) = true := by
  decide +kernel

private theorem node_33 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 75770) (b := 1052677) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_20
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 108506) (b := 1052709) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_21
  · exact good_sound (a := 75642) (b := 1052805) sub' (by decide)
  · exact sound deg 2 32 _ sub' cert_22
  · exact good_sound (a := 336378) (b := 1577477) sub' (by decide)
  · exact good_sound (a := 336378) (b := 1053701) sub' (by decide)
  · exact good_sound (a := 75770) (b := 1050629) sub' (by decide)
  · exact good_sound (a := 75770) (b := 1052677) sub' (by decide)
  · exact good_sound (a := 83962) (b := 1060869) sub' (by decide)
  · exact good_sound (a := 75770) (b := 1069061) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_23
  · exact good_sound (a := 141178) (b := 1118341) sub' (by decide)
  · exact good_sound (a := 75642) (b := 1183877) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_24
  · exact good_sound (a := 75770) (b := 1576965) sub' (by decide)
  · exact good_sound (a := 75770) (b := 1052677) sub' (by decide)

private theorem node_32 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2061) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 8202) (b := 1050677) sub' (by decide)
  · exact good_sound (a := 12) (b := 1076739) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 75722) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 10122) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 9994) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 9738) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 9226) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 10250) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 12298) (b := 1674069) sub' (by decide)
  · exact good_sound (a := 8200) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 16392) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 108490) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 75530) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 141066) (b := 1151189) sub' (by decide)
  · exact good_sound (a := 270346) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 533514) (b := 1216725) sub' (by decide)
  · exact node_33 deg sub'

private theorem node_31 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2109) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 8234) (b := 1149141) sub' (by decide)
  · exact good_sound (a := 60) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 56) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 56) (b := 1076739) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10026) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 9770) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 9258) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 10282) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 12330) (b := 1674069) sub' (by decide)
  · exact good_sound (a := 8232) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 16424) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 32824) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 75562) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 141098) (b := 1151189) sub' (by decide)
  · exact good_sound (a := 270378) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 533546) (b := 1216725) sub' (by decide)
  · exact node_32 deg sub'

private theorem node_30 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67837) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 8362) (b := 1216341) sub' (by decide)
  · exact good_sound (a := 65788) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 65784) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 65784) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 65784) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 65784) (b := 1076739) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9386) (b := 1741653) sub' (by decide)
  · exact good_sound (a := 10410) (b := 1741653) sub' (by decide)
  · exact good_sound (a := 12458) (b := 1739605) sub' (by decide)
  · exact good_sound (a := 8360) (b := 1741653) sub' (by decide)
  · exact good_sound (a := 16552) (b := 1741653) sub' (by decide)
  · exact good_sound (a := 98552) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 65784) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 131240) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 270506) (b := 1741653) sub' (by decide)
  · exact good_sound (a := 592125) (b := 1066498) sub' (by decide)
  · exact node_31 deg sub'

private theorem node_29 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_30 deg sub'
  · exact good_sound (a := 329212) (b := 1593859) sub' (by decide)
  · exact good_sound (a := 1704) (b := 1485143) sub' (by decide)
  · exact good_sound (a := 329208) (b := 1591811) sub' (by decide)
  · exact good_sound (a := 1704) (b := 1485143) sub' (by decide)
  · exact good_sound (a := 329208) (b := 1591811) sub' (by decide)
  · exact good_sound (a := 1704) (b := 1485143) sub' (by decide)
  · exact good_sound (a := 329208) (b := 1591811) sub' (by decide)
  · exact good_sound (a := 1704) (b := 1485143) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 331260) (b := 1593859) sub' (by decide)
  · exact good_sound (a := 333308) (b := 1591811) sub' (by decide)
  · exact good_sound (a := 337400) (b := 1593859) sub' (by decide)
  · exact good_sound (a := 18088) (b := 1485143) sub' (by decide)
  · exact good_sound (a := 361976) (b := 1593859) sub' (by decide)
  · exact good_sound (a := 67240) (b := 1493335) sub' (by decide)
  · exact good_sound (a := 460280) (b := 1593859) sub' (by decide)
  · exact good_sound (a := 329208) (b := 1593859) sub' (by decide)
  · exact good_sound (a := 525992) (b := 1493335) sub' (by decide)
  · exact absurd (by decide) hn

private def g_s34 : Graph := extend g_s28 18 14

private def g_s35 : Graph := extend g_s34 10 14

private def g_s36 : Graph := extend g_s35 7 20

private def g_s37 : Graph := extend g_s36 5 20

private def g_s38 : Graph := extend g_s37 3 20

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 29 (extend g_s38 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 28 (extend g_s38 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 27 (extend g_s38 2 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 26 (extend g_s38 2 15) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 25 (extend g_s38 2 18) = true := by
  decide +kernel

private theorem node_38 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s38 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s38 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 83960) (b := 1052677) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1058823) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 116696) (b := 1052709) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_25
  · exact good_sound (a := 83832) (b := 1052805) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_26
  · exact good_sound (a := 345592) (b := 1577477) sub' (by decide)
  · exact good_sound (a := 344568) (b := 1053701) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1050629) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1052677) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1060869) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_27
  · exact sound deg 2 26 _ sub' cert_28
  · exact good_sound (a := 149368) (b := 1118341) sub' (by decide)
  · exact good_sound (a := 83832) (b := 1183877) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_29
  · exact good_sound (a := 83960) (b := 1576965) sub' (by decide)
  · exact good_sound (a := 83960) (b := 1052677) sub' (by decide)

private theorem node_37 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2061) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 8202) (b := 1050677) sub' (by decide)
  · exact good_sound (a := 12) (b := 1076739) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 83912) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 18312) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 18184) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 17928) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 17416) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 10250) (b := 1429845) sub' (by decide)
  · exact good_sound (a := 12298) (b := 1427797) sub' (by decide)
  · exact good_sound (a := 8200) (b := 1429845) sub' (by decide)
  · exact good_sound (a := 16392) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 116680) (b := 1052725) sub' (by decide)
  · exact good_sound (a := 83720) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 149256) (b := 1151189) sub' (by decide)
  · exact good_sound (a := 279560) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 541704) (b := 1216725) sub' (by decide)
  · exact node_38 deg sub'

private theorem node_36 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2109) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 8234) (b := 1149141) sub' (by decide)
  · exact good_sound (a := 60) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 56) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 56) (b := 1076739) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18216) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 17960) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 17448) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 10282) (b := 1429845) sub' (by decide)
  · exact good_sound (a := 12330) (b := 1427797) sub' (by decide)
  · exact good_sound (a := 8232) (b := 1429845) sub' (by decide)
  · exact good_sound (a := 16424) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 32824) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 83752) (b := 1216725) sub' (by decide)
  · exact good_sound (a := 149288) (b := 1151189) sub' (by decide)
  · exact good_sound (a := 279592) (b := 1676117) sub' (by decide)
  · exact good_sound (a := 541736) (b := 1216725) sub' (by decide)
  · exact node_37 deg sub'

private theorem node_35 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67837) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 8362) (b := 1216341) sub' (by decide)
  · exact good_sound (a := 65788) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 65784) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 65784) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 65784) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 65784) (b := 1076739) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17576) (b := 1741653) sub' (by decide)
  · exact good_sound (a := 10410) (b := 1495381) sub' (by decide)
  · exact good_sound (a := 12458) (b := 1493333) sub' (by decide)
  · exact good_sound (a := 8360) (b := 1495381) sub' (by decide)
  · exact good_sound (a := 16552) (b := 1741653) sub' (by decide)
  · exact good_sound (a := 98552) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 65784) (b := 1076739) sub' (by decide)
  · exact good_sound (a := 131240) (b := 1429845) sub' (by decide)
  · exact good_sound (a := 279720) (b := 1741653) sub' (by decide)
  · exact good_sound (a := 592125) (b := 1066498) sub' (by decide)
  · exact node_36 deg sub'

private theorem node_34 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 9898) (b := 1495381) sub' (by decide)
  · exact good_sound (a := 329212) (b := 1593859) sub' (by decide)
  · exact good_sound (a := 1704) (b := 1501527) sub' (by decide)
  · exact good_sound (a := 329208) (b := 1600003) sub' (by decide)
  · exact good_sound (a := 1704) (b := 1501527) sub' (by decide)
  · exact good_sound (a := 329208) (b := 1600003) sub' (by decide)
  · exact good_sound (a := 1704) (b := 1501527) sub' (by decide)
  · exact good_sound (a := 329208) (b := 1600003) sub' (by decide)
  · exact good_sound (a := 1704) (b := 1501527) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 11946) (b := 1495381) sub' (by decide)
  · exact good_sound (a := 13994) (b := 1493333) sub' (by decide)
  · exact good_sound (a := 9896) (b := 1495381) sub' (by decide)
  · exact node_35 deg sub'
  · exact good_sound (a := 361976) (b := 1593859) sub' (by decide)
  · exact good_sound (a := 67240) (b := 1495381) sub' (by decide)
  · exact good_sound (a := 132776) (b := 1429845) sub' (by decide)
  · exact good_sound (a := 329208) (b := 1593859) sub' (by decide)
  · exact good_sound (a := 525992) (b := 1495381) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 24 (extend g_s28 18 20) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 330237) (b := 1066498) sub' (by decide)
  · exact node_29 deg sub'
  · exact good_sound (a := 328188) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1066498) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 330236) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 332284) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 336376) (b := 1066498) sub' (by decide)
  · exact node_34 deg sub'
  · exact good_sound (a := 360952) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1066498) sub' (by decide)
  · exact good_sound (a := 459256) (b := 1066498) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 854525) (b := 1066498) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_30

private def g_s39 : Graph := extend g_s1 14 19

private def g_s40 : Graph := extend g_s39 9 20

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 23 (extend g_s40 19 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 22 (extend g_s40 19 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 21 (extend g_s40 19 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 20 (extend g_s40 19 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 19 (extend g_s40 19 15) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 18 (extend g_s40 19 18) = true := by
  decide +kernel

private theorem node_40 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s40 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s40 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 533162) (b := 1480021) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_31
  · exact good_sound (a := 524968) (b := 1480021) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_32
  · exact good_sound (a := 524968) (b := 1480021) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_33
  · exact good_sound (a := 524968) (b := 1480021) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_34
  · exact good_sound (a := 524968) (b := 1480021) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 535210) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 537258) (b := 1477973) sub' (by decide)
  · exact good_sound (a := 533160) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 541352) (b := 1480021) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_35
  · exact good_sound (a := 590504) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 656040) (b := 1414485) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_36
  · exact absurd rfl hne
  · exact good_sound (a := 69629) (b := 1589250) sub' (by decide)

private theorem node_39 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s39 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s39 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 68605) (b := 1590274) sub' (by decide)
  · exact good_sound (a := 8874) (b := 1477973) sub' (by decide)
  · exact good_sound (a := 66556) (b := 1599491) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1599491) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1599491) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1599491) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1599491) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1599491) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1599491) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10922) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 12970) (b := 1477973) sub' (by decide)
  · exact good_sound (a := 8872) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 17064) (b := 1480021) sub' (by decide)
  · exact good_sound (a := 99320) (b := 1590274) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1599491) sub' (by decide)
  · exact good_sound (a := 131752) (b := 1414485) sub' (by decide)
  · exact good_sound (a := 328696) (b := 1590274) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_40 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 69629) (b := 1064962) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 527021) (b := 1492306) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 527037) (b := 1459522) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 592637) (b := 1328386) sub' (by decide)
  · exact node_28 deg sub'
  · exact good_sound (a := 592893) (b := 1065986) sub' (by decide)
  · exact good_sound (a := 71677) (b := 1067010) sub' (by decide)
  · exact good_sound (a := 69629) (b := 1069058) sub' (by decide)
  · exact good_sound (a := 69629) (b := 1073154) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 527037) (b := 1492290) sub' (by decide)
  · exact good_sound (a := 658173) (b := 1393922) sub' (by decide)
  · exact good_sound (a := 592637) (b := 1459458) sub' (by decide)
  · exact good_sound (a := 592893) (b := 1328130) sub' (by decide)
  · exact node_39 deg sub'
  · exact good_sound (a := 69629) (b := 1064962) sub' (by decide)

private def g_s41 : Graph := extend g_0 20 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 17 (extend g_s41 15 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 2 16 (extend g_s41 15 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 2 15 (extend g_s41 15 18) = true := by
  decide +kernel

private def g_s42 : Graph := extend g_s41 15 20

private def g_s43 : Graph := extend g_s42 18 20

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 2 14 (extend g_s43 10 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 2 13 (extend g_s43 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 2 12 (extend g_s43 10 15) = true := by
  decide +kernel

private theorem node_43 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s43 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s43 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 75754) (b := 1085461) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_40
  · exact good_sound (a := 67560) (b := 1091607) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_41
  · exact good_sound (a := 67560) (b := 1091607) sub' (by decide)
  · exact good_sound (a := 67560) (b := 1091607) sub' (by decide)
  · exact good_sound (a := 67560) (b := 1091607) sub' (by decide)
  · exact good_sound (a := 67560) (b := 1091607) sub' (by decide)
  · exact good_sound (a := 67560) (b := 1091607) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 77802) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 79850) (b := 1083413) sub' (by decide)
  · exact good_sound (a := 75752) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 83944) (b := 1085461) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_42
  · exact good_sound (a := 67560) (b := 1091607) sub' (by decide)
  · exact good_sound (a := 198632) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 329704) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 591848) (b := 1085461) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_42 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s42 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s42 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 371035) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 368986) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 360796) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 360792) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 360792) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 328168) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 360792) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 328168) (b := 1085461) sub' (by decide)
  · exact good_sound (a := 360792) (b := 1050272) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 371034) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 373082) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 368984) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 377176) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 360792) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 360792) (b := 1050272) sub' (by decide)
  · exact good_sound (a := 491864) (b := 1050272) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 895323) (b := 1050272) sub' (by decide)
  · exact node_43 deg sub'

private theorem node_41 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s41 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s41 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 43035) (b := 1443168) sub' (by decide)
  · exact good_sound (a := 40986) (b := 1443168) sub' (by decide)
  · exact good_sound (a := 32796) (b := 1443168) sub' (by decide)
  · exact good_sound (a := 32792) (b := 1443168) sub' (by decide)
  · exact good_sound (a := 32792) (b := 1443168) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 567963) (b := 1443168) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_37
  · exact good_sound (a := 567835) (b := 1443168) sub' (by decide)
  · exact sound deg 2 16 _ sub' cert_38
  · exact good_sound (a := 43034) (b := 1443168) sub' (by decide)
  · exact good_sound (a := 45082) (b := 1443168) sub' (by decide)
  · exact good_sound (a := 40984) (b := 1443168) sub' (by decide)
  · exact good_sound (a := 49176) (b := 1443168) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 633499) (b := 1443168) sub' (by decide)
  · exact good_sound (a := 699035) (b := 1377632) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_39
  · exact good_sound (a := 567323) (b := 1443168) sub' (by decide)
  · exact node_42 deg sub'

private def g_s44 : Graph := extend g_0 20 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 2 11 (extend g_s44 17 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 2 10 (extend g_s44 17 18) = true := by
  decide +kernel

private def g_s45 : Graph := extend g_s44 17 20

private def g_s46 : Graph := extend g_s45 18 20

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 2 9 (extend g_s46 10 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 2 8 (extend g_s46 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 2 7 (extend g_s46 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 6 (extend g_s46 10 15) = true := by
  decide +kernel

private theorem node_46 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s46 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s46 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 10154) (b := 1216597) sub' (by decide)
  · exact sound deg 2 9 _ sub' cert_45
  · exact good_sound (a := 1960) (b := 1222743) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_46
  · exact good_sound (a := 1960) (b := 1222743) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_47
  · exact good_sound (a := 1960) (b := 1222743) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1222743) sub' (by decide)
  · exact good_sound (a := 1960) (b := 1222743) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12202) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 14250) (b := 1214549) sub' (by decide)
  · exact good_sound (a := 10152) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 18344) (b := 1216597) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_48
  · exact good_sound (a := 67496) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 132776) (b := 1413461) sub' (by decide)
  · exact good_sound (a := 264104) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 526248) (b := 1216597) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_45 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s45 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s45 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 338299) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 336250) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 328060) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 328056) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 328056) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 328056) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 328056) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 262568) (b := 1216597) sub' (by decide)
  · exact good_sound (a := 328056) (b := 1050240) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 338298) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 340346) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 336248) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 344440) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 360824) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 328056) (b := 1050240) sub' (by decide)
  · exact good_sound (a := 459128) (b := 1050240) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 862587) (b := 1050240) sub' (by decide)
  · exact node_46 deg sub'

private theorem node_44 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s44 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s44 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 206971) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 204922) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 196732) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1312128) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 731771) (b := 1312128) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_43
  · exact good_sound (a := 206970) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 209018) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 204920) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 213112) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 229496) (b := 1312128) sub' (by decide)
  · exact good_sound (a := 196728) (b := 1312128) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 10 _ sub' cert_44
  · exact good_sound (a := 731259) (b := 1312128) sub' (by decide)
  · exact node_45 deg sub'

private def g_s47 : Graph := extend g_0 20 9

private def g_s48 : Graph := extend g_s47 18 20

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 2 5 (extend g_s48 14 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 2 4 (extend g_s48 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 2 3 (extend g_s48 14 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_52 : check 2 24 (extend g_s48 14 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_53 : check 2 2 (extend g_s48 14 19) = true := by
  decide +kernel

private theorem node_48 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s48 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s48 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 5 _ sub' cert_49
  · exact good_sound (a := 69629) (b := 1064962) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3757) (b := 1491282) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_50
  · exact good_sound (a := 3773) (b := 1458498) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_51
  · exact good_sound (a := 69373) (b := 1327362) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_52
  · exact good_sound (a := 592893) (b := 1065986) sub' (by decide)
  · exact good_sound (a := 71677) (b := 1067010) sub' (by decide)
  · exact good_sound (a := 69629) (b := 1069058) sub' (by decide)
  · exact good_sound (a := 69629) (b := 1073154) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3773) (b := 1491266) sub' (by decide)
  · exact good_sound (a := 134909) (b := 1392898) sub' (by decide)
  · exact good_sound (a := 69373) (b := 1458434) sub' (by decide)
  · exact good_sound (a := 69629) (b := 1327106) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_53
  · exact good_sound (a := 69629) (b := 1064962) sub' (by decide)

private theorem node_47 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s47 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s47 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 338427) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 336378) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 328188) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1050112) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 338426) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 340474) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 336376) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 344568) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 360952) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1050112) sub' (by decide)
  · exact good_sound (a := 459256) (b := 1050112) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 862715) (b := 1050112) sub' (by decide)
  · exact node_48 deg sub'

private def g_s49 : Graph := extend g_0 20 19

private def g_s50 : Graph := extend g_s49 9 20

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_54 : check 2 1 (extend g_s50 18 19) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_55 : check 2 0 (extend g_s50 18 20) = true := by
  decide +kernel

private theorem node_50 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s50 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s50 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 338427) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 336378) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 328188) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1573888) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 338426) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 340474) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 336376) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 344568) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 360952) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 328184) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 459256) (b := 1573888) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 1 _ sub' cert_54
  · exact sound deg 2 0 _ sub' cert_55

private theorem node_49 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s49 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s49 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 76795) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 74746) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 66556) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1573888) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 76794) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 78842) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 74744) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 82936) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 99320) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 66552) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 197624) (b := 1573888) sub' (by decide)
  · exact good_sound (a := 328696) (b := 1573888) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_50 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 535211) (b := 1475924) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 535211) (b := 1475920) sub' (by decide)
  · exact node_41 deg sub'
  · exact good_sound (a := 535227) (b := 1443136) sub' (by decide)
  · exact node_44 deg sub'
  · exact good_sound (a := 600827) (b := 1312000) sub' (by decide)
  · exact node_47 deg sub'
  · exact good_sound (a := 601083) (b := 1049600) sub' (by decide)
  · exact good_sound (a := 537259) (b := 1477972) sub' (by decide)
  · exact good_sound (a := 535211) (b := 1480020) sub' (by decide)
  · exact good_sound (a := 543403) (b := 1484116) sub' (by decide)
  · exact good_sound (a := 535211) (b := 1492308) sub' (by decide)
  · exact good_sound (a := 535227) (b := 1475904) sub' (by decide)
  · exact good_sound (a := 666363) (b := 1377536) sub' (by decide)
  · exact good_sound (a := 600827) (b := 1443072) sub' (by decide)
  · exact good_sound (a := 601083) (b := 1311744) sub' (by decide)
  · exact node_49 deg sub'
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29253

theorem PEqualNP.Outside.L_lib_29253 :
  let N : List (List ℕ) := [[11, 12], [13, 14], [3, 4], [4, 5], [5, 15], [6, 7], [16, 17], [8, 9], [9, 18], [10, 19], [0, 20], [1, 2, 12], [1, 2], [2, 3, 14], [2, 3], [5, 6], [7, 8, 17], [7, 8], [9, 10], [0, 10], [0, 1]]
  ∀ M : List (List ℕ), M.length = 21 →
    (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 20 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29253.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
