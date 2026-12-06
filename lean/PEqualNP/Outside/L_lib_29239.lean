import Mathlib

namespace PEqualNP.Outside.L_lib_29239

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 9 ∧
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
  a.testBit 0 && b.testBit 9 && closed g a && closed g b &&
    (List.range 21).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 21, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 21) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 21) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(18, [390, 493, 390, 494, 390, 495, 390, 496, 390, 497, 390, 497, 390, 498, 390, 499, 390, 500, 0, 0, 0]), (16, [483, 484, 483, 485, 483, 486, 483, 487, 483, 488, 483, 488, 483, 489, 483, 490, 0, 0, 0, 491, 492]), (14, [472, 473, 472, 474, 472, 475, 472, 476, 472, 477, 472, 477, 472, 478, 0, 0, 0, 479, 480, 481, 482]), (12, [460, 461, 460, 462, 460, 463, 460, 464, 460, 465, 460, 465, 0, 0, 0, 466, 467, 468, 469, 470, 471]), (8, [453, 453, 453, 453, 453, 453, 453, 453, 0, 0, 0, 454, 455, 417, 456, 419, 457, 421, 458, 423, 459]), (19, [0, 425, 444, 427, 445, 429, 446, 447, 6, 222, 222, 222, 222, 222, 222, 222, 222, 222, 222, 0, 0]), (7, [210, 210, 210, 210, 210, 210, 210, 0, 0, 0, 211, 448, 433, 449, 435, 450, 437, 451, 439, 452, 441]), (8, [442, 413, 442, 413, 442, 442, 442, 442, 0, 0, 0, 443, 416, 417, 418, 419, 420, 421, 422, 423, 424]), (19, [0, 425, 426, 427, 428, 429, 430, 431, 9, 222, 222, 222, 222, 222, 222, 222, 222, 222, 222, 0, 0]), (7, [210, 210, 210, 210, 210, 210, 210, 0, 0, 0, 211, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441]), (8, [413, 413, 413, 413, 413, 414, 413, 414, 0, 0, 0, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424]), (5, [173, 173, 173, 173, 173, 0, 0, 0, 174, 12, 188, 405, 406, 407, 408, 409, 410, 411, 370, 412, 198]), (7, [175, 175, 175, 175, 175, 175, 396, 0, 0, 0, 177, 397, 398, 399, 400, 401, 402, 403, 364, 404, 187]), (18, [390, 391, 390, 392, 390, 393, 390, 394, 390, 395, 390, 395, 395, 395, 395, 395, 395, 395, 0, 0, 0]), (8, [222, 222, 222, 222, 222, 222, 222, 222, 0, 0, 0, 381, 223, 382, 383, 384, 385, 386, 387, 388, 389]), (1, [276, 0, 0, 0, 372, 345, 373, 347, 16, 349, 380, 349, 349, 349, 349, 349, 349, 349, 349, 349, 349]), (7, [210, 210, 210, 210, 210, 210, 210, 0, 0, 0, 211, 374, 213, 375, 215, 376, 217, 377, 378, 379, 221]), (5, [173, 173, 173, 173, 173, 0, 0, 0, 174, 18, 188, 366, 190, 367, 192, 368, 194, 369, 370, 371, 198]), (7, [175, 175, 175, 175, 175, 175, 263, 0, 0, 0, 177, 360, 179, 361, 181, 362, 183, 363, 364, 365, 187]), (4, [165, 165, 165, 165, 0, 0, 0, 358, 167, 359, 169, 359, 170, 359, 359, 359, 359, 359, 359, 359, 359]), (7, [146, 146, 146, 146, 245, 146, 245, 0, 0, 0, 148, 352, 150, 353, 152, 354, 154, 355, 356, 357, 158]), (5, [240, 240, 240, 132, 240, 0, 0, 0, 133, 134, 135, 134, 307, 134, 134, 134, 134, 134, 134, 134, 351]), (1, [224, 0, 0, 0, 344, 345, 346, 347, 348, 349, 350, 349, 349, 349, 349, 349, 349, 349, 349, 349, 349]), (8, [222, 222, 222, 222, 222, 222, 222, 222, 0, 0, 0, 339, 223, 340, 341, 342, 343, 127, 128, 129, 130]), (1, [276, 0, 0, 0, 329, 298, 330, 300, 25, 234, 336, 234, 337, 234, 338, 234, 288, 303, 289, 305, 290]), (7, [210, 210, 210, 210, 210, 210, 210, 0, 0, 0, 211, 331, 213, 332, 215, 333, 217, 334, 219, 335, 221]), (5, [173, 173, 173, 173, 173, 0, 0, 0, 174, 27, 188, 324, 190, 325, 192, 326, 194, 327, 196, 328, 198]), (7, [175, 175, 175, 175, 175, 175, 263, 0, 0, 0, 177, 319, 179, 320, 181, 321, 183, 322, 185, 323, 187]), (4, [165, 165, 165, 165, 0, 0, 0, 314, 167, 257, 169, 257, 170, 257, 257, 257, 257, 315, 316, 317, 318]), (7, [146, 146, 146, 146, 245, 146, 245, 0, 0, 0, 148, 309, 150, 310, 152, 311, 154, 312, 156, 313, 158]), (5, [240, 240, 240, 132, 240, 0, 0, 0, 133, 134, 135, 134, 307, 134, 134, 134, 134, 134, 134, 134, 308]), (1, [224, 0, 0, 0, 297, 298, 299, 300, 301, 234, 302, 234, 234, 234, 234, 234, 234, 303, 304, 305, 306])],
    [(8, [222, 222, 222, 222, 222, 222, 222, 222, 0, 0, 0, 291, 292, 293, 294, 295, 296, 127, 128, 129, 130]), (1, [276, 0, 0, 0, 277, 226, 278, 228, 34, 230, 285, 230, 286, 230, 287, 234, 288, 236, 289, 238, 290]), (7, [210, 210, 210, 210, 210, 210, 210, 0, 0, 0, 211, 279, 280, 281, 215, 282, 217, 283, 219, 284, 221]), (5, [173, 173, 173, 173, 173, 0, 0, 0, 174, 36, 188, 270, 271, 272, 192, 273, 194, 274, 196, 275, 198]), (7, [175, 175, 175, 175, 175, 175, 263, 0, 0, 0, 177, 264, 265, 266, 181, 267, 183, 268, 185, 269, 187]), (4, [165, 165, 165, 165, 0, 0, 0, 252, 167, 253, 169, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262]), (7, [146, 146, 146, 146, 245, 146, 245, 0, 0, 0, 148, 246, 247, 248, 152, 249, 154, 250, 156, 251, 158]), (5, [240, 240, 240, 132, 240, 0, 0, 0, 133, 134, 135, 134, 241, 242, 243, 134, 134, 134, 134, 134, 244]), (1, [224, 0, 0, 0, 225, 226, 227, 228, 229, 230, 231, 230, 232, 230, 233, 234, 235, 236, 237, 238, 239]), (8, [222, 222, 222, 222, 222, 222, 222, 222, 0, 0, 0, 121, 223, 123, 124, 125, 126, 127, 128, 129, 130]), (7, [210, 210, 210, 210, 210, 210, 210, 0, 0, 0, 211, 205, 213, 206, 215, 207, 217, 208, 219, 209, 221]), (7, [210, 210, 210, 210, 210, 210, 210, 0, 0, 0, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221]), (7, [204, 204, 204, 204, 204, 204, 204, 0, 0, 0, 177, 205, 179, 206, 181, 207, 183, 208, 185, 209, 187]), (6, [199, 199, 199, 199, 199, 199, 0, 0, 0, 200, 201, 200, 202, 200, 200, 200, 200, 200, 200, 200, 203]), (5, [173, 173, 173, 173, 173, 0, 0, 0, 174, 47, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198]), (7, [175, 175, 175, 175, 175, 175, 176, 0, 0, 0, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187]), (4, [165, 165, 165, 165, 0, 0, 0, 171, 167, 172, 169, 172, 170, 172, 172, 172, 172, 172, 172, 172, 172]), (4, [165, 165, 165, 165, 0, 0, 0, 166, 167, 168, 169, 168, 170, 168, 168, 168, 168, 168, 168, 168, 168]), (8, [119, 164, 119, 164, 119, 164, 119, 164, 0, 0, 0, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130]), (6, [159, 159, 159, 159, 114, 159, 0, 0, 0, 160, 161, 160, 162, 160, 160, 160, 160, 160, 160, 160, 163]), (7, [146, 146, 146, 146, 147, 146, 147, 0, 0, 0, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158]), (5, [131, 132, 131, 132, 131, 0, 0, 0, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145]), (8, [119, 120, 119, 120, 119, 120, 119, 120, 0, 0, 0, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130]), (6, [113, 113, 114, 113, 113, 113, 0, 0, 0, 115, 116, 115, 117, 115, 115, 115, 115, 115, 115, 115, 118]), (4, [105, 105, 106, 105, 0, 0, 0, 107, 108, 109, 110, 109, 111, 109, 109, 109, 109, 109, 109, 109, 112]), (7, [92, 92, 93, 92, 93, 92, 93, 0, 0, 0, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104]), (5, [77, 78, 77, 77, 77, 0, 0, 0, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91]), (3, [60, 61, 60, 0, 0, 0, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76])]]

def leaves : List (List (Nat × Nat)) := [
  [(13, 1762), (11, 1048308), (1355, 1047220), (1379, 1047180), (1291, 1047220), (1507, 1047052), (1035, 1047412), (1046541, 1762), (1044493, 1762), (1040397, 6882), (1032205, 6882), (1015821, 27362), (983053, 27362), (917517, 109282), (786445, 109282), (524301, 436962), (1048589, 436962), (61, 1666), (43, 1048276), (1323, 1047252), (1411, 1047084), (1067, 1047380), (1046589, 1666), (1044541, 1666), (1040445, 6786), (1032253, 6786), (1015869, 27266), (983101, 27266), (917565, 109186), (786493, 109186), (524349, 436866), (1048637, 436866)],
  [(171, 1048404), (253, 1538), (1195, 1047380), (698539, 1398612), (4267, 1043284), (696491, 1399636), (16555, 1030996), (688299, 1407828), (65707, 981844), (655531, 1440596), (262315, 785236), (524459, 1571668), (1048747, 1047380), (27, 1048260), (21, 1770), (1387, 1047188), (1307, 1047236), (1515, 1047060), (1051, 1047364), (4123, 1043268), (1048603, 1047364), (123, 1048324), (85, 1706), (1451, 1047124), (1147, 1047300), (4219, 1043204), (1048699, 1047300), (341, 1706), (507, 1048068), (1046869, 1706), (1044821, 1706), (1040725, 6826)],
  [(1032533, 6826), (1016149, 27306), (983381, 27306), (917845, 109226), (786773, 109226), (524629, 436906), (1048917, 436906), (53, 1674), (47, 1048272), (1327, 1047248), (1423, 1047088), (1071, 1047376), (1046581, 1674), (1044533, 1674), (1040437, 6794), (1032245, 6794), (1015861, 27274), (983093, 27274), (917557, 109194), (786485, 109194), (524341, 436874), (1048629, 436874), (175, 1048400), (245, 1546), (1199, 1047376), (698543, 1398608), (4271, 1043280), (696495, 1399632), (16559, 1030992), (688303, 1407824), (65711, 981840), (655535, 1440592)],
  [(262319, 785232), (524463, 1571664), (1048751, 1047376), (111, 1048336), (1455, 1047120), (1135, 1047312), (4207, 1043216), (1048687, 1047312), (495, 1048080), (31, 1048256), (1387, 2095764), (1311, 1047232), (1515, 2095636), (1055, 1047360), (4127, 1043264), (1391, 2095760), (1519, 2095632), (63, 1048256), (1343, 1047232), (191, 1048384), (213, 1578), (1215, 1047360), (698559, 1398592), (4287, 1043264), (696511, 1399616), (16575, 1030976), (688319, 1407808), (65727, 981824), (655551, 1440576), (262335, 785216), (524479, 1571648), (1048767, 1047360)],
  [(1087, 1047360), (698431, 1398464), (4159, 1043264), (696383, 1399616), (16447, 1030976), (688191, 1407808), (65599, 981824), (655423, 1440576), (262207, 785216), (524351, 1571648), (1048639, 1047360), (127, 2096896), (1471, 1047104), (1151, 2095872), (4223, 2091776), (1048661, 436906), (255, 2096640), (698623, 1398272), (696575, 1400320), (688383, 1408512), (655615, 1441280), (524543, 1572352), (255, 1048320), (1279, 1047296), (698623, 1398528), (4351, 1043200), (696575, 1399552), (16639, 1030912), (688383, 1407744), (65791, 981760), (655615, 1440512), (262399, 785152)],
  [(524543, 1571584), (1048831, 1047296), (511, 1048064), (4607, 1043968), (3, 1784), (21843, 1026732), (1373, 31394), (21827, 1026732), (1405, 31362), (21763, 1026732), (1533, 31234), (21507, 1026940), (20483, 1026940), (16387, 1031036), (1533, 129538), (1533, 96770), (1533, 424450), (1533, 293378), (1533, 1604098), (1533, 1079810), (55, 1672), (20527, 1026896), (1024045, 23378), (16431, 1030992), (1421, 1079858), (247, 1544), (1026221, 22354), (20655, 1026896), (1024173, 23378), (1015981, 31570), (917677, 31570), (524461, 31570)],
  [(1389, 31378), (1517, 31250), (20511, 1026880), (1024021, 23402), (16415, 1030976), (1517, 129554), (1517, 96786), (1517, 424466), (1517, 293394), (1517, 1604114), (1517, 1079826), (215, 1576), (1026237, 22338), (20671, 1026880), (1024189, 23362), (1015997, 31554), (917693, 31554), (524477, 31554), (1026109, 22210), (20543, 1026880), (1024061, 23362), (1015869, 31554), (917565, 31554), (524349, 31554), (3, 1656), (1453, 31314), (1469, 31298), (1026301, 22274), (20735, 1026816), (1024253, 23298), (1016061, 31490), (917757, 31490)],
  [(524541, 31490), (21507, 1026816), (20483, 1026816), (16387, 1030912), (65539, 981760), (262147, 785152), (1048579, 1047296), (31063, 1704), (20991, 1027584), (1024341, 23210), (16895, 1031680), (1016149, 23210), (983381, 23210), (87379, 961196), (1373, 129698), (87363, 961196), (1405, 129666), (87299, 961196), (87043, 961404), (1533, 522754), (1533, 391682), (1533, 1702402), (1533, 1178114), (4143, 1043280), (1421, 1178162), (960685, 87890), (958637, 88914), (950445, 97106), (917677, 129874), (524461, 129874), (1389, 129682), (1517, 522770)],
  [(1517, 391698), (1517, 1702418), (1517, 1178130), (960701, 87874), (958653, 88898), (950461, 97090), (917693, 129858), (524477, 129858), (960573, 87746), (958525, 88898), (950333, 97090), (917565, 129858), (524349, 129858), (1453, 129618), (1469, 129602), (960765, 87810), (958717, 88834), (950525, 97026), (917757, 129794), (524541, 129794), (87043, 961280), (86019, 961280), (81923, 965376), (129367, 1704), (123223, 6824), (115031, 6824), (98647, 27304), (65879, 27304), (1398099, 699052), (1373, 2095778), (1398083, 699052), (1405, 2095746)],
  [(1398019, 699052), (1533, 2095618), (1397763, 699260), (1421, 2095666), (698541, 1398610), (696493, 1399634), (688301, 1407826), (655533, 1440594), (1310895, 785232), (524461, 1571666), (1389, 2095762), (1517, 2095634), (698557, 1398594), (696509, 1399618), (688317, 1407810), (655549, 1440578), (1310911, 785216), (524477, 1571650), (698429, 1398466), (696381, 1399618), (688189, 1407810), (655421, 1440578), (1310783, 785216), (524349, 1571650), (1453, 2095698), (1469, 2095682), (698621, 1398530), (696573, 1399554), (688381, 1407746), (655613, 1440514), (1310975, 785152), (524541, 1571586)],
  [(1397763, 699136), (1046871, 1704), (1040727, 6824), (1032535, 6824), (1016151, 27304), (983383, 27304), (917847, 109224), (786775, 109224), (524629, 1485482), (1048919, 109224), (349525, 1747626), (1135957, 436906), (1135959, 436904), (1375, 522912), (1407, 522880), (1535, 522752), (223, 1568), (698549, 1398602), (1396927, 699200), (696501, 1399626), (1392831, 703296), (688309, 1407818), (1376447, 719680), (655541, 1440586), (524469, 1571658), (698421, 1398474), (1396799, 699200), (696373, 1399626), (1392703, 703296), (688181, 1407818), (1376319, 719680), (655413, 1440586)],
  [(524341, 1571658), (351, 1696), (437, 2096714), (1046879, 1696), (1044831, 1696), (696661, 1399466), (1032543, 1696), (688469, 1399466), (983391, 1696), (655701, 1399466), (786783, 1696), (524629, 1399466), (1048927, 1696), (1398101, 699050), (1398027, 699060), (1398103, 699048), (1398031, 699056), (1398111, 699040), (447, 1048128), (383, 1048192), (698613, 1398538), (1396991, 700160), (696565, 1400586), (1392895, 704256), (688373, 1408778), (1376511, 720640), (655605, 1441546), (1310975, 786176), (524533, 1572618), (1048831, 1048320), (501, 2096650), (698869, 1398282)],
  [(1398059, 699092), (1398063, 699088), (1398079, 699072), (1398143, 699008), (698581, 1398570), (696533, 1400618), (688341, 1408810), (655573, 1441578), (524501, 1572650), (511, 1536), (1047039, 1536), (1044991, 1536), (1032703, 1536), (983551, 1536), (786943, 1536), (1049087, 1536), (5461, 2091690), (1033557, 6826), (1033559, 6824), (1033567, 6816), (1033599, 6784), (1033727, 6656), (693589, 1403562), (705877, 1383082), (660821, 1403562), (771413, 1317546), (529749, 1403562), (1033557, 1055402), (21845, 2075306), (984405, 23210), (984407, 23208), (984415, 23200)],
  [(984447, 23168), (984575, 23040), (984575, 31232), (677205, 1419946), (722261, 1333930), (546133, 1419946), (984405, 1071786), (87381, 2009770), (787797, 88746), (787799, 88744), (787807, 88736), (787839, 88704), (787967, 88576), (787967, 96768), (787967, 129536), (611669, 1485482), (787797, 1137322), (1049941, 350890), (1049943, 350888), (1049951, 350880), (1049983, 350848), (1050111, 350720), (1050111, 358912), (1050111, 391680), (1050111, 522752)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 60 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (21, [])
      decide (v < 21 ∧ (g v).length < 3) && (List.range 21).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 60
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

private def g_s1 : Graph := extend g_0 10 1

private def g_s2 : Graph := extend g_s1 18 1

private def g_s3 : Graph := extend g_s2 16 1

private def g_s4 : Graph := extend g_s3 14 1

private def g_s5 : Graph := extend g_s4 12 1

private def g_s6 : Graph := extend g_s5 19 2

private def g_s7 : Graph := extend g_s6 2 1

private def g_s8 : Graph := extend g_s7 0 9

private def g_s9 : Graph := extend g_s8 20 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 59 (extend g_s9 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 58 (extend g_s9 1 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 57 (extend g_s9 1 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 1048316) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1363) (b := 1047212) sub' (by decide)
  · exact sound deg 2 59 _ sub' cert_0
  · exact good_sound (a := 1347) (b := 1047212) sub' (by decide)
  · exact sound deg 2 58 _ sub' cert_1
  · exact good_sound (a := 1283) (b := 1047212) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_2
  · exact good_sound (a := 1027) (b := 1047420) sub' (by decide)
  · exact good_sound (a := 698371) (b := 1398524) sub' (by decide)
  · exact good_sound (a := 4099) (b := 1043324) sub' (by decide)
  · exact good_sound (a := 696323) (b := 1399676) sub' (by decide)
  · exact good_sound (a := 16387) (b := 1031036) sub' (by decide)
  · exact good_sound (a := 688131) (b := 1407868) sub' (by decide)
  · exact good_sound (a := 65539) (b := 981884) sub' (by decide)
  · exact good_sound (a := 655363) (b := 1440636) sub' (by decide)
  · exact good_sound (a := 262147) (b := 785276) sub' (by decide)
  · exact good_sound (a := 524291) (b := 1571708) sub' (by decide)
  · exact good_sound (a := 1048579) (b := 1047420) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 7) (b := 2096888) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096880) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096864) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096832) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096768) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096896) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 7) (b := 2096640) sub' (by decide)
  · exact absurd rfl hne

private theorem node_7 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1398265) (b := 698886) sub' (by decide)
  · exact good_sound (a := 1398097) (b := 699052) sub' (by decide)
  · exact good_sound (a := 1398241) (b := 698886) sub' (by decide)
  · exact good_sound (a := 1398081) (b := 699052) sub' (by decide)
  · exact good_sound (a := 1398145) (b := 698886) sub' (by decide)
  · exact good_sound (a := 1398017) (b := 699052) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 1397761) (b := 699260) sub' (by decide)
  · exact good_sound (a := 1046529) (b := 1786) sub' (by decide)
  · exact good_sound (a := 1044481) (b := 1786) sub' (by decide)
  · exact good_sound (a := 1040385) (b := 6906) sub' (by decide)
  · exact good_sound (a := 1032193) (b := 6906) sub' (by decide)
  · exact good_sound (a := 1015809) (b := 27386) sub' (by decide)
  · exact good_sound (a := 983041) (b := 27386) sub' (by decide)
  · exact good_sound (a := 917505) (b := 109306) sub' (by decide)
  · exact good_sound (a := 786433) (b := 109306) sub' (by decide)
  · exact good_sound (a := 524289) (b := 436986) sub' (by decide)
  · exact good_sound (a := 1048577) (b := 436986) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 56 (extend g_s6 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 55 (extend g_s6 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 54 (extend g_s6 2 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 1786) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1371) (b := 1047204) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_3
  · exact good_sound (a := 1403) (b := 1047172) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_4
  · exact good_sound (a := 1531) (b := 1047044) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_5
  · exact good_sound (a := 1531) (b := 1047044) sub' (by decide)
  · exact good_sound (a := 1531) (b := 1047044) sub' (by decide)
  · exact good_sound (a := 1531) (b := 1047044) sub' (by decide)
  · exact good_sound (a := 1531) (b := 1047044) sub' (by decide)
  · exact good_sound (a := 1531) (b := 1047044) sub' (by decide)
  · exact good_sound (a := 1531) (b := 1047044) sub' (by decide)
  · exact good_sound (a := 1531) (b := 1047044) sub' (by decide)
  · exact good_sound (a := 1531) (b := 1047044) sub' (by decide)
  · exact good_sound (a := 1531) (b := 1047044) sub' (by decide)
  · exact good_sound (a := 1048581) (b := 7034) sub' (by decide)

private def g_s10 : Graph := extend g_s5 19 4

private def g_s11 : Graph := extend g_s10 4 1

private def g_s12 : Graph := extend g_s11 1 5

private def g_s13 : Graph := extend g_s12 2 9

private def g_s14 : Graph := extend g_s13 20 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 53 (extend g_s14 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 52 (extend g_s14 3 9) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1359) (b := 1047216) sub' (by decide)
  · exact sound deg 2 53 _ sub' cert_6
  · exact good_sound (a := 1295) (b := 1047216) sub' (by decide)
  · exact sound deg 2 52 _ sub' cert_7
  · exact good_sound (a := 1039) (b := 1047408) sub' (by decide)
  · exact good_sound (a := 1046541) (b := 1762) sub' (by decide)
  · exact good_sound (a := 1044493) (b := 1762) sub' (by decide)
  · exact good_sound (a := 1040397) (b := 6882) sub' (by decide)
  · exact good_sound (a := 1032205) (b := 6882) sub' (by decide)
  · exact good_sound (a := 1015821) (b := 27362) sub' (by decide)
  · exact good_sound (a := 983053) (b := 27362) sub' (by decide)
  · exact good_sound (a := 917517) (b := 109282) sub' (by decide)
  · exact good_sound (a := 786445) (b := 109282) sub' (by decide)
  · exact good_sound (a := 524301) (b := 436962) sub' (by decide)
  · exact good_sound (a := 1048589) (b := 436962) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 27) (b := 2096644) sub' (by decide)
  · exact good_sound (a := 23) (b := 2096872) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 31) (b := 2096864) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096832) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096768) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096896) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact absurd rfl hne

private theorem node_12 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 7) (b := 1048304) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1398245) (b := 698906) sub' (by decide)
  · exact good_sound (a := 1351) (b := 1047216) sub' (by decide)
  · exact good_sound (a := 1398149) (b := 698906) sub' (by decide)
  · exact good_sound (a := 1287) (b := 1047216) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 1031) (b := 1047408) sub' (by decide)
  · exact good_sound (a := 1046533) (b := 1762) sub' (by decide)
  · exact good_sound (a := 1044485) (b := 1762) sub' (by decide)
  · exact good_sound (a := 1040389) (b := 6882) sub' (by decide)
  · exact good_sound (a := 1032197) (b := 6882) sub' (by decide)
  · exact good_sound (a := 1015813) (b := 27362) sub' (by decide)
  · exact good_sound (a := 983045) (b := 27362) sub' (by decide)
  · exact good_sound (a := 917509) (b := 109282) sub' (by decide)
  · exact good_sound (a := 786437) (b := 109282) sub' (by decide)
  · exact good_sound (a := 524293) (b := 436962) sub' (by decide)
  · exact good_sound (a := 1048581) (b := 436962) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 1048304) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1398253) (b := 698898) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 1347) (b := 1047216) sub' (by decide)
  · exact good_sound (a := 1398125) (b := 699026) sub' (by decide)
  · exact good_sound (a := 1283) (b := 1047216) sub' (by decide)
  · exact good_sound (a := 1398253) (b := 698898) sub' (by decide)
  · exact good_sound (a := 1027) (b := 1047408) sub' (by decide)
  · exact good_sound (a := 1398253) (b := 698898) sub' (by decide)
  · exact good_sound (a := 4099) (b := 1043312) sub' (by decide)
  · exact good_sound (a := 1398253) (b := 698898) sub' (by decide)
  · exact good_sound (a := 16387) (b := 1031024) sub' (by decide)
  · exact good_sound (a := 1398253) (b := 698898) sub' (by decide)
  · exact good_sound (a := 65539) (b := 981872) sub' (by decide)
  · exact good_sound (a := 1398253) (b := 698898) sub' (by decide)
  · exact good_sound (a := 262147) (b := 785264) sub' (by decide)
  · exact good_sound (a := 1398253) (b := 698898) sub' (by decide)
  · exact good_sound (a := 1048579) (b := 1047408) sub' (by decide)

private def g_s15 : Graph := extend g_s10 4 3

private def g_s16 : Graph := extend g_s15 1 4

private def g_s17 : Graph := extend g_s16 2 9

private def g_s18 : Graph := extend g_s17 0 9

private def g_s19 : Graph := extend g_s18 20 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 53 (extend g_s19 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 52 (extend g_s19 3 9) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1359) (b := 1047216) sub' (by decide)
  · exact sound deg 2 53 _ sub' cert_8
  · exact good_sound (a := 1295) (b := 1047216) sub' (by decide)
  · exact sound deg 2 52 _ sub' cert_9
  · exact good_sound (a := 1039) (b := 1047408) sub' (by decide)
  · exact good_sound (a := 698383) (b := 1398512) sub' (by decide)
  · exact good_sound (a := 4111) (b := 1043312) sub' (by decide)
  · exact good_sound (a := 696335) (b := 1399664) sub' (by decide)
  · exact good_sound (a := 16399) (b := 1031024) sub' (by decide)
  · exact good_sound (a := 688143) (b := 1407856) sub' (by decide)
  · exact good_sound (a := 65551) (b := 981872) sub' (by decide)
  · exact good_sound (a := 655375) (b := 1440624) sub' (by decide)
  · exact good_sound (a := 262159) (b := 785264) sub' (by decide)
  · exact good_sound (a := 524303) (b := 1571696) sub' (by decide)
  · exact good_sound (a := 1048591) (b := 1047408) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 27) (b := 2096644) sub' (by decide)
  · exact good_sound (a := 1367) (b := 2095784) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 31) (b := 2096864) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096832) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096768) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096896) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact good_sound (a := 31) (b := 2096640) sub' (by decide)
  · exact absurd rfl hne

private theorem node_17 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 25) (b := 1542) sub' (by decide)
  · exact good_sound (a := 25) (b := 1542) sub' (by decide)
  · exact good_sound (a := 1398241) (b := 698904) sub' (by decide)
  · exact good_sound (a := 1398081) (b := 699056) sub' (by decide)
  · exact good_sound (a := 1398145) (b := 698904) sub' (by decide)
  · exact good_sound (a := 1398017) (b := 699056) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 1397761) (b := 699248) sub' (by decide)
  · exact good_sound (a := 1046529) (b := 1770) sub' (by decide)
  · exact good_sound (a := 1044481) (b := 1770) sub' (by decide)
  · exact good_sound (a := 1040385) (b := 7018) sub' (by decide)
  · exact good_sound (a := 1032193) (b := 7018) sub' (by decide)
  · exact good_sound (a := 1015809) (b := 7018) sub' (by decide)
  · exact good_sound (a := 983041) (b := 7018) sub' (by decide)
  · exact good_sound (a := 917505) (b := 7018) sub' (by decide)
  · exact good_sound (a := 786433) (b := 7018) sub' (by decide)
  · exact good_sound (a := 524289) (b := 7018) sub' (by decide)
  · exact good_sound (a := 1048577) (b := 7018) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 1048088) sub' (by decide)
  · exact good_sound (a := 7) (b := 1048088) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1511) (b := 1047064) sub' (by decide)
  · exact good_sound (a := 1351) (b := 1047216) sub' (by decide)
  · exact good_sound (a := 1415) (b := 1047064) sub' (by decide)
  · exact good_sound (a := 1287) (b := 1047216) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 1031) (b := 1047408) sub' (by decide)
  · exact good_sound (a := 1046533) (b := 1770) sub' (by decide)
  · exact good_sound (a := 1044485) (b := 1770) sub' (by decide)
  · exact good_sound (a := 1040389) (b := 7018) sub' (by decide)
  · exact good_sound (a := 1032197) (b := 7018) sub' (by decide)
  · exact good_sound (a := 1015813) (b := 7018) sub' (by decide)
  · exact good_sound (a := 983045) (b := 7018) sub' (by decide)
  · exact good_sound (a := 917509) (b := 7018) sub' (by decide)
  · exact good_sound (a := 786437) (b := 7018) sub' (by decide)
  · exact good_sound (a := 524293) (b := 7018) sub' (by decide)
  · exact good_sound (a := 1048581) (b := 7018) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 1048088) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 29) (b := 1762) sub' (by decide)
  · exact good_sound (a := 29) (b := 1730) sub' (by decide)
  · exact good_sound (a := 29) (b := 1666) sub' (by decide)
  · exact good_sound (a := 29) (b := 1794) sub' (by decide)
  · exact good_sound (a := 29) (b := 1538) sub' (by decide)
  · exact good_sound (a := 1027) (b := 1047408) sub' (by decide)
  · exact good_sound (a := 29) (b := 7682) sub' (by decide)
  · exact good_sound (a := 29) (b := 5634) sub' (by decide)
  · exact good_sound (a := 29) (b := 26114) sub' (by decide)
  · exact good_sound (a := 29) (b := 17922) sub' (by decide)
  · exact good_sound (a := 29) (b := 99842) sub' (by decide)
  · exact good_sound (a := 29) (b := 67074) sub' (by decide)
  · exact good_sound (a := 29) (b := 394754) sub' (by decide)
  · exact good_sound (a := 29) (b := 263682) sub' (by decide)
  · exact good_sound (a := 29) (b := 1574402) sub' (by decide)
  · exact good_sound (a := 29) (b := 1050114) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 51 (extend g_s10 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 50 (extend g_s10 4 10) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21) (b := 1770) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 21) (b := 1770) sub' (by decide)
  · exact node_15 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1391) (b := 1047184) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_10
  · exact good_sound (a := 1519) (b := 1047056) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_11
  · exact good_sound (a := 1519) (b := 1047056) sub' (by decide)
  · exact good_sound (a := 1519) (b := 1047056) sub' (by decide)
  · exact good_sound (a := 1519) (b := 1047056) sub' (by decide)
  · exact good_sound (a := 1519) (b := 1047056) sub' (by decide)
  · exact good_sound (a := 1519) (b := 1047056) sub' (by decide)
  · exact good_sound (a := 1519) (b := 1047056) sub' (by decide)
  · exact good_sound (a := 1519) (b := 1047056) sub' (by decide)
  · exact good_sound (a := 1519) (b := 1047056) sub' (by decide)
  · exact good_sound (a := 1519) (b := 1047056) sub' (by decide)
  · exact good_sound (a := 1048597) (b := 7018) sub' (by decide)

private def g_s20 : Graph := extend g_s5 19 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 49 (extend g_s20 20 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 48 (extend g_s20 20 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 46 (extend g_s20 20 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 45 (extend g_s20 20 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 44 (extend g_s20 20 10) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 49 _ sub' cert_12
  · exact good_sound (a := 1367) (b := 2095784) sub' (by decide)
  · exact sound deg 2 48 _ sub' cert_13
  · exact good_sound (a := 1375) (b := 2095776) sub' (by decide)
  · exact sound deg 3 46 _ sub' cert_14
  · exact good_sound (a := 1407) (b := 2095744) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_15
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_16
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact absurd rfl hne

private def g_s21 : Graph := extend g_s5 19 8

private def g_s22 : Graph := extend g_s21 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 43 (extend g_s22 20 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 42 (extend g_s22 20 10) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 20 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1451) (b := 2095700) sub' (by decide)
  · exact good_sound (a := 1367) (b := 2095784) sub' (by decide)
  · exact good_sound (a := 1455) (b := 2095696) sub' (by decide)
  · exact good_sound (a := 1375) (b := 2095776) sub' (by decide)
  · exact good_sound (a := 1471) (b := 2095680) sub' (by decide)
  · exact good_sound (a := 1407) (b := 2095744) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_17
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_18
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact good_sound (a := 1535) (b := 2095616) sub' (by decide)
  · exact absurd rfl hne

private theorem node_21 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_22 deg sub'
  · exact good_sound (a := 1151) (b := 1047296) sub' (by decide)
  · exact good_sound (a := 1046613) (b := 1706) sub' (by decide)
  · exact good_sound (a := 4223) (b := 1043200) sub' (by decide)
  · exact good_sound (a := 1040469) (b := 6826) sub' (by decide)
  · exact good_sound (a := 16511) (b := 1030912) sub' (by decide)
  · exact good_sound (a := 1015893) (b := 27306) sub' (by decide)
  · exact good_sound (a := 65663) (b := 981760) sub' (by decide)
  · exact good_sound (a := 917589) (b := 109226) sub' (by decide)
  · exact good_sound (a := 262271) (b := 785152) sub' (by decide)
  · exact good_sound (a := 524373) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1048703) (b := 1047296) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 41 (extend g_s5 19 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1398101) (b := 699050) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 1367) (b := 1047208) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 1375) (b := 1047200) sub' (by decide)
  · exact node_20 deg sub'
  · exact good_sound (a := 1407) (b := 1047168) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_19
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5461) (b := 27306) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 5461) (b := 27306) sub' (by decide)
  · exact good_sound (a := 1367) (b := 6824) sub' (by decide)
  · exact good_sound (a := 5461) (b := 27306) sub' (by decide)
  · exact good_sound (a := 1375) (b := 6816) sub' (by decide)
  · exact good_sound (a := 5461) (b := 27306) sub' (by decide)
  · exact good_sound (a := 1407) (b := 6784) sub' (by decide)
  · exact good_sound (a := 5461) (b := 27306) sub' (by decide)
  · exact good_sound (a := 1535) (b := 6656) sub' (by decide)
  · exact good_sound (a := 5461) (b := 27306) sub' (by decide)
  · exact good_sound (a := 1535) (b := 6656) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1021269) (b := 27306) sub' (by decide)
  · exact good_sound (a := 988501) (b := 27306) sub' (by decide)
  · exact good_sound (a := 922965) (b := 109226) sub' (by decide)
  · exact good_sound (a := 791893) (b := 109226) sub' (by decide)
  · exact good_sound (a := 529749) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1054037) (b := 436906) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact good_sound (a := 1367) (b := 31400) sub' (by decide)
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact good_sound (a := 1375) (b := 31392) sub' (by decide)
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact good_sound (a := 1407) (b := 31360) sub' (by decide)
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 939349) (b := 109226) sub' (by decide)
  · exact good_sound (a := 808277) (b := 109226) sub' (by decide)
  · exact good_sound (a := 546133) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1070421) (b := 436906) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 87381) (b := 436906) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 87381) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1367) (b := 129704) sub' (by decide)
  · exact good_sound (a := 87381) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1375) (b := 129696) sub' (by decide)
  · exact good_sound (a := 87381) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1407) (b := 129664) sub' (by decide)
  · exact good_sound (a := 87381) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact good_sound (a := 87381) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 611669) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1135957) (b := 436906) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact good_sound (a := 1367) (b := 522920) sub' (by decide)
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact good_sound (a := 1375) (b := 522912) sub' (by decide)
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact good_sound (a := 1407) (b := 522880) sub' (by decide)
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

private def g_s23 : Graph := extend g_0 10 3

private def g_s24 : Graph := extend g_s23 16 1

private def g_s25 : Graph := extend g_s24 18 1

private def g_s26 : Graph := extend g_s25 14 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 40 (extend g_s26 19 2) = true := by
  decide +kernel

private def g_s27 : Graph := extend g_s26 19 4

private def g_s28 : Graph := extend g_s27 1 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 39 (extend g_s28 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 38 (extend g_s28 3 9) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1359) (b := 1047216) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_21
  · exact good_sound (a := 1295) (b := 1047216) sub' (by decide)
  · exact sound deg 2 38 _ sub' cert_22
  · exact good_sound (a := 1039) (b := 1047408) sub' (by decide)
  · exact good_sound (a := 1026061) (b := 22258) sub' (by decide)
  · exact good_sound (a := 20495) (b := 1026928) sub' (by decide)
  · exact good_sound (a := 1024013) (b := 23410) sub' (by decide)
  · exact good_sound (a := 16399) (b := 1031024) sub' (by decide)
  · exact good_sound (a := 1015821) (b := 31602) sub' (by decide)
  · exact good_sound (a := 65551) (b := 981872) sub' (by decide)
  · exact good_sound (a := 917517) (b := 31602) sub' (by decide)
  · exact good_sound (a := 262159) (b := 785264) sub' (by decide)
  · exact good_sound (a := 524301) (b := 31602) sub' (by decide)
  · exact good_sound (a := 1048591) (b := 1047408) sub' (by decide)

private theorem node_27 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 1784) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_28 deg sub'
  · exact good_sound (a := 1373) (b := 31394) sub' (by decide)
  · exact good_sound (a := 21827) (b := 1026736) sub' (by decide)
  · exact good_sound (a := 1405) (b := 31362) sub' (by decide)
  · exact good_sound (a := 21763) (b := 1026736) sub' (by decide)
  · exact good_sound (a := 1533) (b := 31234) sub' (by decide)
  · exact good_sound (a := 21507) (b := 1026928) sub' (by decide)
  · exact good_sound (a := 1533) (b := 31234) sub' (by decide)
  · exact good_sound (a := 20483) (b := 1026928) sub' (by decide)
  · exact good_sound (a := 1533) (b := 31234) sub' (by decide)
  · exact good_sound (a := 16387) (b := 1031024) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 96770) sub' (by decide)
  · exact good_sound (a := 1533) (b := 424450) sub' (by decide)
  · exact good_sound (a := 1533) (b := 293378) sub' (by decide)
  · exact good_sound (a := 1533) (b := 1604098) sub' (by decide)
  · exact good_sound (a := 1533) (b := 1079810) sub' (by decide)

private def g_s29 : Graph := extend g_s26 19 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 37 (extend g_s29 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 35 (extend g_s29 1 6) = true := by
  decide +kernel

private theorem node_29 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 1784) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 37 _ sub' cert_23
  · exact good_sound (a := 1373) (b := 31394) sub' (by decide)
  · exact sound deg 3 35 _ sub' cert_24
  · exact good_sound (a := 1405) (b := 31362) sub' (by decide)
  · exact good_sound (a := 21763) (b := 1026752) sub' (by decide)
  · exact good_sound (a := 1533) (b := 31234) sub' (by decide)
  · exact good_sound (a := 21507) (b := 1026880) sub' (by decide)
  · exact good_sound (a := 1533) (b := 31234) sub' (by decide)
  · exact good_sound (a := 20483) (b := 1026880) sub' (by decide)
  · exact good_sound (a := 1533) (b := 31234) sub' (by decide)
  · exact good_sound (a := 16387) (b := 1030976) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 96770) sub' (by decide)
  · exact good_sound (a := 1533) (b := 424450) sub' (by decide)
  · exact good_sound (a := 1533) (b := 293378) sub' (by decide)
  · exact good_sound (a := 1533) (b := 1604098) sub' (by decide)
  · exact good_sound (a := 1533) (b := 1079810) sub' (by decide)

private def g_s30 : Graph := extend g_s26 19 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 3 33 (extend g_s30 6 9) = true := by
  decide +kernel

private theorem node_30 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 33 _ sub' cert_25
  · exact good_sound (a := 1151) (b := 1047296) sub' (by decide)
  · exact good_sound (a := 30807) (b := 1704) sub' (by decide)
  · exact good_sound (a := 20607) (b := 1026816) sub' (by decide)
  · exact good_sound (a := 1024085) (b := 23210) sub' (by decide)
  · exact good_sound (a := 16511) (b := 1030912) sub' (by decide)
  · exact good_sound (a := 1015893) (b := 23210) sub' (by decide)
  · exact good_sound (a := 65663) (b := 981760) sub' (by decide)
  · exact good_sound (a := 917589) (b := 109226) sub' (by decide)
  · exact good_sound (a := 262271) (b := 785152) sub' (by decide)
  · exact good_sound (a := 524373) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1048703) (b := 1047296) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 32 (extend g_s26 19 10) = true := by
  decide +kernel

private theorem node_26 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1398101) (b := 699050) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_20
  · exact good_sound (a := 21847) (b := 1026728) sub' (by decide)
  · exact node_27 deg sub'
  · exact good_sound (a := 1375) (b := 1047200) sub' (by decide)
  · exact node_29 deg sub'
  · exact good_sound (a := 1407) (b := 1047168) sub' (by decide)
  · exact node_30 deg sub'
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact sound deg 2 32 _ sub' cert_26
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private def g_s31 : Graph := extend g_s25 14 3

private def g_s32 : Graph := extend g_s31 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 31 (extend g_s32 19 2) = true := by
  decide +kernel

private def g_s33 : Graph := extend g_s32 19 4

private def g_s34 : Graph := extend g_s33 1 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 30 (extend g_s34 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 29 (extend g_s34 3 9) = true := by
  decide +kernel

private theorem node_34 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1359) (b := 1047216) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_28
  · exact good_sound (a := 1295) (b := 1047216) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_29
  · exact good_sound (a := 1039) (b := 1047408) sub' (by decide)
  · exact good_sound (a := 960525) (b := 87794) sub' (by decide)
  · exact good_sound (a := 4111) (b := 1043312) sub' (by decide)
  · exact good_sound (a := 958477) (b := 88946) sub' (by decide)
  · exact good_sound (a := 16399) (b := 1031024) sub' (by decide)
  · exact good_sound (a := 950285) (b := 97138) sub' (by decide)
  · exact good_sound (a := 65551) (b := 981872) sub' (by decide)
  · exact good_sound (a := 917517) (b := 129906) sub' (by decide)
  · exact good_sound (a := 262159) (b := 785264) sub' (by decide)
  · exact good_sound (a := 524301) (b := 129906) sub' (by decide)
  · exact good_sound (a := 1048591) (b := 1047408) sub' (by decide)

private theorem node_33 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 1784) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_34 deg sub'
  · exact good_sound (a := 1373) (b := 129698) sub' (by decide)
  · exact good_sound (a := 87363) (b := 961200) sub' (by decide)
  · exact good_sound (a := 1405) (b := 129666) sub' (by decide)
  · exact good_sound (a := 87299) (b := 961200) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 87043) (b := 961392) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 522754) sub' (by decide)
  · exact good_sound (a := 1533) (b := 391682) sub' (by decide)
  · exact good_sound (a := 1533) (b := 1702402) sub' (by decide)
  · exact good_sound (a := 1533) (b := 1178114) sub' (by decide)

private def g_s35 : Graph := extend g_s32 19 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 28 (extend g_s35 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 26 (extend g_s35 1 6) = true := by
  decide +kernel

private theorem node_35 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 1784) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 28 _ sub' cert_30
  · exact good_sound (a := 1373) (b := 129698) sub' (by decide)
  · exact sound deg 3 26 _ sub' cert_31
  · exact good_sound (a := 1405) (b := 129666) sub' (by decide)
  · exact good_sound (a := 87299) (b := 961216) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 87043) (b := 961344) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 129538) sub' (by decide)
  · exact good_sound (a := 1533) (b := 522754) sub' (by decide)
  · exact good_sound (a := 1533) (b := 391682) sub' (by decide)
  · exact good_sound (a := 1533) (b := 1702402) sub' (by decide)
  · exact good_sound (a := 1533) (b := 1178114) sub' (by decide)

private def g_s36 : Graph := extend g_s32 19 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 3 24 (extend g_s36 6 9) = true := by
  decide +kernel

private theorem node_36 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 24 _ sub' cert_32
  · exact good_sound (a := 1151) (b := 1047296) sub' (by decide)
  · exact good_sound (a := 129111) (b := 1704) sub' (by decide)
  · exact good_sound (a := 4223) (b := 1043200) sub' (by decide)
  · exact good_sound (a := 122967) (b := 6824) sub' (by decide)
  · exact good_sound (a := 16511) (b := 1030912) sub' (by decide)
  · exact good_sound (a := 98391) (b := 27304) sub' (by decide)
  · exact good_sound (a := 65663) (b := 981760) sub' (by decide)
  · exact good_sound (a := 917589) (b := 109226) sub' (by decide)
  · exact good_sound (a := 262271) (b := 785152) sub' (by decide)
  · exact good_sound (a := 524373) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1048703) (b := 1047296) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 23 (extend g_s32 19 10) = true := by
  decide +kernel

private theorem node_32 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1398101) (b := 699050) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_27
  · exact good_sound (a := 87383) (b := 961192) sub' (by decide)
  · exact node_33 deg sub'
  · exact good_sound (a := 1375) (b := 1047200) sub' (by decide)
  · exact node_35 deg sub'
  · exact good_sound (a := 1407) (b := 1047168) sub' (by decide)
  · exact node_36 deg sub'
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_33
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_31 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact node_32 deg sub'
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 1375) (b := 6816) sub' (by decide)
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 1407) (b := 6784) sub' (by decide)
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 1535) (b := 6656) sub' (by decide)
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 1535) (b := 6656) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 103767) (b := 27304) sub' (by decide)
  · exact good_sound (a := 70999) (b := 27304) sub' (by decide)
  · exact good_sound (a := 922965) (b := 109226) sub' (by decide)
  · exact good_sound (a := 791893) (b := 109226) sub' (by decide)
  · exact good_sound (a := 529749) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1054037) (b := 436906) sub' (by decide)

private theorem node_25 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact node_26 deg sub'
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact node_31 deg sub'
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact good_sound (a := 1375) (b := 31392) sub' (by decide)
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact good_sound (a := 1407) (b := 31360) sub' (by decide)
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact good_sound (a := 21845) (b := 109226) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 939349) (b := 109226) sub' (by decide)
  · exact good_sound (a := 808277) (b := 109226) sub' (by decide)
  · exact good_sound (a := 546133) (b := 436906) sub' (by decide)
  · exact good_sound (a := 1070421) (b := 436906) sub' (by decide)

private theorem node_24 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact node_25 deg sub'
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact good_sound (a := 87383) (b := 436904) sub' (by decide)
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact good_sound (a := 1375) (b := 522912) sub' (by decide)
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact good_sound (a := 1407) (b := 522880) sub' (by decide)
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 349525) (b := 1747626) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact good_sound (a := 1535) (b := 522752) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

private def g_s37 : Graph := extend g_s23 16 3

private def g_s38 : Graph := extend g_s37 14 3

private def g_s39 : Graph := extend g_s38 12 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 22 (extend g_s39 19 2) = true := by
  decide +kernel

private def g_s40 : Graph := extend g_s39 19 4

private def g_s41 : Graph := extend g_s40 1 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 21 (extend g_s41 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 20 (extend g_s41 3 9) = true := by
  decide +kernel

private theorem node_41 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s41 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s41 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact good_sound (a := 15) (b := 1048304) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1359) (b := 1047216) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_35
  · exact good_sound (a := 1295) (b := 1047216) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_36
  · exact good_sound (a := 1039) (b := 1047408) sub' (by decide)
  · exact good_sound (a := 698381) (b := 1398514) sub' (by decide)
  · exact good_sound (a := 4111) (b := 1043312) sub' (by decide)
  · exact good_sound (a := 696333) (b := 1399666) sub' (by decide)
  · exact good_sound (a := 16399) (b := 1031024) sub' (by decide)
  · exact good_sound (a := 688141) (b := 1407858) sub' (by decide)
  · exact good_sound (a := 65551) (b := 981872) sub' (by decide)
  · exact good_sound (a := 655373) (b := 1440626) sub' (by decide)
  · exact good_sound (a := 1310735) (b := 785264) sub' (by decide)
  · exact good_sound (a := 524301) (b := 1571698) sub' (by decide)
  · exact good_sound (a := 1048591) (b := 1047408) sub' (by decide)

private theorem node_40 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s40 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s40 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 1784) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_41 deg sub'
  · exact good_sound (a := 1373) (b := 2095778) sub' (by decide)
  · exact good_sound (a := 1398083) (b := 699056) sub' (by decide)
  · exact good_sound (a := 1405) (b := 2095746) sub' (by decide)
  · exact good_sound (a := 1398019) (b := 699056) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1397763) (b := 699248) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)

private def g_s42 : Graph := extend g_s39 19 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 19 (extend g_s42 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 3 17 (extend g_s42 1 6) = true := by
  decide +kernel

private theorem node_42 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s42 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s42 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 1784) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 19 _ sub' cert_37
  · exact good_sound (a := 1373) (b := 2095778) sub' (by decide)
  · exact sound deg 3 17 _ sub' cert_38
  · exact good_sound (a := 1405) (b := 2095746) sub' (by decide)
  · exact good_sound (a := 1398019) (b := 699072) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1397763) (b := 699200) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)
  · exact good_sound (a := 1533) (b := 2095618) sub' (by decide)

private def g_s43 : Graph := extend g_s39 19 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 3 15 (extend g_s43 6 9) = true := by
  decide +kernel

private theorem node_43 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s43 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s43 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 15 _ sub' cert_39
  · exact good_sound (a := 1151) (b := 1047296) sub' (by decide)
  · exact good_sound (a := 1046615) (b := 1704) sub' (by decide)
  · exact good_sound (a := 4223) (b := 1043200) sub' (by decide)
  · exact good_sound (a := 1040471) (b := 6824) sub' (by decide)
  · exact good_sound (a := 16511) (b := 1030912) sub' (by decide)
  · exact good_sound (a := 1015895) (b := 27304) sub' (by decide)
  · exact good_sound (a := 65663) (b := 981760) sub' (by decide)
  · exact good_sound (a := 917591) (b := 109224) sub' (by decide)
  · exact good_sound (a := 1310847) (b := 785152) sub' (by decide)
  · exact good_sound (a := 524373) (b := 1485482) sub' (by decide)
  · exact good_sound (a := 1048703) (b := 1047296) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 2 14 (extend g_s39 19 10) = true := by
  decide +kernel

private theorem node_39 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s39 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s39 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1398101) (b := 699050) sub' (by decide)
  · exact sound deg 2 22 _ sub' cert_34
  · exact good_sound (a := 1398103) (b := 699048) sub' (by decide)
  · exact node_40 deg sub'
  · exact good_sound (a := 1375) (b := 1047200) sub' (by decide)
  · exact node_42 deg sub'
  · exact good_sound (a := 1407) (b := 1047168) sub' (by decide)
  · exact node_43 deg sub'
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact sound deg 2 14 _ sub' cert_40
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact good_sound (a := 1535) (b := 1047040) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem node_38 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s38 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s38 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact node_39 deg sub'
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 1375) (b := 6816) sub' (by decide)
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 1407) (b := 6784) sub' (by decide)
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 1535) (b := 6656) sub' (by decide)
  · exact good_sound (a := 5463) (b := 27304) sub' (by decide)
  · exact good_sound (a := 1535) (b := 6656) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1021271) (b := 27304) sub' (by decide)
  · exact good_sound (a := 988503) (b := 27304) sub' (by decide)
  · exact good_sound (a := 922967) (b := 109224) sub' (by decide)
  · exact good_sound (a := 791895) (b := 109224) sub' (by decide)
  · exact good_sound (a := 529749) (b := 1485482) sub' (by decide)
  · exact good_sound (a := 1054039) (b := 109224) sub' (by decide)

private theorem node_37 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21847) (b := 109224) sub' (by decide)
  · exact good_sound (a := 21847) (b := 109224) sub' (by decide)
  · exact good_sound (a := 21847) (b := 109224) sub' (by decide)
  · exact node_38 deg sub'
  · exact good_sound (a := 21847) (b := 109224) sub' (by decide)
  · exact good_sound (a := 1375) (b := 31392) sub' (by decide)
  · exact good_sound (a := 21847) (b := 109224) sub' (by decide)
  · exact good_sound (a := 1407) (b := 31360) sub' (by decide)
  · exact good_sound (a := 21847) (b := 109224) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact good_sound (a := 21847) (b := 109224) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact good_sound (a := 1535) (b := 31232) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 939351) (b := 109224) sub' (by decide)
  · exact good_sound (a := 808279) (b := 109224) sub' (by decide)
  · exact good_sound (a := 546133) (b := 1485482) sub' (by decide)
  · exact good_sound (a := 1070423) (b := 109224) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 2 13 (extend g_s23 16 20) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 16 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 87381) (b := 2009770) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 87381) (b := 2009770) sub' (by decide)
  · exact node_37 deg sub'
  · exact good_sound (a := 87381) (b := 2009770) sub' (by decide)
  · exact good_sound (a := 1375) (b := 129696) sub' (by decide)
  · exact good_sound (a := 87381) (b := 2009770) sub' (by decide)
  · exact good_sound (a := 1407) (b := 129664) sub' (by decide)
  · exact good_sound (a := 87381) (b := 2009770) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact good_sound (a := 87381) (b := 2009770) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact good_sound (a := 1535) (b := 129536) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 611669) (b := 1485482) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_41

private def g_s44 : Graph := extend g_0 10 5

private def g_s45 : Graph := extend g_s44 3 6

private def g_s46 : Graph := extend g_s45 6 5

private def g_s47 : Graph := extend g_s46 19 6

private def g_s48 : Graph := extend g_s47 4 9

private def g_s49 : Graph := extend g_s48 2 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 3 11 (extend g_s49 0 9) = true := by
  decide +kernel

private theorem node_49 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s49 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s49 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 121) (b := 2096646) sub' (by decide)
  · exact good_sound (a := 113) (b := 2096646) sub' (by decide)
  · exact good_sound (a := 97) (b := 2096666) sub' (by decide)
  · exact good_sound (a := 97) (b := 2096666) sub' (by decide)
  · exact good_sound (a := 1441) (b := 2095642) sub' (by decide)
  · exact good_sound (a := 1377) (b := 2095642) sub' (by decide)
  · exact sound deg 3 11 _ sub' cert_42
  · exact good_sound (a := 1121) (b := 2095642) sub' (by decide)
  · exact good_sound (a := 698369) (b := 1398298) sub' (by decide)
  · exact good_sound (a := 1044481) (b := 1696) sub' (by decide)
  · exact good_sound (a := 696321) (b := 1400346) sub' (by decide)
  · exact good_sound (a := 1032193) (b := 1696) sub' (by decide)
  · exact good_sound (a := 688129) (b := 1408538) sub' (by decide)
  · exact good_sound (a := 983041) (b := 1696) sub' (by decide)
  · exact good_sound (a := 655361) (b := 1441306) sub' (by decide)
  · exact good_sound (a := 786433) (b := 1696) sub' (by decide)
  · exact good_sound (a := 524289) (b := 1572378) sub' (by decide)
  · exact good_sound (a := 1048577) (b := 1696) sub' (by decide)

private theorem node_48 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s48 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s48 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 1632) sub' (by decide)
  · exact good_sound (a := 7) (b := 1632) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 101) (b := 2096666) sub' (by decide)
  · exact good_sound (a := 101) (b := 2096666) sub' (by decide)
  · exact good_sound (a := 1445) (b := 2095642) sub' (by decide)
  · exact good_sound (a := 1381) (b := 2095642) sub' (by decide)
  · exact node_49 deg sub'
  · exact good_sound (a := 1125) (b := 2095642) sub' (by decide)
  · exact good_sound (a := 698373) (b := 1398298) sub' (by decide)
  · exact good_sound (a := 1044487) (b := 1696) sub' (by decide)
  · exact good_sound (a := 696325) (b := 1400346) sub' (by decide)
  · exact good_sound (a := 1032199) (b := 1696) sub' (by decide)
  · exact good_sound (a := 688133) (b := 1408538) sub' (by decide)
  · exact good_sound (a := 983047) (b := 1696) sub' (by decide)
  · exact good_sound (a := 655365) (b := 1441306) sub' (by decide)
  · exact good_sound (a := 786439) (b := 1696) sub' (by decide)
  · exact good_sound (a := 524293) (b := 1572378) sub' (by decide)
  · exact good_sound (a := 1048583) (b := 1696) sub' (by decide)

private theorem node_47 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s47 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s47 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 1632) sub' (by decide)
  · exact good_sound (a := 31) (b := 1632) sub' (by decide)
  · exact good_sound (a := 31) (b := 1632) sub' (by decide)
  · exact good_sound (a := 31) (b := 1632) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1398175) (b := 698976) sub' (by decide)
  · exact good_sound (a := 1398047) (b := 699072) sub' (by decide)
  · exact node_48 deg sub'
  · exact good_sound (a := 1397791) (b := 699200) sub' (by decide)
  · exact good_sound (a := 1046559) (b := 1696) sub' (by decide)
  · exact good_sound (a := 1044511) (b := 1696) sub' (by decide)
  · exact good_sound (a := 696341) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 1032223) (b := 1696) sub' (by decide)
  · exact good_sound (a := 688149) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 983071) (b := 1696) sub' (by decide)
  · exact good_sound (a := 655381) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 786463) (b := 1696) sub' (by decide)
  · exact good_sound (a := 524309) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 1048607) (b := 1696) sub' (by decide)

private theorem node_46 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s46 u, z ∈ m u) : Apart m := by
  refine step_branch deg 19 (by decide) g_s46 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1398101) (b := 699050) sub' (by decide)
  · exact good_sound (a := 1398091) (b := 699060) sub' (by decide)
  · exact good_sound (a := 1398103) (b := 699048) sub' (by decide)
  · exact good_sound (a := 1398095) (b := 699056) sub' (by decide)
  · exact good_sound (a := 1398111) (b := 699040) sub' (by decide)
  · exact node_47 deg sub'
  · exact good_sound (a := 127) (b := 1048192) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048320) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048064) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048064) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048064) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048064) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048064) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048064) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048064) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048064) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048064) sub' (by decide)
  · exact good_sound (a := 127) (b := 1048064) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 2 10 (extend g_s45 6 10) = true := by
  decide +kernel

private theorem node_45 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s45 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s45 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 95) (b := 1696) sub' (by decide)
  · exact good_sound (a := 95) (b := 1696) sub' (by decide)
  · exact good_sound (a := 95) (b := 1696) sub' (by decide)
  · exact good_sound (a := 95) (b := 1696) sub' (by decide)
  · exact good_sound (a := 95) (b := 1696) sub' (by decide)
  · exact node_46 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1461) (b := 2095690) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_43
  · exact good_sound (a := 1461) (b := 2095690) sub' (by decide)
  · exact good_sound (a := 1461) (b := 2095690) sub' (by decide)
  · exact good_sound (a := 696405) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 1461) (b := 2095690) sub' (by decide)
  · exact good_sound (a := 688213) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 1461) (b := 2095690) sub' (by decide)
  · exact good_sound (a := 655445) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 1461) (b := 2095690) sub' (by decide)
  · exact good_sound (a := 524373) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 1461) (b := 2095690) sub' (by decide)

private def g_s50 : Graph := extend g_s44 3 8

private def g_s51 : Graph := extend g_s50 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 3 8 (extend g_s51 8 5) = true := by
  decide +kernel

private theorem node_51 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s51 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s51 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 351) (b := 1696) sub' (by decide)
  · exact good_sound (a := 351) (b := 1696) sub' (by decide)
  · exact good_sound (a := 351) (b := 1696) sub' (by decide)
  · exact good_sound (a := 351) (b := 1696) sub' (by decide)
  · exact good_sound (a := 351) (b := 1696) sub' (by decide)
  · exact sound deg 3 8 _ sub' cert_44
  · exact good_sound (a := 351) (b := 1696) sub' (by decide)
  · exact good_sound (a := 399) (b := 1632) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1046879) (b := 1696) sub' (by decide)
  · exact good_sound (a := 1044831) (b := 1696) sub' (by decide)
  · exact good_sound (a := 696661) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 1032543) (b := 1696) sub' (by decide)
  · exact good_sound (a := 688469) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 983391) (b := 1696) sub' (by decide)
  · exact good_sound (a := 655701) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 786783) (b := 1696) sub' (by decide)
  · exact good_sound (a := 524629) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 1048927) (b := 1696) sub' (by decide)

private theorem node_50 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s50 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s50 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 117) (b := 2096906) sub' (by decide)
  · exact good_sound (a := 95) (b := 1696) sub' (by decide)
  · exact good_sound (a := 117) (b := 2096906) sub' (by decide)
  · exact good_sound (a := 95) (b := 1696) sub' (by decide)
  · exact good_sound (a := 117) (b := 2096906) sub' (by decide)
  · exact good_sound (a := 117) (b := 2096906) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_51 deg sub'
  · exact good_sound (a := 1141) (b := 2095882) sub' (by decide)
  · exact good_sound (a := 698485) (b := 1398538) sub' (by decide)
  · exact good_sound (a := 1044575) (b := 1696) sub' (by decide)
  · exact good_sound (a := 696437) (b := 1399562) sub' (by decide)
  · exact good_sound (a := 1032287) (b := 1696) sub' (by decide)
  · exact good_sound (a := 688245) (b := 1407754) sub' (by decide)
  · exact good_sound (a := 983135) (b := 1696) sub' (by decide)
  · exact good_sound (a := 655477) (b := 1440522) sub' (by decide)
  · exact good_sound (a := 786527) (b := 1696) sub' (by decide)
  · exact good_sound (a := 524405) (b := 1571594) sub' (by decide)
  · exact good_sound (a := 1048671) (b := 1696) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 2 7 (extend g_s44 3 10) = true := by
  decide +kernel

private theorem node_44 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s44 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s44 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 1760) sub' (by decide)
  · exact good_sound (a := 15) (b := 1760) sub' (by decide)
  · exact good_sound (a := 15) (b := 1760) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_45 deg sub'
  · exact good_sound (a := 1397) (b := 2095754) sub' (by decide)
  · exact node_50 deg sub'
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_45
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)
  · exact good_sound (a := 1525) (b := 2095626) sub' (by decide)

private def g_s52 : Graph := extend g_0 10 7

private def g_s53 : Graph := extend g_s52 8 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 3 5 (extend g_s53 5 8) = true := by
  decide +kernel

private theorem node_53 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s53 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s53 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 63) (b := 1664) sub' (by decide)
  · exact good_sound (a := 63) (b := 1664) sub' (by decide)
  · exact good_sound (a := 63) (b := 1664) sub' (by decide)
  · exact good_sound (a := 63) (b := 1664) sub' (by decide)
  · exact good_sound (a := 63) (b := 1664) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 5 _ sub' cert_46
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)
  · exact good_sound (a := 469) (b := 2096682) sub' (by decide)

private theorem node_52 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_s52 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s52 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 383) (b := 1664) sub' (by decide)
  · exact good_sound (a := 383) (b := 1664) sub' (by decide)
  · exact good_sound (a := 383) (b := 1664) sub' (by decide)
  · exact good_sound (a := 383) (b := 1664) sub' (by decide)
  · exact good_sound (a := 383) (b := 1664) sub' (by decide)
  · exact good_sound (a := 383) (b := 1664) sub' (by decide)
  · exact good_sound (a := 383) (b := 1664) sub' (by decide)
  · exact node_53 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1046911) (b := 1664) sub' (by decide)
  · exact good_sound (a := 1044863) (b := 1664) sub' (by decide)
  · exact good_sound (a := 696661) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 1032575) (b := 1664) sub' (by decide)
  · exact good_sound (a := 688469) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 983423) (b := 1664) sub' (by decide)
  · exact good_sound (a := 655701) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 786815) (b := 1664) sub' (by decide)
  · exact good_sound (a := 524629) (b := 1399466) sub' (by decide)
  · exact good_sound (a := 1048959) (b := 1664) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 2 4 (extend g_0 10 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 3 (extend g_0 10 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 2 2 (extend g_0 10 16) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 2 1 (extend g_0 10 18) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 2 0 (extend g_0 10 20) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 21, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1365) (b := 2095786) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1365) (b := 2095786) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 1365) (b := 2095786) sub' (by decide)
  · exact node_44 deg sub'
  · exact good_sound (a := 1365) (b := 2095786) sub' (by decide)
  · exact node_52 deg sub'
  · exact good_sound (a := 1365) (b := 2095786) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_47
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 697685) (b := 1399466) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_48
  · exact good_sound (a := 689493) (b := 1399466) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_49
  · exact good_sound (a := 656725) (b := 1399466) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_50
  · exact good_sound (a := 525653) (b := 1399466) sub' (by decide)
  · exact sound deg 2 0 _ sub' cert_51

private theorem root {m : Graph}
    (deg : ∀ v < 21, (∀ w ∈ m v, w < 21 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 21, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29239

theorem PEqualNP.Outside.L_lib_29239 :
  let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [14, 15], [15, 16], [16, 17], [17, 18], [18, 19], [19, 20], [0, 20], [0, 1]]
  ∀ M : List (List ℕ), M.length = 21 →
    (∀ v : ℕ, v < 21 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 21 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 9 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29239.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
