import Mathlib

namespace PEqualNP.Outside.L_lib_29451

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 9], [2, 11], [3, 12], [4, 13], [5, 14], [6, 7], [7, 15], [8, 16], [0, 1], [1, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [7, 8], [8, 17], [0, 8]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 14 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 18 ∧ st.testBit v = true}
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
  a.testBit 11 && b.testBit 14 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(6, [669, 670, 671, 672, 673, 672, 0, 0, 674, 675, 676, 672, 677, 678, 679, 0, 680, 681]), (13, [656, 136, 657, 143, 0, 0, 667, 659, 141, 660, 661, 138, 662, 0, 663, 668, 665, 666]), (13, [656, 610, 657, 143, 0, 0, 658, 659, 647, 660, 661, 625, 662, 0, 663, 664, 665, 666]), (13, [609, 648, 611, 649, 0, 0, 650, 4, 654, 623, 624, 649, 626, 0, 612, 655, 627, 628]), (5, [613, 614, 615, 615, 615, 0, 0, 0, 651, 617, 618, 615, 246, 478, 479, 480, 652, 653]), (13, [609, 610, 611, 241, 0, 0, 612, 6, 647, 623, 624, 625, 626, 0, 612, 612, 627, 628]), (5, [637, 638, 615, 615, 615, 0, 0, 0, 639, 640, 641, 615, 642, 643, 588, 644, 645, 646]), (5, [629, 630, 631, 518, 518, 0, 0, 0, 616, 632, 633, 518, 634, 364, 365, 619, 635, 636]), (13, [609, 610, 611, 241, 0, 0, 612, 9, 622, 623, 624, 625, 626, 0, 612, 612, 627, 628]), (5, [613, 614, 615, 615, 615, 0, 0, 0, 616, 617, 618, 615, 246, 364, 365, 619, 620, 621]), (16, [601, 602, 603, 604, 605, 604, 333, 333, 0, 606, 607, 604, 608, 604, 333, 339, 0, 0]), (7, [591, 592, 593, 594, 595, 594, 319, 0, 0, 596, 597, 594, 598, 599, 319, 325, 0, 600]), (4, [581, 582, 583, 583, 0, 0, 365, 125, 584, 585, 586, 583, 587, 588, 0, 297, 589, 590]), (3, [554, 555, 556, 0, 0, 557, 558, 559, 560, 561, 562, 556, 563, 0, 14, 578, 579, 580]), (4, [564, 565, 566, 567, 0, 0, 568, 569, 570, 571, 572, 567, 573, 574, 0, 575, 576, 577]), (1, [536, 0, 0, 537, 457, 16, 458, 548, 458, 549, 550, 0, 461, 551, 458, 458, 552, 553]), (4, [503, 538, 504, 504, 0, 0, 539, 505, 540, 541, 542, 504, 543, 544, 0, 545, 546, 547]), (9, [529, 0, 530, 531, 532, 531, 529, 529, 533, 0, 0, 531, 534, 531, 529, 535, 529, 529]), (0, [0, 0, 521, 522, 523, 522, 524, 522, 525, 0, 526, 522, 527, 522, 524, 528, 524, 524]), (12, [502, 502, 502, 0, 0, 20, 502, 502, 502, 514, 515, 516, 0, 517, 502, 518, 519, 520]), (4, [503, 89, 504, 504, 0, 0, 92, 505, 506, 507, 508, 504, 509, 510, 0, 511, 512, 513]), (10, [119, 0, 0, 497, 498, 497, 119, 119, 119, 119, 0, 497, 499, 497, 119, 178, 500, 501]), (17, [0, 489, 490, 491, 492, 491, 493, 493, 0, 494, 495, 491, 496, 491, 493, 357, 493, 0]), (5, [292, 177, 178, 178, 178, 0, 0, 0, 179, 487, 488, 178, 278, 478, 479, 480, 299, 300]), (2, [483, 260, 0, 0, 283, 484, 263, 446, 447, 448, 449, 485, 0, 486, 484, 271, 453, 454]), (5, [357, 118, 119, 119, 119, 0, 0, 0, 360, 361, 362, 119, 477, 478, 479, 480, 481, 482]), (9, [471, 0, 350, 472, 473, 471, 474, 471, 353, 0, 0, 354, 475, 476, 471, 353, 471, 471]), (0, [0, 0, 340, 346, 346, 346, 466, 346, 344, 0, 467, 346, 468, 469, 470, 344, 470, 470]), (1, [455, 0, 0, 456, 457, 455, 458, 455, 455, 459, 460, 0, 461, 462, 455, 463, 464, 465]), (2, [441, 442, 0, 0, 443, 444, 445, 446, 447, 448, 449, 450, 0, 451, 444, 452, 453, 454]), (9, [432, 0, 433, 434, 435, 432, 436, 432, 436, 0, 0, 437, 438, 439, 432, 440, 432, 432]), (0, [0, 0, 424, 425, 425, 425, 426, 425, 426, 0, 427, 425, 428, 429, 430, 431, 430, 430])],
    [(16, [327, 416, 329, 417, 418, 419, 333, 419, 0, 334, 335, 420, 421, 422, 419, 423, 0, 0]), (7, [313, 410, 315, 411, 411, 411, 319, 0, 0, 320, 321, 411, 412, 413, 414, 415, 0, 326]), (10, [402, 0, 0, 403, 404, 402, 405, 402, 405, 402, 0, 406, 407, 408, 402, 409, 402, 402]), (5, [357, 358, 359, 359, 359, 0, 0, 0, 360, 361, 362, 359, 401, 364, 365, 366, 367, 368]), (9, [349, 0, 396, 397, 398, 349, 353, 349, 353, 0, 0, 399, 400, 356, 349, 353, 349, 349]), (0, [0, 0, 390, 391, 392, 343, 344, 343, 344, 0, 393, 394, 395, 348, 343, 344, 343, 343]), (16, [381, 382, 383, 384, 385, 332, 333, 332, 0, 386, 387, 388, 389, 338, 332, 339, 0, 0]), (7, [372, 373, 374, 375, 376, 318, 319, 0, 0, 377, 378, 379, 380, 324, 318, 325, 0, 326]), (10, [308, 0, 0, 369, 370, 308, 310, 308, 310, 308, 0, 371, 263, 312, 308, 310, 308, 308]), (5, [357, 358, 359, 359, 359, 0, 0, 0, 360, 361, 362, 359, 363, 364, 365, 366, 367, 368]), (9, [349, 0, 350, 351, 352, 349, 353, 349, 353, 0, 0, 354, 355, 356, 349, 353, 349, 349]), (0, [0, 0, 340, 341, 342, 343, 344, 343, 344, 0, 345, 346, 347, 348, 343, 344, 343, 343]), (16, [327, 328, 329, 330, 331, 332, 333, 332, 0, 334, 335, 336, 337, 338, 332, 339, 0, 0]), (7, [313, 314, 315, 316, 317, 318, 319, 0, 0, 320, 321, 322, 323, 324, 318, 325, 0, 326]), (10, [308, 0, 0, 309, 228, 308, 310, 308, 310, 308, 0, 311, 261, 312, 308, 310, 308, 308]), (8, [0, 0, 71, 301, 73, 302, 74, 302, 0, 75, 76, 303, 77, 304, 302, 305, 306, 307]), (5, [292, 177, 178, 178, 178, 0, 0, 0, 293, 294, 295, 178, 278, 296, 297, 298, 299, 300]), (2, [259, 260, 0, 0, 283, 284, 285, 284, 286, 287, 288, 268, 0, 289, 284, 271, 290, 291]), (12, [224, 225, 226, 0, 0, 227, 281, 229, 230, 231, 232, 226, 0, 233, 97, 282, 236, 237]), (5, [274, 177, 178, 178, 178, 0, 0, 0, 275, 276, 277, 178, 278, 247, 248, 249, 279, 280]), (2, [259, 260, 0, 0, 261, 262, 263, 264, 265, 266, 267, 268, 0, 269, 270, 271, 272, 273]), (13, [238, 239, 240, 241, 0, 0, 241, 54, 252, 253, 254, 255, 256, 0, 241, 241, 257, 258]), (5, [242, 118, 119, 119, 119, 0, 0, 0, 243, 244, 245, 119, 246, 247, 248, 249, 250, 251]), (12, [224, 225, 226, 0, 0, 227, 228, 229, 230, 231, 232, 226, 0, 233, 234, 235, 236, 237]), (12, [91, 91, 91, 0, 0, 91, 91, 91, 91, 217, 218, 219, 0, 220, 91, 221, 222, 223]), (8, [0, 0, 71, 214, 73, 214, 74, 214, 0, 75, 76, 214, 77, 214, 74, 74, 215, 216]), (15, [203, 204, 205, 206, 207, 206, 208, 0, 0, 209, 210, 206, 211, 206, 208, 0, 212, 213]), (3, [189, 190, 191, 0, 0, 192, 193, 194, 195, 196, 197, 191, 198, 0, 199, 200, 201, 202]), (4, [174, 175, 176, 176, 0, 0, 92, 61, 182, 183, 184, 176, 185, 186, 0, 98, 187, 188]), (5, [117, 177, 178, 178, 178, 0, 0, 0, 179, 121, 122, 178, 123, 180, 125, 181, 127, 128]), (13, [162, 163, 164, 164, 0, 0, 165, 166, 167, 168, 169, 164, 170, 0, 143, 171, 172, 173]), (2, [147, 148, 0, 0, 149, 150, 151, 152, 153, 154, 155, 156, 0, 157, 158, 159, 160, 161])],
    [(13, [135, 136, 137, 138, 0, 0, 139, 140, 141, 135, 135, 138, 142, 0, 143, 144, 145, 146]), (4, [114, 115, 116, 116, 0, 0, 92, 66, 129, 130, 131, 116, 132, 97, 0, 98, 133, 134]), (5, [117, 118, 119, 119, 119, 0, 0, 0, 120, 121, 122, 119, 123, 124, 125, 126, 127, 128]), (4, [101, 102, 103, 103, 0, 0, 104, 105, 106, 107, 108, 103, 109, 110, 0, 111, 112, 113]), (4, [88, 89, 90, 91, 0, 0, 92, 93, 94, 95, 96, 91, 90, 97, 0, 98, 99, 100]), (8, [0, 0, 80, 81, 81, 81, 74, 81, 0, 82, 83, 81, 84, 85, 74, 74, 86, 87]), (8, [0, 0, 71, 72, 73, 72, 74, 72, 0, 75, 76, 72, 77, 72, 74, 74, 78, 79])]]

def leaves : List (List (Nat × Nat)) := [
  [(207019, 53588), (10728, 20502), (207023, 49488), (198847, 49472), (207019, 55124), (207019, 54612), (207023, 53584), (76264, 20502), (141800, 20502), (198843, 53572), (2488, 53318), (198843, 55108), (198843, 54596), (198847, 53568), (10680, 53318), (68024, 53318), (133560, 53318), (6167, 57448), (2074, 22501), (6164, 57448), (2072, 20967), (34904, 218789), (6551, 57448), (6423, 57448), (6678, 57448), (7188, 57448), (10264, 218789), (34840, 218789), (71959, 57448), (137239, 57448), (2079, 49248), (2078, 49248)],
  [(2076, 49248), (35162, 218789), (2463, 49248), (2335, 49248), (2590, 49248), (3100, 49248), (6172, 49248), (10268, 49248), (35098, 218789), (67871, 49248), (133151, 49248), (36441, 20902), (2078, 18401), (2076, 18401), (2458, 22053), (2110, 18369), (2108, 18369), (2366, 214721), (2459, 22052), (2459, 21540), (2463, 20512), (10300, 214721), (2463, 16416), (34876, 214721), (2458, 218661), (2458, 153125), (2330, 218789), (36440, 20902), (35928, 20902), (6172, 214753), (233049, 20902), (167513, 20902)],
  [(39028, 26377), (10250, 218789), (10252, 18337), (10248, 218789), (43080, 218789), (39028, 26505), (10506, 218789), (14348, 18337), (6647, 24584), (43016, 218789), (39028, 91913), (39028, 157449), (2055, 16408), (2054, 16408), (212649, 49494), (2535, 16408), (34884, 226985), (2439, 16408), (2310, 226985), (2566, 16408), (3076, 16408), (2052, 16408), (10727, 16408), (204473, 49478), (34820, 226985), (67847, 16408), (133127, 16408), (6646, 26121), (10254, 214689), (10252, 214689), (43084, 214689), (39028, 222857)],
  [(10510, 214689), (6647, 26120), (6647, 25608), (14348, 214689), (43020, 214689), (6646, 222729), (6646, 157193), (36377, 20966), (2078, 51169), (2076, 51169), (2110, 51137), (2108, 51137), (2366, 247489), (10300, 247489), (34872, 218821), (2334, 247457), (36376, 20902), (35864, 20902), (6172, 247457), (10268, 247457), (232985, 20902), (167449, 20902), (2063, 57440), (2062, 57440), (2060, 57440), (2479, 57424), (35146, 218789), (2447, 57440), (2319, 57440), (2574, 57440), (3084, 57440), (6156, 57440)],
  [(6647, 16392), (35082, 218789), (67855, 57440), (133135, 57440), (10666, 54869), (43114, 22293), (10667, 53332), (43112, 22293), (10671, 49232), (2495, 49216), (10667, 54868), (10667, 54356), (10671, 53328), (10666, 251477), (10666, 185941), (10664, 53334), (76200, 53334), (141736, 53334), (2072, 21479), (2072, 21991), (6148, 57448), (2072, 29159), (2072, 53735), (2072, 86503), (2072, 152039), (6151, 49240), (6150, 49240), (6148, 49240), (6567, 49240), (39238, 214705), (6535, 49240), (6407, 49240)],
  [(6662, 49240), (7172, 49240), (14759, 49240), (34904, 217255), (39174, 214705), (71943, 49240), (137223, 49240), (6582, 58953), (8117, 57418), (10252, 214753), (6583, 57416), (6199, 25032), (2364, 214721), (10632, 21046), (10632, 21558), (10636, 20528), (2524, 24608), (2524, 16416), (6615, 57384), (10632, 217143), (10632, 151607), (10504, 217271), (6583, 58952), (6583, 58440), (10248, 217271), (14348, 214753), (6582, 255561), (6582, 190025), (2055, 16888), (2054, 22521), (35158, 226985), (2471, 49240)],
  [(35142, 226985), (2439, 49240), (2311, 49240), (2566, 49240), (3076, 49240), (2052, 16891), (10663, 49240), (34904, 213159), (35078, 226985), (67847, 49240), (133127, 49240), (6614, 58921), (2364, 247489), (6615, 58920), (6615, 58408), (6204, 247489), (6614, 255529), (6614, 189993), (10264, 218853), (10264, 251557), (35094, 226985), (34840, 16807), (2116, 55201), (2310, 251553), (34840, 17319), (34840, 17831), (34840, 24999), (34840, 82343), (34840, 147879), (44585, 20950), (235671, 24872), (44584, 217303)],
  [(44072, 217303), (34844, 24608), (34844, 16416), (43048, 217303), (241193, 20950), (175657, 20950), (6230, 25000), (2142, 16800), (10664, 20566), (2142, 24992), (2142, 49568), (2142, 82336), (2142, 147872), (35166, 214689), (35158, 222889), (198844, 51009), (200377, 53574), (35166, 222881), (67898, 22213), (2234, 55109), (67899, 20676), (35159, 24744), (39239, 16560), (35167, 16544), (67903, 16576), (67899, 22212), (67899, 21700), (2232, 53575), (35159, 28840), (35167, 24736), (67903, 49344), (67903, 147648)],
  [(133434, 87749), (67770, 55109), (133179, 86212), (35159, 90280), (39239, 82096), (35167, 82080), (133183, 82112), (133179, 87748), (133179, 87236), (67768, 55109), (35159, 94376), (35167, 90272), (133183, 114880), (199354, 53573), (35158, 221353), (39238, 213169), (35166, 213153), (199358, 49473), (199354, 54597), (198841, 53574), (35158, 225449), (35166, 221345), (35166, 213665), (199866, 54085), (35158, 221865), (39238, 213681), (199868, 49985), (199353, 53574), (35158, 225961), (35166, 221857), (2111, 245952), (2110, 245952)],
  [(2108, 245952), (2367, 245952), (2622, 245952), (3132, 245952), (2519, 28712), (2527, 24608), (2527, 16416), (2527, 49184), (2527, 245792), (2527, 180256), (35142, 222889), (35142, 214705), (200377, 49478), (67898, 18117), (2234, 51013), (67899, 16580), (35143, 24744), (35143, 16560), (67899, 18116), (67899, 17604), (2232, 49479), (35143, 28840), (133434, 83653), (67770, 51013), (133179, 82116), (35143, 90280), (35143, 82096), (133179, 83652), (133179, 83140), (67768, 51013), (35143, 94376), (199354, 49477)],
  [(35142, 221353), (35142, 213169), (199354, 50501), (198841, 49478), (35142, 225449), (199866, 49989), (35142, 221865), (35142, 213681), (199353, 49478), (35142, 225961), (2503, 28712), (2398, 214689), (6486, 222889), (6470, 214705), (198844, 18241), (200377, 20806), (198844, 22337), (2398, 222881), (2398, 247457), (2234, 22341), (2232, 20807), (67903, 20672), (2399, 24736), (2399, 16544), (2399, 49312), (67770, 22341), (6487, 90280), (6471, 82096), (2399, 82080), (67768, 22341), (133183, 86208), (2399, 90272)],
  [(2399, 114848), (199354, 20805), (198841, 20806), (199358, 16705), (199354, 21829), (199358, 20801), (2398, 221345), (2398, 213153), (2398, 245921), (2398, 213665), (199866, 21317), (6486, 221865), (6470, 213681), (199868, 17217), (199353, 20806), (199868, 21313), (2398, 221857), (2398, 246433), (2055, 217312), (2054, 217312), (2391, 225448), (2394, 214693), (2375, 225448), (2439, 49248), (2311, 49248), (2566, 49248), (3076, 49248), (2052, 217312), (2394, 222885), (35079, 225448), (67847, 49248), (133127, 49248)],
  [(2140, 16803), (6228, 25003), (208557, 49490), (200381, 49474), (2140, 17315), (2140, 17827), (208557, 53586), (2140, 24995), (2140, 49571), (2140, 82339), (2140, 147875), (35102, 213217), (199358, 50497), (199358, 53569), (35102, 221345), (35102, 213153), (35102, 213665), (39190, 221865), (39174, 213681), (35102, 213729), (199868, 54081), (35102, 221857), (6204, 245952), (35231, 24608), (35231, 16416), (43048, 218837), (231484, 18369), (165948, 18369), (2055, 49248), (35098, 214693), (2052, 22521), (35098, 222885)],
  [(44584, 20950), (44072, 20950), (207018, 55125), (10283, 217300), (207016, 55125), (10287, 213200), (2111, 213184), (10283, 218836), (10283, 218324), (10287, 217296), (208553, 53590), (10284, 18385), (10284, 22481), (2108, 83905), (2108, 149441), (2104, 20935), (3613, 16866), (2076, 16867), (200349, 49506), (2330, 218853), (3612, 16867), (3100, 16867), (6172, 16867), (10268, 16867), (34844, 16867), (200221, 16866), (134685, 16866), (2104, 21447), (2104, 21959), (6148, 16432), (2104, 29127), (2104, 53703)],
  [(2104, 86471), (2104, 152007), (10794, 217301), (207017, 53590), (10798, 213201), (2622, 213185), (2622, 16833), (10794, 218325), (10798, 217297), (2622, 245953), (3132, 213697), (11306, 217813), (207529, 53590), (11308, 213713), (3132, 17345), (11308, 217809), (3132, 246465), (6204, 16835), (200357, 49498), (2074, 18405), (34904, 214693), (2330, 214693), (3612, 49506), (3100, 49506), (6168, 214693), (10264, 214693), (34840, 214693), (200221, 49506), (134685, 49506), (6204, 16834), (6204, 49986), (6204, 50498)],
  [(200357, 57682), (6204, 115010), (6204, 180546), (2063, 20528), (2062, 22513), (2060, 22513), (6184, 222933), (2511, 20528), (2447, 20528), (2319, 20528), (2574, 20528), (3084, 20528), (6152, 222885), (10263, 20520), (2074, 26597), (10260, 22505), (2072, 25063), (10711, 20520), (10647, 20520), (10519, 20520), (10774, 20520), (11284, 20520), (6168, 222885), (10260, 20520), (43028, 20520), (76055, 20520), (141335, 20520), (34828, 20528), (67855, 20528), (133135, 20528), (2079, 16416), (2078, 16416)],
  [(2076, 16416), (2335, 16416), (2590, 16416), (3100, 16416), (6172, 16416), (10268, 16416), (67871, 16416), (133151, 16416), (76074, 22229), (10410, 55125), (76075, 20692), (10408, 53591), (76079, 16592), (76075, 22228), (76075, 21716), (76079, 20688), (10408, 55125), (76074, 153301), (141610, 87765), (75946, 55125), (141355, 86228), (75944, 55125), (141359, 82128), (141355, 87764), (141355, 87252), (141359, 86224), (2490, 63045), (10250, 218805), (2491, 61508), (2495, 57408), (2111, 25024), (2110, 25024)],
  [(2108, 25027), (198879, 24864), (10632, 22068), (10632, 21556), (2527, 57376), (198719, 25024), (133183, 25024), (198847, 57664), (2491, 63044), (2491, 62532), (10248, 218805), (2495, 61504), (2490, 259653), (2490, 194117), (2522, 63013), (2106, 55237), (2523, 61476), (2523, 63012), (2523, 62500), (2527, 61472), (2522, 259621), (2522, 194085), (10634, 22069), (2106, 30661), (2362, 227013), (10635, 22068), (10635, 21556), (10639, 20528), (10280, 218837), (35130, 227013), (10634, 218677), (10634, 153141)],
  [(10506, 218805), (10250, 251557), (10248, 251557), (10312, 251557), (231583, 24864), (10632, 218677), (10632, 153141), (10504, 251557), (43016, 218805), (2554, 30213), (2555, 28676), (43338, 218805), (35194, 226949), (2555, 30212), (2555, 29700), (2559, 28672), (2559, 24576), (43274, 218805), (2554, 226821), (2554, 161285), (43338, 218789), (43274, 218789), (10666, 22101), (10346, 55189), (10667, 20564), (10344, 53655), (10671, 16464), (10602, 251541), (10667, 22100), (10667, 21588), (10671, 20560), (10344, 251541)],
  [(2495, 16448), (10666, 218709), (10666, 153173)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 71 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 71
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 18) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 18, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 18, w ≠ v → w ∉ g v →
      (∀ u < 18, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (18, []) = entry at hc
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 70 (extend g_0 14 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 14 3

private def g_s2 : Graph := extend g_s1 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 69 (extend g_s2 15 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 68 (extend g_s2 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 67 (extend g_s2 15 5) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 15 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 65 (extend g_s3 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 64 (extend g_s3 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 63 (extend g_s3 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 62 (extend g_s3 10 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 60 (extend g_s3 10 15) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)
  · exact sound deg 3 65 _ sub' cert_4
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)
  · exact sound deg 2 64 _ sub' cert_5
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)
  · exact sound deg 2 63 _ sub' cert_6
  · exact good_sound (a := 208569) (b := 53574) sub' (by decide)
  · exact sound deg 2 62 _ sub' cert_7
  · exact sound deg 3 60 _ sub' cert_8
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 59 (extend g_s2 15 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2490) (b := 54853) sub' (by decide)
  · exact sound deg 2 69 _ sub' cert_1
  · exact good_sound (a := 2491) (b := 53316) sub' (by decide)
  · exact sound deg 2 68 _ sub' cert_2
  · exact good_sound (a := 10671) (b := 49232) sub' (by decide)
  · exact sound deg 2 67 _ sub' cert_3
  · exact good_sound (a := 2495) (b := 49216) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2491) (b := 54852) sub' (by decide)
  · exact good_sound (a := 2491) (b := 54340) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 2495) (b := 53312) sub' (by decide)
  · exact sound deg 2 59 _ sub' cert_9
  · exact good_sound (a := 2495) (b := 49216) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2490) (b := 251461) sub' (by decide)
  · exact good_sound (a := 2490) (b := 185925) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6151) (b := 16408) sub' (by decide)
  · exact good_sound (a := 6150) (b := 16408) sub' (by decide)
  · exact good_sound (a := 6148) (b := 16408) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6631) (b := 16408) sub' (by decide)
  · exact good_sound (a := 6599) (b := 16408) sub' (by decide)
  · exact good_sound (a := 6535) (b := 16408) sub' (by decide)
  · exact good_sound (a := 6407) (b := 16408) sub' (by decide)
  · exact good_sound (a := 6662) (b := 16408) sub' (by decide)
  · exact good_sound (a := 7172) (b := 16408) sub' (by decide)
  · exact good_sound (a := 6148) (b := 16408) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14823) (b := 16408) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 39303) (b := 16408) sub' (by decide)
  · exact good_sound (a := 71943) (b := 16408) sub' (by decide)
  · exact good_sound (a := 137223) (b := 16408) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 58 (extend g_0 14 8) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 57 (extend g_s4 15 1) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 15 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 56 (extend g_s5 4 3) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 4 6

private def g_s7 : Graph := extend g_s6 1 3

private def g_s8 : Graph := extend g_s7 8 3

private def g_s9 : Graph := extend g_s8 11 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 55 (extend g_s9 10 4) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 53 (extend g_s10 12 6) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6151) (b := 49240) sub' (by decide)
  · exact good_sound (a := 6150) (b := 49240) sub' (by decide)
  · exact good_sound (a := 6148) (b := 49240) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6567) (b := 49240) sub' (by decide)
  · exact sound deg 3 53 _ sub' cert_14
  · exact good_sound (a := 6535) (b := 49240) sub' (by decide)
  · exact good_sound (a := 6407) (b := 49240) sub' (by decide)
  · exact good_sound (a := 6662) (b := 49240) sub' (by decide)
  · exact good_sound (a := 7172) (b := 49240) sub' (by decide)
  · exact good_sound (a := 6148) (b := 49240) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14759) (b := 49240) sub' (by decide)
  · exact good_sound (a := 34904) (b := 217255) sub' (by decide)
  · exact good_sound (a := 39174) (b := 214753) sub' (by decide)
  · exact good_sound (a := 71943) (b := 49240) sub' (by decide)
  · exact good_sound (a := 137223) (b := 49240) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 52 (extend g_s9 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 51 (extend g_s9 10 15) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34908) (b := 214689) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39254) (b := 222889) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_13
  · exact good_sound (a := 34908) (b := 214689) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 34908) (b := 214689) sub' (by decide)
  · exact good_sound (a := 34908) (b := 18337) sub' (by decide)
  · exact good_sound (a := 34908) (b := 214689) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 208553) (b := 53590) sub' (by decide)
  · exact sound deg 2 52 _ sub' cert_15
  · exact good_sound (a := 34908) (b := 222881) sub' (by decide)
  · exact good_sound (a := 34908) (b := 214689) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_16
  · exact good_sound (a := 34908) (b := 214689) sub' (by decide)
  · exact good_sound (a := 34908) (b := 214689) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2051) (b := 16888) sub' (by decide)
  · exact good_sound (a := 2050) (b := 18429) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35154) (b := 222893) sub' (by decide)
  · exact good_sound (a := 2467) (b := 49240) sub' (by decide)
  · exact good_sound (a := 35138) (b := 222893) sub' (by decide)
  · exact good_sound (a := 2435) (b := 49240) sub' (by decide)
  · exact good_sound (a := 2307) (b := 49240) sub' (by decide)
  · exact good_sound (a := 2562) (b := 49240) sub' (by decide)
  · exact good_sound (a := 3074) (b := 49240) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 39250) (b := 222893) sub' (by decide)
  · exact good_sound (a := 10659) (b := 49240) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 35074) (b := 222893) sub' (by decide)
  · exact good_sound (a := 67843) (b := 49240) sub' (by decide)
  · exact good_sound (a := 133123) (b := 49240) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39252) (b := 221355) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 39252) (b := 221355) sub' (by decide)
  · exact good_sound (a := 34908) (b := 16800) sub' (by decide)
  · exact good_sound (a := 39252) (b := 221355) sub' (by decide)
  · exact good_sound (a := 34908) (b := 16800) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 207019) (b := 55124) sub' (by decide)
  · exact good_sound (a := 207019) (b := 54612) sub' (by decide)
  · exact good_sound (a := 39252) (b := 221355) sub' (by decide)
  · exact good_sound (a := 207023) (b := 53584) sub' (by decide)
  · exact good_sound (a := 34908) (b := 24992) sub' (by decide)
  · exact good_sound (a := 198847) (b := 49472) sub' (by decide)
  · exact good_sound (a := 198847) (b := 49472) sub' (by decide)
  · exact good_sound (a := 34908) (b := 82336) sub' (by decide)
  · exact good_sound (a := 34908) (b := 147872) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34908) (b := 16803) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 208557) (b := 49490) sub' (by decide)
  · exact good_sound (a := 34908) (b := 16802) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 34908) (b := 16802) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 34908) (b := 17314) sub' (by decide)
  · exact good_sound (a := 34908) (b := 17826) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 208557) (b := 53586) sub' (by decide)
  · exact good_sound (a := 34908) (b := 24994) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 34908) (b := 82338) sub' (by decide)
  · exact good_sound (a := 34908) (b := 147874) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 50 (extend g_s5 4 13) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s5 4 15

private def g_s12 : Graph := extend g_s11 1 3

private def g_s13 : Graph := extend g_s12 6 11

private def g_s14 : Graph := extend g_s13 8 3

private def g_s15 : Graph := extend g_s14 11 14

private def g_s16 : Graph := extend g_s15 12 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 49 (extend g_s16 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 48 (extend g_s16 10 15) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34844) (b := 18337) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39190) (b := 222889) sub' (by decide)
  · exact good_sound (a := 39174) (b := 214705) sub' (by decide)
  · exact good_sound (a := 34844) (b := 18337) sub' (by decide)
  · exact good_sound (a := 34844) (b := 214753) sub' (by decide)
  · exact good_sound (a := 34844) (b := 18337) sub' (by decide)
  · exact good_sound (a := 34844) (b := 18337) sub' (by decide)
  · exact good_sound (a := 34844) (b := 18337) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_18
  · exact good_sound (a := 34844) (b := 26529) sub' (by decide)
  · exact good_sound (a := 34844) (b := 18337) sub' (by decide)
  · exact sound deg 2 48 _ sub' cert_19
  · exact good_sound (a := 34844) (b := 83873) sub' (by decide)
  · exact good_sound (a := 34844) (b := 149409) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34840) (b := 20903) sub' (by decide)
  · exact good_sound (a := 34840) (b := 20903) sub' (by decide)
  · exact good_sound (a := 34840) (b := 20903) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 34840) (b := 20903) sub' (by decide)
  · exact good_sound (a := 6212) (b := 25000) sub' (by decide)
  · exact good_sound (a := 34840) (b := 20903) sub' (by decide)
  · exact good_sound (a := 34840) (b := 20903) sub' (by decide)
  · exact good_sound (a := 34840) (b := 21415) sub' (by decide)
  · exact good_sound (a := 34840) (b := 21927) sub' (by decide)
  · exact good_sound (a := 6148) (b := 25003) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 34840) (b := 29095) sub' (by decide)
  · exact good_sound (a := 34840) (b := 20903) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 34840) (b := 86439) sub' (by decide)
  · exact good_sound (a := 34840) (b := 151975) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2051) (b := 16888) sub' (by decide)
  · exact good_sound (a := 2050) (b := 18429) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35090) (b := 222893) sub' (by decide)
  · exact good_sound (a := 2467) (b := 49240) sub' (by decide)
  · exact good_sound (a := 2112) (b := 25000) sub' (by decide)
  · exact good_sound (a := 2435) (b := 49240) sub' (by decide)
  · exact good_sound (a := 2306) (b := 222893) sub' (by decide)
  · exact good_sound (a := 2562) (b := 25000) sub' (by decide)
  · exact good_sound (a := 3074) (b := 25000) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 39186) (b := 222893) sub' (by decide)
  · exact good_sound (a := 10659) (b := 49240) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 35074) (b := 222893) sub' (by decide)
  · exact good_sound (a := 198659) (b := 25000) sub' (by decide)
  · exact good_sound (a := 133123) (b := 25000) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39188) (b := 221355) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 39188) (b := 221355) sub' (by decide)
  · exact good_sound (a := 34844) (b := 16800) sub' (by decide)
  · exact good_sound (a := 39252) (b := 221355) sub' (by decide)
  · exact good_sound (a := 34844) (b := 16800) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 40724) (b := 221355) sub' (by decide)
  · exact good_sound (a := 40212) (b := 221355) sub' (by decide)
  · exact good_sound (a := 39188) (b := 221355) sub' (by decide)
  · exact good_sound (a := 39188) (b := 221355) sub' (by decide)
  · exact good_sound (a := 34844) (b := 24992) sub' (by decide)
  · exact good_sound (a := 34844) (b := 16800) sub' (by decide)
  · exact good_sound (a := 39188) (b := 221355) sub' (by decide)
  · exact good_sound (a := 34844) (b := 82336) sub' (by decide)
  · exact good_sound (a := 34844) (b := 147872) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10666) (b := 22101) sub' (by decide)
  · exact good_sound (a := 40853) (b := 24682) sub' (by decide)
  · exact good_sound (a := 10667) (b := 20564) sub' (by decide)
  · exact good_sound (a := 39319) (b := 24680) sub' (by decide)
  · exact good_sound (a := 10671) (b := 16464) sub' (by decide)
  · exact good_sound (a := 34844) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 237205) (b := 24938) sub' (by decide)
  · exact good_sound (a := 10667) (b := 22100) sub' (by decide)
  · exact good_sound (a := 10667) (b := 21588) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 10671) (b := 20560) sub' (by decide)
  · exact good_sound (a := 34844) (b := 24672) sub' (by decide)
  · exact good_sound (a := 2495) (b := 16448) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10666) (b := 218709) sub' (by decide)
  · exact good_sound (a := 10666) (b := 153173) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 34844) (b := 16803) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 208557) (b := 49490) sub' (by decide)
  · exact good_sound (a := 34844) (b := 16802) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 34844) (b := 16802) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 34844) (b := 17314) sub' (by decide)
  · exact good_sound (a := 34844) (b := 17826) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 208557) (b := 53586) sub' (by decide)
  · exact good_sound (a := 34844) (b := 24994) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 34844) (b := 82338) sub' (by decide)
  · exact good_sound (a := 34844) (b := 147874) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6167) (b := 57448) sub' (by decide)
  · exact good_sound (a := 6166) (b := 57448) sub' (by decide)
  · exact good_sound (a := 6164) (b := 57448) sub' (by decide)
  · exact sound deg 2 56 _ sub' cert_12
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact good_sound (a := 6551) (b := 57448) sub' (by decide)
  · exact good_sound (a := 6423) (b := 57448) sub' (by decide)
  · exact good_sound (a := 6678) (b := 57448) sub' (by decide)
  · exact good_sound (a := 7188) (b := 57448) sub' (by decide)
  · exact good_sound (a := 6164) (b := 57448) sub' (by decide)
  · exact good_sound (a := 6164) (b := 57448) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 71959) (b := 57448) sub' (by decide)
  · exact good_sound (a := 137239) (b := 57448) sub' (by decide)

private def g_s17 : Graph := extend g_s4 15 5

private def g_s18 : Graph := extend g_s17 13 14

private def g_s19 : Graph := extend g_s18 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 47 (extend g_s19 6 1) = true := by
  decide +kernel

private def g_s20 : Graph := extend g_s19 6 5

private def g_s21 : Graph := extend g_s20 12 6

private def g_s22 : Graph := extend g_s21 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 46 (extend g_s22 17 2) = true := by
  decide +kernel

private def g_s23 : Graph := extend g_s22 17 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 45 (extend g_s23 5 16) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 44 (extend g_s23 5 17) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2111) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2110) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2367) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2622) (b := 213184) sub' (by decide)
  · exact good_sound (a := 3132) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2519) (b := 28712) sub' (by decide)
  · exact good_sound (a := 2527) (b := 24608) sub' (by decide)
  · exact good_sound (a := 2527) (b := 16416) sub' (by decide)
  · exact good_sound (a := 2527) (b := 49184) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_22
  · exact sound deg 2 44 _ sub' cert_23

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 43 (extend g_s22 17 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 42 (extend g_s22 17 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 41 (extend g_s22 17 15) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 198842) (b := 55109) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_21
  · exact good_sound (a := 35159) (b := 221352) sub' (by decide)
  · exact good_sound (a := 39239) (b := 213168) sub' (by decide)
  · exact good_sound (a := 35167) (b := 213152) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 35167) (b := 213152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 43 _ sub' cert_24
  · exact sound deg 2 42 _ sub' cert_25
  · exact good_sound (a := 198840) (b := 55109) sub' (by decide)
  · exact good_sound (a := 35159) (b := 225448) sub' (by decide)
  · exact good_sound (a := 35167) (b := 221344) sub' (by decide)
  · exact good_sound (a := 35167) (b := 213152) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_26
  · exact good_sound (a := 35167) (b := 213152) sub' (by decide)
  · exact absurd rfl hne

private def g_s24 : Graph := extend g_s21 2 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 40 (extend g_s24 17 2) = true := by
  decide +kernel

private def g_s25 : Graph := extend g_s24 17 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 39 (extend g_s25 5 16) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 38 (extend g_s25 5 17) = true := by
  decide +kernel

private theorem node_25 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2111) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2110) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2367) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2622) (b := 213184) sub' (by decide)
  · exact good_sound (a := 3132) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2503) (b := 28712) sub' (by decide)
  · exact good_sound (a := 2527) (b := 24608) sub' (by decide)
  · exact good_sound (a := 2527) (b := 16416) sub' (by decide)
  · exact good_sound (a := 2527) (b := 49184) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_28
  · exact sound deg 2 38 _ sub' cert_29

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 37 (extend g_s24 17 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 36 (extend g_s24 17 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 35 (extend g_s24 17 15) = true := by
  decide +kernel

private theorem node_24 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 198842) (b := 51013) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_27
  · exact good_sound (a := 35143) (b := 221352) sub' (by decide)
  · exact good_sound (a := 35143) (b := 213168) sub' (by decide)
  · exact good_sound (a := 35167) (b := 213152) sub' (by decide)
  · exact node_25 deg sub'
  · exact good_sound (a := 35167) (b := 213152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 37 _ sub' cert_30
  · exact sound deg 2 36 _ sub' cert_31
  · exact good_sound (a := 198840) (b := 51013) sub' (by decide)
  · exact good_sound (a := 35143) (b := 225448) sub' (by decide)
  · exact good_sound (a := 35167) (b := 221344) sub' (by decide)
  · exact good_sound (a := 35167) (b := 213152) sub' (by decide)
  · exact sound deg 2 35 _ sub' cert_32
  · exact good_sound (a := 35167) (b := 213152) sub' (by decide)
  · exact absurd rfl hne

private theorem node_21 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2055) (b := 16480) sub' (by decide)
  · exact good_sound (a := 2054) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_22 deg sub'
  · exact good_sound (a := 35162) (b := 214693) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 35162) (b := 214693) sub' (by decide)
  · exact good_sound (a := 2311) (b := 16480) sub' (by decide)
  · exact good_sound (a := 35162) (b := 214693) sub' (by decide)
  · exact good_sound (a := 35162) (b := 214693) sub' (by decide)
  · exact good_sound (a := 2052) (b := 16480) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 35162) (b := 222885) sub' (by decide)
  · exact good_sound (a := 35162) (b := 214693) sub' (by decide)
  · exact good_sound (a := 35207) (b := 16480) sub' (by decide)
  · exact good_sound (a := 35162) (b := 214693) sub' (by decide)
  · exact good_sound (a := 35162) (b := 214693) sub' (by decide)

private theorem node_20 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35162) (b := 218789) sub' (by decide)
  · exact good_sound (a := 6150) (b := 16480) sub' (by decide)
  · exact good_sound (a := 35162) (b := 218789) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35162) (b := 218789) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 35162) (b := 218789) sub' (by decide)
  · exact good_sound (a := 6407) (b := 16480) sub' (by decide)
  · exact good_sound (a := 35162) (b := 218789) sub' (by decide)
  · exact good_sound (a := 35162) (b := 218789) sub' (by decide)
  · exact good_sound (a := 6148) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 35162) (b := 226981) sub' (by decide)
  · exact good_sound (a := 35162) (b := 218789) sub' (by decide)
  · exact good_sound (a := 39303) (b := 16480) sub' (by decide)
  · exact good_sound (a := 35162) (b := 218789) sub' (by decide)
  · exact good_sound (a := 35162) (b := 218789) sub' (by decide)

private def g_s26 : Graph := extend g_s19 6 8

private def g_s27 : Graph := extend g_s26 12 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 34 (extend g_s27 17 2) = true := by
  decide +kernel

private def g_s28 : Graph := extend g_s27 17 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 33 (extend g_s28 5 16) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 32 (extend g_s28 5 17) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2111) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2110) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2367) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2622) (b := 213184) sub' (by decide)
  · exact good_sound (a := 3132) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2108) (b := 213184) sub' (by decide)
  · exact good_sound (a := 6204) (b := 213184) sub' (by decide)
  · exact good_sound (a := 2527) (b := 24608) sub' (by decide)
  · exact good_sound (a := 2527) (b := 16416) sub' (by decide)
  · exact good_sound (a := 2527) (b := 49184) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_34
  · exact sound deg 2 32 _ sub' cert_35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 31 (extend g_s27 17 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 30 (extend g_s27 17 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 2 29 (extend g_s27 17 12) = true := by
  decide +kernel

private theorem node_27 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 198842) (b := 22341) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_33
  · exact good_sound (a := 6487) (b := 221352) sub' (by decide)
  · exact good_sound (a := 6471) (b := 213168) sub' (by decide)
  · exact good_sound (a := 2399) (b := 213152) sub' (by decide)
  · exact node_28 deg sub'
  · exact good_sound (a := 2399) (b := 213152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 31 _ sub' cert_36
  · exact sound deg 2 30 _ sub' cert_37
  · exact good_sound (a := 198840) (b := 22341) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_38
  · exact good_sound (a := 2399) (b := 221344) sub' (by decide)
  · exact good_sound (a := 2399) (b := 213152) sub' (by decide)
  · exact good_sound (a := 2399) (b := 245920) sub' (by decide)
  · exact good_sound (a := 2399) (b := 213152) sub' (by decide)
  · exact absurd rfl hne

private theorem node_26 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6151) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6150) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6148) (b := 49248) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2394) (b := 218789) sub' (by decide)
  · exact node_27 deg sub'
  · exact good_sound (a := 6535) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6407) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6662) (b := 49248) sub' (by decide)
  · exact good_sound (a := 7172) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6148) (b := 49248) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2394) (b := 226981) sub' (by decide)
  · exact good_sound (a := 2394) (b := 218789) sub' (by decide)
  · exact good_sound (a := 2394) (b := 251557) sub' (by decide)
  · exact good_sound (a := 71943) (b := 49248) sub' (by decide)
  · exact good_sound (a := 137223) (b := 49248) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 2 28 (extend g_s19 6 11) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10666) (b := 22101) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_20
  · exact good_sound (a := 10667) (b := 20564) sub' (by decide)
  · exact good_sound (a := 6583) (b := 24648) sub' (by decide)
  · exact good_sound (a := 10671) (b := 16464) sub' (by decide)
  · exact node_20 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_26 deg sub'
  · exact good_sound (a := 10667) (b := 22100) sub' (by decide)
  · exact good_sound (a := 10667) (b := 21588) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_39
  · exact good_sound (a := 10671) (b := 20560) sub' (by decide)
  · exact good_sound (a := 2495) (b := 24640) sub' (by decide)
  · exact good_sound (a := 2495) (b := 16448) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10666) (b := 218709) sub' (by decide)
  · exact good_sound (a := 10666) (b := 153173) sub' (by decide)

private def g_s29 : Graph := extend g_s18 4 15

private def g_s30 : Graph := extend g_s29 12 15

private def g_s31 : Graph := extend g_s30 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 2 27 (extend g_s31 17 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 2 26 (extend g_s31 17 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 2 25 (extend g_s31 17 15) = true := by
  decide +kernel

private theorem node_31 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 198846) (b := 51009) sub' (by decide)
  · exact good_sound (a := 198844) (b := 51009) sub' (by decide)
  · exact good_sound (a := 39191) (b := 221352) sub' (by decide)
  · exact good_sound (a := 39175) (b := 213168) sub' (by decide)
  · exact good_sound (a := 35103) (b := 213152) sub' (by decide)
  · exact good_sound (a := 35103) (b := 213216) sub' (by decide)
  · exact good_sound (a := 35103) (b := 213152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 27 _ sub' cert_40
  · exact sound deg 2 26 _ sub' cert_41
  · exact good_sound (a := 198844) (b := 51009) sub' (by decide)
  · exact good_sound (a := 202940) (b := 51009) sub' (by decide)
  · exact good_sound (a := 35103) (b := 221344) sub' (by decide)
  · exact good_sound (a := 35103) (b := 213152) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_42
  · exact good_sound (a := 35103) (b := 213152) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 2 24 (extend g_s30 10 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 2 23 (extend g_s30 10 15) = true := by
  decide +kernel

private theorem node_30 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35102) (b := 214689) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39190) (b := 222889) sub' (by decide)
  · exact good_sound (a := 39174) (b := 214705) sub' (by decide)
  · exact good_sound (a := 35102) (b := 214689) sub' (by decide)
  · exact good_sound (a := 35102) (b := 214753) sub' (by decide)
  · exact good_sound (a := 35102) (b := 214689) sub' (by decide)
  · exact node_31 deg sub'
  · exact good_sound (a := 35102) (b := 214689) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 200377) (b := 53574) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_43
  · exact good_sound (a := 35102) (b := 222881) sub' (by decide)
  · exact good_sound (a := 35102) (b := 214689) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_44
  · exact good_sound (a := 35102) (b := 214689) sub' (by decide)
  · exact good_sound (a := 35102) (b := 214689) sub' (by decide)

private theorem node_29 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6151) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6150) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6148) (b := 49248) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35098) (b := 218789) sub' (by decide)
  · exact good_sound (a := 35098) (b := 218853) sub' (by decide)
  · exact good_sound (a := 6535) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6407) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6662) (b := 49248) sub' (by decide)
  · exact good_sound (a := 7172) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6148) (b := 49248) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 35098) (b := 226981) sub' (by decide)
  · exact good_sound (a := 35098) (b := 218789) sub' (by decide)
  · exact node_30 deg sub'
  · exact good_sound (a := 71943) (b := 49248) sub' (by decide)
  · exact good_sound (a := 137223) (b := 49248) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2079) (b := 49248) sub' (by decide)
  · exact good_sound (a := 2078) (b := 49248) sub' (by decide)
  · exact good_sound (a := 2076) (b := 49248) sub' (by decide)
  · exact good_sound (a := 2076) (b := 49248) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_19 deg sub'
  · exact good_sound (a := 2463) (b := 49248) sub' (by decide)
  · exact good_sound (a := 2335) (b := 49248) sub' (by decide)
  · exact good_sound (a := 2590) (b := 49248) sub' (by decide)
  · exact good_sound (a := 3100) (b := 49248) sub' (by decide)
  · exact good_sound (a := 2076) (b := 49248) sub' (by decide)
  · exact good_sound (a := 6172) (b := 49248) sub' (by decide)
  · exact good_sound (a := 10268) (b := 49248) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_29 deg sub'
  · exact good_sound (a := 67871) (b := 49248) sub' (by decide)
  · exact good_sound (a := 133151) (b := 49248) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10255) (b := 49248) sub' (by decide)
  · exact good_sound (a := 10254) (b := 49248) sub' (by decide)
  · exact good_sound (a := 10252) (b := 49248) sub' (by decide)
  · exact good_sound (a := 10252) (b := 49248) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 43338) (b := 218805) sub' (by decide)
  · exact good_sound (a := 10639) (b := 49248) sub' (by decide)
  · exact good_sound (a := 10511) (b := 49248) sub' (by decide)
  · exact good_sound (a := 10766) (b := 49248) sub' (by decide)
  · exact good_sound (a := 11276) (b := 49248) sub' (by decide)
  · exact good_sound (a := 10252) (b := 49248) sub' (by decide)
  · exact good_sound (a := 14348) (b := 49248) sub' (by decide)
  · exact absurd rfl hne
  · exact node_18 deg sub'
  · exact good_sound (a := 43274) (b := 218805) sub' (by decide)
  · exact good_sound (a := 76047) (b := 49248) sub' (by decide)
  · exact good_sound (a := 141327) (b := 49248) sub' (by decide)

private def g_s32 : Graph := extend g_s4 15 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 2 22 (extend g_s32 5 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 2 21 (extend g_s32 5 2) = true := by
  decide +kernel

private def g_s33 : Graph := extend g_s32 5 4

private def g_s34 : Graph := extend g_s33 13 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 3 19 (extend g_s34 1 5) = true := by
  decide +kernel

private theorem node_34 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2108) (b := 16835) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6196) (b := 25035) sub' (by decide)
  · exact good_sound (a := 208557) (b := 49490) sub' (by decide)
  · exact sound deg 3 19 _ sub' cert_47
  · exact good_sound (a := 2108) (b := 16835) sub' (by decide)
  · exact good_sound (a := 2108) (b := 16835) sub' (by decide)
  · exact good_sound (a := 2108) (b := 16835) sub' (by decide)
  · exact good_sound (a := 2108) (b := 17347) sub' (by decide)
  · exact good_sound (a := 2108) (b := 17859) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 208557) (b := 53586) sub' (by decide)
  · exact good_sound (a := 2108) (b := 25027) sub' (by decide)
  · exact good_sound (a := 2108) (b := 16835) sub' (by decide)
  · exact good_sound (a := 2108) (b := 49603) sub' (by decide)
  · exact good_sound (a := 2108) (b := 82371) sub' (by decide)
  · exact good_sound (a := 2108) (b := 147907) sub' (by decide)

private theorem node_33 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10255) (b := 16432) sub' (by decide)
  · exact good_sound (a := 10250) (b := 22485) sub' (by decide)
  · exact good_sound (a := 10252) (b := 16432) sub' (by decide)
  · exact good_sound (a := 10248) (b := 20951) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10703) (b := 16432) sub' (by decide)
  · exact good_sound (a := 10639) (b := 16432) sub' (by decide)
  · exact good_sound (a := 10506) (b := 218837) sub' (by decide)
  · exact good_sound (a := 10766) (b := 16432) sub' (by decide)
  · exact good_sound (a := 11276) (b := 16432) sub' (by decide)
  · exact good_sound (a := 10248) (b := 20951) sub' (by decide)
  · exact good_sound (a := 14348) (b := 16432) sub' (by decide)
  · exact absurd rfl hne
  · exact node_34 deg sub'
  · exact good_sound (a := 43016) (b := 218837) sub' (by decide)
  · exact good_sound (a := 76047) (b := 16432) sub' (by decide)
  · exact good_sound (a := 141327) (b := 16432) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 18 (extend g_s32 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 2 17 (extend g_s32 5 10) = true := by
  decide +kernel

private def g_s35 : Graph := extend g_s32 5 12

private def g_s36 : Graph := extend g_s35 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 3 15 (extend g_s36 2 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 3 13 (extend g_s36 2 13) = true := by
  decide +kernel

private theorem node_36 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2055) (b := 20536) sub' (by decide)
  · exact good_sound (a := 2054) (b := 22521) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 14376) (b := 214741) sub' (by decide)
  · exact sound deg 3 15 _ sub' cert_50
  · exact good_sound (a := 2503) (b := 20536) sub' (by decide)
  · exact good_sound (a := 2439) (b := 20536) sub' (by decide)
  · exact good_sound (a := 2311) (b := 20536) sub' (by decide)
  · exact good_sound (a := 2566) (b := 20536) sub' (by decide)
  · exact good_sound (a := 3076) (b := 20536) sub' (by decide)
  · exact good_sound (a := 2052) (b := 22521) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 13 _ sub' cert_51
  · exact good_sound (a := 6200) (b := 214725) sub' (by decide)
  · exact good_sound (a := 34820) (b := 20536) sub' (by decide)
  · exact good_sound (a := 67847) (b := 20536) sub' (by decide)
  · exact good_sound (a := 133127) (b := 20536) sub' (by decide)

private theorem node_35 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6204) (b := 214721) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 208553) (b := 53590) sub' (by decide)
  · exact good_sound (a := 14380) (b := 214737) sub' (by decide)
  · exact good_sound (a := 208553) (b := 53590) sub' (by decide)
  · exact good_sound (a := 6204) (b := 214721) sub' (by decide)
  · exact good_sound (a := 6204) (b := 214721) sub' (by decide)
  · exact good_sound (a := 6204) (b := 18369) sub' (by decide)
  · exact good_sound (a := 6204) (b := 214721) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 208553) (b := 53590) sub' (by decide)
  · exact node_36 deg sub'
  · exact good_sound (a := 208553) (b := 53590) sub' (by decide)
  · exact good_sound (a := 6204) (b := 214721) sub' (by decide)
  · exact good_sound (a := 6204) (b := 247489) sub' (by decide)
  · exact good_sound (a := 6204) (b := 214721) sub' (by decide)
  · exact good_sound (a := 6204) (b := 214721) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_52 : check 2 12 (extend g_s32 5 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_53 : check 2 11 (extend g_s32 5 16) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_54 : check 2 10 (extend g_s32 5 17) = true := by
  decide +kernel

private theorem node_32 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 22 _ sub' cert_45
  · exact good_sound (a := 10282) (b := 22485) sub' (by decide)
  · exact sound deg 2 21 _ sub' cert_46
  · exact good_sound (a := 10280) (b := 20951) sub' (by decide)
  · exact node_33 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10538) (b := 218837) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_48
  · exact sound deg 2 17 _ sub' cert_49
  · exact good_sound (a := 10280) (b := 20951) sub' (by decide)
  · exact node_35 deg sub'
  · exact good_sound (a := 10280) (b := 218837) sub' (by decide)
  · exact sound deg 2 12 _ sub' cert_52
  · exact good_sound (a := 43048) (b := 218837) sub' (by decide)
  · exact sound deg 2 11 _ sub' cert_53
  · exact sound deg 2 10 _ sub' cert_54

private def g_s37 : Graph := extend g_s4 15 13

private def g_s38 : Graph := extend g_s37 3 14

private def g_s39 : Graph := extend g_s38 4 6

private def g_s40 : Graph := extend g_s39 1 13

private def g_s41 : Graph := extend g_s40 8 13

private def g_s42 : Graph := extend g_s41 11 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_55 : check 3 8 (extend g_s42 12 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_56 : check 2 7 (extend g_s42 12 15) = true := by
  decide +kernel

private theorem node_42 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s42 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s42 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6151) (b := 57424) sub' (by decide)
  · exact good_sound (a := 6150) (b := 57424) sub' (by decide)
  · exact good_sound (a := 6148) (b := 57424) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6567) (b := 57424) sub' (by decide)
  · exact sound deg 3 8 _ sub' cert_55
  · exact good_sound (a := 6535) (b := 57424) sub' (by decide)
  · exact good_sound (a := 6407) (b := 57424) sub' (by decide)
  · exact good_sound (a := 6662) (b := 57424) sub' (by decide)
  · exact good_sound (a := 7172) (b := 57424) sub' (by decide)
  · exact good_sound (a := 6148) (b := 57424) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 35162) (b := 226981) sub' (by decide)
  · exact good_sound (a := 35162) (b := 218789) sub' (by decide)
  · exact sound deg 2 7 _ sub' cert_56
  · exact good_sound (a := 71943) (b := 57424) sub' (by decide)
  · exact good_sound (a := 137223) (b := 57424) sub' (by decide)

private theorem node_41 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s41 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s41 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2051) (b := 25056) sub' (by decide)
  · exact good_sound (a := 2050) (b := 18413) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35154) (b := 214701) sub' (by decide)
  · exact good_sound (a := 2467) (b := 57424) sub' (by decide)
  · exact good_sound (a := 35138) (b := 218805) sub' (by decide)
  · exact good_sound (a := 2435) (b := 57424) sub' (by decide)
  · exact good_sound (a := 2307) (b := 57424) sub' (by decide)
  · exact good_sound (a := 2562) (b := 57424) sub' (by decide)
  · exact good_sound (a := 3074) (b := 57424) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 39250) (b := 214701) sub' (by decide)
  · exact good_sound (a := 43088) (b := 214701) sub' (by decide)
  · exact node_42 deg sub'
  · exact good_sound (a := 35074) (b := 218805) sub' (by decide)
  · exact good_sound (a := 67843) (b := 57424) sub' (by decide)
  · exact good_sound (a := 133123) (b := 57424) sub' (by decide)

private theorem node_40 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s40 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s40 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35164) (b := 221347) sub' (by decide)
  · exact good_sound (a := 35164) (b := 221347) sub' (by decide)
  · exact good_sound (a := 35164) (b := 221347) sub' (by decide)
  · exact good_sound (a := 43100) (b := 16800) sub' (by decide)
  · exact good_sound (a := 35164) (b := 221347) sub' (by decide)
  · exact good_sound (a := 43100) (b := 16800) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 207019) (b := 55124) sub' (by decide)
  · exact good_sound (a := 207019) (b := 54612) sub' (by decide)
  · exact good_sound (a := 35164) (b := 221347) sub' (by decide)
  · exact good_sound (a := 207023) (b := 53584) sub' (by decide)
  · exact node_41 deg sub'
  · exact good_sound (a := 198847) (b := 49472) sub' (by decide)
  · exact good_sound (a := 198847) (b := 49472) sub' (by decide)
  · exact good_sound (a := 43100) (b := 82336) sub' (by decide)
  · exact good_sound (a := 43100) (b := 147872) sub' (by decide)

private theorem node_39 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s39 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s39 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 43100) (b := 16803) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 204469) (b := 49482) sub' (by decide)
  · exact good_sound (a := 208557) (b := 49490) sub' (by decide)
  · exact good_sound (a := 43100) (b := 16802) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 43100) (b := 16802) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 43100) (b := 17314) sub' (by decide)
  · exact good_sound (a := 43100) (b := 17826) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 208557) (b := 53586) sub' (by decide)
  · exact node_40 deg sub'
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 43100) (b := 82338) sub' (by decide)
  · exact good_sound (a := 43100) (b := 147874) sub' (by decide)

private def g_s43 : Graph := extend g_s38 4 13

private def g_s44 : Graph := extend g_s43 1 13

private def g_s45 : Graph := extend g_s44 11 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_57 : check 3 5 (extend g_s45 12 13) = true := by
  decide +kernel

private theorem node_45 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s45 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s45 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6151) (b := 57424) sub' (by decide)
  · exact good_sound (a := 6150) (b := 57424) sub' (by decide)
  · exact good_sound (a := 6148) (b := 57424) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6567) (b := 57424) sub' (by decide)
  · exact good_sound (a := 10264) (b := 218853) sub' (by decide)
  · exact good_sound (a := 6535) (b := 57424) sub' (by decide)
  · exact good_sound (a := 6407) (b := 57424) sub' (by decide)
  · exact good_sound (a := 6662) (b := 57424) sub' (by decide)
  · exact good_sound (a := 7172) (b := 57424) sub' (by decide)
  · exact good_sound (a := 6148) (b := 57424) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 5 _ sub' cert_57
  · exact good_sound (a := 10264) (b := 218789) sub' (by decide)
  · exact good_sound (a := 10264) (b := 251557) sub' (by decide)
  · exact good_sound (a := 71943) (b := 57424) sub' (by decide)
  · exact good_sound (a := 137223) (b := 57424) sub' (by decide)

private theorem node_44 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s44 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s44 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2051) (b := 57440) sub' (by decide)
  · exact good_sound (a := 2050) (b := 18413) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10256) (b := 214701) sub' (by decide)
  · exact good_sound (a := 2467) (b := 57424) sub' (by decide)
  · exact good_sound (a := 35138) (b := 218805) sub' (by decide)
  · exact good_sound (a := 2435) (b := 57424) sub' (by decide)
  · exact good_sound (a := 2307) (b := 57424) sub' (by decide)
  · exact good_sound (a := 2562) (b := 57424) sub' (by decide)
  · exact good_sound (a := 3074) (b := 57424) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14352) (b := 214701) sub' (by decide)
  · exact good_sound (a := 10256) (b := 214701) sub' (by decide)
  · exact node_45 deg sub'
  · exact good_sound (a := 35074) (b := 218805) sub' (by decide)
  · exact good_sound (a := 67843) (b := 57424) sub' (by decide)
  · exact good_sound (a := 133123) (b := 57424) sub' (by decide)

private theorem node_43 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s43 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s43 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10268) (b := 16803) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 204469) (b := 49482) sub' (by decide)
  · exact good_sound (a := 208557) (b := 49490) sub' (by decide)
  · exact good_sound (a := 10268) (b := 49506) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 10268) (b := 16802) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 10268) (b := 49986) sub' (by decide)
  · exact good_sound (a := 10268) (b := 50498) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 208557) (b := 53586) sub' (by decide)
  · exact node_44 deg sub'
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 10268) (b := 115010) sub' (by decide)
  · exact good_sound (a := 10268) (b := 180546) sub' (by decide)

private def g_s46 : Graph := extend g_s38 4 15

private def g_s47 : Graph := extend g_s46 1 13

private def g_s48 : Graph := extend g_s47 6 11

private def g_s49 : Graph := extend g_s48 8 13

private def g_s50 : Graph := extend g_s49 11 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_58 : check 3 3 (extend g_s50 12 15) = true := by
  decide +kernel

private theorem node_50 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s50 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s50 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6151) (b := 24992) sub' (by decide)
  · exact good_sound (a := 6150) (b := 24992) sub' (by decide)
  · exact good_sound (a := 6148) (b := 24992) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35098) (b := 218789) sub' (by decide)
  · exact good_sound (a := 6212) (b := 24992) sub' (by decide)
  · exact good_sound (a := 35098) (b := 218789) sub' (by decide)
  · exact good_sound (a := 43032) (b := 22437) sub' (by decide)
  · exact good_sound (a := 6662) (b := 24992) sub' (by decide)
  · exact good_sound (a := 7172) (b := 24992) sub' (by decide)
  · exact good_sound (a := 6148) (b := 24992) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 35098) (b := 226981) sub' (by decide)
  · exact good_sound (a := 35098) (b := 218789) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_58
  · exact good_sound (a := 202759) (b := 24992) sub' (by decide)
  · exact good_sound (a := 137223) (b := 24992) sub' (by decide)

private theorem node_49 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s49 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s49 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2051) (b := 25056) sub' (by decide)
  · exact good_sound (a := 2050) (b := 18413) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35090) (b := 214701) sub' (by decide)
  · exact good_sound (a := 2467) (b := 57424) sub' (by decide)
  · exact good_sound (a := 2112) (b := 24992) sub' (by decide)
  · exact good_sound (a := 2435) (b := 57424) sub' (by decide)
  · exact good_sound (a := 2306) (b := 218805) sub' (by decide)
  · exact good_sound (a := 2562) (b := 24992) sub' (by decide)
  · exact good_sound (a := 3074) (b := 24992) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 39186) (b := 214701) sub' (by decide)
  · exact good_sound (a := 43024) (b := 214701) sub' (by decide)
  · exact node_50 deg sub'
  · exact good_sound (a := 35074) (b := 218805) sub' (by decide)
  · exact good_sound (a := 198659) (b := 24992) sub' (by decide)
  · exact good_sound (a := 133123) (b := 24992) sub' (by decide)

private theorem node_48 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s48 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s48 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35100) (b := 221347) sub' (by decide)
  · exact good_sound (a := 35100) (b := 221347) sub' (by decide)
  · exact good_sound (a := 35100) (b := 221347) sub' (by decide)
  · exact good_sound (a := 43036) (b := 16800) sub' (by decide)
  · exact good_sound (a := 35164) (b := 221347) sub' (by decide)
  · exact good_sound (a := 43036) (b := 16800) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 36636) (b := 221347) sub' (by decide)
  · exact good_sound (a := 36124) (b := 221347) sub' (by decide)
  · exact good_sound (a := 35100) (b := 221347) sub' (by decide)
  · exact good_sound (a := 39196) (b := 221347) sub' (by decide)
  · exact node_49 deg sub'
  · exact good_sound (a := 43036) (b := 16800) sub' (by decide)
  · exact good_sound (a := 35100) (b := 221347) sub' (by decide)
  · exact good_sound (a := 43036) (b := 82336) sub' (by decide)
  · exact good_sound (a := 43036) (b := 147872) sub' (by decide)

private theorem node_47 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s47 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s47 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10666) (b := 22101) sub' (by decide)
  · exact good_sound (a := 36765) (b := 24674) sub' (by decide)
  · exact good_sound (a := 10667) (b := 20564) sub' (by decide)
  · exact good_sound (a := 6583) (b := 16456) sub' (by decide)
  · exact good_sound (a := 10671) (b := 16464) sub' (by decide)
  · exact good_sound (a := 35231) (b := 16480) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 233117) (b := 24930) sub' (by decide)
  · exact good_sound (a := 10667) (b := 22100) sub' (by decide)
  · exact good_sound (a := 10667) (b := 21588) sub' (by decide)
  · exact node_48 deg sub'
  · exact good_sound (a := 10671) (b := 20560) sub' (by decide)
  · exact good_sound (a := 35231) (b := 24672) sub' (by decide)
  · exact good_sound (a := 2495) (b := 16448) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10666) (b := 218709) sub' (by decide)
  · exact good_sound (a := 10666) (b := 153173) sub' (by decide)

private theorem node_46 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s46 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s46 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 43036) (b := 16803) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 204469) (b := 49482) sub' (by decide)
  · exact good_sound (a := 208557) (b := 49490) sub' (by decide)
  · exact good_sound (a := 43036) (b := 16802) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 43036) (b := 16802) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 43036) (b := 17314) sub' (by decide)
  · exact good_sound (a := 43036) (b := 17826) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 208557) (b := 53586) sub' (by decide)
  · exact node_47 deg sub'
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 200381) (b := 49474) sub' (by decide)
  · exact good_sound (a := 43036) (b := 82338) sub' (by decide)
  · exact good_sound (a := 43036) (b := 147874) sub' (by decide)

private theorem node_38 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s38 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s38 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2079) (b := 57440) sub' (by decide)
  · exact good_sound (a := 2078) (b := 57440) sub' (by decide)
  · exact good_sound (a := 2076) (b := 57440) sub' (by decide)
  · exact good_sound (a := 2076) (b := 57440) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_39 deg sub'
  · exact good_sound (a := 2463) (b := 57440) sub' (by decide)
  · exact good_sound (a := 2335) (b := 57440) sub' (by decide)
  · exact good_sound (a := 2590) (b := 57440) sub' (by decide)
  · exact good_sound (a := 3100) (b := 57440) sub' (by decide)
  · exact good_sound (a := 2076) (b := 57440) sub' (by decide)
  · exact good_sound (a := 6172) (b := 57440) sub' (by decide)
  · exact node_43 deg sub'
  · exact absurd (by decide) hn
  · exact node_46 deg sub'
  · exact good_sound (a := 67871) (b := 57440) sub' (by decide)
  · exact good_sound (a := 133151) (b := 57440) sub' (by decide)

private theorem node_37 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2063) (b := 57440) sub' (by decide)
  · exact good_sound (a := 2062) (b := 57440) sub' (by decide)
  · exact good_sound (a := 2060) (b := 57440) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2479) (b := 57424) sub' (by decide)
  · exact good_sound (a := 35146) (b := 218805) sub' (by decide)
  · exact good_sound (a := 2447) (b := 57424) sub' (by decide)
  · exact good_sound (a := 2319) (b := 57424) sub' (by decide)
  · exact good_sound (a := 2574) (b := 57424) sub' (by decide)
  · exact good_sound (a := 3084) (b := 57424) sub' (by decide)
  · exact good_sound (a := 2060) (b := 57440) sub' (by decide)
  · exact good_sound (a := 6156) (b := 57424) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_38 deg sub'
  · exact good_sound (a := 35082) (b := 218805) sub' (by decide)
  · exact good_sound (a := 67855) (b := 57424) sub' (by decide)
  · exact good_sound (a := 133135) (b := 57424) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10666) (b := 54869) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_11
  · exact good_sound (a := 10667) (b := 53332) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 10671) (b := 49232) sub' (by decide)
  · exact node_17 deg sub'
  · exact good_sound (a := 2495) (b := 49216) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10667) (b := 54868) sub' (by decide)
  · exact good_sound (a := 10667) (b := 54356) sub' (by decide)
  · exact node_32 deg sub'
  · exact good_sound (a := 10671) (b := 53328) sub' (by decide)
  · exact node_37 deg sub'
  · exact good_sound (a := 2495) (b := 49216) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 10666) (b := 251477) sub' (by decide)
  · exact good_sound (a := 10666) (b := 185941) sub' (by decide)

private def g_s51 : Graph := extend g_0 14 13

private def g_s52 : Graph := extend g_s51 3 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_59 : check 2 2 (extend g_s52 12 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_60 : check 2 1 (extend g_s52 12 14) = true := by
  decide +kernel

private theorem node_52 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s52 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s52 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6151) (b := 24592) sub' (by decide)
  · exact good_sound (a := 6150) (b := 24592) sub' (by decide)
  · exact good_sound (a := 6148) (b := 24592) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6631) (b := 24592) sub' (by decide)
  · exact good_sound (a := 6599) (b := 24592) sub' (by decide)
  · exact good_sound (a := 6535) (b := 24592) sub' (by decide)
  · exact good_sound (a := 6407) (b := 24592) sub' (by decide)
  · exact good_sound (a := 6662) (b := 24592) sub' (by decide)
  · exact good_sound (a := 7172) (b := 24592) sub' (by decide)
  · exact good_sound (a := 6148) (b := 24592) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 2 _ sub' cert_59
  · exact sound deg 2 1 _ sub' cert_60
  · exact good_sound (a := 39303) (b := 24592) sub' (by decide)
  · exact good_sound (a := 71943) (b := 24592) sub' (by decide)
  · exact good_sound (a := 137223) (b := 24592) sub' (by decide)

private theorem node_51 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s51 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s51 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2063) (b := 24592) sub' (by decide)
  · exact good_sound (a := 2062) (b := 24592) sub' (by decide)
  · exact good_sound (a := 2060) (b := 24592) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2543) (b := 24592) sub' (by decide)
  · exact good_sound (a := 2511) (b := 24592) sub' (by decide)
  · exact good_sound (a := 2447) (b := 24592) sub' (by decide)
  · exact good_sound (a := 2319) (b := 24592) sub' (by decide)
  · exact good_sound (a := 2574) (b := 24592) sub' (by decide)
  · exact good_sound (a := 3084) (b := 24592) sub' (by decide)
  · exact good_sound (a := 2060) (b := 24592) sub' (by decide)
  · exact good_sound (a := 6156) (b := 24592) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_52 deg sub'
  · exact good_sound (a := 35215) (b := 24592) sub' (by decide)
  · exact good_sound (a := 67855) (b := 24592) sub' (by decide)
  · exact good_sound (a := 133135) (b := 24592) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_61 : check 2 0 (extend g_0 14 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10730) (b := 22037) sub' (by decide)
  · exact sound deg 2 70 _ sub' cert_0
  · exact good_sound (a := 10731) (b := 20500) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 10735) (b := 16400) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 43370) (b := 218773) sub' (by decide)
  · exact sound deg 2 58 _ sub' cert_10
  · exact good_sound (a := 10731) (b := 22036) sub' (by decide)
  · exact good_sound (a := 10731) (b := 21524) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 10735) (b := 20496) sub' (by decide)
  · exact node_51 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 0 _ sub' cert_61
  · exact good_sound (a := 10730) (b := 218645) sub' (by decide)
  · exact good_sound (a := 10730) (b := 153109) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29451

theorem PEqualNP.Outside.L_lib_29451 :
  let N : List (List ℕ) := [[1, 9], [2, 11], [3, 12], [4, 13], [5, 14], [6, 7], [7, 15], [8, 16], [0, 1], [1, 10], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [7, 8], [8, 17], [0, 8]]
  ∀ M : List (List ℕ), M.length = 18 →
    (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 14 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29451.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
