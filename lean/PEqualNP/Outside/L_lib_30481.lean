import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30481

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [6, 17], [7, 18], [19, 20], [9, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7], [7, 8], [8, 9, 20], [8, 9], [9, 10], [0, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 13 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 23).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 23) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 23) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 23 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 23 ∧ st.testBit v = true}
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
  a.testBit 13 && b.testBit 16 && closed g a && closed g b &&
    (List.range 23).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 13 < 23) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 23) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(17, [1, 49, 2, 50, 3, 50, 0, 0, 51, 13, 52, 53, 54, 50, 55, 56, 14, 0, 57, 58, 59, 60, 48]), (22, [0, 61, 62, 63, 64, 63, 65, 65, 65, 65, 0, 66, 67, 63, 68, 69, 65, 63, 65, 65, 65, 65, 0]), (12, [70, 0, 0, 71, 72, 71, 70, 70, 70, 70, 70, 70, 0, 71, 73, 74, 70, 71, 70, 70, 70, 70, 70]), (12, [70, 0, 0, 71, 4, 71, 70, 70, 70, 70, 70, 70, 0, 71, 75, 76, 70, 71, 70, 70, 70, 70, 70]), (22, [0, 77, 78, 78, 5, 78, 79, 79, 79, 79, 0, 80, 81, 78, 78, 82, 79, 78, 79, 79, 79, 79, 0]), (3, [83, 84, 85, 0, 0, 0, 86, 87, 88, 89, 90, 91, 92, 93, 85, 94, 6, 12, 95, 96, 97, 98, 99]), (13, [100, 101, 0, 0, 102, 102, 103, 104, 105, 106, 107, 108, 109, 0, 110, 111, 7, 102, 112, 113, 114, 115, 116]), (1, [117, 0, 0, 118, 119, 8, 117, 117, 117, 117, 117, 117, 117, 0, 120, 121, 117, 10, 117, 117, 117, 117, 117]), (15, [122, 123, 124, 0, 0, 9, 125, 126, 127, 128, 129, 130, 131, 124, 132, 0, 133, 134, 135, 136, 137, 138, 139]), (4, [140, 141, 142, 143, 0, 0, 144, 145, 146, 147, 148, 149, 150, 142, 142, 151, 0, 152, 153, 154, 155, 156, 157]), (5, [158, 159, 160, 160, 161, 0, 0, 162, 163, 164, 165, 166, 167, 160, 160, 168, 11, 0, 169, 170, 171, 172, 173]), (4, [140, 174, 142, 143, 0, 0, 175, 176, 177, 147, 178, 149, 150, 142, 142, 151, 0, 179, 180, 181, 182, 183, 157]), (5, [184, 159, 185, 185, 186, 0, 0, 187, 163, 188, 165, 189, 190, 185, 185, 191, 192, 0, 169, 193, 194, 172, 195]), (20, [196, 197, 198, 199, 200, 199, 201, 201, 0, 0, 202, 203, 204, 199, 205, 206, 201, 199, 201, 201, 0, 207, 208]), (4, [209, 210, 211, 212, 0, 0, 213, 214, 215, 216, 217, 218, 219, 211, 211, 220, 0, 15, 221, 222, 223, 224, 225]), (3, [226, 227, 228, 0, 0, 0, 229, 230, 231, 232, 233, 234, 235, 93, 228, 236, 16, 47, 237, 238, 239, 240, 241]), (21, [242, 17, 243, 244, 245, 246, 247, 18, 247, 0, 0, 248, 249, 22, 250, 251, 247, 46, 247, 252, 253, 0, 254]), (10, [0, 0, 255, 256, 257, 258, 259, 260, 259, 260, 0, 261, 262, 260, 263, 264, 259, 260, 259, 265, 266, 259, 267]), (5, [268, 269, 270, 270, 271, 0, 0, 19, 272, 273, 274, 275, 276, 270, 270, 277, 278, 0, 279, 280, 281, 282, 283]), (15, [284, 285, 286, 0, 0, 287, 288, 289, 290, 291, 292, 293, 294, 286, 295, 0, 287, 20, 296, 297, 298, 289, 299]), (18, [300, 301, 302, 302, 302, 303, 304, 0, 0, 305, 306, 307, 308, 302, 302, 309, 304, 310, 0, 311, 312, 21, 313]), (8, [314, 315, 316, 317, 318, 319, 320, 319, 0, 0, 321, 322, 323, 324, 325, 326, 320, 327, 320, 328, 329, 0, 330]), (18, [331, 332, 333, 334, 335, 303, 336, 0, 0, 337, 338, 339, 340, 23, 341, 342, 336, 44, 0, 343, 344, 45, 345]), (16, [346, 346, 346, 347, 348, 0, 0, 346, 346, 346, 346, 346, 346, 24, 349, 350, 0, 351, 43, 346, 346, 346, 346]), (15, [352, 353, 354, 0, 0, 25, 355, 289, 356, 357, 358, 359, 360, 354, 361, 0, 27, 28, 362, 363, 364, 365, 366]), (5, [367, 368, 369, 370, 26, 0, 0, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 0, 381, 382, 383, 384, 385]), (1, [386, 0, 0, 387, 119, 388, 386, 386, 386, 386, 386, 386, 386, 0, 120, 389, 386, 161, 386, 386, 386, 386, 386]), (5, [367, 390, 369, 370, 391, 0, 0, 371, 392, 373, 393, 394, 395, 377, 378, 379, 380, 0, 396, 397, 398, 399, 385]), (6, [400, 401, 402, 403, 404, 405, 0, 0, 29, 406, 407, 408, 409, 35, 410, 411, 412, 41, 0, 413, 414, 42, 415]), (1, [30, 0, 0, 416, 119, 388, 417, 31, 417, 32, 417, 418, 419, 0, 120, 121, 417, 33, 417, 420, 421, 417, 34]), (5, [422, 422, 423, 423, 386, 0, 0, 424, 425, 426, 427, 428, 429, 423, 423, 430, 380, 0, 431, 432, 433, 434, 435]), (5, [436, 424, 423, 423, 386, 0, 0, 424, 425, 437, 424, 428, 429, 423, 423, 430, 380, 0, 431, 432, 433, 434, 438])]
private def br_1 : List (Nat × List Nat) := [(5, [436, 426, 423, 423, 386, 0, 0, 424, 425, 426, 426, 428, 429, 423, 423, 430, 380, 0, 431, 432, 433, 434, 438]), (5, [158, 439, 440, 440, 161, 0, 0, 441, 442, 443, 444, 166, 167, 440, 440, 168, 380, 0, 445, 446, 447, 448, 449]), (5, [436, 435, 423, 423, 386, 0, 0, 424, 425, 426, 435, 428, 429, 423, 423, 430, 380, 0, 431, 432, 433, 434, 435]), (1, [36, 0, 0, 416, 119, 388, 417, 37, 417, 38, 417, 418, 419, 0, 120, 121, 417, 39, 417, 420, 421, 417, 40]), (5, [450, 450, 423, 423, 386, 0, 0, 451, 425, 452, 453, 428, 429, 423, 423, 430, 454, 0, 431, 432, 433, 434, 455]), (5, [436, 451, 423, 423, 386, 0, 0, 451, 425, 437, 451, 428, 429, 423, 423, 430, 454, 0, 431, 432, 433, 434, 438]), (5, [436, 452, 423, 423, 386, 0, 0, 451, 425, 452, 452, 428, 429, 423, 423, 430, 454, 0, 431, 432, 433, 434, 438]), (5, [158, 439, 440, 440, 161, 0, 0, 441, 442, 443, 444, 166, 167, 440, 440, 168, 454, 0, 445, 446, 447, 448, 449]), (5, [436, 455, 423, 423, 386, 0, 0, 451, 425, 452, 455, 428, 429, 423, 423, 430, 454, 0, 431, 432, 433, 434, 455]), (5, [456, 457, 458, 458, 459, 0, 0, 460, 461, 462, 463, 464, 465, 458, 458, 466, 454, 0, 467, 468, 469, 470, 471]), (8, [472, 473, 474, 475, 476, 477, 478, 479, 0, 0, 480, 481, 482, 479, 483, 484, 478, 479, 478, 485, 486, 0, 487]), (6, [400, 488, 402, 403, 404, 405, 0, 0, 489, 406, 490, 491, 492, 493, 410, 411, 412, 494, 0, 495, 496, 497, 415]), (5, [498, 499, 500, 500, 501, 0, 0, 310, 502, 503, 504, 505, 506, 500, 500, 507, 380, 0, 508, 509, 510, 511, 512]), (8, [472, 513, 474, 475, 476, 477, 478, 514, 0, 0, 515, 516, 517, 514, 483, 484, 478, 514, 478, 485, 486, 0, 487]), (5, [518, 519, 520, 520, 521, 0, 0, 522, 272, 523, 524, 525, 526, 520, 520, 527, 278, 0, 279, 528, 529, 282, 530]), (5, [531, 532, 533, 534, 186, 0, 0, 535, 272, 536, 537, 538, 539, 377, 540, 541, 542, 0, 279, 543, 544, 282, 545]), (9, [546, 547, 548, 549, 550, 549, 551, 551, 551, 0, 0, 552, 553, 549, 554, 555, 551, 549, 551, 551, 551, 551, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(139306, 8249301), (139304, 8249303), (2237738, 6150869), (140330, 8248277), (141354, 8247253), (143402, 8245205), (155688, 8232919), (172072, 8216535), (2499882, 5888725), (2762026, 5626581), (3286314, 5102293), (2237482, 6151125), (4858538, 2481493), (141355, 8242132), (4858536, 2481495), (157741, 8192976), (157757, 8192960), (143403, 8244180), (141355, 8246228), (174125, 8209360), (157741, 8225744), (155708, 8200129), (4862633, 2475350), (155692, 8200145), (172076, 8216529), (155692, 8232913), (4881065, 2458966), (4897449, 2442582), (4874926, 2432337), (4874924, 2432337), (155708, 8192960), (4876972, 2430289)]
private def lf_1 : List (Nat × Nat) := [(4862634, 2477397), (4907692, 2432337), (26637, 8324080), (24590, 8331249), (24588, 8331249), (550862, 196656), (550798, 196656), (26382, 196656), (26126, 196656), (25614, 8330225), (26636, 8329201), (28684, 8324080), (8200, 8380407), (57356, 8331249), (812942, 196656), (550670, 196656), (1074958, 196656), (2123278, 196656), (4220941, 196656), (10243, 8324080), (8194, 8380413), (139312, 8249295), (534466, 196656), (534402, 196656), (9986, 196656), (9730, 196656), (9218, 8379389), (10242, 8378365), (12290, 8376317), (155696, 8232911), (172080, 8216527), (796546, 196656)]
private def lf_2 : List (Nat × Nat) := [(534274, 196656), (1058562, 196656), (2106882, 196656), (4204547, 196656), (155708, 8200131), (155700, 8200139), (4876973, 2426194), (4893357, 2442578), (4876973, 2458962), (59397, 8325106), (57350, 8331249), (40964, 8331251), (583622, 196656), (583558, 196656), (59142, 196656), (58886, 196656), (58374, 8330225), (59396, 8329203), (61444, 8327155), (57348, 8331251), (139320, 8249287), (4909701, 2426210), (845702, 196656), (583430, 196656), (1107718, 196656), (2156038, 196656), (4253701, 4130802), (26653, 8325090), (8218, 8380389), (24596, 8331235), (24604, 8331235), (2368858, 6019749)]
private def lf_3 : List (Nat × Nat) := [(4743836, 2563427), (2106650, 6281957), (4219420, 4136419), (9242, 8379365), (26652, 8329187), (28700, 8327139), (57372, 8331235), (155676, 8200163), (2368794, 6019813), (4743708, 3612131), (5267996, 3087843), (2106394, 6282213), (4218908, 4136931), (26685, 8325058), (24622, 8200145), (24620, 8331219), (24636, 8331203), (4743868, 2563395), (2123054, 6101713), (4219452, 4136387), (25646, 8199121), (26684, 8329155), (28732, 8327107), (57404, 8331203), (2385198, 5839569), (4743740, 3612099), (5268028, 3087811), (2122798, 6101969), (4218940, 4136899), (24606, 65568), (4744156, 65568), (4744092, 65568)]
private def lf_4 : List (Nat × Nat) := [(4219676, 65568), (25630, 65568), (155676, 65568), (5006236, 65568), (4743964, 65568), (5268252, 65568), (6316572, 65568), (26669, 8192976), (24620, 8200145), (681934, 65584), (2516302, 5839537), (2778574, 4266545), (26668, 8198097), (28716, 8192976), (57388, 8200145), (681934, 65568), (2647342, 5577425), (3171630, 5053137), (681934, 4266033), (140842, 1956053), (1712298, 6676309), (140842, 1949908), (1188008, 6676311), (157230, 1900752), (157246, 1900736), (1713322, 6675285), (1714346, 6674261), (1716394, 6672213), (173614, 1917136), (157230, 1933520), (3810474, 4578133), (140842, 6150357)]
private def lf_5 : List (Nat × Nat) := [(26653, 196640), (24606, 196640), (24596, 196640), (24604, 196640), (550878, 196640), (550814, 196640), (26398, 196640), (26142, 196640), (25630, 196640), (26652, 196640), (28700, 196640), (57372, 196640), (812958, 196640), (550686, 196640), (1074974, 196640), (2123294, 196640), (4220957, 196640), (26637, 196640), (24590, 196640), (24588, 196640), (550862, 196640), (550798, 196640), (26382, 196640), (26126, 196640), (25614, 196640), (26636, 196640), (28684, 196640), (57356, 196640), (812942, 196640), (550670, 196640), (1074958, 196640), (2123278, 196640)]
private def lf_6 : List (Nat × Nat) := [(4220941, 196640), (665258, 2480469), (665258, 2474324), (681654, 2425160), (681646, 2425168), (681630, 2425184), (681662, 2425152), (665258, 2480468), (665258, 2478420), (698030, 2441552), (681646, 2457936), (1205950, 2949440), (681662, 3473728), (665258, 6674773), (4860587, 2475348), (4876981, 2426184), (4876973, 2426192), (4876957, 2426208), (4876989, 2426176), (665256, 2474326), (4862635, 2477396), (4860587, 2479444), (4893357, 2442576), (4876973, 2458960), (5401277, 2950464), (4876989, 3474752), (4859560, 2474326), (26685, 3998144), (24638, 3998144), (24620, 3998144), (24636, 3998144), (2106666, 6281941)]
private def lf_7 : List (Nat × Nat) := [(26174, 3998144), (25662, 3998144), (26684, 3998144), (28732, 3998144), (57404, 3998144), (2777564, 65568), (2368810, 6019797), (550462, 3473856), (1074750, 2949568), (2106410, 6282197), (4220989, 3998144), (59397, 4129248), (57350, 4129248), (40964, 4129248), (2499930, 5888677), (2679236, 196640), (2679172, 196640), (59142, 196640), (58886, 4129248), (58374, 4129248), (59396, 4129248), (61444, 4129248), (57348, 4129248), (2941316, 196640), (583430, 196640), (1107718, 196640), (4253701, 4129248), (419933, 3735968), (417886, 3735968), (417884, 3735968), (2777500, 327776), (2646460, 327744)]
private def lf_8 : List (Nat × Nat) := [(419422, 3735968), (418910, 3735968), (419932, 3735968), (421980, 3735968), (2646460, 491584), (2646460, 458816), (943710, 3211680), (1467998, 2687392), (4614237, 3735968), (534202, 514373), (532922, 6807109), (534202, 508228), (550582, 328008), (550574, 459088), (2516574, 1638816), (550590, 328000), (533946, 6806085), (534970, 6805061), (537018, 6803013), (532920, 6807111), (566958, 475472), (550590, 491840), (550590, 459072), (1074878, 852288), (550590, 1376576), (534202, 4708677), (2761128, 383063), (2761128, 376918), (2761128, 376916), (2777524, 327752), (2777516, 327760), (2777532, 327744)]
private def lf_9 : List (Nat × Nat) := [(2761128, 4578903), (2761128, 384087), (2761128, 383062), (2761128, 381014), (2793900, 344144), (2777516, 360528), (3285416, 5103191), (2761128, 5627479), (2761128, 4578391), (270440, 8118167), (286836, 65544), (286828, 196624), (303212, 213008), (286828, 229392), (286844, 196608), (59397, 196640), (57350, 196640), (40964, 196640), (319556, 196640), (2154756, 196640), (58886, 196640), (58374, 196640), (59396, 196640), (61444, 196640), (57348, 196640), (319492, 196640), (2679044, 196640), (3203332, 196640), (2154500, 196640), (4253701, 196640), (401496, 120871), (401496, 114726)]
private def lf_10 : List (Nat × Nat) := [(401496, 114724), (417876, 65576), (401496, 7987111), (401496, 6414119), (401496, 4316711), (401496, 121895), (401496, 120870), (401496, 118822), (8232, 8380375), (434260, 81960), (417884, 98336), (417884, 65568), (270376, 8118231), (401496, 7986983), (401496, 7462695), (401496, 6413863), (401496, 4316199), (24636, 8200131), (24628, 8200139), (4876957, 2426210), (4876957, 2458978), (8250, 8249285), (8248, 8249287), (2105656, 6151879), (9274, 8248261), (10298, 8247237), (12346, 8245189), (270392, 7987143), (2629944, 5627591), (3154232, 5103303), (2105400, 6152135), (2761128, 120919)]
private def lf_11 : List (Nat × Nat) := [(2761128, 114774), (2761128, 114772), (2777524, 65608), (2777516, 65616), (2777500, 65632), (2761128, 4316759), (2761128, 121943), (2761128, 120918), (2761128, 118870), (2793900, 82000), (2777516, 98384), (2777532, 65600), (3285416, 4841047), (2761128, 5365335), (2761128, 4316247), (4876981, 2426186), (4876989, 2426178), (4879037, 2428226), (4876989, 2430274), (5401277, 2950466), (4876989, 3474754), (417884, 71715), (24620, 8200131), (417884, 7937955), (2122044, 6102723), (417884, 4267555), (417884, 72739), (26684, 8198083), (28732, 8196035), (57404, 8200131), (286780, 7937987), (2646332, 5578435)]
private def lf_12 : List (Nat × Nat) := [(3170620, 5054147), (2121788, 6102979), (417884, 4267043), (26685, 8193986), (4221501, 3999170), (4220989, 3999682), (8250, 8380357), (24620, 8331203), (4745917, 2557250), (2122044, 6233795), (4221501, 4130242), (9274, 8379333), (286780, 8069059), (2646332, 5709507), (3170620, 5185219), (2121788, 6234051), (4220989, 4130754), (155740, 71715), (155740, 7937955), (155740, 4267555), (155740, 72739), (155740, 65568), (155740, 4267043), (26685, 196672), (24638, 196672), (24620, 196672), (24636, 196672), (2646460, 196672), (2122044, 196672), (26174, 196672), (25662, 196672), (26684, 196672)]
private def lf_13 : List (Nat × Nat) := [(28732, 196672), (57404, 196672), (286780, 196672), (2646332, 196672), (3170620, 196672), (2121788, 196672), (4220989, 196672), (665258, 383317), (663978, 6413909), (665258, 377172), (681654, 328008), (681646, 328016), (681630, 328032), (681662, 328000), (663976, 6413911), (665002, 6412885), (666026, 6411861), (668074, 6409813), (698030, 344400), (681646, 360784), (1205950, 852288), (681662, 1376576), (665258, 4577621), (8298, 8380309), (2105704, 6282903), (9322, 8379285), (10346, 8378261), (12394, 8376213), (8296, 8380311), (139368, 8249239), (2629992, 5758615), (3154280, 5234327)]
private def lf_14 : List (Nat × Nat) := [(2105448, 6283159), (26685, 458816), (24638, 458816), (24620, 458816), (24636, 458816), (2122044, 458816), (26174, 458816), (25662, 458816), (26684, 458816), (28732, 458816), (57404, 458816), (2367784, 6020823), (2646332, 458816), (3170620, 458816), (2121788, 458816), (4220989, 458816), (663978, 6676053), (663976, 6676055), (665002, 6675029), (666026, 6674005), (668074, 6671957), (26685, 4129216), (24638, 4129216), (24620, 4129216), (24636, 4129216), (550590, 2556224), (26174, 4129216), (25662, 4129216), (26684, 4129216), (28732, 4129216), (57404, 4129216), (550462, 3604928)]
private def lf_15 : List (Nat × Nat) := [(1074750, 3080640), (4220989, 4129216), (665546, 120885), (8234, 8380373), (665546, 114740), (681942, 65576), (2499914, 5888693), (2762186, 4315701), (9258, 8379349), (10282, 8378325), (12330, 8376277), (698318, 81968), (681934, 98352), (681950, 65568), (2630954, 5757653), (3155242, 5233365), (665546, 4315189), (4334634, 4053973), (664234, 2481493), (4335659, 4047828), (664232, 2481495), (4352045, 3998672), (4352061, 3998656), (666282, 2479445), (668330, 2477397), (4368429, 4015056), (4352045, 4031440)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 49 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (23, [])
      decide (v < 23 ∧ (g v).length < 3) && (List.range 23).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 49
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 23) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 23, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 23, w ≠ v → w ∉ g v →
      (∀ u < 23, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 23, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (23, []) = entry at hc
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
private theorem cert_0 : check 2 1 (extend g_0 17 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 17 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 17 4

private def g_s2 : Graph := extend g_s1 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 5 (extend g_s2 22 4) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 22 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4874926) (b := 2432337) sub' (by decide)
  · exact good_sound (a := 4874924) (b := 2432337) sub' (by decide)
  · exact good_sound (a := 4874924) (b := 2432337) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_2
  · exact good_sound (a := 4874924) (b := 2432337) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8192960) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8192960) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8192960) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8192960) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4876972) (b := 2430289) sub' (by decide)
  · exact good_sound (a := 4862634) (b := 2477397) sub' (by decide)
  · exact good_sound (a := 4874924) (b := 2432337) sub' (by decide)
  · exact good_sound (a := 4874924) (b := 2432337) sub' (by decide)
  · exact good_sound (a := 4907692) (b := 2432337) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8192960) sub' (by decide)
  · exact good_sound (a := 4874924) (b := 2432337) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8192960) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8192960) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8192960) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8192960) sub' (by decide)
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4862633) (b := 2475350) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 4862633) (b := 2475350) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4862633) (b := 2475350) sub' (by decide)
  · exact good_sound (a := 4881065) (b := 2458966) sub' (by decide)
  · exact good_sound (a := 4897449) (b := 2442582) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact good_sound (a := 4862633) (b := 2475350) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)
  · exact good_sound (a := 155708) (b := 8200129) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 13 (extend g_0 17 9) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 17 16

private def g_s4 : Graph := extend g_s3 4 17

private def g_s5 : Graph := extend g_s4 3 16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 17 (extend g_s5 21 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 18 (extend g_s5 21 7) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 21 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 23 (extend g_s6 18 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 44 (extend g_s6 18 17) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 45 (extend g_s6 18 21) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 18 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2761128) (b := 383063) sub' (by decide)
  · exact good_sound (a := 2761128) (b := 376918) sub' (by decide)
  · exact good_sound (a := 2761128) (b := 376916) sub' (by decide)
  · exact good_sound (a := 2777524) (b := 327752) sub' (by decide)
  · exact good_sound (a := 2777516) (b := 327760) sub' (by decide)
  · exact good_sound (a := 2777500) (b := 327776) sub' (by decide)
  · exact good_sound (a := 2777532) (b := 327744) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2761128) (b := 4578903) sub' (by decide)
  · exact good_sound (a := 2761128) (b := 384087) sub' (by decide)
  · exact good_sound (a := 2761128) (b := 383062) sub' (by decide)
  · exact good_sound (a := 2761128) (b := 381014) sub' (by decide)
  · exact sound deg 6 23 _ sub' cert_6
  · exact good_sound (a := 2793900) (b := 344144) sub' (by decide)
  · exact good_sound (a := 2777516) (b := 360528) sub' (by decide)
  · exact good_sound (a := 2777532) (b := 327744) sub' (by decide)
  · exact sound deg 2 44 _ sub' cert_7
  · exact absurd rfl hne
  · exact good_sound (a := 3285416) (b := 5103191) sub' (by decide)
  · exact good_sound (a := 2761128) (b := 5627479) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_8
  · exact good_sound (a := 2761128) (b := 4578391) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 46 (extend g_s5 21 17) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 21 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 665258) (b := 2480469) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_4
  · exact good_sound (a := 665258) (b := 2474324) sub' (by decide)
  · exact good_sound (a := 681654) (b := 2425160) sub' (by decide)
  · exact good_sound (a := 681646) (b := 2425168) sub' (by decide)
  · exact good_sound (a := 681630) (b := 2425184) sub' (by decide)
  · exact good_sound (a := 681662) (b := 2425152) sub' (by decide)
  · exact sound deg 5 18 _ sub' cert_5
  · exact good_sound (a := 681662) (b := 2425152) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 665258) (b := 2480468) sub' (by decide)
  · exact good_sound (a := 665258) (b := 2478420) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 698030) (b := 2441552) sub' (by decide)
  · exact good_sound (a := 681646) (b := 2457936) sub' (by decide)
  · exact good_sound (a := 681662) (b := 2425152) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_9
  · exact good_sound (a := 681662) (b := 2425152) sub' (by decide)
  · exact good_sound (a := 1205950) (b := 2949440) sub' (by decide)
  · exact good_sound (a := 681662) (b := 3473728) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 665258) (b := 6674773) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 47 (extend g_s4 3 17) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26637) (b := 196640) sub' (by decide)
  · exact good_sound (a := 24590) (b := 196640) sub' (by decide)
  · exact good_sound (a := 24588) (b := 196640) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 550862) (b := 196640) sub' (by decide)
  · exact good_sound (a := 550798) (b := 196640) sub' (by decide)
  · exact good_sound (a := 26382) (b := 196640) sub' (by decide)
  · exact good_sound (a := 26126) (b := 196640) sub' (by decide)
  · exact good_sound (a := 25614) (b := 196640) sub' (by decide)
  · exact good_sound (a := 26636) (b := 196640) sub' (by decide)
  · exact good_sound (a := 28684) (b := 196640) sub' (by decide)
  · exact good_sound (a := 8200) (b := 8380407) sub' (by decide)
  · exact good_sound (a := 24588) (b := 196640) sub' (by decide)
  · exact good_sound (a := 57356) (b := 196640) sub' (by decide)
  · exact node_5 deg sub'
  · exact sound deg 2 47 _ sub' cert_10
  · exact good_sound (a := 812942) (b := 196640) sub' (by decide)
  · exact good_sound (a := 550670) (b := 196640) sub' (by decide)
  · exact good_sound (a := 1074958) (b := 196640) sub' (by decide)
  · exact good_sound (a := 2123278) (b := 196640) sub' (by decide)
  · exact good_sound (a := 4220941) (b := 196640) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 26653) (b := 196640) sub' (by decide)
  · exact good_sound (a := 24606) (b := 196640) sub' (by decide)
  · exact good_sound (a := 24596) (b := 196640) sub' (by decide)
  · exact good_sound (a := 24604) (b := 196640) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 550878) (b := 196640) sub' (by decide)
  · exact good_sound (a := 550814) (b := 196640) sub' (by decide)
  · exact good_sound (a := 26398) (b := 196640) sub' (by decide)
  · exact good_sound (a := 26142) (b := 196640) sub' (by decide)
  · exact good_sound (a := 25630) (b := 196640) sub' (by decide)
  · exact good_sound (a := 26652) (b := 196640) sub' (by decide)
  · exact good_sound (a := 28700) (b := 196640) sub' (by decide)
  · exact good_sound (a := 24596) (b := 196640) sub' (by decide)
  · exact good_sound (a := 24596) (b := 196640) sub' (by decide)
  · exact good_sound (a := 57372) (b := 196640) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 812958) (b := 196640) sub' (by decide)
  · exact good_sound (a := 550686) (b := 196640) sub' (by decide)
  · exact good_sound (a := 1074974) (b := 196640) sub' (by decide)
  · exact good_sound (a := 2123294) (b := 196640) sub' (by decide)
  · exact good_sound (a := 4220957) (b := 196640) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 48 (extend g_0 17 22) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 23, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 139306) (b := 8249301) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 139304) (b := 8249303) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 139304) (b := 8249303) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2237738) (b := 6150869) sub' (by decide)
  · exact sound deg 2 13 _ sub' cert_3
  · exact good_sound (a := 140330) (b := 8248277) sub' (by decide)
  · exact good_sound (a := 141354) (b := 8247253) sub' (by decide)
  · exact good_sound (a := 143402) (b := 8245205) sub' (by decide)
  · exact good_sound (a := 139304) (b := 8249303) sub' (by decide)
  · exact good_sound (a := 155688) (b := 8232919) sub' (by decide)
  · exact good_sound (a := 172072) (b := 8216535) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 2499882) (b := 5888725) sub' (by decide)
  · exact good_sound (a := 2762026) (b := 5626581) sub' (by decide)
  · exact good_sound (a := 3286314) (b := 5102293) sub' (by decide)
  · exact good_sound (a := 2237482) (b := 6151125) sub' (by decide)
  · exact sound deg 2 48 _ sub' cert_11

private theorem root {m : Graph}
    (deg : ∀ v < 23, (∀ w ∈ m v, w < 23 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 23, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30481

theorem PEqualNP.Outside.L_lib_30481 : let N : List (List ℕ) := [[11, 12], [2, 13], [14, 15], [4, 5], [5, 16], [6, 17], [7, 18], [19, 20], [9, 21], [10, 22], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4, 15], [3, 4], [5, 6], [6, 7], [7, 8], [8, 9, 20], [8, 9], [9, 10], [0, 10]]
∀ M : List (List ℕ), M.length = 23 →
  (∀ v : ℕ, v < 23 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 23 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 13 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30481.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
