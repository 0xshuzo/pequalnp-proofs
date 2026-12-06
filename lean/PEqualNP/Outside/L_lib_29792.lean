import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29792

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [4, 5], [6, 13], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 6 && b.testBit 10 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [117, 1, 118, 0, 0, 119, 28, 120, 121, 113, 0, 122, 123, 124]), (8, [125, 0, 0, 126, 127, 128, 125, 125, 0, 129, 2, 130, 131, 132]), (7, [133, 0, 3, 134, 135, 136, 133, 0, 0, 137, 22, 138, 139, 140]), (0, [0, 0, 4, 141, 142, 143, 144, 0, 10, 145, 16, 146, 147, 148]), (4, [149, 5, 150, 6, 0, 0, 0, 151, 152, 7, 153, 8, 154, 155]), (2, [156, 157, 0, 0, 158, 159, 156, 160, 161, 162, 0, 163, 164, 165]), (2, [156, 166, 0, 0, 158, 167, 156, 168, 169, 170, 0, 171, 172, 173]), (1, [174, 0, 0, 175, 176, 177, 178, 179, 180, 0, 181, 182, 183, 184]), (2, [156, 166, 0, 0, 158, 167, 156, 168, 169, 170, 0, 9, 172, 173]), (3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 190, 0, 191, 192]), (4, [149, 11, 150, 12, 0, 0, 0, 151, 152, 13, 153, 14, 154, 155]), (2, [160, 157, 0, 0, 158, 193, 160, 160, 194, 162, 0, 195, 196, 197]), (2, [166, 166, 0, 0, 158, 167, 166, 168, 169, 170, 0, 171, 172, 173]), (1, [174, 0, 0, 175, 176, 177, 178, 179, 180, 0, 198, 182, 183, 184]), (2, [166, 166, 0, 0, 158, 167, 166, 168, 169, 170, 0, 15, 172, 173]), (3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 190, 0, 191, 192]), (4, [149, 17, 150, 18, 0, 0, 0, 151, 152, 19, 153, 20, 154, 155]), (2, [160, 157, 0, 0, 158, 193, 160, 160, 194, 162, 0, 195, 196, 197]), (2, [166, 166, 0, 0, 158, 167, 166, 168, 169, 170, 0, 171, 172, 173]), (1, [174, 0, 0, 175, 176, 177, 178, 179, 180, 0, 198, 182, 183, 184]), (2, [166, 166, 0, 0, 158, 167, 166, 168, 169, 170, 0, 21, 172, 173]), (3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 190, 0, 191, 192]), (4, [149, 23, 150, 24, 0, 0, 0, 151, 152, 25, 153, 26, 154, 155]), (2, [194, 157, 0, 0, 158, 199, 194, 194, 194, 162, 0, 200, 201, 202]), (2, [166, 166, 0, 0, 158, 167, 166, 168, 169, 170, 0, 171, 172, 173]), (1, [174, 0, 0, 175, 176, 177, 178, 179, 180, 0, 203, 182, 183, 184]), (2, [166, 166, 0, 0, 158, 167, 166, 168, 169, 170, 0, 27, 172, 173]), (3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 190, 0, 191, 192]), (11, [29, 204, 44, 204, 0, 0, 204, 51, 65, 204, 79, 0, 82, 98]), (4, [205, 30, 206, 33, 0, 0, 0, 207, 208, 35, 209, 42, 210, 211]), (8, [212, 0, 0, 213, 31, 214, 212, 212, 0, 215, 32, 216, 217, 218]), (13, [0, 219, 220, 221, 222, 222, 0, 223, 224, 225, 222, 221, 222, 0])]
private def br_1 : List (Nat × List Nat) := [(2, [194, 157, 0, 0, 158, 199, 194, 194, 194, 162, 0, 226, 201, 202]), (2, [166, 166, 0, 0, 34, 167, 166, 168, 169, 170, 0, 227, 172, 173]), (13, [0, 228, 220, 229, 222, 229, 0, 230, 231, 232, 229, 229, 229, 0]), (1, [174, 0, 0, 233, 176, 177, 178, 179, 180, 0, 36, 234, 183, 184]), (2, [235, 235, 0, 0, 37, 236, 235, 237, 238, 38, 0, 239, 240, 241]), (13, [0, 228, 220, 229, 222, 229, 0, 230, 231, 232, 229, 229, 229, 0]), (6, [0, 0, 242, 243, 244, 245, 0, 246, 247, 242, 39, 248, 249, 250]), (8, [251, 0, 0, 252, 162, 253, 251, 251, 0, 40, 162, 254, 255, 256]), (9, [257, 258, 0, 0, 259, 260, 261, 262, 263, 0, 259, 41, 264, 265]), (3, [266, 266, 266, 0, 0, 267, 266, 268, 269, 270, 271, 0, 272, 273]), (3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 43, 0, 191, 192]), (2, [166, 166, 0, 0, 274, 167, 166, 168, 169, 170, 0, 275, 172, 173]), (9, [276, 276, 0, 0, 277, 278, 276, 279, 280, 0, 45, 50, 281, 282]), (4, [205, 258, 150, 46, 0, 0, 0, 283, 284, 259, 209, 48, 210, 211]), (2, [166, 166, 0, 0, 47, 167, 166, 168, 169, 170, 0, 227, 172, 173]), (8, [285, 0, 0, 158, 286, 287, 285, 285, 0, 288, 158, 289, 290, 291]), (3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 49, 0, 191, 192]), (2, [166, 166, 0, 0, 274, 167, 166, 168, 169, 170, 0, 275, 172, 173]), (3, [292, 270, 293, 0, 0, 294, 270, 295, 296, 270, 297, 0, 298, 299]), (0, [0, 0, 300, 52, 301, 302, 303, 0, 304, 61, 305, 63, 306, 307]), (9, [308, 308, 0, 0, 309, 310, 308, 311, 312, 0, 53, 313, 314, 315]), (1, [316, 0, 0, 54, 317, 318, 319, 320, 321, 0, 57, 322, 323, 324]), (4, [325, 326, 327, 55, 0, 0, 0, 328, 329, 330, 153, 56, 331, 332]), (2, [166, 166, 0, 0, 333, 167, 166, 168, 169, 170, 0, 171, 172, 173]), (2, [166, 166, 0, 0, 333, 167, 166, 168, 169, 170, 0, 334, 172, 173]), (6, [0, 0, 335, 335, 244, 336, 0, 335, 335, 337, 58, 335, 338, 339]), (4, [205, 326, 150, 59, 0, 0, 0, 283, 284, 330, 153, 60, 210, 211]), (2, [166, 166, 0, 0, 333, 167, 166, 168, 169, 170, 0, 171, 172, 173]), (2, [166, 166, 0, 0, 333, 167, 166, 168, 169, 170, 0, 334, 172, 173]), (1, [316, 0, 0, 340, 317, 318, 178, 341, 342, 0, 62, 343, 323, 324]), (2, [344, 345, 0, 0, 346, 347, 344, 348, 349, 344, 0, 350, 351, 352]), (4, [205, 353, 150, 354, 0, 0, 0, 283, 284, 355, 153, 64, 210, 211])]
private def br_2 : List (Nat × List Nat) := [(3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 356, 0, 191, 192]), (7, [357, 0, 358, 66, 359, 360, 357, 0, 0, 75, 361, 77, 362, 363]), (9, [364, 364, 0, 0, 365, 366, 364, 367, 368, 0, 67, 369, 370, 371]), (1, [372, 0, 0, 68, 373, 374, 319, 375, 376, 0, 71, 377, 378, 379]), (4, [325, 380, 327, 69, 0, 0, 0, 328, 329, 330, 153, 70, 331, 332]), (2, [166, 166, 0, 0, 381, 167, 166, 168, 169, 170, 0, 171, 172, 173]), (2, [166, 166, 0, 0, 381, 167, 166, 168, 169, 170, 0, 382, 172, 173]), (6, [0, 0, 383, 383, 244, 384, 0, 335, 383, 385, 72, 383, 386, 387]), (4, [205, 380, 150, 73, 0, 0, 0, 283, 284, 330, 153, 74, 210, 211]), (2, [166, 166, 0, 0, 381, 167, 166, 168, 169, 170, 0, 171, 172, 173]), (2, [166, 166, 0, 0, 381, 167, 166, 168, 169, 170, 0, 382, 172, 173]), (1, [372, 0, 0, 388, 373, 374, 178, 375, 389, 0, 76, 390, 378, 379]), (2, [391, 392, 0, 0, 393, 394, 391, 391, 395, 391, 0, 396, 397, 398]), (4, [205, 399, 150, 400, 0, 0, 0, 283, 284, 401, 153, 78, 210, 211]), (3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 402, 0, 191, 192]), (2, [403, 403, 0, 0, 404, 405, 403, 406, 407, 408, 0, 80, 409, 410]), (4, [205, 200, 150, 171, 0, 0, 0, 283, 284, 411, 153, 81, 210, 211]), (3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 190, 0, 191, 192]), (4, [205, 83, 150, 86, 0, 0, 0, 283, 284, 88, 153, 96, 210, 211]), (8, [212, 0, 0, 412, 84, 214, 212, 212, 0, 413, 85, 414, 217, 218]), (5, [415, 416, 417, 418, 419, 0, 0, 420, 421, 422, 419, 418, 0, 423]), (2, [194, 157, 0, 0, 158, 199, 194, 194, 194, 162, 0, 200, 201, 202]), (2, [166, 166, 0, 0, 87, 167, 166, 168, 169, 170, 0, 171, 172, 173]), (5, [424, 425, 417, 426, 419, 0, 0, 427, 428, 429, 426, 426, 0, 430]), (1, [174, 0, 0, 175, 176, 177, 178, 179, 180, 0, 89, 182, 183, 184]), (2, [235, 235, 0, 0, 90, 236, 235, 237, 238, 91, 0, 411, 240, 241]), (5, [424, 425, 417, 426, 419, 0, 0, 427, 428, 429, 426, 426, 0, 430]), (5, [424, 431, 417, 432, 432, 0, 0, 427, 428, 92, 432, 432, 0, 430]), (6, [0, 0, 242, 243, 244, 433, 0, 246, 247, 242, 93, 248, 434, 435]), (8, [436, 0, 0, 437, 422, 253, 436, 436, 0, 94, 162, 438, 439, 440]), (9, [257, 441, 0, 0, 330, 442, 261, 443, 444, 0, 330, 95, 264, 265]), (3, [445, 445, 445, 0, 0, 267, 445, 446, 447, 270, 271, 0, 448, 449])]
private def br_3 : List (Nat × List Nat) := [(3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 97, 0, 191, 192]), (2, [166, 166, 0, 0, 274, 167, 166, 168, 169, 170, 0, 190, 172, 173]), (4, [205, 99, 150, 102, 0, 0, 0, 283, 284, 104, 153, 111, 210, 211]), (8, [212, 0, 0, 412, 100, 214, 212, 212, 0, 413, 101, 414, 217, 218]), (12, [450, 451, 452, 453, 454, 454, 0, 455, 456, 457, 454, 453, 0, 0]), (2, [194, 157, 0, 0, 158, 199, 194, 194, 194, 162, 0, 200, 201, 202]), (2, [166, 166, 0, 0, 103, 167, 166, 168, 169, 170, 0, 171, 172, 173]), (12, [458, 459, 452, 460, 454, 460, 0, 461, 462, 463, 460, 460, 0, 0]), (1, [174, 0, 0, 175, 176, 177, 178, 179, 180, 0, 105, 182, 183, 184]), (2, [235, 235, 0, 0, 106, 236, 235, 237, 238, 107, 0, 411, 240, 241]), (12, [458, 459, 452, 460, 454, 460, 0, 461, 462, 463, 460, 460, 0, 0]), (6, [0, 0, 242, 243, 244, 464, 0, 246, 247, 242, 108, 248, 465, 466]), (8, [251, 0, 0, 437, 162, 253, 251, 251, 0, 109, 162, 438, 255, 256]), (9, [257, 441, 0, 0, 330, 467, 261, 443, 444, 0, 330, 110, 264, 265]), (3, [266, 266, 266, 0, 0, 267, 266, 268, 269, 270, 271, 0, 272, 273]), (3, [185, 185, 185, 0, 0, 186, 185, 187, 188, 189, 112, 0, 191, 192]), (2, [166, 166, 0, 0, 274, 167, 166, 168, 169, 170, 0, 190, 172, 173]), (1, [468, 0, 0, 469, 470, 471, 178, 472, 473, 0, 114, 474, 475, 476]), (8, [477, 0, 0, 478, 479, 480, 477, 477, 0, 115, 116, 481, 482, 483]), (9, [484, 485, 0, 0, 486, 487, 261, 488, 489, 0, 490, 491, 492, 493]), (9, [484, 485, 0, 0, 486, 487, 261, 488, 489, 0, 490, 491, 492, 493])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(602, 1413), (603, 1028), (602, 13733), (603, 1412), (603, 1284), (602, 15781), (602, 13701), (602, 9605), (449, 1542), (473, 1542), (465, 1542), (481, 1542), (985, 1030), (2513, 1542), (4545, 1542), (8641, 1542), (193, 1542), (217, 1542), (209, 1542), (225, 1542), (729, 1030), (2257, 1542), (4289, 1542), (8385, 1542), (89, 1542), (81, 1542), (97, 1542), (65, 1542), (601, 1030), (2129, 1542), (4161, 1542), (8257, 1542)]
private def lf_1 : List (Nat × Nat) := [(2158, 1425), (2667, 1044), (2159, 1424), (2159, 1296), (2159, 1040), (2158, 13713), (2158, 9617), (69, 3610), (70, 15801), (86, 15785), (101, 3610), (197, 3610), (325, 3610), (582, 15801), (2149, 1562), (4165, 3610), (8261, 3610), (71, 3096), (103, 3096), (199, 3096), (327, 3096), (583, 3096), (2151, 1048), (4167, 3096), (8263, 3096), (67, 3612), (2155, 1556), (82, 15789), (99, 3612), (66, 16317), (195, 3612), (323, 3612)]
private def lf_2 : List (Nat × Nat) := [(93, 1026), (2147, 1564), (4163, 3612), (8259, 3612), (79, 3088), (111, 3088), (207, 3088), (335, 3088), (591, 3088), (2135, 1032), (4175, 3088), (8271, 3088), (229, 3610), (453, 3610), (2277, 1562), (4293, 3610), (8389, 3610), (221, 1026), (485, 3610), (2533, 1562), (4549, 3610), (8645, 3610), (477, 1026), (2634, 13749), (2666, 1429), (2635, 1044), (2635, 1428), (2635, 1300), (2127, 1040), (2666, 13717), (2666, 9621), (449, 3614)]
private def lf_3 : List (Nat × Nat) := [(2505, 1558), (481, 3614), (3017, 1046), (2497, 1566), (4545, 3614), (8641, 3614), (465, 15918), (2635, 13364), (465, 15400), (2127, 13360), (2127, 13744), (2127, 13616), (465, 15916), (2501, 1562), (2119, 1048), (469, 15914), (87, 15400), (2635, 13748), (2635, 13620), (87, 15912), (2123, 1556), (2115, 1564), (71, 3608), (103, 3608), (199, 3608), (327, 3608), (2119, 1560), (4167, 3608), (8263, 3608), (580, 15803), (2152, 1556), (80, 16303)]
private def lf_4 : List (Nat × Nat) := [(96, 3999), (964, 15419), (836, 15547), (2144, 1564), (4160, 3999), (8256, 3999), (449, 3612), (2505, 1556), (481, 3612), (2497, 1564), (4545, 3612), (8641, 3612), (2158, 1937), (2509, 1554), (2127, 1552), (610, 3469), (578, 15805), (2127, 1936), (2127, 1808), (2158, 14225), (2158, 10129), (79, 3600), (111, 3600), (207, 3600), (335, 3600), (586, 13749), (583, 1032), (4175, 3600), (8271, 3600), (87, 1032), (2119, 1032), (579, 3084)]
private def lf_5 : List (Nat × Nat) := [(595, 3084), (611, 3084), (707, 3084), (835, 3084), (4675, 3084), (8771, 3084), (2667, 1428), (2667, 1300), (449, 3100), (465, 3084), (481, 3100), (86, 16297), (2529, 1048), (4545, 3100), (8641, 3100), (2642, 1421), (2643, 1036), (2642, 13741), (2643, 1420), (2643, 1292), (2643, 1032), (2642, 13709), (2642, 9613), (2762, 13365), (81, 3982), (97, 3982), (65, 3982), (2762, 13621), (2254, 13361), (4161, 3982), (8257, 3982), (579, 3468)]
private def lf_6 : List (Nat × Nat) := [(595, 3468), (611, 3468), (706, 15417), (834, 15417), (2754, 13369), (4675, 3468), (8771, 3468), (67, 3468), (83, 3468), (99, 3468), (66, 15805), (194, 15417), (322, 15417), (2242, 13369), (4163, 3468), (8259, 3468), (2154, 1429), (2153, 1558), (2155, 1044), (2155, 1428), (2155, 1300), (2159, 1552), (2154, 13717), (2154, 9621), (86, 15401), (2246, 13369), (2508, 13875), (96, 3982), (3020, 13363), (4160, 3982), (8256, 3982), (2250, 13877)]
private def lf_7 : List (Nat × Nat) := [(194, 15933), (322, 15933), (2242, 13885), (581, 3466), (70, 15929), (597, 3466), (613, 3466), (198, 15929), (837, 3210), (2246, 13881), (4677, 3466), (8773, 3466), (2145, 1566), (2145, 1048), (2145, 1564), (2129, 1032), (193, 3854), (2890, 13493), (209, 3854), (225, 3854), (2382, 13489), (4289, 3854), (8385, 3854), (579, 3340), (595, 3340), (611, 3340), (707, 3340), (834, 15545), (2882, 13497), (4675, 3340), (8771, 3340), (67, 3340)]
private def lf_8 : List (Nat × Nat) := [(83, 3340), (99, 3340), (195, 3340), (322, 15545), (2370, 13497), (4163, 3340), (8259, 3340), (2281, 1558), (86, 15529), (2374, 13497), (2380, 14003), (96, 3854), (2892, 13491), (4160, 3854), (8256, 3854), (2378, 14005), (322, 16061), (2370, 14013), (709, 3338), (70, 16057), (725, 3338), (741, 3338), (326, 16057), (2374, 14009), (4805, 3338), (8901, 3338), (2273, 1566), (2273, 1048), (2273, 1564), (2257, 1032), (71, 3080), (87, 3080)]
private def lf_9 : List (Nat × Nat) := [(103, 3080), (199, 3080), (327, 3080), (583, 3080), (4167, 3080), (8263, 3080), (2151, 1560), (2537, 1558), (3049, 1046), (2529, 1566), (6222, 1457), (465, 3630), (6731, 1076), (465, 3112), (6223, 1072), (6223, 1456), (6223, 1328), (465, 3628), (6222, 9649), (6730, 1461), (469, 3626), (87, 3112), (6731, 1460), (6731, 1332), (87, 3624), (6730, 9653), (965, 3130), (583, 3128), (96, 16287), (4160, 3644), (8256, 3644), (449, 3644)]
private def lf_10 : List (Nat × Nat) := [(2537, 1556), (2529, 1564), (4545, 3644), (8641, 3644), (2541, 1554), (6223, 1584), (2159, 1936), (2159, 1808), (79, 3632), (207, 3632), (335, 3632), (4175, 3632), (8271, 3632), (10318, 5553), (465, 7726), (10827, 5172), (465, 7208), (10319, 5168), (10319, 5552), (10319, 5424), (465, 7724), (10826, 5557), (469, 7722), (87, 7208), (10827, 5556), (10827, 5428), (87, 7720), (96, 12191), (4160, 12191), (8256, 3612), (610, 11661), (67, 1540)]
private def lf_11 : List (Nat × Nat) := [(91, 1540), (83, 1540), (99, 1540), (195, 1540), (323, 1540), (2131, 1540), (4163, 1540), (8259, 1540), (449, 1540), (473, 1540), (465, 1540), (481, 1540), (2513, 1540), (4545, 1540), (8641, 1540), (94, 1921), (477, 1538), (594, 15789), (94, 14241), (95, 1920), (95, 1792), (95, 1536), (94, 16289), (94, 14209), (94, 10113)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 117 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 117
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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

private def g_s2 : Graph := extend g_s1 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 3 (extend g_s2 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 22 (extend g_s2 7 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 193) (b := 1542) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 3 _ sub' cert_0
  · exact good_sound (a := 217) (b := 1542) sub' (by decide)
  · exact good_sound (a := 209) (b := 1542) sub' (by decide)
  · exact good_sound (a := 225) (b := 1542) sub' (by decide)
  · exact good_sound (a := 193) (b := 1542) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 729) (b := 1030) sub' (by decide)
  · exact sound deg 4 22 _ sub' cert_1
  · exact good_sound (a := 2257) (b := 1542) sub' (by decide)
  · exact good_sound (a := 4289) (b := 1542) sub' (by decide)
  · exact good_sound (a := 8385) (b := 1542) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 449) (b := 1542) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 473) (b := 1542) sub' (by decide)
  · exact good_sound (a := 465) (b := 1542) sub' (by decide)
  · exact good_sound (a := 481) (b := 1542) sub' (by decide)
  · exact good_sound (a := 449) (b := 1542) sub' (by decide)
  · exact good_sound (a := 449) (b := 1542) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 985) (b := 1030) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2513) (b := 1542) sub' (by decide)
  · exact good_sound (a := 4545) (b := 1542) sub' (by decide)
  · exact good_sound (a := 8641) (b := 1542) sub' (by decide)

private def g_s3 : Graph := extend g_0 10 6

private def g_s4 : Graph := extend g_s3 11 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 30 (extend g_s4 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 33 (extend g_s4 4 3) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 4 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 36 (extend g_s5 1 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67) (b := 3612) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2123) (b := 1556) sub' (by decide)
  · exact good_sound (a := 82) (b := 15789) sub' (by decide)
  · exact good_sound (a := 99) (b := 3612) sub' (by decide)
  · exact good_sound (a := 66) (b := 16317) sub' (by decide)
  · exact good_sound (a := 195) (b := 3612) sub' (by decide)
  · exact good_sound (a := 323) (b := 3612) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 36 _ sub' cert_4
  · exact good_sound (a := 2115) (b := 1564) sub' (by decide)
  · exact good_sound (a := 4163) (b := 3612) sub' (by decide)
  · exact good_sound (a := 8259) (b := 3612) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 42 (extend g_s4 4 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2666) (b := 1429) sub' (by decide)
  · exact sound deg 3 30 _ sub' cert_2
  · exact good_sound (a := 2635) (b := 1044) sub' (by decide)
  · exact sound deg 3 33 _ sub' cert_3
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2635) (b := 1428) sub' (by decide)
  · exact good_sound (a := 2635) (b := 1300) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 2127) (b := 1040) sub' (by decide)
  · exact sound deg 3 42 _ sub' cert_5
  · exact good_sound (a := 2666) (b := 13717) sub' (by decide)
  · exact good_sound (a := 2666) (b := 9621) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 44 (extend g_s3 11 2) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s3 11 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 52 (extend g_s6 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 61 (extend g_s6 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 63 (extend g_s6 0 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2762) (b := 13365) sub' (by decide)
  · exact sound deg 6 52 _ sub' cert_7
  · exact good_sound (a := 81) (b := 3982) sub' (by decide)
  · exact good_sound (a := 97) (b := 3982) sub' (by decide)
  · exact good_sound (a := 65) (b := 3982) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2762) (b := 13621) sub' (by decide)
  · exact sound deg 3 61 _ sub' cert_8
  · exact good_sound (a := 2254) (b := 13361) sub' (by decide)
  · exact sound deg 3 63 _ sub' cert_9
  · exact good_sound (a := 4161) (b := 3982) sub' (by decide)
  · exact good_sound (a := 8257) (b := 3982) sub' (by decide)

private def g_s7 : Graph := extend g_s3 11 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 66 (extend g_s7 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 75 (extend g_s7 7 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 77 (extend g_s7 7 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2890) (b := 13493) sub' (by decide)
  · exact sound deg 6 66 _ sub' cert_10
  · exact good_sound (a := 209) (b := 3854) sub' (by decide)
  · exact good_sound (a := 225) (b := 3854) sub' (by decide)
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 75 _ sub' cert_11
  · exact good_sound (a := 2382) (b := 13489) sub' (by decide)
  · exact sound deg 3 77 _ sub' cert_12
  · exact good_sound (a := 4289) (b := 3854) sub' (by decide)
  · exact good_sound (a := 8385) (b := 3854) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 79 (extend g_s3 11 10) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s3 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 83 (extend g_s8 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 86 (extend g_s8 4 3) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 4 9

private def g_s10 : Graph := extend g_s9 1 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 90 (extend g_s10 2 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 91 (extend g_s10 2 9) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 71) (b := 3608) sub' (by decide)
  · exact good_sound (a := 71) (b := 3608) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 90 _ sub' cert_16
  · exact good_sound (a := 103) (b := 3608) sub' (by decide)
  · exact good_sound (a := 71) (b := 3608) sub' (by decide)
  · exact good_sound (a := 199) (b := 3608) sub' (by decide)
  · exact good_sound (a := 327) (b := 3608) sub' (by decide)
  · exact sound deg 6 91 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact good_sound (a := 2151) (b := 1560) sub' (by decide)
  · exact good_sound (a := 4167) (b := 3608) sub' (by decide)
  · exact good_sound (a := 8263) (b := 3608) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67) (b := 3612) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2155) (b := 1556) sub' (by decide)
  · exact good_sound (a := 82) (b := 15789) sub' (by decide)
  · exact good_sound (a := 99) (b := 3612) sub' (by decide)
  · exact good_sound (a := 66) (b := 16317) sub' (by decide)
  · exact good_sound (a := 195) (b := 3612) sub' (by decide)
  · exact good_sound (a := 323) (b := 3612) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_10 deg sub'
  · exact good_sound (a := 2147) (b := 1564) sub' (by decide)
  · exact good_sound (a := 4163) (b := 3612) sub' (by decide)
  · exact good_sound (a := 8259) (b := 3612) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 96 (extend g_s8 4 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2666) (b := 1429) sub' (by decide)
  · exact sound deg 3 83 _ sub' cert_14
  · exact good_sound (a := 2667) (b := 1044) sub' (by decide)
  · exact sound deg 3 86 _ sub' cert_15
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2667) (b := 1428) sub' (by decide)
  · exact good_sound (a := 2667) (b := 1300) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 2159) (b := 1040) sub' (by decide)
  · exact sound deg 3 96 _ sub' cert_18
  · exact good_sound (a := 2666) (b := 13717) sub' (by decide)
  · exact good_sound (a := 2666) (b := 9621) sub' (by decide)

private def g_s11 : Graph := extend g_s3 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 99 (extend g_s11 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 102 (extend g_s11 4 3) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 4 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 105 (extend g_s12 1 10) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 67) (b := 3612) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2155) (b := 1556) sub' (by decide)
  · exact good_sound (a := 82) (b := 15789) sub' (by decide)
  · exact good_sound (a := 99) (b := 3612) sub' (by decide)
  · exact good_sound (a := 66) (b := 16317) sub' (by decide)
  · exact good_sound (a := 195) (b := 3612) sub' (by decide)
  · exact good_sound (a := 323) (b := 3612) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 105 _ sub' cert_21
  · exact good_sound (a := 2147) (b := 1564) sub' (by decide)
  · exact good_sound (a := 4163) (b := 3612) sub' (by decide)
  · exact good_sound (a := 8259) (b := 3612) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 111 (extend g_s11 4 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2666) (b := 1429) sub' (by decide)
  · exact sound deg 3 99 _ sub' cert_19
  · exact good_sound (a := 2667) (b := 1044) sub' (by decide)
  · exact sound deg 3 102 _ sub' cert_20
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2667) (b := 1428) sub' (by decide)
  · exact good_sound (a := 2667) (b := 1300) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 2159) (b := 1040) sub' (by decide)
  · exact sound deg 3 111 _ sub' cert_22
  · exact good_sound (a := 2666) (b := 13717) sub' (by decide)
  · exact good_sound (a := 2666) (b := 9621) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_4 deg sub'
  · exact good_sound (a := 2634) (b := 13749) sub' (by decide)
  · exact sound deg 5 44 _ sub' cert_6
  · exact good_sound (a := 2634) (b := 13749) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2634) (b := 13749) sub' (by decide)
  · exact node_6 deg sub'
  · exact node_7 deg sub'
  · exact good_sound (a := 2634) (b := 13749) sub' (by decide)
  · exact sound deg 4 79 _ sub' cert_13
  · exact absurd rfl hne
  · exact node_8 deg sub'
  · exact node_11 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 4 113 (extend g_0 10 9) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 602) (b := 1413) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 603) (b := 1028) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 602) (b := 13733) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 603) (b := 1412) sub' (by decide)
  · exact good_sound (a := 603) (b := 1284) sub' (by decide)
  · exact sound deg 4 113 _ sub' cert_23
  · exact absurd rfl hne
  · exact good_sound (a := 602) (b := 15781) sub' (by decide)
  · exact good_sound (a := 602) (b := 13701) sub' (by decide)
  · exact good_sound (a := 602) (b := 9605) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29792

theorem PEqualNP.Outside.L_lib_29792 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 11], [5, 6], [6, 12], [0, 1], [1, 8], [1, 2], [2, 3], [3, 4], [4, 5], [6, 13], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29792.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
