import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30051

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 12], [5, 13], [6, 14], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 8 ∧ q 0 = 14 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 15 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 15 ∧ st.testBit v = true}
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
  a.testBit 8 && b.testBit 14 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 8 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 82, 1, 82, 40, 0, 83, 82, 44, 82, 82, 76, 82, 81]), (13, [84, 85, 85, 2, 85, 0, 0, 86, 85, 87, 85, 85, 22, 0, 37]), (4, [88, 89, 89, 3, 0, 0, 10, 90, 89, 91, 89, 89, 16, 0, 20]), (9, [92, 93, 0, 0, 4, 94, 95, 96, 93, 0, 8, 9, 97, 98, 95]), (7, [99, 0, 100, 101, 5, 102, 99, 0, 0, 103, 104, 105, 106, 107, 99]), (11, [108, 109, 109, 0, 0, 110, 111, 112, 109, 113, 109, 0, 114, 115, 6]), (12, [116, 117, 117, 117, 0, 0, 118, 119, 117, 120, 121, 122, 0, 123, 7]), (5, [124, 125, 125, 125, 126, 0, 0, 127, 125, 128, 129, 130, 125, 131, 0]), (11, [108, 132, 132, 0, 0, 133, 134, 112, 132, 135, 132, 0, 136, 137, 134]), (11, [108, 132, 132, 0, 0, 138, 139, 112, 132, 135, 132, 0, 140, 141, 139]), (9, [92, 93, 0, 0, 11, 142, 143, 96, 93, 0, 14, 15, 144, 145, 146]), (7, [147, 0, 148, 149, 12, 150, 151, 0, 0, 152, 153, 154, 155, 156, 147]), (5, [157, 125, 125, 125, 13, 0, 0, 158, 125, 128, 129, 130, 125, 159, 0]), (12, [116, 117, 117, 117, 0, 0, 118, 119, 117, 120, 121, 122, 0, 123, 126]), (11, [108, 132, 132, 0, 0, 160, 161, 112, 132, 135, 132, 0, 162, 163, 164]), (11, [108, 132, 132, 0, 0, 165, 166, 112, 132, 135, 132, 0, 167, 168, 169]), (9, [92, 93, 0, 0, 17, 170, 171, 96, 93, 0, 18, 19, 172, 173, 171]), (3, [174, 175, 176, 0, 0, 177, 178, 179, 180, 181, 182, 183, 0, 184, 178]), (11, [108, 132, 132, 0, 0, 185, 186, 112, 132, 135, 132, 0, 187, 188, 186]), (11, [108, 132, 132, 0, 0, 189, 190, 112, 132, 135, 132, 0, 191, 192, 190]), (7, [151, 0, 193, 101, 194, 195, 151, 0, 0, 103, 196, 197, 198, 21, 151]), (12, [199, 200, 200, 200, 0, 0, 201, 199, 200, 202, 203, 204, 0, 199, 199]), (4, [88, 89, 89, 23, 0, 0, 27, 90, 89, 91, 89, 89, 31, 0, 35]), (9, [92, 93, 0, 0, 24, 94, 95, 96, 93, 0, 25, 26, 97, 205, 95]), (3, [174, 206, 207, 0, 0, 208, 209, 179, 180, 210, 211, 212, 0, 213, 209]), (11, [108, 132, 132, 0, 0, 133, 134, 112, 132, 135, 132, 0, 136, 214, 134]), (11, [108, 132, 132, 0, 0, 138, 139, 112, 132, 135, 132, 0, 140, 215, 139]), (9, [92, 93, 0, 0, 28, 142, 216, 96, 93, 0, 29, 30, 144, 217, 146]), (3, [174, 206, 207, 0, 0, 208, 209, 179, 180, 210, 211, 212, 0, 213, 209]), (11, [108, 132, 132, 0, 0, 160, 218, 112, 132, 135, 132, 0, 162, 219, 164]), (11, [108, 132, 132, 0, 0, 165, 220, 112, 132, 135, 132, 0, 167, 221, 169]), (9, [92, 93, 0, 0, 32, 170, 171, 96, 93, 0, 33, 34, 222, 173, 171])]
private def br_1 : List (Nat × List Nat) := [(3, [174, 175, 176, 0, 0, 177, 178, 179, 180, 181, 182, 183, 0, 184, 178]), (11, [108, 132, 132, 0, 0, 185, 186, 112, 132, 135, 132, 0, 223, 188, 186]), (11, [108, 132, 132, 0, 0, 189, 190, 112, 132, 135, 132, 0, 224, 192, 190]), (7, [225, 0, 193, 101, 194, 226, 227, 0, 0, 103, 196, 197, 228, 36, 225]), (12, [229, 200, 200, 200, 0, 0, 201, 229, 200, 202, 203, 204, 0, 229, 229]), (7, [225, 0, 230, 101, 231, 226, 38, 0, 0, 103, 232, 233, 228, 234, 225]), (9, [92, 235, 0, 0, 236, 237, 39, 96, 235, 0, 238, 239, 222, 240, 241]), (5, [242, 243, 243, 243, 243, 0, 0, 244, 243, 245, 246, 247, 248, 249, 0]), (13, [250, 251, 251, 251, 251, 0, 0, 252, 251, 253, 254, 255, 256, 0, 41]), (7, [225, 0, 230, 101, 231, 226, 42, 0, 0, 103, 232, 233, 228, 234, 225]), (12, [257, 258, 258, 258, 0, 0, 43, 259, 258, 260, 261, 262, 0, 263, 264]), (5, [265, 243, 243, 243, 243, 0, 0, 266, 243, 245, 246, 247, 248, 249, 0]), (13, [267, 268, 268, 45, 268, 0, 0, 269, 268, 50, 268, 268, 66, 0, 73]), (1, [270, 0, 0, 271, 46, 272, 273, 274, 275, 0, 47, 48, 276, 49, 273]), (11, [277, 278, 278, 0, 0, 279, 280, 281, 278, 280, 278, 0, 282, 283, 280]), (2, [284, 285, 0, 0, 286, 287, 288, 289, 290, 288, 0, 291, 292, 293, 288]), (10, [294, 295, 295, 0, 296, 297, 298, 299, 295, 298, 0, 0, 300, 301, 298]), (12, [302, 303, 304, 303, 0, 0, 305, 306, 303, 307, 308, 309, 0, 303, 310]), (1, [270, 0, 0, 311, 51, 312, 313, 274, 275, 0, 55, 60, 314, 64, 315]), (7, [225, 0, 316, 101, 52, 226, 317, 0, 0, 103, 318, 319, 228, 54, 225]), (11, [277, 320, 320, 0, 0, 321, 322, 281, 320, 323, 320, 0, 324, 325, 53]), (5, [326, 125, 125, 125, 327, 0, 0, 328, 125, 128, 129, 130, 125, 329, 0]), (4, [330, 331, 107, 107, 0, 0, 156, 332, 331, 333, 334, 335, 336, 0, 337]), (11, [277, 278, 278, 0, 0, 338, 339, 281, 278, 56, 278, 0, 340, 59, 341]), (7, [225, 0, 342, 113, 323, 226, 317, 0, 0, 103, 57, 58, 228, 343, 225]), (9, [344, 345, 0, 0, 346, 347, 348, 344, 345, 0, 344, 344, 349, 350, 344]), (2, [284, 351, 0, 0, 352, 353, 354, 289, 290, 355, 0, 356, 357, 358, 356]), (4, [330, 359, 359, 360, 0, 0, 361, 332, 359, 362, 359, 359, 363, 0, 364]), (11, [277, 365, 278, 0, 0, 366, 367, 281, 365, 61, 278, 0, 368, 63, 369]), (7, [225, 0, 370, 113, 323, 226, 317, 0, 0, 103, 371, 62, 228, 343, 225]), (9, [372, 373, 0, 0, 374, 375, 376, 372, 373, 0, 344, 372, 377, 378, 372]), (4, [330, 359, 359, 379, 0, 0, 380, 332, 359, 381, 359, 359, 382, 0, 383])]
private def br_2 : List (Nat × List Nat) := [(4, [330, 359, 359, 384, 0, 0, 385, 332, 359, 386, 359, 359, 387, 0, 65]), (5, [388, 389, 390, 391, 390, 0, 0, 392, 389, 393, 394, 395, 396, 389, 0]), (1, [270, 0, 0, 271, 67, 397, 398, 274, 275, 0, 68, 70, 399, 72, 315]), (3, [400, 206, 401, 0, 0, 402, 210, 403, 404, 210, 401, 401, 0, 405, 210]), (2, [284, 285, 0, 0, 286, 406, 407, 289, 290, 407, 0, 291, 69, 293, 407]), (3, [408, 409, 410, 0, 0, 402, 210, 411, 409, 210, 412, 413, 0, 414, 210]), (3, [415, 206, 416, 0, 0, 402, 210, 417, 418, 210, 416, 71, 0, 419, 210]), (10, [420, 421, 421, 0, 422, 423, 424, 425, 421, 424, 0, 0, 422, 422, 424]), (12, [426, 427, 304, 303, 0, 0, 305, 428, 427, 307, 308, 309, 0, 427, 429]), (1, [270, 0, 0, 271, 430, 431, 74, 274, 275, 0, 432, 433, 399, 434, 315]), (5, [435, 75, 436, 436, 436, 0, 0, 437, 436, 438, 439, 440, 441, 442, 0]), (7, [443, 0, 444, 445, 446, 447, 243, 0, 0, 448, 449, 450, 451, 452, 443]), (3, [453, 454, 454, 0, 0, 455, 77, 456, 454, 457, 458, 459, 0, 79, 460]), (7, [461, 0, 462, 101, 463, 464, 78, 0, 0, 103, 465, 466, 467, 468, 461]), (5, [469, 243, 243, 243, 243, 0, 0, 470, 243, 245, 246, 247, 248, 249, 0]), (4, [471, 472, 472, 472, 0, 0, 473, 474, 472, 475, 476, 477, 478, 0, 80]), (5, [479, 480, 480, 480, 481, 0, 0, 482, 480, 483, 484, 485, 486, 480, 0]), (5, [487, 488, 488, 488, 488, 0, 0, 489, 488, 490, 491, 492, 493, 494, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(11604, 21163), (11732, 21035), (11543, 20584), (11542, 20584), (11670, 20584), (12054, 20584), (3351, 20584), (3350, 20584), (3478, 20584), (3862, 20584), (771, 28792), (770, 28792), (284, 17123), (284, 17091), (898, 28792), (284, 21219), (284, 25315), (286, 16577), (9042, 23725), (11606, 20649), (286, 16609), (11606, 21161), (9042, 23721), (9042, 22697), (286, 20705), (286, 24801), (3335, 28792), (3334, 28921), (3430, 28825), (3398, 28857), (3462, 28792), (3846, 28921)]
private def lf_1 : List (Nat × Nat) := [(7526, 24729), (11590, 20665), (4493, 25202), (4366, 24817), (4430, 24753), (4492, 25203), (4878, 24817), (5390, 24817), (6414, 24817), (12558, 16625), (3383, 20552), (4398, 24785), (3382, 20552), (3510, 20552), (4910, 24785), (5422, 24785), (6446, 24785), (11574, 20552), (3334, 28792), (284, 20195), (284, 20163), (3846, 28792), (284, 24291), (284, 28387), (284, 19171), (284, 19139), (284, 23267), (284, 27363), (348, 17059), (8476, 17091), (348, 21155), (348, 25251)]
private def lf_2 : List (Nat × Nat) := [(348, 17027), (350, 16513), (850, 23725), (3414, 20649), (350, 16545), (8478, 16577), (3414, 21161), (850, 23721), (850, 22697), (350, 20641), (350, 24737), (4525, 25170), (4524, 25171), (12590, 16593), (348, 20131), (8476, 20163), (348, 24227), (348, 28323), (348, 20099), (348, 19107), (8476, 19139), (348, 23203), (348, 27299), (348, 19075), (4380, 17123), (4380, 17091), (8476, 21219), (4380, 25315), (397, 29298), (7444, 17099), (4882, 19532), (7446, 16488)]
private def lf_3 : List (Nat × Nat) := [(7446, 16456), (396, 29299), (268, 29427), (7446, 16968), (4882, 19528), (4882, 18504), (7446, 24680), (4380, 20195), (4380, 20163), (8476, 24291), (4380, 28387), (4380, 19171), (4380, 19139), (8476, 23267), (4380, 27363), (4970, 19605), (4462, 16529), (8478, 16609), (4462, 19601), (4462, 18577), (8478, 20705), (3446, 28809), (4366, 24801), (4430, 24737), (4878, 24801), (5390, 24801), (6414, 24801), (284, 29411), (15636, 17099), (13074, 19532), (15638, 16488), (15638, 16456)]
private def lf_4 : List (Nat × Nat) := [(15638, 16968), (13074, 19528), (13074, 18504), (8524, 17075), (284, 32483), (284, 31459), (12572, 17091), (348, 29347), (12572, 20163), (348, 32419), (12572, 19139), (348, 31395), (8540, 21155), (8540, 24227), (8540, 23203), (382, 16513), (8542, 16545), (12574, 16577), (8542, 20641), (382, 28801), (4970, 27797), (4462, 24721), (4462, 27793), (4462, 26769), (382, 24705), (770, 28921), (4460, 25235), (8540, 17059), (4460, 28307), (4460, 27283), (380, 25219), (380, 17027)]
private def lf_5 : List (Nat × Nat) := [(445, 16962), (318, 16577), (444, 16963), (830, 16577), (1342, 16577), (2366, 16577), (4414, 16577), (8510, 16577), (8479, 16480), (8478, 16480), (8606, 16480), (8990, 16480), (9502, 16480), (10526, 16480), (12574, 16480), (4367, 16480), (4366, 16609), (4494, 16480), (4878, 16609), (5390, 16609), (6414, 16609), (3444, 29323), (3444, 21131), (3509, 21066), (3508, 21067), (11543, 21096), (11542, 21096), (11670, 21096), (259, 32380), (12116, 20651), (8476, 16611), (8476, 16579)]
private def lf_6 : List (Nat × Nat) := [(386, 32380), (258, 32380), (8476, 20707), (3335, 29304), (3334, 29304), (8474, 20068), (8474, 20036), (3462, 29304), (8474, 24164), (12100, 16563), (263, 29304), (262, 29304), (9044, 23723), (9498, 16996), (9498, 16964), (390, 29304), (260, 32507), (11092, 21675), (9498, 21092), (9028, 23739), (1287, 29304), (1286, 29304), (10068, 22699), (10522, 18020), (10522, 17988), (1414, 29304), (10522, 22116), (10052, 22715), (12555, 20084), (12554, 20084), (4364, 24803), (4940, 24739)]
private def lf_7 : List (Nat × Nat) := [(12682, 20084), (4876, 24803), (5388, 24803), (6412, 24803), (3956, 28811), (12052, 20715), (8988, 16611), (8988, 16579), (8988, 20707), (892, 16515), (8530, 23725), (8990, 16577), (8530, 23721), (8530, 22697), (3334, 29433), (3430, 29337), (3398, 29369), (3846, 24817), (7526, 25241), (11590, 16561), (307, 20036), (306, 20036), (434, 20036), (8498, 20036), (3351, 21096), (274, 32493), (3478, 21096), (798, 24801), (1310, 24801), (2334, 24801), (4382, 24801), (4972, 16531)]
private def lf_8 : List (Nat × Nat) := [(8988, 19683), (8988, 19651), (8988, 23779), (892, 19587), (11602, 20653), (3846, 24801), (382, 20097), (770, 31993), (4462, 28305), (8542, 20129), (834, 31929), (8542, 24225), (382, 28289), (262, 31481), (8534, 23209), (358, 31385), (326, 31417), (774, 30969), (1402, 19077), (4454, 27289), (8518, 23225), (3350, 21096), (284, 27875), (860, 27811), (796, 27875), (4380, 27875), (4972, 19603), (2306, 30332), (8988, 18659), (8988, 18627), (8988, 22755), (892, 18563)]
private def lf_9 : List (Nat × Nat) := [(10578, 21677), (10578, 21673), (382, 19073), (770, 30969), (4462, 27281), (8542, 19105), (834, 30905), (8542, 23201), (382, 27265), (284, 26851), (860, 26787), (796, 26851), (4380, 26851), (4972, 18579), (284, 24803), (860, 24739), (796, 24803), (4380, 24803), (8483, 24156), (8482, 24156), (316, 24771), (12586, 20052), (8610, 24156), (828, 24771), (1340, 24771), (2364, 24771), (12578, 20060), (12572, 16611), (12572, 16579), (9052, 20643), (397, 28786), (12562, 20044)]
private def lf_10 : List (Nat × Nat) := [(15638, 17000), (396, 28787), (268, 28915), (9036, 16563), (13594, 16996), (13594, 16964), (1291, 29300), (1290, 29300), (15634, 16972), (1418, 29300), (12566, 20040), (12566, 19016), (9036, 19635), (397, 30834), (14610, 17996), (396, 30835), (268, 30963), (9036, 18611), (1287, 31352), (1286, 31352), (13590, 19016), (2314, 18020), (2314, 17988), (1414, 31352), (12547, 20092), (12546, 20092), (12674, 20092), (892, 28803), (4972, 24723), (9052, 16547), (4972, 27795), (4972, 26771)]
private def lf_11 : List (Nat × Nat) := [(892, 24707), (445, 16450), (316, 16579), (444, 16451), (828, 16579), (1340, 16579), (2364, 16579), (4412, 16579), (8508, 16579), (322, 16513), (322, 31933), (322, 28857), (322, 24753), (322, 16545), (322, 32445), (322, 31929), (322, 30905), (322, 28849), (322, 24737), (271, 28784), (270, 28784), (15700, 17067), (398, 28784), (782, 28784), (1294, 28784), (2318, 28784), (7540, 17035), (334, 16513), (842, 27829), (334, 24753), (334, 16545), (334, 27825)]
private def lf_12 : List (Nat × Nat) := [(334, 26801), (334, 28849), (334, 24737), (3509, 16970), (3508, 16971), (287, 20576), (286, 20576), (7508, 25259), (414, 20576), (798, 20576), (1310, 20576), (2334, 20576), (7444, 25323), (8495, 20560), (8494, 20560), (3380, 25291), (8622, 20560), (9006, 20560), (9518, 20560), (10542, 20560), (7476, 25291), (319, 16448), (318, 16448), (446, 16448), (830, 16448), (1342, 16448), (2366, 16448), (4414, 16448), (8510, 16448)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 82 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 82
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 15) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 15, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 15, w ≠ v → w ∉ g v →
      (∀ u < 15, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (15, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 6 3

private def g_s2 : Graph := extend g_s1 13 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 10 (extend g_s2 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 16 (extend g_s2 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 20 (extend g_s2 4 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3351) (b := 20584) sub' (by decide)
  · exact good_sound (a := 3350) (b := 20584) sub' (by decide)
  · exact good_sound (a := 3350) (b := 20584) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 10 _ sub' cert_1
  · exact good_sound (a := 3478) (b := 20584) sub' (by decide)
  · exact good_sound (a := 3350) (b := 20584) sub' (by decide)
  · exact good_sound (a := 3862) (b := 20584) sub' (by decide)
  · exact good_sound (a := 3350) (b := 20584) sub' (by decide)
  · exact good_sound (a := 3350) (b := 20584) sub' (by decide)
  · exact sound deg 3 16 _ sub' cert_2
  · exact absurd (by decide) hn
  · exact sound deg 3 20 _ sub' cert_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 22 (extend g_s1 13 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 37 (extend g_s1 13 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11543) (b := 20584) sub' (by decide)
  · exact good_sound (a := 11542) (b := 20584) sub' (by decide)
  · exact good_sound (a := 11542) (b := 20584) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 11542) (b := 20584) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11670) (b := 20584) sub' (by decide)
  · exact good_sound (a := 11542) (b := 20584) sub' (by decide)
  · exact good_sound (a := 12054) (b := 20584) sub' (by decide)
  · exact good_sound (a := 11542) (b := 20584) sub' (by decide)
  · exact good_sound (a := 11542) (b := 20584) sub' (by decide)
  · exact sound deg 4 22 _ sub' cert_4
  · exact absurd rfl hne
  · exact sound deg 4 37 _ sub' cert_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 40 (extend g_0 6 5) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 45 (extend g_s3 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 50 (extend g_s3 13 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 66 (extend g_s3 13 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 73 (extend g_s3 13 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11543) (b := 21096) sub' (by decide)
  · exact good_sound (a := 11542) (b := 21096) sub' (by decide)
  · exact good_sound (a := 11542) (b := 21096) sub' (by decide)
  · exact sound deg 3 45 _ sub' cert_7
  · exact good_sound (a := 11542) (b := 21096) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11670) (b := 21096) sub' (by decide)
  · exact good_sound (a := 11542) (b := 21096) sub' (by decide)
  · exact sound deg 5 50 _ sub' cert_8
  · exact good_sound (a := 11542) (b := 21096) sub' (by decide)
  · exact good_sound (a := 11542) (b := 21096) sub' (by decide)
  · exact sound deg 4 66 _ sub' cert_9
  · exact absurd rfl hne
  · exact sound deg 4 73 _ sub' cert_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 76 (extend g_0 6 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 81 (extend g_0 6 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11604) (b := 21163) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 11604) (b := 21163) sub' (by decide)
  · exact sound deg 5 40 _ sub' cert_6
  · exact absurd rfl hne
  · exact good_sound (a := 11732) (b := 21035) sub' (by decide)
  · exact good_sound (a := 11604) (b := 21163) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 11604) (b := 21163) sub' (by decide)
  · exact good_sound (a := 11604) (b := 21163) sub' (by decide)
  · exact sound deg 4 76 _ sub' cert_11
  · exact good_sound (a := 11604) (b := 21163) sub' (by decide)
  · exact sound deg 2 81 _ sub' cert_12

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30051

theorem PEqualNP.Outside.L_lib_30051 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 12], [5, 13], [6, 14], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [4, 5], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 8 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30051.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
