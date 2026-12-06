import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30265

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 12], [5, 6], [0, 6], [0, 15], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 13], [5, 14], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 15 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 15 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [95, 1, 95, 0, 0, 95, 37, 95, 95, 96, 95, 0, 97, 98, 99, 89]), (15, [0, 0, 100, 101, 102, 2, 103, 104, 105, 106, 107, 108, 109, 110, 111, 0]), (9, [112, 0, 0, 113, 114, 112, 115, 112, 112, 0, 3, 4, 116, 117, 118, 5]), (2, [119, 120, 0, 0, 121, 119, 122, 119, 119, 123, 0, 124, 125, 126, 127, 120]), (10, [128, 129, 128, 0, 130, 128, 131, 128, 128, 132, 0, 0, 133, 134, 135, 129]), (6, [0, 136, 137, 138, 139, 140, 0, 6, 15, 26, 141, 142, 143, 144, 145, 0]), (0, [0, 0, 7, 146, 147, 148, 149, 0, 150, 151, 13, 14, 152, 153, 154, 155]), (5, [0, 156, 157, 158, 159, 0, 0, 160, 161, 162, 163, 164, 165, 166, 167, 8]), (1, [168, 0, 0, 0, 169, 9, 170, 171, 172, 173, 174, 175, 10, 11, 176, 177]), (14, [178, 179, 178, 179, 0, 0, 180, 181, 182, 183, 178, 178, 179, 179, 0, 179]), (3, [184, 185, 184, 0, 0, 184, 186, 187, 188, 189, 190, 191, 0, 192, 193, 185]), (12, [194, 195, 194, 194, 0, 194, 196, 197, 198, 199, 200, 201, 0, 0, 12, 195]), (14, [202, 203, 202, 179, 0, 0, 204, 205, 206, 207, 208, 209, 210, 203, 0, 203]), (2, [119, 211, 0, 0, 212, 119, 213, 119, 119, 123, 0, 214, 125, 126, 127, 211]), (10, [128, 215, 128, 0, 216, 128, 217, 128, 128, 132, 0, 0, 133, 134, 135, 215]), (5, [0, 156, 157, 158, 159, 0, 0, 16, 17, 162, 163, 164, 165, 166, 167, 18]), (0, [0, 0, 218, 146, 147, 219, 149, 0, 220, 221, 222, 223, 152, 224, 225, 226]), (7, [227, 0, 228, 229, 230, 227, 231, 0, 0, 232, 233, 234, 235, 236, 237, 238]), (7, [227, 0, 19, 229, 230, 227, 231, 0, 0, 232, 24, 25, 235, 236, 237, 238]), (1, [239, 0, 0, 0, 240, 20, 241, 239, 242, 243, 244, 245, 21, 22, 246, 247]), (14, [248, 249, 250, 249, 0, 0, 251, 248, 252, 253, 250, 250, 249, 249, 0, 249]), (3, [254, 255, 254, 0, 0, 254, 256, 254, 187, 257, 258, 259, 0, 260, 261, 255]), (12, [262, 263, 262, 262, 0, 262, 264, 262, 197, 265, 266, 267, 0, 0, 23, 263]), (14, [268, 269, 270, 249, 0, 0, 271, 268, 272, 273, 274, 275, 276, 269, 0, 269]), (2, [119, 277, 0, 0, 278, 119, 279, 119, 119, 123, 0, 280, 125, 126, 127, 277]), (10, [128, 281, 128, 0, 282, 128, 283, 128, 128, 132, 0, 0, 133, 134, 135, 281]), (5, [0, 156, 157, 158, 159, 0, 0, 27, 28, 162, 163, 164, 165, 166, 167, 29]), (0, [0, 0, 284, 146, 147, 285, 149, 0, 220, 286, 287, 288, 152, 289, 290, 291]), (7, [292, 0, 228, 229, 230, 292, 231, 0, 0, 293, 294, 295, 235, 296, 297, 298]), (8, [299, 30, 0, 300, 301, 299, 302, 299, 0, 0, 35, 36, 303, 304, 305, 306]), (1, [307, 0, 0, 0, 308, 31, 309, 307, 307, 310, 311, 312, 32, 33, 313, 314]), (14, [315, 316, 315, 316, 0, 0, 317, 315, 315, 318, 315, 315, 316, 316, 0, 316])]
private def br_1 : List (Nat × List Nat) := [(3, [319, 320, 319, 0, 0, 319, 321, 319, 319, 322, 323, 324, 0, 325, 326, 320]), (12, [327, 328, 327, 327, 0, 327, 329, 327, 327, 330, 331, 332, 0, 0, 34, 328]), (14, [333, 334, 333, 316, 0, 0, 335, 333, 333, 336, 337, 338, 339, 334, 0, 334]), (2, [340, 341, 0, 0, 342, 340, 343, 340, 340, 123, 0, 344, 345, 346, 347, 341]), (10, [348, 349, 348, 0, 350, 348, 351, 348, 348, 132, 0, 0, 352, 353, 354, 349]), (9, [112, 0, 0, 355, 356, 112, 38, 112, 112, 0, 55, 56, 357, 117, 118, 57]), (10, [128, 358, 128, 0, 39, 128, 47, 128, 128, 132, 0, 0, 133, 134, 135, 358]), (4, [40, 359, 360, 359, 0, 0, 0, 42, 44, 361, 360, 360, 359, 359, 359, 359]), (6, [0, 362, 363, 364, 41, 365, 0, 366, 367, 368, 369, 370, 371, 372, 373, 0]), (14, [374, 375, 376, 375, 0, 0, 377, 374, 374, 378, 376, 379, 375, 375, 0, 375]), (0, [0, 0, 380, 381, 382, 148, 383, 0, 384, 385, 386, 387, 388, 153, 154, 43]), (6, [0, 389, 390, 391, 392, 365, 0, 155, 367, 368, 393, 370, 394, 372, 373, 0]), (7, [227, 0, 395, 396, 397, 227, 398, 0, 0, 399, 400, 401, 402, 236, 237, 45]), (6, [0, 403, 404, 405, 406, 365, 0, 46, 407, 368, 408, 370, 409, 372, 373, 0]), (0, [0, 0, 410, 411, 412, 148, 413, 0, 414, 415, 416, 417, 418, 153, 154, 155]), (4, [48, 419, 360, 419, 0, 0, 0, 50, 52, 420, 360, 421, 419, 419, 419, 419]), (6, [0, 362, 422, 364, 49, 365, 0, 366, 367, 368, 423, 370, 371, 372, 373, 0]), (14, [374, 424, 376, 424, 0, 0, 425, 374, 374, 426, 376, 427, 424, 424, 0, 424]), (0, [0, 0, 428, 381, 382, 148, 383, 0, 429, 385, 430, 431, 388, 153, 154, 51]), (6, [0, 432, 422, 391, 392, 365, 0, 433, 367, 368, 423, 370, 394, 372, 373, 0]), (7, [227, 0, 434, 396, 397, 227, 398, 0, 0, 399, 435, 436, 402, 236, 237, 53]), (6, [0, 437, 422, 405, 406, 365, 0, 54, 407, 368, 423, 370, 409, 372, 373, 0]), (0, [0, 0, 438, 411, 412, 148, 413, 0, 414, 415, 439, 217, 418, 153, 154, 433]), (2, [119, 120, 0, 0, 121, 119, 122, 119, 119, 123, 0, 440, 125, 126, 127, 120]), (10, [128, 129, 128, 0, 130, 128, 131, 128, 128, 132, 0, 0, 133, 134, 135, 129]), (6, [0, 136, 137, 441, 442, 443, 0, 58, 66, 88, 444, 445, 446, 447, 448, 0]), (5, [0, 156, 157, 449, 450, 0, 0, 59, 60, 451, 163, 164, 452, 166, 167, 61]), (0, [0, 0, 453, 411, 412, 148, 454, 0, 150, 151, 455, 456, 418, 153, 154, 155]), (0, [0, 0, 457, 411, 412, 148, 458, 0, 150, 151, 459, 460, 418, 153, 154, 155]), (0, [0, 0, 62, 411, 412, 148, 63, 0, 150, 151, 64, 65, 418, 153, 154, 155]), (4, [461, 462, 461, 462, 0, 0, 0, 380, 410, 463, 461, 461, 462, 462, 462, 462]), (4, [464, 465, 465, 465, 0, 0, 0, 383, 413, 466, 465, 465, 465, 465, 465, 465])]
private def br_2 : List (Nat × List Nat) := [(2, [119, 211, 0, 0, 212, 119, 213, 119, 119, 123, 0, 467, 125, 126, 127, 211]), (4, [468, 359, 469, 359, 0, 0, 0, 387, 417, 361, 469, 468, 359, 359, 359, 359]), (5, [0, 156, 157, 449, 450, 0, 0, 67, 68, 451, 163, 164, 452, 166, 167, 69]), (0, [0, 0, 470, 471, 472, 219, 473, 0, 220, 221, 474, 475, 476, 224, 225, 226]), (7, [227, 0, 477, 478, 479, 227, 480, 0, 0, 232, 481, 482, 483, 236, 237, 238]), (1, [239, 0, 0, 0, 484, 70, 485, 239, 76, 310, 486, 487, 77, 78, 488, 314]), (15, [0, 0, 489, 489, 489, 71, 489, 490, 489, 489, 489, 489, 489, 489, 489, 0]), (4, [491, 359, 72, 359, 0, 0, 0, 491, 73, 361, 74, 75, 359, 359, 359, 359]), (7, [227, 0, 492, 478, 479, 227, 493, 0, 0, 232, 494, 495, 483, 236, 237, 238]), (7, [227, 0, 395, 478, 479, 227, 398, 0, 0, 232, 400, 401, 483, 236, 237, 238]), (7, [227, 0, 492, 478, 479, 227, 493, 0, 0, 232, 496, 495, 483, 236, 237, 238]), (7, [227, 0, 492, 478, 479, 227, 493, 0, 0, 232, 496, 497, 483, 236, 237, 238]), (7, [227, 0, 242, 478, 479, 227, 498, 0, 0, 232, 499, 500, 483, 236, 237, 238]), (3, [187, 320, 187, 0, 0, 187, 501, 187, 187, 322, 502, 503, 0, 504, 505, 320]), (12, [197, 328, 197, 197, 0, 197, 506, 197, 197, 330, 507, 508, 0, 0, 79, 328]), (3, [509, 320, 509, 0, 0, 509, 501, 509, 509, 510, 511, 512, 0, 80, 84, 320]), (13, [513, 514, 81, 515, 516, 0, 517, 513, 83, 518, 519, 520, 521, 0, 0, 514]), (7, [227, 0, 82, 522, 523, 227, 524, 0, 0, 232, 525, 526, 527, 528, 529, 238]), (4, [491, 530, 531, 530, 0, 0, 0, 491, 395, 532, 531, 531, 530, 530, 530, 530]), (7, [227, 0, 533, 522, 523, 227, 534, 0, 0, 232, 535, 536, 527, 528, 529, 238]), (13, [513, 514, 85, 515, 537, 0, 517, 513, 87, 518, 519, 520, 521, 0, 0, 514]), (7, [227, 0, 86, 522, 523, 227, 524, 0, 0, 232, 525, 526, 538, 528, 529, 238]), (4, [491, 530, 531, 530, 0, 0, 0, 491, 395, 532, 531, 531, 530, 530, 530, 530]), (7, [227, 0, 533, 522, 523, 227, 534, 0, 0, 232, 535, 536, 538, 528, 529, 238]), (4, [539, 359, 539, 359, 0, 0, 0, 539, 539, 361, 539, 539, 359, 359, 359, 359]), (9, [112, 0, 0, 113, 114, 112, 115, 112, 112, 0, 90, 91, 116, 117, 118, 92]), (2, [119, 120, 0, 0, 121, 119, 122, 119, 119, 123, 0, 124, 125, 126, 127, 120]), (10, [128, 129, 128, 0, 130, 128, 131, 128, 128, 132, 0, 0, 133, 134, 135, 129]), (6, [0, 136, 137, 138, 139, 140, 0, 93, 94, 540, 141, 142, 143, 144, 145, 0]), (0, [0, 0, 541, 146, 147, 148, 149, 0, 150, 151, 542, 543, 152, 153, 154, 155]), (7, [227, 0, 544, 229, 230, 227, 231, 0, 0, 232, 545, 546, 235, 236, 237, 238])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(3493, 61530), (4005, 61530), (15781, 32858), (11685, 36954), (19877, 36954), (12331, 35924), (3111, 61528), (12335, 32848), (63, 32832), (12331, 36820), (12331, 36692), (12331, 36436), (12335, 35920), (12335, 34896), (3111, 61520), (3111, 57424), (12335, 49232), (929, 64606), (953, 35846), (945, 35846), (993, 35846), (5041, 35846), (9121, 40030), (17313, 40030), (421, 61530), (1977, 32774), (14249, 32854), (1977, 32838), (933, 61530), (1977, 34822), (12709, 32858), (8613, 36954)]
private def lf_1 : List (Nat × Nat) := [(16805, 36954), (1445, 61530), (2993, 33798), (15273, 33878), (2993, 33862), (1957, 61530), (13733, 32858), (9637, 36954), (17829, 36954), (126, 33665), (124, 33665), (120, 36743), (112, 36743), (96, 36743), (1144, 33665), (2160, 33665), (4208, 36743), (8288, 36743), (16480, 36743), (57, 35846), (49, 35846), (33, 65502), (97, 35846), (254, 33537), (254, 33281), (4145, 35846), (8225, 40926), (16417, 40926), (254, 32769), (62, 33665), (60, 33665), (56, 36743)]
private def lf_2 : List (Nat × Nat) := [(48, 36743), (12458, 35925), (13098, 35925), (12842, 36309), (1080, 33665), (2096, 33665), (4144, 36743), (8224, 40927), (16416, 40927), (508, 32771), (12333, 33746), (61, 33730), (61, 33666), (61, 33538), (61, 33282), (61, 35842), (61, 34818), (12333, 50130), (61, 32770), (226, 64525), (3125, 61450), (3125, 62410), (3125, 62346), (3125, 62218), (3125, 61962), (45, 62418), (3125, 32778), (3125, 33738), (429, 61522), (301, 61650), (557, 61650), (1069, 62418)]
private def lf_3 : List (Nat × Nat) := [(2093, 62418), (8237, 37842), (16429, 37842), (4141, 58322), (3125, 36874), (3125, 37834), (4525, 57426), (4397, 57554), (4653, 57554), (5165, 58322), (6189, 58322), (8418, 56333), (61, 57346), (61, 58306), (61, 58242), (61, 58114), (61, 57858), (61, 60418), (61, 59394), (61, 61442), (1081, 32774), (13353, 33750), (1081, 33734), (1081, 34822), (2097, 33798), (14377, 34774), (2097, 34758), (12458, 36693), (33, 65374), (190, 33537), (380, 33281), (12462, 36689)]
private def lf_4 : List (Nat × Nat) := [(12462, 35665), (8225, 40798), (16417, 40798), (380, 32769), (161, 65374), (13098, 36053), (185, 35846), (177, 35846), (225, 35846), (380, 33409), (12588, 36049), (12588, 35025), (4273, 35846), (8353, 40798), (16545, 40798), (380, 32897), (380, 32899), (12461, 33618), (189, 33602), (189, 33538), (189, 33282), (189, 35842), (189, 34818), (12461, 50002), (189, 32770), (3444, 61579), (3253, 61450), (866, 64653), (3253, 62282), (3253, 62218), (3253, 61962), (173, 62290)]
private def lf_5 : List (Nat × Nat) := [(3253, 32778), (3253, 33610), (685, 61522), (1197, 62290), (2221, 62290), (8365, 37714), (16557, 37714), (4269, 58194), (3253, 36874), (3253, 37706), (4781, 57426), (5293, 58194), (6317, 58194), (380, 57475), (189, 57346), (9058, 56461), (189, 58178), (189, 58114), (189, 57858), (189, 60418), (189, 59394), (189, 61442), (1209, 32774), (13481, 33622), (1209, 33606), (1209, 34822), (2225, 33798), (14505, 34646), (2225, 34630), (12458, 36437), (33, 65118), (190, 33281)]
private def lf_6 : List (Nat × Nat) := [(12462, 36433), (12462, 35409), (8225, 40542), (16417, 40542), (638, 32769), (161, 65118), (316, 33409), (12588, 36561), (12588, 35537), (8353, 40542), (16545, 40542), (638, 32897), (417, 65118), (441, 35846), (433, 35846), (481, 35846), (4529, 35846), (8609, 40542), (16801, 40542), (638, 33153), (636, 33155), (12717, 33362), (445, 33346), (445, 33282), (445, 35842), (445, 34818), (12717, 49746), (445, 32770), (610, 64909), (3509, 61450), (3509, 62026), (3509, 61962)]
private def lf_7 : List (Nat × Nat) := [(429, 62034), (3509, 32778), (3509, 33354), (941, 61522), (1453, 62034), (2477, 62034), (8621, 37458), (16813, 37458), (4525, 57938), (3509, 36874), (3509, 37450), (5037, 57426), (5549, 57938), (6573, 57938), (8802, 56717), (445, 57346), (445, 57922), (445, 57858), (445, 60418), (445, 59394), (445, 61442), (421, 62042), (1465, 32774), (13737, 33366), (1465, 33350), (1465, 34822), (12709, 33370), (8613, 37466), (16805, 37466), (1445, 62042), (2481, 33798), (14761, 34390)]
private def lf_8 : List (Nat × Nat) := [(2481, 34374), (13733, 33370), (9637, 37466), (17829, 37466), (953, 35910), (945, 35910), (5041, 35910), (993, 33798), (3557, 61466), (993, 64542), (3557, 61978), (12394, 36757), (3172, 62363), (12392, 36759), (96, 65439), (992, 64543), (864, 64671), (608, 64927), (3168, 62367), (2144, 63391), (12384, 36767), (8288, 40863), (16480, 40863), (112, 65423), (1461, 61450), (993, 64526), (1461, 61514), (1461, 62026), (1461, 63562), (3173, 62362), (57, 35910), (49, 35910)]
private def lf_9 : List (Nat × Nat) := [(97, 65438), (3429, 61594), (609, 64926), (3169, 62366), (2145, 63390), (4145, 35910), (126, 32769), (124, 32769), (120, 32769), (112, 32769), (1136, 32769), (4208, 32769), (3301, 62234), (185, 35910), (177, 35910), (225, 65310), (737, 64798), (3297, 62238), (2273, 63262), (4273, 35910), (126, 32897), (124, 32897), (120, 32897), (112, 32897), (864, 32897), (1136, 32897), (4208, 32897), (3173, 62234), (57, 36806), (49, 36806), (97, 65310), (12522, 36629)]
private def lf_10 : List (Nat × Nat) := [(609, 64798), (3169, 62238), (2145, 63262), (4145, 36806), (1509, 61466), (1509, 61978), (1509, 63514), (1124, 62363), (1120, 62367), (1509, 61450), (3509, 61514), (1509, 61962), (1509, 63498), (1125, 62362), (1381, 61594), (1121, 62366), (2097, 33862), (1126, 32769), (1254, 32769), (1253, 62234), (1249, 62238), (2225, 33862), (1126, 32897), (1125, 62234), (1121, 62238), (1977, 34886), (120, 33665), (112, 33665), (96, 33665), (3168, 33665), (2144, 33665), (4208, 33665)]
private def lf_11 : List (Nat × Nat) := [(8288, 33665), (16480, 33665), (56, 36807), (48, 36807), (570, 36293), (4144, 36807), (186, 35909), (190, 32833), (190, 35905), (190, 34881), (826, 35909), (316, 32833), (316, 35905), (316, 34881), (12522, 35861), (3173, 61466), (3173, 61978), (3556, 61467), (97, 64542), (97, 65054), (1081, 35782), (12526, 34833), (2145, 62494), (186, 36677), (57, 36678), (49, 36678), (190, 33601), (190, 36673), (190, 35649), (4145, 36678), (826, 36037), (185, 36678)]
private def lf_12 : List (Nat × Nat) := [(177, 36678), (316, 32961), (316, 36033), (316, 35009), (4273, 36678), (12717, 32850), (445, 32834), (445, 35906), (445, 34882), (12717, 49234), (35, 65372), (35, 65500), (3428, 61595), (866, 64669), (225, 64542), (3297, 61470), (2273, 62494), (12652, 35985), (12652, 34961), (225, 33538), (1209, 33538), (2225, 33538), (3509, 32842), (1453, 61522), (2477, 61522), (8621, 36946), (16813, 36946), (3509, 36938), (5549, 57426), (6573, 57426), (429, 57426), (941, 57426)]
private def lf_13 : List (Nat × Nat) := [(1453, 57426), (2477, 57426), (380, 41091), (445, 40962), (3509, 45066), (20909, 41042), (445, 41026), (445, 41474), (445, 44098), (445, 43074), (445, 45058), (185, 44870), (177, 48974), (225, 48142), (3249, 45070), (2225, 46094), (4273, 44878), (8353, 57182), (16545, 48990), (3301, 61466), (9058, 56477), (3301, 61978), (189, 41730), (225, 48910), (1209, 41730), (2225, 46862), (16813, 41042), (4273, 44870), (12906, 36245), (634, 36229), (250, 35845), (254, 35841)]
private def lf_14 : List (Nat × Nat) := [(254, 34817), (890, 35973), (380, 35969), (380, 34945)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 95 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 95
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 11 1

private def g_s2 : Graph := extend g_s1 15 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_s2 9 11) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 9 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 6 (extend g_s3 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 15 (extend g_s3 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 26 (extend g_s3 6 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 126) (b := 33665) sub' (by decide)
  · exact good_sound (a := 124) (b := 33665) sub' (by decide)
  · exact good_sound (a := 120) (b := 36743) sub' (by decide)
  · exact good_sound (a := 112) (b := 36743) sub' (by decide)
  · exact good_sound (a := 96) (b := 36743) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 6 _ sub' cert_2
  · exact sound deg 6 15 _ sub' cert_3
  · exact sound deg 6 26 _ sub' cert_4
  · exact good_sound (a := 1144) (b := 33665) sub' (by decide)
  · exact good_sound (a := 2160) (b := 33665) sub' (by decide)
  · exact good_sound (a := 4208) (b := 36743) sub' (by decide)
  · exact good_sound (a := 8288) (b := 36743) sub' (by decide)
  · exact good_sound (a := 16480) (b := 36743) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 929) (b := 64606) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 953) (b := 35846) sub' (by decide)
  · exact good_sound (a := 945) (b := 35846) sub' (by decide)
  · exact good_sound (a := 929) (b := 64606) sub' (by decide)
  · exact good_sound (a := 993) (b := 35846) sub' (by decide)
  · exact good_sound (a := 929) (b := 64606) sub' (by decide)
  · exact good_sound (a := 929) (b := 64606) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 3 _ sub' cert_0
  · exact sound deg 2 4 _ sub' cert_1
  · exact good_sound (a := 5041) (b := 35846) sub' (by decide)
  · exact good_sound (a := 9121) (b := 40030) sub' (by decide)
  · exact good_sound (a := 17313) (b := 40030) sub' (by decide)
  · exact node_3 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12331) (b := 35924) sub' (by decide)
  · exact good_sound (a := 3111) (b := 61528) sub' (by decide)
  · exact good_sound (a := 12335) (b := 32848) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 63) (b := 32832) sub' (by decide)
  · exact good_sound (a := 12331) (b := 36820) sub' (by decide)
  · exact good_sound (a := 12331) (b := 36692) sub' (by decide)
  · exact good_sound (a := 12331) (b := 36436) sub' (by decide)
  · exact good_sound (a := 12335) (b := 35920) sub' (by decide)
  · exact good_sound (a := 12335) (b := 34896) sub' (by decide)
  · exact good_sound (a := 3111) (b := 61520) sub' (by decide)
  · exact good_sound (a := 3111) (b := 57424) sub' (by decide)
  · exact good_sound (a := 12335) (b := 49232) sub' (by decide)
  · exact absurd rfl hne

private def g_s4 : Graph := extend g_0 11 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 38 (extend g_s4 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 55 (extend g_s4 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 56 (extend g_s4 9 11) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 9 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 58 (extend g_s5 6 7) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 67 (extend g_s6 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 68 (extend g_s6 5 8) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 5 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 70 (extend g_s7 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 76 (extend g_s7 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 77 (extend g_s7 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 78 (extend g_s7 1 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 380) (b := 32899) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12717) (b := 32850) sub' (by decide)
  · exact sound deg 4 70 _ sub' cert_11
  · exact good_sound (a := 445) (b := 32834) sub' (by decide)
  · exact good_sound (a := 380) (b := 32899) sub' (by decide)
  · exact sound deg 2 76 _ sub' cert_12
  · exact good_sound (a := 445) (b := 33282) sub' (by decide)
  · exact good_sound (a := 445) (b := 35906) sub' (by decide)
  · exact good_sound (a := 445) (b := 34882) sub' (by decide)
  · exact sound deg 2 77 _ sub' cert_13
  · exact sound deg 6 78 _ sub' cert_14
  · exact good_sound (a := 12717) (b := 49234) sub' (by decide)
  · exact good_sound (a := 445) (b := 32770) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 62) (b := 33665) sub' (by decide)
  · exact good_sound (a := 60) (b := 33665) sub' (by decide)
  · exact good_sound (a := 56) (b := 36807) sub' (by decide)
  · exact good_sound (a := 48) (b := 36807) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 67 _ sub' cert_9
  · exact sound deg 2 68 _ sub' cert_10
  · exact good_sound (a := 570) (b := 36293) sub' (by decide)
  · exact good_sound (a := 1080) (b := 33665) sub' (by decide)
  · exact good_sound (a := 2096) (b := 33665) sub' (by decide)
  · exact good_sound (a := 4144) (b := 36807) sub' (by decide)
  · exact good_sound (a := 8224) (b := 40927) sub' (by decide)
  · exact good_sound (a := 16416) (b := 40927) sub' (by decide)
  · exact node_7 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 88 (extend g_s5 6 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 126) (b := 33665) sub' (by decide)
  · exact good_sound (a := 124) (b := 33665) sub' (by decide)
  · exact good_sound (a := 120) (b := 33665) sub' (by decide)
  · exact good_sound (a := 112) (b := 33665) sub' (by decide)
  · exact good_sound (a := 96) (b := 33665) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 58 _ sub' cert_8
  · exact node_6 deg sub'
  · exact sound deg 2 88 _ sub' cert_15
  · exact good_sound (a := 3168) (b := 33665) sub' (by decide)
  · exact good_sound (a := 2144) (b := 33665) sub' (by decide)
  · exact good_sound (a := 4208) (b := 33665) sub' (by decide)
  · exact good_sound (a := 8288) (b := 33665) sub' (by decide)
  · exact good_sound (a := 16480) (b := 33665) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 929) (b := 64606) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 953) (b := 35910) sub' (by decide)
  · exact good_sound (a := 945) (b := 35910) sub' (by decide)
  · exact good_sound (a := 929) (b := 64606) sub' (by decide)
  · exact sound deg 6 38 _ sub' cert_5
  · exact good_sound (a := 929) (b := 64606) sub' (by decide)
  · exact good_sound (a := 929) (b := 64606) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 55 _ sub' cert_6
  · exact sound deg 2 56 _ sub' cert_7
  · exact good_sound (a := 5041) (b := 35910) sub' (by decide)
  · exact good_sound (a := 9121) (b := 40030) sub' (by decide)
  · exact good_sound (a := 17313) (b := 40030) sub' (by decide)
  · exact node_5 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 89 (extend g_0 11 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3493) (b := 61530) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 3493) (b := 61530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3493) (b := 61530) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 3493) (b := 61530) sub' (by decide)
  · exact good_sound (a := 3493) (b := 61530) sub' (by decide)
  · exact good_sound (a := 4005) (b := 61530) sub' (by decide)
  · exact good_sound (a := 3493) (b := 61530) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15781) (b := 32858) sub' (by decide)
  · exact good_sound (a := 11685) (b := 36954) sub' (by decide)
  · exact good_sound (a := 19877) (b := 36954) sub' (by decide)
  · exact sound deg 4 89 _ sub' cert_16

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30265

theorem PEqualNP.Outside.L_lib_30265 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 12], [5, 6], [0, 6], [0, 15], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [4, 13], [5, 14], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 15 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30265.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
