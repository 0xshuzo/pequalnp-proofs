import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29890

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 13], [6, 14], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 9 ∧ q 0 = 13 ∧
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
  a.testBit 9 && b.testBit 13 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 9 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 122, 1, 123, 2, 0, 124, 125, 3, 119, 126, 127, 128, 128, 120]), (10, [129, 130, 0, 0, 131, 132, 133, 134, 135, 130, 0, 136, 137, 138, 139, 140]), (3, [141, 142, 142, 0, 0, 0, 143, 144, 145, 142, 146, 147, 148, 149, 149, 150]), (11, [151, 4, 152, 0, 0, 153, 154, 155, 156, 152, 91, 0, 116, 117, 157, 158]), (8, [159, 5, 0, 160, 161, 159, 159, 159, 0, 0, 162, 81, 163, 159, 159, 159]), (14, [164, 6, 165, 166, 167, 0, 0, 168, 169, 8, 170, 171, 172, 173, 0, 174]), (10, [175, 130, 0, 0, 176, 7, 133, 177, 178, 130, 0, 179, 180, 181, 182, 183]), (3, [184, 185, 186, 0, 0, 0, 143, 187, 188, 185, 185, 189, 190, 191, 192, 193]), (7, [194, 0, 9, 195, 196, 194, 194, 0, 0, 35, 197, 73, 198, 194, 194, 194]), (9, [199, 0, 0, 200, 201, 202, 203, 204, 205, 0, 206, 10, 207, 11, 208, 209]), (2, [210, 211, 0, 0, 212, 213, 214, 215, 216, 217, 211, 0, 218, 211, 219, 220]), (12, [221, 12, 222, 33, 222, 0, 223, 224, 225, 222, 34, 222, 0, 0, 226, 227]), (13, [228, 13, 229, 230, 231, 15, 0, 232, 233, 24, 234, 235, 236, 0, 0, 237]), (10, [238, 130, 0, 0, 239, 14, 133, 240, 241, 130, 0, 179, 242, 243, 182, 244]), (3, [245, 185, 186, 0, 0, 0, 143, 246, 247, 185, 185, 189, 248, 249, 192, 250]), (15, [0, 251, 16, 252, 253, 254, 0, 19, 255, 251, 256, 23, 257, 254, 254, 0]), (10, [258, 130, 0, 0, 239, 17, 133, 259, 241, 130, 0, 179, 242, 260, 182, 18]), (3, [261, 185, 186, 0, 0, 0, 143, 262, 247, 185, 185, 189, 248, 263, 192, 264]), (5, [265, 266, 267, 268, 269, 0, 0, 270, 271, 266, 272, 273, 274, 275, 275, 0]), (0, [0, 0, 276, 277, 278, 279, 279, 0, 280, 20, 281, 282, 283, 279, 279, 279]), (10, [284, 130, 0, 0, 239, 21, 133, 285, 241, 130, 0, 179, 242, 286, 182, 22]), (3, [287, 185, 186, 0, 0, 0, 143, 246, 247, 185, 185, 189, 248, 288, 192, 289]), (5, [265, 266, 267, 268, 269, 0, 0, 270, 271, 266, 272, 273, 274, 275, 275, 0]), (2, [290, 291, 0, 0, 292, 293, 294, 295, 296, 297, 298, 0, 299, 293, 300, 293]), (15, [0, 251, 25, 252, 253, 254, 0, 28, 255, 251, 256, 32, 257, 254, 254, 0]), (10, [258, 130, 0, 0, 239, 26, 133, 259, 241, 130, 0, 179, 242, 260, 182, 27]), (3, [261, 185, 186, 0, 0, 0, 143, 262, 247, 185, 185, 189, 248, 263, 192, 264]), (5, [265, 266, 267, 268, 269, 0, 0, 270, 271, 266, 272, 273, 274, 275, 275, 0]), (0, [0, 0, 276, 277, 278, 279, 279, 0, 280, 29, 281, 282, 283, 279, 279, 279]), (10, [284, 130, 0, 0, 239, 30, 133, 285, 241, 130, 0, 179, 242, 286, 182, 31]), (3, [287, 185, 186, 0, 0, 0, 143, 246, 247, 185, 185, 189, 248, 288, 192, 289]), (5, [265, 266, 267, 268, 269, 0, 0, 270, 271, 266, 272, 273, 274, 275, 275, 0])]
private def br_1 : List (Nat × List Nat) := [(2, [290, 291, 0, 0, 292, 293, 294, 295, 296, 297, 298, 0, 299, 293, 293, 293]), (10, [301, 130, 0, 0, 302, 301, 133, 301, 241, 130, 0, 179, 303, 301, 182, 301]), (1, [304, 0, 0, 305, 306, 304, 307, 304, 308, 309, 0, 310, 311, 312, 313, 304]), (9, [314, 0, 0, 315, 316, 317, 203, 318, 205, 0, 319, 36, 320, 37, 208, 321]), (2, [210, 322, 0, 0, 323, 213, 214, 215, 216, 217, 322, 0, 324, 322, 219, 220]), (12, [221, 38, 222, 71, 222, 0, 223, 224, 225, 222, 72, 222, 0, 0, 226, 227]), (13, [228, 39, 229, 230, 231, 41, 0, 232, 233, 56, 234, 235, 236, 0, 0, 237]), (10, [238, 130, 0, 0, 239, 40, 133, 240, 325, 130, 0, 179, 242, 243, 182, 244]), (3, [245, 185, 186, 0, 0, 0, 143, 246, 188, 185, 185, 189, 248, 249, 192, 250]), (0, [0, 0, 42, 277, 278, 279, 279, 0, 47, 51, 281, 55, 283, 279, 279, 279]), (15, [0, 251, 43, 252, 253, 254, 0, 276, 326, 251, 256, 46, 257, 254, 254, 0]), (10, [258, 130, 0, 0, 239, 44, 133, 327, 328, 130, 0, 179, 242, 260, 182, 45]), (3, [261, 185, 186, 0, 0, 0, 143, 329, 330, 185, 185, 189, 248, 263, 192, 264]), (5, [265, 266, 267, 268, 269, 0, 0, 331, 332, 266, 272, 273, 274, 275, 275, 0]), (2, [290, 291, 0, 0, 292, 293, 294, 295, 296, 297, 298, 0, 299, 293, 300, 293]), (10, [48, 130, 0, 0, 239, 49, 133, 333, 334, 130, 0, 179, 242, 335, 182, 50]), (15, [0, 251, 258, 252, 253, 254, 0, 284, 336, 251, 256, 337, 257, 254, 254, 0]), (3, [245, 185, 186, 0, 0, 0, 143, 338, 188, 185, 185, 189, 248, 339, 192, 250]), (5, [265, 266, 267, 268, 269, 0, 0, 340, 341, 266, 272, 273, 274, 275, 275, 0]), (10, [52, 130, 0, 0, 239, 53, 133, 285, 342, 130, 0, 179, 242, 286, 182, 54]), (15, [0, 251, 258, 252, 253, 254, 0, 284, 336, 251, 256, 337, 257, 254, 254, 0]), (3, [343, 185, 186, 0, 0, 0, 143, 246, 188, 185, 185, 189, 248, 288, 192, 289]), (5, [265, 266, 267, 268, 269, 0, 0, 270, 341, 266, 272, 273, 274, 275, 275, 0]), (2, [293, 344, 0, 0, 345, 293, 346, 347, 348, 297, 349, 0, 350, 293, 351, 293]), (0, [0, 0, 57, 277, 278, 279, 279, 0, 62, 66, 281, 70, 283, 279, 279, 279]), (15, [0, 251, 58, 252, 253, 254, 0, 276, 326, 251, 256, 61, 257, 254, 254, 0]), (10, [258, 130, 0, 0, 239, 59, 133, 327, 328, 130, 0, 179, 242, 260, 182, 60]), (3, [261, 185, 186, 0, 0, 0, 143, 329, 330, 185, 185, 189, 248, 263, 192, 264]), (5, [265, 266, 267, 268, 269, 0, 0, 331, 332, 266, 272, 273, 274, 275, 275, 0]), (2, [290, 291, 0, 0, 292, 293, 294, 295, 296, 297, 298, 0, 299, 293, 293, 293]), (10, [63, 130, 0, 0, 239, 64, 133, 333, 334, 130, 0, 179, 242, 335, 182, 65]), (15, [0, 251, 258, 252, 253, 254, 0, 284, 336, 251, 256, 337, 257, 254, 254, 0])]
private def br_2 : List (Nat × List Nat) := [(3, [245, 185, 186, 0, 0, 0, 143, 338, 188, 185, 185, 189, 248, 339, 192, 250]), (5, [265, 266, 267, 268, 269, 0, 0, 340, 341, 266, 272, 273, 274, 275, 275, 0]), (10, [67, 130, 0, 0, 239, 68, 133, 285, 342, 130, 0, 179, 242, 286, 182, 69]), (15, [0, 251, 258, 252, 253, 254, 0, 284, 336, 251, 256, 337, 257, 254, 254, 0]), (3, [343, 185, 186, 0, 0, 0, 143, 246, 188, 185, 185, 189, 248, 288, 192, 289]), (5, [265, 266, 267, 268, 269, 0, 0, 270, 341, 266, 272, 273, 274, 275, 275, 0]), (2, [293, 344, 0, 0, 345, 293, 346, 347, 348, 297, 349, 0, 350, 293, 351, 293]), (10, [301, 130, 0, 0, 302, 301, 133, 301, 301, 130, 0, 179, 303, 301, 182, 301]), (1, [304, 0, 0, 305, 306, 304, 307, 304, 352, 309, 0, 310, 311, 312, 313, 304]), (9, [199, 0, 0, 200, 201, 202, 203, 204, 205, 0, 206, 74, 207, 75, 208, 209]), (2, [353, 354, 0, 0, 323, 355, 356, 357, 358, 297, 359, 0, 324, 322, 360, 361]), (15, [0, 362, 362, 252, 253, 254, 0, 76, 363, 362, 256, 80, 257, 254, 254, 0]), (0, [0, 0, 276, 277, 278, 279, 279, 0, 280, 77, 281, 282, 283, 279, 279, 279]), (3, [364, 365, 365, 0, 0, 0, 366, 367, 368, 365, 369, 78, 370, 288, 371, 79]), (2, [372, 354, 0, 0, 373, 374, 356, 374, 358, 297, 359, 0, 375, 374, 360, 374]), (5, [376, 377, 377, 268, 269, 0, 0, 378, 379, 377, 272, 380, 274, 275, 275, 0]), (2, [290, 354, 0, 0, 381, 355, 356, 295, 358, 297, 359, 0, 382, 383, 360, 361]), (9, [199, 0, 0, 200, 201, 202, 203, 204, 205, 0, 206, 82, 207, 83, 384, 209]), (2, [353, 385, 0, 0, 212, 355, 386, 357, 216, 297, 387, 0, 218, 211, 388, 361]), (14, [389, 84, 165, 166, 167, 0, 0, 390, 391, 86, 170, 171, 172, 173, 0, 392]), (10, [393, 130, 0, 0, 176, 85, 133, 394, 395, 130, 0, 179, 180, 181, 182, 396]), (3, [184, 397, 397, 0, 0, 0, 398, 187, 188, 397, 399, 400, 190, 191, 401, 193]), (2, [353, 385, 0, 0, 87, 355, 386, 357, 216, 297, 387, 0, 89, 90, 402, 361]), (12, [403, 404, 404, 88, 404, 0, 405, 406, 407, 404, 408, 409, 0, 0, 410, 411]), (10, [412, 130, 0, 0, 131, 412, 133, 412, 412, 130, 0, 179, 137, 412, 182, 412]), (4, [413, 414, 415, 414, 0, 0, 416, 417, 418, 414, 414, 419, 0, 420, 421, 422]), (12, [423, 293, 409, 293, 293, 0, 424, 425, 225, 293, 293, 426, 0, 0, 427, 428]), (1, [429, 0, 0, 430, 431, 429, 307, 429, 92, 309, 0, 432, 433, 434, 434, 429]), (7, [435, 0, 308, 436, 437, 435, 435, 0, 0, 93, 308, 308, 438, 435, 435, 435]), (0, [0, 0, 439, 440, 441, 442, 442, 0, 94, 101, 439, 439, 443, 442, 442, 442]), (8, [444, 352, 0, 445, 446, 444, 444, 444, 0, 0, 95, 447, 448, 444, 444, 444]), (15, [0, 251, 449, 450, 451, 452, 0, 280, 96, 251, 449, 449, 453, 452, 452, 0])]
private def br_3 : List (Nat × List Nat) := [(5, [97, 266, 454, 455, 456, 0, 0, 340, 99, 266, 454, 454, 457, 458, 458, 0]), (10, [336, 130, 0, 0, 459, 98, 133, 333, 460, 130, 0, 179, 461, 460, 460, 265]), (3, [462, 463, 463, 0, 0, 0, 464, 465, 188, 463, 185, 466, 467, 468, 468, 469]), (10, [336, 130, 0, 0, 470, 100, 133, 333, 334, 130, 0, 179, 471, 472, 472, 341]), (3, [462, 463, 463, 0, 0, 0, 464, 465, 188, 463, 185, 466, 473, 474, 474, 475]), (8, [444, 476, 0, 445, 446, 444, 444, 444, 0, 0, 102, 477, 448, 444, 444, 444]), (9, [478, 0, 0, 479, 480, 481, 203, 482, 205, 0, 483, 103, 484, 104, 485, 486]), (2, [487, 488, 0, 0, 489, 490, 491, 492, 216, 217, 493, 0, 494, 493, 495, 496]), (14, [164, 105, 497, 498, 499, 0, 0, 168, 169, 107, 497, 497, 500, 501, 0, 174]), (10, [175, 130, 0, 0, 502, 106, 133, 177, 178, 130, 0, 179, 503, 178, 182, 183]), (3, [504, 463, 463, 0, 0, 0, 464, 505, 188, 463, 185, 466, 506, 507, 508, 509]), (12, [510, 511, 511, 108, 511, 0, 512, 513, 225, 511, 109, 511, 0, 0, 514, 515]), (10, [516, 130, 0, 0, 517, 516, 516, 516, 516, 130, 0, 518, 519, 516, 516, 516]), (15, [0, 251, 449, 449, 449, 452, 0, 110, 113, 251, 449, 449, 449, 452, 452, 0]), (10, [284, 130, 0, 0, 239, 111, 133, 285, 342, 130, 0, 179, 242, 342, 182, 112]), (3, [520, 463, 463, 0, 0, 0, 464, 505, 188, 463, 185, 466, 248, 521, 508, 509]), (5, [265, 522, 454, 454, 454, 0, 0, 270, 341, 522, 454, 454, 454, 458, 458, 0]), (10, [336, 130, 0, 0, 239, 114, 133, 523, 342, 130, 0, 179, 242, 342, 182, 115]), (3, [462, 463, 463, 0, 0, 0, 464, 524, 188, 463, 185, 466, 248, 521, 508, 509]), (5, [265, 522, 454, 454, 454, 0, 0, 270, 341, 522, 454, 454, 454, 458, 458, 0]), (4, [413, 525, 415, 525, 0, 0, 526, 417, 418, 525, 525, 415, 0, 527, 527, 422]), (12, [423, 528, 409, 528, 528, 0, 529, 425, 225, 528, 528, 409, 0, 0, 118, 428]), (14, [530, 531, 532, 531, 533, 0, 0, 534, 535, 531, 531, 536, 537, 538, 0, 539]), (1, [540, 0, 0, 541, 431, 542, 543, 544, 545, 309, 0, 432, 433, 434, 546, 547]), (3, [141, 142, 142, 0, 0, 0, 143, 144, 145, 142, 146, 147, 148, 149, 149, 121]), (5, [548, 549, 549, 549, 550, 0, 0, 551, 552, 549, 553, 554, 555, 556, 557, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(34347, 30804), (33327, 28752), (34347, 31188), (34347, 31060), (33327, 30800), (33343, 28736), (33343, 24640), (1539, 61560), (1538, 63997), (33709, 29778), (34339, 28760), (1602, 63933), (1666, 61560), (1794, 61560), (33709, 31826), (33725, 29762), (33725, 25666), (50723, 12376), (34307, 28792), (527, 57440), (526, 57440), (1610, 63925), (654, 57440), (782, 57440), (1550, 57440), (2574, 57440), (35765, 29770), (35765, 25674), (33295, 24672), (2949, 62586), (2564, 62715), (35749, 29786)]
private def lf_1 : List (Nat × Nat) := [(2628, 62651), (2948, 62587), (2820, 62715), (52133, 13402), (35717, 29818), (2566, 57825), (2566, 61945), (2566, 61937), (2566, 62969), (2566, 61921), (1642, 31125), (1642, 30740), (2566, 28696), (2566, 28688), (1642, 31124), (1642, 30996), (2566, 29720), (622, 30736), (2566, 28672), (2566, 24576), (1642, 63893), (636, 25987), (620, 29714), (636, 25986), (636, 25858), (3586, 61949), (636, 29698), (636, 25602), (17922, 47613), (636, 58755), (909, 58466), (1546, 63989)]
private def lf_2 : List (Nat × Nat) := [(524, 58851), (908, 58467), (780, 58595), (2572, 58851), (2676, 29706), (2676, 25610), (17930, 47605), (33677, 25698), (2566, 57569), (2566, 61689), (2566, 61681), (2566, 62713), (2566, 61665), (897, 64638), (33721, 27718), (33713, 27718), (33697, 31838), (576, 64959), (896, 64639), (768, 64767), (34745, 26694), (37793, 27718), (16896, 48639), (33665, 31870), (645, 62586), (35769, 25670), (35753, 29782), (33445, 29786), (580, 62907), (644, 62587), (772, 62715), (516, 62971)]
private def lf_3 : List (Nat × Nat) := [(35769, 29766), (16900, 46587), (33413, 29818), (6805, 58474), (6676, 58859), (6740, 58795), (6804, 58475), (6932, 58603), (23060, 42475), (39573, 25706), (1642, 14741), (1642, 14356), (2566, 12312), (2566, 12304), (1642, 14740), (1642, 14612), (2566, 13336), (622, 14352), (2566, 12288), (1642, 47509), (636, 9603), (5650, 59885), (636, 9602), (1794, 63741), (5634, 59901), (636, 9218), (636, 42371), (653, 58466), (652, 58467), (1802, 63733), (5642, 59893), (2676, 9226)]
private def lf_4 : List (Nat × Nat) := [(33421, 25698), (34346, 31189), (2566, 61496), (2566, 61488), (2566, 57376), (34602, 30933), (2566, 62520), (2566, 61472), (1539, 63548), (1666, 63548), (33340, 26051), (1547, 63540), (1674, 63540), (35380, 26059), (33292, 26083), (34370, 31165), (1578, 31189), (34307, 30780), (2566, 28728), (2566, 28720), (34307, 31164), (1834, 30933), (2566, 29752), (34307, 30776), (2566, 28704), (2566, 24608), (34474, 30805), (2566, 61561), (2566, 61553), (2566, 57441), (34474, 31061), (2566, 62585)]
private def lf_5 : List (Nat × Nat) := [(33454, 30801), (2566, 61537), (1539, 63932), (33341, 26050), (33341, 25666), (1547, 63924), (35381, 25674), (33293, 25698), (519, 63544), (518, 63544), (4630, 59432), (5658, 57829), (582, 63544), (646, 63544), (774, 63544), (516, 65019), (1542, 63544), (4614, 59448), (16902, 47160), (4636, 58851), (33453, 29778), (33469, 29762), (5660, 57827), (7700, 57835), (33453, 28754), (578, 64957), (770, 64765), (514, 65021), (2562, 62973), (33469, 28738), (33469, 24642), (16898, 48637)]
private def lf_6 : List (Nat × Nat) := [(641, 64638), (33465, 27718), (33457, 27718), (33441, 31838), (640, 64639), (34489, 26694), (37537, 27718), (33409, 31870), (35513, 25670), (35497, 29782), (35513, 29766), (636, 9474), (34602, 30805), (1666, 63613), (1794, 63613), (1674, 63605), (1802, 63605), (1706, 30805), (1834, 30805), (1666, 63869), (33469, 25922), (33469, 25666), (1539, 63804), (1539, 63544), (1674, 63861), (35509, 25674), (1706, 31061), (34307, 31036), (33341, 25922), (525, 58466), (518, 63609), (4630, 59497)]
private def lf_7 : List (Nat × Nat) := [(582, 63545), (646, 63609), (774, 63609), (1542, 63609), (4614, 59513), (16902, 47225), (33469, 24898), (901, 62586), (518, 63737), (33701, 29786), (582, 63673), (900, 62587), (774, 63737), (1542, 63737), (16902, 47353), (33669, 29818), (33326, 30929), (33582, 30929), (527, 63664), (526, 63729), (590, 63665), (35381, 26058), (782, 63729), (1550, 63729), (35381, 29770), (16910, 47345), (519, 63672), (3594, 61941), (3594, 57829), (3594, 61925), (33358, 30897), (558, 30929)]
private def lf_8 : List (Nat × Nat) := [(33295, 30896), (814, 30929), (33295, 30768), (36394, 29141), (36410, 29125), (36410, 25029), (50081, 15454), (518, 63993), (582, 63929), (1542, 63993), (50085, 13402), (622, 31121), (622, 31120), (622, 30992), (622, 63889), (636, 28035), (636, 28034), (636, 27906), (636, 60803), (526, 63985), (590, 63921), (1550, 63985), (2572, 58595), (16910, 47601), (16902, 47609), (5013, 58474), (4630, 59881), (4694, 59817), (5012, 58475), (4884, 58603), (5654, 59881), (6676, 58603)]
private def lf_9 : List (Nat × Nat) := [(21014, 43497), (37781, 25706), (4636, 60899), (2965, 58474), (1562, 61925), (2580, 58603), (1626, 61861), (2964, 58475), (2836, 58603), (3610, 61925), (37797, 25690), (17946, 45541), (35733, 25706), (7061, 58474), (5722, 57765), (7060, 58475), (7706, 57829), (22042, 8645), (39829, 25706), (3588, 57571), (3588, 61691), (33709, 28754), (33709, 30802), (33725, 28738), (33725, 24642), (770, 57569), (770, 61689), (770, 61681), (770, 61665), (770, 64637), (770, 61561), (770, 61553)]
private def lf_10 : List (Nat × Nat) := [(770, 57441), (770, 61537), (3590, 57825), (3590, 61945), (3590, 61937), (33453, 31058), (3590, 61921), (770, 64572), (770, 61496), (770, 61488), (770, 57376), (770, 61472), (770, 31804), (770, 28728), (770, 28720), (770, 28704), (770, 24608), (685, 30034), (701, 25922), (701, 30018), (527, 58656), (526, 58849), (590, 58785), (654, 58721), (2574, 58849), (2741, 30026), (2741, 25930), (33358, 26017), (812, 29907), (828, 29891), (828, 25795), (2868, 29899)]
private def lf_11 : List (Nat × Nat) := [(2868, 25803), (33295, 25888), (33341, 24898), (33325, 31058), (513, 64894), (33337, 27974), (33329, 27974), (33313, 32094), (640, 64895), (34345, 31062), (37409, 27974), (49697, 15710), (33281, 32126), (517, 62842), (518, 62969), (35369, 30038), (33317, 30042), (582, 62905), (644, 62843), (35385, 25926), (35385, 30022), (49701, 13658), (33285, 30074), (770, 31772), (770, 28696), (770, 28688), (770, 28672), (770, 24576), (620, 29970), (636, 29954), (525, 58722), (652, 58723)]
private def lf_12 : List (Nat × Nat) := [(2676, 29962), (2676, 25866), (16910, 42465), (33293, 25954), (6677, 58730), (6678, 58857), (6742, 58793), (6804, 58731), (23062, 42473), (39445, 25962), (4638, 58849), (33325, 30034), (4638, 60897), (33341, 30018), (527, 58784), (35381, 25930), (558, 58817), (1666, 63804), (654, 58656), (1562, 63973), (1626, 63909), (39845, 25690), (5658, 59877), (5722, 59813), (1658, 27013), (22042, 10693), (1658, 26628), (622, 28688), (1658, 27012), (1658, 26884), (638, 26624), (638, 28672)]
private def lf_13 : List (Nat × Nat) := [(638, 24576), (1658, 59781), (515, 64636), (33323, 31828), (33315, 31836), (578, 63933), (642, 64636), (770, 64636), (49699, 15452), (33283, 31868), (575, 57408), (558, 57408), (574, 57408), (702, 57408), (830, 57408), (1598, 57408), (2622, 57408), (4670, 57408), (33295, 24608), (16958, 41024)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 122 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 122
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 6 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 6 9

private def g_s2 : Graph := extend g_s1 11 1

private def g_s3 : Graph := extend g_s2 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 6 (extend g_s3 14 1) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 14 9

private def g_s5 : Graph := extend g_s4 7 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 10 (extend g_s5 9 11) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 9 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 12 (extend g_s6 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 33 (extend g_s6 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 34 (extend g_s6 12 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6805) (b := 58474) sub' (by decide)
  · exact sound deg 6 12 _ sub' cert_4
  · exact good_sound (a := 6676) (b := 58859) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_5
  · exact good_sound (a := 6676) (b := 58859) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6740) (b := 58795) sub' (by decide)
  · exact good_sound (a := 6804) (b := 58475) sub' (by decide)
  · exact good_sound (a := 6932) (b := 58603) sub' (by decide)
  · exact good_sound (a := 6676) (b := 58859) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_6
  · exact good_sound (a := 6676) (b := 58859) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 23060) (b := 42475) sub' (by decide)
  · exact good_sound (a := 39573) (b := 25706) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 64638) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33721) (b := 27718) sub' (by decide)
  · exact good_sound (a := 33713) (b := 27718) sub' (by decide)
  · exact good_sound (a := 33697) (b := 31838) sub' (by decide)
  · exact good_sound (a := 576) (b := 64959) sub' (by decide)
  · exact good_sound (a := 896) (b := 64639) sub' (by decide)
  · exact good_sound (a := 768) (b := 64767) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 34745) (b := 26694) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_3
  · exact good_sound (a := 37793) (b := 27718) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 16896) (b := 48639) sub' (by decide)
  · exact good_sound (a := 33665) (b := 31870) sub' (by decide)

private def g_s7 : Graph := extend g_s4 7 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 36 (extend g_s7 9 11) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 9 13

private def g_s9 : Graph := extend g_s8 12 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 39 (extend g_s9 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 41 (extend g_s9 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 56 (extend g_s9 13 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1642) (b := 14741) sub' (by decide)
  · exact sound deg 3 39 _ sub' cert_8
  · exact good_sound (a := 1642) (b := 14356) sub' (by decide)
  · exact good_sound (a := 2566) (b := 12312) sub' (by decide)
  · exact good_sound (a := 2566) (b := 12304) sub' (by decide)
  · exact sound deg 5 41 _ sub' cert_9
  · exact absurd (by decide) hn
  · exact good_sound (a := 1642) (b := 14740) sub' (by decide)
  · exact good_sound (a := 1642) (b := 14612) sub' (by decide)
  · exact sound deg 5 56 _ sub' cert_10
  · exact good_sound (a := 2566) (b := 13336) sub' (by decide)
  · exact good_sound (a := 622) (b := 14352) sub' (by decide)
  · exact good_sound (a := 2566) (b := 12288) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1642) (b := 47509) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 71 (extend g_s8 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 72 (extend g_s8 12 10) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6805) (b := 58474) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 6676) (b := 58859) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_11
  · exact good_sound (a := 6676) (b := 58859) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6740) (b := 58795) sub' (by decide)
  · exact good_sound (a := 6804) (b := 58475) sub' (by decide)
  · exact good_sound (a := 6932) (b := 58603) sub' (by decide)
  · exact good_sound (a := 6676) (b := 58859) sub' (by decide)
  · exact sound deg 2 72 _ sub' cert_12
  · exact good_sound (a := 6676) (b := 58859) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 23060) (b := 42475) sub' (by decide)
  · exact good_sound (a := 39573) (b := 25706) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 641) (b := 64638) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33465) (b := 27718) sub' (by decide)
  · exact good_sound (a := 33457) (b := 27718) sub' (by decide)
  · exact good_sound (a := 33441) (b := 31838) sub' (by decide)
  · exact good_sound (a := 576) (b := 64959) sub' (by decide)
  · exact good_sound (a := 640) (b := 64639) sub' (by decide)
  · exact good_sound (a := 768) (b := 64767) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 34489) (b := 26694) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_7
  · exact good_sound (a := 37537) (b := 27718) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 16896) (b := 48639) sub' (by decide)
  · exact good_sound (a := 33409) (b := 31870) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 73 (extend g_s4 7 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2566) (b := 57569) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 2566) (b := 61689) sub' (by decide)
  · exact good_sound (a := 2566) (b := 61681) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57569) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57569) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 2566) (b := 62713) sub' (by decide)
  · exact sound deg 6 73 _ sub' cert_13
  · exact good_sound (a := 2566) (b := 61665) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57569) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57569) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57569) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1642) (b := 31125) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_2
  · exact good_sound (a := 1642) (b := 30740) sub' (by decide)
  · exact good_sound (a := 2566) (b := 28696) sub' (by decide)
  · exact good_sound (a := 2566) (b := 28688) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1642) (b := 31124) sub' (by decide)
  · exact good_sound (a := 1642) (b := 30996) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 2566) (b := 29720) sub' (by decide)
  · exact good_sound (a := 622) (b := 30736) sub' (by decide)
  · exact good_sound (a := 2566) (b := 28672) sub' (by decide)
  · exact good_sound (a := 2566) (b := 24576) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 1642) (b := 63893) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 81 (extend g_s2 8 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2566) (b := 57825) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 2566) (b := 61945) sub' (by decide)
  · exact good_sound (a := 2566) (b := 61937) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57825) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57825) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57825) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2566) (b := 62969) sub' (by decide)
  · exact sound deg 6 81 _ sub' cert_14
  · exact good_sound (a := 2566) (b := 61921) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57825) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57825) sub' (by decide)
  · exact good_sound (a := 2566) (b := 57825) sub' (by decide)

private def g_s10 : Graph := extend g_s1 11 10

private def g_s11 : Graph := extend g_s10 1 8

private def g_s12 : Graph := extend g_s11 7 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 94 (extend g_s12 0 8) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 0 9

private def g_s14 : Graph := extend g_s13 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 103 (extend g_s14 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 104 (extend g_s14 9 13) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 513) (b := 64894) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33337) (b := 27974) sub' (by decide)
  · exact good_sound (a := 33329) (b := 27974) sub' (by decide)
  · exact good_sound (a := 33313) (b := 32094) sub' (by decide)
  · exact good_sound (a := 576) (b := 64959) sub' (by decide)
  · exact good_sound (a := 640) (b := 64895) sub' (by decide)
  · exact good_sound (a := 768) (b := 64767) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 34345) (b := 31062) sub' (by decide)
  · exact sound deg 2 103 _ sub' cert_16
  · exact good_sound (a := 37409) (b := 27974) sub' (by decide)
  · exact sound deg 6 104 _ sub' cert_17
  · exact good_sound (a := 49697) (b := 15710) sub' (by decide)
  · exact good_sound (a := 33281) (b := 32126) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3590) (b := 57825) sub' (by decide)
  · exact good_sound (a := 33341) (b := 24898) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3590) (b := 61945) sub' (by decide)
  · exact good_sound (a := 3590) (b := 61937) sub' (by decide)
  · exact good_sound (a := 3590) (b := 57825) sub' (by decide)
  · exact good_sound (a := 3590) (b := 57825) sub' (by decide)
  · exact good_sound (a := 3590) (b := 57825) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 33325) (b := 31058) sub' (by decide)
  · exact good_sound (a := 3590) (b := 61921) sub' (by decide)
  · exact good_sound (a := 3590) (b := 57825) sub' (by decide)
  · exact good_sound (a := 3590) (b := 57825) sub' (by decide)
  · exact good_sound (a := 3590) (b := 57825) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 770) (b := 64637) sub' (by decide)
  · exact good_sound (a := 770) (b := 61561) sub' (by decide)
  · exact good_sound (a := 770) (b := 61553) sub' (by decide)
  · exact good_sound (a := 770) (b := 57441) sub' (by decide)
  · exact good_sound (a := 770) (b := 57441) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 94 _ sub' cert_15
  · exact node_13 deg sub'
  · exact good_sound (a := 770) (b := 64637) sub' (by decide)
  · exact good_sound (a := 770) (b := 64637) sub' (by decide)
  · exact good_sound (a := 770) (b := 61537) sub' (by decide)
  · exact good_sound (a := 770) (b := 57441) sub' (by decide)
  · exact good_sound (a := 770) (b := 57441) sub' (by decide)
  · exact good_sound (a := 770) (b := 57441) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 770) (b := 57569) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 770) (b := 64765) sub' (by decide)
  · exact good_sound (a := 770) (b := 61689) sub' (by decide)
  · exact good_sound (a := 770) (b := 61681) sub' (by decide)
  · exact good_sound (a := 770) (b := 57569) sub' (by decide)
  · exact good_sound (a := 770) (b := 57569) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 770) (b := 64765) sub' (by decide)
  · exact good_sound (a := 770) (b := 64765) sub' (by decide)
  · exact good_sound (a := 770) (b := 61665) sub' (by decide)
  · exact good_sound (a := 770) (b := 57569) sub' (by decide)
  · exact good_sound (a := 770) (b := 57569) sub' (by decide)
  · exact good_sound (a := 770) (b := 57569) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3588) (b := 57571) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3588) (b := 61691) sub' (by decide)
  · exact good_sound (a := 33709) (b := 28754) sub' (by decide)
  · exact good_sound (a := 3588) (b := 57571) sub' (by decide)
  · exact good_sound (a := 578) (b := 64957) sub' (by decide)
  · exact good_sound (a := 3588) (b := 57571) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 514) (b := 65021) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 33709) (b := 30802) sub' (by decide)
  · exact good_sound (a := 33725) (b := 28738) sub' (by decide)
  · exact good_sound (a := 33725) (b := 24642) sub' (by decide)
  · exact good_sound (a := 33725) (b := 24642) sub' (by decide)
  · exact good_sound (a := 3588) (b := 57571) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 116 (extend g_s1 11 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 117 (extend g_s1 11 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2949) (b := 62586) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2564) (b := 62715) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 35749) (b := 29786) sub' (by decide)
  · exact good_sound (a := 2628) (b := 62651) sub' (by decide)
  · exact good_sound (a := 2948) (b := 62587) sub' (by decide)
  · exact good_sound (a := 2820) (b := 62715) sub' (by decide)
  · exact good_sound (a := 2564) (b := 62715) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 116 _ sub' cert_18
  · exact sound deg 3 117 _ sub' cert_19
  · exact good_sound (a := 52133) (b := 13402) sub' (by decide)
  · exact good_sound (a := 35717) (b := 29818) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 119 (extend g_0 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 120 (extend g_0 6 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 34347) (b := 30804) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 33327) (b := 28752) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact good_sound (a := 34347) (b := 31188) sub' (by decide)
  · exact good_sound (a := 34347) (b := 31060) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 2 119 _ sub' cert_20
  · exact good_sound (a := 33327) (b := 30800) sub' (by decide)
  · exact good_sound (a := 33343) (b := 28736) sub' (by decide)
  · exact good_sound (a := 33343) (b := 24640) sub' (by decide)
  · exact good_sound (a := 33343) (b := 24640) sub' (by decide)
  · exact sound deg 3 120 _ sub' cert_21

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29890

theorem PEqualNP.Outside.L_lib_29890 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [6, 15], [0, 1], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 13], [6, 14], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 9 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29890.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
