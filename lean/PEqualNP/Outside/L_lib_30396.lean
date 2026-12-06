import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30396

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [2, 13], [3, 14], [4, 5], [5, 15], [6, 16], [7, 8], [8, 9], [9, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [9, 10]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 16 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 18).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 18) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 18) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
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
  a.testBit 3 && b.testBit 16 && closed g a && closed g b &&
    (List.range 18).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 18, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 16 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [111, 1, 111, 35, 111, 0, 0, 111, 37, 111, 65, 111, 111, 89, 111, 0, 111, 93]), (14, [112, 2, 112, 0, 0, 113, 114, 112, 114, 112, 114, 112, 112, 20, 0, 34, 112, 114]), (2, [115, 3, 0, 0, 9, 116, 117, 115, 117, 115, 117, 115, 115, 15, 0, 19, 115, 117]), (10, [0, 0, 4, 118, 118, 118, 118, 119, 118, 119, 0, 6, 8, 120, 121, 122, 119, 118]), (5, [123, 124, 5, 125, 126, 0, 0, 127, 128, 129, 130, 131, 132, 133, 134, 135, 0, 136]), (13, [137, 137, 0, 0, 138, 139, 137, 137, 137, 137, 137, 137, 137, 0, 140, 141, 137, 137]), (5, [142, 124, 7, 125, 126, 0, 0, 143, 128, 144, 130, 131, 132, 133, 134, 135, 0, 136]), (13, [137, 137, 0, 0, 138, 145, 137, 137, 137, 137, 137, 137, 137, 0, 140, 141, 137, 137]), (12, [146, 0, 0, 147, 147, 147, 147, 146, 147, 146, 147, 146, 0, 148, 149, 150, 146, 147]), (10, [0, 0, 10, 118, 118, 118, 118, 119, 118, 119, 0, 12, 14, 120, 151, 122, 119, 118]), (5, [123, 124, 11, 125, 126, 0, 0, 127, 128, 129, 130, 131, 132, 133, 152, 135, 0, 136]), (13, [137, 137, 0, 0, 138, 139, 137, 137, 137, 137, 137, 137, 137, 0, 140, 141, 137, 137]), (5, [142, 124, 13, 125, 126, 0, 0, 143, 128, 144, 130, 131, 132, 133, 152, 135, 0, 136]), (13, [137, 137, 0, 0, 138, 145, 137, 137, 137, 137, 137, 137, 137, 0, 140, 141, 137, 137]), (12, [146, 0, 0, 147, 147, 147, 147, 146, 147, 146, 147, 146, 0, 148, 153, 150, 146, 147]), (10, [0, 0, 16, 118, 118, 118, 118, 119, 118, 119, 0, 17, 18, 120, 121, 122, 119, 118]), (1, [154, 0, 0, 155, 155, 155, 155, 154, 155, 154, 155, 154, 154, 0, 156, 157, 154, 155]), (1, [158, 0, 0, 155, 155, 155, 155, 158, 155, 158, 155, 159, 160, 0, 161, 162, 158, 155]), (1, [163, 0, 0, 155, 155, 155, 155, 163, 155, 163, 155, 159, 160, 0, 161, 162, 163, 155]), (4, [164, 165, 164, 166, 0, 0, 167, 164, 168, 164, 169, 170, 171, 172, 173, 0, 164, 174]), (2, [115, 21, 0, 0, 25, 116, 117, 115, 117, 115, 117, 115, 115, 29, 0, 33, 115, 117]), (10, [0, 0, 22, 118, 118, 118, 118, 119, 118, 119, 0, 23, 24, 175, 121, 122, 119, 118]), (1, [154, 0, 0, 176, 176, 176, 176, 154, 176, 154, 176, 154, 154, 0, 177, 157, 154, 176]), (1, [158, 0, 0, 176, 176, 176, 176, 158, 176, 158, 176, 178, 179, 0, 180, 181, 158, 176]), (1, [163, 0, 0, 176, 176, 176, 176, 163, 176, 163, 176, 178, 179, 0, 182, 181, 163, 176]), (10, [0, 0, 26, 118, 118, 118, 118, 119, 118, 119, 0, 27, 28, 183, 151, 122, 119, 118]), (1, [154, 0, 0, 176, 176, 176, 176, 154, 176, 154, 176, 154, 154, 0, 177, 157, 154, 176]), (1, [158, 0, 0, 176, 176, 176, 176, 158, 176, 158, 176, 178, 179, 0, 180, 181, 158, 176]), (1, [163, 0, 0, 176, 176, 176, 176, 163, 176, 163, 176, 178, 179, 0, 182, 181, 163, 176]), (10, [0, 0, 30, 118, 118, 118, 118, 119, 118, 119, 0, 31, 32, 183, 121, 122, 119, 118]), (1, [154, 0, 0, 176, 176, 176, 176, 154, 176, 154, 176, 154, 154, 0, 161, 157, 154, 176]), (1, [158, 0, 0, 176, 176, 176, 176, 158, 176, 158, 176, 178, 179, 0, 161, 181, 158, 176])]
private def br_1 : List (Nat × List Nat) := [(1, [163, 0, 0, 176, 176, 176, 176, 163, 176, 163, 176, 178, 179, 0, 161, 181, 163, 176]), (4, [164, 165, 164, 166, 0, 0, 167, 164, 168, 164, 169, 170, 171, 184, 173, 0, 164, 174]), (4, [164, 185, 164, 166, 0, 0, 186, 164, 187, 164, 188, 189, 190, 172, 164, 0, 164, 191]), (14, [192, 192, 192, 0, 0, 193, 192, 192, 192, 192, 192, 192, 192, 192, 0, 36, 192, 192]), (4, [164, 185, 164, 166, 0, 0, 186, 164, 187, 164, 188, 189, 190, 172, 164, 0, 164, 191]), (6, [38, 194, 43, 195, 45, 196, 0, 0, 0, 46, 197, 198, 199, 200, 61, 62, 201, 202]), (13, [39, 203, 0, 0, 204, 205, 42, 203, 203, 203, 203, 206, 207, 0, 208, 209, 203, 203]), (5, [40, 124, 137, 125, 210, 0, 0, 211, 212, 213, 130, 214, 215, 216, 217, 218, 0, 219]), (10, [0, 0, 220, 221, 221, 221, 222, 222, 222, 222, 0, 223, 224, 41, 225, 226, 222, 222]), (1, [227, 0, 0, 228, 229, 230, 231, 231, 231, 231, 231, 232, 233, 0, 234, 235, 231, 231]), (5, [236, 124, 137, 125, 210, 0, 0, 237, 212, 238, 130, 214, 215, 216, 217, 218, 0, 219]), (13, [239, 239, 0, 0, 240, 241, 44, 239, 239, 239, 239, 239, 239, 0, 242, 243, 239, 239]), (5, [236, 124, 137, 125, 210, 0, 0, 237, 244, 238, 245, 214, 215, 216, 217, 218, 0, 246]), (14, [247, 247, 247, 0, 0, 248, 249, 247, 247, 247, 247, 247, 247, 247, 0, 250, 247, 247]), (13, [47, 251, 0, 0, 252, 253, 52, 251, 251, 53, 251, 254, 255, 0, 256, 257, 251, 251]), (5, [48, 124, 137, 125, 210, 0, 0, 258, 128, 49, 130, 214, 215, 216, 217, 218, 0, 136]), (9, [0, 259, 260, 261, 261, 261, 262, 262, 262, 0, 0, 263, 264, 265, 266, 267, 262, 262]), (10, [0, 0, 220, 221, 221, 221, 221, 268, 221, 50, 0, 223, 224, 51, 225, 269, 268, 221]), (17, [270, 271, 272, 273, 273, 273, 273, 274, 273, 0, 0, 275, 276, 277, 278, 279, 274, 0]), (1, [227, 0, 0, 280, 281, 282, 283, 227, 284, 227, 284, 227, 227, 0, 285, 286, 227, 284]), (5, [236, 124, 137, 125, 210, 0, 0, 237, 128, 238, 130, 214, 215, 216, 217, 218, 0, 136]), (5, [236, 124, 137, 125, 210, 0, 0, 258, 128, 54, 130, 214, 215, 216, 217, 218, 0, 136]), (3, [287, 288, 289, 0, 0, 0, 290, 291, 292, 55, 293, 294, 295, 296, 297, 298, 58, 299]), (10, [0, 0, 220, 221, 221, 221, 221, 268, 221, 56, 0, 223, 224, 57, 225, 269, 268, 221]), (17, [300, 271, 272, 273, 273, 273, 273, 274, 273, 0, 0, 275, 276, 277, 278, 279, 274, 0]), (1, [227, 0, 0, 280, 281, 282, 283, 227, 284, 227, 284, 227, 227, 0, 285, 286, 227, 284]), (10, [0, 0, 220, 221, 221, 221, 221, 268, 221, 59, 0, 223, 224, 60, 225, 269, 268, 221]), (17, [300, 271, 272, 273, 273, 273, 273, 274, 273, 0, 0, 275, 276, 277, 278, 279, 274, 0]), (1, [227, 0, 0, 280, 281, 282, 283, 227, 284, 227, 284, 227, 227, 0, 285, 286, 227, 284]), (2, [301, 301, 0, 0, 302, 303, 304, 301, 301, 301, 301, 301, 301, 301, 0, 305, 301, 301]), (3, [306, 307, 308, 0, 0, 0, 309, 310, 311, 312, 313, 314, 315, 296, 316, 309, 63, 317]), (4, [318, 319, 320, 321, 0, 0, 64, 322, 323, 324, 325, 326, 327, 328, 329, 0, 330, 331])]
private def br_2 : List (Nat × List Nat) := [(5, [332, 333, 334, 125, 335, 0, 0, 336, 337, 338, 339, 340, 341, 342, 343, 344, 0, 345]), (14, [112, 66, 112, 0, 0, 346, 347, 112, 347, 112, 70, 112, 112, 83, 0, 88, 112, 347]), (17, [67, 348, 68, 349, 349, 349, 349, 350, 349, 0, 0, 351, 352, 353, 69, 354, 350, 0]), (10, [0, 0, 355, 118, 118, 118, 118, 270, 118, 270, 0, 356, 357, 120, 358, 359, 270, 118]), (12, [360, 0, 0, 361, 361, 362, 363, 360, 363, 360, 360, 360, 0, 364, 365, 366, 360, 363]), (2, [367, 367, 0, 0, 368, 369, 370, 367, 370, 367, 367, 367, 367, 367, 0, 371, 367, 370]), (17, [71, 372, 79, 349, 349, 349, 349, 350, 349, 0, 0, 373, 374, 353, 82, 354, 350, 0]), (12, [375, 0, 0, 375, 375, 375, 375, 146, 375, 146, 72, 376, 0, 377, 78, 378, 146, 375]), (5, [73, 379, 380, 125, 126, 0, 0, 381, 128, 382, 130, 383, 384, 133, 385, 135, 0, 136]), (9, [0, 386, 387, 74, 388, 389, 262, 262, 262, 0, 0, 390, 391, 392, 393, 267, 262, 262]), (7, [394, 394, 394, 75, 395, 396, 397, 0, 0, 0, 394, 394, 394, 394, 394, 398, 397, 399]), (13, [76, 236, 0, 0, 400, 401, 236, 236, 236, 236, 236, 402, 403, 0, 404, 405, 236, 236]), (10, [0, 0, 406, 221, 221, 221, 222, 222, 222, 222, 0, 407, 408, 77, 409, 226, 222, 222]), (1, [410, 0, 0, 410, 410, 410, 231, 231, 231, 231, 231, 410, 233, 0, 411, 235, 231, 231]), (2, [115, 412, 0, 0, 413, 414, 370, 412, 370, 412, 412, 415, 115, 412, 0, 416, 412, 370]), (5, [417, 418, 80, 125, 126, 0, 0, 419, 128, 420, 421, 422, 384, 133, 81, 135, 0, 136]), (13, [137, 137, 0, 0, 138, 423, 137, 137, 137, 137, 137, 137, 137, 0, 140, 141, 137, 137]), (2, [134, 134, 0, 0, 152, 424, 134, 134, 134, 134, 134, 134, 134, 134, 0, 425, 134, 134]), (2, [367, 367, 0, 0, 368, 369, 370, 367, 370, 367, 367, 367, 367, 367, 0, 371, 367, 370]), (17, [84, 348, 86, 349, 349, 349, 349, 350, 349, 0, 0, 351, 352, 426, 87, 354, 350, 0]), (1, [85, 0, 0, 176, 176, 176, 176, 427, 176, 427, 427, 428, 429, 0, 430, 431, 427, 176]), (10, [0, 0, 432, 118, 118, 118, 118, 433, 118, 433, 0, 434, 435, 432, 432, 436, 433, 118]), (1, [437, 0, 0, 176, 176, 176, 176, 437, 176, 437, 437, 437, 437, 0, 438, 439, 437, 176]), (2, [367, 367, 0, 0, 368, 369, 370, 367, 370, 367, 367, 367, 367, 367, 0, 371, 367, 370]), (4, [164, 185, 164, 166, 0, 0, 186, 164, 187, 164, 188, 189, 190, 172, 164, 0, 164, 191]), (14, [112, 440, 112, 0, 0, 441, 440, 112, 440, 112, 440, 112, 112, 90, 0, 92, 112, 440]), (1, [442, 0, 0, 176, 176, 176, 176, 442, 176, 442, 176, 178, 179, 0, 91, 181, 442, 176]), (2, [115, 443, 0, 0, 444, 445, 443, 115, 443, 115, 443, 115, 115, 161, 0, 446, 115, 443]), (4, [164, 185, 164, 166, 0, 0, 186, 164, 187, 164, 188, 189, 190, 172, 164, 0, 164, 191]), (8, [94, 447, 101, 448, 106, 449, 450, 450, 0, 0, 451, 452, 453, 454, 107, 108, 450, 0]), (9, [0, 95, 455, 99, 456, 457, 458, 459, 458, 0, 0, 460, 461, 100, 462, 463, 459, 464]), (13, [96, 465, 0, 0, 466, 467, 468, 465, 468, 465, 465, 469, 470, 0, 471, 472, 465, 473])]
private def br_3 : List (Nat × List Nat) := [(5, [97, 124, 137, 125, 210, 0, 0, 474, 128, 475, 130, 214, 215, 216, 217, 218, 0, 476]), (10, [0, 0, 220, 221, 221, 221, 222, 222, 222, 222, 0, 223, 224, 98, 225, 226, 222, 222]), (1, [227, 0, 0, 228, 229, 477, 231, 231, 231, 231, 231, 232, 233, 0, 234, 235, 231, 231]), (13, [478, 465, 0, 0, 466, 467, 478, 465, 478, 465, 465, 469, 470, 0, 471, 472, 465, 473]), (1, [479, 0, 0, 480, 481, 477, 479, 482, 479, 482, 482, 483, 484, 0, 485, 486, 482, 487]), (12, [488, 0, 0, 102, 489, 490, 491, 488, 491, 488, 488, 488, 0, 105, 492, 493, 488, 494]), (13, [495, 495, 0, 0, 496, 497, 103, 495, 104, 495, 495, 495, 495, 0, 498, 499, 495, 500]), (5, [501, 124, 137, 125, 210, 0, 0, 502, 503, 504, 505, 214, 506, 216, 217, 218, 0, 507]), (5, [501, 124, 137, 125, 210, 0, 0, 502, 128, 504, 505, 214, 506, 216, 217, 218, 0, 507]), (13, [495, 495, 0, 0, 496, 497, 508, 495, 508, 495, 495, 495, 495, 0, 498, 499, 495, 500]), (14, [509, 509, 509, 0, 0, 510, 511, 509, 511, 509, 509, 509, 509, 509, 0, 512, 509, 513]), (2, [514, 514, 0, 0, 515, 516, 517, 514, 517, 514, 514, 514, 514, 514, 0, 518, 514, 519]), (3, [520, 521, 522, 0, 0, 0, 523, 524, 523, 525, 526, 527, 528, 296, 529, 523, 109, 530]), (5, [531, 532, 533, 125, 534, 0, 0, 535, 128, 536, 537, 538, 539, 540, 541, 110, 0, 542]), (4, [543, 544, 545, 546, 0, 0, 344, 547, 344, 548, 549, 550, 551, 552, 553, 0, 344, 554])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(140650, 121493), (140666, 88709), (40986, 221157), (40986, 221125), (140666, 72325), (40986, 204773), (40986, 204741), (132472, 96903), (32798, 198592), (140664, 88711), (148856, 80519), (165240, 96903), (10283, 247764), (8234, 253909), (40, 262103), (56, 229319), (10923, 247124), (140586, 121557), (10795, 247252), (9258, 252885), (10282, 251861), (12330, 249813), (8248, 221127), (16440, 212935), (32824, 229319), (140330, 121813), (60, 212931), (44, 245715), (165212, 80547), (60, 229315), (60, 245699), (12331, 249812)]
private def lf_1 : List (Nat × Nat) := [(12971, 249172), (12843, 249300), (167260, 78499), (132478, 72321), (136568, 92807), (144760, 84615), (152952, 76423), (169336, 92807), (148840, 113303), (16424, 245719), (152936, 109207), (132476, 72323), (132474, 80517), (132476, 88707), (132476, 105091), (134524, 70275), (134522, 78469), (136570, 76421), (148858, 80517), (165242, 80517), (136572, 68227), (140650, 88725), (8218, 237541), (24, 262119), (140634, 105125), (140570, 105189), (9242, 236517), (10266, 235493), (12314, 233445), (8216, 253927), (16408, 245735), (140314, 105445)]
private def lf_2 : List (Nat × Nat) := [(140664, 72327), (132474, 96901), (132460, 121491), (134522, 94853), (136570, 92805), (134508, 119443), (165242, 96901), (136556, 117395), (140648, 121495), (8216, 237543), (8218, 253925), (140634, 121509), (140570, 121573), (9242, 252901), (10266, 251877), (12314, 249829), (140314, 121829), (32792, 229319), (32792, 229351), (8298, 253845), (104, 262039), (35613, 65632), (9322, 252821), (10346, 251797), (12394, 249749), (8296, 253847), (35613, 65600), (140394, 121749), (2173, 206722), (2157, 239506), (34909, 206754), (4221, 208770)]
private def lf_3 : List (Nat × Nat) := [(2173, 210818), (2157, 255890), (2173, 239490), (56, 212931), (10154, 120917), (10026, 120917), (9770, 120917), (2108, 210883), (4156, 208835), (8232, 253911), (16440, 212931), (32824, 212931), (140842, 120917), (132476, 80515), (132472, 80515), (2109, 198592), (134524, 78467), (136572, 76419), (148856, 80515), (2109, 231360), (140664, 72323), (2091, 255956), (2093, 231378), (34909, 198562), (2109, 198594), (4157, 200642), (2109, 202690), (2093, 247762), (2109, 231362), (2109, 206786), (2749, 206146), (2621, 206274)]
private def lf_4 : List (Nat × Nat) := [(124, 212867), (108, 245651), (32860, 212899), (108, 262035), (124, 245635), (11051, 114772), (11307, 114772), (141867, 114772), (120, 229255), (32856, 229287), (173338, 88773), (120, 262023), (2685, 206210), (2669, 238994), (35421, 206242), (4733, 208258), (2685, 210306), (2669, 255378), (2685, 238978), (140714, 121429), (8810, 253333), (636, 212355), (632, 212355), (2109, 197568), (2684, 210307), (4732, 208259), (8808, 253335), (17016, 212355), (2109, 230336), (2685, 198016), (165240, 80515), (133501, 67200)]
private def lf_5 : List (Nat × Nat) := [(131454, 67200), (131452, 81539), (131448, 81539), (1656, 196992), (133500, 79491), (135548, 77443), (139640, 67200), (147832, 81539), (164216, 81539), (2667, 255380), (2669, 230802), (173400, 72355), (2621, 198082), (2685, 198018), (2669, 247186), (2685, 230786), (2061, 206786), (8202, 253941), (12, 212931), (140618, 121525), (140682, 121461), (140554, 121589), (9226, 252917), (2060, 210883), (4108, 208835), (8200, 253943), (16392, 212931), (173386, 88757), (140298, 121845), (133501, 75394), (16504, 212871), (16488, 245655)]
private def lf_6 : List (Nat × Nat) := [(49240, 212903), (173338, 72389), (16504, 245639), (2061, 98400), (14, 98400), (12, 98400), (32840, 229303), (2957, 98400), (2829, 98400), (2573, 98400), (3085, 98400), (2060, 98400), (4108, 98400), (16392, 98400), (133645, 98400), (2077, 98400), (30, 98400), (28, 98400), (24, 98400), (2973, 98400), (2845, 98400), (2589, 98400), (3101, 98400), (2076, 98400), (4124, 98400), (8216, 98400), (16408, 98400), (32872, 229271), (133661, 98400), (2109, 98368), (62, 98368), (60, 98368)]
private def lf_7 : List (Nat × Nat) := [(56, 98368), (3005, 98368), (2877, 98368), (2621, 98368), (3133, 98368), (2108, 98368), (4156, 98368), (8248, 98368), (16440, 98368), (32808, 229335), (133693, 98368), (173402, 88741), (42010, 220101), (139626, 122517), (131448, 97927), (35869, 197056), (141674, 120469), (143722, 118421), (139640, 89735), (164216, 97927), (141675, 116372), (143723, 118420), (141675, 120468), (133485, 116368), (133501, 99968), (131452, 73345), (37913, 221638), (164188, 73377), (33822, 203713), (48153, 213446), (131436, 122513), (131452, 106113)]
private def lf_8 : List (Nat × Nat) := [(147832, 81543), (147816, 114327), (180568, 81575), (42010, 203717), (147832, 114311), (139642, 89733), (141690, 87685), (143738, 85637), (135545, 91782), (137593, 91782), (145785, 83590), (170361, 91782), (62, 204737), (60, 204737), (9898, 252245), (9770, 252373), (2108, 202689), (12346, 217029), (16440, 204737), (7209, 254934), (10283, 246740), (2093, 230352), (166237, 66208), (5161, 256982), (10283, 250836), (7209, 254932), (2093, 246736), (888, 97415), (2093, 98512), (33624, 97447), (2109, 65728), (2109, 98496)]
private def lf_9 : List (Nat × Nat) := [(888, 228487), (2093, 239570), (166237, 75426), (4157, 208834), (2109, 210882), (2109, 223170), (2109, 239554), (10299, 214980), (12347, 217028), (2109, 202688), (2109, 214976), (2107, 223172), (2109, 214978), (153977, 75398), (153961, 108182), (186713, 75430), (151929, 77446), (153977, 108166), (10283, 246228), (8250, 221125), (10923, 246100), (10795, 246228), (11307, 246228), (10298, 219077), (164188, 81571), (173402, 72357), (16440, 245703), (139624, 122519), (133501, 67202), (135549, 69250), (133501, 71298), (133485, 116370)]
private def lf_10 : List (Nat × Nat) := [(133501, 99970), (133499, 91780), (133499, 67200), (135547, 93828), (133499, 95876), (133499, 99968), (131452, 73347), (131436, 122515), (131452, 106115), (40984, 221127), (40984, 221159), (40984, 204739), (40984, 204743), (148842, 113301), (40984, 204775), (148858, 113285), (8554, 253589), (360, 261783), (166429, 66016), (166429, 65984), (9578, 252565), (10602, 251541), (12650, 249493), (8552, 253591), (10603, 246420), (2413, 230032), (35165, 66208), (166941, 66496), (2429, 66176), (12651, 248468), (10603, 250516), (2413, 246416)]
private def lf_11 : List (Nat × Nat) := [(2429, 230016), (2429, 197248), (2429, 75394), (2413, 239250), (35165, 75426), (166941, 74690), (4477, 77442), (2429, 79490), (2413, 255634), (2429, 239234), (2429, 206466), (8874, 253269), (8746, 253397), (139818, 121301), (35165, 67234), (164376, 80323), (172568, 72131), (2411, 254612), (2413, 231058), (2429, 67202), (4477, 69250), (2429, 71298), (2413, 247442), (2429, 231042), (2429, 198274), (380, 73345), (364, 237201), (33116, 73377), (164894, 72641), (364, 253585), (380, 237185), (380, 204417)]
private def lf_12 : List (Nat × Nat) := [(380, 81539), (364, 245395), (33116, 81571), (364, 261779), (380, 245379), (380, 212611), (4153, 206786), (4793, 206146), (316, 81603), (4665, 206274), (5161, 115156), (4152, 208835), (135721, 115156), (164894, 80833), (376, 97927), (33112, 97959), (173082, 89029), (376, 261767), (376, 228999), (16760, 81543), (16744, 245399), (49496, 81575), (173082, 72645), (16760, 245383), (16760, 212615), (2061, 98784), (14, 98784), (12, 98784), (33096, 97975), (2701, 98656), (2573, 98784), (3085, 98784)]
private def lf_13 : List (Nat × Nat) := [(2060, 98784), (4108, 98784), (16392, 98784), (133645, 98784), (2109, 98752), (62, 98752), (60, 98752), (56, 98752), (2749, 98624), (2621, 98752), (3133, 98752), (2108, 98752), (4156, 98752), (8248, 98752), (16440, 98752), (133693, 98752), (2077, 98784), (30, 98784), (28, 98784), (24, 98784), (2717, 98656), (2589, 98784), (3101, 98784), (2076, 98784), (4124, 98784), (8216, 98784), (16408, 98784), (133661, 98784)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 111 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (18, [])
      decide (v < 18 ∧ (g v).length < 3) && (List.range 18).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 111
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

private def g_s1 : Graph := extend g_0 15 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 2 (extend g_s1 14 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 20 (extend g_s1 14 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 34 (extend g_s1 14 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_0
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 40986) (b := 221157) sub' (by decide)
  · exact good_sound (a := 40986) (b := 221125) sub' (by decide)
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact good_sound (a := 40986) (b := 221125) sub' (by decide)
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact good_sound (a := 40986) (b := 221125) sub' (by decide)
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact sound deg 4 20 _ sub' cert_1
  · exact absurd rfl hne
  · exact sound deg 2 34 _ sub' cert_2
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact good_sound (a := 40986) (b := 221125) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 35 (extend g_0 15 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 15 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 38 (extend g_s2 6 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 43 (extend g_s2 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 45 (extend g_s2 6 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 46 (extend g_s2 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 61 (extend g_s2 6 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 62 (extend g_s2 6 15) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 38 _ sub' cert_4
  · exact good_sound (a := 8298) (b := 253845) sub' (by decide)
  · exact sound deg 3 43 _ sub' cert_5
  · exact good_sound (a := 104) (b := 262039) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_6
  · exact good_sound (a := 35613) (b := 65632) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 46 _ sub' cert_7
  · exact good_sound (a := 9322) (b := 252821) sub' (by decide)
  · exact good_sound (a := 10346) (b := 251797) sub' (by decide)
  · exact good_sound (a := 12394) (b := 249749) sub' (by decide)
  · exact good_sound (a := 8296) (b := 253847) sub' (by decide)
  · exact sound deg 2 61 _ sub' cert_8
  · exact sound deg 4 62 _ sub' cert_9
  · exact good_sound (a := 35613) (b := 65600) sub' (by decide)
  · exact good_sound (a := 140394) (b := 121749) sub' (by decide)

private def g_s3 : Graph := extend g_0 15 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 66 (extend g_s3 14 1) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 14 10

private def g_s5 : Graph := extend g_s4 17 0

private def g_s6 : Graph := extend g_s5 12 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 73 (extend g_s6 5 0) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 73 _ sub' cert_11
  · exact good_sound (a := 62) (b := 204737) sub' (by decide)
  · exact good_sound (a := 60) (b := 204737) sub' (by decide)
  · exact good_sound (a := 40) (b := 262103) sub' (by decide)
  · exact good_sound (a := 56) (b := 229319) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 9898) (b := 252245) sub' (by decide)
  · exact good_sound (a := 140586) (b := 121557) sub' (by decide)
  · exact good_sound (a := 9770) (b := 252373) sub' (by decide)
  · exact good_sound (a := 9258) (b := 252885) sub' (by decide)
  · exact good_sound (a := 2108) (b := 202689) sub' (by decide)
  · exact good_sound (a := 12346) (b := 217029) sub' (by decide)
  · exact good_sound (a := 8248) (b := 221127) sub' (by decide)
  · exact good_sound (a := 16440) (b := 204737) sub' (by decide)
  · exact good_sound (a := 32824) (b := 229319) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 140330) (b := 121813) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 78 (extend g_s5 12 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 135545) (b := 91782) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 135545) (b := 91782) sub' (by decide)
  · exact good_sound (a := 135545) (b := 91782) sub' (by decide)
  · exact good_sound (a := 135545) (b := 91782) sub' (by decide)
  · exact good_sound (a := 135545) (b := 91782) sub' (by decide)
  · exact good_sound (a := 132478) (b := 72321) sub' (by decide)
  · exact good_sound (a := 135545) (b := 91782) sub' (by decide)
  · exact good_sound (a := 132478) (b := 72321) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 137593) (b := 91782) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 145785) (b := 83590) sub' (by decide)
  · exact sound deg 2 78 _ sub' cert_12
  · exact good_sound (a := 170361) (b := 91782) sub' (by decide)
  · exact good_sound (a := 132478) (b := 72321) sub' (by decide)
  · exact good_sound (a := 135545) (b := 91782) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 79 (extend g_s4 17 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 82 (extend g_s4 17 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 17 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 139642) (b := 89733) sub' (by decide)
  · exact sound deg 3 79 _ sub' cert_13
  · exact good_sound (a := 131448) (b := 97927) sub' (by decide)
  · exact good_sound (a := 131448) (b := 97927) sub' (by decide)
  · exact good_sound (a := 131448) (b := 97927) sub' (by decide)
  · exact good_sound (a := 131448) (b := 97927) sub' (by decide)
  · exact good_sound (a := 35869) (b := 197056) sub' (by decide)
  · exact good_sound (a := 131448) (b := 97927) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 141690) (b := 87685) sub' (by decide)
  · exact good_sound (a := 143738) (b := 85637) sub' (by decide)
  · exact good_sound (a := 139640) (b := 89735) sub' (by decide)
  · exact sound deg 2 82 _ sub' cert_14
  · exact good_sound (a := 164216) (b := 97927) sub' (by decide)
  · exact good_sound (a := 35869) (b := 197056) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 83 (extend g_s3 14 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 88 (extend g_s3 14 15) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact sound deg 3 66 _ sub' cert_10
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 173402) (b := 88741) sub' (by decide)
  · exact good_sound (a := 42010) (b := 220101) sub' (by decide)
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact good_sound (a := 42010) (b := 220101) sub' (by decide)
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact sound deg 4 83 _ sub' cert_15
  · exact absurd rfl hne
  · exact sound deg 2 88 _ sub' cert_16
  · exact good_sound (a := 140666) (b := 88709) sub' (by decide)
  · exact good_sound (a := 42010) (b := 220101) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 4 89 (extend g_0 15 13) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_0 15 17

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 94 (extend g_s7 8 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 4 101 (extend g_s7 8 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 106 (extend g_s7 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 107 (extend g_s7 8 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 4 108 (extend g_s7 8 15) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 94 _ sub' cert_18
  · exact good_sound (a := 8554) (b := 253589) sub' (by decide)
  · exact sound deg 4 101 _ sub' cert_19
  · exact good_sound (a := 360) (b := 261783) sub' (by decide)
  · exact sound deg 2 106 _ sub' cert_20
  · exact good_sound (a := 166429) (b := 66016) sub' (by decide)
  · exact good_sound (a := 166429) (b := 65984) sub' (by decide)
  · exact good_sound (a := 166429) (b := 65984) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 9578) (b := 252565) sub' (by decide)
  · exact good_sound (a := 10602) (b := 251541) sub' (by decide)
  · exact good_sound (a := 12650) (b := 249493) sub' (by decide)
  · exact good_sound (a := 8552) (b := 253591) sub' (by decide)
  · exact sound deg 2 107 _ sub' cert_21
  · exact sound deg 4 108 _ sub' cert_22
  · exact good_sound (a := 166429) (b := 65984) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 18, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 140650) (b := 121493) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 140650) (b := 121493) sub' (by decide)
  · exact sound deg 3 35 _ sub' cert_3
  · exact good_sound (a := 140650) (b := 121493) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 140650) (b := 121493) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 140650) (b := 121493) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 140650) (b := 121493) sub' (by decide)
  · exact good_sound (a := 140650) (b := 121493) sub' (by decide)
  · exact sound deg 4 89 _ sub' cert_17
  · exact good_sound (a := 140650) (b := 121493) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 140650) (b := 121493) sub' (by decide)
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30396

theorem PEqualNP.Outside.L_lib_30396 : let N : List (List ℕ) := [[11, 12], [2, 13], [3, 14], [4, 5], [5, 15], [6, 16], [7, 8], [8, 9], [9, 17], [0, 10], [0, 1], [1, 2, 12], [1, 2], [2, 3], [3, 4], [5, 6], [6, 7], [9, 10]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 16 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30396.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
