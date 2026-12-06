import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30204

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 10], [0, 7], [4, 12], [2, 11], [5, 6], [1, 6], [1, 14], [0, 8], [3, 9], [0, 3], [2, 3], [2, 4], [4, 13], [4, 5], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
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
  a.testBit 1 && b.testBit 2 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 116, 0, 116, 0, 117, 46, 116, 116, 118, 47, 0, 119, 120, 93]), (4, [2, 121, 122, 121, 0, 0, 0, 121, 121, 123, 124, 121, 122, 122, 24]), (3, [3, 125, 0, 0, 10, 126, 127, 125, 125, 128, 17, 0, 129, 130, 131]), (5, [132, 0, 133, 4, 133, 0, 0, 8, 9, 134, 135, 136, 133, 133, 137]), (9, [0, 138, 5, 0, 139, 140, 141, 138, 138, 0, 7, 142, 143, 144, 145]), (14, [0, 0, 146, 6, 146, 146, 146, 147, 148, 149, 150, 151, 146, 146, 0]), (10, [152, 152, 0, 0, 153, 154, 155, 156, 157, 158, 0, 159, 160, 161, 162]), (10, [163, 163, 0, 0, 164, 165, 155, 166, 167, 168, 0, 169, 170, 171, 162]), (9, [0, 138, 172, 0, 172, 172, 173, 172, 172, 0, 174, 175, 172, 172, 176]), (9, [0, 138, 177, 0, 177, 177, 173, 172, 177, 0, 178, 179, 177, 177, 176]), (5, [180, 0, 181, 11, 182, 0, 0, 15, 16, 183, 184, 185, 181, 181, 186]), (9, [0, 138, 12, 0, 139, 140, 141, 138, 138, 0, 14, 187, 143, 144, 145]), (14, [0, 0, 188, 13, 189, 188, 188, 190, 191, 192, 193, 194, 188, 188, 0]), (10, [152, 152, 0, 0, 153, 154, 155, 156, 157, 158, 0, 159, 160, 161, 162]), (10, [163, 163, 0, 0, 164, 165, 155, 166, 167, 168, 0, 169, 170, 171, 162]), (9, [0, 138, 195, 0, 196, 195, 173, 195, 195, 0, 197, 198, 195, 195, 176]), (9, [0, 138, 199, 0, 200, 199, 173, 195, 199, 0, 201, 202, 199, 199, 176]), (0, [0, 18, 203, 0, 203, 203, 203, 19, 21, 204, 0, 205, 203, 203, 203]), (5, [132, 0, 206, 207, 206, 0, 0, 208, 209, 210, 207, 211, 206, 206, 137]), (5, [132, 0, 212, 213, 212, 0, 0, 20, 214, 215, 213, 216, 212, 212, 137]), (9, [0, 138, 217, 0, 217, 217, 173, 217, 217, 0, 218, 219, 217, 217, 176]), (5, [132, 0, 220, 221, 220, 0, 0, 22, 23, 134, 222, 223, 220, 220, 137]), (9, [0, 138, 217, 0, 217, 217, 173, 217, 217, 0, 218, 219, 217, 217, 176]), (9, [0, 138, 224, 0, 224, 224, 173, 217, 224, 0, 225, 226, 224, 224, 176]), (5, [132, 0, 182, 25, 182, 0, 0, 30, 39, 134, 222, 45, 182, 182, 137]), (9, [0, 138, 26, 0, 139, 140, 227, 138, 138, 0, 29, 187, 143, 144, 145]), (6, [228, 0, 229, 27, 229, 229, 0, 230, 231, 232, 233, 28, 229, 229, 0]), (10, [234, 234, 0, 0, 235, 236, 155, 237, 238, 239, 0, 240, 241, 242, 243]), (3, [244, 244, 0, 0, 245, 246, 247, 248, 249, 250, 251, 0, 252, 253, 254]), (10, [163, 163, 0, 0, 235, 165, 155, 166, 167, 168, 0, 169, 170, 171, 162]), (1, [0, 0, 31, 255, 256, 257, 258, 0, 259, 260, 38, 261, 262, 263, 264]), (9, [0, 138, 196, 0, 196, 196, 265, 196, 196, 0, 218, 32, 196, 196, 33])]
private def br_1 : List (Nat × List Nat) := [(3, [175, 175, 0, 0, 266, 126, 267, 125, 125, 128, 219, 0, 129, 130, 268]), (6, [228, 0, 229, 269, 229, 229, 0, 34, 37, 270, 233, 269, 229, 229, 0]), (10, [271, 271, 0, 0, 272, 273, 274, 35, 36, 275, 0, 276, 277, 278, 279]), (14, [0, 0, 280, 156, 280, 280, 280, 280, 280, 280, 281, 282, 280, 280, 0]), (14, [0, 0, 280, 157, 280, 280, 280, 280, 280, 280, 281, 283, 280, 280, 0]), (7, [0, 284, 285, 286, 285, 285, 287, 0, 0, 288, 289, 290, 285, 285, 291]), (0, [0, 292, 293, 0, 294, 293, 295, 293, 293, 296, 0, 297, 293, 293, 298]), (9, [0, 138, 200, 0, 200, 200, 265, 196, 200, 0, 225, 40, 200, 200, 41]), (3, [179, 179, 0, 0, 299, 126, 300, 301, 125, 128, 226, 0, 129, 130, 302]), (6, [228, 0, 229, 269, 229, 229, 0, 42, 43, 270, 233, 269, 229, 229, 0]), (7, [0, 284, 303, 304, 303, 303, 303, 0, 0, 305, 306, 307, 303, 303, 308]), (10, [309, 309, 0, 0, 310, 311, 312, 313, 44, 314, 0, 315, 316, 317, 318]), (14, [0, 0, 319, 157, 319, 319, 319, 280, 319, 319, 320, 283, 319, 319, 0]), (3, [136, 136, 0, 0, 321, 126, 322, 323, 324, 325, 223, 0, 129, 130, 326]), (4, [327, 121, 328, 121, 0, 0, 0, 121, 121, 329, 330, 121, 328, 328, 331]), (4, [48, 121, 332, 121, 0, 0, 0, 121, 121, 123, 64, 121, 332, 332, 66]), (3, [49, 125, 0, 0, 53, 126, 127, 125, 125, 128, 57, 0, 129, 130, 131]), (5, [132, 0, 133, 50, 133, 0, 0, 51, 52, 134, 135, 333, 133, 133, 137]), (0, [0, 207, 334, 0, 335, 334, 336, 213, 221, 337, 0, 338, 334, 334, 339]), (9, [0, 138, 172, 0, 172, 172, 173, 172, 172, 0, 174, 340, 172, 172, 176]), (9, [0, 138, 177, 0, 177, 177, 173, 172, 177, 0, 178, 341, 177, 177, 176]), (5, [180, 0, 181, 54, 342, 0, 0, 55, 56, 183, 184, 343, 181, 181, 186]), (0, [0, 207, 334, 0, 335, 334, 336, 213, 221, 337, 0, 338, 334, 334, 339]), (9, [0, 138, 195, 0, 344, 195, 173, 195, 195, 0, 197, 345, 195, 195, 176]), (9, [0, 138, 199, 0, 346, 199, 173, 195, 199, 0, 201, 347, 199, 199, 176]), (0, [0, 58, 203, 0, 203, 203, 203, 59, 61, 204, 0, 205, 203, 203, 203]), (5, [132, 0, 206, 207, 206, 0, 0, 208, 209, 210, 207, 207, 206, 206, 137]), (5, [132, 0, 212, 213, 212, 0, 0, 60, 214, 215, 213, 213, 212, 212, 137]), (9, [0, 138, 217, 0, 217, 217, 173, 217, 217, 0, 348, 219, 217, 217, 176]), (5, [132, 0, 220, 221, 220, 0, 0, 62, 63, 134, 349, 223, 220, 220, 137]), (9, [0, 138, 217, 0, 217, 217, 173, 217, 217, 0, 348, 219, 217, 217, 176]), (9, [0, 138, 224, 0, 224, 224, 173, 217, 224, 0, 350, 226, 224, 224, 176])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 351, 334, 0, 334, 352, 353, 354, 355, 356, 0, 65, 357, 358, 359]), (3, [360, 360, 0, 0, 361, 362, 363, 364, 365, 366, 205, 0, 367, 368, 369]), (0, [0, 67, 334, 0, 334, 334, 334, 68, 74, 370, 0, 91, 334, 334, 334]), (5, [132, 0, 206, 207, 206, 0, 0, 208, 209, 210, 207, 207, 206, 206, 137]), (5, [132, 0, 212, 213, 212, 0, 0, 69, 214, 215, 213, 213, 212, 212, 137]), (1, [0, 0, 70, 371, 256, 372, 258, 0, 373, 374, 371, 261, 375, 376, 264]), (6, [228, 0, 377, 378, 377, 377, 0, 71, 379, 380, 378, 378, 377, 377, 0]), (14, [0, 0, 381, 382, 381, 381, 381, 72, 383, 384, 382, 382, 381, 381, 0]), (9, [0, 138, 385, 0, 385, 385, 385, 385, 385, 0, 386, 73, 385, 385, 385]), (3, [387, 387, 0, 0, 388, 389, 390, 125, 125, 128, 391, 0, 392, 393, 394]), (5, [132, 0, 342, 221, 342, 0, 0, 75, 84, 134, 395, 221, 342, 342, 137]), (1, [0, 0, 76, 371, 256, 396, 258, 0, 259, 260, 371, 261, 397, 398, 264]), (6, [228, 0, 399, 400, 399, 399, 0, 77, 82, 270, 401, 400, 399, 399, 0]), (7, [0, 284, 402, 403, 402, 402, 402, 0, 0, 78, 404, 403, 402, 402, 79]), (8, [405, 405, 406, 0, 406, 406, 406, 406, 0, 0, 407, 408, 406, 406, 409]), (9, [0, 138, 410, 0, 410, 410, 410, 410, 410, 0, 386, 80, 410, 410, 81]), (3, [411, 411, 0, 0, 388, 412, 413, 125, 125, 128, 414, 0, 415, 416, 394]), (14, [0, 0, 385, 417, 385, 385, 385, 385, 385, 385, 418, 417, 385, 385, 0]), (7, [0, 284, 419, 420, 419, 419, 421, 0, 0, 83, 404, 420, 419, 419, 291]), (8, [422, 422, 406, 0, 406, 406, 406, 406, 0, 0, 407, 408, 406, 406, 423]), (6, [228, 0, 399, 400, 399, 399, 0, 85, 88, 270, 401, 400, 399, 399, 0]), (1, [0, 0, 86, 371, 424, 372, 425, 0, 426, 427, 371, 428, 375, 376, 429]), (7, [0, 284, 402, 403, 402, 402, 402, 0, 0, 87, 430, 403, 402, 402, 308]), (8, [405, 405, 406, 0, 406, 406, 406, 406, 0, 0, 431, 432, 406, 406, 409]), (10, [309, 309, 0, 0, 310, 311, 312, 313, 89, 314, 0, 315, 316, 317, 318]), (9, [0, 138, 433, 0, 433, 433, 433, 410, 433, 0, 434, 435, 433, 433, 90]), (14, [0, 0, 436, 437, 436, 436, 436, 385, 436, 436, 438, 437, 436, 436, 0]), (5, [132, 0, 342, 439, 342, 0, 0, 440, 441, 442, 395, 92, 342, 342, 137]), (3, [333, 333, 0, 0, 443, 444, 445, 446, 447, 448, 223, 0, 449, 450, 451]), (4, [452, 121, 453, 121, 0, 0, 0, 121, 121, 454, 455, 121, 453, 453, 94]), (5, [456, 0, 457, 95, 457, 0, 0, 100, 109, 458, 459, 115, 457, 457, 137]), (9, [0, 138, 96, 0, 460, 140, 227, 138, 138, 0, 99, 461, 143, 144, 462])]
private def br_3 : List (Nat × List Nat) := [(6, [463, 0, 464, 97, 464, 464, 0, 465, 466, 467, 468, 98, 464, 464, 0]), (10, [234, 234, 0, 0, 235, 236, 155, 237, 238, 239, 0, 469, 241, 242, 243]), (3, [244, 244, 0, 0, 245, 246, 247, 248, 249, 250, 251, 0, 252, 253, 254]), (10, [163, 163, 0, 0, 235, 165, 155, 166, 167, 168, 0, 470, 170, 171, 162]), (1, [0, 0, 101, 471, 472, 257, 258, 0, 473, 474, 108, 475, 262, 263, 264]), (9, [0, 138, 476, 0, 476, 476, 265, 476, 476, 0, 477, 102, 476, 476, 103]), (3, [175, 175, 0, 0, 266, 126, 267, 125, 125, 128, 219, 0, 129, 130, 268]), (6, [463, 0, 464, 478, 464, 464, 0, 104, 107, 479, 468, 480, 464, 464, 0]), (10, [271, 271, 0, 0, 272, 273, 274, 105, 106, 275, 0, 481, 277, 278, 279]), (14, [0, 0, 482, 156, 483, 482, 483, 482, 482, 482, 418, 282, 482, 482, 0]), (14, [0, 0, 482, 157, 484, 482, 484, 482, 482, 482, 418, 283, 482, 482, 0]), (7, [0, 284, 485, 486, 485, 485, 287, 0, 0, 487, 488, 489, 485, 485, 291]), (0, [0, 292, 490, 0, 294, 490, 295, 490, 490, 296, 0, 491, 490, 490, 298]), (9, [0, 138, 492, 0, 492, 492, 265, 476, 492, 0, 493, 110, 492, 492, 111]), (3, [179, 179, 0, 0, 299, 126, 300, 301, 125, 128, 226, 0, 129, 130, 302]), (6, [463, 0, 464, 478, 464, 464, 0, 112, 113, 479, 468, 480, 464, 464, 0]), (7, [0, 284, 494, 495, 494, 494, 494, 0, 0, 496, 497, 498, 494, 494, 308]), (10, [309, 309, 0, 0, 310, 311, 312, 313, 114, 314, 0, 499, 316, 317, 318]), (14, [0, 0, 500, 157, 484, 500, 484, 482, 500, 500, 438, 283, 500, 500, 0]), (3, [136, 136, 0, 0, 321, 126, 322, 323, 324, 325, 223, 0, 129, 130, 326])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(2442, 29813), (2474, 29781), (2954, 29813), (14762, 17493), (10666, 21589), (2458, 29797), (2059, 12308), (2970, 29797), (2059, 13332), (394, 29813), (426, 29781), (458, 13333), (906, 29813), (12714, 17493), (8618, 21589), (16778, 13333), (2522, 13349), (11, 12340), (2522, 13861), (11, 13364), (11, 14388), (2522, 29733), (898, 31869), (978, 15405), (930, 31837), (962, 15421), (3026, 13357), (13218, 19549), (9122, 23645), (17282, 15421), (11, 28788), (11, 29684)]
private def lf_1 : List (Nat × Nat) := [(11, 29556), (11, 29300), (11, 29812), (11, 30836), (1027, 30844), (1043, 30828), (1059, 30812), (1091, 14396), (1155, 30844), (1795, 30844), (1539, 30844), (3075, 28796), (13347, 18524), (9251, 22620), (17411, 14396), (1027, 14396), (1043, 14380), (1954, 30813), (1155, 14396), (1795, 14396), (1539, 14396), (3075, 12348), (14242, 18525), (10146, 22621), (11, 13236), (962, 15389), (11, 14260), (11, 15284), (17282, 15389), (11, 13108), (11, 14132), (11, 15156)]
private def lf_2 : List (Nat × Nat) := [(474, 13349), (27, 12324), (2059, 12340), (474, 13861), (27, 13348), (27, 14372), (474, 29733), (3026, 12332), (27, 28772), (2059, 28788), (27, 29668), (27, 29540), (27, 29284), (27, 29796), (27, 30820), (27, 13220), (2059, 13236), (27, 14244), (27, 15268), (27, 13092), (2059, 13108), (27, 14116), (27, 15140), (1418, 28789), (1418, 29301), (1418, 30837), (3, 12340), (3, 15420), (3, 16316), (3, 16188), (3, 15932), (3, 14388)]
private def lf_3 : List (Nat × Nat) := [(131, 12340), (131, 15420), (131, 16188), (131, 15932), (131, 14388), (1035, 13236), (2059, 14260), (1035, 15284), (1035, 12340), (771, 15420), (2059, 13364), (1035, 14388), (1035, 13108), (2059, 14132), (1035, 15156), (962, 31805), (18842, 13413), (2059, 12404), (2059, 13300), (2059, 13172), (2059, 12916), (2059, 13428), (1027, 14460), (1107, 14380), (1059, 14428), (1155, 14460), (1795, 14460), (1539, 14460), (3075, 12412), (13347, 2140), (9251, 6236), (17411, 14460)]
private def lf_4 : List (Nat × Nat) := [(11, 14452), (16411, 14436), (43, 14420), (458, 29717), (139, 14452), (267, 14452), (523, 14452), (1035, 14452), (12331, 2132), (8235, 6228), (16395, 14452), (2138, 14245), (82, 16301), (34, 31837), (66, 32701), (2394, 13477), (2650, 13477), (2130, 14253), (12322, 19549), (8226, 23645), (16386, 16317), (962, 31773), (91, 15268), (75, 15284), (16395, 15284), (17282, 15485), (18842, 13925), (1027, 15356), (1107, 15276), (1059, 15324), (1091, 15292), (1539, 14844)]
private def lf_5 : List (Nat × Nat) := [(3075, 13308), (13347, 3036), (9251, 7132), (17411, 15356), (2059, 29684), (2059, 30708), (1155, 30836), (1795, 30836), (130, 32637), (2059, 12468), (18586, 14181), (194, 31773), (17026, 15741), (2059, 13492), (18578, 14189), (16514, 16253), (3, 15292), (3162, 13221), (83, 15276), (67, 15292), (515, 14780), (2051, 13244), (16387, 15292), (91, 15140), (75, 15156), (139, 15156), (16395, 15156), (2059, 12532), (2266, 30501), (17026, 15677), (2059, 13556), (2258, 30509)]
private def lf_6 : List (Nat × Nat) := [(16514, 16189), (1027, 15228), (1107, 15148), (1059, 15196), (1091, 15164), (1155, 15228), (1539, 14716), (3075, 13180), (13347, 2908), (9251, 7004), (17411, 15228), (2059, 29556), (2059, 30580), (91, 14372), (75, 14388), (139, 14388), (267, 14388), (523, 14388), (16395, 14388), (2506, 13333), (2123, 12308), (2506, 13845), (2123, 13332), (2506, 29717), (3083, 12308), (11, 15412), (3466, 28789), (19, 15404), (67, 15420), (515, 15420), (2067, 12332), (16387, 15420)]
private def lf_7 : List (Nat × Nat) := [(11, 16308), (11, 16180), (3083, 12340), (27, 15396), (3083, 13236), (27, 16292), (3083, 13108), (27, 16164), (2075, 14244), (2075, 13348), (2075, 14116), (3, 15388), (35, 15388), (67, 15388), (131, 15388), (771, 15388), (515, 15388), (12323, 3100), (8227, 7196), (16387, 15388), (11, 13332), (1434, 30821), (43, 13332), (75, 13332), (139, 13332), (267, 13332), (523, 13332), (12331, 1044), (8235, 5140), (16395, 13332), (3466, 29301), (3082, 29685)]
private def lf_8 : List (Nat × Nat) := [(34, 32733), (3338, 28917), (3594, 28917), (12322, 20445), (8226, 24541), (131, 12404), (131, 15484), (131, 16252), (131, 15996), (131, 28788), (131, 31868), (131, 32636), (131, 32380), (3083, 29684), (2139, 14244), (11, 32756), (91, 16292), (43, 32724), (75, 32692), (1035, 31732), (12331, 20436), (8235, 24532), (16395, 16372), (2139, 13348), (34, 32605), (12322, 20317), (8226, 24413), (3083, 12404), (771, 15484), (18459, 13412), (3083, 12532), (771, 15612)]
private def lf_9 : List (Nat × Nat) := [(2139, 13476), (259, 16124), (3083, 12788), (2139, 13732), (2387, 12972), (16643, 16124), (3083, 13300), (11, 16372), (43, 16340), (75, 16308), (1035, 15348), (12331, 4052), (8235, 8148), (771, 31996), (2139, 30628), (3083, 12468), (771, 15548), (194, 32541), (259, 16060), (16643, 16060), (82, 16173), (66, 32573), (18714, 13541), (18970, 13541), (2130, 14125), (16386, 16381), (18459, 13540), (2139, 13604), (18707, 13036), (3083, 13172), (2139, 14116), (3970, 28797)]
private def lf_10 : List (Nat × Nat) := [(3083, 29556), (771, 31868), (2139, 30500), (2131, 12332), (2131, 13228), (2131, 13100), (2131, 12844), (91, 15396), (426, 31829), (75, 15412), (139, 15412), (267, 15412), (523, 15412), (12714, 19541), (8618, 23637), (16395, 15412), (18826, 13333), (18443, 12308), (18826, 13845), (18443, 13332), (18826, 13365), (18443, 12340), (18826, 13877), (18443, 13364), (978, 31789), (19330, 12348), (17282, 14396), (18826, 13429), (18443, 12404), (18443, 13300), (18443, 13172), (18443, 12916)]
private def lf_11 : List (Nat × Nat) := [(18443, 13428), (19459, 12412), (19459, 12348), (18442, 14261), (82, 32685), (18698, 13493), (18954, 13493), (18434, 14269), (18443, 13236), (18443, 14260), (17282, 14460), (18826, 13941), (17282, 14452), (19459, 13308), (2139, 29604), (1155, 28788), (1795, 28788), (18443, 12468), (18570, 14197), (17026, 14716), (18443, 13492), (18562, 14205), (19466, 13237), (18435, 13244), (18443, 13108), (18443, 14132), (18443, 12532), (18570, 14133), (17026, 14652), (18443, 13556), (18562, 14141), (19459, 13180)]
private def lf_12 : List (Nat × Nat) := [(2139, 29476)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 116 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 116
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

private def g_s1 : Graph := extend g_0 11 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 4 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 4 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 25 (extend g_s2 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 30 (extend g_s2 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 39 (extend g_s2 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 45 (extend g_s2 5 11) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2522) (b := 13349) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2059) (b := 12340) sub' (by decide)
  · exact sound deg 4 25 _ sub' cert_1
  · exact good_sound (a := 2059) (b := 12340) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 30 _ sub' cert_2
  · exact sound deg 5 39 _ sub' cert_3
  · exact good_sound (a := 2522) (b := 13861) sub' (by decide)
  · exact good_sound (a := 2059) (b := 13364) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_4
  · exact good_sound (a := 2059) (b := 12340) sub' (by decide)
  · exact good_sound (a := 2059) (b := 12340) sub' (by decide)
  · exact good_sound (a := 2522) (b := 29733) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 2059) (b := 12308) sub' (by decide)
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 2970) (b := 29797) sub' (by decide)
  · exact good_sound (a := 2059) (b := 13332) sub' (by decide)
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 2059) (b := 12308) sub' (by decide)
  · exact good_sound (a := 2059) (b := 12308) sub' (by decide)
  · exact node_2 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 46 (extend g_0 11 6) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 48 (extend g_s3 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 64 (extend g_s3 4 10) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 4 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 67 (extend g_s4 0 1) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 0 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 69 (extend g_s5 5 7) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2522) (b := 13349) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 131) (b := 12340) sub' (by decide)
  · exact good_sound (a := 131) (b := 15420) sub' (by decide)
  · exact good_sound (a := 131) (b := 12340) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 69 _ sub' cert_9
  · exact good_sound (a := 131) (b := 16188) sub' (by decide)
  · exact good_sound (a := 131) (b := 15932) sub' (by decide)
  · exact good_sound (a := 131) (b := 15420) sub' (by decide)
  · exact good_sound (a := 131) (b := 15420) sub' (by decide)
  · exact good_sound (a := 131) (b := 12340) sub' (by decide)
  · exact good_sound (a := 131) (b := 12340) sub' (by decide)
  · exact good_sound (a := 2522) (b := 29733) sub' (by decide)

private def g_s6 : Graph := extend g_s4 0 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 75 (extend g_s6 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 84 (extend g_s6 5 8) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2522) (b := 13349) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3083) (b := 12340) sub' (by decide)
  · exact good_sound (a := 771) (b := 15420) sub' (by decide)
  · exact good_sound (a := 3083) (b := 12340) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 75 _ sub' cert_10
  · exact sound deg 5 84 _ sub' cert_11
  · exact good_sound (a := 2522) (b := 13861) sub' (by decide)
  · exact good_sound (a := 2139) (b := 13348) sub' (by decide)
  · exact good_sound (a := 771) (b := 15420) sub' (by decide)
  · exact good_sound (a := 3083) (b := 12340) sub' (by decide)
  · exact good_sound (a := 3083) (b := 12340) sub' (by decide)
  · exact good_sound (a := 2522) (b := 29733) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 91 (extend g_s4 0 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact sound deg 2 67 _ sub' cert_8
  · exact good_sound (a := 3466) (b := 28789) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3466) (b := 28789) sub' (by decide)
  · exact good_sound (a := 3466) (b := 28789) sub' (by decide)
  · exact good_sound (a := 3466) (b := 28789) sub' (by decide)
  · exact node_5 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 3466) (b := 29301) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 91 _ sub' cert_12
  · exact good_sound (a := 3466) (b := 28789) sub' (by decide)
  · exact good_sound (a := 3466) (b := 28789) sub' (by decide)
  · exact good_sound (a := 3466) (b := 28789) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 48 _ sub' cert_6
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 3083) (b := 12308) sub' (by decide)
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 2970) (b := 29797) sub' (by decide)
  · exact sound deg 3 64 _ sub' cert_7
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 3083) (b := 12308) sub' (by decide)
  · exact good_sound (a := 3083) (b := 12308) sub' (by decide)
  · exact node_4 deg sub'

private def g_s7 : Graph := extend g_0 11 14

private def g_s8 : Graph := extend g_s7 4 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 95 (extend g_s8 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 100 (extend g_s8 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 109 (extend g_s8 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 115 (extend g_s8 5 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18826) (b := 13365) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18443) (b := 12340) sub' (by decide)
  · exact sound deg 4 95 _ sub' cert_13
  · exact good_sound (a := 18443) (b := 12340) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 100 _ sub' cert_14
  · exact sound deg 5 109 _ sub' cert_15
  · exact good_sound (a := 18826) (b := 13877) sub' (by decide)
  · exact good_sound (a := 18443) (b := 13364) sub' (by decide)
  · exact sound deg 2 115 _ sub' cert_16
  · exact good_sound (a := 18443) (b := 12340) sub' (by decide)
  · exact good_sound (a := 18443) (b := 12340) sub' (by decide)
  · exact good_sound (a := 2522) (b := 29733) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18826) (b := 13333) sub' (by decide)
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 18443) (b := 12308) sub' (by decide)
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 18826) (b := 13845) sub' (by decide)
  · exact good_sound (a := 18443) (b := 13332) sub' (by decide)
  · exact good_sound (a := 2458) (b := 29797) sub' (by decide)
  · exact good_sound (a := 18443) (b := 12308) sub' (by decide)
  · exact good_sound (a := 18443) (b := 12308) sub' (by decide)
  · exact node_8 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 2442) (b := 29813) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2442) (b := 29813) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2474) (b := 29781) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_5
  · exact good_sound (a := 2442) (b := 29813) sub' (by decide)
  · exact good_sound (a := 2442) (b := 29813) sub' (by decide)
  · exact good_sound (a := 2954) (b := 29813) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 14762) (b := 17493) sub' (by decide)
  · exact good_sound (a := 10666) (b := 21589) sub' (by decide)
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30204

theorem PEqualNP.Outside.L_lib_30204 : let N : List (List ℕ) := [[3, 10], [0, 7], [4, 12], [2, 11], [5, 6], [1, 6], [1, 14], [0, 8], [3, 9], [0, 3], [2, 3], [2, 4], [4, 13], [4, 5], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30204.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
