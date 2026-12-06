import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29754

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 10], [4, 5], [5, 12], [6, 14], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [5, 13], [5, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 12 ∧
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
  a.testBit 1 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(3, [1, 132, 2, 0, 0, 0, 133, 12, 37, 132, 55, 61, 72, 134, 131]), (14, [0, 135, 136, 135, 137, 138, 0, 139, 140, 135, 141, 142, 138, 138, 0]), (6, [0, 0, 143, 3, 144, 145, 0, 146, 147, 7, 148, 149, 145, 145, 145]), (9, [150, 151, 0, 0, 152, 153, 154, 155, 156, 0, 157, 158, 4, 159, 160]), (8, [161, 0, 0, 5, 162, 161, 161, 161, 0, 163, 164, 165, 161, 161, 161]), (4, [166, 167, 167, 6, 0, 0, 168, 169, 170, 171, 167, 167, 0, 172, 173]), (11, [174, 175, 175, 0, 0, 176, 177, 178, 179, 180, 175, 0, 181, 182, 183]), (1, [184, 0, 0, 185, 186, 187, 188, 189, 190, 0, 191, 192, 8, 193, 194]), (8, [161, 0, 0, 9, 162, 161, 161, 161, 0, 11, 164, 165, 161, 161, 161]), (4, [195, 196, 196, 10, 0, 0, 168, 197, 198, 171, 196, 196, 0, 172, 199]), (11, [200, 201, 201, 0, 0, 202, 177, 203, 204, 180, 201, 0, 181, 182, 205]), (9, [163, 151, 0, 0, 206, 163, 163, 163, 163, 0, 207, 208, 163, 163, 163]), (14, [0, 135, 209, 135, 210, 211, 0, 13, 212, 135, 213, 214, 211, 211, 0]), (0, [0, 0, 215, 14, 216, 217, 217, 0, 218, 17, 219, 220, 217, 217, 217]), (4, [15, 221, 221, 16, 0, 0, 222, 223, 224, 225, 221, 221, 0, 226, 227]), (6, [0, 0, 228, 166, 229, 230, 0, 146, 231, 195, 232, 233, 230, 230, 230]), (11, [181, 234, 234, 0, 0, 235, 236, 237, 238, 239, 234, 0, 181, 240, 241]), (6, [0, 0, 228, 18, 229, 230, 0, 146, 231, 19, 232, 233, 230, 230, 230]), (9, [242, 151, 0, 0, 243, 242, 242, 244, 245, 0, 246, 247, 242, 242, 242]), (1, [248, 0, 0, 249, 250, 251, 252, 253, 254, 0, 255, 256, 20, 257, 258]), (4, [195, 259, 259, 21, 0, 0, 260, 261, 262, 29, 259, 259, 0, 263, 199]), (11, [200, 264, 264, 0, 0, 202, 265, 266, 267, 22, 264, 0, 181, 268, 205]), (5, [23, 269, 270, 271, 272, 0, 0, 26, 273, 269, 274, 275, 276, 276, 0]), (8, [277, 0, 0, 180, 180, 277, 277, 277, 0, 278, 24, 25, 277, 277, 277]), (2, [279, 280, 0, 0, 281, 282, 283, 284, 285, 286, 0, 287, 288, 289, 290]), (9, [291, 151, 0, 0, 243, 291, 291, 291, 291, 0, 292, 291, 291, 291, 291]), (8, [277, 0, 0, 180, 180, 277, 277, 277, 0, 293, 27, 28, 277, 277, 277]), (2, [279, 280, 0, 0, 294, 295, 283, 284, 285, 286, 0, 287, 288, 289, 290]), (9, [291, 151, 0, 0, 243, 291, 291, 291, 291, 0, 292, 291, 291, 291, 291]), (11, [200, 264, 264, 0, 0, 202, 265, 266, 267, 30, 264, 0, 181, 268, 205]), (5, [31, 269, 270, 271, 272, 0, 0, 34, 273, 269, 274, 275, 296, 296, 0]), (8, [297, 0, 0, 180, 298, 297, 297, 297, 0, 278, 32, 33, 297, 297, 297])]
private def br_1 : List (Nat × List Nat) := [(2, [279, 280, 0, 0, 299, 282, 283, 284, 285, 286, 0, 287, 288, 289, 290]), (9, [242, 151, 0, 0, 243, 242, 242, 300, 301, 0, 246, 247, 242, 242, 242]), (8, [297, 0, 0, 180, 298, 297, 297, 297, 0, 293, 35, 36, 297, 297, 297]), (2, [279, 280, 0, 0, 299, 295, 283, 284, 285, 286, 0, 287, 288, 289, 290]), (9, [242, 151, 0, 0, 243, 242, 242, 302, 301, 0, 246, 247, 242, 242, 242]), (6, [0, 0, 303, 38, 304, 305, 0, 146, 147, 42, 306, 307, 305, 305, 305]), (9, [308, 151, 0, 0, 309, 310, 154, 311, 245, 0, 312, 313, 39, 159, 314]), (7, [315, 0, 316, 40, 317, 315, 315, 0, 0, 318, 319, 320, 315, 315, 315]), (4, [166, 321, 321, 41, 0, 0, 322, 169, 323, 324, 321, 321, 0, 325, 173]), (11, [174, 326, 326, 0, 0, 176, 327, 178, 328, 329, 326, 0, 181, 330, 183]), (1, [331, 0, 0, 332, 333, 334, 188, 335, 190, 0, 336, 337, 43, 193, 338]), (7, [315, 0, 316, 44, 317, 315, 315, 0, 0, 46, 319, 320, 315, 315, 315]), (4, [195, 339, 339, 45, 0, 0, 322, 197, 340, 324, 339, 339, 0, 325, 199]), (11, [200, 341, 341, 0, 0, 202, 327, 203, 342, 329, 341, 0, 181, 330, 205]), (9, [318, 151, 0, 0, 343, 318, 318, 318, 47, 0, 344, 345, 318, 318, 318]), (0, [0, 0, 346, 347, 348, 349, 349, 0, 48, 52, 350, 351, 349, 349, 349]), (14, [0, 135, 352, 353, 354, 355, 0, 356, 49, 135, 357, 358, 355, 355, 0]), (4, [195, 339, 339, 50, 0, 0, 359, 197, 340, 51, 339, 339, 0, 360, 199]), (8, [361, 0, 0, 362, 363, 361, 361, 361, 0, 361, 364, 365, 361, 361, 361]), (8, [297, 0, 0, 171, 363, 297, 297, 297, 0, 366, 364, 365, 297, 297, 297]), (4, [195, 339, 339, 53, 0, 0, 359, 261, 340, 54, 339, 339, 0, 360, 199]), (8, [361, 0, 0, 362, 363, 361, 361, 361, 0, 361, 364, 365, 361, 361, 361]), (8, [297, 0, 0, 171, 363, 297, 297, 297, 0, 366, 364, 365, 297, 297, 297]), (2, [367, 56, 0, 0, 368, 367, 367, 367, 367, 57, 0, 369, 367, 367, 367]), (6, [0, 0, 143, 370, 371, 372, 0, 146, 147, 373, 370, 370, 372, 372, 372]), (6, [0, 0, 143, 374, 375, 376, 0, 146, 147, 58, 374, 374, 376, 376, 376]), (1, [184, 0, 0, 377, 186, 187, 252, 189, 190, 0, 377, 378, 59, 257, 194]), (8, [379, 0, 0, 286, 380, 379, 379, 379, 0, 60, 286, 286, 379, 379, 379]), (9, [381, 151, 0, 0, 382, 381, 381, 381, 381, 0, 383, 384, 381, 381, 381]), (6, [0, 0, 143, 62, 385, 386, 0, 146, 147, 63, 387, 388, 386, 386, 386]), (10, [389, 390, 390, 0, 391, 392, 393, 394, 395, 396, 0, 0, 393, 393, 397]), (10, [398, 399, 399, 0, 400, 401, 393, 402, 403, 64, 0, 0, 393, 393, 404])]
private def br_2 : List (Nat × List Nat) := [(1, [184, 0, 0, 405, 186, 187, 252, 189, 190, 0, 65, 405, 66, 257, 194]), (2, [406, 407, 0, 0, 408, 409, 410, 411, 412, 378, 0, 413, 410, 410, 414]), (2, [406, 407, 0, 0, 408, 409, 410, 411, 412, 67, 0, 69, 410, 410, 414]), (8, [379, 0, 0, 415, 380, 379, 379, 379, 0, 68, 286, 415, 379, 379, 379]), (9, [416, 151, 0, 0, 417, 416, 416, 416, 416, 0, 418, 419, 416, 416, 416]), (8, [420, 0, 0, 421, 422, 420, 420, 420, 0, 70, 71, 421, 420, 420, 420]), (9, [416, 151, 0, 0, 417, 416, 416, 416, 416, 0, 418, 419, 416, 416, 416]), (9, [418, 151, 0, 0, 423, 418, 418, 418, 418, 0, 418, 419, 418, 418, 418]), (6, [0, 0, 143, 424, 425, 73, 0, 146, 147, 426, 387, 388, 427, 427, 127]), (13, [428, 74, 429, 430, 431, 0, 0, 432, 433, 434, 435, 436, 437, 0, 438]), (12, [439, 75, 440, 441, 442, 0, 100, 443, 444, 445, 446, 447, 0, 0, 448]), (4, [449, 450, 450, 450, 0, 0, 76, 451, 452, 453, 454, 455, 0, 456, 457]), (11, [458, 459, 459, 0, 0, 460, 77, 461, 462, 463, 459, 0, 460, 464, 465]), (9, [466, 151, 0, 0, 467, 78, 154, 468, 469, 0, 470, 471, 89, 472, 473]), (10, [474, 475, 475, 0, 79, 476, 84, 477, 478, 479, 0, 0, 476, 480, 481]), (8, [482, 0, 0, 483, 484, 482, 80, 482, 0, 485, 83, 486, 482, 482, 482]), (14, [0, 487, 487, 487, 487, 488, 0, 81, 82, 489, 490, 491, 488, 488, 0]), (0, [0, 0, 492, 493, 494, 495, 496, 0, 497, 498, 499, 500, 495, 495, 495]), (7, [501, 0, 502, 503, 504, 501, 505, 0, 0, 506, 507, 508, 501, 501, 501]), (2, [509, 510, 0, 0, 511, 512, 513, 514, 515, 286, 0, 516, 512, 517, 518]), (8, [482, 0, 0, 519, 520, 482, 85, 482, 0, 485, 88, 521, 482, 482, 482]), (14, [0, 487, 487, 487, 487, 488, 0, 86, 87, 489, 490, 491, 488, 488, 0]), (0, [0, 0, 492, 522, 494, 495, 496, 0, 497, 498, 499, 500, 495, 495, 495]), (7, [501, 0, 502, 523, 504, 501, 505, 0, 0, 506, 507, 508, 501, 501, 501]), (2, [509, 510, 0, 0, 511, 512, 513, 514, 515, 286, 0, 516, 512, 517, 518]), (10, [474, 475, 475, 0, 90, 476, 95, 477, 478, 479, 0, 0, 476, 480, 481]), (8, [482, 0, 0, 483, 484, 482, 91, 482, 0, 485, 94, 486, 482, 482, 482]), (14, [0, 487, 487, 487, 487, 488, 0, 92, 93, 489, 490, 491, 488, 488, 0]), (0, [0, 0, 492, 493, 494, 495, 496, 0, 497, 498, 499, 500, 495, 495, 495]), (7, [501, 0, 502, 503, 504, 501, 505, 0, 0, 506, 507, 508, 501, 501, 501]), (2, [509, 510, 0, 0, 511, 512, 513, 514, 515, 286, 0, 516, 512, 517, 518]), (8, [482, 0, 0, 519, 520, 482, 96, 482, 0, 485, 99, 521, 482, 482, 482])]
private def br_3 : List (Nat × List Nat) := [(14, [0, 487, 487, 487, 487, 488, 0, 97, 98, 489, 490, 491, 488, 488, 0]), (0, [0, 0, 492, 522, 494, 495, 496, 0, 497, 498, 499, 500, 495, 495, 495]), (7, [501, 0, 502, 523, 504, 501, 505, 0, 0, 506, 507, 508, 501, 501, 501]), (2, [509, 510, 0, 0, 511, 512, 513, 514, 515, 286, 0, 516, 512, 517, 518]), (11, [458, 459, 459, 0, 0, 101, 102, 461, 462, 463, 459, 0, 126, 464, 465]), (4, [449, 450, 450, 450, 0, 0, 460, 451, 452, 453, 454, 455, 0, 456, 457]), (4, [449, 450, 450, 450, 0, 0, 103, 451, 452, 453, 454, 455, 0, 456, 457]), (9, [466, 151, 0, 0, 467, 104, 154, 468, 469, 0, 470, 471, 115, 472, 473]), (10, [474, 475, 475, 0, 105, 476, 110, 477, 478, 479, 0, 0, 476, 480, 481]), (8, [482, 0, 0, 483, 484, 482, 106, 482, 0, 485, 109, 486, 482, 482, 482]), (14, [0, 487, 487, 487, 487, 488, 0, 107, 108, 489, 490, 491, 488, 488, 0]), (0, [0, 0, 492, 493, 494, 495, 496, 0, 497, 498, 499, 500, 495, 495, 495]), (7, [501, 0, 502, 503, 504, 501, 505, 0, 0, 506, 507, 508, 501, 501, 501]), (2, [509, 510, 0, 0, 511, 512, 513, 514, 515, 286, 0, 516, 512, 517, 518]), (8, [482, 0, 0, 519, 520, 482, 111, 482, 0, 485, 114, 521, 482, 482, 482]), (14, [0, 487, 487, 487, 487, 488, 0, 112, 113, 489, 490, 491, 488, 488, 0]), (0, [0, 0, 492, 522, 494, 495, 496, 0, 497, 498, 499, 500, 495, 495, 495]), (7, [501, 0, 502, 523, 504, 501, 505, 0, 0, 506, 507, 508, 501, 501, 501]), (2, [509, 510, 0, 0, 511, 512, 513, 514, 515, 286, 0, 516, 512, 517, 518]), (10, [474, 475, 475, 0, 116, 476, 121, 477, 478, 479, 0, 0, 476, 480, 481]), (8, [482, 0, 0, 483, 484, 482, 117, 482, 0, 485, 120, 486, 482, 482, 482]), (14, [0, 487, 487, 487, 487, 488, 0, 118, 119, 489, 490, 491, 488, 488, 0]), (0, [0, 0, 492, 493, 494, 495, 496, 0, 497, 498, 499, 500, 495, 495, 495]), (7, [501, 0, 502, 503, 504, 501, 505, 0, 0, 506, 507, 508, 501, 501, 501]), (2, [509, 510, 0, 0, 511, 512, 513, 514, 515, 286, 0, 516, 512, 517, 518]), (8, [482, 0, 0, 519, 520, 482, 122, 482, 0, 485, 125, 521, 482, 482, 482]), (14, [0, 487, 487, 487, 487, 488, 0, 123, 124, 489, 490, 491, 488, 488, 0]), (0, [0, 0, 492, 522, 494, 495, 496, 0, 497, 498, 499, 500, 495, 495, 495]), (7, [501, 0, 502, 523, 504, 501, 505, 0, 0, 506, 507, 508, 501, 501, 501]), (2, [509, 510, 0, 0, 511, 512, 513, 514, 515, 286, 0, 516, 512, 517, 518]), (4, [449, 450, 450, 450, 0, 0, 460, 451, 452, 453, 454, 455, 0, 456, 457]), (13, [428, 128, 429, 430, 431, 0, 0, 432, 433, 434, 435, 436, 437, 0, 438])]
private def br_4 : List (Nat × List Nat) := [(4, [449, 450, 450, 450, 0, 0, 129, 451, 452, 453, 454, 455, 0, 456, 130]), (5, [524, 525, 525, 525, 526, 0, 0, 527, 528, 529, 530, 531, 532, 532, 0]), (5, [524, 525, 525, 525, 526, 0, 0, 527, 528, 529, 530, 531, 533, 533, 0]), (5, [534, 269, 535, 269, 536, 0, 0, 537, 538, 269, 539, 540, 541, 541, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(522, 32245), (586, 32181), (8778, 23989), (16938, 15829), (523, 31796), (15, 28720), (15, 28704), (523, 32180), (523, 32052), (15, 31792), (15, 30768), (16939, 15444), (14, 28784), (14, 28768), (16939, 15828), (16939, 15700), (14, 31856), (14, 30832), (515, 31868), (514, 32253), (16947, 15436), (16931, 15452), (578, 32189), (642, 31868), (770, 31868), (20019, 12364), (18995, 13388), (8770, 23997), (16899, 15484), (14, 29153), (14, 29169), (14, 29665)]
private def lf_1 : List (Nat × Nat) := [(14, 32241), (14, 31217), (3095, 28776), (3094, 29161), (3158, 29097), (3222, 28776), (3350, 28776), (3606, 29161), (11350, 20905), (19479, 12392), (3079, 28792), (3078, 29177), (19495, 12376), (3142, 29113), (3206, 28792), (3334, 28792), (3590, 29177), (538, 32229), (11334, 20921), (19463, 12408), (3, 32380), (16427, 15956), (16435, 15948), (16419, 15964), (66, 32189), (130, 32380), (258, 32380), (19507, 12876), (18483, 13900), (8258, 23997), (16387, 15996), (3095, 29288)]
private def lf_2 : List (Nat × Nat) := [(3094, 29673), (3222, 29288), (3350, 29288), (19479, 12904), (3079, 29304), (3078, 29689), (19495, 12888), (3206, 29304), (3334, 29304), (19463, 12920), (14, 29681), (14, 32753), (14, 31729), (650, 31796), (142, 28720), (142, 28704), (650, 32052), (142, 31792), (142, 30768), (650, 31861), (142, 28785), (142, 28769), (650, 32117), (142, 31857), (142, 30833), (3094, 28777), (3158, 28713), (3222, 28777), (3350, 28777), (3606, 28777), (11350, 20521), (19606, 12393)]
private def lf_3 : List (Nat × Nat) := [(650, 31860), (142, 28784), (142, 28768), (650, 32116), (142, 31856), (142, 30832), (3078, 28793), (19622, 12377), (3142, 28729), (3206, 28793), (3334, 28793), (3590, 28793), (11334, 20537), (19590, 12409), (142, 29281), (142, 29297), (642, 28792), (770, 28792), (142, 32369), (142, 31345), (3, 32764), (138, 32373), (16435, 16332), (16419, 16348), (66, 32701), (130, 32381), (258, 32381), (19507, 13260), (18483, 14284), (8258, 24509), (16387, 16380), (3094, 29289)]
private def lf_4 : List (Nat × Nat) := [(3158, 29225), (3222, 29289), (3350, 29289), (11350, 21033), (3078, 29305), (3142, 29241), (3206, 29305), (3334, 29305), (11334, 21049), (554, 15829), (650, 15412), (3590, 12344), (142, 12336), (650, 15668), (142, 15408), (142, 14384), (30, 12320), (30, 29153), (3127, 13256), (7, 32760), (6, 32761), (55, 16328), (39, 16344), (70, 32697), (134, 29305), (262, 29305), (518, 32249), (2566, 30201), (538, 29157), (8262, 24505), (16391, 16376), (30, 31713)]
private def lf_5 : List (Nat × Nat) := [(30, 32737), (19511, 13256), (16439, 16328), (166, 12889), (142, 12320), (542, 29153), (3590, 29169), (534, 32233), (63, 15296), (142, 31601), (16447, 15296), (778, 31860), (270, 28784), (270, 28768), (270, 31856), (270, 30832), (515, 32124), (16947, 15692), (16931, 15708), (642, 32124), (20019, 12620), (18995, 13644), (16899, 15740), (270, 28897), (778, 31989), (270, 28913), (270, 29409), (270, 31985), (270, 30961), (3094, 28905), (3158, 28841), (3350, 28905)]
private def lf_6 : List (Nat × Nat) := [(3606, 28905), (11350, 20649), (3078, 28921), (3142, 28857), (3334, 28921), (3590, 28921), (11334, 20665), (3, 32636), (266, 32372), (16435, 16204), (16419, 16220), (130, 32636), (19507, 13132), (18483, 14156), (16387, 16252), (3094, 29417), (3350, 29417), (3078, 29433), (3334, 29433), (270, 29425), (270, 32497), (270, 31473), (770, 31869), (770, 28793), (270, 28785), (270, 28769), (270, 31857), (270, 30833), (770, 31804), (770, 28728), (270, 28720), (270, 28704)]
private def lf_7 : List (Nat × Nat) := [(17066, 15701), (270, 31792), (270, 30768), (3158, 29353), (11350, 21161), (30, 29665), (19511, 13128), (16431, 13136), (16431, 16208), (16431, 15184), (16447, 13120), (1546, 29157), (1546, 29173), (1546, 31221), (6, 31864), (6, 28784), (6, 28768), (6, 32376), (518, 31864), (518, 28784), (518, 28768), (1034, 29669), (3082, 29669), (518, 29153), (518, 29169), (1038, 29665), (1038, 29681), (16431, 15952), (1038, 31729), (2062, 28784), (2062, 28768), (16431, 15440)]
private def lf_8 : List (Nat × Nat) := [(16431, 14416), (1031, 30840), (1030, 30840), (17463, 14408), (17447, 14424), (2570, 30181), (1158, 30840), (1286, 30840), (1542, 30840), (17415, 14456), (1031, 31352), (1030, 31352), (17463, 14920), (17447, 14936), (1158, 31352), (1286, 31352), (17415, 14968), (2058, 30693), (7, 31352), (6, 31352), (16439, 14920), (16423, 14936), (2570, 29157), (134, 31352), (262, 31352), (17451, 14932), (16391, 14968), (518, 31225), (2062, 29665), (2062, 29681), (2062, 30689), (16431, 14928)]
private def lf_9 : List (Nat × Nat) := [(2062, 29153), (1542, 31225), (2062, 29169), (2062, 30705), (19511, 12360), (16431, 12368), (19511, 12872), (16447, 12352), (618, 15765), (618, 15380), (3190, 12296), (110, 12304), (618, 15764), (618, 15636), (3190, 12808), (110, 15376), (110, 14352), (126, 12288), (618, 32149), (618, 7573), (618, 7188), (3190, 4104), (110, 4112), (618, 7572), (618, 7444), (3190, 4616), (110, 7184), (110, 6160), (618, 23957), (31, 28768), (30, 28768), (158, 28768)]
private def lf_10 : List (Nat × Nat) := [(286, 28768), (542, 28768), (1054, 28768), (2078, 28768), (8222, 20576), (16415, 12384), (3079, 28768), (3078, 28768), (602, 32165), (3206, 28768), (3334, 28768), (3590, 28768), (11270, 20576), (19463, 12384), (515, 28768), (594, 32173), (642, 28768), (770, 28768), (3650, 29117), (2626, 30141), (8706, 24061), (16899, 12384), (1031, 28768), (1030, 28768), (602, 30117), (1158, 28768), (1286, 28768), (1542, 28768), (9222, 20576), (17415, 12384), (94, 29089), (1110, 29097)]
private def lf_11 : List (Nat × Nat) := [(3142, 29105), (94, 29601), (1110, 31145), (16446, 12737), (94, 28704), (94, 29216), (17470, 12737), (18494, 12737), (17082, 15429), (1110, 28713), (16558, 12369), (94, 28705), (16574, 12353), (16574, 12609), (94, 29217), (16574, 15425), (16574, 14401), (94, 28833), (17210, 15557), (1110, 28841), (16686, 12497), (16702, 12481), (94, 29345), (16702, 15553), (16702, 14529), (7, 28768), (6, 32249), (86, 32169), (602, 29093), (70, 32185), (134, 28768), (262, 28768)]
private def lf_12 : List (Nat × Nat) := [(2118, 30137), (8198, 24057), (16391, 12384), (1094, 29113), (1094, 29105), (1094, 31161), (1094, 28729), (1094, 28857), (63, 28736), (46, 28736), (62, 28736), (190, 28736), (318, 28736), (574, 28736), (1086, 28736), (2110, 28736), (94, 12320), (16415, 12320), (16970, 15797), (16907, 15412), (16399, 12336), (16907, 15796), (16907, 15668), (16399, 15408), (16399, 14384), (16399, 12320)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 132 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 132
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 2 (extend g_0 3 2) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 3 7

private def g_s2 : Graph := extend g_s1 14 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 14 (extend g_s2 0 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 0 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 18 (extend g_s3 6 3) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 20 (extend g_s4 1 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 32764) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 138) (b := 32373) sub' (by decide)
  · exact good_sound (a := 16435) (b := 16332) sub' (by decide)
  · exact good_sound (a := 16419) (b := 16348) sub' (by decide)
  · exact good_sound (a := 66) (b := 32701) sub' (by decide)
  · exact good_sound (a := 130) (b := 32381) sub' (by decide)
  · exact good_sound (a := 258) (b := 32381) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 19507) (b := 13260) sub' (by decide)
  · exact good_sound (a := 18483) (b := 14284) sub' (by decide)
  · exact sound deg 6 20 _ sub' cert_4
  · exact good_sound (a := 8258) (b := 24509) sub' (by decide)
  · exact good_sound (a := 16387) (b := 16380) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 650) (b := 31860) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_3
  · exact good_sound (a := 142) (b := 28784) sub' (by decide)
  · exact good_sound (a := 142) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16939) (b := 15828) sub' (by decide)
  · exact good_sound (a := 650) (b := 32116) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 142) (b := 31856) sub' (by decide)
  · exact good_sound (a := 142) (b := 30832) sub' (by decide)
  · exact good_sound (a := 142) (b := 28768) sub' (by decide)
  · exact good_sound (a := 142) (b := 28768) sub' (by decide)
  · exact good_sound (a := 142) (b := 28768) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 650) (b := 31861) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_2
  · exact good_sound (a := 142) (b := 28785) sub' (by decide)
  · exact good_sound (a := 142) (b := 28769) sub' (by decide)
  · exact good_sound (a := 142) (b := 28769) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 650) (b := 32117) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 142) (b := 31857) sub' (by decide)
  · exact good_sound (a := 142) (b := 30833) sub' (by decide)
  · exact good_sound (a := 142) (b := 28769) sub' (by decide)
  · exact good_sound (a := 142) (b := 28769) sub' (by decide)
  · exact good_sound (a := 142) (b := 28769) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16938) (b := 15829) sub' (by decide)
  · exact good_sound (a := 650) (b := 31796) sub' (by decide)
  · exact good_sound (a := 16938) (b := 15829) sub' (by decide)
  · exact good_sound (a := 142) (b := 28720) sub' (by decide)
  · exact good_sound (a := 142) (b := 28704) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 650) (b := 32052) sub' (by decide)
  · exact good_sound (a := 16938) (b := 15829) sub' (by decide)
  · exact good_sound (a := 142) (b := 31792) sub' (by decide)
  · exact good_sound (a := 142) (b := 30768) sub' (by decide)
  · exact good_sound (a := 142) (b := 28704) sub' (by decide)
  · exact good_sound (a := 142) (b := 28704) sub' (by decide)
  · exact absurd rfl hne

private def g_s5 : Graph := extend g_0 3 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 38 (extend g_s5 6 3) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 6 9

private def g_s7 : Graph := extend g_s6 1 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 44 (extend g_s7 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 46 (extend g_s7 7 9) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 270) (b := 28897) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 778) (b := 31989) sub' (by decide)
  · exact sound deg 3 44 _ sub' cert_6
  · exact good_sound (a := 270) (b := 28913) sub' (by decide)
  · exact good_sound (a := 270) (b := 28897) sub' (by decide)
  · exact good_sound (a := 270) (b := 28897) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 46 _ sub' cert_7
  · exact good_sound (a := 270) (b := 31985) sub' (by decide)
  · exact good_sound (a := 270) (b := 30961) sub' (by decide)
  · exact good_sound (a := 270) (b := 28897) sub' (by decide)
  · exact good_sound (a := 270) (b := 28897) sub' (by decide)
  · exact good_sound (a := 270) (b := 28897) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 32636) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 266) (b := 32372) sub' (by decide)
  · exact good_sound (a := 16435) (b := 16204) sub' (by decide)
  · exact good_sound (a := 16419) (b := 16220) sub' (by decide)
  · exact good_sound (a := 66) (b := 32189) sub' (by decide)
  · exact good_sound (a := 130) (b := 32636) sub' (by decide)
  · exact good_sound (a := 258) (b := 32380) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 19507) (b := 13132) sub' (by decide)
  · exact good_sound (a := 18483) (b := 14156) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 8258) (b := 23997) sub' (by decide)
  · exact good_sound (a := 16387) (b := 16252) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 778) (b := 31860) sub' (by decide)
  · exact sound deg 5 38 _ sub' cert_5
  · exact good_sound (a := 270) (b := 28784) sub' (by decide)
  · exact good_sound (a := 270) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16939) (b := 15828) sub' (by decide)
  · exact good_sound (a := 16939) (b := 15700) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 270) (b := 31856) sub' (by decide)
  · exact good_sound (a := 270) (b := 30832) sub' (by decide)
  · exact good_sound (a := 270) (b := 28768) sub' (by decide)
  · exact good_sound (a := 270) (b := 28768) sub' (by decide)
  · exact good_sound (a := 270) (b := 28768) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 55 (extend g_0 3 10) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_0 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 62 (extend g_s8 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 63 (extend g_s8 6 9) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16939) (b := 15444) sub' (by decide)
  · exact sound deg 2 62 _ sub' cert_9
  · exact good_sound (a := 2062) (b := 28784) sub' (by decide)
  · exact good_sound (a := 2062) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 16939) (b := 15828) sub' (by decide)
  · exact good_sound (a := 16939) (b := 15700) sub' (by decide)
  · exact sound deg 6 63 _ sub' cert_10
  · exact good_sound (a := 16431) (b := 15440) sub' (by decide)
  · exact good_sound (a := 16431) (b := 14416) sub' (by decide)
  · exact good_sound (a := 2062) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2062) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2062) (b := 28768) sub' (by decide)

private def g_s9 : Graph := extend g_0 3 12

private def g_s10 : Graph := extend g_s9 6 5

private def g_s11 : Graph := extend g_s10 13 1

private def g_s12 : Graph := extend g_s11 12 1

private def g_s13 : Graph := extend g_s12 4 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 77 (extend g_s13 11 6) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 28768) sub' (by decide)
  · exact good_sound (a := 3078) (b := 28768) sub' (by decide)
  · exact good_sound (a := 3078) (b := 28768) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 602) (b := 32165) sub' (by decide)
  · exact sound deg 6 77 _ sub' cert_11
  · exact good_sound (a := 3206) (b := 28768) sub' (by decide)
  · exact good_sound (a := 3334) (b := 28768) sub' (by decide)
  · exact good_sound (a := 3590) (b := 28768) sub' (by decide)
  · exact good_sound (a := 3078) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 602) (b := 32165) sub' (by decide)
  · exact good_sound (a := 11270) (b := 20576) sub' (by decide)
  · exact good_sound (a := 19463) (b := 12384) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 28768) sub' (by decide)
  · exact good_sound (a := 30) (b := 28768) sub' (by decide)
  · exact good_sound (a := 30) (b := 28768) sub' (by decide)
  · exact good_sound (a := 30) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact good_sound (a := 158) (b := 28768) sub' (by decide)
  · exact good_sound (a := 286) (b := 28768) sub' (by decide)
  · exact good_sound (a := 542) (b := 28768) sub' (by decide)
  · exact good_sound (a := 1054) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2078) (b := 28768) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8222) (b := 20576) sub' (by decide)
  · exact good_sound (a := 16415) (b := 12384) sub' (by decide)

private def g_s14 : Graph := extend g_s11 12 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 101 (extend g_s14 11 5) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s14 11 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 103 (extend g_s15 4 6) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 28768) sub' (by decide)
  · exact good_sound (a := 30) (b := 28768) sub' (by decide)
  · exact good_sound (a := 30) (b := 28768) sub' (by decide)
  · exact good_sound (a := 30) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 103 _ sub' cert_13
  · exact good_sound (a := 158) (b := 28768) sub' (by decide)
  · exact good_sound (a := 286) (b := 28768) sub' (by decide)
  · exact good_sound (a := 542) (b := 28768) sub' (by decide)
  · exact good_sound (a := 1054) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2078) (b := 28768) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8222) (b := 20576) sub' (by decide)
  · exact good_sound (a := 16415) (b := 12384) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 126 (extend g_s14 11 12) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3079) (b := 28768) sub' (by decide)
  · exact good_sound (a := 3078) (b := 28768) sub' (by decide)
  · exact good_sound (a := 3078) (b := 28768) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 101 _ sub' cert_12
  · exact node_15 deg sub'
  · exact good_sound (a := 3206) (b := 28768) sub' (by decide)
  · exact good_sound (a := 3334) (b := 28768) sub' (by decide)
  · exact good_sound (a := 3590) (b := 28768) sub' (by decide)
  · exact good_sound (a := 3078) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 126 _ sub' cert_14
  · exact good_sound (a := 11270) (b := 20576) sub' (by decide)
  · exact good_sound (a := 19463) (b := 12384) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 618) (b := 7573) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 618) (b := 7188) sub' (by decide)
  · exact good_sound (a := 3190) (b := 4104) sub' (by decide)
  · exact good_sound (a := 110) (b := 4112) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 618) (b := 7572) sub' (by decide)
  · exact good_sound (a := 618) (b := 7444) sub' (by decide)
  · exact good_sound (a := 3190) (b := 4616) sub' (by decide)
  · exact good_sound (a := 110) (b := 7184) sub' (by decide)
  · exact good_sound (a := 110) (b := 6160) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 618) (b := 23957) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 618) (b := 15765) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 618) (b := 15380) sub' (by decide)
  · exact good_sound (a := 3190) (b := 12296) sub' (by decide)
  · exact good_sound (a := 110) (b := 12304) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 618) (b := 15764) sub' (by decide)
  · exact good_sound (a := 618) (b := 15636) sub' (by decide)
  · exact good_sound (a := 3190) (b := 12808) sub' (by decide)
  · exact good_sound (a := 110) (b := 15376) sub' (by decide)
  · exact good_sound (a := 110) (b := 14352) sub' (by decide)
  · exact good_sound (a := 126) (b := 12288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 618) (b := 32149) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 127 (extend g_s9 6 14) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16939) (b := 15444) sub' (by decide)
  · exact good_sound (a := 19511) (b := 12360) sub' (by decide)
  · exact good_sound (a := 16431) (b := 12368) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 16939) (b := 15828) sub' (by decide)
  · exact good_sound (a := 16939) (b := 15700) sub' (by decide)
  · exact good_sound (a := 19511) (b := 12872) sub' (by decide)
  · exact good_sound (a := 16431) (b := 15440) sub' (by decide)
  · exact good_sound (a := 16431) (b := 14416) sub' (by decide)
  · exact good_sound (a := 16447) (b := 12352) sub' (by decide)
  · exact good_sound (a := 16447) (b := 12352) sub' (by decide)
  · exact sound deg 4 127 _ sub' cert_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 131 (extend g_0 3 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 522) (b := 32245) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 586) (b := 32181) sub' (by decide)
  · exact node_1 deg sub'
  · exact node_5 deg sub'
  · exact good_sound (a := 522) (b := 32245) sub' (by decide)
  · exact sound deg 6 55 _ sub' cert_8
  · exact node_8 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 8778) (b := 23989) sub' (by decide)
  · exact sound deg 2 131 _ sub' cert_16

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29754

theorem PEqualNP.Outside.L_lib_29754 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 10], [4, 5], [5, 12], [6, 14], [0, 1], [1, 8], [1, 2], [2, 3], [3, 11], [3, 4], [5, 13], [5, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29754.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
