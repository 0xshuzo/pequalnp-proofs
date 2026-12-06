import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29858

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 6 ∧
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
  a.testBit 0 && b.testBit 6 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(1, [1, 0, 0, 0, 144, 2, 145, 3, 145, 62, 145, 126, 145, 140, 145]), (14, [0, 0, 146, 147, 148, 149, 150, 150, 150, 150, 150, 150, 150, 150, 0]), (3, [151, 152, 151, 0, 0, 0, 152, 153, 152, 154, 152, 155, 152, 156, 152]), (3, [157, 152, 157, 0, 0, 0, 152, 4, 152, 158, 152, 159, 152, 160, 152]), (4, [161, 5, 161, 162, 0, 0, 0, 163, 6, 164, 38, 165, 50, 166, 58]), (14, [0, 0, 167, 168, 169, 170, 171, 171, 171, 171, 171, 171, 171, 171, 0]), (6, [7, 172, 173, 174, 175, 176, 0, 0, 0, 32, 177, 36, 178, 37, 179]), (10, [180, 8, 181, 182, 183, 184, 185, 9, 185, 30, 0, 0, 0, 186, 31]), (14, [0, 0, 167, 187, 169, 188, 189, 190, 189, 190, 189, 190, 189, 190, 0]), (8, [191, 191, 191, 191, 191, 192, 193, 10, 0, 0, 0, 194, 195, 196, 197]), (5, [198, 198, 198, 198, 199, 0, 0, 0, 11, 200, 201, 202, 203, 204, 205]), (2, [206, 207, 0, 0, 0, 208, 12, 209, 21, 210, 211, 212, 213, 214, 215]), (0, [0, 0, 0, 216, 217, 218, 13, 219, 17, 220, 221, 222, 223, 224, 225]), (7, [14, 226, 227, 228, 229, 230, 231, 0, 0, 0, 232, 15, 233, 16, 234]), (13, [0, 235, 236, 237, 238, 239, 240, 241, 240, 240, 240, 240, 240, 0, 0]), (9, [242, 243, 244, 245, 246, 247, 248, 249, 248, 0, 0, 0, 250, 251, 252]), (11, [253, 254, 255, 256, 257, 258, 259, 260, 259, 259, 259, 0, 0, 0, 261]), (7, [18, 226, 227, 228, 229, 230, 231, 0, 0, 0, 232, 19, 233, 20, 234]), (13, [0, 235, 236, 237, 238, 239, 240, 241, 240, 240, 240, 240, 240, 0, 0]), (9, [242, 243, 244, 245, 246, 247, 248, 249, 248, 0, 0, 0, 250, 251, 252]), (11, [253, 254, 255, 256, 257, 258, 259, 260, 259, 259, 259, 0, 0, 0, 261]), (0, [0, 0, 0, 216, 217, 218, 22, 219, 26, 220, 221, 222, 223, 224, 225]), (7, [23, 226, 262, 228, 229, 230, 231, 0, 0, 0, 232, 24, 233, 25, 234]), (13, [0, 235, 236, 237, 238, 239, 240, 241, 240, 240, 240, 240, 240, 0, 0]), (9, [242, 243, 244, 245, 246, 247, 248, 249, 248, 0, 0, 0, 250, 251, 252]), (11, [253, 254, 255, 256, 257, 258, 259, 260, 259, 259, 259, 0, 0, 0, 261]), (7, [27, 226, 262, 228, 229, 230, 231, 0, 0, 0, 232, 28, 233, 29, 234]), (13, [0, 235, 236, 237, 238, 239, 240, 241, 240, 240, 240, 240, 240, 0, 0]), (9, [242, 243, 244, 245, 246, 247, 248, 249, 248, 0, 0, 0, 250, 251, 252]), (11, [253, 254, 255, 256, 257, 258, 259, 260, 259, 259, 259, 0, 0, 0, 261]), (7, [263, 263, 264, 264, 265, 265, 266, 0, 0, 0, 267, 268, 269, 270, 271]), (12, [272, 273, 274, 275, 276, 277, 278, 279, 278, 279, 278, 279, 0, 0, 0])]
private def br_1 : List (Nat × List Nat) := [(8, [280, 33, 281, 282, 283, 284, 285, 286, 0, 0, 0, 287, 34, 288, 35]), (14, [0, 0, 289, 290, 291, 292, 293, 293, 189, 293, 293, 293, 293, 293, 0]), (10, [180, 294, 295, 296, 297, 298, 299, 195, 185, 299, 0, 0, 0, 186, 300]), (12, [272, 301, 302, 303, 304, 305, 306, 307, 278, 306, 306, 306, 0, 0, 0]), (9, [308, 309, 308, 310, 308, 247, 311, 311, 308, 0, 0, 0, 312, 313, 314]), (11, [315, 316, 315, 317, 315, 258, 318, 318, 315, 318, 319, 0, 0, 0, 320]), (8, [39, 321, 281, 322, 283, 323, 285, 324, 0, 0, 0, 46, 325, 49, 326]), (5, [327, 40, 327, 327, 328, 0, 0, 0, 329, 330, 41, 331, 44, 332, 45]), (13, [0, 333, 334, 335, 336, 337, 338, 338, 338, 338, 338, 338, 338, 0, 0]), (9, [42, 339, 340, 341, 342, 343, 344, 344, 344, 0, 0, 0, 345, 43, 346]), (13, [0, 347, 348, 349, 350, 337, 351, 352, 351, 352, 351, 351, 351, 0, 0]), (11, [353, 354, 355, 356, 357, 358, 359, 360, 359, 360, 359, 0, 0, 0, 361]), (10, [362, 363, 181, 364, 183, 184, 185, 203, 185, 203, 0, 0, 0, 365, 366]), (12, [367, 368, 369, 370, 371, 372, 373, 373, 373, 373, 373, 373, 0, 0, 0]), (10, [362, 47, 181, 182, 183, 184, 185, 374, 185, 375, 0, 0, 0, 365, 48]), (14, [0, 0, 376, 377, 378, 379, 380, 380, 380, 380, 189, 380, 380, 380, 0]), (12, [367, 381, 382, 383, 384, 385, 386, 387, 386, 387, 278, 386, 0, 0, 0]), (11, [388, 389, 388, 390, 388, 358, 391, 391, 391, 391, 388, 0, 0, 0, 392]), (10, [51, 393, 181, 394, 183, 395, 185, 396, 185, 396, 0, 0, 0, 56, 397]), (5, [327, 52, 327, 327, 328, 0, 0, 0, 398, 330, 399, 331, 53, 332, 55]), (13, [0, 400, 334, 335, 336, 401, 338, 338, 338, 338, 338, 338, 338, 0, 0]), (11, [54, 402, 403, 404, 405, 406, 407, 407, 407, 407, 407, 0, 0, 0, 408]), (13, [0, 409, 410, 411, 412, 401, 413, 414, 413, 414, 413, 414, 413, 0, 0]), (12, [415, 368, 369, 370, 371, 372, 373, 373, 373, 373, 373, 373, 0, 0, 0]), (12, [415, 57, 274, 416, 276, 372, 278, 417, 278, 418, 278, 419, 0, 0, 0]), (14, [0, 0, 420, 421, 422, 423, 424, 424, 424, 424, 424, 424, 189, 424, 0]), (12, [59, 425, 274, 426, 276, 427, 428, 428, 428, 428, 428, 428, 0, 0, 0]), (5, [327, 60, 327, 327, 328, 0, 0, 0, 429, 330, 430, 331, 431, 332, 61]), (13, [0, 432, 334, 335, 336, 433, 338, 338, 338, 338, 338, 338, 338, 0, 0]), (13, [0, 432, 434, 435, 436, 433, 437, 437, 437, 437, 437, 437, 437, 0, 0]), (14, [0, 0, 167, 438, 169, 439, 189, 440, 189, 63, 189, 106, 189, 115, 0]), (3, [441, 441, 442, 0, 0, 0, 152, 64, 152, 93, 152, 443, 152, 444, 152])]
private def br_2 : List (Nat × List Nat) := [(7, [445, 445, 445, 445, 446, 446, 447, 0, 0, 0, 65, 448, 87, 449, 91]), (12, [450, 450, 450, 450, 450, 450, 278, 450, 278, 66, 278, 86, 0, 0, 0]), (10, [451, 451, 451, 451, 451, 451, 452, 451, 452, 67, 0, 0, 0, 453, 454]), (4, [171, 171, 171, 455, 0, 0, 0, 163, 456, 457, 68, 458, 396, 459, 428]), (5, [460, 460, 460, 460, 461, 0, 0, 0, 462, 463, 69, 464, 203, 465, 373]), (8, [70, 466, 467, 468, 469, 470, 193, 471, 0, 0, 0, 472, 473, 474, 475]), (6, [71, 476, 289, 477, 291, 478, 0, 0, 0, 479, 479, 479, 479, 479, 479]), (2, [206, 480, 0, 0, 0, 208, 72, 209, 481, 482, 79, 483, 213, 484, 485]), (0, [0, 0, 0, 216, 217, 218, 73, 219, 486, 487, 76, 222, 223, 224, 488]), (9, [74, 489, 490, 341, 491, 343, 492, 344, 492, 0, 0, 0, 493, 75, 494]), (13, [0, 495, 496, 497, 498, 499, 500, 500, 500, 501, 500, 500, 500, 0, 0]), (11, [502, 502, 502, 502, 502, 502, 359, 502, 359, 503, 359, 0, 0, 0, 504]), (9, [77, 489, 490, 341, 491, 343, 492, 344, 492, 0, 0, 0, 493, 78, 494]), (13, [0, 495, 496, 497, 498, 499, 500, 500, 500, 501, 500, 500, 500, 0, 0]), (11, [502, 502, 502, 502, 502, 502, 359, 502, 359, 503, 359, 0, 0, 0, 504]), (0, [0, 0, 0, 216, 217, 218, 80, 219, 486, 487, 83, 222, 223, 224, 488]), (9, [81, 489, 505, 341, 491, 343, 492, 344, 492, 0, 0, 0, 493, 82, 494]), (13, [0, 495, 496, 497, 498, 499, 500, 500, 500, 501, 500, 500, 500, 0, 0]), (11, [502, 502, 502, 502, 502, 502, 359, 502, 359, 503, 359, 0, 0, 0, 504]), (9, [84, 489, 505, 341, 491, 343, 492, 344, 492, 0, 0, 0, 493, 85, 494]), (13, [0, 495, 496, 497, 498, 499, 500, 500, 500, 501, 500, 500, 500, 0, 0]), (11, [502, 502, 502, 502, 502, 502, 359, 502, 359, 503, 359, 0, 0, 0, 504]), (9, [506, 506, 507, 507, 507, 507, 508, 507, 508, 0, 0, 0, 493, 509, 510]), (4, [171, 171, 171, 455, 0, 0, 0, 163, 511, 512, 513, 458, 88, 459, 90]), (11, [89, 514, 515, 516, 517, 406, 518, 519, 518, 518, 518, 0, 0, 0, 520]), (13, [0, 521, 410, 522, 412, 401, 413, 523, 413, 524, 413, 524, 413, 0, 0]), (12, [525, 525, 525, 525, 525, 427, 428, 428, 428, 428, 428, 428, 0, 0, 0]), (4, [171, 171, 171, 455, 0, 0, 0, 163, 526, 527, 528, 458, 529, 459, 92]), (13, [0, 432, 530, 435, 531, 433, 437, 437, 437, 437, 437, 437, 437, 0, 0]), (4, [171, 171, 171, 455, 0, 0, 0, 163, 94, 457, 95, 458, 99, 459, 103]), (7, [446, 446, 446, 446, 446, 446, 532, 0, 0, 0, 456, 448, 511, 449, 526]), (7, [446, 446, 446, 446, 446, 446, 533, 0, 0, 0, 96, 448, 513, 449, 528])]
private def br_3 : List (Nat × List Nat) := [(9, [97, 489, 505, 534, 491, 343, 492, 535, 492, 0, 0, 0, 493, 98, 494]), (13, [0, 495, 496, 497, 498, 499, 500, 500, 500, 501, 500, 500, 500, 0, 0]), (11, [502, 502, 502, 502, 502, 502, 359, 502, 359, 503, 359, 0, 0, 0, 504]), (7, [446, 446, 446, 446, 446, 446, 536, 0, 0, 0, 100, 448, 101, 449, 529]), (10, [451, 451, 451, 451, 451, 451, 185, 451, 185, 396, 0, 0, 0, 453, 537]), (11, [102, 514, 515, 538, 517, 406, 518, 519, 518, 518, 518, 0, 0, 0, 520]), (13, [0, 521, 410, 539, 412, 401, 413, 523, 413, 524, 413, 524, 413, 0, 0]), (12, [104, 425, 274, 426, 276, 427, 428, 428, 428, 428, 428, 428, 0, 0, 0]), (7, [446, 446, 446, 446, 446, 540, 541, 0, 0, 0, 450, 448, 525, 449, 105]), (13, [0, 432, 530, 435, 531, 433, 437, 437, 437, 437, 437, 437, 437, 0, 0]), (3, [441, 441, 442, 0, 0, 0, 152, 107, 152, 111, 152, 159, 152, 444, 152]), (7, [445, 445, 445, 445, 446, 446, 447, 0, 0, 0, 108, 542, 109, 449, 110]), (9, [543, 543, 544, 544, 544, 544, 492, 544, 492, 0, 0, 0, 545, 546, 547]), (10, [548, 548, 181, 549, 183, 184, 185, 550, 185, 269, 0, 0, 0, 551, 552]), (12, [553, 553, 554, 555, 556, 557, 558, 559, 558, 558, 558, 558, 0, 0, 0]), (7, [446, 446, 446, 446, 446, 446, 560, 0, 0, 0, 112, 542, 113, 449, 114]), (9, [543, 543, 561, 561, 544, 544, 492, 544, 492, 0, 0, 0, 545, 546, 547]), (10, [562, 562, 562, 562, 183, 563, 185, 564, 185, 269, 0, 0, 0, 565, 552]), (12, [566, 566, 566, 566, 556, 567, 558, 568, 558, 558, 558, 558, 0, 0, 0]), (3, [441, 441, 442, 0, 0, 0, 152, 116, 152, 121, 152, 159, 152, 160, 152]), (7, [445, 445, 445, 445, 446, 446, 447, 0, 0, 0, 117, 542, 119, 569, 120]), (9, [543, 543, 544, 544, 544, 544, 492, 544, 492, 0, 0, 0, 545, 118, 547]), (11, [570, 570, 570, 570, 570, 570, 359, 570, 359, 570, 359, 0, 0, 0, 571]), (11, [570, 570, 570, 570, 570, 570, 518, 570, 518, 570, 518, 0, 0, 0, 572]), (12, [573, 573, 554, 555, 556, 557, 558, 559, 558, 558, 558, 558, 0, 0, 0]), (7, [446, 446, 446, 446, 446, 446, 560, 0, 0, 0, 122, 542, 124, 569, 125]), (9, [543, 543, 561, 561, 544, 544, 492, 544, 492, 0, 0, 0, 545, 123, 547]), (11, [570, 570, 570, 570, 570, 570, 359, 570, 359, 570, 359, 0, 0, 0, 571]), (11, [570, 570, 570, 570, 570, 570, 518, 570, 518, 570, 518, 0, 0, 0, 572]), (12, [574, 574, 574, 574, 556, 567, 558, 568, 558, 558, 558, 558, 0, 0, 0]), (14, [0, 0, 167, 575, 169, 576, 189, 577, 189, 577, 189, 127, 189, 137, 0]), (9, [544, 544, 544, 544, 544, 544, 578, 544, 578, 0, 0, 0, 128, 546, 135])]
private def br_4 : List (Nat × List Nat) := [(12, [579, 579, 579, 579, 579, 579, 278, 579, 278, 579, 278, 129, 0, 0, 0]), (4, [171, 171, 171, 455, 0, 0, 0, 163, 580, 457, 581, 582, 130, 459, 428]), (10, [131, 583, 584, 585, 586, 587, 452, 588, 452, 588, 0, 0, 0, 589, 590]), (8, [132, 591, 376, 592, 378, 593, 193, 594, 0, 0, 0, 595, 595, 595, 595]), (6, [133, 596, 597, 598, 599, 600, 0, 0, 0, 479, 601, 602, 602, 602, 602]), (11, [134, 603, 604, 516, 605, 406, 606, 519, 606, 519, 606, 0, 0, 0, 607]), (13, [0, 608, 609, 610, 611, 612, 613, 613, 613, 613, 613, 614, 613, 0, 0]), (4, [171, 171, 171, 455, 0, 0, 0, 163, 615, 457, 616, 582, 617, 459, 136]), (13, [0, 432, 618, 435, 619, 433, 437, 437, 437, 437, 437, 437, 437, 0, 0]), (9, [544, 544, 544, 544, 544, 544, 578, 544, 578, 0, 0, 0, 138, 620, 139]), (11, [621, 621, 570, 570, 570, 570, 606, 570, 606, 570, 606, 0, 0, 0, 622]), (12, [623, 623, 624, 625, 626, 627, 510, 628, 510, 628, 510, 510, 0, 0, 0]), (14, [0, 0, 629, 630, 631, 632, 633, 633, 633, 633, 633, 633, 633, 141, 0]), (11, [570, 570, 634, 635, 636, 637, 638, 638, 638, 638, 638, 0, 0, 0, 142]), (4, [171, 171, 171, 455, 0, 0, 0, 163, 639, 457, 640, 582, 641, 642, 143]), (13, [0, 432, 643, 435, 644, 433, 437, 437, 437, 437, 437, 437, 437, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(10925, 21842), (10941, 21826), (3, 32764), (3, 32760), (3, 32752), (3, 32736), (3, 32704), (13, 32738), (10933, 21834), (10893, 21858), (10765, 21986), (10253, 22498), (8205, 24546), (13, 32706), (10765, 21954), (10253, 22466), (8205, 24514), (21, 32746), (29, 32706), (10901, 21866), (10781, 21954), (10269, 22466), (8221, 24514), (10923, 21844), (23, 32744), (10927, 21840), (23, 32736), (23, 32704), (12053, 106), (12203, 84), (12055, 104), (12207, 80)]
private def lf_1 : List (Nat × Nat) := [(12063, 96), (11029, 21610), (12053, 20586), (12053, 16490), (1309, 31426), (10923, 1364), (10883, 1400), (10927, 1360), (10895, 1376), (10943, 1344), (9501, 23234), (1303, 31464), (1311, 31456), (10943, 21824), (1311, 31424), (287, 1728), (1679, 352), (1727, 320), (10527, 1728), (12575, 1728), (8479, 1728), (16671, 1728), (47, 1984), (63, 1984), (11839, 448), (11327, 448), (10303, 1984), (12351, 1984), (8255, 1984), (16447, 1984), (5, 32762), (7, 1984)]
private def lf_2 : List (Nat × Nat) := [(10917, 21850), (10885, 21882), (11783, 448), (11271, 448), (10247, 1984), (12295, 1984), (8199, 1984), (16391, 1984), (10937, 21830), (10929, 21830), (10913, 21854), (10881, 21886), (11777, 448), (11265, 448), (10241, 22526), (12289, 1984), (8193, 24574), (16385, 1984), (12093, 194), (12091, 196), (12087, 200), (12079, 208), (12063, 224), (12095, 192), (11071, 1216), (12093, 20674), (12093, 16578), (21821, 10946), (131, 16252), (131, 16248), (131, 16240), (131, 16224)]
private def lf_3 : List (Nat × Nat) := [(131, 16192), (21823, 10944), (829, 30914), (11581, 706), (10427, 836), (11575, 712), (10415, 848), (11551, 736), (10431, 832), (11583, 704), (11581, 21186), (9021, 22722), (11581, 17090), (2877, 24770), (13629, 2754), (8379, 3908), (13623, 2760), (8367, 3920), (13599, 2784), (8383, 3904), (13631, 2752), (13629, 19138), (12075, 212), (131, 1856), (143, 1856), (191, 1856), (1823, 192), (11037, 21698), (10431, 1856), (12479, 1856), (8383, 1856), (16575, 1856)]
private def lf_4 : List (Nat × Nat) := [(5405, 27330), (17693, 6850), (10923, 5460), (17687, 6888), (10927, 5456), (17695, 6880), (10943, 5440), (17695, 6848), (285, 32450), (11947, 340), (11907, 376), (11951, 336), (11919, 352), (11967, 320), (405, 32362), (10525, 22210), (8477, 24258), (427, 32340), (279, 32488), (431, 32336), (287, 32480), (287, 32448), (12573, 1730), (12715, 1620), (12567, 1768), (12719, 1616), (12575, 1760), (12735, 1600), (12573, 18114), (16669, 7874), (16811, 7764), (16663, 7912)]
private def lf_5 : List (Nat × Nat) := [(16815, 7760), (16671, 7904), (16831, 7744), (16671, 7872), (789, 30826), (11549, 706), (11543, 744), (11551, 704), (11549, 21186), (8981, 22634), (11549, 17090), (2837, 24682), (13597, 2754), (13591, 2792), (13599, 2752), (3861, 24682), (13597, 19138), (11293, 450), (11287, 488), (11295, 480), (11295, 448), (11293, 20930), (11293, 16834), (45, 32706), (61, 32706), (317, 32450), (10813, 21954), (10301, 22466), (8253, 24514), (21533, 11202), (43, 16340), (55, 16328)]
private def lf_6 : List (Nat × Nat) := [(47, 16336), (21535, 11232), (47, 16320), (11325, 962), (11307, 980), (11319, 968), (11311, 976), (11295, 992), (11327, 960), (11325, 21442), (11325, 17346), (21565, 11202), (683, 15700), (21559, 11208), (687, 15696), (703, 15680), (21567, 11200), (3133, 25538), (13373, 3010), (8875, 3412), (13367, 3016), (8879, 3408), (13343, 3040), (8895, 3392), (13375, 3008), (13373, 19394), (1053, 31682), (12349, 1986), (12343, 1992), (9245, 23490), (12349, 18370), (5149, 27586)]
private def lf_7 : List (Nat × Nat) := [(16445, 8130), (16427, 8148), (16439, 8136), (16431, 8144), (10895, 5472), (16447, 8128), (1685, 31082), (1565, 31170), (1707, 31060), (1047, 31720), (1711, 31056), (1055, 31712), (1055, 31680), (17437, 7106), (18091, 6484), (17431, 7144), (18095, 6480), (17439, 7136), (18111, 6464), (17439, 7104), (3101, 25026), (13341, 3010), (13335, 3048), (13343, 3008), (13341, 19394), (12317, 1986), (12311, 2024), (12319, 2016), (12319, 1984), (12317, 18370), (1341, 31426), (1085, 31682)]
private def lf_8 : List (Nat × Nat) := [(20509, 12226), (20511, 12256), (12349, 4034), (12331, 4052), (12343, 4040), (12335, 4048), (12319, 4064), (12351, 4032), (12349, 20418), (20541, 12226), (2731, 13652), (20535, 12232), (2735, 13648), (2751, 13632), (20543, 12224), (4125, 28610), (10883, 5496), (6805, 25962), (6685, 26050), (6173, 26562), (6827, 25940), (4119, 28648), (6831, 25936), (4127, 28640), (4127, 28608), (16413, 8130), (16407, 8168), (16415, 8160), (16415, 8128), (5437, 27330), (5181, 27586), (4157, 28610)]
private def lf_9 : List (Nat × Nat) := [(16413, 16322), (16415, 16352), (16427, 16340), (16407, 16360), (16431, 16336), (16415, 16320), (10755, 22008), (10755, 21984), (10755, 21952), (11, 32704), (15, 32704), (10255, 22464), (8207, 24512), (143, 32576), (191, 32576), (11779, 192), (10431, 22336), (8383, 24384), (5311, 27456), (1215, 31552), (6847, 1344), (9407, 23360), (17599, 6976), (31, 32704), (11029, 21738), (10773, 21994), (10271, 22464), (8223, 24512), (47, 32704), (63, 32704), (11061, 21706), (10805, 21962)]
private def lf_10 : List (Nat × Nat) := [(10303, 22464), (8255, 24512), (1589, 458), (1707, 340), (1591, 456), (1711, 336), (1567, 480), (1599, 448), (1589, 31178), (1589, 29130), (1589, 25034), (1589, 16842), (445, 32322), (1559, 104), (1567, 96), (447, 32320), (7, 32704), (263, 32448), (10757, 22010), (10247, 22464), (8199, 24512), (16391, 8128), (257, 32510), (10753, 22014), (16385, 8128), (11453, 834), (11451, 836), (11439, 848), (11455, 832), (11455, 21312), (11455, 17216), (21693, 11074)]
private def lf_11 : List (Nat × Nat) := [(515, 15868), (515, 15864), (515, 15856), (515, 15840), (515, 15808), (21695, 11072), (3263, 25408), (13503, 2880), (13503, 19264), (11435, 852), (515, 7616), (703, 7488), (7359, 832), (8895, 7488), (17087, 7488), (12053, 20714), (11797, 20714), (11285, 20714), (12477, 3906), (12459, 3924), (12311, 4072), (12463, 3920), (12479, 3904), (12319, 4032), (12479, 20288), (20669, 12098), (20503, 12264), (20511, 12224), (20671, 12096), (4287, 28480), (12053, 16618), (11797, 16618)]
private def lf_12 : List (Nat × Nat) := [(11285, 16618), (12309, 16618), (16555, 16212), (16559, 16208), (12063, 192), (11295, 192), (11447, 840), (11295, 960), (12319, 192), (12319, 18368), (12471, 3912), (20663, 12104), (16415, 224), (16415, 192), (10429, 22338), (515, 32192), (703, 32064), (11453, 21314), (8895, 23872), (11453, 17218), (1539, 30912), (10755, 1528), (10755, 1472), (9731, 22720), (12477, 18242), (5635, 26816), (16555, 8020), (10755, 5624), (16559, 8016), (16527, 8032), (16575, 8000), (10755, 5568)]
private def lf_13 : List (Nat × Nat) := [(11791, 192), (527, 32192), (1551, 30912), (10767, 1504), (10767, 1472), (9743, 22720), (5647, 26816), (10767, 5600), (10767, 5568), (8381, 24386), (2751, 30016), (13501, 19266), (12477, 20290), (5635, 24768), (5647, 24768), (10243, 22520), (10243, 22496), (10243, 22464), (10243, 960), (4799, 27968), (11541, 21226), (11285, 21482), (10261, 22506), (6165, 2026), (6827, 1364), (6167, 2024), (6831, 1360), (6175, 2016), (6175, 1984), (6165, 26602), (6165, 18410), (1725, 31042)]
private def lf_14 : List (Nat × Nat) := [(6167, 488), (6175, 480), (6175, 448), (1727, 31040), (445, 30786), (427, 30804), (6167, 104), (431, 30800), (6175, 96), (447, 31808), (447, 30784), (12989, 3394), (12971, 3412), (12975, 3408), (12991, 3392), (12991, 19776), (21181, 11586), (2051, 14332), (2051, 14328), (2051, 14320), (2051, 14304), (2051, 14272), (21183, 11584), (11541, 17130), (11285, 17386), (12309, 17386), (17067, 15700), (17071, 15696), (8893, 23874), (2051, 30656), (12989, 19778), (6147, 25536)]
private def lf_15 : List (Nat × Nat) := [(17067, 7508), (10243, 6136), (17071, 7504), (10243, 6112), (10243, 6080), (8195, 24572), (8195, 24568), (8195, 24560), (8195, 24544), (8195, 24512), (8195, 4092), (8195, 4088), (8195, 4080), (8195, 4064), (8195, 4032), (13589, 19178), (13333, 19434), (12309, 20458), (8213, 24554), (19115, 13652), (19119, 13648)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 144 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 144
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
private theorem cert_0 : check 2 1 (extend g_0 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 2 (extend g_0 1 5) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 1 7

private def g_s2 : Graph := extend g_s1 3 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 5 (extend g_s2 4 1) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 4 8

private def g_s4 : Graph := extend g_s3 6 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 8 (extend g_s4 10 1) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 10 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 10 (extend g_s5 8 7) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 287) (b := 1728) sub' (by decide)
  · exact good_sound (a := 287) (b := 1728) sub' (by decide)
  · exact good_sound (a := 287) (b := 1728) sub' (by decide)
  · exact good_sound (a := 287) (b := 1728) sub' (by decide)
  · exact good_sound (a := 287) (b := 1728) sub' (by decide)
  · exact good_sound (a := 1679) (b := 352) sub' (by decide)
  · exact good_sound (a := 1727) (b := 320) sub' (by decide)
  · exact sound deg 6 10 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10527) (b := 1728) sub' (by decide)
  · exact good_sound (a := 12575) (b := 1728) sub' (by decide)
  · exact good_sound (a := 8479) (b := 1728) sub' (by decide)
  · exact good_sound (a := 16671) (b := 1728) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 30 (extend g_s4 10 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 31 (extend g_s4 10 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1309) (b := 31426) sub' (by decide)
  · exact sound deg 2 8 _ sub' cert_3
  · exact good_sound (a := 10923) (b := 1364) sub' (by decide)
  · exact good_sound (a := 10883) (b := 1400) sub' (by decide)
  · exact good_sound (a := 10927) (b := 1360) sub' (by decide)
  · exact good_sound (a := 10895) (b := 1376) sub' (by decide)
  · exact good_sound (a := 10943) (b := 1344) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 10943) (b := 1344) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9501) (b := 23234) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 32 (extend g_s3 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 36 (extend g_s3 6 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 37 (extend g_s3 6 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_4 deg sub'
  · exact good_sound (a := 12053) (b := 106) sub' (by decide)
  · exact good_sound (a := 12203) (b := 84) sub' (by decide)
  · exact good_sound (a := 12055) (b := 104) sub' (by decide)
  · exact good_sound (a := 12207) (b := 80) sub' (by decide)
  · exact good_sound (a := 12063) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 32 _ sub' cert_7
  · exact good_sound (a := 11029) (b := 21610) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_8
  · exact good_sound (a := 12053) (b := 20586) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_9
  · exact good_sound (a := 12053) (b := 16490) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 38 (extend g_s2 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 50 (extend g_s2 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 58 (extend g_s2 4 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21) (b := 32746) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_2
  · exact good_sound (a := 21) (b := 32746) sub' (by decide)
  · exact good_sound (a := 29) (b := 32706) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10901) (b := 21866) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 10781) (b := 21954) sub' (by decide)
  · exact sound deg 5 38 _ sub' cert_10
  · exact good_sound (a := 10269) (b := 22466) sub' (by decide)
  · exact sound deg 5 50 _ sub' cert_11
  · exact good_sound (a := 8221) (b := 24514) sub' (by decide)
  · exact sound deg 4 58 _ sub' cert_12

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13) (b := 32706) sub' (by decide)
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)
  · exact good_sound (a := 13) (b := 32706) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)
  · exact good_sound (a := 10765) (b := 21954) sub' (by decide)
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)
  · exact good_sound (a := 10253) (b := 22466) sub' (by decide)
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)
  · exact good_sound (a := 8205) (b := 24514) sub' (by decide)
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)

private def g_s6 : Graph := extend g_0 1 9

private def g_s7 : Graph := extend g_s6 14 9

private def g_s8 : Graph := extend g_s7 3 7

private def g_s9 : Graph := extend g_s8 7 10

private def g_s10 : Graph := extend g_s9 12 9

private def g_s11 : Graph := extend g_s10 10 9

private def g_s12 : Graph := extend g_s11 4 10

private def g_s13 : Graph := extend g_s12 5 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 70 (extend g_s13 8 0) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 70 _ sub' cert_13
  · exact good_sound (a := 1589) (b := 458) sub' (by decide)
  · exact good_sound (a := 1707) (b := 340) sub' (by decide)
  · exact good_sound (a := 1591) (b := 456) sub' (by decide)
  · exact good_sound (a := 1711) (b := 336) sub' (by decide)
  · exact good_sound (a := 1567) (b := 480) sub' (by decide)
  · exact good_sound (a := 1727) (b := 320) sub' (by decide)
  · exact good_sound (a := 1599) (b := 448) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1589) (b := 31178) sub' (by decide)
  · exact good_sound (a := 1589) (b := 29130) sub' (by decide)
  · exact good_sound (a := 1589) (b := 25034) sub' (by decide)
  · exact good_sound (a := 1589) (b := 16842) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 47) (b := 32704) sub' (by decide)
  · exact good_sound (a := 47) (b := 32704) sub' (by decide)
  · exact good_sound (a := 47) (b := 32704) sub' (by decide)
  · exact good_sound (a := 47) (b := 32704) sub' (by decide)
  · exact good_sound (a := 63) (b := 32704) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 11061) (b := 21706) sub' (by decide)
  · exact good_sound (a := 10805) (b := 21962) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 10303) (b := 22464) sub' (by decide)
  · exact good_sound (a := 12351) (b := 1984) sub' (by decide)
  · exact good_sound (a := 8255) (b := 24512) sub' (by decide)
  · exact good_sound (a := 16447) (b := 8128) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 23) (b := 32704) sub' (by decide)
  · exact good_sound (a := 23) (b := 32704) sub' (by decide)
  · exact good_sound (a := 23) (b := 32704) sub' (by decide)
  · exact good_sound (a := 31) (b := 32704) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10901) (b := 21866) sub' (by decide)
  · exact good_sound (a := 11029) (b := 21738) sub' (by decide)
  · exact good_sound (a := 10773) (b := 21994) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 10271) (b := 22464) sub' (by decide)
  · exact good_sound (a := 12319) (b := 1984) sub' (by decide)
  · exact good_sound (a := 8223) (b := 24512) sub' (by decide)
  · exact good_sound (a := 16415) (b := 8128) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1215) (b := 31552) sub' (by decide)
  · exact good_sound (a := 1215) (b := 31552) sub' (by decide)
  · exact good_sound (a := 1215) (b := 31552) sub' (by decide)
  · exact good_sound (a := 1215) (b := 31552) sub' (by decide)
  · exact good_sound (a := 1215) (b := 31552) sub' (by decide)
  · exact good_sound (a := 1215) (b := 31552) sub' (by decide)
  · exact good_sound (a := 6847) (b := 1344) sub' (by decide)
  · exact good_sound (a := 1215) (b := 31552) sub' (by decide)
  · exact good_sound (a := 6847) (b := 1344) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9407) (b := 23360) sub' (by decide)
  · exact good_sound (a := 17599) (b := 6976) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 86 (extend g_s9 12 11) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5311) (b := 27456) sub' (by decide)
  · exact good_sound (a := 5311) (b := 27456) sub' (by decide)
  · exact good_sound (a := 5311) (b := 27456) sub' (by decide)
  · exact good_sound (a := 5311) (b := 27456) sub' (by decide)
  · exact good_sound (a := 5311) (b := 27456) sub' (by decide)
  · exact good_sound (a := 5311) (b := 27456) sub' (by decide)
  · exact good_sound (a := 10943) (b := 5440) sub' (by decide)
  · exact good_sound (a := 5311) (b := 27456) sub' (by decide)
  · exact good_sound (a := 10943) (b := 5440) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 10943) (b := 5440) sub' (by decide)
  · exact sound deg 2 86 _ sub' cert_14
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 87 (extend g_s8 7 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 91 (extend g_s8 7 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 143) (b := 32576) sub' (by decide)
  · exact good_sound (a := 143) (b := 32576) sub' (by decide)
  · exact good_sound (a := 143) (b := 32576) sub' (by decide)
  · exact good_sound (a := 143) (b := 32576) sub' (by decide)
  · exact good_sound (a := 191) (b := 32576) sub' (by decide)
  · exact good_sound (a := 191) (b := 32576) sub' (by decide)
  · exact good_sound (a := 11779) (b := 192) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 10431) (b := 22336) sub' (by decide)
  · exact sound deg 4 87 _ sub' cert_15
  · exact good_sound (a := 8383) (b := 24384) sub' (by decide)
  · exact sound deg 3 91 _ sub' cert_16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 5 93 (extend g_s7 3 9) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11) (b := 32704) sub' (by decide)
  · exact good_sound (a := 11) (b := 32704) sub' (by decide)
  · exact good_sound (a := 15) (b := 32704) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)
  · exact sound deg 5 93 _ sub' cert_17
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)
  · exact good_sound (a := 10255) (b := 22464) sub' (by decide)
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)
  · exact good_sound (a := 8207) (b := 24512) sub' (by decide)
  · exact good_sound (a := 10933) (b := 21834) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 4 106 (extend g_s6 14 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 5 115 (extend g_s6 14 13) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10923) (b := 21844) sub' (by decide)
  · exact good_sound (a := 10755) (b := 22008) sub' (by decide)
  · exact good_sound (a := 10927) (b := 21840) sub' (by decide)
  · exact good_sound (a := 10755) (b := 21984) sub' (by decide)
  · exact good_sound (a := 10943) (b := 21824) sub' (by decide)
  · exact good_sound (a := 10755) (b := 21952) sub' (by decide)
  · exact good_sound (a := 10943) (b := 21824) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 10943) (b := 21824) sub' (by decide)
  · exact sound deg 4 106 _ sub' cert_18
  · exact good_sound (a := 10943) (b := 21824) sub' (by decide)
  · exact sound deg 5 115 _ sub' cert_19
  · exact absurd rfl hne

private def g_s14 : Graph := extend g_0 1 11

private def g_s15 : Graph := extend g_s14 14 11

private def g_s16 : Graph := extend g_s15 9 12

private def g_s17 : Graph := extend g_s16 12 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 130 (extend g_s17 4 12) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 23) (b := 32704) sub' (by decide)
  · exact good_sound (a := 23) (b := 32704) sub' (by decide)
  · exact good_sound (a := 23) (b := 32704) sub' (by decide)
  · exact good_sound (a := 31) (b := 32704) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10901) (b := 21866) sub' (by decide)
  · exact good_sound (a := 11541) (b := 21226) sub' (by decide)
  · exact good_sound (a := 10773) (b := 21994) sub' (by decide)
  · exact good_sound (a := 11285) (b := 21482) sub' (by decide)
  · exact good_sound (a := 10261) (b := 22506) sub' (by decide)
  · exact sound deg 6 130 _ sub' cert_20
  · exact good_sound (a := 8223) (b := 24512) sub' (by decide)
  · exact good_sound (a := 16415) (b := 8128) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4799) (b := 27968) sub' (by decide)
  · exact good_sound (a := 4799) (b := 27968) sub' (by decide)
  · exact good_sound (a := 4799) (b := 27968) sub' (by decide)
  · exact good_sound (a := 4799) (b := 27968) sub' (by decide)
  · exact good_sound (a := 4799) (b := 27968) sub' (by decide)
  · exact good_sound (a := 4799) (b := 27968) sub' (by decide)
  · exact good_sound (a := 10943) (b := 5440) sub' (by decide)
  · exact good_sound (a := 4799) (b := 27968) sub' (by decide)
  · exact good_sound (a := 10943) (b := 5440) sub' (by decide)
  · exact good_sound (a := 4799) (b := 27968) sub' (by decide)
  · exact good_sound (a := 10943) (b := 5440) sub' (by decide)
  · exact node_17 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 135 (extend g_s15 9 14) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 703) (b := 32064) sub' (by decide)
  · exact good_sound (a := 703) (b := 32064) sub' (by decide)
  · exact good_sound (a := 703) (b := 32064) sub' (by decide)
  · exact good_sound (a := 703) (b := 32064) sub' (by decide)
  · exact good_sound (a := 703) (b := 32064) sub' (by decide)
  · exact good_sound (a := 703) (b := 32064) sub' (by decide)
  · exact good_sound (a := 10243) (b := 960) sub' (by decide)
  · exact good_sound (a := 703) (b := 32064) sub' (by decide)
  · exact good_sound (a := 10243) (b := 960) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 8895) (b := 23872) sub' (by decide)
  · exact sound deg 3 135 _ sub' cert_21

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 137 (extend g_s14 14 13) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10923) (b := 21844) sub' (by decide)
  · exact good_sound (a := 10243) (b := 22520) sub' (by decide)
  · exact good_sound (a := 10927) (b := 21840) sub' (by decide)
  · exact good_sound (a := 10243) (b := 22496) sub' (by decide)
  · exact good_sound (a := 10943) (b := 21824) sub' (by decide)
  · exact good_sound (a := 10243) (b := 22464) sub' (by decide)
  · exact good_sound (a := 10943) (b := 21824) sub' (by decide)
  · exact good_sound (a := 10243) (b := 22464) sub' (by decide)
  · exact good_sound (a := 10943) (b := 21824) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 10943) (b := 21824) sub' (by decide)
  · exact sound deg 3 137 _ sub' cert_22
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 5 140 (extend g_0 1 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10925) (b := 21842) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_1
  · exact good_sound (a := 10941) (b := 21826) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 10941) (b := 21826) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 10941) (b := 21826) sub' (by decide)
  · exact node_14 deg sub'
  · exact good_sound (a := 10941) (b := 21826) sub' (by decide)
  · exact sound deg 5 140 _ sub' cert_23
  · exact good_sound (a := 10941) (b := 21826) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29858

theorem PEqualNP.Outside.L_lib_29858 : let N : List (List ℕ) := [[1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7], [7, 8], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [13, 14], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29858.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
