import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29846

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 3], [0, 6], [3, 10], [4, 8], [8, 11], [1, 12], [0, 7], [2, 9], [1, 5], [0, 2], [3, 4], [5, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 1 && b.testBit 8 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 199, 199, 62, 199, 0, 199, 199, 0, 200, 199, 0, 118]), (10, [2, 201, 201, 0, 0, 32, 201, 201, 44, 202, 0, 47, 52]), (8, [203, 0, 3, 204, 205, 0, 5, 22, 0, 206, 31, 207, 208]), (0, [0, 209, 0, 0, 210, 211, 212, 213, 4, 214, 215, 216, 217]), (3, [218, 218, 219, 0, 0, 220, 221, 222, 0, 223, 224, 225, 226]), (1, [0, 0, 227, 228, 229, 230, 0, 231, 6, 232, 233, 234, 235]), (0, [0, 236, 0, 0, 237, 238, 7, 10, 21, 239, 240, 241, 242]), (12, [0, 0, 243, 244, 245, 246, 8, 247, 246, 248, 249, 250, 0]), (9, [0, 251, 0, 252, 253, 254, 254, 254, 254, 0, 9, 255, 254]), (2, [256, 256, 0, 0, 257, 258, 259, 259, 259, 259, 0, 260, 261]), (6, [0, 262, 263, 264, 265, 11, 0, 0, 266, 16, 267, 268, 17]), (12, [0, 0, 269, 270, 271, 272, 272, 12, 272, 14, 273, 274, 0]), (9, [0, 251, 0, 252, 253, 254, 254, 254, 254, 0, 13, 255, 254]), (2, [256, 256, 0, 0, 257, 258, 275, 259, 259, 259, 0, 260, 261]), (9, [0, 251, 0, 252, 253, 254, 254, 254, 254, 0, 15, 255, 254]), (2, [256, 256, 0, 0, 257, 258, 276, 277, 259, 259, 0, 260, 261]), (7, [278, 278, 0, 279, 280, 281, 282, 0, 282, 0, 283, 284, 285]), (5, [286, 0, 287, 288, 289, 0, 18, 286, 290, 286, 291, 292, 0]), (9, [0, 251, 0, 293, 294, 295, 295, 295, 295, 0, 19, 296, 20]), (2, [297, 297, 0, 0, 298, 258, 299, 299, 299, 299, 0, 300, 301]), (12, [0, 0, 269, 252, 253, 254, 254, 254, 254, 254, 273, 255, 0]), (3, [302, 302, 219, 0, 0, 303, 219, 219, 0, 304, 224, 305, 306]), (0, [0, 307, 0, 0, 308, 309, 310, 23, 30, 311, 312, 313, 314]), (6, [0, 262, 315, 316, 317, 318, 0, 0, 24, 29, 319, 320, 321]), (12, [0, 0, 322, 323, 324, 325, 272, 25, 325, 27, 326, 327, 0]), (9, [0, 251, 0, 328, 329, 330, 254, 330, 330, 0, 26, 331, 330]), (2, [332, 332, 0, 0, 333, 334, 275, 335, 335, 335, 0, 336, 337]), (9, [0, 251, 0, 328, 329, 330, 254, 330, 330, 0, 28, 331, 330]), (2, [332, 332, 0, 0, 333, 334, 275, 338, 335, 335, 0, 336, 337]), (9, [0, 339, 0, 340, 341, 342, 343, 344, 344, 0, 345, 346, 347]), (3, [348, 348, 219, 0, 0, 349, 350, 219, 0, 351, 224, 352, 353]), (0, [0, 354, 0, 0, 355, 356, 357, 358, 359, 360, 359, 361, 362])]
private def br_1 : List (Nat × List Nat) := [(12, [0, 0, 363, 364, 33, 365, 366, 367, 365, 368, 369, 36, 0]), (3, [370, 370, 371, 0, 0, 34, 372, 373, 0, 374, 375, 376, 35]), (8, [377, 0, 220, 378, 379, 0, 303, 349, 0, 380, 381, 382, 383]), (8, [384, 0, 226, 385, 386, 0, 306, 353, 0, 387, 388, 389, 390]), (4, [391, 391, 391, 391, 0, 37, 392, 393, 0, 394, 395, 0, 41]), (3, [396, 396, 397, 0, 0, 38, 398, 399, 0, 400, 401, 39, 40]), (8, [377, 0, 220, 378, 379, 0, 303, 349, 0, 380, 381, 382, 402]), (8, [377, 0, 225, 378, 403, 0, 305, 352, 0, 404, 405, 406, 407]), (8, [384, 0, 226, 385, 386, 0, 306, 353, 0, 387, 388, 389, 407]), (5, [408, 0, 409, 410, 42, 0, 411, 412, 413, 414, 415, 416, 0]), (3, [370, 370, 371, 0, 0, 43, 372, 373, 0, 374, 375, 417, 418]), (8, [384, 0, 419, 385, 383, 0, 420, 421, 0, 422, 423, 382, 402]), (8, [203, 0, 424, 425, 45, 0, 426, 427, 0, 428, 429, 46, 208]), (3, [430, 430, 431, 0, 0, 379, 432, 433, 0, 434, 435, 403, 386]), (4, [436, 436, 436, 436, 0, 406, 437, 438, 0, 439, 440, 0, 441]), (4, [48, 442, 442, 49, 0, 50, 442, 442, 0, 443, 442, 0, 51]), (8, [203, 0, 444, 445, 446, 0, 447, 448, 0, 449, 450, 436, 208]), (8, [203, 0, 444, 451, 451, 0, 447, 448, 0, 449, 450, 436, 208]), (8, [452, 0, 453, 451, 446, 0, 454, 455, 0, 456, 457, 406, 458]), (5, [408, 0, 459, 460, 461, 0, 462, 463, 413, 464, 465, 416, 0]), (12, [0, 0, 363, 364, 53, 365, 366, 367, 365, 368, 369, 56, 0]), (3, [370, 370, 371, 0, 0, 54, 372, 373, 0, 374, 375, 376, 55]), (8, [466, 0, 419, 467, 379, 0, 420, 421, 0, 422, 423, 382, 383]), (5, [468, 0, 469, 470, 418, 0, 471, 472, 473, 474, 475, 476, 0]), (4, [391, 391, 391, 391, 0, 57, 392, 393, 0, 394, 395, 0, 58]), (8, [466, 0, 477, 467, 478, 0, 479, 480, 0, 481, 482, 406, 407]), (3, [396, 396, 397, 0, 0, 59, 398, 399, 0, 400, 401, 60, 61]), (8, [466, 0, 419, 467, 383, 0, 420, 421, 0, 422, 423, 382, 402]), (5, [468, 0, 483, 470, 417, 0, 484, 485, 486, 487, 488, 416, 0]), (5, [468, 0, 469, 470, 418, 0, 471, 472, 473, 474, 475, 476, 0]), (10, [63, 201, 201, 0, 0, 90, 201, 201, 100, 202, 0, 103, 108]), (8, [203, 0, 64, 204, 204, 0, 65, 81, 0, 206, 89, 204, 208])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 209, 0, 0, 489, 211, 212, 213, 490, 214, 215, 491, 217]), (1, [0, 0, 227, 492, 492, 230, 0, 231, 66, 232, 233, 234, 235]), (0, [0, 236, 0, 0, 493, 238, 67, 70, 490, 239, 240, 494, 242]), (12, [0, 0, 243, 244, 244, 246, 68, 247, 246, 248, 249, 244, 0]), (9, [0, 251, 0, 252, 252, 254, 254, 254, 254, 0, 69, 252, 254]), (2, [256, 256, 0, 0, 495, 258, 259, 259, 259, 259, 0, 496, 261]), (6, [0, 262, 263, 264, 264, 71, 0, 0, 266, 76, 267, 264, 77]), (12, [0, 0, 269, 270, 270, 272, 272, 72, 272, 74, 273, 270, 0]), (9, [0, 251, 0, 252, 252, 254, 254, 254, 254, 0, 73, 252, 254]), (2, [256, 256, 0, 0, 495, 258, 275, 259, 259, 259, 0, 496, 261]), (9, [0, 251, 0, 252, 252, 254, 254, 254, 254, 0, 75, 252, 254]), (2, [256, 256, 0, 0, 495, 258, 276, 277, 259, 259, 0, 496, 261]), (7, [278, 278, 0, 279, 279, 281, 282, 0, 282, 0, 283, 279, 285]), (5, [286, 0, 287, 288, 288, 0, 78, 286, 290, 286, 291, 288, 0]), (9, [0, 251, 0, 293, 293, 295, 295, 295, 295, 0, 79, 293, 80]), (2, [297, 297, 0, 0, 495, 258, 299, 299, 299, 299, 0, 496, 301]), (12, [0, 0, 269, 252, 252, 254, 254, 254, 254, 254, 273, 252, 0]), (0, [0, 307, 0, 0, 497, 309, 310, 82, 490, 311, 312, 498, 314]), (6, [0, 262, 499, 500, 500, 318, 0, 0, 83, 88, 501, 320, 321]), (12, [0, 0, 322, 323, 323, 325, 272, 84, 325, 86, 326, 323, 0]), (9, [0, 251, 0, 328, 328, 330, 254, 330, 330, 0, 85, 328, 330]), (2, [332, 332, 0, 0, 502, 334, 275, 335, 335, 335, 0, 503, 337]), (9, [0, 251, 0, 328, 328, 330, 254, 330, 330, 0, 87, 328, 330]), (2, [332, 332, 0, 0, 502, 334, 275, 338, 335, 335, 0, 503, 337]), (7, [504, 505, 0, 506, 506, 504, 282, 0, 507, 0, 508, 506, 504]), (0, [0, 354, 0, 0, 509, 356, 357, 358, 510, 360, 510, 511, 362]), (12, [0, 0, 363, 91, 94, 365, 366, 367, 365, 368, 369, 97, 0]), (0, [0, 512, 0, 0, 92, 490, 244, 513, 490, 514, 510, 93, 490]), (8, [377, 0, 489, 378, 378, 0, 493, 497, 0, 515, 509, 378, 385]), (8, [377, 0, 491, 378, 378, 0, 494, 498, 0, 516, 511, 378, 385]), (0, [0, 512, 0, 0, 95, 490, 244, 513, 490, 514, 510, 96, 490]), (8, [377, 0, 489, 378, 378, 0, 493, 497, 0, 515, 509, 378, 385])]
private def br_3 : List (Nat × List Nat) := [(8, [377, 0, 491, 378, 378, 0, 494, 498, 0, 516, 511, 378, 385]), (0, [0, 512, 0, 0, 98, 490, 244, 513, 490, 514, 510, 99, 490]), (8, [377, 0, 489, 378, 378, 0, 493, 497, 0, 515, 509, 378, 385]), (8, [377, 0, 491, 378, 378, 0, 494, 498, 0, 516, 511, 378, 385]), (8, [203, 0, 424, 517, 101, 0, 426, 427, 0, 428, 429, 102, 208]), (3, [430, 430, 431, 0, 0, 379, 432, 433, 0, 434, 435, 403, 386]), (4, [436, 436, 436, 436, 0, 406, 437, 438, 0, 439, 440, 0, 441]), (4, [104, 442, 442, 105, 0, 106, 442, 442, 0, 443, 442, 0, 107]), (8, [203, 0, 444, 445, 518, 0, 447, 448, 0, 449, 450, 436, 208]), (8, [203, 0, 444, 517, 519, 0, 447, 448, 0, 449, 450, 436, 208]), (8, [452, 0, 453, 520, 518, 0, 454, 455, 0, 456, 457, 406, 458]), (8, [521, 0, 522, 523, 518, 0, 524, 525, 0, 526, 527, 441, 208]), (12, [0, 0, 363, 109, 112, 365, 366, 367, 365, 368, 369, 115, 0]), (0, [0, 512, 0, 0, 110, 490, 244, 513, 490, 514, 510, 111, 490]), (8, [466, 0, 528, 467, 467, 0, 529, 530, 0, 531, 532, 467, 533]), (8, [466, 0, 534, 467, 467, 0, 535, 536, 0, 537, 538, 467, 533]), (0, [0, 512, 0, 0, 113, 490, 244, 513, 490, 514, 510, 114, 490]), (8, [466, 0, 489, 467, 467, 0, 493, 497, 0, 515, 509, 467, 208]), (8, [466, 0, 534, 467, 467, 0, 535, 536, 0, 537, 538, 467, 539]), (0, [0, 512, 0, 0, 116, 490, 244, 513, 490, 514, 510, 117, 490]), (8, [466, 0, 489, 467, 467, 0, 493, 497, 0, 515, 509, 467, 208]), (8, [466, 0, 491, 467, 467, 0, 494, 498, 0, 516, 511, 467, 208]), (10, [119, 201, 201, 0, 0, 148, 201, 201, 155, 202, 0, 161, 166]), (5, [540, 0, 120, 288, 289, 0, 124, 135, 290, 541, 147, 292, 0]), (0, [0, 542, 0, 0, 543, 121, 544, 287, 122, 545, 546, 547, 548]), (8, [203, 0, 211, 549, 550, 0, 238, 309, 0, 551, 356, 552, 208]), (3, [553, 553, 219, 0, 0, 123, 554, 555, 0, 556, 224, 557, 469]), (8, [558, 0, 220, 204, 205, 0, 303, 349, 0, 380, 381, 207, 559]), (1, [0, 0, 560, 561, 562, 125, 0, 563, 126, 564, 565, 566, 567]), (8, [568, 0, 568, 568, 568, 0, 569, 570, 0, 571, 568, 568, 568]), (9, [0, 251, 0, 293, 294, 295, 295, 295, 295, 0, 127, 296, 128]), (2, [297, 297, 0, 0, 572, 573, 573, 573, 573, 573, 0, 574, 301])]
private def br_4 : List (Nat × List Nat) := [(8, [203, 0, 575, 204, 205, 0, 129, 134, 0, 576, 575, 207, 208]), (12, [0, 0, 130, 252, 253, 254, 254, 254, 254, 254, 132, 255, 0]), (0, [0, 577, 0, 0, 529, 578, 243, 322, 131, 579, 580, 535, 581]), (3, [582, 582, 219, 0, 0, 420, 583, 584, 0, 585, 224, 586, 471]), (0, [0, 577, 0, 0, 529, 578, 249, 326, 133, 579, 587, 535, 581]), (3, [582, 582, 588, 0, 0, 589, 590, 591, 0, 592, 224, 593, 471]), (6, [0, 262, 594, 595, 596, 597, 0, 0, 597, 347, 598, 599, 321]), (9, [0, 251, 0, 600, 601, 602, 295, 602, 602, 0, 136, 603, 137]), (2, [604, 604, 0, 0, 605, 606, 607, 606, 606, 606, 0, 608, 609]), (6, [0, 262, 610, 611, 612, 138, 0, 0, 143, 613, 614, 615, 286]), (8, [616, 0, 616, 204, 205, 0, 139, 617, 0, 618, 616, 207, 616]), (1, [0, 0, 619, 620, 621, 569, 0, 231, 140, 622, 623, 624, 567]), (0, [0, 625, 0, 0, 493, 238, 626, 141, 142, 627, 587, 494, 581]), (12, [0, 0, 269, 252, 253, 254, 254, 254, 254, 254, 273, 255, 0]), (3, [628, 628, 219, 0, 0, 303, 629, 219, 0, 630, 224, 631, 471]), (8, [203, 0, 575, 204, 205, 0, 266, 144, 0, 576, 575, 207, 208]), (0, [0, 632, 0, 0, 497, 309, 626, 145, 146, 633, 634, 498, 635]), (12, [0, 0, 322, 328, 329, 330, 254, 330, 330, 330, 326, 331, 0]), (3, [636, 636, 219, 0, 0, 349, 629, 219, 0, 637, 224, 638, 472]), (0, [0, 639, 0, 0, 640, 641, 642, 291, 641, 643, 641, 644, 645]), (5, [540, 0, 646, 647, 149, 0, 648, 649, 650, 651, 652, 151, 0]), (3, [653, 653, 654, 0, 0, 150, 655, 656, 0, 657, 658, 659, 418]), (8, [384, 0, 220, 378, 379, 0, 303, 349, 0, 380, 381, 382, 384]), (4, [660, 660, 660, 660, 0, 152, 661, 662, 0, 663, 664, 0, 416]), (3, [665, 665, 666, 0, 0, 153, 667, 668, 0, 669, 670, 154, 476]), (8, [384, 0, 220, 378, 379, 0, 303, 349, 0, 380, 381, 382, 384]), (8, [384, 0, 671, 378, 672, 0, 631, 638, 0, 673, 674, 406, 384]), (5, [540, 0, 646, 647, 156, 0, 648, 649, 650, 651, 652, 158, 0]), (3, [653, 653, 654, 0, 0, 157, 655, 656, 0, 657, 658, 659, 418]), (8, [203, 0, 220, 517, 379, 0, 303, 349, 0, 380, 381, 382, 208]), (4, [660, 660, 660, 660, 0, 159, 661, 662, 0, 663, 664, 0, 416]), (8, [452, 0, 675, 520, 160, 0, 676, 677, 0, 678, 679, 406, 458])]
private def br_5 : List (Nat × List Nat) := [(3, [653, 653, 654, 0, 0, 379, 655, 656, 0, 657, 658, 672, 418]), (4, [162, 442, 442, 163, 0, 164, 442, 442, 0, 443, 442, 0, 165]), (5, [540, 0, 680, 681, 682, 0, 683, 684, 685, 686, 687, 660, 0]), (5, [540, 0, 680, 647, 688, 0, 683, 684, 685, 686, 687, 660, 0]), (8, [452, 0, 453, 520, 518, 0, 454, 455, 0, 456, 457, 406, 458]), (5, [408, 0, 459, 689, 682, 0, 462, 463, 690, 464, 465, 416, 0]), (5, [468, 0, 167, 470, 691, 0, 171, 180, 650, 692, 192, 693, 0]), (0, [0, 542, 0, 0, 543, 168, 544, 287, 169, 545, 694, 547, 548]), (8, [466, 0, 211, 549, 550, 0, 238, 309, 0, 551, 356, 552, 208]), (3, [553, 553, 219, 0, 0, 170, 554, 555, 0, 556, 224, 557, 469]), (8, [558, 0, 220, 467, 379, 0, 303, 349, 0, 380, 381, 382, 559]), (9, [0, 251, 0, 695, 696, 697, 697, 697, 697, 0, 172, 698, 173]), (2, [297, 297, 0, 0, 572, 573, 573, 573, 573, 573, 0, 574, 301]), (8, [466, 0, 699, 467, 478, 0, 174, 179, 0, 700, 701, 702, 208]), (1, [0, 0, 703, 620, 621, 569, 0, 704, 175, 622, 705, 624, 567]), (0, [0, 625, 0, 0, 493, 238, 176, 177, 178, 627, 706, 494, 581]), (12, [0, 0, 243, 244, 245, 246, 707, 247, 246, 248, 249, 250, 0]), (12, [0, 0, 708, 709, 710, 711, 707, 707, 707, 707, 712, 713, 0]), (3, [628, 628, 219, 0, 0, 303, 219, 219, 0, 630, 224, 631, 471]), (6, [0, 262, 714, 715, 716, 717, 0, 0, 717, 718, 719, 720, 321]), (9, [0, 251, 0, 721, 722, 723, 697, 723, 723, 0, 181, 724, 182]), (2, [604, 604, 0, 0, 605, 606, 607, 606, 606, 606, 0, 608, 609]), (8, [466, 0, 699, 467, 478, 0, 183, 188, 0, 700, 701, 702, 208]), (1, [0, 0, 703, 620, 621, 569, 0, 725, 184, 622, 705, 624, 567]), (6, [0, 262, 726, 727, 728, 185, 0, 0, 729, 730, 731, 732, 286]), (0, [0, 625, 0, 0, 493, 238, 626, 186, 187, 627, 706, 494, 581]), (12, [0, 0, 708, 709, 733, 734, 707, 707, 707, 707, 712, 735, 0]), (3, [628, 628, 219, 0, 0, 303, 629, 219, 0, 630, 224, 631, 471]), (6, [0, 262, 726, 736, 737, 617, 0, 0, 189, 730, 731, 738, 286]), (0, [0, 632, 0, 0, 497, 309, 626, 190, 191, 633, 739, 498, 635]), (12, [0, 0, 740, 741, 710, 711, 707, 742, 742, 742, 743, 713, 0]), (3, [636, 636, 219, 0, 0, 349, 629, 219, 0, 637, 224, 638, 472])]
private def br_6 : List (Nat × List Nat) := [(2, [744, 744, 0, 0, 745, 193, 746, 747, 197, 748, 0, 749, 750]), (3, [751, 751, 752, 0, 0, 194, 753, 754, 0, 755, 195, 756, 475]), (8, [757, 0, 220, 758, 759, 0, 303, 349, 0, 380, 760, 761, 757]), (0, [0, 639, 0, 0, 640, 224, 642, 291, 224, 643, 196, 644, 645]), (8, [762, 0, 763, 760, 759, 0, 764, 765, 0, 766, 760, 761, 762]), (8, [466, 0, 767, 467, 478, 0, 768, 769, 0, 770, 198, 702, 208]), (0, [0, 639, 0, 0, 509, 356, 642, 291, 771, 643, 771, 511, 645])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5, br_6]

private def lf_0 : List (Nat × Nat) := [(3286, 4393), (3798, 4393), (1222, 6457), (1734, 6457), (3318, 265), (1031, 2328), (1031, 2320), (3318, 777), (1031, 2304), (3318, 4361), (3, 3356), (2067, 1292), (35, 3356), (67, 3356), (643, 3356), (515, 3356), (1027, 2332), (2051, 1308), (4099, 3356), (11, 3348), (206, 4385), (43, 3348), (75, 3348), (651, 3348), (523, 3348), (1230, 4385), (2059, 1300), (4107, 3348), (3126, 969), (2106, 1989), (2098, 1997), (34, 4061)]
private def lf_1 : List (Nat × Nat) := [(3254, 329), (3638, 329), (3122, 973), (2082, 2013), (4098, 4061), (3, 4060), (2067, 1996), (35, 4060), (515, 3548), (1027, 3036), (2051, 2012), (4099, 4060), (67, 7484), (67, 6456), (67, 6448), (67, 4384), (67, 8124), (67, 7996), (67, 7480), (67, 6432), (706, 7485), (1031, 7160), (1031, 7152), (1031, 5088), (1031, 7136), (7, 8184), (2071, 6120), (39, 4056), (2075, 5092), (2055, 6136), (4103, 4056), (66, 8125)]
private def lf_2 : List (Nat × Nat) := [(643, 3420), (1031, 2392), (1031, 2384), (1031, 320), (643, 3416), (1031, 2368), (643, 7548), (1031, 6520), (1031, 6512), (1031, 4448), (643, 7544), (1031, 6496), (71, 8120), (71, 7992), (135, 8056), (131, 3932), (1031, 2520), (1031, 2512), (163, 3932), (1031, 448), (1155, 2908), (1031, 2496), (4227, 3932), (4162, 4029), (643, 3388), (1031, 2360), (1031, 2352), (1031, 288), (643, 3384), (1031, 2336), (1031, 3064), (1031, 3056)]
private def lf_3 : List (Nat × Nat) := [(1031, 992), (1031, 3040), (7, 4088), (2071, 2024), (2075, 996), (2055, 2040), (4103, 4088), (11, 4052), (43, 4052), (523, 3540), (2059, 2004), (4107, 4052), (3, 3996), (2067, 1932), (35, 3996), (67, 3996), (515, 3484), (1027, 2972), (2051, 1948), (4099, 3996), (2174, 897), (2170, 1925), (2162, 1933), (98, 3997), (3194, 897), (2146, 1949), (4162, 3997), (643, 7484), (1031, 6456), (1031, 6448), (1031, 4384), (643, 7480)]
private def lf_4 : List (Nat × Nat) := [(1031, 6432), (1031, 7096), (1031, 7088), (1031, 5024), (1031, 7072), (7, 8120), (2071, 6056), (39, 3992), (2075, 5028), (2055, 6072), (4103, 3992), (135, 7992), (578, 7613), (1031, 2968), (1031, 2960), (610, 3485), (1031, 960), (1031, 896), (3698, 396), (1031, 2944), (4674, 3485), (11, 3988), (43, 3988), (75, 3988), (523, 3476), (2059, 1940), (4107, 3988), (3, 3352), (2067, 1288), (35, 3352), (67, 3352), (643, 3352)]
private def lf_5 : List (Nat × Nat) := [(2302, 1281), (515, 3352), (2051, 1304), (4099, 3352), (2075, 5412), (3095, 4392), (2079, 4384), (2075, 6116), (2075, 6052), (2075, 5924), (2079, 5408), (11, 6448), (15, 6448), (79, 6448), (143, 6448), (527, 6448), (1039, 6448), (2063, 4400), (1254, 2329), (1063, 2328), (47, 2320), (43, 3860), (47, 3344), (47, 2304), (47, 6416), (1254, 6425), (1063, 6424), (4111, 2320), (4107, 3860), (4111, 3344), (4111, 2304), (1063, 6416)]
private def lf_6 : List (Nat × Nat) := [(31, 6432), (95, 6432), (159, 6432), (543, 6432), (1055, 6432), (11, 6432), (15, 6432), (79, 6432), (143, 6432), (527, 6432), (1039, 6432), (47, 6400), (2063, 272), (2059, 1812), (2063, 1296), (63, 2304), (63, 6400), (5334, 297), (2075, 1316), (3095, 296), (2075, 2020), (2075, 1956), (2079, 288), (2075, 1828), (2079, 1312), (4127, 2336), (2063, 304), (4111, 2352), (43, 7444), (43, 8148), (43, 8084), (43, 7956)]
private def lf_7 : List (Nat × Nat) := [(47, 7440), (2075, 1284), (3095, 264), (2075, 1988), (2075, 1924), (2075, 1796), (2079, 1280), (11, 2320), (15, 2320), (79, 2320), (143, 2320), (527, 2320), (1039, 2320), (31, 2304), (95, 2304), (159, 2304), (543, 2304), (1055, 2304), (4127, 2304), (1238, 4393), (1750, 4393), (27, 3332), (1047, 264), (3079, 272), (27, 4036), (27, 3972), (27, 3844), (31, 3328), (3079, 280), (1270, 265), (59, 3332), (59, 4036)]
private def lf_8 : List (Nat × Nat) := [(59, 3972), (59, 3844), (63, 3328), (1270, 4361), (4123, 3364), (3079, 312), (3079, 304), (4123, 4068), (4123, 4004), (4123, 3876), (4127, 3360), (5318, 2329), (5127, 2328), (5318, 2361), (4107, 3380), (5127, 2360), (4107, 4084), (4107, 4020), (4111, 288), (4107, 3892), (4111, 3376), (4111, 2336), (59, 7428), (5127, 2320), (59, 8132), (59, 8068), (59, 7940), (63, 7424), (2059, 1332), (2059, 2036), (2059, 1972), (2063, 288)]
private def lf_9 : List (Nat × Nat) := [(2059, 1844), (2063, 1328), (2099, 1292), (2270, 4385), (2083, 1308), (2074, 6117), (2099, 1996), (2083, 2012), (2103, 1992), (2087, 2008), (2099, 1932), (2083, 1948), (2142, 5025), (2138, 6053), (3162, 5025), (2103, 1928), (2087, 1944), (2654, 4513), (194, 7485), (1031, 2456), (1031, 384), (2654, 5537), (2099, 1288), (2270, 5409), (2083, 1304), (3, 6456), (643, 6456), (515, 6456), (2099, 1804), (2083, 1820), (3127, 264), (3111, 272)]
private def lf_10 : List (Nat × Nat) := [(3111, 280), (1079, 264), (5334, 265), (4123, 3332), (5143, 264), (4123, 4036), (4123, 3972), (4123, 3844), (4127, 3328), (2099, 5388), (2099, 6092), (2099, 6028), (2099, 5900), (2099, 5384), (3127, 4360), (2083, 5404), (2083, 6108), (2083, 6044), (2083, 5916), (2083, 5400), (2083, 4368), (7382, 297), (7382, 809), (3, 3388), (6163, 1324), (67, 3388), (515, 3388), (1027, 2364), (6147, 1340), (4099, 3388), (35, 2328), (35, 2320)]
private def lf_11 : List (Nat × Nat) := [(35, 3868), (35, 2304), (11, 3380), (75, 3380), (651, 3380), (523, 3380), (6155, 1332), (238, 257), (238, 4353), (7190, 1001), (6170, 2021), (6162, 2029), (7318, 361), (7702, 361), (7186, 1005), (6146, 2045), (4098, 4093), (34, 7453), (34, 8157), (34, 8093), (34, 7965), (6167, 2024), (6171, 996), (6151, 2040), (4802, 3357), (3318, 4873), (3, 8188), (35, 8156), (515, 7676), (1027, 7164), (4099, 4092), (11, 8180)]
private def lf_12 : List (Nat × Nat) := [(75, 7476), (651, 7476), (523, 7668), (2091, 6100), (1027, 3068), (15, 8176), (47, 8144), (79, 7472), (143, 7472), (527, 7472), (2095, 6096), (3190, 5001), (1031, 2424), (1031, 2416), (1031, 352), (3186, 5005), (1031, 2400), (1031, 3000), (1031, 2992), (1031, 928), (1031, 2976), (7, 4024), (6167, 1960), (6171, 932), (71, 4024), (6151, 1976), (4103, 4024), (7254, 937), (6234, 1957), (6226, 1965), (4674, 3517), (7250, 941)]
private def lf_13 : List (Nat × Nat) := [(6210, 1981), (98, 7453), (98, 8093), (98, 7965), (3126, 5065), (2106, 6085), (2098, 6093), (4610, 3581), (3122, 5069), (2082, 6109), (3, 4092), (67, 4028), (515, 3580), (11, 4084), (75, 4020), (523, 3572), (2091, 2004), (3, 4028), (515, 3516), (1027, 3004), (4099, 4028), (11, 4020), (523, 3508), (2091, 1940), (3, 3384), (6163, 1320), (6366, 1313), (67, 3384), (515, 3384), (6147, 1336), (4099, 3384), (6171, 1316)]
private def lf_14 : List (Nat × Nat) := [(7191, 296), (6171, 2020), (6171, 1956), (6175, 288), (6171, 1828), (6175, 1312), (11, 2352), (15, 2352), (79, 2352), (143, 2352), (527, 2352), (1039, 2352), (6159, 304), (31, 2336), (95, 2336), (159, 2336), (543, 2336), (1055, 2336), (11, 2336), (15, 2336), (79, 2336), (143, 2336), (527, 2336), (1039, 2336), (2091, 1300), (2095, 272), (2091, 1812), (2095, 1296), (59, 1284), (59, 1988), (59, 1924), (59, 1796)]
private def lf_15 : List (Nat × Nat) := [(63, 1280), (27, 3364), (1047, 296), (7175, 304), (27, 4068), (27, 4004), (31, 288), (27, 3876), (31, 3360), (7175, 312), (5143, 296), (4127, 288), (5127, 2352), (5318, 2873), (5127, 2336), (5123, 2364), (5127, 3064), (5127, 3056), (6175, 992), (5127, 3040), (4802, 3356), (5318, 2841), (4802, 3352), (5127, 2304), (5126, 3065), (5254, 2425), (5122, 3069), (5123, 3068), (2111, 5056), (2107, 6084), (3127, 5064), (643, 6448)]
private def lf_16 : List (Nat × Nat) := [(643, 4384), (2111, 6080), (643, 6432), (5190, 2969), (5127, 2424), (5127, 2416), (6175, 352), (4674, 3484), (5186, 2973), (5127, 2400), (5127, 3000), (5127, 2992), (6175, 928), (5127, 2976), (5254, 2393), (5190, 3001), (5127, 2392), (5127, 2384), (2111, 320), (4674, 3516), (5186, 3005), (5127, 2368), (643, 6512), (643, 4448), (643, 6496), (2170, 6021), (2162, 6029), (2146, 6045), (5123, 3004), (2107, 6020), (3127, 5000), (2111, 4992)]
private def lf_17 : List (Nat × Nat) := [(2111, 6016), (7, 3384), (6167, 1320), (71, 3384), (135, 3384), (519, 3384), (6151, 1336), (4103, 3384), (11, 3376), (15, 3376), (79, 3376), (143, 3376), (527, 3376), (6159, 1328), (230, 6425), (39, 2328), (39, 2320), (39, 3352), (39, 2304), (230, 7449), (5123, 2332), (5123, 3036), (5123, 2972), (5123, 2844), (2107, 260), (2107, 964), (2107, 900), (2107, 772), (2302, 5377)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 199 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 199
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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

private def g_s2 : Graph := extend g_s1 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 3 (extend g_s2 8 2) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s3 1 8) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 3126) (b := 969) sub' (by decide)
  · exact good_sound (a := 2106) (b := 1989) sub' (by decide)
  · exact good_sound (a := 2098) (b := 1997) sub' (by decide)
  · exact good_sound (a := 34) (b := 4061) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3254) (b := 329) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_1
  · exact good_sound (a := 3638) (b := 329) sub' (by decide)
  · exact good_sound (a := 3122) (b := 973) sub' (by decide)
  · exact good_sound (a := 2082) (b := 2013) sub' (by decide)
  · exact good_sound (a := 4098) (b := 4061) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 22 (extend g_s2 8 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 31 (extend g_s2 8 10) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3318) (b := 265) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 3 _ sub' cert_0
  · exact good_sound (a := 1031) (b := 2328) sub' (by decide)
  · exact good_sound (a := 1031) (b := 2320) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact sound deg 6 22 _ sub' cert_2
  · exact absurd rfl hne
  · exact good_sound (a := 3318) (b := 777) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_3
  · exact good_sound (a := 1031) (b := 2304) sub' (by decide)
  · exact good_sound (a := 3318) (b := 4361) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 32 (extend g_s1 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 44 (extend g_s1 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 47 (extend g_s1 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 52 (extend g_s1 10 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_2 deg sub'
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 32 _ sub' cert_4
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact sound deg 3 44 _ sub' cert_5
  · exact good_sound (a := 1734) (b := 6457) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 47 _ sub' cert_6
  · exact sound deg 5 52 _ sub' cert_7

private def g_s4 : Graph := extend g_0 11 3

private def g_s5 : Graph := extend g_s4 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 64 (extend g_s5 8 2) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 66 (extend g_s6 1 8) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 3126) (b := 969) sub' (by decide)
  · exact good_sound (a := 2074) (b := 6117) sub' (by decide)
  · exact good_sound (a := 2074) (b := 6117) sub' (by decide)
  · exact good_sound (a := 34) (b := 4061) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3254) (b := 329) sub' (by decide)
  · exact sound deg 6 66 _ sub' cert_9
  · exact good_sound (a := 3638) (b := 329) sub' (by decide)
  · exact good_sound (a := 3122) (b := 973) sub' (by decide)
  · exact good_sound (a := 2082) (b := 2013) sub' (by decide)
  · exact good_sound (a := 4098) (b := 4061) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 81 (extend g_s5 8 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 89 (extend g_s5 8 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3318) (b := 265) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 64 _ sub' cert_8
  · exact good_sound (a := 1031) (b := 2328) sub' (by decide)
  · exact good_sound (a := 1031) (b := 2328) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact sound deg 6 81 _ sub' cert_10
  · exact absurd rfl hne
  · exact good_sound (a := 3318) (b := 777) sub' (by decide)
  · exact sound deg 2 89 _ sub' cert_11
  · exact good_sound (a := 1031) (b := 2328) sub' (by decide)
  · exact good_sound (a := 3318) (b := 4361) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 90 (extend g_s4 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 100 (extend g_s4 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 103 (extend g_s4 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 108 (extend g_s4 10 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 4 90 _ sub' cert_12
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact sound deg 3 100 _ sub' cert_13
  · exact good_sound (a := 1734) (b := 6457) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 103 _ sub' cert_14
  · exact sound deg 4 108 _ sub' cert_15

private def g_s7 : Graph := extend g_0 11 12

private def g_s8 : Graph := extend g_s7 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 120 (extend g_s8 5 2) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 5 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 125 (extend g_s9 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 126 (extend g_s9 1 8) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 7190) (b := 1001) sub' (by decide)
  · exact good_sound (a := 6170) (b := 2021) sub' (by decide)
  · exact good_sound (a := 6162) (b := 2029) sub' (by decide)
  · exact sound deg 2 125 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact good_sound (a := 7318) (b := 361) sub' (by decide)
  · exact sound deg 6 126 _ sub' cert_18
  · exact good_sound (a := 7702) (b := 361) sub' (by decide)
  · exact good_sound (a := 7186) (b := 1005) sub' (by decide)
  · exact good_sound (a := 6146) (b := 2045) sub' (by decide)
  · exact good_sound (a := 4098) (b := 4093) sub' (by decide)

private def g_s10 : Graph := extend g_s8 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 136 (extend g_s10 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 137 (extend g_s10 9 12) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 706) (b := 7485) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1031) (b := 3000) sub' (by decide)
  · exact good_sound (a := 1031) (b := 2992) sub' (by decide)
  · exact good_sound (a := 1031) (b := 928) sub' (by decide)
  · exact good_sound (a := 1031) (b := 992) sub' (by decide)
  · exact good_sound (a := 1031) (b := 928) sub' (by decide)
  · exact good_sound (a := 1031) (b := 928) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 136 _ sub' cert_19
  · exact good_sound (a := 1031) (b := 2976) sub' (by decide)
  · exact sound deg 6 137 _ sub' cert_20

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 147 (extend g_s8 5 10) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7382) (b := 297) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 120 _ sub' cert_16
  · exact good_sound (a := 1031) (b := 2360) sub' (by decide)
  · exact good_sound (a := 1031) (b := 2352) sub' (by decide)
  · exact absurd rfl hne
  · exact node_9 deg sub'
  · exact node_10 deg sub'
  · exact good_sound (a := 1031) (b := 288) sub' (by decide)
  · exact good_sound (a := 7382) (b := 809) sub' (by decide)
  · exact sound deg 2 147 _ sub' cert_21
  · exact good_sound (a := 1031) (b := 2336) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 5 148 (extend g_s7 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 5 155 (extend g_s7 10 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 161 (extend g_s7 10 11) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s7 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 4 167 (extend g_s11 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 6 171 (extend g_s11 5 6) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 181 (extend g_s12 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 6 182 (extend g_s12 9 12) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 706) (b := 7485) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 5127) (b := 3000) sub' (by decide)
  · exact good_sound (a := 5127) (b := 2992) sub' (by decide)
  · exact good_sound (a := 6175) (b := 928) sub' (by decide)
  · exact good_sound (a := 6175) (b := 992) sub' (by decide)
  · exact good_sound (a := 6175) (b := 928) sub' (by decide)
  · exact good_sound (a := 6175) (b := 928) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 181 _ sub' cert_27
  · exact good_sound (a := 5127) (b := 2976) sub' (by decide)
  · exact sound deg 6 182 _ sub' cert_28

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 5 192 (extend g_s11 5 10) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5318) (b := 2361) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 167 _ sub' cert_25
  · exact good_sound (a := 5127) (b := 2360) sub' (by decide)
  · exact good_sound (a := 5127) (b := 2352) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 171 _ sub' cert_26
  · exact node_12 deg sub'
  · exact good_sound (a := 6175) (b := 288) sub' (by decide)
  · exact good_sound (a := 5318) (b := 2873) sub' (by decide)
  · exact sound deg 5 192 _ sub' cert_29
  · exact good_sound (a := 5127) (b := 2336) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 5 148 _ sub' cert_22
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact good_sound (a := 1222) (b := 6457) sub' (by decide)
  · exact sound deg 5 155 _ sub' cert_23
  · exact good_sound (a := 1734) (b := 6457) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 161 _ sub' cert_24
  · exact node_11 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 3286) (b := 4393) sub' (by decide)
  · exact good_sound (a := 3286) (b := 4393) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 3286) (b := 4393) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3286) (b := 4393) sub' (by decide)
  · exact good_sound (a := 3286) (b := 4393) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3798) (b := 4393) sub' (by decide)
  · exact good_sound (a := 3286) (b := 4393) sub' (by decide)
  · exact absurd rfl hne
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29846

theorem PEqualNP.Outside.L_lib_29846 : let N : List (List ℕ) := [[2, 3], [0, 6], [3, 10], [4, 8], [8, 11], [1, 12], [0, 7], [2, 9], [1, 5], [0, 2], [3, 4], [5, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29846.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
