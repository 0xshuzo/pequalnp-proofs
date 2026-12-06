import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29715

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 9], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 14 ∧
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
  a.testBit 2 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 131, 1, 132, 70, 133, 0, 134, 135, 136, 99, 137, 138, 127, 0, 139]), (15, [0, 0, 140, 2, 140, 29, 140, 141, 142, 36, 140, 143, 144, 140, 67, 0]), (13, [145, 146, 147, 3, 147, 0, 0, 148, 149, 150, 147, 151, 152, 0, 18, 28]), (8, [153, 0, 0, 154, 4, 155, 153, 153, 0, 156, 14, 157, 158, 17, 153, 153]), (10, [159, 160, 161, 0, 0, 162, 163, 164, 165, 166, 0, 167, 168, 169, 5, 170]), (2, [171, 172, 0, 0, 6, 173, 174, 175, 176, 177, 0, 178, 179, 180, 10, 181]), (9, [182, 182, 0, 0, 7, 183, 182, 182, 182, 0, 184, 185, 186, 9, 182, 182]), (12, [187, 188, 189, 189, 0, 0, 190, 191, 192, 193, 194, 195, 0, 196, 8, 197]), (5, [198, 199, 200, 200, 201, 0, 0, 202, 203, 204, 205, 200, 206, 207, 0, 208]), (4, [209, 210, 211, 212, 0, 0, 213, 214, 215, 216, 217, 212, 218, 0, 219, 220]), (9, [182, 182, 0, 0, 11, 183, 182, 182, 182, 0, 184, 185, 186, 13, 182, 182]), (12, [187, 188, 189, 189, 0, 0, 190, 191, 192, 193, 194, 195, 0, 196, 12, 197]), (5, [198, 199, 200, 200, 221, 0, 0, 202, 203, 204, 205, 200, 206, 222, 0, 208]), (4, [209, 223, 212, 212, 0, 0, 213, 214, 215, 224, 217, 212, 218, 0, 219, 220]), (2, [171, 225, 0, 0, 226, 227, 228, 229, 176, 230, 0, 231, 232, 233, 15, 234]), (10, [235, 236, 161, 0, 0, 237, 235, 235, 235, 238, 0, 239, 240, 16, 235, 235]), (4, [241, 242, 243, 243, 0, 0, 244, 245, 241, 246, 241, 243, 247, 0, 241, 248]), (12, [249, 250, 251, 251, 0, 0, 252, 253, 249, 254, 255, 256, 0, 249, 249, 257]), (8, [258, 0, 0, 154, 259, 260, 19, 258, 0, 156, 261, 262, 263, 264, 258, 26]), (4, [265, 266, 267, 267, 0, 0, 20, 268, 269, 270, 271, 267, 272, 0, 23, 273]), (5, [21, 274, 275, 275, 276, 0, 0, 277, 22, 278, 279, 275, 280, 281, 0, 282]), (9, [283, 284, 0, 0, 198, 285, 284, 286, 287, 0, 288, 289, 290, 291, 284, 284]), (9, [292, 292, 0, 0, 203, 285, 292, 292, 283, 0, 293, 289, 290, 294, 292, 292]), (5, [24, 274, 275, 275, 276, 0, 0, 277, 25, 278, 279, 275, 280, 281, 0, 282]), (9, [283, 284, 0, 0, 198, 295, 284, 286, 287, 0, 288, 296, 297, 291, 284, 284]), (9, [292, 292, 0, 0, 203, 295, 292, 292, 283, 0, 293, 296, 297, 294, 292, 292]), (6, [0, 298, 299, 299, 299, 299, 0, 300, 301, 302, 303, 299, 304, 305, 27, 0]), (5, [306, 274, 275, 275, 276, 0, 0, 277, 307, 278, 279, 275, 280, 281, 0, 308]), (6, [0, 309, 310, 311, 310, 312, 0, 313, 301, 314, 310, 315, 316, 310, 317, 0]), (13, [318, 319, 320, 320, 320, 0, 0, 321, 322, 323, 324, 320, 325, 0, 30, 35]), (8, [258, 0, 0, 154, 259, 326, 31, 258, 0, 156, 261, 327, 328, 264, 258, 33]), (12, [329, 330, 331, 331, 0, 0, 32, 332, 333, 334, 335, 336, 0, 337, 338, 339])]
private def br_1 : List (Nat × List Nat) := [(5, [340, 274, 275, 275, 276, 0, 0, 277, 341, 278, 279, 275, 280, 281, 0, 282]), (6, [0, 298, 299, 299, 299, 299, 0, 300, 301, 302, 303, 299, 304, 305, 34, 0]), (5, [306, 274, 275, 275, 276, 0, 0, 277, 307, 278, 279, 275, 280, 281, 0, 308]), (6, [0, 309, 310, 311, 310, 342, 0, 313, 301, 314, 310, 343, 344, 310, 345, 0]), (1, [346, 0, 0, 347, 37, 348, 40, 346, 346, 0, 42, 349, 350, 55, 346, 63]), (12, [351, 38, 352, 352, 0, 0, 353, 354, 355, 356, 357, 358, 0, 359, 39, 360]), (8, [361, 0, 0, 154, 188, 326, 362, 361, 0, 156, 363, 364, 328, 250, 361, 362]), (5, [365, 366, 367, 367, 221, 0, 0, 368, 369, 370, 371, 367, 372, 222, 0, 373]), (5, [374, 41, 375, 375, 376, 0, 0, 377, 378, 379, 380, 375, 381, 382, 0, 383]), (8, [274, 0, 0, 154, 199, 326, 274, 274, 0, 156, 384, 327, 328, 385, 274, 274]), (2, [386, 387, 0, 0, 388, 43, 389, 229, 390, 391, 0, 392, 393, 394, 44, 395]), (12, [396, 397, 398, 398, 0, 0, 399, 400, 401, 402, 397, 403, 0, 404, 397, 405]), (12, [396, 45, 398, 398, 0, 0, 399, 400, 401, 402, 46, 403, 0, 404, 54, 405]), (8, [361, 0, 0, 154, 188, 326, 362, 361, 0, 156, 363, 364, 328, 250, 361, 362]), (8, [361, 0, 0, 154, 406, 326, 407, 361, 0, 156, 47, 408, 328, 255, 361, 407]), (9, [409, 409, 0, 0, 194, 410, 409, 409, 409, 0, 48, 411, 52, 412, 409, 409]), (13, [413, 414, 147, 49, 413, 0, 0, 413, 413, 415, 413, 416, 417, 0, 413, 51]), (10, [184, 184, 161, 0, 0, 418, 184, 184, 184, 184, 0, 419, 420, 50, 184, 184]), (4, [421, 422, 423, 423, 0, 0, 424, 425, 426, 427, 428, 423, 429, 0, 428, 430]), (6, [0, 431, 432, 432, 433, 342, 0, 434, 435, 436, 310, 432, 344, 437, 345, 0]), (13, [438, 439, 186, 186, 186, 0, 0, 440, 441, 442, 443, 186, 417, 0, 413, 53]), (6, [0, 444, 445, 445, 445, 342, 0, 446, 447, 448, 449, 445, 344, 445, 345, 0]), (5, [450, 366, 451, 451, 221, 0, 0, 452, 453, 454, 221, 451, 455, 222, 0, 456]), (4, [457, 458, 459, 459, 0, 0, 460, 461, 462, 463, 464, 459, 465, 0, 56, 466]), (5, [467, 57, 468, 468, 469, 0, 0, 470, 471, 472, 473, 468, 474, 58, 0, 475]), (8, [274, 0, 0, 154, 199, 326, 274, 274, 0, 156, 384, 327, 328, 385, 274, 274]), (8, [281, 0, 0, 154, 476, 326, 281, 281, 0, 156, 477, 327, 328, 59, 281, 281]), (10, [159, 478, 161, 0, 0, 479, 480, 164, 165, 481, 0, 482, 483, 479, 60, 484]), (12, [485, 250, 486, 486, 0, 0, 487, 488, 489, 490, 491, 492, 0, 61, 222, 493]), (13, [494, 495, 147, 249, 496, 0, 0, 494, 494, 497, 498, 499, 500, 0, 494, 62]), (6, [0, 501, 502, 502, 502, 502, 0, 503, 504, 505, 506, 502, 507, 310, 508, 0]), (5, [374, 64, 375, 375, 376, 0, 0, 377, 378, 379, 380, 375, 381, 382, 0, 65])]
private def br_2 : List (Nat × List Nat) := [(8, [274, 0, 0, 154, 199, 326, 274, 274, 0, 156, 384, 327, 328, 385, 274, 274]), (6, [0, 66, 509, 509, 509, 509, 0, 510, 511, 512, 513, 509, 514, 515, 516, 0]), (8, [517, 0, 0, 518, 519, 520, 521, 517, 0, 518, 522, 523, 524, 525, 517, 298]), (5, [526, 527, 528, 528, 529, 0, 0, 530, 531, 532, 533, 528, 534, 535, 0, 68]), (8, [361, 0, 0, 154, 519, 326, 521, 361, 0, 156, 522, 327, 328, 525, 361, 69]), (6, [0, 298, 299, 299, 299, 299, 0, 300, 536, 302, 303, 299, 304, 305, 516, 0]), (12, [537, 538, 539, 539, 0, 0, 540, 541, 542, 543, 544, 545, 0, 546, 71, 547]), (15, [0, 0, 338, 72, 338, 338, 338, 548, 549, 77, 338, 550, 144, 551, 98, 0]), (13, [145, 146, 147, 73, 552, 0, 0, 148, 149, 150, 553, 554, 555, 0, 552, 76]), (10, [159, 236, 161, 0, 0, 556, 557, 164, 165, 238, 0, 558, 559, 560, 74, 561]), (8, [153, 0, 0, 562, 75, 155, 153, 153, 0, 563, 235, 157, 158, 249, 153, 153]), (5, [340, 199, 564, 564, 221, 0, 0, 565, 341, 204, 566, 564, 567, 222, 0, 568]), (6, [0, 309, 569, 311, 569, 312, 0, 570, 571, 314, 569, 315, 316, 572, 317, 0]), (3, [573, 574, 575, 0, 78, 86, 576, 577, 578, 579, 580, 0, 0, 581, 94, 582]), (13, [145, 583, 147, 79, 584, 0, 0, 148, 149, 82, 585, 586, 587, 0, 584, 85]), (10, [159, 588, 161, 0, 0, 556, 557, 164, 165, 589, 0, 558, 559, 560, 80, 561]), (1, [590, 0, 0, 591, 81, 592, 590, 590, 590, 0, 593, 594, 595, 596, 590, 590]), (5, [365, 366, 367, 367, 221, 0, 0, 368, 369, 370, 371, 367, 372, 222, 0, 373]), (10, [159, 588, 161, 0, 0, 597, 598, 164, 165, 599, 0, 600, 601, 602, 83, 603]), (8, [604, 0, 0, 562, 84, 605, 606, 604, 0, 563, 607, 608, 609, 497, 604, 606]), (5, [340, 199, 564, 564, 221, 0, 0, 565, 341, 204, 566, 564, 567, 222, 0, 519]), (1, [610, 0, 0, 591, 611, 612, 613, 610, 610, 0, 614, 615, 616, 611, 610, 611]), (13, [145, 583, 147, 87, 617, 0, 0, 148, 149, 90, 618, 619, 620, 0, 617, 93]), (10, [159, 588, 161, 0, 0, 556, 557, 164, 165, 589, 0, 558, 559, 560, 88, 561]), (1, [621, 0, 0, 591, 89, 622, 623, 621, 621, 0, 624, 625, 626, 596, 621, 623]), (5, [627, 366, 628, 628, 221, 0, 0, 629, 630, 631, 632, 367, 633, 222, 0, 634]), (10, [159, 588, 161, 0, 0, 597, 598, 164, 165, 599, 0, 600, 601, 602, 91, 603]), (8, [635, 0, 0, 562, 92, 636, 637, 635, 0, 563, 638, 639, 640, 497, 635, 637]), (5, [340, 641, 642, 642, 221, 0, 0, 643, 341, 644, 645, 564, 646, 222, 0, 647]), (1, [621, 0, 0, 591, 648, 348, 649, 650, 651, 0, 652, 653, 654, 648, 648, 648]), (5, [340, 366, 221, 95, 221, 0, 0, 655, 341, 96, 221, 656, 657, 222, 0, 97]), (1, [367, 0, 0, 591, 367, 348, 367, 367, 367, 0, 451, 658, 659, 367, 367, 367])]
private def br_3 : List (Nat × List Nat) := [(1, [379, 0, 0, 660, 370, 348, 379, 379, 379, 0, 454, 349, 661, 472, 379, 379]), (6, [0, 662, 569, 663, 664, 569, 0, 570, 571, 665, 666, 667, 668, 669, 516, 0]), (13, [670, 671, 672, 672, 672, 0, 0, 673, 674, 675, 676, 672, 677, 0, 584, 678]), (12, [679, 680, 681, 681, 0, 0, 682, 683, 684, 685, 100, 686, 0, 687, 107, 688]), (2, [386, 689, 0, 0, 690, 691, 692, 229, 390, 693, 0, 694, 695, 696, 101, 697]), (8, [361, 0, 0, 154, 406, 326, 407, 361, 0, 156, 102, 408, 328, 255, 361, 407]), (9, [409, 409, 0, 0, 194, 410, 409, 409, 409, 0, 103, 411, 106, 412, 409, 409]), (13, [413, 698, 147, 104, 585, 0, 0, 699, 700, 701, 585, 702, 703, 0, 585, 704]), (10, [184, 184, 161, 0, 0, 418, 184, 184, 184, 184, 0, 419, 420, 105, 184, 184]), (4, [421, 242, 423, 423, 0, 0, 705, 425, 426, 246, 706, 423, 429, 0, 706, 430]), (13, [438, 707, 186, 186, 186, 0, 0, 440, 441, 708, 443, 186, 703, 0, 585, 709]), (2, [386, 689, 0, 0, 690, 691, 692, 229, 390, 693, 0, 694, 695, 696, 108, 697]), (15, [0, 0, 338, 109, 338, 338, 338, 548, 549, 114, 338, 550, 144, 551, 126, 0]), (13, [145, 146, 147, 110, 553, 0, 0, 148, 149, 150, 553, 710, 711, 0, 553, 113]), (8, [153, 0, 0, 562, 111, 155, 153, 153, 0, 563, 112, 157, 158, 249, 153, 153]), (5, [340, 384, 712, 712, 221, 0, 0, 713, 341, 714, 566, 712, 715, 222, 0, 716]), (5, [340, 384, 712, 712, 221, 0, 0, 713, 341, 714, 221, 712, 715, 222, 0, 716]), (6, [0, 309, 569, 311, 569, 312, 0, 570, 571, 314, 569, 315, 316, 572, 317, 0]), (13, [145, 583, 147, 115, 585, 0, 0, 148, 149, 118, 585, 702, 703, 0, 585, 125]), (1, [623, 0, 0, 591, 116, 622, 623, 623, 623, 0, 117, 717, 718, 596, 623, 623]), (5, [450, 366, 451, 451, 221, 0, 0, 452, 453, 454, 371, 451, 455, 222, 0, 456]), (5, [450, 366, 451, 451, 221, 0, 0, 452, 453, 454, 221, 451, 455, 222, 0, 456]), (6, [0, 119, 569, 719, 569, 720, 0, 570, 571, 122, 569, 721, 722, 572, 723, 0]), (8, [517, 0, 0, 724, 120, 636, 637, 517, 0, 725, 121, 726, 727, 728, 517, 298]), (5, [340, 384, 712, 712, 221, 0, 0, 713, 341, 714, 566, 712, 715, 222, 0, 522]), (5, [340, 384, 712, 712, 221, 0, 0, 713, 341, 714, 221, 712, 715, 222, 0, 522]), (8, [729, 0, 0, 730, 123, 636, 637, 729, 0, 563, 124, 726, 731, 497, 729, 302]), (5, [340, 384, 712, 712, 221, 0, 0, 713, 341, 714, 566, 712, 715, 222, 0, 522]), (5, [340, 384, 712, 712, 221, 0, 0, 713, 341, 714, 221, 712, 715, 222, 0, 522]), (1, [346, 0, 0, 591, 614, 348, 649, 346, 346, 0, 614, 349, 732, 614, 346, 614]), (13, [670, 671, 672, 672, 672, 0, 0, 673, 674, 675, 676, 672, 677, 0, 585, 733]), (4, [734, 735, 736, 736, 0, 0, 737, 738, 739, 740, 741, 736, 742, 0, 128, 743])]
private def br_4 : List (Nat × List Nat) := [(12, [744, 745, 746, 746, 0, 0, 747, 748, 749, 750, 751, 752, 0, 129, 130, 753]), (13, [145, 754, 147, 755, 584, 0, 0, 756, 757, 758, 585, 586, 759, 0, 760, 761]), (13, [145, 754, 147, 755, 584, 0, 0, 756, 757, 758, 585, 586, 759, 0, 760, 761])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(9429, 23082), (9429, 22568), (10461, 16416), (9557, 23210), (9429, 23338), (9429, 23080), (12509, 18464), (10461, 20512), (9429, 55850), (42068, 23467), (42196, 23339), (42324, 23211), (44116, 21419), (46164, 19371), (9365, 55914), (9238, 55400), (9236, 56299), (9364, 56171), (9492, 56043), (9748, 55400), (11284, 54251), (13332, 52203), (10268, 49601), (42070, 22953), (10268, 49633), (42070, 23465), (12316, 51681), (10268, 53729), (1157, 64122), (1030, 63993), (1028, 64507), (33894, 31129)]
private def lf_1 : List (Nat × Nat) := [(33862, 31161), (1156, 64379), (1284, 64251), (1540, 63993), (35942, 29081), (37990, 27033), (42054, 16817), (33798, 31225), (133, 64122), (6, 63993), (32870, 31129), (32838, 31161), (132, 64379), (260, 64251), (516, 63993), (34918, 29081), (36966, 27033), (41030, 16817), (32774, 31225), (10268, 50115), (10268, 50147), (10268, 51139), (12316, 52195), (10268, 54243), (6285, 57970), (6158, 57841), (4108, 58355), (38988, 25523), (6284, 58227), (6412, 58099), (6668, 57841), (7180, 58355)]
private def lf_2 : List (Nat × Nat) := [(6156, 58355), (14348, 50163), (38924, 25587), (2221, 57938), (2094, 57809), (2092, 58323), (52, 56267), (2220, 58195), (2348, 58067), (2604, 57809), (3116, 58323), (6188, 58323), (8244, 56267), (34860, 25555), (2205, 57954), (22, 55400), (20, 64491), (2076, 58339), (34908, 25507), (2204, 58211), (2332, 58083), (532, 55400), (3100, 58339), (6172, 58339), (34924, 16785), (34844, 25571), (1076, 56267), (9268, 56267), (1046, 55400), (1556, 55400), (6, 65017), (41046, 23977)]
private def lf_3 : List (Nat × Nat) := [(32870, 32153), (32838, 32185), (132, 65403), (516, 65017), (43094, 21929), (45142, 19881), (41030, 23993), (32774, 32249), (10268, 50625), (1030, 63608), (10268, 50657), (1540, 63608), (12316, 52705), (10268, 54753), (34924, 17809), (2078, 58849), (2076, 58849), (34908, 26017), (2204, 58721), (2588, 58849), (6172, 58849), (34844, 26081), (33910, 31113), (6158, 57825), (4108, 57825), (38988, 24993), (6284, 57697), (6668, 57825), (7180, 57825), (6156, 57825), (38924, 25057), (34940, 16769)]
private def lf_4 : List (Nat × Nat) := [(34924, 24977), (43100, 16801), (34924, 26001), (45148, 18849), (43100, 20897), (34940, 24961), (1173, 55914), (2078, 49601), (2076, 49601), (2204, 49473), (1300, 56043), (2588, 49601), (3100, 49601), (6172, 49601), (34844, 16833), (2110, 49601), (2092, 49601), (2108, 49601), (2236, 49473), (2620, 49601), (3132, 49601), (6204, 49601), (10300, 49601), (34876, 16833), (34940, 17283), (2237, 49730), (34908, 17315), (2365, 49858), (2237, 49986), (2221, 58962), (36956, 19363), (34908, 21411)]
private def lf_5 : List (Nat × Nat) := [(2237, 57922), (2364, 49859), (2348, 59091), (2364, 58051), (43100, 17315), (45148, 19363), (43100, 21411), (2174, 49537), (2172, 49537), (2300, 49409), (9556, 23211), (2684, 49537), (3196, 49537), (6268, 49537), (10364, 49537), (2237, 16448), (2364, 16448), (34876, 16448), (42133, 23146), (9300, 23467), (42006, 22632), (43036, 16480), (9428, 23339), (42006, 23144), (45084, 18528), (43036, 20576), (43036, 16448), (10397, 49248), (10270, 49248), (10268, 49248), (10396, 49248), (10524, 49248)]
private def lf_6 : List (Nat × Nat) := [(10780, 49248), (11292, 49248), (14364, 49248), (43102, 16801), (45150, 18849), (43102, 20897), (6285, 49248), (6158, 49633), (4108, 49633), (6284, 49505), (6412, 49248), (6668, 49633), (7180, 49633), (6156, 49633), (33908, 31627), (33908, 23435), (38926, 16833), (1205, 55882), (1332, 56011), (43038, 16480), (45086, 18528), (43038, 20576), (43038, 16448), (35452, 16771), (42580, 22955), (43612, 16803), (45660, 18851), (43612, 20899), (6285, 57458), (4108, 57843), (39500, 25011), (6284, 57715)]
private def lf_7 : List (Nat × Nat) := [(6412, 57587), (6668, 57843), (7180, 57843), (6156, 57843), (47692, 16819), (39436, 25075), (34942, 16769), (6158, 49601), (6158, 58865), (4110, 59889), (2221, 57426), (1078, 55880), (2092, 57811), (2220, 57683), (2348, 57555), (2604, 57811), (3116, 57811), (6188, 57811), (35372, 25043), (2237, 49218), (2092, 49603), (2108, 49603), (2236, 49475), (2364, 49347), (2620, 49603), (3132, 49603), (6204, 49603), (10300, 49603), (35388, 16835), (2094, 58833), (2110, 57793), (133, 65146)]
private def lf_8 : List (Nat × Nat) := [(6, 64120), (41556, 23979), (33348, 32187), (260, 65275), (516, 65019), (43604, 21931), (45652, 19883), (41540, 23995), (33284, 32251), (6285, 58482), (33380, 23947), (4108, 58867), (39500, 26035), (6284, 58739), (6412, 58611), (6668, 58867), (6156, 58867), (47692, 17843), (39436, 26099), (7180, 57841), (7180, 49601), (5132, 59889), (7180, 50115), (7180, 50147), (5132, 60403), (7180, 58339), (34926, 26001), (35436, 26003), (34926, 26513), (36974, 28049), (34926, 30097), (10268, 51171)]
private def lf_9 : List (Nat × Nat) := [(12316, 53219), (10268, 55267), (2205, 58978), (2078, 59361), (2076, 59363), (34910, 26017), (2204, 59235), (2332, 59107), (2588, 58851), (34926, 17809), (6172, 59363), (34846, 26081), (2158, 59281), (2156, 59283), (7180, 24688), (2284, 59155), (2412, 59027), (2668, 58771), (7180, 24672), (10397, 53858), (10270, 53856), (10396, 54115), (10524, 53987), (34926, 30609), (11292, 54243), (43165, 21090), (10332, 21411), (10460, 21283), (10588, 21155), (43038, 21088), (11356, 21411), (2221, 58450)]
private def lf_10 : List (Nat × Nat) := [(2092, 58835), (2220, 58707), (2348, 58579), (2604, 58835), (6188, 58835), (35372, 26067), (2205, 57442), (1046, 55912), (2076, 57827), (35420, 24995), (2204, 57699), (2332, 57571), (2588, 57827), (3100, 57827), (6172, 57827), (35356, 25059), (2237, 57410), (2092, 57795), (2108, 57795), (2236, 57667), (2364, 57539), (2620, 57795), (3132, 57795), (6204, 57795), (35388, 25027), (10284, 49617), (10284, 50641), (1030, 64505), (9252, 56283), (33862, 24993), (1540, 57827), (11300, 54235)]
private def lf_11 : List (Nat × Nat) := [(13348, 52187), (33798, 25057), (6285, 57442), (4108, 57827), (38990, 24993), (6284, 57699), (6412, 57571), (6668, 57827), (7180, 57827), (6156, 57827), (38926, 25057), (34942, 24961), (35452, 24963), (34926, 24977), (33910, 31625), (34942, 25985), (36974, 27025), (34942, 29057), (2174, 57729), (2172, 57731), (2300, 57603), (2428, 57475), (2684, 57731), (10300, 17472), (6268, 57731), (10300, 16448), (2172, 49539), (2300, 49411), (2428, 49283), (2684, 49539), (3196, 49539), (6268, 49539)]
private def lf_12 : List (Nat × Nat) := [(10364, 49539), (34878, 16448), (2174, 16769), (9302, 56233), (34862, 25041), (10334, 49569), (34878, 16833), (34862, 26065), (12382, 51617), (10334, 53665), (34878, 25025), (2237, 49216), (2110, 49216), (2092, 49216), (2108, 49216), (2236, 49216), (2364, 49216), (2620, 49216), (3132, 49216), (6204, 49216), (10300, 49216), (9556, 55979), (6285, 24624), (6158, 24624), (4108, 24624), (6349, 24624), (6284, 24624), (6412, 24624), (6668, 24624), (7180, 24624), (6156, 24624), (14541, 16432)]
private def lf_13 : List (Nat × Nat) := [(38926, 24624), (34036, 23307), (34164, 23179), (35956, 21387), (42100, 23435), (34924, 24592), (34924, 25616), (36972, 26640), (34924, 28688), (1253, 30744), (1221, 30776), (3301, 28696), (5349, 26648), (9413, 16432), (33798, 30776), (33910, 22921), (33910, 23433), (2092, 57809), (2220, 57681), (3116, 57809), (6188, 57809), (34860, 25041), (1140, 23435), (1268, 23307), (1396, 23179), (9332, 23435), (141, 24624), (14, 24624), (12, 24624), (205, 24624), (140, 24624), (268, 24624)]
private def lf_14 : List (Nat × Nat) := [(524, 24624), (1036, 24624), (8397, 16432), (32782, 24624), (9238, 55912), (2285, 24592), (2285, 25616), (4333, 26640), (2285, 28688), (1030, 64120), (1540, 30776), (8220, 49603), (34420, 22923), (8220, 49635), (8220, 50627), (8220, 55779), (8220, 53731), (34420, 31115), (1253, 31256), (1221, 31288), (1540, 24624), (3301, 29208), (5349, 27160), (9732, 16432), (33798, 31288), (32894, 16769), (8732, 49633), (8732, 49601), (32894, 17793), (32894, 22913), (32894, 20865), (33404, 16771)]
private def lf_15 : List (Nat × Nat) := [(2285, 57362), (41564, 16803), (41500, 16835), (2285, 58386), (33404, 22915), (33404, 20867), (237, 24592), (237, 25616), (237, 30736), (237, 28688), (33388, 16771), (10268, 49635), (10268, 49603), (33388, 17795), (33388, 22915), (33388, 20867), (173, 57426), (44, 57811), (172, 57683), (300, 57555), (556, 57811), (1068, 57811), (4140, 57811), (33324, 25043), (32878, 16769), (10780, 49633), (10780, 49601), (32878, 17793), (32878, 22913), (32878, 20865), (46, 57809), (44, 57809)]
private def lf_16 : List (Nat × Nat) := [(172, 57681), (556, 57809), (1068, 57809), (4140, 57809), (32814, 25041), (237, 57362), (43548, 16835), (365, 57490), (237, 57618), (237, 58386), (237, 63506), (237, 61458), (1204, 56139), (3124, 54219), (5172, 50123), (4140, 59859), (2092, 61907), (1588, 55755), (2620, 53699), (33973, 23114), (33846, 22600), (34862, 24656), (33846, 23112), (34862, 25680), (36910, 26704), (34878, 20544), (34878, 24640), (10397, 49216), (10270, 49216), (10268, 49216), (10396, 49216), (10524, 49216)]
private def lf_17 : List (Nat × Nat) := [(10780, 49216), (11292, 49216), (14364, 49216), (2285, 57360), (6285, 25648), (6158, 25648), (4108, 25648), (6349, 25648), (6284, 25648), (6412, 25648), (6668, 25648), (6156, 25648), (14541, 17456), (38926, 25648), (6, 31800), (245, 23560), (229, 23560), (197, 31800), (516, 31800), (2293, 21512), (12501, 19496), (8421, 23560), (32774, 31800), (2285, 26130), (2413, 26258), (2285, 26386), (2285, 26128), (4333, 27664), (2285, 29712), (2285, 58898), (2269, 25632), (2285, 17424)]
private def lf_18 : List (Nat × Nat) := [(2285, 30226), (2285, 30224), (2285, 62994), (36972, 27664), (34924, 29712), (2092, 58833), (2220, 58705), (2604, 58833), (6188, 58833), (34860, 26065), (12316, 51683), (10268, 53731), (9748, 22632), (10780, 16480), (12828, 18528), (10780, 20576), (10780, 16448), (1142, 22921), (1142, 23433), (12828, 51681), (2174, 20865), (1142, 31625), (2684, 16769), (1652, 22921), (2684, 20865), (35452, 20867), (2285, 58384), (2205, 24608), (2078, 24608), (2076, 24608), (2269, 24608), (2204, 24608)]
private def lf_19 : List (Nat × Nat) := [(2332, 24608), (2588, 24608), (3100, 24608), (6172, 24608), (34846, 24608), (6285, 24608), (6158, 24608), (4108, 24608), (6349, 24608), (6284, 24608), (6412, 24608), (6668, 24608), (7180, 24608), (6156, 24608), (38926, 24608), (1269, 31242), (1269, 30728), (1397, 31370), (1269, 31498), (1269, 31240), (2301, 28672), (2301, 24576), (1269, 64010)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17, lf_18, lf_19]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 131 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 131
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

private def g_s1 : Graph := extend g_0 14 2

private def g_s2 : Graph := extend g_s1 15 3

private def g_s3 : Graph := extend g_s2 13 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 14 (extend g_s3 8 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 17 (extend g_s3 8 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10268) (b := 49601) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 42070) (b := 22953) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 10268) (b := 49633) sub' (by decide)
  · exact good_sound (a := 10268) (b := 49601) sub' (by decide)
  · exact good_sound (a := 10268) (b := 49601) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 42070) (b := 23465) sub' (by decide)
  · exact sound deg 4 14 _ sub' cert_1
  · exact good_sound (a := 12316) (b := 51681) sub' (by decide)
  · exact good_sound (a := 10268) (b := 53729) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_2
  · exact good_sound (a := 10268) (b := 49601) sub' (by decide)
  · exact good_sound (a := 10268) (b := 49601) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 18 (extend g_s2 13 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 28 (extend g_s2 13 15) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9365) (b := 55914) sub' (by decide)
  · exact good_sound (a := 9238) (b := 55400) sub' (by decide)
  · exact good_sound (a := 9236) (b := 56299) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 9236) (b := 56299) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 9364) (b := 56171) sub' (by decide)
  · exact good_sound (a := 9492) (b := 56043) sub' (by decide)
  · exact good_sound (a := 9748) (b := 55400) sub' (by decide)
  · exact good_sound (a := 9236) (b := 56299) sub' (by decide)
  · exact good_sound (a := 11284) (b := 54251) sub' (by decide)
  · exact good_sound (a := 13332) (b := 52203) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 5 18 _ sub' cert_3
  · exact sound deg 2 28 _ sub' cert_4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 29 (extend g_s1 15 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s1 15 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 37 (extend g_s4 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 40 (extend g_s4 1 6) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 1 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 43 (extend g_s5 2 5) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 2 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 45 (extend g_s6 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 46 (extend g_s6 12 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 54 (extend g_s6 12 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6285) (b := 58482) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_9
  · exact good_sound (a := 4108) (b := 58867) sub' (by decide)
  · exact good_sound (a := 4108) (b := 58867) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39500) (b := 26035) sub' (by decide)
  · exact good_sound (a := 6284) (b := 58739) sub' (by decide)
  · exact good_sound (a := 6412) (b := 58611) sub' (by decide)
  · exact good_sound (a := 6668) (b := 58867) sub' (by decide)
  · exact sound deg 6 46 _ sub' cert_10
  · exact good_sound (a := 6156) (b := 58867) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 47692) (b := 17843) sub' (by decide)
  · exact sound deg 2 54 _ sub' cert_11
  · exact good_sound (a := 39436) (b := 26099) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 65146) sub' (by decide)
  · exact good_sound (a := 6) (b := 64120) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 41556) (b := 23979) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_8
  · exact good_sound (a := 33348) (b := 32187) sub' (by decide)
  · exact good_sound (a := 132) (b := 65403) sub' (by decide)
  · exact good_sound (a := 260) (b := 65275) sub' (by decide)
  · exact good_sound (a := 516) (b := 65019) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 43604) (b := 21931) sub' (by decide)
  · exact good_sound (a := 45652) (b := 19883) sub' (by decide)
  · exact good_sound (a := 41540) (b := 23995) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 33284) (b := 32251) sub' (by decide)

private def g_s7 : Graph := extend g_s4 1 13

private def g_s8 : Graph := extend g_s7 4 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 57 (extend g_s8 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 58 (extend g_s8 5 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2237) (b := 57410) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_12
  · exact good_sound (a := 2092) (b := 57795) sub' (by decide)
  · exact good_sound (a := 2092) (b := 57795) sub' (by decide)
  · exact good_sound (a := 2108) (b := 57795) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2236) (b := 57667) sub' (by decide)
  · exact good_sound (a := 2364) (b := 57539) sub' (by decide)
  · exact good_sound (a := 2620) (b := 57795) sub' (by decide)
  · exact good_sound (a := 3132) (b := 57795) sub' (by decide)
  · exact good_sound (a := 2092) (b := 57795) sub' (by decide)
  · exact good_sound (a := 6204) (b := 57795) sub' (by decide)
  · exact sound deg 6 58 _ sub' cert_13
  · exact absurd (by decide) hn
  · exact good_sound (a := 35388) (b := 25027) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2205) (b := 57442) sub' (by decide)
  · exact good_sound (a := 1046) (b := 55912) sub' (by decide)
  · exact good_sound (a := 2076) (b := 57827) sub' (by decide)
  · exact good_sound (a := 2076) (b := 57827) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 35420) (b := 24995) sub' (by decide)
  · exact good_sound (a := 2204) (b := 57699) sub' (by decide)
  · exact good_sound (a := 2332) (b := 57571) sub' (by decide)
  · exact good_sound (a := 2588) (b := 57827) sub' (by decide)
  · exact good_sound (a := 3100) (b := 57827) sub' (by decide)
  · exact good_sound (a := 2076) (b := 57827) sub' (by decide)
  · exact good_sound (a := 6172) (b := 57827) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 35356) (b := 25059) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 63 (extend g_s4 1 15) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 35452) (b := 16771) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 42580) (b := 22955) sub' (by decide)
  · exact sound deg 3 37 _ sub' cert_6
  · exact good_sound (a := 43612) (b := 16803) sub' (by decide)
  · exact sound deg 3 40 _ sub' cert_7
  · exact good_sound (a := 35452) (b := 16771) sub' (by decide)
  · exact good_sound (a := 35452) (b := 16771) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 45660) (b := 18851) sub' (by decide)
  · exact good_sound (a := 43612) (b := 20899) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 35452) (b := 16771) sub' (by decide)
  · exact sound deg 4 63 _ sub' cert_14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 67 (extend g_s1 15 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 42068) (b := 23467) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 42068) (b := 23467) sub' (by decide)
  · exact sound deg 5 29 _ sub' cert_5
  · exact good_sound (a := 42068) (b := 23467) sub' (by decide)
  · exact good_sound (a := 42196) (b := 23339) sub' (by decide)
  · exact good_sound (a := 42324) (b := 23211) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 42068) (b := 23467) sub' (by decide)
  · exact good_sound (a := 44116) (b := 21419) sub' (by decide)
  · exact good_sound (a := 46164) (b := 19371) sub' (by decide)
  · exact good_sound (a := 42068) (b := 23467) sub' (by decide)
  · exact sound deg 4 67 _ sub' cert_15
  · exact absurd rfl hne

private def g_s9 : Graph := extend g_0 14 4

private def g_s10 : Graph := extend g_s9 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 72 (extend g_s10 15 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 77 (extend g_s10 15 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 98 (extend g_s10 15 14) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 33908) (b := 23435) sub' (by decide)
  · exact sound deg 5 72 _ sub' cert_16
  · exact good_sound (a := 33908) (b := 23435) sub' (by decide)
  · exact good_sound (a := 33908) (b := 23435) sub' (by decide)
  · exact good_sound (a := 33908) (b := 23435) sub' (by decide)
  · exact good_sound (a := 34036) (b := 23307) sub' (by decide)
  · exact good_sound (a := 34164) (b := 23179) sub' (by decide)
  · exact sound deg 6 77 _ sub' cert_17
  · exact good_sound (a := 33908) (b := 23435) sub' (by decide)
  · exact good_sound (a := 35956) (b := 21387) sub' (by decide)
  · exact good_sound (a := 46164) (b := 19371) sub' (by decide)
  · exact good_sound (a := 42100) (b := 23435) sub' (by decide)
  · exact sound deg 2 98 _ sub' cert_18
  · exact absurd rfl hne

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6285) (b := 24624) sub' (by decide)
  · exact good_sound (a := 6158) (b := 24624) sub' (by decide)
  · exact good_sound (a := 4108) (b := 24624) sub' (by decide)
  · exact good_sound (a := 4108) (b := 24624) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6349) (b := 24624) sub' (by decide)
  · exact good_sound (a := 6284) (b := 24624) sub' (by decide)
  · exact good_sound (a := 6412) (b := 24624) sub' (by decide)
  · exact good_sound (a := 6668) (b := 24624) sub' (by decide)
  · exact good_sound (a := 7180) (b := 24624) sub' (by decide)
  · exact good_sound (a := 6156) (b := 24624) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14541) (b := 16432) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 38926) (b := 24624) sub' (by decide)

private def g_s11 : Graph := extend g_0 14 10

private def g_s12 : Graph := extend g_s11 12 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 101 (extend g_s12 2 14) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 65146) sub' (by decide)
  · exact good_sound (a := 6) (b := 31800) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 245) (b := 23560) sub' (by decide)
  · exact good_sound (a := 229) (b := 23560) sub' (by decide)
  · exact good_sound (a := 197) (b := 31800) sub' (by decide)
  · exact good_sound (a := 132) (b := 65403) sub' (by decide)
  · exact good_sound (a := 260) (b := 65275) sub' (by decide)
  · exact good_sound (a := 516) (b := 31800) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2293) (b := 21512) sub' (by decide)
  · exact good_sound (a := 12501) (b := 19496) sub' (by decide)
  · exact good_sound (a := 8421) (b := 23560) sub' (by decide)
  · exact sound deg 6 101 _ sub' cert_19
  · exact good_sound (a := 32774) (b := 31800) sub' (by decide)

private def g_s13 : Graph := extend g_s11 12 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 108 (extend g_s13 2 14) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 133) (b := 65146) sub' (by decide)
  · exact good_sound (a := 6) (b := 31800) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 245) (b := 23560) sub' (by decide)
  · exact good_sound (a := 229) (b := 23560) sub' (by decide)
  · exact good_sound (a := 197) (b := 31800) sub' (by decide)
  · exact good_sound (a := 132) (b := 65403) sub' (by decide)
  · exact good_sound (a := 260) (b := 65275) sub' (by decide)
  · exact good_sound (a := 516) (b := 31800) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2293) (b := 21512) sub' (by decide)
  · exact good_sound (a := 12501) (b := 19496) sub' (by decide)
  · exact good_sound (a := 8421) (b := 23560) sub' (by decide)
  · exact sound deg 6 108 _ sub' cert_20
  · exact good_sound (a := 32774) (b := 31800) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6285) (b := 25648) sub' (by decide)
  · exact good_sound (a := 6158) (b := 25648) sub' (by decide)
  · exact good_sound (a := 4108) (b := 25648) sub' (by decide)
  · exact good_sound (a := 4108) (b := 25648) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6349) (b := 25648) sub' (by decide)
  · exact good_sound (a := 6284) (b := 25648) sub' (by decide)
  · exact good_sound (a := 6412) (b := 25648) sub' (by decide)
  · exact good_sound (a := 6668) (b := 25648) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 6156) (b := 25648) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14541) (b := 17456) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 38926) (b := 25648) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 4 127 (extend g_0 14 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 9429) (b := 23082) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 9429) (b := 22568) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 10461) (b := 16416) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 9557) (b := 23210) sub' (by decide)
  · exact good_sound (a := 9429) (b := 23338) sub' (by decide)
  · exact good_sound (a := 9429) (b := 23080) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 12509) (b := 18464) sub' (by decide)
  · exact good_sound (a := 10461) (b := 20512) sub' (by decide)
  · exact sound deg 4 127 _ sub' cert_21
  · exact absurd rfl hne
  · exact good_sound (a := 9429) (b := 55850) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29715

theorem PEqualNP.Outside.L_lib_29715 : let N : List (List ℕ) := [[7, 8], [2, 9], [3, 10], [11, 12], [5, 13], [6, 14], [0, 15], [1, 2, 8], [1, 2], [2, 3], [3, 4], [4, 5, 12], [4, 5], [5, 6], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29715.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
