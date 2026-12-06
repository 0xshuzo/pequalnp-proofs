import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30263

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [3, 4], [4, 12], [5, 13], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 10 ∧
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
  a.testBit 1 && b.testBit 10 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [140, 1, 141, 0, 0, 142, 138, 143, 144, 145, 0, 146, 147, 148, 149, 139]), (14, [0, 150, 2, 150, 33, 150, 0, 54, 75, 151, 133, 150, 150, 152, 0, 153]), (13, [154, 155, 3, 155, 0, 0, 156, 157, 158, 159, 16, 155, 155, 0, 32, 160]), (1, [161, 0, 0, 0, 162, 163, 164, 165, 166, 167, 4, 14, 15, 168, 169, 170]), (9, [171, 0, 0, 5, 171, 171, 171, 171, 171, 0, 171, 9, 11, 172, 171, 171]), (15, [0, 0, 173, 6, 174, 174, 174, 175, 176, 177, 174, 7, 8, 178, 174, 0]), (2, [179, 180, 0, 0, 181, 182, 183, 184, 185, 186, 0, 187, 188, 189, 190, 191]), (2, [179, 180, 0, 0, 181, 182, 183, 184, 185, 186, 0, 187, 188, 189, 190, 191]), (2, [179, 180, 0, 0, 181, 182, 183, 184, 185, 186, 0, 187, 188, 189, 190, 191]), (3, [192, 193, 194, 0, 0, 195, 196, 197, 198, 199, 10, 0, 200, 201, 202, 203]), (2, [204, 180, 0, 0, 205, 182, 206, 207, 208, 209, 0, 210, 188, 189, 190, 191]), (11, [211, 212, 212, 212, 0, 213, 214, 215, 216, 217, 12, 0, 0, 218, 219, 220]), (2, [221, 180, 0, 0, 222, 182, 223, 224, 225, 226, 0, 13, 227, 189, 190, 191]), (3, [228, 193, 229, 0, 0, 230, 231, 228, 228, 228, 210, 0, 228, 232, 233, 234]), (3, [192, 235, 236, 0, 0, 237, 238, 197, 198, 199, 239, 0, 240, 241, 242, 243]), (11, [211, 244, 245, 244, 0, 246, 247, 215, 216, 217, 248, 0, 0, 249, 250, 251]), (1, [161, 0, 0, 0, 252, 253, 164, 165, 166, 167, 17, 30, 31, 168, 254, 170]), (2, [255, 256, 0, 0, 257, 258, 259, 260, 261, 262, 0, 18, 22, 29, 263, 264]), (3, [265, 193, 19, 0, 0, 20, 266, 267, 268, 269, 210, 0, 270, 271, 21, 272]), (9, [273, 0, 0, 274, 273, 273, 273, 273, 273, 0, 273, 194, 229, 275, 273, 273]), (9, [276, 0, 0, 277, 276, 277, 276, 276, 276, 0, 276, 195, 230, 278, 277, 276]), (5, [279, 280, 281, 280, 282, 0, 0, 283, 284, 285, 282, 286, 287, 288, 0, 289]), (4, [290, 23, 291, 292, 0, 0, 0, 293, 294, 295, 296, 292, 27, 297, 298, 28]), (9, [299, 0, 0, 300, 299, 24, 299, 299, 299, 0, 299, 300, 25, 172, 26, 299]), (11, [301, 302, 302, 302, 0, 301, 303, 301, 301, 301, 304, 0, 0, 305, 306, 307]), (11, [308, 212, 212, 212, 0, 213, 214, 309, 310, 311, 304, 0, 0, 305, 219, 220]), (11, [312, 302, 302, 302, 0, 301, 303, 312, 312, 312, 304, 0, 0, 305, 312, 307]), (11, [313, 314, 314, 314, 0, 315, 316, 317, 318, 319, 304, 0, 0, 305, 320, 321]), (6, [0, 322, 323, 324, 325, 322, 0, 326, 327, 328, 325, 324, 322, 329, 330, 0]), (9, [299, 0, 0, 331, 299, 331, 299, 299, 299, 0, 299, 331, 331, 172, 331, 299]), (3, [192, 235, 236, 0, 0, 237, 238, 197, 198, 199, 239, 0, 332, 333, 242, 243]), (11, [211, 244, 245, 244, 0, 246, 247, 215, 216, 217, 248, 0, 0, 334, 250, 251])]
private def br_1 : List (Nat × List Nat) := [(5, [335, 280, 336, 280, 337, 0, 0, 338, 339, 285, 337, 280, 280, 340, 0, 289]), (13, [341, 342, 342, 342, 0, 0, 343, 344, 345, 346, 34, 342, 342, 0, 53, 347]), (1, [348, 0, 0, 0, 349, 253, 350, 351, 352, 167, 35, 51, 52, 353, 254, 170]), (2, [354, 355, 0, 0, 257, 356, 357, 358, 359, 360, 0, 36, 41, 46, 361, 362]), (3, [363, 193, 364, 0, 0, 37, 365, 366, 367, 368, 210, 0, 270, 271, 40, 369]), (4, [370, 38, 371, 372, 0, 0, 0, 373, 374, 375, 376, 377, 378, 379, 380, 39]), (15, [0, 0, 381, 382, 383, 382, 383, 384, 385, 386, 383, 387, 388, 389, 382, 0]), (6, [0, 390, 391, 392, 393, 392, 0, 394, 395, 396, 393, 397, 398, 399, 392, 0]), (5, [279, 280, 281, 280, 400, 0, 0, 283, 284, 285, 400, 401, 402, 403, 0, 289]), (11, [404, 405, 405, 405, 0, 42, 406, 407, 408, 409, 410, 0, 0, 411, 45, 412]), (4, [413, 43, 414, 415, 0, 0, 0, 416, 417, 418, 419, 415, 420, 421, 422, 44]), (15, [0, 0, 423, 424, 425, 426, 425, 427, 428, 429, 425, 424, 430, 431, 426, 0]), (6, [0, 432, 433, 434, 435, 436, 0, 437, 438, 439, 435, 434, 440, 441, 436, 0]), (5, [442, 280, 443, 280, 444, 0, 0, 445, 446, 285, 444, 280, 447, 448, 0, 289]), (12, [449, 450, 450, 450, 47, 0, 451, 452, 453, 454, 455, 450, 0, 0, 50, 456]), (4, [457, 48, 458, 459, 0, 0, 0, 460, 461, 462, 463, 459, 459, 464, 465, 49]), (15, [0, 0, 466, 467, 468, 467, 468, 469, 470, 471, 468, 467, 467, 472, 467, 0]), (6, [0, 473, 474, 475, 476, 475, 0, 477, 478, 479, 476, 475, 475, 480, 475, 0]), (5, [481, 482, 483, 484, 485, 0, 0, 486, 487, 488, 485, 484, 484, 489, 0, 490]), (3, [363, 235, 364, 0, 0, 491, 365, 366, 367, 368, 492, 0, 493, 494, 495, 369]), (11, [404, 405, 405, 405, 0, 496, 406, 407, 408, 409, 248, 0, 0, 334, 497, 412]), (5, [335, 280, 336, 280, 498, 0, 0, 338, 339, 285, 498, 280, 280, 340, 0, 289]), (0, [0, 0, 499, 55, 500, 58, 500, 0, 501, 502, 500, 62, 64, 503, 70, 500]), (1, [504, 0, 0, 0, 505, 506, 507, 508, 509, 167, 56, 510, 511, 512, 513, 170]), (2, [57, 514, 0, 0, 515, 516, 517, 518, 519, 520, 0, 521, 522, 523, 524, 525]), (15, [0, 0, 173, 179, 179, 179, 179, 175, 176, 177, 179, 179, 179, 179, 179, 0]), (13, [526, 527, 527, 527, 0, 0, 528, 529, 530, 531, 59, 527, 527, 0, 532, 533]), (2, [255, 514, 0, 0, 534, 356, 259, 518, 519, 520, 0, 60, 61, 523, 361, 525]), (3, [535, 193, 536, 0, 0, 535, 537, 538, 539, 540, 541, 0, 542, 543, 544, 545]), (11, [546, 547, 547, 547, 0, 546, 548, 549, 550, 551, 410, 0, 0, 411, 552, 553]), (3, [554, 193, 555, 0, 0, 556, 557, 558, 559, 560, 63, 0, 561, 562, 563, 564]), (2, [204, 514, 0, 0, 565, 566, 206, 518, 519, 520, 0, 541, 567, 568, 569, 525])]
private def br_2 : List (Nat × List Nat) := [(11, [570, 571, 571, 571, 0, 572, 573, 574, 575, 576, 65, 0, 0, 67, 577, 578]), (2, [221, 514, 0, 0, 579, 580, 223, 518, 519, 520, 0, 66, 410, 581, 582, 525]), (3, [583, 193, 584, 0, 0, 585, 586, 587, 588, 589, 541, 0, 583, 583, 590, 591]), (13, [526, 592, 592, 592, 0, 0, 593, 594, 595, 596, 68, 592, 155, 0, 597, 598]), (2, [255, 514, 0, 0, 534, 356, 259, 518, 519, 520, 0, 69, 411, 523, 361, 525]), (3, [599, 193, 584, 0, 0, 585, 586, 587, 588, 589, 541, 0, 542, 543, 590, 591]), (13, [526, 527, 527, 527, 0, 0, 528, 529, 530, 531, 71, 527, 527, 0, 74, 533]), (2, [255, 514, 0, 0, 534, 356, 259, 518, 519, 520, 0, 72, 73, 523, 361, 525]), (3, [600, 193, 536, 0, 0, 535, 537, 538, 539, 540, 541, 0, 542, 543, 600, 545]), (11, [601, 547, 547, 547, 0, 546, 548, 549, 550, 551, 410, 0, 0, 411, 601, 553]), (5, [335, 602, 602, 602, 498, 0, 0, 603, 604, 605, 498, 602, 602, 606, 0, 607]), (13, [608, 155, 76, 155, 0, 0, 609, 610, 90, 159, 110, 155, 155, 0, 132, 160]), (1, [611, 0, 0, 0, 162, 163, 612, 613, 614, 167, 77, 88, 89, 615, 169, 170]), (15, [0, 0, 173, 78, 174, 174, 174, 175, 176, 177, 174, 82, 84, 472, 174, 0]), (2, [179, 616, 0, 0, 79, 617, 80, 184, 185, 186, 0, 618, 619, 620, 621, 81]), (9, [171, 0, 0, 622, 171, 171, 171, 171, 171, 0, 171, 622, 622, 622, 171, 171]), (9, [171, 0, 0, 623, 171, 171, 171, 171, 171, 0, 171, 623, 623, 623, 171, 171]), (9, [191, 0, 0, 191, 191, 191, 191, 191, 191, 0, 191, 191, 191, 191, 191, 171]), (3, [624, 193, 625, 0, 0, 387, 626, 627, 628, 629, 83, 0, 630, 631, 632, 243]), (2, [179, 616, 0, 0, 565, 566, 206, 184, 185, 186, 0, 541, 619, 620, 621, 633]), (11, [634, 635, 635, 635, 0, 430, 636, 637, 638, 639, 85, 0, 0, 640, 641, 251]), (2, [179, 616, 0, 0, 579, 580, 223, 184, 185, 186, 0, 86, 227, 620, 621, 642]), (3, [643, 193, 644, 0, 0, 388, 645, 646, 647, 648, 541, 0, 87, 649, 650, 272]), (9, [171, 0, 0, 651, 171, 171, 171, 171, 171, 0, 171, 200, 651, 651, 171, 171]), (3, [652, 235, 236, 0, 0, 653, 626, 654, 655, 199, 239, 0, 240, 241, 656, 243]), (11, [657, 244, 245, 244, 0, 658, 636, 659, 660, 217, 248, 0, 0, 249, 661, 251]), (15, [0, 0, 173, 91, 468, 662, 468, 175, 176, 177, 468, 102, 104, 472, 662, 0]), (1, [663, 0, 0, 0, 664, 665, 612, 666, 667, 167, 92, 668, 669, 615, 670, 170]), (2, [179, 616, 0, 0, 93, 617, 95, 184, 185, 186, 0, 671, 424, 672, 621, 98]), (7, [673, 0, 674, 675, 673, 676, 673, 0, 0, 94, 673, 675, 675, 677, 676, 673]), (9, [678, 0, 0, 679, 678, 680, 678, 678, 679, 0, 678, 679, 679, 681, 680, 678]), (4, [290, 96, 291, 682, 0, 0, 0, 293, 294, 295, 463, 682, 682, 464, 683, 684])]
private def br_3 : List (Nat × List Nat) := [(7, [673, 0, 674, 685, 673, 676, 673, 0, 0, 97, 673, 685, 685, 677, 676, 673]), (8, [686, 687, 0, 688, 688, 688, 689, 690, 0, 0, 688, 688, 688, 688, 688, 691]), (6, [0, 99, 323, 692, 692, 692, 0, 326, 327, 693, 692, 692, 692, 692, 692, 0]), (4, [322, 100, 322, 694, 0, 0, 0, 322, 322, 322, 694, 694, 694, 694, 695, 322]), (7, [696, 0, 674, 696, 696, 696, 696, 0, 0, 101, 696, 696, 696, 696, 696, 673]), (8, [697, 687, 0, 697, 697, 697, 697, 697, 0, 0, 697, 697, 697, 697, 697, 698]), (3, [624, 193, 625, 0, 0, 387, 626, 627, 628, 629, 103, 0, 699, 700, 632, 243]), (2, [179, 616, 0, 0, 565, 566, 206, 184, 185, 186, 0, 541, 567, 672, 621, 633]), (11, [634, 635, 635, 635, 0, 430, 636, 637, 638, 639, 105, 0, 0, 701, 641, 251]), (2, [179, 616, 0, 0, 579, 580, 223, 184, 185, 186, 0, 106, 410, 672, 621, 642]), (3, [643, 193, 644, 0, 0, 388, 645, 646, 647, 648, 541, 0, 107, 702, 650, 272]), (1, [663, 0, 0, 0, 664, 665, 612, 666, 667, 167, 108, 703, 248, 704, 670, 170]), (7, [673, 0, 674, 705, 673, 676, 673, 0, 0, 109, 673, 706, 705, 677, 676, 673]), (9, [678, 0, 0, 707, 678, 680, 678, 678, 707, 0, 678, 708, 707, 681, 680, 678]), (2, [255, 256, 0, 0, 534, 356, 259, 260, 261, 262, 0, 111, 120, 130, 361, 264]), (1, [611, 0, 0, 0, 252, 253, 612, 613, 709, 167, 112, 118, 119, 615, 254, 170]), (3, [710, 193, 113, 0, 0, 114, 645, 711, 116, 269, 541, 0, 542, 543, 117, 272]), (15, [0, 0, 173, 671, 712, 712, 712, 175, 176, 177, 712, 625, 644, 713, 712, 0]), (7, [714, 0, 715, 716, 714, 716, 714, 0, 0, 115, 714, 717, 718, 719, 716, 714]), (9, [720, 0, 0, 721, 720, 721, 720, 720, 721, 0, 720, 722, 723, 724, 721, 720]), (15, [0, 0, 725, 671, 726, 726, 726, 175, 176, 177, 726, 628, 647, 727, 726, 0]), (5, [279, 280, 281, 280, 400, 0, 0, 283, 284, 285, 400, 401, 402, 403, 0, 289]), (3, [710, 193, 236, 0, 0, 653, 645, 711, 655, 269, 541, 0, 542, 543, 656, 272]), (3, [710, 193, 728, 0, 0, 729, 645, 711, 730, 269, 541, 0, 542, 543, 731, 272]), (1, [611, 0, 0, 0, 252, 253, 612, 613, 709, 167, 121, 128, 129, 615, 254, 170]), (4, [290, 122, 291, 415, 0, 0, 0, 293, 294, 295, 463, 415, 126, 464, 683, 127]), (15, [0, 0, 173, 424, 468, 123, 468, 175, 176, 177, 468, 424, 124, 472, 125, 0]), (11, [732, 733, 733, 733, 0, 426, 426, 734, 735, 736, 410, 0, 0, 411, 737, 426]), (11, [634, 635, 635, 635, 0, 430, 738, 637, 638, 639, 410, 0, 0, 411, 641, 739]), (11, [732, 733, 733, 733, 0, 426, 740, 734, 735, 736, 410, 0, 0, 411, 740, 740]), (11, [313, 314, 314, 314, 0, 420, 316, 317, 318, 319, 410, 0, 0, 411, 741, 321]), (6, [0, 322, 323, 434, 476, 322, 0, 326, 327, 328, 476, 434, 322, 480, 330, 0])]
private def br_4 : List (Nat × List Nat) := [(3, [742, 743, 240, 0, 0, 744, 745, 746, 703, 747, 567, 0, 332, 748, 749, 750]), (11, [751, 752, 245, 410, 0, 658, 738, 753, 660, 311, 410, 0, 0, 411, 661, 739]), (7, [673, 0, 754, 755, 673, 755, 673, 0, 0, 131, 673, 755, 755, 677, 755, 673]), (9, [678, 0, 0, 756, 678, 756, 678, 678, 756, 0, 678, 756, 756, 681, 756, 678]), (5, [335, 280, 336, 280, 498, 0, 0, 338, 339, 285, 498, 280, 280, 340, 0, 289]), (13, [341, 342, 342, 342, 0, 0, 343, 344, 345, 346, 134, 342, 342, 0, 137, 347]), (2, [354, 355, 0, 0, 534, 356, 357, 358, 359, 360, 0, 135, 136, 757, 361, 362]), (3, [363, 193, 364, 0, 0, 758, 365, 366, 367, 368, 541, 0, 542, 543, 759, 369]), (11, [404, 405, 405, 405, 0, 760, 406, 407, 408, 409, 410, 0, 0, 411, 761, 412]), (5, [335, 280, 336, 280, 498, 0, 0, 338, 339, 285, 498, 280, 280, 340, 0, 289]), (4, [290, 762, 291, 762, 0, 0, 0, 293, 294, 763, 463, 764, 765, 464, 766, 767]), (6, [0, 768, 323, 768, 476, 769, 0, 326, 327, 770, 476, 771, 772, 480, 773, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(32890, 1925), (123, 1028), (32858, 18341), (123, 1924), (123, 1796), (123, 1540), (32858, 32677), (32858, 30629), (32858, 26533), (32890, 18309), (22570, 34773), (23082, 34261), (30762, 34773), (55338, 2005), (14347, 17460), (14346, 51189), (14411, 17460), (14474, 17460), (15114, 17460), (14858, 50677), (47114, 18421), (3, 31804), (115, 15372), (99, 15372), (67, 31804), (130, 31804), (770, 31804), (514, 65021), (8275, 23596), (16387, 15372), (32770, 32765), (14350, 51185)]
private def lf_1 : List (Nat × Nat) := [(22574, 42961), (22571, 33876), (14350, 50288), (22571, 34772), (22571, 34644), (22571, 34388), (22574, 42064), (7, 64632), (6, 65529), (32854, 32681), (16422, 49113), (32838, 32697), (134, 64632), (262, 64632), (518, 64632), (14342, 51193), (12294, 53241), (8198, 57337), (16390, 49145), (32774, 32761), (11, 17460), (10, 65525), (14, 65521), (16430, 49105), (32846, 32689), (138, 17460), (778, 17460), (522, 50677), (12302, 53233), (8206, 57329), (16398, 49137), (32782, 32753)]
private def lf_2 : List (Nat × Nat) := [(7, 1032), (16438, 1032), (71, 1032), (134, 1032), (262, 1032), (518, 1032), (18486, 1032), (2059, 17460), (2062, 63473), (18478, 47057), (34894, 30641), (2186, 17460), (2826, 17460), (2570, 50677), (10254, 55281), (18446, 47089), (34830, 30705), (7, 3080), (16438, 3080), (71, 3080), (134, 3080), (262, 3080), (518, 3080), (12294, 3080), (34902, 30633), (14, 63473), (16430, 47057), (32846, 30641), (8206, 55281), (16398, 47089), (32782, 30705), (10, 51189)]
private def lf_3 : List (Nat × Nat) := [(2163, 1036), (2131, 17452), (75, 17460), (2163, 1032), (2163, 13324), (2163, 9228), (2163, 17420), (32778, 18421), (2058, 51189), (4195, 3084), (12371, 19500), (2123, 17460), (4195, 3080), (4195, 11276), (4195, 19468), (34826, 18421), (115, 15368), (99, 15368), (16387, 15368), (7, 15368), (6, 15368), (16438, 15368), (16422, 15368), (71, 15368), (134, 15368), (262, 15368), (518, 15368), (16390, 15368), (32774, 15368), (11, 31796), (75, 31796), (138, 31796)]
private def lf_4 : List (Nat × Nat) := [(778, 31796), (522, 65013), (18486, 13320), (18486, 9224), (32778, 32757), (14, 51185), (22566, 34777), (14, 59377), (16430, 34769), (34902, 18345), (16430, 42961), (49226, 16309), (6186, 34773), (16395, 15412), (16398, 1072), (16395, 16308), (16395, 16180), (6698, 34261), (16398, 15408), (16398, 13360), (16398, 9264), (38954, 2005), (39018, 1941), (6251, 1044), (20518, 3096), (6251, 1940), (6251, 1812), (6251, 1556), (22574, 1040), (22574, 9232), (6251, 17428), (22574, 34769)]
private def lf_5 : List (Nat × Nat) := [(20518, 36825), (12310, 53225), (2062, 51185), (34894, 18353), (20518, 3080), (20518, 11272), (18446, 34801), (34830, 18417), (2059, 29748), (2186, 29748), (2826, 29748), (2570, 62965), (36966, 20361), (2063, 13328), (2062, 13328), (18478, 13328), (2127, 13328), (2190, 13328), (2318, 13328), (2574, 13328), (18446, 13328), (34830, 13328), (6250, 34709), (22571, 1108), (20518, 3160), (22574, 1104), (22571, 2004), (22571, 1876), (6762, 34197), (22574, 9296), (22634, 34709), (41046, 24489)]
private def lf_6 : List (Nat × Nat) := [(2163, 13320), (2163, 9224), (4195, 11272), (63562, 1973), (30731, 1076), (30734, 1072), (30731, 1972), (30731, 1844), (14378, 34773), (14351, 17456), (14350, 17456), (14415, 17456), (14478, 17456), (14606, 17456), (14862, 17456), (47118, 17456), (3, 31800), (16434, 15368), (67, 31800), (130, 31800), (770, 31800), (41042, 24493), (7, 31800), (6, 31800), (103, 15368), (71, 31800), (134, 31800), (262, 31800), (518, 31800), (16391, 15368), (32774, 31800), (15, 17456)]
private def lf_7 : List (Nat × Nat) := [(14, 17456), (79, 17456), (142, 17456), (270, 17456), (526, 17456), (32782, 17456), (32874, 16277), (107, 15380), (6247, 1048), (107, 16276), (107, 16148), (107, 15892), (111, 1040), (111, 15376), (111, 13328), (111, 9232), (111, 17424), (16427, 48212), (2070, 50280), (16431, 33872), (16427, 49108), (16427, 48980), (16427, 48724), (16431, 48208), (16431, 46160), (16431, 42064), (106, 49045), (16427, 15444), (34838, 17512), (16431, 1104), (16427, 16340), (16427, 16212)]
private def lf_8 : List (Nat × Nat) := [(618, 48533), (16431, 15440), (16431, 13392), (16431, 9296), (16399, 1072), (16399, 15408), (16399, 13360), (16399, 9264), (2063, 17456), (2062, 17456), (2127, 17456), (2190, 17456), (2318, 17456), (2574, 17456), (4199, 3080), (4199, 11272), (34830, 17456), (34922, 14229), (2155, 13332), (4199, 3096), (2155, 14228), (2155, 14100), (2155, 13844), (2159, 1040), (2159, 13328), (2159, 9232), (2159, 17424), (18475, 46164), (20519, 35928), (18479, 33872), (12310, 52328), (18475, 47060)]
private def lf_9 : List (Nat × Nat) := [(18475, 46932), (18475, 46676), (18479, 46160), (18479, 42064), (2154, 46997), (18475, 13396), (20519, 3160), (18479, 1104), (45078, 19560), (18475, 14292), (18475, 14164), (2666, 46485), (18479, 13392), (18479, 9296), (51274, 14261), (18443, 13364), (18447, 1072), (18443, 14260), (18443, 14132), (18447, 13360), (18447, 9264), (6159, 17456), (6158, 17456), (6223, 17456), (6286, 17456), (6414, 17456), (6670, 17456), (24630, 7176), (38926, 17456), (39018, 10133), (6251, 9236), (8295, 7192)]
private def lf_10 : List (Nat × Nat) := [(6251, 10132), (6251, 10004), (6251, 9748), (6255, 1040), (6255, 9232), (6255, 17424), (22571, 42068), (8214, 56424), (22575, 33872), (22571, 42964), (22571, 42836), (22571, 42580), (22575, 42064), (6250, 42901), (22571, 9300), (40982, 23656), (22575, 1104), (22571, 10196), (22571, 10068), (6762, 42389), (22575, 9296), (55370, 10165), (6186, 42965), (22539, 9268), (8279, 7208), (22543, 1072), (22539, 10164), (22539, 10036), (6698, 42453), (22543, 9264), (38954, 10197), (34898, 18349)]
private def lf_11 : List (Nat × Nat) := [(18482, 1032), (18482, 13320), (18482, 9224), (34930, 18317), (45138, 20397), (36962, 20365), (30735, 1072), (22698, 33877), (22702, 33873), (22698, 34645), (22698, 34389), (22702, 42065), (3, 32700), (83, 32684), (16546, 48217), (67, 32700), (130, 64633), (770, 64633), (22690, 33881), (20642, 35929), (8275, 24492), (16514, 48249), (6, 64633), (32854, 31785), (16550, 48217), (32838, 31801), (134, 64633), (262, 64633), (518, 64633), (22694, 33881), (20646, 35929), (41046, 23593)]
private def lf_12 : List (Nat × Nat) := [(16518, 48249), (32774, 31865), (14347, 18356), (14350, 50289), (47182, 17457), (14478, 50289), (14606, 50289), (14862, 50289), (30862, 33905), (47118, 17521), (119, 15368), (34902, 17449), (14, 50289), (32846, 17457), (142, 50289), (270, 50289), (526, 50289), (2167, 1032), (2167, 13320), (2167, 9224), (16526, 33905), (32782, 17521), (45142, 19497), (2062, 50289), (34894, 17457), (2190, 50289), (2318, 50289), (2574, 50289), (18574, 33905), (34830, 17521), (11, 18356), (14, 64625)]
private def lf_13 : List (Nat × Nat) := [(16558, 48209), (32846, 31793), (142, 64625), (270, 64625), (526, 64625), (20654, 35921), (24750, 35921), (16526, 48241), (32782, 31857), (119, 1032), (103, 1032), (4199, 1032), (8311, 1032), (16391, 1032), (2059, 18356), (2062, 62577), (18606, 46161), (34894, 29745), (2190, 62577), (2318, 62577), (2574, 62577), (18574, 46193), (34830, 29809), (119, 3080), (103, 3080), (8311, 3080), (16391, 3080), (34902, 29737), (14, 62577), (16558, 46161), (32846, 29745), (142, 62577)]
private def lf_14 : List (Nat × Nat) := [(270, 62577), (526, 62577), (16526, 46193), (32782, 29809), (10254, 54385), (43086, 21553), (10382, 54385), (10510, 54385), (10766, 54385), (26766, 38001), (43022, 21617), (34934, 13321), (34934, 17417), (36966, 19465), (6190, 50257), (6318, 50257), (6446, 50257), (6702, 50257), (14382, 50257), (38958, 17489), (14347, 18228), (14411, 18228), (14474, 18228), (3, 32572), (67, 32572), (130, 32572), (770, 15372), (8275, 24364), (6, 64632), (16423, 48216), (14342, 50296), (12294, 52344)]
private def lf_15 : List (Nat × Nat) := [(8198, 56440), (16391, 48248), (87, 32552), (71, 32568), (15, 64624), (14, 64624), (75, 18228), (142, 64624), (270, 64624), (526, 64624), (12302, 52336), (8206, 56432), (16399, 48240), (32774, 1032), (2063, 62576), (2062, 62576), (2123, 18228), (2190, 62576), (2318, 62576), (2574, 62576), (10254, 54384), (18447, 46192), (32774, 3080), (15, 62576), (14, 62576), (75, 32564), (142, 62576), (270, 62576), (526, 62576), (8206, 54384), (16399, 46192), (2135, 30504)]
private def lf_16 : List (Nat × Nat) := [(11, 18228), (2131, 18220), (138, 18228), (2163, 1804), (2163, 18188), (2059, 18228), (12371, 20268), (2186, 18228), (4195, 3852), (4195, 20236), (14606, 50288), (3, 65404), (115, 16140), (99, 16140), (130, 65404), (770, 64632), (22563, 33880), (20515, 35928), (16387, 49020), (22567, 33880), (8454, 56440), (22830, 34001), (23338, 34005), (32854, 31913), (14606, 50417), (22830, 42193), (22830, 34513), (119, 16136), (14606, 50929), (22830, 42705), (71, 15384), (6251, 18196)]
private def lf_17 : List (Nat × Nat) := [(71, 48152), (32838, 31929), (32838, 32185), (22826, 34517), (71, 32056), (47434, 18101), (71, 32184), (71, 64824), (32774, 31864), (22571, 1620), (32774, 15384), (6250, 51093), (32774, 31993), (32774, 32249), (55594, 1749), (20527, 35920), (8462, 56432), (10510, 54384), (8462, 54384), (2163, 14092), (8307, 3080), (34902, 29865), (20782, 36049), (2167, 14088), (20782, 36561), (770, 15368), (11, 32564), (138, 32564), (14, 50288), (14, 58480), (16686, 34001), (17194, 48341)]
private def lf_18 : List (Nat × Nat) := [(34902, 17577), (16686, 48337), (16686, 46289), (16686, 42193), (16686, 34513), (2135, 18216), (16686, 48849), (16686, 46801), (16686, 42705), (778, 64628), (270, 50288), (270, 58480), (4195, 1036), (12371, 18220), (4195, 1804), (4195, 18188), (2063, 50288), (2062, 50288), (2190, 50288), (2318, 50288), (2574, 50288), (18447, 33904), (2123, 30516), (34826, 30709), (12310, 52296), (18447, 13328), (11, 30516), (10, 63477), (2131, 30508), (75, 30516), (138, 30516), (522, 62965)]
private def lf_19 : List (Nat × Nat) := [(4199, 9224), (2163, 30476), (32778, 30709), (2059, 30516), (2058, 63477), (2186, 30516), (23338, 42197), (41046, 23721), (8279, 24360), (8279, 23592), (2135, 17448), (2167, 17416), (12375, 19496), (4199, 19464), (26, 34757), (538, 34245), (2074, 34757), (12314, 34757), (39018, 18325), (32794, 1989), (90, 34693), (122, 34693), (634, 34181), (2170, 34693), (4218, 34693), (16506, 34693)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17, lf_18, lf_19]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 140 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 140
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

private def g_s1 : Graph := extend g_0 10 1

private def g_s2 : Graph := extend g_s1 14 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 16 (extend g_s2 13 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 32 (extend g_s2 13 14) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 14347) (b := 17460) sub' (by decide)
  · exact good_sound (a := 14346) (b := 51189) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 14346) (b := 51189) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 14411) (b := 17460) sub' (by decide)
  · exact good_sound (a := 14474) (b := 17460) sub' (by decide)
  · exact good_sound (a := 15114) (b := 17460) sub' (by decide)
  · exact good_sound (a := 14858) (b := 50677) sub' (by decide)
  · exact sound deg 6 16 _ sub' cert_1
  · exact good_sound (a := 14346) (b := 51189) sub' (by decide)
  · exact good_sound (a := 14346) (b := 51189) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 32 _ sub' cert_2
  · exact good_sound (a := 47114) (b := 18421) sub' (by decide)

private def g_s3 : Graph := extend g_s1 14 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 34 (extend g_s3 13 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 53 (extend g_s3 13 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 14351) (b := 17456) sub' (by decide)
  · exact good_sound (a := 14350) (b := 17456) sub' (by decide)
  · exact good_sound (a := 14350) (b := 17456) sub' (by decide)
  · exact good_sound (a := 14350) (b := 17456) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 14415) (b := 17456) sub' (by decide)
  · exact good_sound (a := 14478) (b := 17456) sub' (by decide)
  · exact good_sound (a := 14606) (b := 17456) sub' (by decide)
  · exact good_sound (a := 14862) (b := 17456) sub' (by decide)
  · exact sound deg 6 34 _ sub' cert_3
  · exact good_sound (a := 14350) (b := 17456) sub' (by decide)
  · exact good_sound (a := 14350) (b := 17456) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 53 _ sub' cert_4
  · exact good_sound (a := 47118) (b := 17456) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 54 (extend g_s1 14 7) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s1 14 8

private def g_s5 : Graph := extend g_s4 13 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 77 (extend g_s5 1 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 88 (extend g_s5 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 89 (extend g_s5 1 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 32572) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 115) (b := 15372) sub' (by decide)
  · exact good_sound (a := 99) (b := 15372) sub' (by decide)
  · exact good_sound (a := 67) (b := 32572) sub' (by decide)
  · exact good_sound (a := 130) (b := 32572) sub' (by decide)
  · exact good_sound (a := 770) (b := 15372) sub' (by decide)
  · exact good_sound (a := 514) (b := 65021) sub' (by decide)
  · exact sound deg 6 77 _ sub' cert_6
  · exact sound deg 2 88 _ sub' cert_7
  · exact sound deg 2 89 _ sub' cert_8
  · exact good_sound (a := 8275) (b := 24364) sub' (by decide)
  · exact good_sound (a := 16387) (b := 15372) sub' (by decide)
  · exact good_sound (a := 32770) (b := 32765) sub' (by decide)

private def g_s6 : Graph := extend g_s4 13 8

private def g_s7 : Graph := extend g_s6 15 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 92 (extend g_s7 1 10) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 65404) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 115) (b := 16140) sub' (by decide)
  · exact good_sound (a := 99) (b := 16140) sub' (by decide)
  · exact good_sound (a := 67) (b := 32572) sub' (by decide)
  · exact good_sound (a := 130) (b := 65404) sub' (by decide)
  · exact good_sound (a := 770) (b := 64632) sub' (by decide)
  · exact good_sound (a := 514) (b := 65021) sub' (by decide)
  · exact sound deg 6 92 _ sub' cert_9
  · exact good_sound (a := 22563) (b := 33880) sub' (by decide)
  · exact good_sound (a := 20515) (b := 35928) sub' (by decide)
  · exact good_sound (a := 8275) (b := 24364) sub' (by decide)
  · exact good_sound (a := 16387) (b := 49020) sub' (by decide)
  · exact good_sound (a := 32770) (b := 32765) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 102 (extend g_s6 15 11) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s6 15 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 105 (extend g_s8 11 10) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2063) (b := 62576) sub' (by decide)
  · exact good_sound (a := 2062) (b := 62576) sub' (by decide)
  · exact good_sound (a := 2062) (b := 62576) sub' (by decide)
  · exact good_sound (a := 2062) (b := 62576) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18479) (b := 46160) sub' (by decide)
  · exact good_sound (a := 2123) (b := 18228) sub' (by decide)
  · exact good_sound (a := 2190) (b := 62576) sub' (by decide)
  · exact good_sound (a := 2318) (b := 62576) sub' (by decide)
  · exact good_sound (a := 2574) (b := 62576) sub' (by decide)
  · exact sound deg 6 105 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10510) (b := 54384) sub' (by decide)
  · exact good_sound (a := 18447) (b := 46192) sub' (by decide)
  · exact good_sound (a := 34826) (b := 18421) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 22571) (b := 33876) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 22575) (b := 33872) sub' (by decide)
  · exact good_sound (a := 14606) (b := 50288) sub' (by decide)
  · exact good_sound (a := 22575) (b := 33872) sub' (by decide)
  · exact good_sound (a := 22571) (b := 34772) sub' (by decide)
  · exact good_sound (a := 22571) (b := 34644) sub' (by decide)
  · exact good_sound (a := 22571) (b := 34388) sub' (by decide)
  · exact good_sound (a := 22575) (b := 33872) sub' (by decide)
  · exact sound deg 3 102 _ sub' cert_10
  · exact node_8 deg sub'
  · exact good_sound (a := 22575) (b := 42064) sub' (by decide)
  · exact good_sound (a := 14606) (b := 50288) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 110 (extend g_s4 13 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 132 (extend g_s4 13 14) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 14347) (b := 18228) sub' (by decide)
  · exact good_sound (a := 14346) (b := 51189) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 14346) (b := 51189) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 14411) (b := 18228) sub' (by decide)
  · exact good_sound (a := 14474) (b := 18228) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 14858) (b := 50677) sub' (by decide)
  · exact sound deg 6 110 _ sub' cert_12
  · exact good_sound (a := 14346) (b := 51189) sub' (by decide)
  · exact good_sound (a := 14346) (b := 51189) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 132 _ sub' cert_13
  · exact good_sound (a := 47114) (b := 18421) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 133 (extend g_s1 14 10) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 22570) (b := 34773) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 22570) (b := 34773) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 22570) (b := 34773) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 54 _ sub' cert_5
  · exact node_4 deg sub'
  · exact good_sound (a := 23082) (b := 34261) sub' (by decide)
  · exact sound deg 4 133 _ sub' cert_14
  · exact good_sound (a := 22570) (b := 34773) sub' (by decide)
  · exact good_sound (a := 22570) (b := 34773) sub' (by decide)
  · exact good_sound (a := 30762) (b := 34773) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 55338) (b := 2005) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 138 (extend g_0 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 139 (extend g_0 10 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32890) (b := 1925) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 123) (b := 1028) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32858) (b := 18341) sub' (by decide)
  · exact sound deg 2 138 _ sub' cert_15
  · exact good_sound (a := 123) (b := 1924) sub' (by decide)
  · exact good_sound (a := 123) (b := 1796) sub' (by decide)
  · exact good_sound (a := 123) (b := 1540) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32858) (b := 32677) sub' (by decide)
  · exact good_sound (a := 32858) (b := 30629) sub' (by decide)
  · exact good_sound (a := 32858) (b := 26533) sub' (by decide)
  · exact good_sound (a := 32890) (b := 18309) sub' (by decide)
  · exact sound deg 2 139 _ sub' cert_16

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30263

theorem PEqualNP.Outside.L_lib_30263 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [6, 14], [0, 15], [1, 8], [2, 9], [1, 2], [3, 4], [4, 12], [5, 13], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30263.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
