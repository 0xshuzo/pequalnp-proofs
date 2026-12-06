import Mathlib

namespace PEqualNP.Outside.L_lib_29140

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 13 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 15).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 15) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 15) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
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
  a.testBit 1 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(7, [363, 0, 761, 176, 316, 178, 266, 0, 0, 1, 521, 532, 372, 363, 373]), (9, [529, 0, 0, 582, 317, 582, 235, 675, 582, 0, 582, 530, 531, 582, 237]), (0, [0, 0, 764, 206, 523, 212, 214, 0, 765, 766, 524, 525, 526, 527, 528]), (7, [174, 0, 761, 176, 177, 178, 179, 0, 0, 4, 521, 188, 189, 174, 190]), (8, [180, 762, 0, 762, 763, 762, 182, 180, 0, 0, 762, 184, 185, 180, 186]), (0, [0, 0, 757, 163, 223, 165, 6, 0, 759, 760, 520, 226, 227, 228, 229]), (5, [0, 166, 166, 166, 166, 0, 0, 214, 224, 756, 616, 244, 758, 616, 286]), (5, [0, 157, 157, 753, 157, 0, 0, 9, 8, 756, 753, 357, 519, 753, 500]), (7, [510, 0, 755, 512, 513, 230, 266, 0, 0, 235, 514, 515, 516, 510, 517]), (0, [0, 0, 754, 501, 502, 211, 214, 0, 503, 504, 505, 506, 507, 508, 509]), (4, [702, 748, 703, 748, 0, 0, 749, 705, 706, 707, 750, 751, 0, 750, 752]), (6, [0, 204, 545, 204, 204, 204, 0, 13, 12, 207, 204, 545, 208, 0, 209]), (7, [363, 0, 175, 537, 316, 178, 746, 0, 0, 747, 521, 532, 372, 363, 373]), (0, [0, 0, 162, 744, 223, 165, 745, 0, 167, 168, 520, 226, 227, 228, 229]), (7, [363, 0, 175, 736, 316, 178, 266, 0, 0, 15, 737, 532, 372, 363, 373]), (9, [529, 0, 0, 740, 317, 740, 235, 741, 740, 0, 740, 742, 531, 740, 743]), (0, [0, 0, 522, 738, 523, 212, 214, 0, 215, 216, 739, 525, 526, 527, 528]), (7, [174, 0, 175, 736, 177, 178, 179, 0, 0, 65, 737, 188, 189, 174, 190]), (0, [0, 0, 162, 732, 223, 165, 19, 0, 167, 168, 735, 226, 227, 228, 229]), (5, [0, 166, 166, 166, 166, 0, 0, 214, 224, 518, 733, 677, 427, 733, 734]), (5, [0, 157, 157, 727, 157, 0, 0, 22, 21, 518, 727, 730, 519, 727, 731]), (7, [510, 0, 511, 729, 513, 230, 266, 0, 0, 235, 514, 515, 516, 510, 517]), (0, [0, 0, 203, 728, 502, 211, 214, 0, 503, 504, 505, 506, 507, 508, 509]), (3, [588, 589, 589, 0, 0, 0, 686, 591, 592, 593, 725, 595, 726, 594, 598]), (10, [713, 714, 0, 0, 715, 716, 717, 718, 719, 720, 0, 721, 722, 723, 724]), (2, [665, 666, 0, 0, 709, 710, 669, 670, 671, 672, 673, 0, 711, 673, 712]), (4, [702, 145, 703, 145, 0, 0, 704, 705, 706, 707, 570, 703, 0, 570, 708]), (9, [478, 0, 0, 479, 697, 481, 698, 694, 699, 0, 699, 700, 701, 699, 488]), (9, [478, 0, 0, 479, 692, 481, 693, 694, 694, 0, 694, 695, 696, 694, 483]), (3, [684, 685, 685, 0, 0, 0, 686, 687, 688, 689, 594, 690, 691, 594, 475]), (2, [665, 461, 0, 0, 677, 668, 678, 679, 680, 681, 467, 0, 682, 244, 683]), (5, [0, 158, 158, 158, 158, 0, 0, 675, 582, 676, 616, 447, 448, 616, 286])],
    [(2, [665, 666, 0, 0, 667, 668, 669, 670, 671, 672, 673, 0, 674, 673, 443]), (12, [659, 660, 660, 562, 562, 0, 0, 661, 662, 663, 562, 660, 0, 562, 664]), (5, [0, 421, 654, 421, 421, 0, 0, 655, 656, 657, 616, 658, 427, 619, 289]), (9, [232, 0, 0, 580, 652, 644, 235, 645, 644, 0, 582, 653, 239, 644, 351]), (6, [0, 382, 230, 382, 382, 382, 0, 37, 178, 391, 382, 231, 398, 0, 648]), (0, [0, 0, 383, 347, 404, 165, 224, 0, 413, 414, 348, 415, 227, 228, 229]), (0, [0, 0, 647, 341, 210, 39, 214, 0, 649, 650, 344, 651, 219, 220, 221]), (6, [0, 382, 211, 382, 382, 382, 0, 165, 212, 391, 382, 213, 211, 0, 648]), (9, [232, 0, 0, 580, 643, 644, 235, 645, 644, 0, 582, 353, 646, 644, 351]), (2, [636, 637, 0, 0, 193, 323, 638, 639, 640, 641, 642, 0, 329, 330, 331]), (5, [0, 610, 621, 610, 622, 0, 0, 623, 624, 625, 616, 626, 43, 619, 620]), (4, [627, 628, 628, 628, 0, 0, 629, 630, 631, 632, 633, 634, 0, 304, 635]), (5, [0, 610, 611, 610, 612, 0, 0, 613, 614, 615, 616, 617, 618, 619, 620]), (10, [599, 600, 0, 0, 601, 602, 603, 604, 605, 606, 0, 607, 608, 609, 609]), (3, [588, 589, 589, 0, 0, 0, 590, 591, 592, 593, 594, 595, 596, 597, 598]), (2, [573, 574, 0, 0, 583, 584, 576, 577, 578, 585, 579, 0, 586, 244, 587]), (9, [232, 0, 0, 580, 234, 580, 235, 581, 580, 0, 582, 238, 239, 580, 233]), (2, [573, 574, 0, 0, 193, 575, 576, 577, 578, 198, 579, 0, 200, 201, 202]), (4, [564, 145, 565, 145, 0, 0, 566, 567, 568, 569, 570, 565, 0, 571, 572]), (12, [556, 557, 557, 558, 558, 0, 0, 559, 560, 561, 562, 557, 0, 558, 563]), (2, [435, 436, 0, 0, 462, 438, 463, 464, 465, 466, 53, 0, 468, 244, 245]), (9, [549, 0, 0, 550, 551, 552, 357, 549, 549, 0, 249, 553, 554, 549, 555]), (7, [261, 0, 262, 263, 264, 265, 266, 0, 0, 55, 270, 271, 272, 261, 273]), (9, [232, 0, 0, 237, 267, 237, 235, 445, 237, 0, 237, 268, 269, 237, 237]), (2, [435, 436, 0, 0, 193, 498, 533, 534, 535, 536, 57, 0, 200, 201, 202]), (9, [541, 0, 0, 542, 543, 338, 544, 541, 541, 0, 545, 546, 547, 541, 548]), (2, [435, 436, 0, 0, 462, 498, 533, 534, 535, 536, 59, 0, 468, 244, 245]), (7, [363, 0, 175, 537, 316, 178, 365, 0, 0, 60, 521, 532, 372, 363, 373]), (8, [366, 181, 0, 181, 181, 181, 181, 366, 0, 0, 181, 538, 539, 366, 540]), (7, [363, 0, 175, 176, 316, 178, 266, 0, 0, 62, 521, 532, 372, 363, 373]), (9, [529, 0, 0, 237, 317, 237, 235, 445, 237, 0, 237, 530, 531, 237, 237]), (0, [0, 0, 522, 206, 523, 212, 214, 0, 215, 216, 524, 525, 526, 527, 528])],
    [(7, [174, 0, 175, 176, 177, 178, 179, 0, 0, 65, 521, 188, 189, 174, 190]), (8, [180, 181, 0, 181, 181, 181, 182, 180, 0, 0, 181, 184, 185, 180, 186]), (0, [0, 0, 162, 163, 223, 165, 67, 0, 167, 168, 520, 226, 227, 228, 229]), (5, [0, 166, 166, 166, 166, 0, 0, 214, 224, 518, 286, 362, 427, 286, 286]), (5, [0, 157, 157, 500, 157, 0, 0, 70, 69, 518, 500, 357, 519, 500, 500]), (7, [510, 0, 511, 512, 513, 230, 266, 0, 0, 235, 514, 515, 516, 510, 517]), (0, [0, 0, 203, 501, 502, 211, 214, 0, 503, 504, 505, 506, 507, 508, 509]), (2, [435, 436, 0, 0, 497, 498, 439, 440, 441, 442, 443, 0, 499, 443, 443]), (4, [491, 145, 492, 145, 0, 0, 493, 494, 495, 496, 151, 492, 0, 151, 151]), (9, [478, 0, 0, 479, 486, 481, 487, 483, 488, 0, 488, 489, 490, 488, 488]), (9, [478, 0, 0, 479, 480, 481, 482, 483, 483, 0, 483, 484, 485, 483, 483]), (3, [469, 470, 470, 0, 0, 0, 471, 472, 473, 474, 475, 476, 477, 475, 475]), (2, [435, 461, 0, 0, 462, 438, 463, 464, 465, 466, 467, 0, 468, 244, 245]), (7, [261, 0, 455, 456, 264, 457, 266, 0, 0, 458, 459, 460, 272, 261, 273]), (0, [0, 0, 449, 450, 254, 451, 214, 0, 452, 453, 217, 454, 260, 220, 221]), (5, [0, 158, 158, 158, 158, 0, 0, 445, 237, 446, 286, 447, 448, 286, 286]), (2, [435, 436, 0, 0, 437, 438, 439, 440, 441, 442, 443, 0, 444, 443, 443]), (12, [430, 431, 431, 143, 143, 0, 0, 432, 433, 434, 143, 431, 0, 143, 143]), (5, [0, 428, 422, 428, 428, 0, 0, 423, 424, 425, 286, 426, 429, 289, 289]), (5, [0, 421, 422, 421, 421, 0, 0, 423, 424, 425, 286, 426, 427, 289, 289]), (7, [363, 0, 388, 364, 416, 178, 365, 0, 0, 85, 371, 420, 372, 363, 373]), (8, [366, 417, 0, 417, 417, 417, 417, 366, 0, 0, 417, 369, 418, 366, 419]), (0, [0, 0, 383, 361, 404, 165, 362, 0, 413, 414, 225, 415, 227, 228, 229]), (9, [355, 0, 0, 356, 411, 156, 357, 355, 355, 0, 358, 412, 359, 355, 360]), (9, [232, 0, 0, 233, 409, 351, 235, 352, 351, 0, 237, 410, 269, 351, 351]), (6, [0, 396, 230, 396, 230, 396, 0, 90, 178, 397, 396, 231, 398, 0, 399]), (0, [0, 0, 403, 347, 404, 165, 224, 0, 405, 406, 348, 407, 408, 228, 229]), (0, [0, 0, 394, 341, 395, 92, 214, 0, 400, 401, 344, 402, 260, 220, 221]), (6, [0, 396, 211, 396, 211, 396, 0, 165, 212, 397, 396, 213, 398, 0, 399]), (6, [0, 156, 156, 156, 156, 382, 0, 95, 94, 391, 392, 338, 156, 0, 393]), (7, [174, 0, 388, 315, 389, 178, 179, 0, 0, 318, 335, 390, 189, 174, 190]), (0, [0, 0, 383, 310, 384, 165, 166, 0, 385, 386, 333, 387, 171, 172, 173])],
    [(5, [0, 374, 375, 374, 374, 0, 0, 376, 377, 378, 379, 380, 298, 381, 381]), (7, [363, 0, 314, 364, 316, 178, 365, 0, 0, 98, 371, 320, 372, 363, 373]), (8, [366, 367, 0, 367, 368, 367, 367, 366, 0, 0, 367, 369, 368, 366, 370]), (0, [0, 0, 309, 361, 223, 165, 362, 0, 311, 312, 225, 313, 227, 228, 229]), (9, [355, 0, 0, 356, 307, 156, 357, 355, 355, 0, 358, 308, 359, 355, 360]), (9, [232, 0, 0, 233, 350, 351, 235, 352, 351, 0, 237, 353, 354, 351, 351]), (6, [0, 332, 230, 332, 230, 332, 0, 103, 178, 337, 332, 231, 230, 0, 339]), (0, [0, 0, 346, 347, 223, 165, 224, 0, 311, 312, 348, 349, 227, 228, 229]), (0, [0, 0, 340, 341, 210, 105, 214, 0, 342, 343, 344, 345, 219, 220, 221]), (6, [0, 332, 211, 332, 211, 332, 0, 165, 212, 337, 332, 213, 211, 0, 339]), (6, [0, 332, 156, 332, 156, 332, 0, 108, 107, 337, 332, 338, 156, 0, 339]), (7, [174, 0, 314, 315, 177, 178, 179, 0, 0, 318, 335, 336, 189, 174, 190]), (0, [0, 0, 309, 310, 164, 165, 166, 0, 311, 312, 333, 334, 171, 172, 173]), (2, [321, 322, 0, 0, 193, 323, 324, 325, 326, 327, 328, 0, 329, 330, 331]), (7, [174, 0, 314, 315, 316, 178, 179, 0, 0, 111, 187, 320, 189, 174, 190]), (9, [153, 0, 0, 306, 317, 318, 157, 153, 153, 0, 158, 319, 160, 153, 161]), (0, [0, 0, 309, 310, 223, 165, 166, 0, 311, 312, 169, 313, 171, 172, 173]), (9, [153, 0, 0, 306, 307, 156, 157, 153, 153, 0, 158, 308, 160, 153, 161]), (5, [0, 280, 290, 280, 291, 0, 0, 292, 293, 294, 286, 295, 115, 289, 289]), (4, [296, 297, 297, 297, 0, 0, 298, 299, 300, 301, 302, 303, 0, 304, 305]), (5, [0, 280, 281, 280, 282, 0, 0, 283, 284, 285, 286, 287, 288, 289, 289]), (2, [191, 192, 0, 0, 240, 274, 275, 276, 277, 278, 279, 0, 243, 244, 245]), (7, [261, 0, 262, 263, 264, 265, 266, 0, 0, 119, 270, 271, 272, 261, 273]), (9, [232, 0, 0, 233, 267, 233, 235, 236, 233, 0, 237, 268, 269, 233, 233]), (0, [0, 0, 252, 253, 254, 255, 214, 0, 256, 257, 258, 259, 260, 220, 221]), (9, [153, 0, 0, 246, 247, 248, 157, 153, 153, 0, 249, 250, 251, 153, 161]), (2, [191, 192, 0, 0, 240, 241, 195, 196, 197, 242, 199, 0, 243, 244, 245]), (9, [232, 0, 0, 233, 234, 233, 235, 236, 233, 0, 237, 238, 239, 233, 233]), (6, [0, 204, 230, 204, 204, 204, 0, 126, 178, 207, 204, 231, 208, 0, 209]), (6, [0, 204, 222, 204, 204, 204, 0, 126, 176, 207, 204, 222, 208, 0, 209]), (0, [0, 0, 162, 163, 223, 165, 224, 0, 167, 168, 225, 226, 227, 228, 229]), (0, [0, 0, 203, 129, 210, 128, 214, 0, 215, 216, 217, 218, 219, 220, 221])],
    [(6, [0, 204, 211, 204, 204, 204, 0, 165, 212, 207, 204, 213, 208, 0, 209]), (6, [0, 204, 205, 204, 204, 204, 0, 163, 206, 207, 204, 205, 208, 0, 209]), (2, [191, 192, 0, 0, 193, 194, 195, 196, 197, 198, 199, 0, 200, 201, 202]), (7, [174, 0, 175, 176, 177, 178, 179, 0, 0, 132, 187, 188, 189, 174, 190]), (8, [180, 181, 0, 181, 181, 181, 182, 180, 0, 0, 183, 184, 185, 180, 186]), (0, [0, 0, 162, 163, 164, 165, 166, 0, 167, 168, 169, 170, 171, 172, 173]), (9, [153, 0, 0, 154, 155, 156, 157, 153, 153, 0, 158, 159, 160, 153, 161]), (4, [144, 145, 146, 145, 0, 0, 147, 148, 149, 150, 151, 146, 0, 152, 152]), (12, [137, 138, 138, 139, 139, 0, 0, 140, 141, 142, 143, 138, 0, 139, 139])]]

def leaves : List (List (Nat × Nat)) := [
  [(6167, 24680), (6166, 24680), (2119, 28696), (6294, 24680), (6422, 24680), (6678, 24680), (2119, 29720), (2071, 24680), (1050, 14757), (2070, 24680), (6183, 24664), (2198, 24680), (2326, 24680), (2582, 24680), (6183, 25624), (6183, 24600), (62, 9089), (6230, 9129), (46, 13201), (4190, 9121), (62, 9153), (62, 10113), (62, 11137), (62, 13185), (62, 25473), (1274, 10245), (6358, 8233), (46, 12305), (4318, 8225), (62, 8257), (1274, 10501), (1274, 10757)],
  [(62, 9217), (62, 10241), (62, 12289), (62, 8193), (62, 24577), (62, 8321), (1914, 10373), (6486, 8361), (46, 12433), (4446, 8353), (62, 8385), (62, 8577), (1402, 10885), (62, 8641), (62, 9601), (62, 10625), (62, 12673), (62, 24961), (62, 9345), (62, 10369), (62, 12417), (62, 24705), (7, 24696), (6, 24696), (3178, 12693), (38, 28696), (71, 28696), (134, 28696), (262, 28696), (3194, 9093), (1030, 28696), (3194, 12677)],
  [(3194, 8581), (3194, 24965), (1210, 10245), (1146, 10629), (6230, 8233), (6486, 8233), (1658, 10629), (5242, 10629), (17530, 10629), (174, 12305), (4190, 8225), (4446, 8225), (6238, 8225), (190, 8257), (1210, 10501), (1210, 10757), (190, 9217), (190, 10241), (190, 12289), (190, 8193), (190, 24577), (6230, 8361), (238, 12305), (318, 8257), (254, 9217), (254, 10241), (254, 12289), (254, 8193), (254, 24577), (4190, 8353), (6238, 8353), (318, 8833)],
  [(6231, 25384), (302, 12945), (318, 8897), (6231, 25512), (6231, 26408), (318, 10881), (318, 12929), (4183, 26664), (39, 28696), (518, 28696), (4167, 26664), (3130, 8581), (3130, 24965), (18438, 13273), (46, 13265), (18438, 9121), (18438, 14297), (62, 27521), (62, 13249), (1210, 26629), (18438, 12377), (174, 12369), (18438, 8225), (1210, 26885), (1210, 27141), (18438, 13401), (190, 26625), (190, 12353), (318, 8321), (1850, 26757), (18438, 12505), (302, 12497)],
  [(18438, 8353), (318, 8385), (302, 13009), (318, 27265), (318, 12993), (18438, 13529), (318, 26753), (318, 12481), (318, 24705), (39, 28760), (71, 26664), (134, 28760), (262, 28760), (518, 28760), (1030, 28760), (1066, 14805), (1099, 26676), (79, 24624), (1099, 27060), (1099, 26932), (1099, 27188), (6231, 25640), (79, 26672), (79, 28704), (4191, 24608), (5195, 26676), (4175, 24624), (5195, 27060), (5195, 26932), (5195, 27188), (4175, 26672), (31, 24672)],
  [(30, 24672), (95, 28704), (158, 24672), (286, 24672), (542, 24672), (1054, 24672), (2078, 24672), (5162, 10645), (5162, 27029), (2102, 9097), (110, 13201), (110, 15249), (1258, 14357), (2102, 8201), (1258, 14613), (1258, 14869), (238, 14353), (1898, 14485), (2102, 8329), (366, 12433), (366, 12945), (4446, 8865), (366, 14993), (366, 14481), (7, 24624), (6, 24624), (7258, 8613), (71, 24624), (134, 24672), (262, 24672), (518, 24672), (1030, 24672)],
  [(1082, 12677), (1082, 8581), (1082, 24965), (1130, 14741), (2102, 9225), (62, 10305), (2102, 9353), (62, 10433), (1642, 14741), (6238, 9121), (17514, 14741), (1210, 10309), (2230, 8201), (1210, 10565), (1210, 10821), (2230, 9225), (190, 10305), (1850, 10309), (2294, 8201), (2294, 9225), (318, 10305), (2119, 25392), (4191, 25376), (4191, 25504), (318, 10945), (2119, 29472), (126, 9089), (102, 9097), (2110, 9153), (126, 10113), (126, 13185), (126, 25473)],
  [(230, 8201), (2110, 8257), (382, 8321), (358, 8329), (2110, 8385), (2110, 8577), (1386, 14997), (5466, 8869), (7514, 8869), (17770, 14997), (382, 9345), (382, 12417), (382, 24705), (1082, 14789), (1115, 30756), (1115, 31140), (1115, 31012), (1115, 31268), (2135, 25640), (95, 30752), (95, 24608), (1146, 14725), (1274, 14341), (46, 8209), (4318, 8993), (4318, 8737), (62, 14337), (1914, 14469), (46, 8337), (62, 14465), (1658, 14725), (5214, 9121)],
  [(20574, 9121), (1210, 14405), (174, 8209), (1130, 10645), (1642, 10645), (5226, 10645), (17514, 10645), (1210, 14661), (1210, 14917), (190, 14401), (1850, 14405), (238, 8209), (1258, 10517), (1258, 10773), (318, 14401), (318, 12353), (6215, 25392), (318, 15041), (110, 9105), (126, 15233), (1274, 14597), (1274, 14853), (254, 14337), (366, 8337), (1402, 14981), (5482, 10901), (17786, 14981), (382, 14465), (1082, 10629), (5211, 26660), (5211, 27044), (5211, 26916)],
  [(5211, 27172), (4191, 26656), (5178, 10629), (1082, 27013), (5178, 27013), (6167, 25704), (6166, 25704), (6294, 25704), (6422, 25704), (6678, 25704), (7, 25720), (6, 25720), (2091, 29780), (39, 29784), (2107, 25668), (2107, 25988), (2107, 25860), (2107, 26116), (2107, 25604), (2107, 29764), (6231, 26536), (6231, 26152), (2110, 10113), (4158, 10113), (1194, 14421), (3078, 12377), (3078, 8225), (190, 12033), (190, 11777), (190, 11265), (1834, 14549), (3078, 12505)],
  [(3078, 8353), (318, 11905), (318, 9345), (318, 11393), (6, 11193), (4183, 27688), (71, 27688), (134, 29784), (262, 29784), (518, 29784), (1030, 15313), (4167, 27688), (15, 25696), (14, 25696), (2103, 25672), (142, 25696), (270, 25696), (526, 25696), (2103, 25608), (2062, 25696), (2103, 29768), (3078, 9089), (3078, 9145), (47, 30672), (3078, 9121), (63, 26560), (63, 26496), (63, 28544), (63, 30656), (47, 30544), (63, 26432), (63, 26368)],
  [(63, 28416), (63, 30528), (2071, 25704), (2070, 25704), (6183, 25688), (2198, 25704), (2326, 25704), (2582, 25704), (2091, 29716), (39, 29720), (2107, 29700), (6230, 25640), (2166, 8201), (110, 12305), (190, 9025), (190, 8769), (126, 9217), (126, 10241), (126, 12289), (126, 8193), (126, 24577), (126, 8321), (1850, 10373), (2166, 8329), (110, 12433), (126, 9345), (126, 10369), (126, 12417), (126, 24705), (1594, 10629), (4158, 9153), (6358, 9257)],
  [(6486, 9385), (1914, 10245), (366, 12305), (6486, 9257), (382, 10241), (382, 12289), (382, 8193), (382, 24577), (382, 8833), (382, 10881), (382, 12929), (382, 10369), (71, 29720), (134, 29720), (262, 29720), (518, 29720), (1030, 12441), (1030, 10625), (5498, 10885), (17786, 10885), (2174, 9089), (1030, 13209), (2158, 13201), (1030, 9153), (6230, 10153), (1030, 11137), (2174, 13185), (2174, 25473), (2110, 9089), (1030, 13273), (2094, 13265), (1030, 9121)],
  [(1030, 27521), (2110, 13249), (2110, 25473), (6167, 8296), (6166, 8296), (2119, 12312), (6294, 8296), (6422, 8296), (6678, 8296), (2119, 13336), (22550, 8296), (2071, 8296), (2070, 8296), (6183, 8280), (2198, 8296), (2326, 8296), (2582, 8296), (6183, 9240), (6183, 8216), (18454, 8296), (7, 8312), (6, 8312), (38, 12312), (71, 12312), (134, 12312), (262, 12312), (1030, 12312), (6231, 9000), (6231, 9128), (6231, 10024), (4183, 10280), (39, 12312)],
  [(518, 12312), (4167, 10280), (16390, 12312), (15, 24672), (14, 24672), (2103, 8264), (142, 24672), (270, 24672), (526, 24672), (2103, 9224), (2062, 24672), (2103, 12296), (2103, 8200), (17418, 10629), (1027, 12312), (1026, 12312), (47, 29712), (1059, 12312), (63, 25664), (1154, 12312), (1794, 12312), (1538, 12312), (63, 27648), (63, 29696), (63, 25600), (1066, 14741), (1099, 10292), (79, 8240), (1099, 10676), (1099, 10548), (1099, 10804), (6231, 9256)],
  [(79, 10288), (79, 12320), (4191, 8224), (17450, 14741), (5195, 10292), (4175, 8240), (5195, 10676), (5195, 10548), (5195, 10804), (4175, 10288), (31, 8288), (30, 8288), (95, 12320), (158, 8288), (286, 8288), (542, 8288), (1054, 8288), (2078, 8288), (16414, 12320), (7, 8240), (6, 8240), (71, 8240), (134, 8288), (262, 8288), (518, 8288), (1030, 8288), (2119, 9008), (4191, 8992), (4191, 9120), (2119, 13088), (1210, 14341), (17530, 14725)],
  [(1210, 14597), (1210, 14853), (190, 14337), (6215, 9008), (318, 14977), (5211, 10276), (5211, 10660), (5211, 10532), (5211, 10788), (4191, 10272), (6167, 9320), (6166, 9320), (6294, 9320), (6422, 9320), (6678, 9320), (22550, 9320), (7, 9336), (6, 9336), (2091, 13396), (39, 13400), (2107, 9284), (2107, 9604), (2107, 9476), (2107, 9732), (2107, 9220), (2107, 13380), (6231, 10152), (6231, 9768), (4183, 11304), (71, 11304), (134, 13400), (262, 13400)],
  [(518, 13400), (4167, 11304), (16390, 13400), (15, 9312), (14, 9312), (2103, 9288), (142, 9312), (270, 9312), (526, 9312), (2062, 9312), (2103, 13384), (47, 14288), (63, 10176), (63, 10112), (63, 12160), (63, 14272), (47, 14160), (63, 10048), (63, 9984), (63, 12032), (63, 14144), (2071, 9320), (2070, 9320), (6183, 9304), (2198, 9320), (2326, 9320), (2582, 9320), (18454, 9320), (2091, 13332), (39, 13336), (2107, 13316), (16390, 13336)],
  [(1027, 28696), (1026, 28696), (47, 13328), (1059, 28696), (63, 9280), (1154, 28696), (1794, 28696), (1538, 28696), (63, 11264), (63, 13312), (63, 9216), (17410, 8637), (1038, 24672), (2103, 13320), (4182, 9256), (118, 8201), (118, 8329), (4182, 11304), (4182, 25640), (4310, 8233), (4183, 9256), (4183, 25640), (4310, 9257), (4438, 8361), (4438, 9385), (4438, 8233), (4438, 9257), (4183, 10024), (4183, 10152), (4183, 12072), (4183, 26408), (1030, 12313)],
  [(1030, 8257), (1030, 8385), (6486, 9897), (1050, 10629), (4135, 9304), (4135, 9240), (4135, 11288), (4135, 25624), (6230, 9256), (1210, 8197), (1850, 8325), (1594, 8581), (1274, 8197), (5178, 8581), (1274, 8453), (1274, 8709), (1914, 8325), (1402, 8837), (46, 12689), (1914, 8197), (1210, 8453), (1210, 8709)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 137 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 137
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

private def g_s1 : Graph := extend g_0 13 1

private def g_s2 : Graph := extend g_s1 14 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 136 (extend g_s2 11 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 135 (extend g_s2 11 12) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 11 13

private def g_s4 : Graph := extend g_s3 12 13

private def g_s5 : Graph := extend g_s4 5 2

private def g_s6 : Graph := extend g_s5 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 134 (extend g_s6 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 133 (extend g_s6 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 131 (extend g_s6 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 130 (extend g_s6 6 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact sound deg 2 134 _ sub' cert_2
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 133 _ sub' cert_3
  · exact sound deg 3 131 _ sub' cert_4
  · exact good_sound (a := 1658) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact sound deg 2 130 _ sub' cert_5
  · exact good_sound (a := 5242) (b := 10629) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17530) (b := 10629) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1026) (b := 10629) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5203) (b := 24620) sub' (by decide)
  · exact good_sound (a := 1059) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1091) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1154) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1794) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1538) (b := 10629) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7251) (b := 24620) sub' (by decide)
  · exact good_sound (a := 5187) (b := 24620) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 17410) (b := 10629) sub' (by decide)

private def g_s7 : Graph := extend g_s4 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 127 (extend g_s7 10 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1026) (b := 28696) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5203) (b := 25004) sub' (by decide)
  · exact good_sound (a := 1059) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1091) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1154) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1794) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1538) (b := 28696) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7251) (b := 25004) sub' (by decide)
  · exact good_sound (a := 5187) (b := 25004) sub' (by decide)
  · exact sound deg 3 127 _ sub' cert_6
  · exact good_sound (a := 17410) (b := 8637) sub' (by decide)

private def g_s8 : Graph := extend g_s4 5 8

private def g_s9 : Graph := extend g_s8 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 125 (extend g_s9 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 124 (extend g_s9 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 123 (extend g_s9 7 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1850) (b := 10373) sub' (by decide)
  · exact sound deg 3 125 _ sub' cert_7
  · exact good_sound (a := 302) (b := 12433) sub' (by decide)
  · exact sound deg 3 124 _ sub' cert_8
  · exact good_sound (a := 318) (b := 8385) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 123 _ sub' cert_9
  · exact good_sound (a := 318) (b := 9345) sub' (by decide)
  · exact good_sound (a := 318) (b := 10369) sub' (by decide)
  · exact good_sound (a := 318) (b := 12417) sub' (by decide)
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact good_sound (a := 318) (b := 24705) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1026) (b := 28696) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5203) (b := 24876) sub' (by decide)
  · exact good_sound (a := 1059) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1091) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1154) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1794) (b := 28696) sub' (by decide)
  · exact good_sound (a := 1538) (b := 28696) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7251) (b := 24876) sub' (by decide)
  · exact good_sound (a := 5187) (b := 24876) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 17410) (b := 8637) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 122 (extend g_s4 5 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact node_8 deg sub'
  · exact good_sound (a := 1594) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact sound deg 2 122 _ sub' cert_10
  · exact good_sound (a := 5178) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6231) (b := 24616) sub' (by decide)
  · exact good_sound (a := 6231) (b := 24616) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6167) (b := 24680) sub' (by decide)
  · exact good_sound (a := 6166) (b := 24680) sub' (by decide)
  · exact good_sound (a := 6166) (b := 24680) sub' (by decide)
  · exact good_sound (a := 5146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6166) (b := 24680) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6294) (b := 24680) sub' (by decide)
  · exact good_sound (a := 6422) (b := 24680) sub' (by decide)
  · exact good_sound (a := 6678) (b := 24680) sub' (by decide)
  · exact good_sound (a := 7190) (b := 24680) sub' (by decide)
  · exact good_sound (a := 6166) (b := 24680) sub' (by decide)
  · exact absurd rfl hne
  · exact node_4 deg sub'
  · exact good_sound (a := 21530) (b := 10629) sub' (by decide)

private def g_s10 : Graph := extend g_s2 11 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 121 (extend g_s10 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 120 (extend g_s10 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 118 (extend g_s10 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 117 (extend g_s10 5 11) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 27013) sub' (by decide)
  · exact sound deg 2 121 _ sub' cert_11
  · exact good_sound (a := 1082) (b := 27013) sub' (by decide)
  · exact good_sound (a := 1082) (b := 27013) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 120 _ sub' cert_12
  · exact sound deg 3 118 _ sub' cert_13
  · exact good_sound (a := 1594) (b := 27013) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact sound deg 2 117 _ sub' cert_14
  · exact good_sound (a := 5178) (b := 27013) sub' (by decide)
  · exact good_sound (a := 6231) (b := 24616) sub' (by decide)
  · exact good_sound (a := 6231) (b := 24616) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2055) (b := 28760) sub' (by decide)
  · exact good_sound (a := 2054) (b := 28760) sub' (by decide)
  · exact good_sound (a := 2054) (b := 28760) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2087) (b := 28760) sub' (by decide)
  · exact sound deg 2 136 _ sub' cert_0
  · exact good_sound (a := 2182) (b := 28760) sub' (by decide)
  · exact good_sound (a := 2310) (b := 28760) sub' (by decide)
  · exact good_sound (a := 2566) (b := 28760) sub' (by decide)
  · exact good_sound (a := 3078) (b := 28760) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 135 _ sub' cert_1
  · exact node_3 deg sub'
  · exact node_10 deg sub'

private def g_s11 : Graph := extend g_s1 14 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 116 (extend g_s11 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 114 (extend g_s11 3 12) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 3 13

private def g_s13 : Graph := extend g_s12 11 5

private def g_s14 : Graph := extend g_s13 12 13

private def g_s15 : Graph := extend g_s14 5 4

private def g_s16 : Graph := extend g_s15 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 113 (extend g_s16 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 112 (extend g_s16 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 110 (extend g_s16 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 109 (extend g_s16 6 11) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact sound deg 2 113 _ sub' cert_17
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact good_sound (a := 5210) (b := 10661) sub' (by decide)
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 112 _ sub' cert_18
  · exact sound deg 3 110 _ sub' cert_19
  · exact good_sound (a := 1642) (b := 14741) sub' (by decide)
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact sound deg 2 109 _ sub' cert_20
  · exact good_sound (a := 5210) (b := 10661) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17514) (b := 14741) sub' (by decide)

private theorem node_15 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 24672) sub' (by decide)
  · exact good_sound (a := 1026) (b := 14741) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1074) (b := 8589) sub' (by decide)
  · exact good_sound (a := 1074) (b := 8589) sub' (by decide)
  · exact good_sound (a := 1091) (b := 24624) sub' (by decide)
  · exact good_sound (a := 1154) (b := 24672) sub' (by decide)
  · exact good_sound (a := 1794) (b := 24672) sub' (by decide)
  · exact good_sound (a := 1538) (b := 14741) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3122) (b := 8589) sub' (by decide)
  · exact good_sound (a := 5187) (b := 24624) sub' (by decide)
  · exact node_16 deg sub'
  · exact good_sound (a := 17410) (b := 14741) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 115 (extend g_s14 5 12) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1066) (b := 14741) sub' (by decide)
  · exact good_sound (a := 5211) (b := 26660) sub' (by decide)
  · exact good_sound (a := 1066) (b := 14741) sub' (by decide)
  · exact node_15 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5211) (b := 27044) sub' (by decide)
  · exact good_sound (a := 5211) (b := 26916) sub' (by decide)
  · exact good_sound (a := 5211) (b := 27172) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact good_sound (a := 4191) (b := 26656) sub' (by decide)
  · exact sound deg 2 115 _ sub' cert_21
  · exact good_sound (a := 4191) (b := 24608) sub' (by decide)
  · exact good_sound (a := 4191) (b := 24608) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4127) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4254) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4382) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4638) (b := 24672) sub' (by decide)
  · exact good_sound (a := 5150) (b := 24672) sub' (by decide)
  · exact good_sound (a := 6174) (b := 24672) sub' (by decide)
  · exact absurd rfl hne
  · exact node_14 deg sub'
  · exact good_sound (a := 21530) (b := 10661) sub' (by decide)

private def g_s17 : Graph := extend g_s12 11 6

private def g_s18 : Graph := extend g_s17 12 13

private def g_s19 : Graph := extend g_s18 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 106 (extend g_s19 9 5) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2102) (b := 9097) sub' (by decide)
  · exact good_sound (a := 46) (b := 13201) sub' (by decide)
  · exact sound deg 3 106 _ sub' cert_22
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2102) (b := 10121) sub' (by decide)
  · exact good_sound (a := 62) (b := 11201) sub' (by decide)
  · exact good_sound (a := 62) (b := 13185) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact good_sound (a := 62) (b := 25473) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 3 104 (extend g_s18 5 7) = true := by
  decide +kernel

private def g_s20 : Graph := extend g_s18 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 3 102 (extend g_s20 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 101 (extend g_s20 7 9) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1850) (b := 10437) sub' (by decide)
  · exact good_sound (a := 2358) (b := 8329) sub' (by decide)
  · exact good_sound (a := 302) (b := 12433) sub' (by decide)
  · exact sound deg 3 102 _ sub' cert_24
  · exact good_sound (a := 318) (b := 8385) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 101 _ sub' cert_25
  · exact good_sound (a := 2358) (b := 9353) sub' (by decide)
  · exact good_sound (a := 318) (b := 10433) sub' (by decide)
  · exact good_sound (a := 318) (b := 12417) sub' (by decide)
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact good_sound (a := 318) (b := 24705) sub' (by decide)

private def g_s21 : Graph := extend g_s18 5 11

private def g_s22 : Graph := extend g_s21 2 5

private def g_s23 : Graph := extend g_s22 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 100 (extend g_s23 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 99 (extend g_s23 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 3 97 (extend g_s23 6 8) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact sound deg 2 100 _ sub' cert_26
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact good_sound (a := 5210) (b := 8613) sub' (by decide)
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 99 _ sub' cert_27
  · exact sound deg 3 97 _ sub' cert_28
  · exact good_sound (a := 1642) (b := 14741) sub' (by decide)
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact good_sound (a := 7258) (b := 8613) sub' (by decide)
  · exact good_sound (a := 5210) (b := 8613) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17514) (b := 14741) sub' (by decide)

private theorem node_22 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 26672) sub' (by decide)
  · exact good_sound (a := 1026) (b := 26672) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5203) (b := 26664) sub' (by decide)
  · exact good_sound (a := 3122) (b := 8589) sub' (by decide)
  · exact good_sound (a := 1091) (b := 26672) sub' (by decide)
  · exact good_sound (a := 1154) (b := 26672) sub' (by decide)
  · exact good_sound (a := 1794) (b := 26672) sub' (by decide)
  · exact good_sound (a := 1538) (b := 26672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3122) (b := 8589) sub' (by decide)
  · exact good_sound (a := 5187) (b := 26672) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 17410) (b := 14741) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 24672) sub' (by decide)
  · exact good_sound (a := 6) (b := 24672) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4183) (b := 26664) sub' (by decide)
  · exact node_22 deg sub'
  · exact good_sound (a := 71) (b := 26672) sub' (by decide)
  · exact good_sound (a := 134) (b := 26672) sub' (by decide)
  · exact good_sound (a := 262) (b := 26672) sub' (by decide)
  · exact good_sound (a := 518) (b := 26672) sub' (by decide)
  · exact good_sound (a := 1030) (b := 26672) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4167) (b := 26672) sub' (by decide)
  · exact good_sound (a := 3130) (b := 8581) sub' (by decide)
  · exact good_sound (a := 3130) (b := 24965) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 10693) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 1082) (b := 10693) sub' (by decide)
  · exact good_sound (a := 1082) (b := 10693) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 104 _ sub' cert_23
  · exact node_20 deg sub'
  · exact good_sound (a := 1594) (b := 10693) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 2119) (b := 28704) sub' (by decide)
  · exact good_sound (a := 4191) (b := 24608) sub' (by decide)
  · exact good_sound (a := 4191) (b := 24608) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4127) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4254) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4382) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4638) (b := 24672) sub' (by decide)
  · exact good_sound (a := 5150) (b := 24672) sub' (by decide)
  · exact good_sound (a := 6174) (b := 24672) sub' (by decide)
  · exact absurd rfl hne
  · exact node_18 deg sub'
  · exact good_sound (a := 21530) (b := 10693) sub' (by decide)

private def g_s24 : Graph := extend g_s12 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 96 (extend g_s24 4 6) = true := by
  decide +kernel

private def g_s25 : Graph := extend g_s24 4 13

private def g_s26 : Graph := extend g_s25 5 2

private def g_s27 : Graph := extend g_s26 9 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 3 93 (extend g_s27 12 13) = true := by
  decide +kernel

private theorem node_27 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4127) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 9121) sub' (by decide)
  · exact good_sound (a := 4126) (b := 9121) sub' (by decide)
  · exact good_sound (a := 4126) (b := 9121) sub' (by decide)
  · exact good_sound (a := 4126) (b := 9121) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4254) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4382) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4638) (b := 24672) sub' (by decide)
  · exact good_sound (a := 5150) (b := 24672) sub' (by decide)
  · exact good_sound (a := 6174) (b := 24672) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 93 _ sub' cert_30
  · exact good_sound (a := 20510) (b := 9121) sub' (by decide)

private theorem node_26 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2102) (b := 9097) sub' (by decide)
  · exact good_sound (a := 46) (b := 9105) sub' (by decide)
  · exact node_27 deg sub'
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2102) (b := 10121) sub' (by decide)
  · exact good_sound (a := 62) (b := 15297) sub' (by decide)
  · exact good_sound (a := 62) (b := 13249) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact good_sound (a := 62) (b := 25473) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 91 (extend g_s25 5 7) = true := by
  decide +kernel

private def g_s28 : Graph := extend g_s25 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 3 89 (extend g_s28 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 88 (extend g_s28 7 9) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1850) (b := 14533) sub' (by decide)
  · exact good_sound (a := 2358) (b := 8329) sub' (by decide)
  · exact good_sound (a := 302) (b := 8337) sub' (by decide)
  · exact sound deg 3 89 _ sub' cert_32
  · exact good_sound (a := 318) (b := 8385) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 88 _ sub' cert_33
  · exact good_sound (a := 2358) (b := 9353) sub' (by decide)
  · exact good_sound (a := 318) (b := 14529) sub' (by decide)
  · exact good_sound (a := 318) (b := 12481) sub' (by decide)
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact good_sound (a := 318) (b := 24705) sub' (by decide)

private def g_s29 : Graph := extend g_s25 5 11

private def g_s30 : Graph := extend g_s29 2 5

private def g_s31 : Graph := extend g_s30 10 13

private def g_s32 : Graph := extend g_s31 12 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 87 (extend g_s32 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 2 86 (extend g_s32 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 3 84 (extend g_s32 6 8) = true := by
  decide +kernel

private theorem node_32 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1146) (b := 14725) sub' (by decide)
  · exact sound deg 2 87 _ sub' cert_34
  · exact good_sound (a := 1146) (b := 14725) sub' (by decide)
  · exact good_sound (a := 1146) (b := 14725) sub' (by decide)
  · exact good_sound (a := 1146) (b := 14725) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 86 _ sub' cert_35
  · exact sound deg 3 84 _ sub' cert_36
  · exact good_sound (a := 1658) (b := 14725) sub' (by decide)
  · exact good_sound (a := 1146) (b := 14725) sub' (by decide)
  · exact good_sound (a := 7258) (b := 8613) sub' (by decide)
  · exact good_sound (a := 5226) (b := 10645) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17530) (b := 14725) sub' (by decide)

private theorem node_31 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4127) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4126) (b := 24672) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4254) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4382) (b := 24672) sub' (by decide)
  · exact good_sound (a := 4638) (b := 24672) sub' (by decide)
  · exact good_sound (a := 5150) (b := 24672) sub' (by decide)
  · exact good_sound (a := 6174) (b := 24672) sub' (by decide)
  · exact absurd rfl hne
  · exact node_32 deg sub'
  · exact good_sound (a := 21530) (b := 8613) sub' (by decide)

private theorem node_30 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 30752) sub' (by decide)
  · exact good_sound (a := 1026) (b := 30752) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5203) (b := 26664) sub' (by decide)
  · exact good_sound (a := 3122) (b := 8589) sub' (by decide)
  · exact good_sound (a := 1091) (b := 30752) sub' (by decide)
  · exact good_sound (a := 1154) (b := 30752) sub' (by decide)
  · exact good_sound (a := 1794) (b := 30752) sub' (by decide)
  · exact good_sound (a := 1538) (b := 30752) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3122) (b := 8589) sub' (by decide)
  · exact good_sound (a := 5187) (b := 26672) sub' (by decide)
  · exact node_31 deg sub'
  · exact good_sound (a := 17410) (b := 10645) sub' (by decide)

private theorem node_29 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 24672) sub' (by decide)
  · exact good_sound (a := 6) (b := 24672) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4183) (b := 26664) sub' (by decide)
  · exact node_30 deg sub'
  · exact good_sound (a := 71) (b := 30752) sub' (by decide)
  · exact good_sound (a := 134) (b := 30752) sub' (by decide)
  · exact good_sound (a := 262) (b := 30752) sub' (by decide)
  · exact good_sound (a := 518) (b := 30752) sub' (by decide)
  · exact good_sound (a := 1030) (b := 30752) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4167) (b := 26672) sub' (by decide)
  · exact good_sound (a := 3130) (b := 8581) sub' (by decide)
  · exact good_sound (a := 3130) (b := 24965) sub' (by decide)

private theorem node_25 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 14789) sub' (by decide)
  · exact node_26 deg sub'
  · exact good_sound (a := 1082) (b := 14789) sub' (by decide)
  · exact good_sound (a := 1082) (b := 14789) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 91 _ sub' cert_31
  · exact node_28 deg sub'
  · exact good_sound (a := 1594) (b := 14789) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact node_29 deg sub'
  · exact good_sound (a := 5162) (b := 10645) sub' (by decide)
  · exact good_sound (a := 4191) (b := 24608) sub' (by decide)
  · exact good_sound (a := 4191) (b := 24608) sub' (by decide)

private theorem node_24 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 24672) sub' (by decide)
  · exact good_sound (a := 30) (b := 24672) sub' (by decide)
  · exact good_sound (a := 30) (b := 24672) sub' (by decide)
  · exact good_sound (a := 30) (b := 24672) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 96 _ sub' cert_29
  · exact good_sound (a := 158) (b := 24672) sub' (by decide)
  · exact good_sound (a := 286) (b := 24672) sub' (by decide)
  · exact good_sound (a := 542) (b := 24672) sub' (by decide)
  · exact good_sound (a := 1054) (b := 24672) sub' (by decide)
  · exact good_sound (a := 2078) (b := 24672) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_25 deg sub'
  · exact good_sound (a := 17434) (b := 14757) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 83 (extend g_s12 11 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 2 82 (extend g_s12 11 14) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2055) (b := 24672) sub' (by decide)
  · exact good_sound (a := 2054) (b := 24672) sub' (by decide)
  · exact good_sound (a := 2054) (b := 24672) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_13 deg sub'
  · exact node_17 deg sub'
  · exact good_sound (a := 2182) (b := 24672) sub' (by decide)
  · exact good_sound (a := 2310) (b := 24672) sub' (by decide)
  · exact good_sound (a := 2566) (b := 24672) sub' (by decide)
  · exact good_sound (a := 3078) (b := 24672) sub' (by decide)
  · exact absurd rfl hne
  · exact node_24 deg sub'
  · exact sound deg 2 83 _ sub' cert_37
  · exact sound deg 2 82 _ sub' cert_38

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 24672) sub' (by decide)
  · exact good_sound (a := 14) (b := 24672) sub' (by decide)
  · exact good_sound (a := 14) (b := 24672) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 116 _ sub' cert_15
  · exact good_sound (a := 142) (b := 24672) sub' (by decide)
  · exact good_sound (a := 270) (b := 24672) sub' (by decide)
  · exact good_sound (a := 526) (b := 24672) sub' (by decide)
  · exact good_sound (a := 1038) (b := 24672) sub' (by decide)
  · exact good_sound (a := 2062) (b := 24672) sub' (by decide)
  · exact sound deg 3 114 _ sub' cert_16
  · exact node_12 deg sub'
  · exact good_sound (a := 17418) (b := 10677) sub' (by decide)

private def g_s33 : Graph := extend g_s1 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 2 81 (extend g_s33 11 6) = true := by
  decide +kernel

private def g_s34 : Graph := extend g_s33 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 2 80 (extend g_s34 1 11) = true := by
  decide +kernel

private def g_s35 : Graph := extend g_s34 1 13

private def g_s36 : Graph := extend g_s35 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 2 79 (extend g_s36 9 10) = true := by
  decide +kernel

private def g_s37 : Graph := extend g_s36 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 2 78 (extend g_s37 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 2 77 (extend g_s37 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 2 76 (extend g_s37 5 11) = true := by
  decide +kernel

private theorem node_37 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 62) (b := 12161) sub' (by decide)
  · exact good_sound (a := 62) (b := 12161) sub' (by decide)
  · exact good_sound (a := 62) (b := 12161) sub' (by decide)
  · exact good_sound (a := 62) (b := 12161) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 78 _ sub' cert_42
  · exact sound deg 2 77 _ sub' cert_43
  · exact good_sound (a := 1578) (b := 14805) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact sound deg 2 76 _ sub' cert_44
  · exact good_sound (a := 4158) (b := 12161) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)

private theorem node_36 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3078) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3078) (b := 9145) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9137) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9121) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9153) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9089) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 79 _ sub' cert_41
  · exact node_37 deg sub'
  · exact good_sound (a := 3078) (b := 13217) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9089) sub' (by decide)
  · exact good_sound (a := 3078) (b := 25473) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 2 75 (extend g_s35 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 2 74 (extend g_s35 10 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 2 73 (extend g_s35 10 8) = true := by
  decide +kernel

private theorem node_35 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_36 deg sub'
  · exact good_sound (a := 1026) (b := 8637) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 47) (b := 29776) sub' (by decide)
  · exact sound deg 2 75 _ sub' cert_45
  · exact good_sound (a := 63) (b := 25664) sub' (by decide)
  · exact sound deg 2 74 _ sub' cert_46
  · exact sound deg 2 73 _ sub' cert_47
  · exact good_sound (a := 1538) (b := 8637) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 63) (b := 27648) sub' (by decide)
  · exact good_sound (a := 63) (b := 29760) sub' (by decide)
  · exact good_sound (a := 63) (b := 25600) sub' (by decide)
  · exact good_sound (a := 63) (b := 25600) sub' (by decide)

private theorem node_34 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 25724) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 59) (b := 27652) sub' (by decide)
  · exact good_sound (a := 51) (b := 27652) sub' (by decide)
  · exact good_sound (a := 35) (b := 27652) sub' (by decide)
  · exact good_sound (a := 67) (b := 27652) sub' (by decide)
  · exact good_sound (a := 130) (b := 27652) sub' (by decide)
  · exact good_sound (a := 770) (b := 27652) sub' (by decide)
  · exact good_sound (a := 514) (b := 27652) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 80 _ sub' cert_40
  · exact good_sound (a := 4131) (b := 27652) sub' (by decide)
  · exact node_35 deg sub'
  · exact good_sound (a := 16386) (b := 8637) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 72 (extend g_s33 11 12) = true := by
  decide +kernel

private def g_s38 : Graph := extend g_s33 11 13

private def g_s39 : Graph := extend g_s38 12 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 2 71 (extend g_s39 1 11) = true := by
  decide +kernel

private def g_s40 : Graph := extend g_s39 1 13

private def g_s41 : Graph := extend g_s40 6 2

private def g_s42 : Graph := extend g_s41 9 6

private def g_s43 : Graph := extend g_s42 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 3 68 (extend g_s43 10 0) = true := by
  decide +kernel

private theorem node_43 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s43 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s43 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 68 _ sub' cert_50
  · exact good_sound (a := 1026) (b := 9153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15) (b := 25712) sub' (by decide)
  · exact good_sound (a := 15) (b := 25696) sub' (by decide)
  · exact good_sound (a := 15) (b := 25664) sub' (by decide)
  · exact good_sound (a := 15) (b := 26560) sub' (by decide)
  · exact good_sound (a := 15) (b := 26432) sub' (by decide)
  · exact good_sound (a := 15) (b := 26176) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15) (b := 27648) sub' (by decide)
  · exact good_sound (a := 15) (b := 29696) sub' (by decide)
  · exact good_sound (a := 15) (b := 25600) sub' (by decide)
  · exact good_sound (a := 15) (b := 25600) sub' (by decide)

private theorem node_42 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s42 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s42 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_43 deg sub'
  · exact good_sound (a := 14) (b := 9153) sub' (by decide)
  · exact good_sound (a := 14) (b := 9153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2103) (b := 25672) sub' (by decide)
  · exact good_sound (a := 2103) (b := 26568) sub' (by decide)
  · exact good_sound (a := 2103) (b := 26440) sub' (by decide)
  · exact good_sound (a := 2103) (b := 26184) sub' (by decide)
  · exact good_sound (a := 2103) (b := 25608) sub' (by decide)
  · exact good_sound (a := 2062) (b := 9153) sub' (by decide)
  · exact good_sound (a := 2103) (b := 29704) sub' (by decide)
  · exact good_sound (a := 2103) (b := 25608) sub' (by decide)
  · exact good_sound (a := 2103) (b := 25608) sub' (by decide)

private theorem node_41 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s41 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s41 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6230) (b := 9129) sub' (by decide)
  · exact good_sound (a := 110) (b := 13201) sub' (by decide)
  · exact good_sound (a := 4190) (b := 9121) sub' (by decide)
  · exact node_42 deg sub'
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6230) (b := 10153) sub' (by decide)
  · exact good_sound (a := 126) (b := 11137) sub' (by decide)
  · exact good_sound (a := 126) (b := 13185) sub' (by decide)
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact good_sound (a := 126) (b := 25473) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 3 66 (extend g_s40 6 7) = true := by
  decide +kernel

private def g_s44 : Graph := extend g_s40 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_52 : check 3 64 (extend g_s44 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_53 : check 2 63 (extend g_s44 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_54 : check 3 61 (extend g_s44 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_55 : check 4 58 (extend g_s44 5 11) = true := by
  decide +kernel

private theorem node_44 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s44 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s44 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact sound deg 3 64 _ sub' cert_52
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 63 _ sub' cert_53
  · exact sound deg 3 61 _ sub' cert_54
  · exact good_sound (a := 1594) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact sound deg 4 58 _ sub' cert_55
  · exact good_sound (a := 5178) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_56 : check 3 56 (extend g_s40 6 11) = true := by
  decide +kernel

private theorem node_40 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s40 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s40 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact node_41 deg sub'
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 66 _ sub' cert_51
  · exact node_44 deg sub'
  · exact good_sound (a := 1658) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact sound deg 3 56 _ sub' cert_56
  · exact good_sound (a := 5242) (b := 10629) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17530) (b := 10629) sub' (by decide)

private theorem node_39 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s39 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s39 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 25724) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 59) (b := 27652) sub' (by decide)
  · exact good_sound (a := 51) (b := 27652) sub' (by decide)
  · exact good_sound (a := 35) (b := 27652) sub' (by decide)
  · exact good_sound (a := 67) (b := 27652) sub' (by decide)
  · exact good_sound (a := 130) (b := 27652) sub' (by decide)
  · exact good_sound (a := 770) (b := 27652) sub' (by decide)
  · exact good_sound (a := 514) (b := 27652) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 71 _ sub' cert_49
  · exact good_sound (a := 4131) (b := 27652) sub' (by decide)
  · exact node_40 deg sub'
  · exact good_sound (a := 16386) (b := 8637) sub' (by decide)

private theorem node_38 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s38 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s38 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6167) (b := 25704) sub' (by decide)
  · exact good_sound (a := 6166) (b := 25704) sub' (by decide)
  · exact good_sound (a := 6166) (b := 25704) sub' (by decide)
  · exact good_sound (a := 5146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6166) (b := 25704) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6294) (b := 25704) sub' (by decide)
  · exact good_sound (a := 6422) (b := 25704) sub' (by decide)
  · exact good_sound (a := 6678) (b := 25704) sub' (by decide)
  · exact good_sound (a := 5146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6166) (b := 25704) sub' (by decide)
  · exact absurd rfl hne
  · exact node_39 deg sub'
  · exact good_sound (a := 21530) (b := 10629) sub' (by decide)

private def g_s45 : Graph := extend g_s33 11 14

private def g_s46 : Graph := extend g_s45 1 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_57 : check 2 121 (extend g_s46 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_58 : check 2 120 (extend g_s46 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_59 : check 3 54 (extend g_s46 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_60 : check 3 52 (extend g_s46 5 11) = true := by
  decide +kernel

private theorem node_46 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s46 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s46 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 27013) sub' (by decide)
  · exact sound deg 2 121 _ sub' cert_57
  · exact good_sound (a := 1082) (b := 27013) sub' (by decide)
  · exact good_sound (a := 1082) (b := 27013) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 120 _ sub' cert_58
  · exact sound deg 3 54 _ sub' cert_59
  · exact good_sound (a := 1594) (b := 27013) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact sound deg 3 52 _ sub' cert_60
  · exact good_sound (a := 5178) (b := 27013) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)

private theorem node_45 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s45 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s45 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 25724) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 59) (b := 27652) sub' (by decide)
  · exact good_sound (a := 51) (b := 27652) sub' (by decide)
  · exact good_sound (a := 35) (b := 27652) sub' (by decide)
  · exact good_sound (a := 67) (b := 27652) sub' (by decide)
  · exact good_sound (a := 130) (b := 27652) sub' (by decide)
  · exact good_sound (a := 770) (b := 27652) sub' (by decide)
  · exact good_sound (a := 514) (b := 27652) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18434) (b := 8637) sub' (by decide)
  · exact good_sound (a := 4131) (b := 27652) sub' (by decide)
  · exact node_46 deg sub'
  · exact good_sound (a := 16386) (b := 8637) sub' (by decide)

private theorem node_33 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2055) (b := 29784) sub' (by decide)
  · exact good_sound (a := 2054) (b := 29784) sub' (by decide)
  · exact good_sound (a := 2054) (b := 29784) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2087) (b := 29784) sub' (by decide)
  · exact sound deg 2 81 _ sub' cert_39
  · exact good_sound (a := 2182) (b := 29784) sub' (by decide)
  · exact good_sound (a := 2310) (b := 29784) sub' (by decide)
  · exact good_sound (a := 2566) (b := 29784) sub' (by decide)
  · exact node_34 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 72 _ sub' cert_48
  · exact node_38 deg sub'
  · exact node_45 deg sub'

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1067) (b := 30804) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 47) (b := 28752) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 63) (b := 24640) sub' (by decide)
  · exact good_sound (a := 1067) (b := 31188) sub' (by decide)
  · exact good_sound (a := 1067) (b := 31060) sub' (by decide)
  · exact good_sound (a := 1067) (b := 31316) sub' (by decide)
  · exact node_33 deg sub'
  · exact good_sound (a := 47) (b := 30800) sub' (by decide)
  · exact good_sound (a := 63) (b := 28736) sub' (by decide)
  · exact good_sound (a := 63) (b := 24576) sub' (by decide)
  · exact absurd rfl hne

private def g_s47 : Graph := extend g_0 13 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_61 : check 2 51 (extend g_s47 11 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_62 : check 2 50 (extend g_s47 11 12) = true := by
  decide +kernel

private def g_s48 : Graph := extend g_s47 11 13

private def g_s49 : Graph := extend g_s48 12 13

private def g_s50 : Graph := extend g_s49 14 3

private def g_s51 : Graph := extend g_s50 5 2

private def g_s52 : Graph := extend g_s51 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_63 : check 2 134 (extend g_s52 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_64 : check 2 133 (extend g_s52 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_65 : check 3 131 (extend g_s52 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_66 : check 2 49 (extend g_s52 6 11) = true := by
  decide +kernel

private theorem node_52 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s52 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s52 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact sound deg 2 134 _ sub' cert_63
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 133 _ sub' cert_64
  · exact sound deg 3 131 _ sub' cert_65
  · exact good_sound (a := 1658) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_66
  · exact good_sound (a := 5242) (b := 10629) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17530) (b := 10629) sub' (by decide)

private theorem node_51 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s51 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s51 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1026) (b := 10629) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5203) (b := 8236) sub' (by decide)
  · exact good_sound (a := 1059) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1091) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1154) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1794) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1538) (b := 10629) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7251) (b := 8236) sub' (by decide)
  · exact good_sound (a := 5187) (b := 8236) sub' (by decide)
  · exact node_52 deg sub'
  · exact good_sound (a := 17410) (b := 10629) sub' (by decide)

private def g_s53 : Graph := extend g_s50 5 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_67 : check 3 127 (extend g_s53 10 13) = true := by
  decide +kernel

private theorem node_53 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s53 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s53 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1026) (b := 12312) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5203) (b := 8620) sub' (by decide)
  · exact good_sound (a := 1059) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1091) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1154) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1794) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1538) (b := 12312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7251) (b := 8620) sub' (by decide)
  · exact good_sound (a := 5187) (b := 8620) sub' (by decide)
  · exact sound deg 3 127 _ sub' cert_67
  · exact good_sound (a := 17410) (b := 12312) sub' (by decide)

private def g_s54 : Graph := extend g_s50 5 8

private def g_s55 : Graph := extend g_s54 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_68 : check 3 125 (extend g_s55 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_69 : check 3 124 (extend g_s55 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_70 : check 2 48 (extend g_s55 7 9) = true := by
  decide +kernel

private theorem node_55 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s55 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s55 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1850) (b := 10373) sub' (by decide)
  · exact sound deg 3 125 _ sub' cert_68
  · exact good_sound (a := 302) (b := 12433) sub' (by decide)
  · exact sound deg 3 124 _ sub' cert_69
  · exact good_sound (a := 318) (b := 8385) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 48 _ sub' cert_70
  · exact good_sound (a := 318) (b := 9345) sub' (by decide)
  · exact good_sound (a := 318) (b := 10369) sub' (by decide)
  · exact good_sound (a := 318) (b := 12417) sub' (by decide)
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact good_sound (a := 318) (b := 24705) sub' (by decide)

private theorem node_54 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s54 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s54 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1026) (b := 12312) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5203) (b := 8492) sub' (by decide)
  · exact good_sound (a := 1059) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1091) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1154) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1794) (b := 12312) sub' (by decide)
  · exact good_sound (a := 1538) (b := 12312) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7251) (b := 8492) sub' (by decide)
  · exact good_sound (a := 5187) (b := 8492) sub' (by decide)
  · exact node_55 deg sub'
  · exact good_sound (a := 17410) (b := 12312) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_71 : check 2 47 (extend g_s50 5 11) = true := by
  decide +kernel

private theorem node_50 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s50 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s50 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact node_51 deg sub'
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_53 deg sub'
  · exact node_54 deg sub'
  · exact good_sound (a := 1594) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6231) (b := 9256) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_71
  · exact good_sound (a := 5178) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6231) (b := 8232) sub' (by decide)
  · exact good_sound (a := 6231) (b := 24616) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_72 : check 2 46 (extend g_s49 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_73 : check 2 45 (extend g_s49 14 10) = true := by
  decide +kernel

private theorem node_49 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s49 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s49 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1083) (b := 26628) sub' (by decide)
  · exact node_50 deg sub'
  · exact good_sound (a := 47) (b := 28688) sub' (by decide)
  · exact sound deg 2 46 _ sub' cert_72
  · exact good_sound (a := 63) (b := 24640) sub' (by decide)
  · exact good_sound (a := 1083) (b := 27012) sub' (by decide)
  · exact good_sound (a := 1083) (b := 26884) sub' (by decide)
  · exact good_sound (a := 1083) (b := 27140) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_73
  · exact good_sound (a := 63) (b := 26624) sub' (by decide)
  · exact good_sound (a := 63) (b := 28672) sub' (by decide)
  · exact good_sound (a := 63) (b := 24576) sub' (by decide)
  · exact absurd rfl hne

private theorem node_48 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s48 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s48 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6167) (b := 8296) sub' (by decide)
  · exact good_sound (a := 6166) (b := 8296) sub' (by decide)
  · exact good_sound (a := 6166) (b := 8296) sub' (by decide)
  · exact good_sound (a := 5146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6166) (b := 8296) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6294) (b := 8296) sub' (by decide)
  · exact good_sound (a := 6422) (b := 8296) sub' (by decide)
  · exact good_sound (a := 6678) (b := 8296) sub' (by decide)
  · exact good_sound (a := 7190) (b := 8296) sub' (by decide)
  · exact good_sound (a := 6166) (b := 8296) sub' (by decide)
  · exact absurd rfl hne
  · exact node_49 deg sub'
  · exact good_sound (a := 22550) (b := 8296) sub' (by decide)

private theorem node_47 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s47 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s47 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2055) (b := 12376) sub' (by decide)
  · exact good_sound (a := 2054) (b := 12376) sub' (by decide)
  · exact good_sound (a := 2054) (b := 12376) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2087) (b := 12376) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_61
  · exact good_sound (a := 2182) (b := 12376) sub' (by decide)
  · exact good_sound (a := 2310) (b := 12376) sub' (by decide)
  · exact good_sound (a := 2566) (b := 12376) sub' (by decide)
  · exact good_sound (a := 3078) (b := 12376) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 50 _ sub' cert_62
  · exact node_48 deg sub'
  · exact good_sound (a := 18438) (b := 12376) sub' (by decide)

private def g_s56 : Graph := extend g_0 13 5

private def g_s57 : Graph := extend g_s56 12 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_74 : check 2 44 (extend g_s57 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_75 : check 3 42 (extend g_s57 3 12) = true := by
  decide +kernel

private def g_s58 : Graph := extend g_s57 3 13

private def g_s59 : Graph := extend g_s58 14 5

private def g_s60 : Graph := extend g_s59 11 5

private def g_s61 : Graph := extend g_s60 5 4

private def g_s62 : Graph := extend g_s61 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_76 : check 2 113 (extend g_s62 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_77 : check 2 112 (extend g_s62 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_78 : check 3 110 (extend g_s62 6 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_79 : check 2 41 (extend g_s62 6 11) = true := by
  decide +kernel

private theorem node_62 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s62 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s62 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact sound deg 2 113 _ sub' cert_76
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact good_sound (a := 5210) (b := 10661) sub' (by decide)
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 112 _ sub' cert_77
  · exact sound deg 3 110 _ sub' cert_78
  · exact good_sound (a := 1642) (b := 14741) sub' (by decide)
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact sound deg 2 41 _ sub' cert_79
  · exact good_sound (a := 5210) (b := 10661) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17514) (b := 14741) sub' (by decide)

private theorem node_61 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s61 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s61 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 8288) sub' (by decide)
  · exact good_sound (a := 1026) (b := 14741) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1074) (b := 8589) sub' (by decide)
  · exact good_sound (a := 1074) (b := 8589) sub' (by decide)
  · exact good_sound (a := 1091) (b := 8240) sub' (by decide)
  · exact good_sound (a := 1154) (b := 8288) sub' (by decide)
  · exact good_sound (a := 1794) (b := 8288) sub' (by decide)
  · exact good_sound (a := 1538) (b := 14741) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3122) (b := 8589) sub' (by decide)
  · exact good_sound (a := 5187) (b := 8240) sub' (by decide)
  · exact node_62 deg sub'
  · exact good_sound (a := 17410) (b := 14741) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_80 : check 2 43 (extend g_s60 5 12) = true := by
  decide +kernel

private theorem node_60 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s60 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s60 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1066) (b := 14741) sub' (by decide)
  · exact good_sound (a := 5211) (b := 10276) sub' (by decide)
  · exact good_sound (a := 1066) (b := 14741) sub' (by decide)
  · exact node_61 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5211) (b := 10660) sub' (by decide)
  · exact good_sound (a := 5211) (b := 10532) sub' (by decide)
  · exact good_sound (a := 5211) (b := 10788) sub' (by decide)
  · exact good_sound (a := 6231) (b := 9256) sub' (by decide)
  · exact good_sound (a := 4191) (b := 10272) sub' (by decide)
  · exact sound deg 2 43 _ sub' cert_80
  · exact good_sound (a := 4191) (b := 8224) sub' (by decide)
  · exact good_sound (a := 4191) (b := 24608) sub' (by decide)

private def g_s63 : Graph := extend g_s59 11 6

private def g_s64 : Graph := extend g_s63 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_81 : check 3 106 (extend g_s64 9 5) = true := by
  decide +kernel

private theorem node_64 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s64 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s64 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2102) (b := 9097) sub' (by decide)
  · exact good_sound (a := 46) (b := 13201) sub' (by decide)
  · exact sound deg 3 106 _ sub' cert_81
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2102) (b := 10121) sub' (by decide)
  · exact good_sound (a := 62) (b := 11201) sub' (by decide)
  · exact good_sound (a := 62) (b := 13185) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact good_sound (a := 62) (b := 25473) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_82 : check 3 104 (extend g_s63 5 7) = true := by
  decide +kernel

private def g_s65 : Graph := extend g_s63 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_83 : check 3 102 (extend g_s65 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_84 : check 2 40 (extend g_s65 7 9) = true := by
  decide +kernel

private theorem node_65 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s65 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s65 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1850) (b := 10437) sub' (by decide)
  · exact good_sound (a := 2358) (b := 8329) sub' (by decide)
  · exact good_sound (a := 302) (b := 12433) sub' (by decide)
  · exact sound deg 3 102 _ sub' cert_83
  · exact good_sound (a := 318) (b := 8385) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 40 _ sub' cert_84
  · exact good_sound (a := 2358) (b := 9353) sub' (by decide)
  · exact good_sound (a := 318) (b := 10433) sub' (by decide)
  · exact good_sound (a := 318) (b := 12417) sub' (by decide)
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact good_sound (a := 318) (b := 24705) sub' (by decide)

private def g_s66 : Graph := extend g_s63 5 11

private def g_s67 : Graph := extend g_s66 2 5

private def g_s68 : Graph := extend g_s67 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_85 : check 2 100 (extend g_s68 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_86 : check 2 99 (extend g_s68 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_87 : check 3 97 (extend g_s68 6 8) = true := by
  decide +kernel

private theorem node_68 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s68 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s68 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact sound deg 2 100 _ sub' cert_85
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact good_sound (a := 5210) (b := 8613) sub' (by decide)
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 99 _ sub' cert_86
  · exact sound deg 3 97 _ sub' cert_87
  · exact good_sound (a := 1642) (b := 14741) sub' (by decide)
  · exact good_sound (a := 1130) (b := 14741) sub' (by decide)
  · exact good_sound (a := 7258) (b := 8613) sub' (by decide)
  · exact good_sound (a := 5210) (b := 8613) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17514) (b := 14741) sub' (by decide)

private theorem node_67 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s67 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s67 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 10288) sub' (by decide)
  · exact good_sound (a := 1026) (b := 10288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5203) (b := 10280) sub' (by decide)
  · exact good_sound (a := 3122) (b := 8589) sub' (by decide)
  · exact good_sound (a := 1091) (b := 10288) sub' (by decide)
  · exact good_sound (a := 1154) (b := 10288) sub' (by decide)
  · exact good_sound (a := 1794) (b := 10288) sub' (by decide)
  · exact good_sound (a := 1538) (b := 10288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3122) (b := 8589) sub' (by decide)
  · exact good_sound (a := 5187) (b := 10288) sub' (by decide)
  · exact node_68 deg sub'
  · exact good_sound (a := 17410) (b := 10288) sub' (by decide)

private theorem node_66 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s66 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s66 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 8288) sub' (by decide)
  · exact good_sound (a := 6) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4183) (b := 10280) sub' (by decide)
  · exact node_67 deg sub'
  · exact good_sound (a := 71) (b := 10288) sub' (by decide)
  · exact good_sound (a := 134) (b := 10288) sub' (by decide)
  · exact good_sound (a := 262) (b := 10288) sub' (by decide)
  · exact good_sound (a := 518) (b := 10288) sub' (by decide)
  · exact good_sound (a := 1030) (b := 10288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4167) (b := 10288) sub' (by decide)
  · exact good_sound (a := 3130) (b := 8581) sub' (by decide)
  · exact good_sound (a := 16390) (b := 10288) sub' (by decide)

private theorem node_63 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s63 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s63 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 10693) sub' (by decide)
  · exact node_64 deg sub'
  · exact good_sound (a := 1082) (b := 10693) sub' (by decide)
  · exact good_sound (a := 1082) (b := 10693) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 104 _ sub' cert_82
  · exact node_65 deg sub'
  · exact good_sound (a := 1594) (b := 10693) sub' (by decide)
  · exact good_sound (a := 6231) (b := 9256) sub' (by decide)
  · exact node_66 deg sub'
  · exact good_sound (a := 2119) (b := 12320) sub' (by decide)
  · exact good_sound (a := 4191) (b := 8224) sub' (by decide)
  · exact good_sound (a := 4191) (b := 24608) sub' (by decide)

private def g_s69 : Graph := extend g_s59 11 12

private def g_s70 : Graph := extend g_s69 5 2

private def g_s71 : Graph := extend g_s70 4 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_88 : check 3 93 (extend g_s71 9 5) = true := by
  decide +kernel

private theorem node_71 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s71 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s71 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2102) (b := 9097) sub' (by decide)
  · exact good_sound (a := 46) (b := 9105) sub' (by decide)
  · exact sound deg 3 93 _ sub' cert_88
  · exact good_sound (a := 62) (b := 9153) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2102) (b := 10121) sub' (by decide)
  · exact good_sound (a := 62) (b := 15233) sub' (by decide)
  · exact good_sound (a := 62) (b := 13185) sub' (by decide)
  · exact good_sound (a := 62) (b := 9089) sub' (by decide)
  · exact good_sound (a := 62) (b := 25473) sub' (by decide)

private theorem node_70 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s70 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s70 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 8288) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1115) (b := 14372) sub' (by decide)
  · exact good_sound (a := 158) (b := 8288) sub' (by decide)
  · exact good_sound (a := 286) (b := 8288) sub' (by decide)
  · exact good_sound (a := 1562) (b := 14725) sub' (by decide)
  · exact good_sound (a := 1050) (b := 14725) sub' (by decide)
  · exact good_sound (a := 2078) (b := 8288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_71 deg sub'
  · exact good_sound (a := 17434) (b := 14725) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_89 : check 3 38 (extend g_s69 5 7) = true := by
  decide +kernel

private def g_s72 : Graph := extend g_s69 5 8

private def g_s73 : Graph := extend g_s72 4 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_90 : check 3 36 (extend g_s73 7 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_91 : check 2 35 (extend g_s73 7 9) = true := by
  decide +kernel

private theorem node_73 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s73 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s73 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 1850) (b := 14469) sub' (by decide)
  · exact good_sound (a := 2358) (b := 8329) sub' (by decide)
  · exact good_sound (a := 302) (b := 8337) sub' (by decide)
  · exact sound deg 3 36 _ sub' cert_90
  · exact good_sound (a := 318) (b := 8385) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 35 _ sub' cert_91
  · exact good_sound (a := 2358) (b := 9353) sub' (by decide)
  · exact good_sound (a := 318) (b := 14465) sub' (by decide)
  · exact good_sound (a := 318) (b := 12417) sub' (by decide)
  · exact good_sound (a := 318) (b := 8321) sub' (by decide)
  · exact good_sound (a := 318) (b := 24705) sub' (by decide)

private theorem node_72 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s72 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s72 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 8288) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1115) (b := 14628) sub' (by decide)
  · exact good_sound (a := 158) (b := 8288) sub' (by decide)
  · exact good_sound (a := 286) (b := 8288) sub' (by decide)
  · exact good_sound (a := 542) (b := 8288) sub' (by decide)
  · exact good_sound (a := 1054) (b := 8288) sub' (by decide)
  · exact good_sound (a := 2078) (b := 8288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_73 deg sub'
  · exact good_sound (a := 17434) (b := 14628) sub' (by decide)

private def g_s74 : Graph := extend g_s69 5 11

private def g_s75 : Graph := extend g_s74 2 5

private def g_s76 : Graph := extend g_s75 4 13

private def g_s77 : Graph := extend g_s76 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_92 : check 2 87 (extend g_s77 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_93 : check 2 86 (extend g_s77 6 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_94 : check 3 84 (extend g_s77 6 8) = true := by
  decide +kernel

private theorem node_77 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s77 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s77 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1146) (b := 14725) sub' (by decide)
  · exact sound deg 2 87 _ sub' cert_92
  · exact good_sound (a := 1146) (b := 14725) sub' (by decide)
  · exact good_sound (a := 1146) (b := 14725) sub' (by decide)
  · exact good_sound (a := 1146) (b := 14725) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 86 _ sub' cert_93
  · exact sound deg 3 84 _ sub' cert_94
  · exact good_sound (a := 1658) (b := 14725) sub' (by decide)
  · exact good_sound (a := 1146) (b := 14725) sub' (by decide)
  · exact good_sound (a := 7258) (b := 8613) sub' (by decide)
  · exact good_sound (a := 5226) (b := 10645) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17530) (b := 14725) sub' (by decide)

private theorem node_76 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s76 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s76 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 14368) sub' (by decide)
  · exact good_sound (a := 1026) (b := 14368) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5203) (b := 10280) sub' (by decide)
  · exact good_sound (a := 3122) (b := 8589) sub' (by decide)
  · exact good_sound (a := 1091) (b := 14368) sub' (by decide)
  · exact good_sound (a := 1154) (b := 14368) sub' (by decide)
  · exact good_sound (a := 1794) (b := 14368) sub' (by decide)
  · exact good_sound (a := 1538) (b := 14368) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3122) (b := 8589) sub' (by decide)
  · exact good_sound (a := 5187) (b := 10288) sub' (by decide)
  · exact node_77 deg sub'
  · exact good_sound (a := 17410) (b := 14368) sub' (by decide)

private theorem node_75 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s75 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s75 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 31) (b := 8288) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact good_sound (a := 30) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 95) (b := 14368) sub' (by decide)
  · exact good_sound (a := 158) (b := 8288) sub' (by decide)
  · exact good_sound (a := 286) (b := 8288) sub' (by decide)
  · exact good_sound (a := 542) (b := 8288) sub' (by decide)
  · exact good_sound (a := 1054) (b := 8288) sub' (by decide)
  · exact good_sound (a := 2078) (b := 8288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_76 deg sub'
  · exact good_sound (a := 16414) (b := 14368) sub' (by decide)

private theorem node_74 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s74 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s74 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 8288) sub' (by decide)
  · exact good_sound (a := 6) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4183) (b := 10280) sub' (by decide)
  · exact node_75 deg sub'
  · exact good_sound (a := 71) (b := 14368) sub' (by decide)
  · exact good_sound (a := 134) (b := 14368) sub' (by decide)
  · exact good_sound (a := 262) (b := 14368) sub' (by decide)
  · exact good_sound (a := 518) (b := 14368) sub' (by decide)
  · exact good_sound (a := 1030) (b := 14368) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4167) (b := 10288) sub' (by decide)
  · exact good_sound (a := 3130) (b := 8581) sub' (by decide)
  · exact good_sound (a := 16390) (b := 14368) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_95 : check 2 43 (extend g_s69 5 12) = true := by
  decide +kernel

private theorem node_69 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s69 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s69 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 14725) sub' (by decide)
  · exact node_70 deg sub'
  · exact good_sound (a := 1082) (b := 14725) sub' (by decide)
  · exact good_sound (a := 1082) (b := 14725) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 38 _ sub' cert_89
  · exact node_72 deg sub'
  · exact good_sound (a := 1594) (b := 14725) sub' (by decide)
  · exact good_sound (a := 6231) (b := 9256) sub' (by decide)
  · exact node_74 deg sub'
  · exact sound deg 2 43 _ sub' cert_95
  · exact good_sound (a := 4191) (b := 8224) sub' (by decide)
  · exact good_sound (a := 4191) (b := 24608) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_96 : check 2 34 (extend g_s59 11 13) = true := by
  decide +kernel

private theorem node_59 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s59 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s59 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2055) (b := 8288) sub' (by decide)
  · exact good_sound (a := 2054) (b := 8288) sub' (by decide)
  · exact good_sound (a := 2054) (b := 8288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_60 deg sub'
  · exact node_63 deg sub'
  · exact good_sound (a := 2182) (b := 8288) sub' (by decide)
  · exact good_sound (a := 2310) (b := 8288) sub' (by decide)
  · exact good_sound (a := 2566) (b := 8288) sub' (by decide)
  · exact good_sound (a := 3078) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact node_69 deg sub'
  · exact sound deg 2 34 _ sub' cert_96
  · exact good_sound (a := 18438) (b := 8288) sub' (by decide)

private theorem node_58 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s58 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s58 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1067) (b := 30740) sub' (by decide)
  · exact good_sound (a := 2103) (b := 24584) sub' (by decide)
  · exact good_sound (a := 47) (b := 28688) sub' (by decide)
  · exact node_59 deg sub'
  · exact good_sound (a := 63) (b := 24640) sub' (by decide)
  · exact good_sound (a := 1067) (b := 31124) sub' (by decide)
  · exact good_sound (a := 1067) (b := 30996) sub' (by decide)
  · exact good_sound (a := 1067) (b := 31252) sub' (by decide)
  · exact good_sound (a := 2103) (b := 25608) sub' (by decide)
  · exact good_sound (a := 47) (b := 30736) sub' (by decide)
  · exact good_sound (a := 63) (b := 28672) sub' (by decide)
  · exact good_sound (a := 63) (b := 24576) sub' (by decide)
  · exact absurd rfl hne

private theorem node_57 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s57 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s57 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 8288) sub' (by decide)
  · exact good_sound (a := 14) (b := 8288) sub' (by decide)
  · exact good_sound (a := 14) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 44 _ sub' cert_74
  · exact good_sound (a := 142) (b := 8288) sub' (by decide)
  · exact good_sound (a := 270) (b := 8288) sub' (by decide)
  · exact good_sound (a := 526) (b := 8288) sub' (by decide)
  · exact good_sound (a := 1038) (b := 8288) sub' (by decide)
  · exact good_sound (a := 2062) (b := 8288) sub' (by decide)
  · exact sound deg 3 42 _ sub' cert_75
  · exact node_58 deg sub'
  · exact good_sound (a := 16398) (b := 8288) sub' (by decide)

private theorem node_56 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s56 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s56 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4127) (b := 8288) sub' (by decide)
  · exact good_sound (a := 4126) (b := 8288) sub' (by decide)
  · exact good_sound (a := 4126) (b := 8288) sub' (by decide)
  · exact good_sound (a := 4126) (b := 8288) sub' (by decide)
  · exact good_sound (a := 4126) (b := 8288) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4254) (b := 8288) sub' (by decide)
  · exact good_sound (a := 4382) (b := 8288) sub' (by decide)
  · exact good_sound (a := 4638) (b := 8288) sub' (by decide)
  · exact good_sound (a := 5150) (b := 8288) sub' (by decide)
  · exact good_sound (a := 6174) (b := 8288) sub' (by decide)
  · exact absurd rfl hne
  · exact node_57 deg sub'
  · exact good_sound (a := 20510) (b := 8288) sub' (by decide)

private def g_s78 : Graph := extend g_0 13 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_97 : check 2 33 (extend g_s78 11 6) = true := by
  decide +kernel

private def g_s79 : Graph := extend g_s78 11 10

private def g_s80 : Graph := extend g_s79 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_98 : check 2 32 (extend g_s80 1 11) = true := by
  decide +kernel

private def g_s81 : Graph := extend g_s80 1 13

private def g_s82 : Graph := extend g_s81 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_99 : check 2 31 (extend g_s82 9 10) = true := by
  decide +kernel

private def g_s83 : Graph := extend g_s82 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_100 : check 2 78 (extend g_s83 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_101 : check 2 77 (extend g_s83 5 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_102 : check 2 30 (extend g_s83 5 11) = true := by
  decide +kernel

private theorem node_83 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s83 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s83 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 62) (b := 12161) sub' (by decide)
  · exact good_sound (a := 62) (b := 12161) sub' (by decide)
  · exact good_sound (a := 62) (b := 12161) sub' (by decide)
  · exact good_sound (a := 62) (b := 12161) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 78 _ sub' cert_100
  · exact sound deg 2 77 _ sub' cert_101
  · exact good_sound (a := 1578) (b := 14805) sub' (by decide)
  · exact good_sound (a := 6231) (b := 9256) sub' (by decide)
  · exact sound deg 2 30 _ sub' cert_102
  · exact good_sound (a := 4158) (b := 12161) sub' (by decide)
  · exact good_sound (a := 6231) (b := 9256) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)

private theorem node_82 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s82 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s82 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3078) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3078) (b := 9145) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9137) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9121) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9153) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9089) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 31 _ sub' cert_99
  · exact node_83 deg sub'
  · exact good_sound (a := 3078) (b := 13217) sub' (by decide)
  · exact good_sound (a := 3078) (b := 9089) sub' (by decide)
  · exact good_sound (a := 3078) (b := 25473) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_103 : check 2 29 (extend g_s81 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_104 : check 2 28 (extend g_s81 10 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_105 : check 2 27 (extend g_s81 10 8) = true := by
  decide +kernel

private theorem node_81 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s81 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s81 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_82 deg sub'
  · exact good_sound (a := 1026) (b := 8637) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 47) (b := 13392) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_103
  · exact good_sound (a := 63) (b := 9280) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_104
  · exact sound deg 2 27 _ sub' cert_105
  · exact good_sound (a := 1538) (b := 8637) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 63) (b := 11264) sub' (by decide)
  · exact good_sound (a := 63) (b := 13376) sub' (by decide)
  · exact good_sound (a := 63) (b := 9216) sub' (by decide)
  · exact good_sound (a := 63) (b := 25600) sub' (by decide)

private theorem node_80 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s80 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s80 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 9340) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 59) (b := 11268) sub' (by decide)
  · exact good_sound (a := 51) (b := 11268) sub' (by decide)
  · exact good_sound (a := 35) (b := 11268) sub' (by decide)
  · exact good_sound (a := 67) (b := 11268) sub' (by decide)
  · exact good_sound (a := 130) (b := 11268) sub' (by decide)
  · exact good_sound (a := 770) (b := 11268) sub' (by decide)
  · exact good_sound (a := 514) (b := 11268) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 32 _ sub' cert_98
  · exact good_sound (a := 4131) (b := 11268) sub' (by decide)
  · exact node_81 deg sub'
  · exact good_sound (a := 16386) (b := 11268) sub' (by decide)

private theorem node_79 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s79 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s79 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1067) (b := 30804) sub' (by decide)
  · exact good_sound (a := 3078) (b := 28760) sub' (by decide)
  · exact good_sound (a := 47) (b := 28752) sub' (by decide)
  · exact good_sound (a := 3078) (b := 24672) sub' (by decide)
  · exact good_sound (a := 63) (b := 24640) sub' (by decide)
  · exact good_sound (a := 1067) (b := 31188) sub' (by decide)
  · exact good_sound (a := 1067) (b := 31060) sub' (by decide)
  · exact good_sound (a := 1067) (b := 31316) sub' (by decide)
  · exact node_80 deg sub'
  · exact good_sound (a := 47) (b := 30800) sub' (by decide)
  · exact good_sound (a := 63) (b := 28736) sub' (by decide)
  · exact good_sound (a := 63) (b := 24576) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_106 : check 2 26 (extend g_s78 11 12) = true := by
  decide +kernel

private def g_s84 : Graph := extend g_s78 11 13

private def g_s85 : Graph := extend g_s84 12 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_107 : check 2 25 (extend g_s85 1 11) = true := by
  decide +kernel

private def g_s86 : Graph := extend g_s85 1 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_108 : check 2 24 (extend g_s86 14 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_109 : check 2 23 (extend g_s86 14 5) = true := by
  decide +kernel

private def g_s87 : Graph := extend g_s86 14 10

private def g_s88 : Graph := extend g_s87 2 4

private def g_s89 : Graph := extend g_s88 6 2

private def g_s90 : Graph := extend g_s89 9 6

private def g_s91 : Graph := extend g_s90 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_110 : check 3 20 (extend g_s91 10 0) = true := by
  decide +kernel

private theorem node_91 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s91 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s91 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 20 _ sub' cert_110
  · exact good_sound (a := 1026) (b := 9153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15) (b := 9328) sub' (by decide)
  · exact good_sound (a := 15) (b := 9312) sub' (by decide)
  · exact good_sound (a := 15) (b := 9280) sub' (by decide)
  · exact good_sound (a := 15) (b := 10176) sub' (by decide)
  · exact good_sound (a := 15) (b := 10048) sub' (by decide)
  · exact good_sound (a := 15) (b := 9792) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15) (b := 11264) sub' (by decide)
  · exact good_sound (a := 15) (b := 13312) sub' (by decide)
  · exact good_sound (a := 15) (b := 9216) sub' (by decide)
  · exact good_sound (a := 15) (b := 25600) sub' (by decide)

private theorem node_90 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s90 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s90 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_91 deg sub'
  · exact good_sound (a := 14) (b := 9153) sub' (by decide)
  · exact good_sound (a := 14) (b := 9153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 55) (b := 9288) sub' (by decide)
  · exact good_sound (a := 55) (b := 10184) sub' (by decide)
  · exact good_sound (a := 55) (b := 10056) sub' (by decide)
  · exact good_sound (a := 55) (b := 9800) sub' (by decide)
  · exact good_sound (a := 55) (b := 9224) sub' (by decide)
  · exact good_sound (a := 55) (b := 11272) sub' (by decide)
  · exact good_sound (a := 55) (b := 13320) sub' (by decide)
  · exact good_sound (a := 55) (b := 9224) sub' (by decide)
  · exact good_sound (a := 55) (b := 25608) sub' (by decide)

private theorem node_89 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s89 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s89 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4182) (b := 9129) sub' (by decide)
  · exact good_sound (a := 110) (b := 13201) sub' (by decide)
  · exact good_sound (a := 4190) (b := 9121) sub' (by decide)
  · exact node_90 deg sub'
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4182) (b := 10153) sub' (by decide)
  · exact good_sound (a := 126) (b := 11137) sub' (by decide)
  · exact good_sound (a := 126) (b := 13185) sub' (by decide)
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact good_sound (a := 126) (b := 25473) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_111 : check 3 18 (extend g_s88 6 7) = true := by
  decide +kernel

private def g_s92 : Graph := extend g_s88 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_112 : check 3 17 (extend g_s92 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_113 : check 2 16 (extend g_s92 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_114 : check 3 14 (extend g_s92 5 8) = true := by
  decide +kernel

private theorem node_92 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s92 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s92 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact sound deg 3 17 _ sub' cert_112
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1082) (b := 10629) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 16 _ sub' cert_113
  · exact sound deg 3 14 _ sub' cert_114
  · exact good_sound (a := 1594) (b := 10629) sub' (by decide)
  · exact good_sound (a := 4183) (b := 9256) sub' (by decide)
  · exact good_sound (a := 4183) (b := 11304) sub' (by decide)
  · exact good_sound (a := 5178) (b := 10629) sub' (by decide)
  · exact good_sound (a := 4183) (b := 9256) sub' (by decide)
  · exact good_sound (a := 4183) (b := 25640) sub' (by decide)

private theorem node_88 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s88 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s88 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact node_89 deg sub'
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 18 _ sub' cert_111
  · exact node_92 deg sub'
  · exact good_sound (a := 1658) (b := 10629) sub' (by decide)
  · exact good_sound (a := 1146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 3178) (b := 12693) sub' (by decide)
  · exact good_sound (a := 5242) (b := 10629) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17530) (b := 10629) sub' (by decide)

private def g_s93 : Graph := extend g_s87 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_115 : check 3 11 (extend g_s93 9 10) = true := by
  decide +kernel

private theorem node_93 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s93 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s93 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1030) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1030) (b := 9145) sub' (by decide)
  · exact good_sound (a := 1030) (b := 9137) sub' (by decide)
  · exact good_sound (a := 1030) (b := 9121) sub' (by decide)
  · exact good_sound (a := 1030) (b := 9153) sub' (by decide)
  · exact good_sound (a := 1030) (b := 9089) sub' (by decide)
  · exact good_sound (a := 1030) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 11 _ sub' cert_115
  · exact good_sound (a := 1030) (b := 11137) sub' (by decide)
  · exact good_sound (a := 1030) (b := 13185) sub' (by decide)
  · exact good_sound (a := 1030) (b := 9089) sub' (by decide)
  · exact good_sound (a := 1030) (b := 25473) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_116 : check 2 10 (extend g_s87 2 12) = true := by
  decide +kernel

private def g_s94 : Graph := extend g_s87 2 13

private def g_s95 : Graph := extend g_s94 6 2

private def g_s96 : Graph := extend g_s95 9 6

private def g_s97 : Graph := extend g_s96 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_117 : check 3 7 (extend g_s97 10 0) = true := by
  decide +kernel

private theorem node_97 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s97 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s97 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 7 _ sub' cert_117
  · exact good_sound (a := 1026) (b := 9153) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15) (b := 9328) sub' (by decide)
  · exact good_sound (a := 15) (b := 9312) sub' (by decide)
  · exact good_sound (a := 15) (b := 9280) sub' (by decide)
  · exact good_sound (a := 15) (b := 10176) sub' (by decide)
  · exact good_sound (a := 15) (b := 10048) sub' (by decide)
  · exact good_sound (a := 15) (b := 9792) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15) (b := 11264) sub' (by decide)
  · exact good_sound (a := 15) (b := 13312) sub' (by decide)
  · exact good_sound (a := 15) (b := 9216) sub' (by decide)
  · exact good_sound (a := 15) (b := 25600) sub' (by decide)

private theorem node_96 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s96 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s96 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_97 deg sub'
  · exact good_sound (a := 14) (b := 9153) sub' (by decide)
  · exact good_sound (a := 14) (b := 9153) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2103) (b := 9288) sub' (by decide)
  · exact good_sound (a := 2103) (b := 10184) sub' (by decide)
  · exact good_sound (a := 2103) (b := 10056) sub' (by decide)
  · exact good_sound (a := 2103) (b := 9800) sub' (by decide)
  · exact good_sound (a := 2103) (b := 9224) sub' (by decide)
  · exact good_sound (a := 2062) (b := 9153) sub' (by decide)
  · exact good_sound (a := 2103) (b := 13320) sub' (by decide)
  · exact good_sound (a := 2103) (b := 9224) sub' (by decide)
  · exact good_sound (a := 2103) (b := 25608) sub' (by decide)

private theorem node_95 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s95 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s95 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6230) (b := 9129) sub' (by decide)
  · exact good_sound (a := 110) (b := 13201) sub' (by decide)
  · exact good_sound (a := 4190) (b := 9121) sub' (by decide)
  · exact node_96 deg sub'
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6230) (b := 10153) sub' (by decide)
  · exact good_sound (a := 126) (b := 11137) sub' (by decide)
  · exact good_sound (a := 126) (b := 13185) sub' (by decide)
  · exact good_sound (a := 126) (b := 9089) sub' (by decide)
  · exact good_sound (a := 126) (b := 25473) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_118 : check 3 5 (extend g_s94 6 7) = true := by
  decide +kernel

private def g_s98 : Graph := extend g_s94 6 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_119 : check 3 3 (extend g_s98 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_120 : check 2 2 (extend g_s98 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_121 : check 3 0 (extend g_s98 5 8) = true := by
  decide +kernel

private theorem node_98 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s98 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s98 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1082) (b := 8581) sub' (by decide)
  · exact sound deg 3 3 _ sub' cert_119
  · exact good_sound (a := 6231) (b := 9256) sub' (by decide)
  · exact good_sound (a := 1082) (b := 8581) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 2 _ sub' cert_120
  · exact sound deg 3 0 _ sub' cert_121
  · exact good_sound (a := 1594) (b := 8581) sub' (by decide)
  · exact good_sound (a := 6231) (b := 9256) sub' (by decide)
  · exact good_sound (a := 3130) (b := 8581) sub' (by decide)
  · exact good_sound (a := 5178) (b := 8581) sub' (by decide)
  · exact good_sound (a := 6231) (b := 9256) sub' (by decide)
  · exact good_sound (a := 6231) (b := 25640) sub' (by decide)

private theorem node_94 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s94 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s94 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 1146) (b := 8581) sub' (by decide)
  · exact node_95 deg sub'
  · exact good_sound (a := 1146) (b := 8581) sub' (by decide)
  · exact good_sound (a := 1146) (b := 8581) sub' (by decide)
  · exact good_sound (a := 1146) (b := 8581) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 5 _ sub' cert_118
  · exact node_98 deg sub'
  · exact good_sound (a := 1658) (b := 8581) sub' (by decide)
  · exact good_sound (a := 1146) (b := 8581) sub' (by decide)
  · exact good_sound (a := 3194) (b := 8581) sub' (by decide)
  · exact good_sound (a := 5242) (b := 8581) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 17530) (b := 8581) sub' (by decide)

private theorem node_87 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s87 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s87 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 9336) sub' (by decide)
  · exact good_sound (a := 6) (b := 9336) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_88 deg sub'
  · exact good_sound (a := 39) (b := 13336) sub' (by decide)
  · exact good_sound (a := 71) (b := 13336) sub' (by decide)
  · exact good_sound (a := 134) (b := 13336) sub' (by decide)
  · exact good_sound (a := 262) (b := 13336) sub' (by decide)
  · exact good_sound (a := 518) (b := 13336) sub' (by decide)
  · exact node_93 deg sub'
  · exact absurd (by decide) hn
  · exact sound deg 2 10 _ sub' cert_116
  · exact node_94 deg sub'
  · exact good_sound (a := 16390) (b := 13336) sub' (by decide)

private theorem node_86 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s86 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s86 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1083) (b := 26628) sub' (by decide)
  · exact sound deg 2 24 _ sub' cert_108
  · exact good_sound (a := 47) (b := 28688) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_109
  · exact good_sound (a := 63) (b := 24640) sub' (by decide)
  · exact good_sound (a := 1083) (b := 27012) sub' (by decide)
  · exact good_sound (a := 1083) (b := 26884) sub' (by decide)
  · exact good_sound (a := 1083) (b := 27140) sub' (by decide)
  · exact node_87 deg sub'
  · exact good_sound (a := 63) (b := 26624) sub' (by decide)
  · exact good_sound (a := 63) (b := 28672) sub' (by decide)
  · exact good_sound (a := 63) (b := 24576) sub' (by decide)
  · exact absurd rfl hne

private theorem node_85 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s85 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s85 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 9340) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 59) (b := 11268) sub' (by decide)
  · exact good_sound (a := 51) (b := 11268) sub' (by decide)
  · exact good_sound (a := 35) (b := 11268) sub' (by decide)
  · exact good_sound (a := 67) (b := 11268) sub' (by decide)
  · exact good_sound (a := 130) (b := 11268) sub' (by decide)
  · exact good_sound (a := 770) (b := 11268) sub' (by decide)
  · exact good_sound (a := 514) (b := 11268) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 25 _ sub' cert_107
  · exact good_sound (a := 4131) (b := 11268) sub' (by decide)
  · exact node_86 deg sub'
  · exact good_sound (a := 16386) (b := 11268) sub' (by decide)

private theorem node_84 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s84 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s84 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6167) (b := 9320) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9320) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9320) sub' (by decide)
  · exact good_sound (a := 5146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9320) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6294) (b := 9320) sub' (by decide)
  · exact good_sound (a := 6422) (b := 9320) sub' (by decide)
  · exact good_sound (a := 6678) (b := 9320) sub' (by decide)
  · exact good_sound (a := 5146) (b := 10629) sub' (by decide)
  · exact good_sound (a := 6166) (b := 9320) sub' (by decide)
  · exact absurd rfl hne
  · exact node_85 deg sub'
  · exact good_sound (a := 22550) (b := 9320) sub' (by decide)

private theorem node_78 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s78 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s78 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2055) (b := 13400) sub' (by decide)
  · exact good_sound (a := 2054) (b := 13400) sub' (by decide)
  · exact good_sound (a := 2054) (b := 13400) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2087) (b := 13400) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_97
  · exact good_sound (a := 2182) (b := 13400) sub' (by decide)
  · exact good_sound (a := 2310) (b := 13400) sub' (by decide)
  · exact good_sound (a := 2566) (b := 13400) sub' (by decide)
  · exact node_79 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 26 _ sub' cert_106
  · exact node_84 deg sub'
  · exact good_sound (a := 18438) (b := 13400) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 1067) (b := 14420) sub' (by decide)
  · exact node_47 deg sub'
  · exact good_sound (a := 47) (b := 12368) sub' (by decide)
  · exact node_56 deg sub'
  · exact good_sound (a := 63) (b := 8256) sub' (by decide)
  · exact good_sound (a := 1067) (b := 14804) sub' (by decide)
  · exact good_sound (a := 1067) (b := 14676) sub' (by decide)
  · exact good_sound (a := 1067) (b := 14932) sub' (by decide)
  · exact node_78 deg sub'
  · exact good_sound (a := 47) (b := 14416) sub' (by decide)
  · exact good_sound (a := 63) (b := 12352) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29140

theorem PEqualNP.Outside.L_lib_29140 :
  let N : List (List ℕ) := [[1, 7], [2, 10], [3, 11], [4, 5], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [3, 4], [5, 6], [0, 14], [0, 1]]
  ∀ M : List (List ℕ), M.length = 15 →
    (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 13 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29140.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
