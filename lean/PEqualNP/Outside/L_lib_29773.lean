import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29773

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [3, 10], [4, 5], [2, 4], [5, 11], [6, 12], [0, 14], [1, 8], [3, 9], [1, 3], [2, 3], [5, 6], [6, 13], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 3 ∧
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
  a.testBit 0 && b.testBit 3 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 3 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [0, 0, 1, 146, 146, 63, 146, 147, 148, 149, 74, 146, 122, 135, 0]), (9, [150, 0, 151, 0, 2, 152, 28, 150, 150, 0, 153, 34, 154, 155, 62]), (3, [3, 156, 0, 0, 0, 21, 157, 158, 159, 160, 161, 162, 26, 27, 163]), (10, [164, 164, 0, 0, 4, 165, 15, 166, 167, 168, 0, 16, 169, 170, 20]), (11, [171, 171, 5, 172, 172, 0, 0, 173, 174, 175, 171, 0, 176, 177, 14]), (13, [0, 178, 179, 179, 6, 179, 0, 180, 181, 182, 183, 13, 179, 0, 184]), (1, [185, 0, 7, 0, 10, 186, 187, 188, 189, 190, 0, 191, 192, 193, 194]), (2, [195, 195, 0, 196, 0, 0, 197, 198, 199, 200, 201, 202, 8, 9, 203]), (5, [204, 204, 205, 206, 206, 0, 0, 207, 208, 209, 210, 206, 0, 211, 212]), (12, [213, 213, 214, 215, 215, 215, 0, 216, 217, 218, 219, 215, 0, 0, 220]), (2, [201, 201, 0, 221, 0, 0, 222, 223, 224, 225, 226, 227, 11, 12, 228]), (5, [229, 229, 230, 230, 229, 0, 0, 231, 232, 233, 204, 234, 0, 235, 236]), (12, [237, 237, 238, 238, 237, 237, 0, 239, 240, 241, 213, 242, 0, 0, 243]), (2, [201, 201, 0, 196, 0, 0, 244, 245, 246, 247, 201, 248, 249, 250, 251]), (6, [0, 252, 253, 254, 254, 253, 0, 255, 256, 257, 258, 254, 253, 253, 0]), (13, [0, 178, 259, 259, 259, 259, 0, 260, 261, 262, 183, 259, 259, 0, 263]), (13, [0, 178, 264, 264, 264, 264, 0, 265, 266, 267, 183, 17, 264, 0, 268]), (2, [201, 201, 0, 269, 0, 0, 244, 245, 246, 247, 201, 270, 18, 19, 251]), (5, [271, 271, 272, 273, 273, 0, 0, 274, 275, 276, 271, 273, 0, 277, 278]), (11, [279, 279, 280, 281, 281, 0, 0, 282, 283, 284, 279, 0, 285, 286, 287]), (13, [0, 288, 289, 289, 289, 289, 0, 290, 291, 292, 288, 289, 289, 0, 288]), (11, [293, 22, 294, 172, 172, 0, 0, 173, 174, 175, 295, 0, 296, 297, 25]), (10, [164, 164, 0, 0, 171, 165, 23, 166, 167, 168, 0, 279, 169, 170, 24]), (13, [0, 178, 259, 259, 259, 259, 0, 260, 261, 262, 183, 259, 259, 0, 263]), (13, [0, 288, 289, 289, 289, 289, 0, 290, 291, 292, 288, 289, 289, 0, 288]), (6, [0, 252, 298, 299, 254, 299, 0, 300, 301, 302, 258, 254, 299, 299, 0]), (5, [303, 304, 305, 306, 303, 0, 0, 303, 303, 303, 307, 308, 0, 309, 310]), (12, [311, 312, 313, 314, 311, 311, 0, 311, 311, 311, 315, 316, 0, 0, 317]), (11, [29, 318, 319, 172, 172, 0, 0, 173, 174, 175, 320, 0, 32, 33, 321]), (10, [164, 164, 0, 0, 171, 165, 30, 166, 167, 168, 0, 279, 169, 170, 31]), (13, [0, 322, 259, 259, 259, 259, 0, 260, 261, 262, 323, 259, 259, 0, 263]), (13, [0, 324, 289, 289, 289, 289, 0, 290, 291, 292, 324, 289, 289, 0, 324])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 322, 325, 285, 285, 325, 0, 326, 327, 328, 323, 285, 285, 0, 324]), (13, [0, 322, 325, 286, 286, 325, 0, 329, 330, 331, 323, 286, 285, 0, 324]), (4, [35, 332, 333, 334, 0, 0, 335, 336, 337, 338, 339, 0, 60, 61, 340]), (1, [185, 0, 36, 0, 341, 342, 48, 188, 189, 190, 0, 49, 343, 193, 59]), (10, [164, 164, 0, 0, 344, 165, 37, 166, 167, 168, 0, 38, 169, 170, 47]), (13, [0, 345, 259, 259, 259, 259, 0, 260, 261, 262, 346, 259, 259, 0, 263]), (13, [0, 345, 264, 264, 264, 264, 0, 265, 266, 267, 346, 39, 264, 0, 268]), (3, [40, 347, 0, 0, 0, 348, 349, 350, 351, 352, 353, 348, 348, 348, 354]), (8, [355, 41, 356, 0, 357, 358, 359, 355, 0, 0, 360, 44, 361, 362, 363]), (11, [279, 279, 42, 364, 364, 0, 0, 365, 366, 367, 368, 0, 369, 370, 43]), (2, [195, 195, 0, 269, 0, 0, 197, 198, 371, 200, 201, 372, 373, 374, 203]), (6, [0, 375, 376, 377, 377, 376, 0, 378, 379, 380, 381, 377, 376, 376, 0]), (11, [279, 279, 45, 364, 364, 0, 0, 365, 366, 367, 368, 0, 369, 370, 46]), (2, [195, 195, 0, 269, 0, 0, 197, 198, 199, 200, 201, 372, 373, 374, 203]), (6, [0, 375, 376, 377, 377, 376, 0, 378, 379, 380, 381, 377, 376, 376, 0]), (13, [0, 382, 289, 289, 289, 289, 0, 290, 291, 292, 382, 289, 289, 0, 382]), (13, [0, 345, 187, 187, 187, 187, 0, 383, 384, 385, 386, 187, 187, 0, 387]), (13, [0, 345, 191, 191, 191, 191, 0, 388, 389, 390, 391, 50, 191, 0, 392]), (3, [51, 347, 0, 0, 0, 393, 349, 394, 395, 396, 397, 393, 393, 393, 354]), (10, [164, 164, 0, 0, 398, 165, 259, 166, 167, 168, 0, 52, 169, 170, 289]), (8, [355, 53, 356, 0, 357, 358, 359, 355, 0, 0, 360, 56, 361, 362, 363]), (11, [399, 399, 54, 172, 172, 0, 0, 173, 174, 175, 279, 0, 285, 286, 55]), (2, [201, 201, 0, 269, 0, 0, 244, 245, 400, 247, 201, 372, 373, 374, 251]), (6, [0, 375, 376, 254, 254, 376, 0, 255, 256, 257, 401, 254, 376, 376, 0]), (11, [399, 399, 57, 172, 172, 0, 0, 173, 174, 175, 279, 0, 285, 286, 58]), (2, [201, 201, 0, 269, 0, 0, 244, 245, 246, 247, 201, 372, 373, 374, 251]), (6, [0, 375, 376, 254, 254, 376, 0, 255, 256, 257, 401, 254, 376, 376, 0]), (13, [0, 382, 194, 194, 194, 194, 0, 402, 403, 404, 405, 194, 194, 0, 382]), (5, [406, 407, 408, 408, 408, 0, 0, 406, 406, 406, 409, 406, 0, 410, 411]), (12, [412, 413, 414, 414, 414, 414, 0, 412, 412, 412, 415, 412, 0, 0, 416]), (6, [0, 417, 418, 254, 254, 418, 0, 255, 256, 257, 419, 254, 418, 418, 0]), (2, [420, 420, 0, 64, 0, 0, 65, 421, 422, 423, 420, 68, 424, 425, 72])]
private def br_2 : List (Nat × List Nat) := [(9, [150, 0, 151, 0, 426, 427, 428, 150, 150, 0, 153, 429, 430, 155, 431]), (9, [150, 0, 151, 0, 432, 152, 66, 150, 150, 0, 153, 433, 154, 155, 67]), (13, [0, 322, 325, 244, 244, 244, 0, 434, 435, 436, 323, 244, 244, 0, 437]), (6, [0, 417, 418, 254, 254, 418, 0, 255, 256, 257, 419, 254, 418, 418, 0]), (11, [438, 438, 438, 172, 172, 0, 0, 173, 174, 175, 438, 0, 439, 440, 69]), (9, [150, 0, 441, 0, 442, 443, 321, 150, 150, 0, 444, 70, 445, 155, 71]), (6, [0, 375, 446, 254, 254, 447, 0, 255, 256, 257, 448, 254, 447, 447, 0]), (6, [0, 417, 418, 254, 254, 447, 0, 255, 256, 257, 419, 254, 447, 447, 0]), (9, [150, 0, 151, 0, 449, 450, 451, 150, 150, 0, 153, 452, 453, 155, 73]), (6, [0, 417, 418, 454, 454, 454, 0, 455, 456, 457, 419, 454, 454, 454, 0]), (1, [458, 0, 459, 0, 75, 460, 99, 461, 462, 463, 0, 101, 464, 465, 118]), (11, [466, 466, 76, 172, 466, 0, 0, 467, 468, 469, 88, 0, 470, 471, 97]), (3, [77, 87, 0, 0, 0, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481]), (9, [150, 0, 151, 0, 78, 482, 319, 150, 150, 0, 153, 86, 483, 155, 484]), (10, [485, 485, 0, 0, 79, 486, 487, 488, 489, 490, 0, 84, 491, 492, 493]), (13, [0, 178, 494, 494, 80, 494, 0, 495, 496, 497, 498, 83, 494, 0, 499]), (2, [201, 201, 0, 221, 0, 0, 500, 223, 224, 225, 226, 227, 81, 82, 501]), (5, [502, 502, 230, 230, 502, 0, 0, 503, 504, 505, 506, 507, 0, 508, 509]), (12, [510, 510, 238, 238, 510, 510, 0, 511, 512, 513, 514, 515, 0, 0, 516]), (2, [201, 201, 0, 221, 0, 0, 500, 223, 224, 225, 226, 227, 517, 518, 501]), (13, [0, 178, 494, 494, 264, 494, 0, 495, 496, 497, 498, 85, 494, 0, 499]), (2, [201, 201, 0, 221, 0, 0, 519, 223, 224, 225, 520, 227, 517, 518, 521]), (2, [372, 522, 0, 221, 0, 0, 500, 523, 524, 525, 226, 227, 373, 374, 501]), (9, [150, 0, 526, 0, 156, 527, 318, 150, 150, 0, 528, 347, 529, 155, 530]), (9, [150, 0, 531, 0, 89, 532, 320, 150, 150, 0, 153, 96, 533, 155, 534]), (3, [90, 156, 0, 0, 0, 295, 473, 474, 475, 476, 477, 535, 536, 537, 481]), (13, [0, 178, 494, 494, 91, 494, 0, 495, 496, 497, 498, 95, 494, 0, 499]), (10, [538, 538, 0, 0, 539, 92, 259, 540, 541, 542, 0, 543, 544, 545, 289]), (2, [201, 201, 0, 221, 0, 0, 500, 223, 224, 225, 226, 520, 93, 94, 501]), (5, [502, 502, 230, 230, 502, 0, 0, 503, 504, 505, 506, 507, 0, 508, 509]), (12, [510, 510, 238, 238, 510, 510, 0, 511, 512, 513, 514, 515, 0, 0, 516]), (2, [201, 201, 0, 221, 0, 0, 500, 223, 224, 225, 226, 520, 546, 547, 501])]
private def br_3 : List (Nat × List Nat) := [(2, [548, 522, 0, 221, 0, 0, 500, 549, 550, 551, 226, 520, 552, 553, 501]), (6, [0, 98, 554, 554, 254, 554, 0, 555, 556, 557, 558, 254, 554, 554, 0]), (9, [150, 0, 441, 0, 252, 443, 321, 150, 150, 0, 444, 375, 445, 155, 417]), (13, [0, 100, 187, 187, 187, 187, 0, 383, 384, 385, 386, 187, 187, 0, 559]), (9, [150, 0, 151, 0, 178, 152, 322, 150, 150, 0, 153, 345, 154, 155, 560]), (13, [0, 102, 191, 191, 191, 191, 0, 388, 389, 390, 391, 103, 191, 0, 561]), (9, [150, 0, 151, 0, 178, 152, 322, 150, 150, 0, 153, 345, 154, 155, 560]), (9, [150, 0, 151, 0, 104, 152, 325, 150, 150, 0, 153, 109, 154, 155, 562]), (4, [563, 105, 564, 334, 0, 0, 565, 336, 337, 338, 566, 0, 567, 568, 569]), (3, [106, 156, 0, 0, 0, 393, 570, 571, 572, 573, 397, 393, 393, 393, 574]), (2, [201, 201, 0, 575, 0, 0, 244, 245, 246, 247, 201, 270, 107, 108, 251]), (5, [576, 576, 577, 273, 273, 0, 0, 274, 275, 276, 578, 273, 0, 277, 579]), (11, [580, 580, 581, 281, 281, 0, 0, 282, 283, 284, 582, 0, 285, 286, 287]), (12, [110, 413, 583, 583, 583, 583, 0, 584, 585, 586, 587, 114, 0, 0, 588]), (2, [201, 201, 0, 575, 0, 0, 244, 245, 246, 247, 201, 111, 113, 589, 251]), (11, [580, 580, 590, 172, 172, 0, 0, 173, 174, 175, 548, 0, 285, 286, 112]), (6, [0, 375, 591, 592, 592, 447, 0, 593, 594, 595, 401, 592, 447, 596, 0]), (5, [576, 576, 577, 597, 597, 0, 0, 598, 599, 600, 578, 597, 0, 601, 579]), (2, [201, 201, 0, 575, 0, 0, 244, 245, 246, 247, 201, 115, 117, 602, 251]), (11, [580, 580, 590, 172, 172, 0, 0, 173, 174, 175, 548, 0, 285, 286, 116]), (6, [0, 375, 591, 254, 254, 447, 0, 255, 256, 257, 401, 254, 447, 447, 0]), (5, [576, 576, 577, 273, 273, 0, 0, 274, 275, 276, 578, 273, 0, 277, 579]), (6, [0, 119, 603, 603, 603, 603, 0, 604, 605, 606, 607, 603, 603, 603, 0]), (13, [0, 120, 194, 194, 194, 194, 0, 402, 403, 404, 405, 194, 194, 0, 121]), (9, [150, 0, 151, 0, 288, 152, 324, 150, 150, 0, 153, 382, 154, 155, 417]), (9, [150, 0, 151, 0, 288, 152, 324, 150, 150, 0, 153, 382, 154, 155, 417]), (5, [608, 608, 608, 123, 124, 0, 0, 609, 610, 611, 608, 126, 0, 612, 133]), (9, [150, 0, 151, 0, 306, 152, 613, 150, 150, 0, 153, 408, 614, 155, 615]), (2, [420, 420, 0, 125, 0, 0, 616, 421, 422, 423, 420, 617, 273, 425, 618]), (9, [150, 0, 151, 0, 619, 619, 613, 150, 150, 0, 153, 408, 614, 155, 615]), (2, [420, 420, 0, 127, 0, 0, 616, 421, 422, 423, 420, 128, 273, 425, 618]), (9, [150, 0, 151, 0, 426, 427, 613, 150, 150, 0, 153, 620, 614, 155, 615])]
private def br_4 : List (Nat × List Nat) := [(9, [150, 0, 151, 0, 270, 152, 613, 150, 150, 0, 153, 129, 614, 155, 615]), (4, [130, 621, 622, 334, 0, 0, 623, 336, 337, 338, 624, 0, 623, 623, 623]), (3, [131, 625, 0, 0, 0, 626, 627, 628, 629, 630, 631, 626, 627, 627, 627]), (11, [438, 438, 438, 172, 172, 0, 0, 173, 174, 175, 438, 0, 632, 440, 132]), (6, [0, 375, 446, 254, 254, 447, 0, 255, 256, 257, 448, 254, 447, 447, 0]), (9, [150, 0, 151, 0, 310, 152, 633, 150, 150, 0, 153, 411, 634, 155, 134]), (6, [0, 417, 418, 635, 635, 418, 0, 636, 637, 638, 419, 635, 639, 640, 0]), (9, [150, 0, 151, 0, 136, 152, 139, 150, 150, 0, 153, 140, 154, 155, 145]), (2, [420, 420, 0, 426, 0, 0, 432, 421, 422, 423, 420, 270, 137, 138, 449]), (5, [641, 641, 641, 273, 273, 0, 0, 642, 643, 644, 641, 273, 0, 645, 310]), (12, [646, 646, 646, 602, 602, 602, 0, 647, 648, 649, 646, 602, 0, 0, 317]), (12, [646, 646, 646, 650, 650, 646, 0, 651, 652, 653, 646, 650, 0, 0, 654]), (12, [646, 646, 646, 414, 414, 646, 0, 651, 652, 653, 646, 141, 0, 0, 416]), (2, [420, 420, 0, 429, 0, 0, 655, 421, 422, 423, 420, 142, 144, 602, 656]), (11, [438, 438, 438, 172, 172, 0, 0, 173, 174, 175, 438, 0, 657, 658, 143]), (6, [0, 375, 446, 254, 254, 447, 0, 255, 256, 257, 448, 254, 447, 447, 0]), (5, [641, 641, 641, 273, 273, 0, 0, 642, 643, 644, 641, 273, 0, 659, 411]), (6, [0, 417, 418, 254, 254, 418, 0, 255, 256, 257, 419, 254, 418, 418, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(13351, 18520), (13351, 19416), (13351, 19288), (13351, 19032), (897, 31870), (13221, 19546), (13217, 19550), (14245, 18522), (13185, 19582), (9089, 23678), (1009, 1034), (13233, 17482), (1143, 904), (1143, 776), (1143, 520), (1009, 1032), (13233, 19530), (1009, 17418), (1027, 30844), (13347, 18524), (1155, 30844), (1795, 30844), (1539, 30844), (13315, 18556), (9219, 22652), (3091, 28780), (1127, 2072), (1127, 2968), (1127, 2840), (1127, 2584), (15379, 16492), (11283, 20588)]
private def lf_1 : List (Nat × Nat) := [(3025, 13358), (3155, 12332), (3155, 13228), (3155, 13100), (3155, 12844), (3025, 13356), (3155, 28716), (3, 30844), (99, 2076), (67, 14396), (131, 30844), (771, 30844), (515, 30844), (2115, 12348), (4163, 2076), (8195, 22652), (16387, 14396), (7, 14392), (1139, 12), (71, 14392), (135, 14392), (775, 14392), (519, 14392), (1031, 14392), (2055, 12344), (16391, 14392), (1075, 28748), (3155, 44), (4167, 2104), (4167, 3000), (4167, 2872), (4167, 2616)]
private def lf_2 : List (Nat × Nat) := [(4167, 3128), (4167, 10296), (3155, 16428), (5171, 24652), (3155, 4140), (8199, 6200), (8199, 7096), (8199, 6968), (8199, 6712), (8199, 7224), (3155, 20524), (115, 12), (12339, 16460), (115, 908), (115, 780), (115, 524), (115, 1036), (115, 2060), (115, 16396), (51, 28748), (2131, 44), (179, 28748), (819, 28748), (563, 28748), (2099, 28748), (8243, 20556), (2131, 16428), (4147, 24652), (2131, 4140), (4275, 24652), (4915, 24652), (4659, 24652)]
private def lf_3 : List (Nat × Nat) := [(6195, 24652), (2131, 20524), (1095, 14392), (1159, 14392), (1799, 14392), (1543, 14392), (1139, 2060), (1139, 14348), (1139, 10252), (17415, 14392), (19345, 13422), (19475, 12396), (13351, 2136), (13351, 3032), (13351, 2904), (13351, 2648), (19345, 13420), (1091, 14396), (1091, 15292), (1091, 15164), (1091, 14908), (1091, 30780), (3139, 12348), (3139, 13244), (3139, 13116), (3139, 12860), (3139, 28732), (3139, 12), (13233, 19534), (3107, 28748), (3139, 60), (5191, 2104)]
private def lf_4 : List (Nat × Nat) := [(5191, 3000), (5191, 2872), (5191, 2616), (5191, 10296), (3139, 16444), (3075, 28796), (1009, 10252), (9223, 2072), (9223, 2968), (9223, 2840), (9223, 2584), (1127, 14360), (1127, 10264), (1009, 27662), (3025, 29742), (17411, 14396), (17411, 15292), (17411, 15164), (17411, 14908), (2961, 29806), (2965, 29802), (3989, 28778), (15249, 17518), (11153, 21614), (19345, 12396), (19479, 12392), (19479, 13288), (19479, 13160), (19479, 12904), (945, 29770), (3025, 1070), (949, 29770)]
private def lf_5 : List (Nat × Nat) := [(3025, 44), (1973, 28746), (2993, 29770), (9137, 21578), (3025, 17454), (5041, 25674), (3025, 5166), (5045, 25674), (3025, 4140), (6069, 24650), (7089, 25674), (3025, 21550), (961, 3102), (961, 2076), (961, 3100), (961, 19486), (961, 15422), (961, 15420), (961, 31806), (961, 14396), (1127, 15256), (1127, 15128), (1127, 14872), (1127, 11160), (1127, 11032), (1127, 10776), (3009, 1054), (3009, 28), (1127, 24), (15265, 17502), (1127, 920), (1127, 792)]
private def lf_6 : List (Nat × Nat) := [(1127, 536), (3009, 1052), (3009, 17438), (19, 28780), (12323, 18524), (12291, 18556), (1043, 28780), (3009, 13374), (3009, 13372), (3009, 1034), (23, 14376), (15265, 17482), (23, 15272), (23, 15144), (23, 14888), (23, 15400), (3009, 17418), (385, 31870), (12709, 19546), (401, 31854), (12705, 19550), (449, 14396), (13733, 18522), (12673, 19582), (8577, 23678), (16769, 14396), (103, 2072), (103, 2968), (103, 2840), (103, 2584), (103, 3096), (103, 14360)]
private def lf_7 : List (Nat × Nat) := [(103, 10264), (263, 14392), (2949, 29818), (15237, 17530), (11141, 21626), (19329, 13438), (19459, 12412), (12327, 2136), (12327, 3032), (12327, 2904), (12327, 2648), (12327, 3160), (3009, 29758), (67, 15292), (67, 15164), (67, 14908), (67, 15420), (67, 30780), (2115, 13244), (2115, 13116), (2115, 12860), (2115, 13372), (2115, 28732), (1047, 14376), (1047, 15272), (1047, 15144), (1047, 14888), (2115, 1032), (1043, 30828), (2051, 28796), (1287, 14392), (18435, 13436)]
private def lf_8 : List (Nat × Nat) := [(16387, 15292), (16387, 15164), (16387, 14908), (16387, 15420), (2977, 29790), (3009, 1086), (3009, 60), (3009, 1084), (11169, 21598), (3009, 17470), (7073, 25694), (3009, 5182), (3009, 4156), (3009, 5180), (3009, 21566), (17281, 15486), (17281, 14460), (17281, 15484), (1031, 30840), (1159, 30840), (1799, 30840), (1543, 30840), (13319, 18552), (9223, 22648), (1009, 12), (993, 12), (961, 12), (3009, 12), (5057, 12), (17281, 12), (13233, 17486), (15265, 17486)]
private def lf_9 : List (Nat × Nat) := [(1095, 15288), (1095, 15160), (1095, 14904), (1095, 30776), (3079, 28792), (15367, 16504), (11271, 20600), (997, 19482), (1009, 19470), (993, 19486), (2021, 18458), (5057, 19486), (19329, 12412), (19463, 12408), (19329, 13436), (1009, 17422), (993, 17422), (961, 17422), (3009, 17422), (5057, 17422), (17415, 14456), (17415, 15352), (17415, 15224), (17415, 14968), (3, 31868), (12327, 19544), (12323, 19548), (131, 31868), (771, 31868), (515, 31868), (12291, 19580), (8195, 23676)]
private def lf_10 : List (Nat × Nat) := [(2067, 29804), (2195, 29804), (2835, 29804), (2579, 29804), (14355, 17516), (10259, 21612), (2071, 29800), (12339, 17480), (115, 904), (115, 776), (115, 520), (115, 1032), (12339, 19528), (2071, 29768), (2071, 25672), (115, 17416), (993, 2076), (5057, 2076), (17281, 2076), (1027, 2076), (1123, 2076), (1091, 2076), (1155, 2076), (1795, 2076), (1539, 2076), (5187, 2076), (9219, 2076), (17411, 2076), (2131, 12332), (2131, 13228), (2131, 13100), (2131, 12844)]
private def lf_11 : List (Nat × Nat) := [(2131, 13356), (2131, 29740), (12339, 17484), (115, 17420), (51, 29772), (179, 29772), (819, 29772), (563, 29772), (2131, 1068), (2099, 29772), (8243, 21580), (2131, 17452), (4147, 25676), (4275, 25676), (4915, 25676), (4659, 25676), (2131, 5164), (6195, 25676), (2131, 21548), (115, 14348), (115, 10252), (12339, 19532), (115, 3084), (115, 19468), (3009, 1038), (115, 2956), (115, 2828), (115, 2572), (2965, 1034), (993, 3102), (3989, 10), (5057, 3102)]
private def lf_12 : List (Nat × Nat) := [(17281, 3102), (997, 3096), (993, 3100), (5057, 3100), (17281, 3100), (115, 3080), (3989, 28746), (3989, 24650), (1027, 14396), (3985, 28782), (1155, 14396), (1795, 14396), (1539, 14396), (3075, 12348), (16273, 16494), (12177, 20590), (115, 15372), (115, 11276), (3973, 28794), (115, 3980), (115, 3852), (115, 3596), (16261, 16506), (12165, 20602), (18451, 12396), (18451, 13292), (18451, 13164), (18451, 12908), (18451, 13420), (67, 31804), (17281, 15422), (2115, 29756)]
private def lf_13 : List (Nat × Nat) := [(17281, 14396), (913, 31854), (2115, 28), (14371, 17500), (2115, 1052), (13201, 19566), (9105, 23662), (2115, 17436), (14371, 17480), (1047, 904), (1047, 776), (1047, 520), (2115, 17416), (2115, 12), (2083, 29772), (2115, 60), (2115, 1084), (2115, 17468), (2051, 29820), (10247, 21624), (1009, 11276), (2115, 4156), (2115, 5052), (2115, 4924), (2115, 4668), (2115, 5180), (2115, 21564), (6179, 25676), (2055, 29816), (18435, 12412), (5159, 2136), (5159, 3032)]
private def lf_14 : List (Nat × Nat) := [(5159, 2904), (5159, 2648), (5159, 10328), (5127, 2104), (5127, 3000), (5127, 2872), (5127, 2616), (5127, 10296), (9223, 6200), (16387, 14460), (16387, 15356), (16387, 15228), (16387, 14972), (16387, 15484), (1063, 30808), (1191, 30808), (1831, 30808), (1575, 30808), (9255, 22616), (961, 2108), (5057, 2108), (17281, 2108), (1095, 2104), (3143, 56), (17415, 2104), (945, 12), (2977, 12), (2977, 1054), (2977, 28), (3111, 28760), (2977, 1052), (2977, 1034)]
private def lf_15 : List (Nat × Nat) := [(1047, 30824), (1047, 28744), (1047, 31720), (1047, 31592), (1047, 31336), (2977, 1032), (15233, 17534), (961, 19518), (5057, 19518), (17447, 2136), (17447, 3032), (17447, 2904), (17447, 2648), (17447, 14424), (17447, 10328), (1063, 26712), (1191, 26712), (1831, 26712), (1575, 26712), (9137, 21582), (5159, 26712), (9223, 7096), (9223, 6968), (9223, 6712), (961, 6204), (5287, 26712), (5927, 26712), (5671, 26712), (961, 23614), (1095, 6200), (17415, 6200), (1127, 6168)]
private def lf_16 : List (Nat × Nat) := [(11137, 21630), (11169, 21582)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 146 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 146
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

private def g_s1 : Graph := extend g_0 14 2

private def g_s2 : Graph := extend g_s1 9 4

private def g_s3 : Graph := extend g_s2 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 4 (extend g_s3 10 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 15 (extend g_s3 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 4 16 (extend g_s3 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 20 (extend g_s3 10 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 30844) sub' (by decide)
  · exact good_sound (a := 1027) (b := 30844) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 4 _ sub' cert_0
  · exact good_sound (a := 13347) (b := 18524) sub' (by decide)
  · exact sound deg 2 15 _ sub' cert_1
  · exact good_sound (a := 1155) (b := 30844) sub' (by decide)
  · exact good_sound (a := 1795) (b := 30844) sub' (by decide)
  · exact good_sound (a := 1539) (b := 30844) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 16 _ sub' cert_2
  · exact good_sound (a := 13315) (b := 18556) sub' (by decide)
  · exact good_sound (a := 9219) (b := 22652) sub' (by decide)
  · exact sound deg 2 20 _ sub' cert_3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 21 (extend g_s2 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 26 (extend g_s2 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 27 (extend g_s2 3 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 1009) (b := 1034) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 21 _ sub' cert_4
  · exact good_sound (a := 13233) (b := 17482) sub' (by decide)
  · exact good_sound (a := 1143) (b := 904) sub' (by decide)
  · exact good_sound (a := 1143) (b := 776) sub' (by decide)
  · exact good_sound (a := 1143) (b := 520) sub' (by decide)
  · exact good_sound (a := 1009) (b := 1032) sub' (by decide)
  · exact good_sound (a := 13233) (b := 19530) sub' (by decide)
  · exact sound deg 2 26 _ sub' cert_5
  · exact sound deg 2 27 _ sub' cert_6
  · exact good_sound (a := 1009) (b := 17418) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 28 (extend g_s1 9 6) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s1 9 11

private def g_s5 : Graph := extend g_s4 4 0

private def g_s6 : Graph := extend g_s5 1 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 37 (extend g_s6 10 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 38 (extend g_s6 10 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 47 (extend g_s6 10 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 30844) sub' (by decide)
  · exact good_sound (a := 1027) (b := 30844) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1043) (b := 28780) sub' (by decide)
  · exact good_sound (a := 13347) (b := 18524) sub' (by decide)
  · exact sound deg 2 37 _ sub' cert_8
  · exact good_sound (a := 1155) (b := 30844) sub' (by decide)
  · exact good_sound (a := 1795) (b := 30844) sub' (by decide)
  · exact good_sound (a := 1539) (b := 30844) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 38 _ sub' cert_9
  · exact good_sound (a := 13315) (b := 18556) sub' (by decide)
  · exact good_sound (a := 9219) (b := 22652) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 48 (extend g_s5 1 6) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s5 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 50 (extend g_s7 13 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3009) (b := 13374) sub' (by decide)
  · exact good_sound (a := 2115) (b := 12348) sub' (by decide)
  · exact good_sound (a := 2115) (b := 12348) sub' (by decide)
  · exact good_sound (a := 2115) (b := 12348) sub' (by decide)
  · exact good_sound (a := 2115) (b := 12348) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2115) (b := 13244) sub' (by decide)
  · exact good_sound (a := 2115) (b := 13116) sub' (by decide)
  · exact good_sound (a := 2115) (b := 12860) sub' (by decide)
  · exact good_sound (a := 2115) (b := 13372) sub' (by decide)
  · exact sound deg 6 50 _ sub' cert_12
  · exact good_sound (a := 2115) (b := 12348) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2115) (b := 28732) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 59 (extend g_s5 1 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 30844) sub' (by decide)
  · exact absurd rfl hne
  · exact node_6 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 19) (b := 28780) sub' (by decide)
  · exact good_sound (a := 12323) (b := 18524) sub' (by decide)
  · exact sound deg 2 48 _ sub' cert_11
  · exact good_sound (a := 131) (b := 30844) sub' (by decide)
  · exact good_sound (a := 771) (b := 30844) sub' (by decide)
  · exact good_sound (a := 515) (b := 30844) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 12291) (b := 18556) sub' (by decide)
  · exact good_sound (a := 8195) (b := 22652) sub' (by decide)
  · exact sound deg 2 59 _ sub' cert_13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 60 (extend g_s4 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 61 (extend g_s4 4 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 3009) (b := 1054) sub' (by decide)
  · exact good_sound (a := 3009) (b := 28) sub' (by decide)
  · exact good_sound (a := 1127) (b := 24) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 15265) (b := 17502) sub' (by decide)
  · exact good_sound (a := 1127) (b := 920) sub' (by decide)
  · exact good_sound (a := 1127) (b := 792) sub' (by decide)
  · exact good_sound (a := 1127) (b := 536) sub' (by decide)
  · exact good_sound (a := 3009) (b := 1052) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 60 _ sub' cert_14
  · exact sound deg 2 61 _ sub' cert_15
  · exact good_sound (a := 3009) (b := 17438) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 62 (extend g_s1 9 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 13221) (b := 19546) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 13217) (b := 19550) sub' (by decide)
  · exact sound deg 4 28 _ sub' cert_7
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14245) (b := 18522) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 13185) (b := 19582) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact sound deg 2 62 _ sub' cert_16

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 5 63 (extend g_0 14 5) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_0 14 10

private def g_s9 : Graph := extend g_s8 1 4

private def g_s10 : Graph := extend g_s9 11 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 77 (extend g_s10 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 87 (extend g_s10 3 1) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 77 _ sub' cert_18
  · exact sound deg 2 87 _ sub' cert_19
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2071) (b := 29800) sub' (by decide)
  · exact good_sound (a := 12339) (b := 17480) sub' (by decide)
  · exact good_sound (a := 115) (b := 904) sub' (by decide)
  · exact good_sound (a := 115) (b := 776) sub' (by decide)
  · exact good_sound (a := 115) (b := 520) sub' (by decide)
  · exact good_sound (a := 115) (b := 1032) sub' (by decide)
  · exact good_sound (a := 12339) (b := 19528) sub' (by decide)
  · exact good_sound (a := 2071) (b := 29768) sub' (by decide)
  · exact good_sound (a := 2071) (b := 25672) sub' (by decide)
  · exact good_sound (a := 115) (b := 17416) sub' (by decide)

private def g_s11 : Graph := extend g_s9 11 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 89 (extend g_s11 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 96 (extend g_s11 9 11) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 997) (b := 3096) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 89 _ sub' cert_20
  · exact good_sound (a := 993) (b := 3100) sub' (by decide)
  · exact good_sound (a := 961) (b := 3100) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact good_sound (a := 897) (b := 31870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 14245) (b := 18522) sub' (by decide)
  · exact sound deg 2 96 _ sub' cert_21
  · exact good_sound (a := 5057) (b := 3100) sub' (by decide)
  · exact good_sound (a := 9089) (b := 23678) sub' (by decide)
  · exact good_sound (a := 17281) (b := 3100) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 97 (extend g_s9 11 14) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2067) (b := 29804) sub' (by decide)
  · exact good_sound (a := 2067) (b := 29804) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 1127) (b := 2072) sub' (by decide)
  · exact good_sound (a := 2067) (b := 29804) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2195) (b := 29804) sub' (by decide)
  · exact good_sound (a := 2835) (b := 29804) sub' (by decide)
  · exact good_sound (a := 2579) (b := 29804) sub' (by decide)
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 14355) (b := 17516) sub' (by decide)
  · exact good_sound (a := 10259) (b := 21612) sub' (by decide)
  · exact sound deg 3 97 _ sub' cert_22

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 3 99 (extend g_s8 1 6) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s8 1 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 102 (extend g_s12 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 6 103 (extend g_s12 13 11) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 2 102 _ sub' cert_24
  · exact good_sound (a := 2115) (b := 12348) sub' (by decide)
  · exact good_sound (a := 2115) (b := 12348) sub' (by decide)
  · exact good_sound (a := 2115) (b := 12348) sub' (by decide)
  · exact good_sound (a := 2115) (b := 12348) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2115) (b := 13244) sub' (by decide)
  · exact good_sound (a := 2115) (b := 13116) sub' (by decide)
  · exact good_sound (a := 2115) (b := 12860) sub' (by decide)
  · exact good_sound (a := 2115) (b := 13372) sub' (by decide)
  · exact sound deg 6 103 _ sub' cert_25
  · exact good_sound (a := 2115) (b := 12348) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2115) (b := 29756) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 4 118 (extend g_s8 1 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 31868) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12327) (b := 19544) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 12323) (b := 19548) sub' (by decide)
  · exact sound deg 3 99 _ sub' cert_23
  · exact good_sound (a := 131) (b := 31868) sub' (by decide)
  · exact good_sound (a := 771) (b := 31868) sub' (by decide)
  · exact good_sound (a := 515) (b := 31868) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_12 deg sub'
  · exact good_sound (a := 12291) (b := 19580) sub' (by decide)
  · exact good_sound (a := 8195) (b := 23676) sub' (by decide)
  · exact sound deg 4 118 _ sub' cert_26

private def g_s13 : Graph := extend g_0 14 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 123 (extend g_s13 5 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 3 124 (extend g_s13 5 4) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 5 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 127 (extend g_s14 2 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 6 128 (extend g_s14 2 11) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1031) (b := 30840) sub' (by decide)
  · exact good_sound (a := 1031) (b := 30840) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 127 _ sub' cert_29
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1095) (b := 2104) sub' (by decide)
  · exact good_sound (a := 1159) (b := 30840) sub' (by decide)
  · exact good_sound (a := 1799) (b := 30840) sub' (by decide)
  · exact good_sound (a := 1543) (b := 30840) sub' (by decide)
  · exact good_sound (a := 1031) (b := 30840) sub' (by decide)
  · exact sound deg 6 128 _ sub' cert_30
  · exact good_sound (a := 5191) (b := 2104) sub' (by decide)
  · exact good_sound (a := 9223) (b := 22648) sub' (by decide)
  · exact good_sound (a := 17415) (b := 2104) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 133 (extend g_s13 5 14) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1063) (b := 30808) sub' (by decide)
  · exact good_sound (a := 1063) (b := 30808) sub' (by decide)
  · exact good_sound (a := 1063) (b := 30808) sub' (by decide)
  · exact sound deg 2 123 _ sub' cert_27
  · exact sound deg 3 124 _ sub' cert_28
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1191) (b := 30808) sub' (by decide)
  · exact good_sound (a := 1831) (b := 30808) sub' (by decide)
  · exact good_sound (a := 1575) (b := 30808) sub' (by decide)
  · exact good_sound (a := 1063) (b := 30808) sub' (by decide)
  · exact node_14 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 9255) (b := 22616) sub' (by decide)
  · exact sound deg 3 133 _ sub' cert_31

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 6 135 (extend g_0 14 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 13351) (b := 18520) sub' (by decide)
  · exact good_sound (a := 13351) (b := 18520) sub' (by decide)
  · exact sound deg 5 63 _ sub' cert_17
  · exact good_sound (a := 13351) (b := 18520) sub' (by decide)
  · exact good_sound (a := 13351) (b := 19416) sub' (by decide)
  · exact good_sound (a := 13351) (b := 19288) sub' (by decide)
  · exact good_sound (a := 13351) (b := 19032) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 13351) (b := 18520) sub' (by decide)
  · exact node_13 deg sub'
  · exact sound deg 6 135 _ sub' cert_32
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29773

theorem PEqualNP.Outside.L_lib_29773 : let N : List (List ℕ) := [[1, 7], [3, 10], [4, 5], [2, 4], [5, 11], [6, 12], [0, 14], [1, 8], [3, 9], [1, 3], [2, 3], [5, 6], [6, 13], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 3 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29773.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
