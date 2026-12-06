import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30331

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 12], [5, 13], [0, 6], [0, 15], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [5, 14], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 8 ∧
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
  a.testBit 0 && b.testBit 8 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(14, [1, 19, 153, 51, 153, 0, 0, 154, 153, 68, 93, 153, 118, 153, 0, 146]), (7, [155, 0, 156, 157, 158, 159, 2, 0, 0, 160, 161, 162, 163, 164, 165, 18]), (5, [0, 166, 166, 166, 166, 0, 0, 3, 166, 166, 166, 166, 166, 166, 166, 167]), (0, [0, 0, 168, 169, 170, 171, 172, 0, 4, 173, 174, 175, 176, 177, 178, 179]), (12, [180, 180, 181, 180, 0, 0, 182, 5, 181, 180, 180, 181, 0, 183, 184, 185]), (3, [186, 186, 187, 0, 0, 6, 188, 12, 187, 186, 186, 187, 0, 189, 190, 191]), (10, [192, 192, 0, 0, 193, 194, 195, 7, 196, 192, 0, 197, 198, 199, 200, 201]), (9, [202, 202, 0, 8, 203, 204, 205, 10, 206, 0, 0, 207, 208, 209, 210, 211]), (15, [0, 0, 212, 213, 212, 214, 212, 215, 212, 9, 216, 212, 217, 212, 212, 0]), (1, [218, 0, 0, 219, 220, 221, 222, 223, 224, 0, 225, 226, 227, 228, 229, 230]), (15, [0, 0, 231, 231, 231, 231, 231, 232, 231, 11, 233, 231, 231, 231, 231, 0]), (1, [218, 0, 0, 219, 220, 221, 222, 223, 224, 0, 225, 226, 227, 228, 229, 230]), (10, [192, 192, 0, 0, 193, 194, 195, 13, 196, 192, 0, 197, 234, 199, 200, 201]), (9, [202, 202, 0, 14, 203, 204, 205, 16, 206, 0, 0, 207, 235, 209, 210, 211]), (15, [0, 0, 236, 213, 236, 236, 236, 237, 236, 15, 238, 236, 239, 236, 236, 0]), (1, [218, 0, 0, 240, 220, 221, 222, 223, 224, 0, 225, 226, 227, 228, 229, 230]), (15, [0, 0, 231, 231, 231, 231, 231, 241, 231, 17, 233, 231, 231, 231, 231, 0]), (1, [218, 0, 0, 240, 220, 221, 222, 223, 224, 0, 225, 226, 227, 228, 229, 230]), (6, [0, 242, 243, 242, 243, 242, 0, 244, 243, 242, 242, 243, 242, 243, 243, 0]), (15, [0, 0, 245, 20, 245, 24, 245, 241, 245, 36, 40, 245, 44, 245, 245, 0]), (10, [246, 246, 0, 0, 247, 248, 21, 213, 22, 246, 0, 249, 250, 251, 252, 23]), (7, [155, 0, 253, 254, 255, 159, 256, 0, 0, 257, 258, 259, 163, 260, 261, 262]), (7, [155, 0, 263, 264, 265, 159, 256, 0, 0, 160, 161, 266, 163, 267, 268, 262]), (7, [155, 0, 269, 270, 271, 159, 272, 0, 0, 273, 274, 275, 163, 276, 277, 262]), (7, [155, 0, 25, 157, 28, 159, 256, 0, 0, 160, 161, 29, 163, 34, 35, 262]), (10, [246, 246, 0, 0, 247, 26, 253, 213, 263, 246, 0, 249, 27, 251, 252, 269]), (12, [278, 278, 279, 279, 0, 0, 280, 194, 279, 278, 278, 279, 0, 281, 282, 283]), (3, [284, 284, 285, 0, 0, 286, 286, 287, 285, 284, 284, 285, 0, 288, 289, 286]), (12, [278, 278, 290, 278, 0, 0, 291, 292, 290, 278, 278, 290, 0, 281, 282, 293]), (2, [30, 294, 0, 0, 295, 296, 296, 297, 298, 294, 294, 0, 299, 300, 301, 296]), (8, [31, 0, 0, 302, 303, 304, 304, 305, 0, 306, 307, 308, 309, 310, 311, 304]), (12, [278, 278, 312, 278, 0, 0, 313, 292, 312, 278, 278, 32, 0, 281, 282, 314])]
private def br_1 : List (Nat × List Nat) := [(10, [246, 246, 0, 0, 315, 279, 316, 213, 317, 246, 0, 249, 33, 318, 252, 319]), (3, [284, 284, 285, 0, 0, 286, 286, 287, 285, 284, 284, 285, 0, 288, 289, 286]), (12, [278, 278, 320, 278, 0, 0, 321, 292, 320, 278, 278, 320, 0, 281, 282, 322]), (12, [278, 278, 323, 278, 0, 0, 324, 292, 323, 278, 278, 323, 0, 281, 282, 325]), (1, [326, 0, 0, 327, 328, 329, 37, 223, 38, 0, 330, 331, 332, 333, 334, 39]), (7, [155, 0, 335, 336, 337, 159, 256, 0, 0, 338, 339, 340, 163, 341, 342, 262]), (7, [155, 0, 343, 344, 345, 159, 256, 0, 0, 346, 347, 348, 163, 349, 350, 262]), (7, [155, 0, 351, 352, 353, 159, 272, 0, 0, 354, 355, 356, 163, 357, 358, 262]), (9, [359, 359, 0, 360, 361, 362, 41, 233, 42, 0, 0, 363, 364, 365, 366, 43]), (7, [155, 0, 367, 368, 369, 159, 256, 0, 0, 370, 371, 372, 163, 373, 374, 262]), (7, [155, 0, 375, 376, 377, 159, 256, 0, 0, 160, 378, 379, 163, 380, 381, 262]), (7, [155, 0, 382, 383, 384, 159, 272, 0, 0, 385, 386, 387, 163, 388, 389, 262]), (10, [246, 246, 0, 0, 247, 248, 45, 213, 46, 246, 0, 249, 47, 251, 252, 50]), (7, [155, 0, 253, 254, 255, 159, 256, 0, 0, 257, 258, 259, 163, 260, 261, 262]), (7, [155, 0, 263, 264, 265, 159, 256, 0, 0, 160, 161, 266, 163, 267, 268, 262]), (3, [390, 390, 285, 0, 0, 391, 48, 392, 285, 390, 390, 285, 0, 393, 394, 49]), (7, [155, 0, 395, 396, 397, 159, 256, 0, 0, 398, 399, 400, 163, 401, 402, 262]), (7, [155, 0, 403, 404, 405, 159, 272, 0, 0, 406, 407, 408, 163, 409, 410, 262]), (7, [155, 0, 269, 270, 271, 159, 272, 0, 0, 273, 274, 275, 163, 276, 277, 262]), (7, [155, 0, 52, 157, 53, 159, 256, 0, 0, 160, 161, 57, 163, 66, 67, 262]), (10, [411, 411, 0, 0, 412, 413, 414, 415, 263, 411, 0, 416, 417, 418, 419, 420]), (11, [54, 421, 422, 0, 0, 423, 424, 425, 422, 421, 421, 0, 426, 427, 428, 429]), (10, [411, 411, 0, 0, 55, 413, 414, 415, 265, 411, 0, 430, 417, 431, 432, 420]), (12, [56, 290, 315, 315, 0, 0, 291, 193, 315, 290, 290, 315, 0, 433, 434, 293]), (5, [0, 435, 436, 437, 436, 0, 0, 180, 436, 435, 435, 436, 437, 436, 436, 438]), (2, [58, 294, 0, 0, 295, 439, 440, 297, 298, 294, 294, 0, 441, 300, 301, 442]), (10, [411, 411, 0, 0, 443, 413, 414, 415, 266, 411, 0, 59, 417, 444, 445, 420]), (9, [446, 446, 0, 60, 447, 448, 449, 450, 379, 0, 0, 63, 451, 452, 453, 454]), (11, [430, 430, 455, 0, 0, 456, 457, 458, 455, 430, 459, 0, 460, 61, 62, 461]), (4, [462, 463, 464, 465, 0, 0, 466, 467, 464, 468, 469, 464, 465, 0, 470, 471]), (13, [472, 473, 474, 475, 474, 0, 476, 477, 474, 478, 479, 474, 475, 0, 0, 480]), (11, [481, 481, 422, 0, 0, 456, 457, 425, 422, 481, 430, 0, 460, 64, 65, 461])]
private def br_2 : List (Nat × List Nat) := [(4, [462, 463, 482, 465, 0, 0, 466, 483, 482, 484, 485, 482, 465, 0, 470, 471]), (13, [472, 473, 486, 475, 486, 0, 476, 487, 486, 488, 489, 486, 475, 0, 0, 480]), (12, [490, 320, 320, 320, 0, 0, 321, 490, 320, 320, 320, 320, 0, 490, 491, 322]), (12, [492, 323, 323, 323, 0, 0, 324, 492, 323, 323, 323, 323, 0, 490, 492, 325]), (1, [493, 0, 0, 494, 69, 495, 496, 497, 75, 0, 498, 76, 499, 88, 91, 500]), (7, [155, 0, 501, 157, 70, 159, 256, 0, 0, 502, 503, 504, 163, 73, 74, 262]), (11, [71, 421, 505, 0, 0, 506, 424, 507, 505, 508, 509, 0, 510, 511, 512, 429]), (12, [72, 290, 513, 513, 0, 0, 291, 514, 513, 515, 516, 513, 0, 517, 518, 293]), (5, [0, 435, 519, 519, 436, 0, 0, 520, 519, 521, 522, 519, 519, 436, 436, 438]), (11, [523, 524, 505, 0, 0, 506, 525, 526, 505, 508, 509, 0, 510, 511, 512, 527]), (11, [528, 529, 505, 0, 0, 506, 530, 531, 505, 508, 509, 0, 510, 511, 512, 532]), (7, [155, 0, 343, 344, 345, 159, 256, 0, 0, 346, 347, 348, 163, 349, 350, 262]), (7, [155, 0, 533, 157, 77, 159, 256, 0, 0, 534, 535, 78, 163, 86, 87, 262]), (2, [536, 537, 0, 0, 538, 539, 540, 297, 298, 541, 542, 0, 543, 544, 545, 546]), (2, [79, 294, 0, 0, 538, 547, 440, 297, 298, 541, 542, 0, 548, 544, 545, 442]), (0, [0, 0, 549, 169, 550, 171, 551, 0, 80, 552, 553, 83, 176, 554, 555, 556]), (10, [557, 266, 0, 0, 443, 81, 259, 557, 266, 266, 0, 557, 82, 444, 445, 275]), (12, [558, 312, 279, 279, 0, 0, 313, 194, 279, 559, 560, 279, 0, 561, 562, 314]), (3, [563, 564, 285, 0, 0, 565, 400, 234, 285, 566, 567, 285, 0, 568, 569, 408]), (10, [557, 266, 0, 0, 443, 84, 259, 557, 266, 266, 0, 557, 85, 444, 445, 275]), (12, [558, 312, 279, 279, 0, 0, 313, 194, 279, 559, 560, 279, 0, 561, 562, 314]), (3, [563, 564, 285, 0, 0, 565, 400, 234, 285, 566, 567, 285, 0, 568, 569, 408]), (2, [570, 571, 0, 0, 538, 539, 572, 297, 298, 541, 542, 0, 543, 544, 545, 573]), (2, [574, 575, 0, 0, 538, 539, 576, 297, 298, 541, 542, 0, 543, 544, 545, 577]), (7, [155, 0, 578, 579, 580, 159, 256, 0, 0, 581, 582, 583, 163, 89, 90, 262]), (12, [584, 320, 585, 585, 0, 0, 321, 586, 585, 587, 588, 585, 0, 584, 589, 322]), (4, [590, 591, 482, 592, 0, 0, 593, 483, 482, 594, 595, 482, 592, 0, 596, 597]), (7, [155, 0, 598, 599, 600, 159, 256, 0, 0, 601, 602, 603, 163, 604, 92, 262]), (12, [605, 323, 606, 606, 0, 0, 324, 607, 606, 608, 609, 606, 0, 584, 605, 325]), (7, [155, 0, 94, 157, 95, 159, 256, 0, 0, 160, 161, 99, 163, 116, 117, 262]), (9, [610, 610, 0, 611, 612, 613, 614, 615, 375, 0, 0, 616, 617, 618, 619, 620]), (11, [96, 421, 422, 0, 0, 621, 424, 425, 422, 421, 421, 0, 622, 427, 428, 429])]
private def br_3 : List (Nat × List Nat) := [(9, [610, 610, 0, 611, 97, 613, 614, 615, 377, 0, 0, 623, 617, 624, 625, 620]), (12, [98, 290, 626, 626, 0, 0, 291, 203, 626, 290, 627, 626, 0, 628, 629, 293]), (5, [0, 435, 630, 630, 436, 0, 0, 631, 630, 435, 632, 630, 630, 436, 436, 438]), (2, [100, 294, 0, 0, 295, 633, 440, 297, 298, 294, 294, 0, 634, 300, 301, 442]), (9, [610, 610, 0, 611, 447, 613, 614, 615, 379, 0, 0, 101, 617, 452, 453, 620]), (0, [0, 0, 549, 169, 635, 171, 551, 0, 102, 173, 636, 109, 176, 637, 638, 556]), (1, [639, 0, 0, 640, 504, 641, 642, 643, 348, 0, 103, 106, 644, 583, 603, 645]), (10, [646, 266, 0, 0, 443, 104, 259, 646, 266, 266, 0, 646, 105, 444, 445, 275]), (12, [558, 312, 279, 279, 0, 0, 313, 194, 279, 647, 648, 279, 0, 649, 650, 314]), (3, [563, 564, 285, 0, 0, 565, 400, 234, 285, 651, 652, 285, 0, 653, 654, 408]), (10, [646, 266, 0, 0, 443, 107, 259, 646, 266, 266, 0, 646, 108, 444, 445, 275]), (12, [558, 312, 279, 279, 0, 0, 313, 194, 279, 559, 648, 279, 0, 649, 650, 314]), (3, [563, 564, 285, 0, 0, 565, 400, 234, 285, 566, 652, 285, 0, 653, 654, 408]), (1, [639, 0, 0, 640, 504, 641, 642, 643, 348, 0, 110, 113, 644, 583, 603, 645]), (10, [646, 266, 0, 0, 443, 111, 259, 646, 266, 266, 0, 646, 112, 444, 445, 275]), (12, [558, 312, 279, 279, 0, 0, 313, 194, 279, 647, 648, 279, 0, 649, 650, 314]), (3, [563, 564, 285, 0, 0, 565, 400, 234, 285, 651, 652, 285, 0, 653, 654, 408]), (10, [646, 266, 0, 0, 443, 114, 259, 646, 266, 266, 0, 646, 115, 444, 445, 275]), (12, [558, 312, 279, 279, 0, 0, 313, 194, 279, 559, 648, 279, 0, 649, 650, 314]), (3, [563, 564, 285, 0, 0, 565, 400, 234, 285, 566, 652, 285, 0, 653, 654, 408]), (12, [655, 320, 320, 320, 0, 0, 321, 655, 320, 320, 320, 320, 0, 655, 491, 322]), (12, [656, 323, 323, 323, 0, 0, 324, 656, 323, 323, 323, 323, 0, 655, 656, 325]), (3, [657, 657, 119, 0, 0, 658, 659, 660, 121, 657, 657, 122, 0, 141, 144, 661]), (7, [155, 0, 120, 157, 662, 159, 256, 0, 0, 160, 161, 564, 163, 663, 664, 262]), (10, [411, 411, 0, 0, 665, 413, 414, 415, 666, 411, 0, 667, 285, 668, 669, 420]), (7, [155, 0, 670, 157, 662, 159, 256, 0, 0, 160, 161, 564, 163, 663, 664, 262]), (10, [411, 411, 0, 0, 665, 413, 414, 415, 123, 411, 0, 124, 285, 668, 669, 420]), (7, [155, 0, 671, 672, 662, 159, 256, 0, 0, 160, 161, 672, 163, 663, 664, 262]), (7, [155, 0, 416, 157, 662, 159, 256, 0, 0, 160, 161, 125, 163, 663, 664, 262]), (2, [126, 673, 0, 0, 674, 675, 676, 677, 678, 673, 673, 0, 674, 674, 674, 679]), (0, [0, 0, 549, 169, 680, 171, 551, 0, 127, 173, 174, 134, 176, 681, 682, 556]), (9, [446, 446, 0, 128, 683, 448, 449, 450, 684, 0, 0, 131, 685, 686, 687, 454])]
private def br_4 : List (Nat × List Nat) := [(11, [430, 430, 455, 0, 0, 456, 457, 458, 455, 430, 459, 0, 688, 129, 130, 461]), (4, [462, 463, 464, 465, 0, 0, 466, 467, 464, 468, 469, 464, 465, 0, 470, 471]), (12, [689, 312, 690, 691, 0, 0, 313, 692, 690, 312, 693, 690, 0, 694, 690, 314]), (11, [481, 481, 422, 0, 0, 456, 457, 425, 422, 481, 430, 0, 688, 132, 133, 461]), (4, [462, 463, 482, 465, 0, 0, 466, 483, 482, 484, 485, 482, 465, 0, 470, 471]), (12, [689, 312, 695, 691, 0, 0, 313, 696, 695, 312, 648, 695, 0, 697, 695, 314]), (9, [446, 446, 0, 135, 683, 448, 449, 450, 684, 0, 0, 138, 685, 686, 687, 454]), (11, [698, 430, 455, 0, 0, 456, 457, 458, 455, 430, 459, 0, 688, 136, 137, 461]), (4, [462, 463, 464, 465, 0, 0, 466, 467, 464, 468, 469, 464, 465, 0, 470, 471]), (12, [689, 312, 690, 691, 0, 0, 313, 692, 690, 312, 693, 690, 0, 694, 690, 314]), (11, [698, 481, 422, 0, 0, 456, 457, 425, 422, 481, 430, 0, 688, 139, 140, 461]), (4, [462, 463, 482, 465, 0, 0, 466, 483, 482, 484, 485, 482, 465, 0, 470, 471]), (12, [689, 312, 695, 691, 0, 0, 313, 696, 695, 312, 648, 695, 0, 697, 695, 314]), (7, [155, 0, 699, 157, 700, 159, 256, 0, 0, 160, 161, 701, 163, 142, 143, 262]), (12, [702, 320, 320, 320, 0, 0, 321, 702, 320, 320, 320, 320, 0, 702, 491, 322]), (4, [703, 591, 482, 591, 0, 0, 593, 483, 482, 591, 591, 482, 704, 0, 705, 597]), (7, [155, 0, 706, 157, 707, 159, 256, 0, 0, 160, 161, 708, 163, 709, 145, 262]), (12, [710, 323, 323, 323, 0, 0, 324, 710, 323, 323, 323, 323, 0, 702, 710, 325]), (6, [0, 147, 243, 148, 243, 149, 0, 244, 243, 150, 151, 243, 152, 243, 243, 0]), (7, [155, 0, 711, 157, 712, 159, 272, 0, 0, 160, 161, 713, 163, 714, 715, 242]), (7, [155, 0, 711, 157, 712, 159, 272, 0, 0, 160, 161, 713, 163, 714, 715, 242]), (7, [155, 0, 711, 157, 712, 159, 272, 0, 0, 160, 161, 713, 163, 714, 715, 242]), (7, [155, 0, 711, 157, 712, 159, 272, 0, 0, 160, 161, 713, 163, 714, 715, 242]), (7, [155, 0, 711, 157, 712, 159, 272, 0, 0, 160, 161, 713, 163, 714, 715, 242]), (7, [155, 0, 711, 157, 712, 159, 272, 0, 0, 160, 161, 713, 163, 714, 715, 242])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(5675, 26900), (5675, 27028), (129, 65406), (26773, 38762), (4265, 61270), (24721, 40814), (161, 65374), (5801, 59734), (5289, 60246), (26769, 38766), (4257, 61278), (24705, 40830), (16513, 49022), (193, 32574), (193, 65342), (26645, 38890), (4137, 61270), (24593, 40942), (33, 65374), (65, 32702), (5673, 59734), (5161, 60246), (26641, 38894), (4129, 61278), (24577, 40958), (16385, 49150), (32769, 32702), (5643, 27060), (193, 7950), (5707, 27060), (30219, 2484), (22027, 10676)]
private def lf_1 : List (Nat × Nat) := [(38411, 27060), (1547, 27060), (193, 3854), (1611, 27060), (26123, 2484), (17931, 10676), (34315, 27060), (1539, 31164), (1587, 6540), (1571, 6540), (1603, 31164), (193, 1794), (3635, 4492), (30227, 2476), (9763, 6540), (17923, 14780), (34307, 31164), (515, 31164), (563, 6540), (547, 6540), (579, 31164), (193, 770), (2611, 4492), (29203, 2476), (8739, 6540), (16899, 14780), (33283, 31164), (555, 59732), (1667, 63868), (4747, 59764), (555, 59860), (555, 60884)]
private def lf_2 : List (Nat × Nat) := [(555, 63956), (3, 65532), (43, 61396), (51, 40908), (35, 65500), (67, 31164), (131, 65404), (193, 258), (1155, 64380), (2099, 38860), (4131, 61404), (8227, 40908), (16387, 49148), (32771, 31164), (643, 63868), (1579, 59860), (643, 64892), (5667, 2444), (4643, 2444), (651, 59764), (4651, 59860), (651, 60788), (651, 63860), (139, 61300), (5675, 59860), (32897, 32638), (5675, 26964), (5675, 27092), (5675, 59732), (1539, 63868), (26131, 39276), (1571, 63836)]
private def lf_3 : List (Nat × Nat) := [(28179, 37228), (5667, 59740), (26115, 39292), (17923, 47484), (189, 34626), (185, 34626), (177, 34626), (193, 32542), (1729, 31006), (1217, 31518), (2233, 34626), (8353, 34626), (16545, 34626), (32897, 32542), (189, 1794), (185, 1794), (177, 1794), (2233, 1794), (8353, 1794), (16545, 1794), (189, 34562), (185, 34562), (177, 34562), (193, 65310), (34433, 31006), (33921, 31518), (2233, 34562), (8353, 34562), (16545, 34562), (5643, 59764), (1571, 6412), (2229, 38730)]
private def lf_4 : List (Nat × Nat) := [(30219, 35188), (22027, 43380), (2229, 38666), (1547, 59764), (5667, 2316), (30227, 35180), (1675, 59764), (26123, 35188), (17931, 43380), (177, 7950), (177, 40782), (5771, 59764), (177, 40718), (2233, 1798), (6313, 59222), (26139, 33124), (1595, 388), (1595, 260), (26139, 37220), (2233, 59206), (2233, 51014), (7, 61816), (7, 57712), (7, 33120), (7, 63992), (7, 63352), (7, 62840), (7, 63864), (7, 61808), (7, 57696), (7, 49504), (2225, 5902)]
private def lf_5 : List (Nat × Nat) := [(2225, 38734), (2225, 38670), (1587, 6412), (1603, 6412), (6281, 1794), (9763, 6412), (34307, 6412), (8353, 7950), (8353, 40782), (8353, 40718), (16545, 7950), (16545, 40782), (16545, 40718), (3, 65404), (4139, 61268), (24595, 40812), (35, 65372), (5163, 60244), (26643, 38764), (4131, 61276), (24579, 40828), (16387, 49020), (189, 33090), (185, 33090), (177, 33090), (701, 33090), (1213, 33090), (2233, 33090), (8353, 33090), (16545, 33090), (189, 258), (185, 258)]
private def lf_6 : List (Nat × Nat) := [(177, 258), (701, 258), (1213, 258), (2233, 258), (8353, 258), (16545, 258), (189, 33026), (185, 33026), (177, 33026), (701, 33026), (1213, 33026), (2233, 33026), (8353, 33026), (16545, 33026), (515, 64892), (4651, 60756), (25107, 40300), (547, 64860), (27155, 38252), (4643, 60764), (25091, 40316), (16899, 48508), (189, 33602), (185, 33602), (177, 33602), (705, 31006), (1213, 33602), (2233, 33602), (8353, 33602), (16545, 33602), (189, 770), (185, 770)]
private def lf_7 : List (Nat × Nat) := [(177, 770), (1213, 770), (2233, 770), (8353, 770), (16545, 770), (189, 33538), (185, 33538), (177, 33538), (33409, 31006), (1213, 33538), (2233, 33538), (8353, 33538), (16545, 33538), (1547, 63860), (1579, 63828), (1675, 63860), (26123, 39284), (17931, 47476), (205, 30482), (201, 32534), (177, 36686), (1737, 26902), (1225, 27414), (2249, 30482), (8353, 36686), (16545, 36686), (32909, 30482), (32905, 32534), (177, 36622), (34441, 26902), (33929, 27414), (34953, 30482)]
private def lf_8 : List (Nat × Nat) := [(8353, 36622), (16545, 36622), (1539, 31004), (4269, 59218), (1571, 31004), (1603, 31004), (1667, 31004), (4269, 61266), (5667, 26908), (189, 59202), (189, 51010), (34307, 31004), (177, 3846), (1595, 2308), (24729, 36710), (177, 36678), (1595, 2436), (24729, 40806), (177, 61254), (177, 53062), (177, 36614), (3587, 28956), (177, 59202), (177, 51010), (1587, 30988), (1587, 22796), (24785, 7982), (5643, 26932), (26195, 6444), (24785, 40750), (26777, 34662), (2233, 34630)]
private def lf_9 : List (Nat × Nat) := [(26777, 38758), (2233, 34566), (6313, 59218), (2233, 59202), (2233, 51010), (515, 31004), (6313, 58194), (547, 31004), (579, 31004), (643, 31004), (4643, 26908), (2233, 58178), (2233, 49986), (33283, 31004), (571, 2308), (3619, 28956), (3651, 28956), (571, 2436), (571, 3332), (7715, 24860), (36355, 28956), (2193, 38766), (10401, 5918), (4651, 2324), (11811, 4380), (10401, 38750), (4651, 2452), (3729, 37230), (4651, 3348), (11811, 20764), (10401, 38686), (10385, 38766)]
private def lf_10 : List (Nat × Nat) := [(18593, 14110), (4651, 10516), (20003, 12572), (18593, 46942), (4651, 10644), (11921, 37230), (4651, 11540), (18593, 46878), (2563, 28956), (5675, 2324), (5675, 2452), (2705, 37230), (10787, 5404), (5675, 10516), (5675, 10644), (10897, 37230), (18979, 13596), (28809, 36726), (8353, 57166), (20617, 44918), (3, 32540), (4139, 28436), (35, 32540), (67, 32540), (131, 32540), (5163, 27412), (4131, 28444), (32771, 32540), (4269, 57682), (4781, 57682), (5293, 57682), (6313, 57682)]
private def lf_11 : List (Nat × Nat) := [(51, 2308), (26265, 35174), (51, 2436), (51, 3844), (51, 3332), (26265, 39270), (51, 28420), (51, 20228), (51, 6412), (51, 6540), (51, 7948), (51, 7436), (51, 32524), (51, 24332), (24659, 6444), (24659, 6572), (24659, 7980), (24659, 7468), (27269, 33138), (8353, 3846), (8353, 36678), (51, 28548), (8353, 36614), (19077, 41330), (16545, 3846), (16545, 36678), (51, 20356), (16545, 36614), (4269, 59730), (4781, 59730), (5293, 59730), (25237, 39274)]
private def lf_12 : List (Nat × Nat) := [(177, 1798), (6187, 26388), (26265, 33126), (177, 34630), (2107, 1796), (2107, 1284), (26265, 37222), (2107, 26372), (2107, 18180), (177, 34566), (28313, 33126), (28313, 37222), (5, 65402), (25109, 39274), (65, 32542), (517, 63866), (1029, 63866), (25093, 39290), (16901, 47482), (32769, 32542), (28305, 37230), (6281, 34658), (2099, 5900), (2099, 5388), (2099, 30476), (2099, 22284), (2185, 63346), (2225, 1806), (2217, 63314), (2099, 1804), (2099, 1292), (2099, 26380)]
private def lf_13 : List (Nat × Nat) := [(2099, 18188), (25221, 39290), (8353, 1798), (8353, 34630), (8353, 34566), (17029, 47482), (16545, 1798), (16545, 34630), (16545, 34566), (189, 57666), (185, 57666), (177, 57666), (701, 57666), (1213, 57666), (2233, 57666), (30345, 35190), (8227, 6412), (8227, 6540), (8227, 7948), (8227, 7436), (8227, 24332), (17053, 41314), (16545, 7966), (8227, 6428), (16545, 40798), (8227, 7964), (8227, 7452), (8227, 24348), (16545, 40734), (189, 49474), (185, 49474), (177, 49474)]
private def lf_14 : List (Nat × Nat) := [(701, 49474), (1213, 49474), (2233, 49474), (8353, 49474), (22153, 43382), (16419, 6412), (16419, 6540), (16419, 7948), (16419, 7436), (515, 32028), (4651, 27924), (4269, 58194), (547, 32028), (579, 32028), (643, 32028), (4269, 60242), (4643, 27932), (189, 58178), (189, 49986), (33283, 32028), (25753, 35686), (25753, 39782), (2563, 29980), (177, 58178), (177, 49986), (563, 6412), (563, 7436), (563, 32012), (563, 23820), (25171, 6444), (25171, 6572), (25171, 7468)]
private def lf_15 : List (Nat × Nat) := [(27801, 33638), (27801, 37734), (25621, 39786), (1029, 64378), (25605, 39802), (17413, 47994), (3, 32028), (4139, 27924), (35, 32028), (67, 32028), (131, 32028), (4131, 27932), (32771, 32028), (27793, 37742), (1059, 6924), (2611, 5388), (2611, 29964), (2611, 21772), (5155, 2828), (2611, 1292), (2611, 25868), (2611, 17676), (29833, 35702), (21641, 43894), (1547, 30996), (1579, 30996), (1611, 30996), (1675, 30996), (34315, 30996), (177, 3854), (8353, 3854), (16545, 3854)]
private def lf_16 : List (Nat × Nat) := [(1587, 2316), (141, 1794), (3635, 268), (9763, 2316), (17955, 2316), (2229, 1802), (2189, 1794), (2185, 1794), (2185, 1798), (3595, 28948), (2185, 34662), (2185, 34630), (3595, 388), (3595, 260), (2185, 34566), (49, 3854), (8225, 3854), (16417, 3854), (563, 2316), (2185, 770), (4643, 2316), (8739, 2316), (16931, 2316), (6305, 59230), (22657, 42878), (571, 22788), (3635, 4364), (571, 22916), (571, 23812), (571, 30980), (1595, 22788), (1595, 22916)]
private def lf_17 : List (Nat × Nat) := [(1595, 30980), (2049, 63358), (2229, 59210), (177, 61262), (2225, 59214), (28801, 36734), (20625, 44910), (9771, 6420), (9771, 22804), (2229, 51018), (177, 53070), (2225, 51022), (8353, 53070), (20609, 44926), (59541, 5994), (57489, 8046), (59537, 5998), (57473, 8062), (49281, 16254)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 153 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 153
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

private def g_s1 : Graph := extend g_0 14 0

private def g_s2 : Graph := extend g_s1 7 6

private def g_s3 : Graph := extend g_s2 5 7

private def g_s4 : Graph := extend g_s3 0 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 5 (extend g_s4 12 7) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5643) (b := 27060) sub' (by decide)
  · exact good_sound (a := 5643) (b := 27060) sub' (by decide)
  · exact good_sound (a := 193) (b := 7950) sub' (by decide)
  · exact good_sound (a := 5643) (b := 27060) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5707) (b := 27060) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_0
  · exact good_sound (a := 193) (b := 7950) sub' (by decide)
  · exact good_sound (a := 5643) (b := 27060) sub' (by decide)
  · exact good_sound (a := 5643) (b := 27060) sub' (by decide)
  · exact good_sound (a := 193) (b := 7950) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 30219) (b := 2484) sub' (by decide)
  · exact good_sound (a := 22027) (b := 10676) sub' (by decide)
  · exact good_sound (a := 38411) (b := 27060) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 26645) (b := 38890) sub' (by decide)
  · exact good_sound (a := 4137) (b := 61270) sub' (by decide)
  · exact good_sound (a := 24593) (b := 40942) sub' (by decide)
  · exact good_sound (a := 33) (b := 65374) sub' (by decide)
  · exact good_sound (a := 65) (b := 32702) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 5673) (b := 59734) sub' (by decide)
  · exact good_sound (a := 5161) (b := 60246) sub' (by decide)
  · exact good_sound (a := 26641) (b := 38894) sub' (by decide)
  · exact good_sound (a := 4129) (b := 61278) sub' (by decide)
  · exact good_sound (a := 24577) (b := 40958) sub' (by decide)
  · exact good_sound (a := 16385) (b := 49150) sub' (by decide)
  · exact good_sound (a := 32769) (b := 32702) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact good_sound (a := 193) (b := 32574) sub' (by decide)
  · exact good_sound (a := 193) (b := 65342) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 18 (extend g_s1 7 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 65406) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 26773) (b := 38762) sub' (by decide)
  · exact good_sound (a := 4265) (b := 61270) sub' (by decide)
  · exact good_sound (a := 24721) (b := 40814) sub' (by decide)
  · exact good_sound (a := 161) (b := 65374) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5801) (b := 59734) sub' (by decide)
  · exact good_sound (a := 5289) (b := 60246) sub' (by decide)
  · exact good_sound (a := 26769) (b := 38766) sub' (by decide)
  · exact good_sound (a := 4257) (b := 61278) sub' (by decide)
  · exact good_sound (a := 24705) (b := 40830) sub' (by decide)
  · exact good_sound (a := 16513) (b := 49022) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_1

private def g_s5 : Graph := extend g_0 14 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 20 (extend g_s5 15 3) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 15 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 25 (extend g_s6 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 28 (extend g_s6 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 29 (extend g_s6 7 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 34 (extend g_s6 7 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 35 (extend g_s6 7 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 65406) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 25 _ sub' cert_3
  · exact good_sound (a := 4265) (b := 61270) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_4
  · exact good_sound (a := 161) (b := 65374) sub' (by decide)
  · exact good_sound (a := 193) (b := 32542) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5801) (b := 59734) sub' (by decide)
  · exact good_sound (a := 5289) (b := 60246) sub' (by decide)
  · exact sound deg 6 29 _ sub' cert_5
  · exact good_sound (a := 4257) (b := 61278) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_6
  · exact sound deg 2 35 _ sub' cert_7
  · exact good_sound (a := 32897) (b := 32542) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 36 (extend g_s5 15 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 40 (extend g_s5 15 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 44 (extend g_s5 15 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5675) (b := 59732) sub' (by decide)
  · exact sound deg 3 20 _ sub' cert_2
  · exact good_sound (a := 5675) (b := 59732) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 5675) (b := 59732) sub' (by decide)
  · exact good_sound (a := 5675) (b := 59860) sub' (by decide)
  · exact good_sound (a := 5675) (b := 59732) sub' (by decide)
  · exact sound deg 3 36 _ sub' cert_8
  · exact sound deg 3 40 _ sub' cert_9
  · exact good_sound (a := 5675) (b := 59732) sub' (by decide)
  · exact sound deg 4 44 _ sub' cert_10
  · exact good_sound (a := 5675) (b := 59732) sub' (by decide)
  · exact good_sound (a := 5675) (b := 59732) sub' (by decide)
  · exact absurd rfl hne

private def g_s7 : Graph := extend g_0 14 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 52 (extend g_s7 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 53 (extend g_s7 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 57 (extend g_s7 7 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 66 (extend g_s7 7 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 67 (extend g_s7 7 14) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 65406) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 52 _ sub' cert_11
  · exact good_sound (a := 4265) (b := 61270) sub' (by decide)
  · exact sound deg 5 53 _ sub' cert_12
  · exact good_sound (a := 161) (b := 65374) sub' (by decide)
  · exact good_sound (a := 193) (b := 32542) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5801) (b := 59734) sub' (by decide)
  · exact good_sound (a := 5289) (b := 60246) sub' (by decide)
  · exact sound deg 6 57 _ sub' cert_13
  · exact good_sound (a := 4257) (b := 61278) sub' (by decide)
  · exact sound deg 2 66 _ sub' cert_14
  · exact sound deg 2 67 _ sub' cert_15
  · exact good_sound (a := 32897) (b := 32542) sub' (by decide)

private def g_s8 : Graph := extend g_0 14 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 69 (extend g_s8 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 75 (extend g_s8 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 76 (extend g_s8 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 3 88 (extend g_s8 1 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 91 (extend g_s8 1 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3) (b := 32540) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4139) (b := 28436) sub' (by decide)
  · exact sound deg 5 69 _ sub' cert_16
  · exact good_sound (a := 35) (b := 32540) sub' (by decide)
  · exact good_sound (a := 67) (b := 32540) sub' (by decide)
  · exact good_sound (a := 131) (b := 32540) sub' (by decide)
  · exact sound deg 2 75 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact good_sound (a := 5163) (b := 27412) sub' (by decide)
  · exact sound deg 6 76 _ sub' cert_18
  · exact good_sound (a := 4131) (b := 28444) sub' (by decide)
  · exact sound deg 3 88 _ sub' cert_19
  · exact sound deg 3 91 _ sub' cert_20
  · exact good_sound (a := 32771) (b := 32540) sub' (by decide)

private def g_s9 : Graph := extend g_0 14 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 94 (extend g_s9 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 5 95 (extend g_s9 7 4) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 7 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 6 100 (extend g_s10 2 0) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 100 _ sub' cert_23
  · exact good_sound (a := 2233) (b := 1798) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6313) (b := 59222) sub' (by decide)
  · exact good_sound (a := 27801) (b := 33638) sub' (by decide)
  · exact good_sound (a := 2233) (b := 34630) sub' (by decide)
  · exact good_sound (a := 1595) (b := 388) sub' (by decide)
  · exact good_sound (a := 1595) (b := 260) sub' (by decide)
  · exact good_sound (a := 2233) (b := 1798) sub' (by decide)
  · exact good_sound (a := 2233) (b := 1798) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 27801) (b := 37734) sub' (by decide)
  · exact good_sound (a := 2233) (b := 59206) sub' (by decide)
  · exact good_sound (a := 2233) (b := 51014) sub' (by decide)
  · exact good_sound (a := 2233) (b := 34566) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 116 (extend g_s9 7 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 117 (extend g_s9 7 14) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 65406) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 94 _ sub' cert_21
  · exact good_sound (a := 4265) (b := 61270) sub' (by decide)
  · exact sound deg 5 95 _ sub' cert_22
  · exact good_sound (a := 161) (b := 65374) sub' (by decide)
  · exact good_sound (a := 193) (b := 32542) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5801) (b := 59734) sub' (by decide)
  · exact good_sound (a := 5289) (b := 60246) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 4257) (b := 61278) sub' (by decide)
  · exact sound deg 2 116 _ sub' cert_24
  · exact sound deg 2 117 _ sub' cert_25
  · exact good_sound (a := 32897) (b := 32542) sub' (by decide)

private def g_s11 : Graph := extend g_0 14 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 119 (extend g_s11 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 121 (extend g_s11 3 8) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 123 (extend g_s12 10 8) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 6 125 (extend g_s13 7 11) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 65406) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 4269) (b := 61266) sub' (by decide)
  · exact good_sound (a := 4265) (b := 61270) sub' (by decide)
  · exact good_sound (a := 177) (b := 3854) sub' (by decide)
  · exact good_sound (a := 161) (b := 65374) sub' (by decide)
  · exact good_sound (a := 193) (b := 32542) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 5801) (b := 59734) sub' (by decide)
  · exact good_sound (a := 5289) (b := 60246) sub' (by decide)
  · exact sound deg 6 125 _ sub' cert_29
  · exact good_sound (a := 4257) (b := 61278) sub' (by decide)
  · exact good_sound (a := 8353) (b := 3854) sub' (by decide)
  · exact good_sound (a := 16545) (b := 3854) sub' (by decide)
  · exact good_sound (a := 32897) (b := 32542) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1539) (b := 31004) sub' (by decide)
  · exact good_sound (a := 1539) (b := 31004) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1587) (b := 2316) sub' (by decide)
  · exact good_sound (a := 1571) (b := 31004) sub' (by decide)
  · exact good_sound (a := 1603) (b := 31004) sub' (by decide)
  · exact good_sound (a := 1667) (b := 31004) sub' (by decide)
  · exact sound deg 2 123 _ sub' cert_28
  · exact good_sound (a := 1539) (b := 31004) sub' (by decide)
  · exact absurd rfl hne
  · exact node_13 deg sub'
  · exact good_sound (a := 5667) (b := 2316) sub' (by decide)
  · exact good_sound (a := 9763) (b := 2316) sub' (by decide)
  · exact good_sound (a := 17955) (b := 2316) sub' (by decide)
  · exact good_sound (a := 34307) (b := 31004) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 3 141 (extend g_s11 3 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 144 (extend g_s11 3 14) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1547) (b := 30996) sub' (by decide)
  · exact good_sound (a := 1547) (b := 30996) sub' (by decide)
  · exact sound deg 3 119 _ sub' cert_26
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1579) (b := 30996) sub' (by decide)
  · exact good_sound (a := 1611) (b := 30996) sub' (by decide)
  · exact good_sound (a := 1675) (b := 30996) sub' (by decide)
  · exact sound deg 2 121 _ sub' cert_27
  · exact good_sound (a := 1547) (b := 30996) sub' (by decide)
  · exact good_sound (a := 1547) (b := 30996) sub' (by decide)
  · exact node_12 deg sub'
  · exact absurd (by decide) hn
  · exact sound deg 3 141 _ sub' cert_30
  · exact sound deg 3 144 _ sub' cert_31
  · exact good_sound (a := 34315) (b := 30996) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 3 146 (extend g_0 14 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact node_5 deg sub'
  · exact good_sound (a := 5675) (b := 26900) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 5675) (b := 26900) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5675) (b := 27028) sub' (by decide)
  · exact good_sound (a := 5675) (b := 26900) sub' (by decide)
  · exact node_8 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 5675) (b := 26900) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 5675) (b := 26900) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 146 _ sub' cert_32

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30331

theorem PEqualNP.Outside.L_lib_30331 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 12], [5, 13], [0, 6], [0, 15], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 5], [5, 14], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30331.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
