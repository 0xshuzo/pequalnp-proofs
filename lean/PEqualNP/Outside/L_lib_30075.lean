import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30075

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 8], [3, 10], [4, 13], [0, 11], [0, 6], [1, 7], [0, 1], [2, 9], [2, 3], [3, 12], [0, 5], [13, 14], [4, 11], [3, 13]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 11 ∧ q 0 = 13 ∧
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
  a.testBit 11 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 11 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [1, 130, 0, 0, 73, 130, 130, 131, 130, 0, 122, 130, 124, 126, 128]), (13, [132, 2, 133, 134, 0, 14, 35, 135, 71, 72, 136, 0, 137, 0, 138]), (7, [0, 0, 139, 140, 141, 142, 142, 0, 143, 144, 145, 142, 146, 3, 147]), (6, [4, 0, 148, 149, 150, 151, 0, 0, 152, 153, 154, 151, 155, 9, 156]), (0, [0, 0, 0, 157, 158, 159, 160, 161, 162, 163, 5, 164, 6, 8, 165]), (2, [166, 167, 0, 0, 168, 169, 170, 171, 167, 167, 0, 166, 172, 167, 173]), (10, [174, 175, 174, 0, 176, 177, 178, 179, 175, 175, 0, 174, 0, 175, 7]), (14, [180, 181, 180, 0, 182, 183, 184, 185, 186, 187, 180, 180, 188, 0, 0]), (14, [188, 189, 188, 0, 182, 183, 184, 185, 190, 191, 188, 188, 188, 0, 0]), (0, [0, 0, 0, 157, 158, 159, 192, 161, 162, 163, 10, 164, 11, 13, 165]), (2, [166, 167, 0, 0, 168, 169, 193, 171, 167, 167, 0, 166, 172, 167, 173]), (10, [174, 175, 174, 0, 176, 177, 194, 179, 175, 175, 0, 174, 0, 175, 12]), (14, [180, 181, 180, 0, 182, 183, 195, 185, 186, 187, 180, 180, 188, 0, 0]), (14, [188, 189, 188, 0, 182, 183, 195, 185, 190, 191, 188, 188, 188, 0, 0]), (11, [0, 196, 197, 198, 199, 0, 200, 201, 202, 203, 204, 0, 205, 15, 206]), (7, [0, 0, 207, 208, 16, 209, 209, 0, 33, 34, 210, 142, 211, 209, 212]), (4, [0, 17, 213, 214, 0, 215, 215, 215, 22, 31, 216, 0, 217, 215, 218]), (0, [0, 0, 0, 219, 220, 221, 222, 223, 224, 225, 18, 226, 19, 21, 227]), (2, [228, 229, 0, 0, 230, 231, 232, 233, 229, 229, 0, 228, 234, 229, 235]), (10, [236, 237, 236, 0, 238, 239, 240, 241, 237, 237, 0, 236, 0, 237, 20]), (14, [242, 181, 242, 0, 243, 244, 245, 246, 247, 248, 242, 242, 249, 0, 0]), (14, [249, 189, 249, 0, 243, 244, 245, 246, 190, 191, 249, 249, 249, 0, 0]), (1, [250, 0, 0, 23, 24, 251, 252, 253, 0, 254, 255, 250, 256, 257, 258]), (14, [259, 259, 259, 0, 243, 260, 261, 262, 263, 264, 259, 259, 259, 0, 0]), (6, [25, 0, 265, 266, 28, 267, 0, 0, 268, 269, 270, 151, 271, 267, 272]), (14, [259, 259, 259, 0, 243, 260, 261, 262, 26, 27, 259, 259, 259, 0, 0]), (0, [0, 0, 0, 219, 220, 273, 274, 223, 275, 225, 276, 226, 277, 190, 227]), (0, [0, 0, 0, 219, 220, 273, 274, 223, 275, 225, 278, 226, 248, 191, 279]), (14, [259, 259, 259, 0, 243, 260, 261, 280, 29, 30, 259, 259, 259, 0, 0]), (0, [0, 0, 0, 219, 220, 273, 281, 223, 275, 225, 276, 226, 277, 190, 227]), (0, [0, 0, 0, 219, 220, 273, 281, 223, 275, 225, 278, 226, 248, 191, 279]), (14, [282, 282, 282, 0, 243, 283, 284, 285, 286, 32, 282, 282, 282, 0, 0])]
private def br_1 : List (Nat × List Nat) := [(0, [0, 0, 0, 219, 220, 287, 288, 223, 275, 289, 290, 226, 291, 191, 292]), (1, [293, 0, 0, 294, 295, 257, 257, 257, 0, 296, 255, 293, 256, 257, 297]), (8, [298, 298, 0, 299, 300, 301, 301, 301, 0, 0, 302, 298, 303, 301, 304]), (5, [0, 305, 306, 307, 308, 0, 0, 36, 309, 310, 311, 312, 313, 37, 314]), (7, [0, 0, 315, 316, 317, 209, 318, 0, 319, 320, 321, 322, 323, 318, 324]), (7, [0, 0, 315, 316, 38, 209, 318, 0, 69, 70, 321, 142, 323, 318, 324]), (4, [0, 39, 325, 326, 0, 215, 327, 327, 50, 67, 328, 0, 329, 327, 330]), (11, [0, 331, 332, 333, 334, 0, 40, 335, 336, 337, 338, 0, 339, 45, 340]), (0, [0, 0, 0, 341, 342, 343, 222, 344, 345, 346, 41, 347, 42, 44, 348]), (2, [349, 350, 0, 0, 351, 352, 232, 353, 350, 350, 0, 349, 354, 350, 355]), (10, [356, 357, 356, 0, 358, 359, 240, 360, 357, 357, 0, 356, 0, 357, 43]), (14, [361, 181, 361, 0, 362, 363, 245, 364, 365, 366, 361, 361, 367, 0, 0]), (14, [367, 189, 367, 0, 362, 363, 245, 364, 190, 191, 367, 367, 367, 0, 0]), (0, [0, 0, 0, 341, 342, 343, 222, 344, 345, 346, 46, 347, 47, 49, 348]), (2, [349, 350, 0, 0, 351, 352, 232, 353, 350, 350, 0, 349, 354, 350, 355]), (10, [356, 357, 356, 0, 358, 359, 240, 360, 357, 357, 0, 356, 0, 357, 48]), (14, [361, 181, 361, 0, 362, 363, 245, 364, 365, 366, 361, 361, 367, 0, 0]), (14, [367, 189, 367, 0, 362, 363, 245, 364, 190, 191, 367, 367, 367, 0, 0]), (1, [368, 0, 0, 51, 52, 369, 252, 253, 0, 370, 371, 368, 372, 373, 374]), (14, [375, 375, 375, 0, 362, 376, 261, 262, 377, 378, 375, 375, 375, 0, 0]), (6, [53, 0, 379, 380, 60, 267, 0, 0, 381, 382, 383, 151, 384, 385, 386]), (11, [0, 387, 332, 333, 334, 0, 54, 335, 336, 337, 338, 0, 339, 57, 340]), (14, [375, 375, 375, 0, 362, 376, 261, 262, 55, 56, 375, 375, 375, 0, 0]), (0, [0, 0, 0, 341, 342, 343, 274, 344, 388, 346, 389, 347, 390, 190, 348]), (0, [0, 0, 0, 341, 342, 343, 274, 344, 388, 346, 391, 347, 366, 191, 392]), (14, [375, 375, 375, 0, 362, 376, 261, 262, 58, 59, 375, 375, 375, 0, 0]), (0, [0, 0, 0, 341, 342, 343, 274, 344, 388, 346, 389, 347, 390, 190, 348]), (0, [0, 0, 0, 341, 342, 343, 274, 344, 388, 346, 391, 347, 366, 191, 392]), (11, [0, 387, 332, 333, 334, 0, 61, 335, 336, 337, 338, 0, 339, 64, 340]), (14, [375, 375, 375, 0, 362, 376, 261, 393, 62, 63, 375, 375, 375, 0, 0]), (0, [0, 0, 0, 341, 342, 343, 281, 344, 388, 346, 389, 347, 390, 190, 348]), (0, [0, 0, 0, 341, 342, 343, 281, 344, 388, 346, 391, 347, 366, 191, 392])]
private def br_2 : List (Nat × List Nat) := [(14, [375, 375, 375, 0, 362, 376, 261, 393, 65, 66, 375, 375, 375, 0, 0]), (0, [0, 0, 0, 341, 342, 343, 281, 344, 388, 346, 389, 347, 390, 190, 348]), (0, [0, 0, 0, 341, 342, 343, 281, 344, 388, 346, 391, 347, 366, 191, 392]), (14, [394, 394, 394, 0, 362, 395, 284, 285, 396, 68, 394, 394, 394, 0, 0]), (0, [0, 0, 0, 341, 342, 343, 288, 344, 388, 397, 398, 347, 399, 191, 400]), (1, [401, 0, 0, 402, 403, 404, 373, 373, 0, 405, 371, 401, 372, 373, 406]), (8, [407, 407, 0, 408, 409, 410, 411, 411, 0, 0, 412, 407, 413, 411, 414]), (0, [0, 0, 0, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 420, 425]), (0, [0, 0, 0, 426, 427, 428, 429, 430, 420, 431, 432, 433, 434, 431, 435]), (3, [74, 436, 77, 0, 0, 436, 436, 437, 436, 436, 82, 436, 88, 0, 438]), (4, [0, 439, 440, 75, 0, 441, 442, 443, 444, 445, 446, 0, 447, 448, 449]), (14, [450, 450, 450, 0, 76, 451, 452, 453, 454, 455, 450, 450, 450, 0, 0]), (13, [456, 182, 457, 458, 0, 243, 362, 459, 460, 461, 462, 0, 463, 0, 464]), (4, [0, 439, 78, 80, 0, 441, 442, 443, 444, 445, 446, 0, 447, 448, 449]), (0, [0, 0, 0, 79, 465, 466, 467, 468, 469, 470, 471, 472, 473, 465, 474]), (13, [456, 157, 475, 475, 0, 219, 341, 476, 415, 426, 462, 0, 463, 0, 464]), (0, [0, 0, 0, 81, 465, 466, 467, 468, 469, 470, 471, 472, 473, 465, 474]), (13, [456, 157, 475, 475, 0, 219, 341, 476, 415, 426, 462, 0, 463, 0, 464]), (4, [0, 477, 83, 86, 0, 478, 479, 480, 481, 482, 87, 0, 483, 484, 485]), (0, [0, 0, 0, 84, 486, 466, 467, 468, 487, 488, 85, 472, 489, 486, 490]), (2, [491, 492, 0, 0, 493, 494, 495, 496, 497, 498, 0, 499, 500, 493, 501]), (2, [491, 492, 0, 0, 493, 494, 495, 496, 497, 498, 0, 499, 500, 493, 501]), (2, [502, 503, 0, 0, 491, 504, 505, 506, 507, 508, 0, 502, 509, 491, 510]), (2, [502, 503, 0, 0, 491, 504, 505, 506, 507, 508, 0, 502, 509, 491, 510]), (4, [0, 511, 89, 98, 0, 512, 513, 514, 515, 516, 101, 0, 111, 517, 119]), (0, [0, 0, 0, 90, 518, 466, 467, 468, 519, 520, 91, 472, 94, 518, 97]), (13, [456, 157, 475, 521, 0, 219, 341, 476, 415, 426, 136, 0, 137, 0, 138]), (2, [522, 523, 0, 0, 524, 525, 526, 527, 528, 529, 0, 499, 92, 524, 93]), (13, [530, 172, 475, 521, 0, 234, 354, 531, 532, 533, 136, 0, 137, 0, 138]), (13, [530, 173, 475, 521, 0, 235, 355, 534, 535, 536, 136, 0, 137, 0, 138]), (10, [537, 538, 539, 0, 539, 540, 541, 542, 543, 544, 0, 545, 0, 539, 95]), (14, [546, 181, 181, 0, 96, 547, 548, 549, 550, 551, 552, 546, 546, 0, 0])]
private def br_3 : List (Nat × List Nat) := [(13, [553, 182, 475, 458, 0, 243, 362, 459, 460, 461, 136, 0, 137, 0, 138]), (13, [554, 165, 475, 521, 0, 227, 348, 555, 425, 435, 136, 0, 137, 0, 138]), (10, [556, 556, 556, 0, 537, 557, 558, 559, 560, 561, 0, 556, 0, 537, 99]), (12, [562, 562, 562, 563, 100, 564, 565, 566, 567, 568, 562, 562, 0, 0, 0]), (13, [456, 569, 475, 570, 0, 571, 572, 573, 574, 575, 136, 0, 137, 0, 138]), (2, [502, 503, 0, 0, 522, 504, 505, 506, 507, 508, 0, 502, 102, 522, 107]), (10, [537, 576, 539, 0, 577, 578, 579, 580, 581, 582, 0, 103, 0, 577, 104]), (13, [456, 583, 475, 584, 0, 585, 586, 587, 588, 589, 136, 0, 584, 0, 584]), (12, [590, 590, 590, 591, 105, 592, 593, 594, 595, 596, 106, 590, 0, 0, 0]), (13, [456, 569, 475, 570, 0, 571, 572, 573, 574, 575, 136, 0, 137, 0, 138]), (13, [456, 597, 475, 598, 0, 599, 600, 601, 602, 603, 136, 0, 136, 0, 138]), (10, [537, 576, 539, 0, 577, 578, 579, 580, 581, 582, 0, 108, 0, 577, 109]), (13, [456, 583, 475, 584, 0, 585, 586, 587, 588, 589, 136, 0, 584, 0, 584]), (12, [591, 591, 591, 591, 110, 592, 593, 594, 595, 596, 604, 591, 0, 0, 0]), (13, [456, 569, 475, 570, 0, 571, 572, 573, 574, 575, 136, 0, 137, 0, 138]), (10, [556, 556, 556, 0, 537, 557, 558, 559, 560, 561, 0, 556, 0, 537, 112]), (2, [605, 606, 0, 0, 522, 607, 608, 609, 610, 611, 0, 605, 113, 522, 116]), (14, [612, 612, 612, 0, 114, 613, 614, 615, 616, 617, 612, 612, 115, 0, 0]), (13, [456, 182, 475, 458, 0, 243, 362, 459, 460, 461, 136, 0, 137, 0, 138]), (13, [456, 188, 475, 618, 0, 619, 620, 621, 622, 623, 136, 0, 137, 0, 137]), (14, [624, 624, 624, 0, 117, 613, 614, 615, 616, 617, 612, 624, 118, 0, 0]), (13, [456, 182, 475, 458, 0, 243, 362, 459, 460, 461, 136, 0, 137, 0, 138]), (13, [456, 188, 475, 618, 0, 619, 620, 621, 622, 623, 136, 0, 137, 0, 137]), (10, [556, 556, 556, 0, 537, 557, 558, 559, 560, 561, 0, 556, 0, 537, 120]), (12, [625, 625, 625, 625, 121, 626, 627, 628, 629, 630, 631, 625, 0, 0, 0]), (13, [456, 569, 475, 570, 0, 571, 572, 573, 574, 575, 136, 0, 137, 0, 138]), (13, [132, 632, 633, 123, 0, 634, 635, 636, 637, 638, 136, 0, 137, 0, 138]), (14, [618, 618, 618, 0, 458, 639, 640, 641, 642, 643, 618, 618, 618, 0, 0]), (13, [132, 644, 633, 125, 0, 645, 646, 647, 648, 649, 136, 0, 137, 0, 138]), (14, [618, 618, 618, 0, 458, 639, 640, 641, 642, 643, 618, 618, 618, 0, 0]), (13, [132, 650, 633, 127, 0, 651, 652, 653, 654, 655, 136, 0, 137, 0, 138]), (14, [618, 618, 618, 0, 458, 639, 640, 641, 642, 643, 618, 618, 618, 0, 0])]
private def br_4 : List (Nat × List Nat) := [(13, [132, 656, 633, 129, 0, 657, 658, 659, 660, 661, 136, 0, 137, 0, 138]), (14, [618, 618, 618, 0, 458, 639, 640, 641, 642, 643, 618, 618, 618, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(2914, 29725), (3042, 29725), (2938, 29701), (2819, 29708), (2819, 8200), (2938, 29829), (2079, 29696), (2079, 28672), (2079, 24576), (2300, 8963), (2296, 30471), (2288, 30479), (2272, 30495), (3064, 29702), (2808, 29958), (3320, 8963), (22776, 8963), (18680, 14087), (2172, 8963), (2168, 30471), (2160, 30479), (2144, 30495), (2936, 29702), (2680, 29958), (3192, 8963), (22648, 8963), (18552, 14087), (2073, 30470), (2065, 30478), (2081, 30478), (2113, 30478), (2177, 30478)]
private def lf_1 : List (Nat × Nat) := [(2817, 29710), (2561, 29966), (2049, 30478), (18457, 14086), (2053, 8970), (3097, 8966), (2069, 8970), (2085, 8970), (2117, 8970), (2181, 8970), (3097, 29446), (3097, 25350), (3077, 8970), (22553, 9990), (3093, 8970), (3109, 8970), (3141, 8970), (3205, 8970), (19461, 8970), (19558, 12305), (23573, 8970), (23589, 8970), (23621, 8970), (23685, 8970), (23297, 9230), (23041, 9486), (23557, 8970), (23654, 8209), (23910, 8209), (24166, 8209), (2241, 30478), (2245, 8970)]
private def lf_2 : List (Nat × Nat) := [(3269, 8970), (23749, 8970), (2842, 29925), (2076, 9187), (2072, 30695), (2064, 30703), (2906, 29733), (2970, 29733), (2840, 29927), (2584, 30183), (3096, 9187), (22552, 9187), (18456, 14311), (2819, 29932), (2819, 8424), (2079, 8416), (2079, 29920), (2079, 28896), (2079, 24800), (2819, 29948), (2819, 8440), (2819, 8432), (2819, 29944), (2819, 28920), (2819, 24824), (2073, 30694), (2065, 30702), (2081, 30494), (2241, 30494), (2177, 30590), (2817, 29950), (2561, 30206)]
private def lf_3 : List (Nat × Nat) := [(2049, 30718), (18457, 14310), (2053, 9210), (3097, 9190), (2069, 9194), (2085, 8986), (2245, 8986), (2181, 9082), (3097, 29670), (3097, 25574), (3077, 9210), (22553, 10214), (3093, 9194), (3109, 8986), (3269, 8986), (3205, 9082), (19461, 9210), (23573, 9194), (23589, 8986), (23749, 8986), (23685, 9082), (23297, 9470), (23041, 9726), (23557, 9210), (2051, 30716), (2083, 30492), (2115, 30492), (2179, 30492), (2563, 30204), (2077, 29922), (2077, 28898), (2077, 8418)]
private def lf_4 : List (Nat × Nat) := [(2077, 24802), (23559, 9208), (23591, 8984), (23623, 8984), (23687, 8984), (23813, 8426), (24069, 8426), (2067, 29804), (2067, 8296), (2067, 8288), (2067, 30572), (2067, 30316), (2067, 29800), (2067, 28776), (2067, 24680), (2081, 30492), (2113, 30492), (2817, 29934), (24321, 8430), (23297, 9454), (24065, 8702), (18945, 13822), (23687, 9080), (2241, 30492), (23559, 8952), (23591, 8728), (23623, 8728), (23687, 8728), (23815, 8952), (2081, 30236), (2241, 30236), (2561, 30190)]
private def lf_5 : List (Nat × Nat) := [(24065, 8686), (23041, 9710), (18945, 13806), (2051, 30700), (2075, 30692), (2067, 30700), (2563, 30188), (18459, 14308), (2307, 30444), (2331, 30436), (2323, 30444), (2077, 8674), (2077, 30178), (2077, 29154), (18715, 14052), (2874, 29893), (2108, 9155), (2104, 30663), (2096, 30671), (2872, 29895), (2616, 30151), (3128, 9155), (2080, 30687), (22584, 9155), (18488, 14279), (2819, 29900), (2819, 8392), (2224, 30543), (2079, 8384), (3000, 29766), (2744, 30022), (2079, 29888)]
private def lf_6 : List (Nat × Nat) := [(2208, 30559), (2079, 28864), (2079, 24768), (2819, 29916), (2819, 8408), (2819, 8400), (2819, 29912), (2819, 28888), (2819, 24792), (2842, 29893), (2076, 9155), (2072, 30663), (2064, 30671), (2192, 30543), (2840, 29895), (2584, 30151), (3096, 9155), (22552, 9155), (18456, 14279), (2073, 30662), (2065, 30670), (2081, 30686), (2177, 30558), (2817, 29918), (2561, 30174), (2049, 30686), (18457, 14278), (2053, 9178), (3097, 9158), (2069, 9162), (2085, 9178), (2181, 9050)]
private def lf_7 : List (Nat × Nat) := [(3097, 29638), (3097, 25542), (3077, 9178), (22553, 10182), (3093, 9162), (3109, 9178), (3205, 9050), (19461, 9178), (23573, 9162), (23589, 9178), (23685, 9050), (23297, 9438), (23041, 9694), (23557, 9178), (2051, 30684), (2083, 30684), (2563, 30172), (2077, 29890), (2077, 28866), (2077, 8386), (2077, 24770), (23559, 9176), (23591, 9176), (23813, 8394), (24069, 8394), (2067, 29772), (2067, 8264), (2067, 30540), (2067, 30284), (2067, 29768), (2067, 28744), (2067, 8256)]
private def lf_8 : List (Nat × Nat) := [(2067, 24648), (2066, 29901), (2817, 29902), (24321, 8398), (23297, 9422), (24065, 8670), (18945, 13790), (23687, 9048), (23559, 8920), (23591, 8920), (23815, 8920), (2561, 30158), (24065, 8654), (23041, 9678), (18945, 13774), (2051, 30668), (2075, 30660), (2067, 30668), (2083, 30668), (2563, 30156), (18459, 14276), (2307, 30412), (2331, 30404), (2323, 30412), (2339, 30412), (2077, 8642), (2077, 30146), (2077, 29122), (18715, 14020), (2073, 30468), (2065, 30476), (2081, 30476)]
private def lf_9 : List (Nat × Nat) := [(2241, 30476), (2177, 30476), (2174, 8961), (2561, 29964), (2174, 30465), (2049, 30476), (2174, 29441), (18457, 14084), (2073, 30212), (2065, 30220), (2081, 30220), (2241, 30220), (2177, 30220), (2174, 8705), (2174, 30209), (2049, 30220), (2174, 29185), (18457, 13828), (2922, 29717), (3050, 29717), (19306, 13333), (2061, 8978), (2827, 29716), (2061, 9202), (2061, 9170), (2061, 9106), (2063, 8976), (2063, 8720), (2063, 29712), (2063, 28688), (2063, 8208), (2063, 24592)]
private def lf_10 : List (Nat × Nat) := [(23559, 8216), (23591, 8216), (23623, 8216), (23687, 8216), (23815, 8216), (24071, 8216), (2930, 29709), (2827, 29700), (23575, 8200), (23573, 9098), (23575, 8968), (23575, 8712), (2063, 29696), (2063, 28672), (2063, 24576), (2158, 8209), (2081, 29724), (2241, 29724), (2177, 29724), (2158, 8977), (2158, 8721), (2158, 29713), (2049, 29724), (2158, 28689), (2158, 24593), (2835, 29708), (2073, 30598), (3085, 8978), (3085, 9202), (3085, 9170), (3085, 9106), (3087, 8976)]
private def lf_11 : List (Nat × Nat) := [(3087, 8720), (3087, 28688), (3087, 8208), (3087, 24592), (3182, 8209), (3182, 8977), (3182, 8721), (3182, 28689), (3182, 24593), (3946, 8213), (3081, 8982), (3851, 8212), (3081, 9206), (3081, 9174), (3081, 9110), (3081, 8980), (3081, 8724), (2150, 29721), (3851, 28692), (3851, 24596), (2053, 29720), (2055, 29720), (2087, 29720), (2119, 29720), (2183, 29720), (2311, 29720), (2567, 29720), (3946, 28693), (3946, 24597), (22541, 8978), (22541, 9202), (22541, 9170)]
private def lf_12 : List (Nat × Nat) := [(22541, 9106), (22543, 8976), (22543, 8720), (22543, 8208), (22638, 8209), (22638, 8977), (22638, 8721), (2835, 28680), (23402, 8213), (23561, 8982), (23307, 8212), (23561, 9206), (23561, 9174), (23561, 9110), (23561, 8980), (23561, 8724), (2174, 29697), (3097, 29574), (3097, 29444), (3097, 29188), (3097, 25478), (3097, 25348), (3097, 25092), (23402, 9237), (22537, 10006), (23307, 9236), (22537, 10230), (22537, 10198), (22537, 10134), (22537, 10004), (22537, 9748), (3174, 28697)]
private def lf_13 : List (Nat × Nat) := [(22529, 9244), (22561, 9244), (22721, 9244), (22657, 9244), (19814, 12305), (20070, 12305), (23553, 8220), (2174, 28673), (2174, 24577), (18457, 14214), (3079, 28696), (3111, 28696), (3143, 28696), (3207, 28696), (3335, 28696), (3591, 28696), (7175, 8216), (7018, 25621), (7207, 8216), (7239, 8216), (7303, 8216), (7431, 8216), (7687, 8216), (7189, 8970), (7191, 8200), (7189, 9194), (7189, 9162), (7189, 9098), (7191, 8968), (7191, 8712), (22541, 10002), (22543, 9232)]
private def lf_14 : List (Nat × Nat) := [(22541, 10226), (22541, 10194), (22541, 10130), (22543, 10000), (22543, 9744), (3077, 29450), (3079, 28680), (3077, 29674), (3077, 29642), (3077, 29578), (3079, 29448), (3079, 29192), (6151, 25624), (6159, 25616), (6191, 25616), (6223, 25616), (6287, 25616), (6415, 25616), (6671, 25616), (7173, 8970), (7175, 8200), (7173, 9194), (7173, 9162), (7173, 9098), (7175, 8968), (7175, 8712), (8042, 24597), (2053, 28696), (2055, 28696), (2087, 28696), (2119, 28696), (2183, 28696)]
private def lf_15 : List (Nat × Nat) := [(2311, 28696), (2567, 28696), (19463, 12304), (19495, 12304), (19527, 12304), (19591, 12304), (19719, 12304), (19975, 12304), (23559, 8200), (23557, 9194), (23557, 9162), (23557, 9098), (23559, 8968), (23559, 8712), (18439, 12304), (6159, 24592), (6191, 24592), (6223, 24592), (6287, 24592), (6415, 24592), (6671, 24592), (7183, 24592), (2077, 30466), (2843, 29700), (2077, 30690), (2077, 30658), (2077, 30594), (2079, 30464), (2079, 30208), (23591, 8200), (23623, 8200), (23687, 8200)]
private def lf_16 : List (Nat × Nat) := [(23815, 8200), (24071, 8200), (2077, 29442), (2077, 29666), (2077, 29634), (2077, 29570), (2079, 29440), (2079, 29184), (2077, 8962), (2077, 9186), (2077, 9154), (2077, 9090), (2079, 8960), (2079, 8704), (2077, 25346), (2077, 25570), (2077, 25538), (2077, 25474), (2079, 25344), (2079, 25088)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 130 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 130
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

private def g_s1 : Graph := extend g_0 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 13 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 13 5

private def g_s3 : Graph := extend g_s2 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 16 (extend g_s3 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 33 (extend g_s3 7 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 34 (extend g_s3 7 9) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2819) (b := 29932) sub' (by decide)
  · exact good_sound (a := 2819) (b := 8424) sub' (by decide)
  · exact sound deg 6 16 _ sub' cert_1
  · exact good_sound (a := 2079) (b := 8416) sub' (by decide)
  · exact good_sound (a := 2079) (b := 8416) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 33 _ sub' cert_2
  · exact sound deg 2 34 _ sub' cert_3
  · exact good_sound (a := 2079) (b := 29920) sub' (by decide)
  · exact good_sound (a := 2272) (b := 30495) sub' (by decide)
  · exact good_sound (a := 2079) (b := 28896) sub' (by decide)
  · exact good_sound (a := 2079) (b := 8416) sub' (by decide)
  · exact good_sound (a := 2079) (b := 24800) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2842) (b := 29925) sub' (by decide)
  · exact good_sound (a := 2076) (b := 9187) sub' (by decide)
  · exact good_sound (a := 2072) (b := 30695) sub' (by decide)
  · exact good_sound (a := 2064) (b := 30703) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2906) (b := 29733) sub' (by decide)
  · exact good_sound (a := 2970) (b := 29733) sub' (by decide)
  · exact good_sound (a := 2840) (b := 29927) sub' (by decide)
  · exact good_sound (a := 2584) (b := 30183) sub' (by decide)
  · exact good_sound (a := 3096) (b := 9187) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 22552) (b := 9187) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 18456) (b := 14311) sub' (by decide)

private def g_s4 : Graph := extend g_s1 13 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 36 (extend g_s4 5 7) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 5 13

private def g_s6 : Graph := extend g_s5 7 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 39 (extend g_s6 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 50 (extend g_s6 4 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 67 (extend g_s6 4 9) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 5 39 _ sub' cert_5
  · exact good_sound (a := 2819) (b := 29916) sub' (by decide)
  · exact good_sound (a := 2819) (b := 8408) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2819) (b := 8432) sub' (by decide)
  · exact good_sound (a := 2819) (b := 8400) sub' (by decide)
  · exact good_sound (a := 2819) (b := 8400) sub' (by decide)
  · exact sound deg 6 50 _ sub' cert_6
  · exact sound deg 3 67 _ sub' cert_7
  · exact good_sound (a := 2819) (b := 29912) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2819) (b := 28888) sub' (by decide)
  · exact good_sound (a := 2819) (b := 8400) sub' (by decide)
  · exact good_sound (a := 2819) (b := 24792) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 69 (extend g_s5 7 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 70 (extend g_s5 7 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2819) (b := 29900) sub' (by decide)
  · exact good_sound (a := 2819) (b := 8392) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 2079) (b := 8416) sub' (by decide)
  · exact good_sound (a := 2079) (b := 8384) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 69 _ sub' cert_8
  · exact sound deg 2 70 _ sub' cert_9
  · exact good_sound (a := 2079) (b := 29888) sub' (by decide)
  · exact good_sound (a := 2272) (b := 30495) sub' (by decide)
  · exact good_sound (a := 2079) (b := 28864) sub' (by decide)
  · exact good_sound (a := 2079) (b := 8384) sub' (by decide)
  · exact good_sound (a := 2079) (b := 24768) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2874) (b := 29893) sub' (by decide)
  · exact good_sound (a := 2108) (b := 9155) sub' (by decide)
  · exact good_sound (a := 2104) (b := 30663) sub' (by decide)
  · exact good_sound (a := 2096) (b := 30671) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 36 _ sub' cert_4
  · exact good_sound (a := 2872) (b := 29895) sub' (by decide)
  · exact good_sound (a := 2616) (b := 30151) sub' (by decide)
  · exact good_sound (a := 3128) (b := 9155) sub' (by decide)
  · exact good_sound (a := 2080) (b := 30687) sub' (by decide)
  · exact good_sound (a := 22584) (b := 9155) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 18488) (b := 14279) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 71 (extend g_s1 13 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 72 (extend g_s1 13 9) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2938) (b := 29701) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 2819) (b := 29708) sub' (by decide)
  · exact good_sound (a := 2819) (b := 8200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact node_4 deg sub'
  · exact good_sound (a := 2938) (b := 29829) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_10
  · exact sound deg 2 72 _ sub' cert_11
  · exact good_sound (a := 2079) (b := 29696) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2079) (b := 28672) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2079) (b := 24576) sub' (by decide)

private def g_s7 : Graph := extend g_0 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 74 (extend g_s7 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 4 77 (extend g_s7 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 82 (extend g_s7 3 10) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 89 (extend g_s8 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 98 (extend g_s8 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 5 101 (extend g_s8 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 5 111 (extend g_s8 4 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 4 119 (extend g_s8 4 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 22541) (b := 8978) sub' (by decide)
  · exact sound deg 5 89 _ sub' cert_15
  · exact sound deg 4 98 _ sub' cert_16
  · exact absurd rfl hne
  · exact good_sound (a := 22541) (b := 9202) sub' (by decide)
  · exact good_sound (a := 22541) (b := 9170) sub' (by decide)
  · exact good_sound (a := 22541) (b := 9106) sub' (by decide)
  · exact good_sound (a := 22543) (b := 8976) sub' (by decide)
  · exact good_sound (a := 22543) (b := 8720) sub' (by decide)
  · exact sound deg 5 101 _ sub' cert_17
  · exact absurd (by decide) hn
  · exact sound deg 5 111 _ sub' cert_18
  · exact good_sound (a := 22543) (b := 8208) sub' (by decide)
  · exact sound deg 4 119 _ sub' cert_19

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 74 _ sub' cert_12
  · exact good_sound (a := 2922) (b := 29717) sub' (by decide)
  · exact sound deg 4 77 _ sub' cert_13
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2922) (b := 29717) sub' (by decide)
  · exact good_sound (a := 2922) (b := 29717) sub' (by decide)
  · exact good_sound (a := 3050) (b := 29717) sub' (by decide)
  · exact good_sound (a := 2922) (b := 29717) sub' (by decide)
  · exact good_sound (a := 2922) (b := 29717) sub' (by decide)
  · exact sound deg 4 82 _ sub' cert_14
  · exact good_sound (a := 2922) (b := 29717) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 19306) (b := 13333) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 122 (extend g_0 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 124 (extend g_0 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 126 (extend g_0 9 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 3 128 (extend g_0 9 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 2914) (b := 29725) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 2914) (b := 29725) sub' (by decide)
  · exact good_sound (a := 2914) (b := 29725) sub' (by decide)
  · exact good_sound (a := 3042) (b := 29725) sub' (by decide)
  · exact good_sound (a := 2914) (b := 29725) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 122 _ sub' cert_20
  · exact good_sound (a := 2914) (b := 29725) sub' (by decide)
  · exact sound deg 3 124 _ sub' cert_21
  · exact sound deg 3 126 _ sub' cert_22
  · exact sound deg 3 128 _ sub' cert_23

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30075

theorem PEqualNP.Outside.L_lib_30075 : let N : List (List ℕ) := [[1, 2], [2, 8], [3, 10], [4, 13], [0, 11], [0, 6], [1, 7], [0, 1], [2, 9], [2, 3], [3, 12], [0, 5], [13, 14], [4, 11], [3, 13]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 11 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30075.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
