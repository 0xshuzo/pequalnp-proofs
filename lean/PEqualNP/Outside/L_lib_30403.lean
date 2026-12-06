import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30403

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 10], [5, 11], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [4, 5], [5, 6], [6, 13], [0, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 6 ∧ q 0 = 14 ∧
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
  a.testBit 6 && b.testBit 14 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 6 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 14 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [1, 138, 33, 138, 0, 0, 49, 53, 68, 139, 0, 88, 92, 132, 138, 138]), (6, [0, 2, 140, 6, 141, 142, 0, 143, 144, 145, 9, 146, 147, 148, 0, 30]), (2, [149, 3, 0, 0, 0, 150, 4, 149, 149, 149, 151, 5, 152, 153, 149, 149]), (9, [154, 0, 0, 155, 156, 157, 154, 154, 154, 0, 158, 159, 160, 161, 162, 162]), (11, [163, 164, 163, 164, 164, 0, 0, 163, 163, 165, 164, 0, 166, 167, 164, 164]), (4, [168, 169, 168, 169, 0, 0, 170, 168, 168, 171, 169, 0, 172, 173, 169, 169]), (2, [174, 174, 0, 0, 0, 175, 7, 174, 174, 174, 176, 8, 177, 178, 174, 174]), (11, [179, 164, 179, 164, 164, 0, 0, 179, 179, 165, 164, 0, 180, 181, 164, 164]), (4, [182, 169, 182, 169, 0, 0, 183, 182, 182, 171, 169, 0, 184, 185, 169, 169]), (11, [186, 186, 186, 186, 186, 0, 0, 186, 186, 186, 10, 0, 187, 188, 186, 186]), (2, [164, 189, 0, 0, 0, 190, 164, 164, 164, 191, 11, 29, 192, 193, 189, 189]), (3, [194, 195, 194, 0, 0, 196, 12, 194, 194, 197, 0, 28, 198, 199, 195, 195]), (1, [200, 0, 0, 0, 201, 202, 13, 200, 200, 203, 201, 201, 204, 205, 206, 206]), (4, [207, 208, 207, 208, 0, 0, 14, 207, 207, 209, 21, 0, 210, 211, 208, 208]), (9, [212, 0, 0, 213, 15, 214, 212, 212, 212, 0, 18, 215, 216, 217, 218, 218]), (13, [0, 219, 220, 219, 221, 219, 0, 16, 17, 222, 219, 223, 219, 0, 219, 219]), (0, [0, 0, 224, 225, 226, 227, 228, 0, 229, 230, 231, 232, 233, 234, 235, 235]), (7, [236, 0, 237, 238, 239, 240, 236, 0, 0, 241, 242, 243, 244, 245, 246, 246]), (13, [0, 219, 247, 219, 221, 219, 0, 19, 20, 222, 219, 223, 219, 0, 219, 219]), (0, [0, 0, 224, 225, 226, 227, 228, 0, 229, 248, 231, 232, 233, 234, 235, 235]), (7, [236, 0, 237, 238, 239, 240, 236, 0, 0, 249, 242, 243, 244, 245, 246, 246]), (9, [212, 0, 0, 213, 22, 214, 212, 212, 212, 0, 25, 250, 216, 217, 218, 218]), (13, [0, 221, 251, 221, 221, 221, 0, 23, 24, 252, 253, 221, 221, 0, 221, 221]), (0, [0, 0, 254, 225, 255, 227, 228, 0, 256, 257, 231, 232, 233, 234, 235, 235]), (7, [236, 0, 258, 238, 259, 240, 236, 0, 0, 260, 242, 243, 244, 245, 246, 246]), (13, [0, 221, 247, 221, 221, 221, 0, 26, 27, 252, 253, 221, 221, 0, 221, 221]), (0, [0, 0, 254, 225, 255, 227, 228, 0, 256, 248, 231, 232, 233, 234, 235, 235]), (7, [236, 0, 258, 238, 259, 240, 236, 0, 0, 249, 242, 243, 244, 245, 246, 246]), (4, [207, 208, 207, 208, 0, 0, 261, 207, 207, 209, 261, 0, 210, 211, 208, 208]), (4, [207, 169, 207, 169, 0, 0, 262, 207, 207, 171, 169, 0, 210, 211, 169, 169]), (15, [0, 0, 263, 31, 264, 265, 266, 267, 268, 269, 32, 270, 271, 272, 273, 0]), (1, [274, 0, 0, 0, 275, 276, 277, 274, 274, 278, 279, 280, 281, 282, 283, 283])]
private def br_1 : List (Nat × List Nat) := [(3, [284, 285, 284, 0, 0, 286, 287, 284, 284, 288, 0, 289, 290, 291, 285, 285]), (6, [0, 34, 292, 35, 141, 142, 0, 293, 294, 295, 40, 146, 147, 148, 0, 41]), (9, [296, 0, 0, 297, 298, 299, 296, 296, 296, 0, 300, 301, 302, 303, 304, 304]), (1, [305, 0, 0, 0, 306, 307, 36, 305, 305, 278, 308, 309, 310, 311, 283, 283]), (9, [296, 0, 0, 37, 298, 299, 296, 296, 296, 0, 312, 301, 302, 303, 313, 313]), (2, [174, 314, 0, 0, 0, 175, 38, 174, 174, 174, 315, 39, 177, 178, 314, 314]), (11, [179, 164, 316, 164, 164, 0, 0, 179, 179, 165, 164, 0, 180, 181, 164, 164]), (4, [182, 169, 317, 169, 0, 0, 183, 318, 319, 171, 169, 0, 184, 185, 169, 169]), (2, [189, 189, 0, 0, 0, 320, 321, 189, 189, 189, 321, 322, 323, 324, 189, 189]), (9, [296, 0, 0, 325, 298, 299, 296, 296, 296, 0, 326, 301, 302, 303, 327, 42]), (8, [328, 43, 0, 329, 330, 331, 328, 328, 0, 0, 332, 333, 334, 335, 336, 46]), (15, [0, 0, 337, 44, 264, 265, 266, 338, 339, 340, 45, 270, 271, 272, 273, 0]), (1, [341, 0, 0, 0, 342, 343, 341, 344, 345, 346, 347, 348, 349, 350, 283, 283]), (2, [351, 352, 0, 0, 0, 353, 354, 355, 356, 357, 358, 359, 360, 361, 358, 358]), (15, [0, 0, 337, 47, 264, 265, 266, 338, 339, 340, 48, 270, 271, 272, 273, 0]), (1, [341, 0, 0, 0, 342, 343, 341, 344, 362, 346, 347, 348, 349, 350, 283, 283]), (2, [351, 352, 0, 0, 0, 353, 354, 355, 356, 357, 358, 359, 360, 361, 358, 358]), (6, [0, 363, 292, 364, 365, 50, 0, 293, 294, 366, 367, 146, 51, 52, 0, 368]), (11, [369, 369, 369, 369, 369, 0, 0, 369, 369, 369, 369, 0, 370, 371, 369, 369]), (5, [372, 372, 372, 372, 372, 0, 0, 372, 372, 372, 372, 372, 0, 373, 372, 372]), (12, [374, 374, 374, 374, 374, 374, 0, 374, 374, 374, 374, 374, 0, 0, 374, 374]), (0, [0, 0, 375, 54, 376, 377, 378, 0, 379, 380, 61, 381, 382, 383, 63, 64]), (6, [0, 384, 140, 55, 141, 142, 0, 385, 144, 386, 60, 146, 147, 148, 0, 387]), (1, [305, 0, 0, 0, 388, 307, 56, 389, 390, 391, 392, 393, 310, 311, 394, 394]), (9, [313, 0, 0, 395, 57, 396, 395, 313, 313, 0, 397, 398, 399, 400, 313, 313]), (2, [174, 401, 0, 0, 0, 175, 58, 402, 403, 404, 405, 59, 177, 178, 401, 401]), (11, [179, 406, 406, 164, 406, 0, 0, 407, 408, 409, 164, 0, 180, 181, 406, 406]), (4, [182, 410, 410, 169, 0, 0, 183, 411, 412, 413, 169, 0, 184, 185, 410, 410]), (1, [200, 0, 0, 0, 388, 202, 414, 389, 390, 391, 392, 415, 204, 205, 394, 394]), (6, [0, 416, 417, 418, 141, 142, 0, 419, 420, 421, 62, 146, 147, 148, 0, 422]), (2, [189, 423, 0, 0, 0, 320, 424, 425, 426, 427, 424, 428, 323, 324, 423, 423]), (6, [0, 429, 430, 431, 141, 142, 0, 432, 433, 434, 435, 146, 147, 148, 0, 436])]
private def br_2 : List (Nat × List Nat) := [(6, [0, 429, 430, 431, 141, 142, 0, 432, 433, 434, 435, 146, 147, 148, 0, 65]), (15, [0, 0, 263, 66, 264, 265, 266, 437, 268, 269, 67, 270, 271, 272, 438, 0]), (1, [439, 0, 0, 0, 440, 441, 439, 274, 274, 442, 279, 443, 444, 445, 283, 283]), (2, [351, 352, 0, 0, 0, 353, 446, 355, 355, 355, 355, 447, 360, 361, 355, 355]), (6, [0, 69, 140, 71, 141, 142, 0, 293, 294, 295, 81, 146, 147, 148, 0, 82]), (7, [448, 0, 449, 450, 451, 452, 448, 0, 0, 70, 453, 454, 455, 456, 457, 457]), (9, [458, 0, 0, 459, 460, 461, 458, 458, 462, 0, 463, 464, 465, 466, 462, 462]), (1, [305, 0, 0, 0, 467, 307, 72, 305, 305, 278, 468, 469, 310, 311, 283, 283]), (9, [313, 0, 0, 470, 73, 396, 470, 313, 313, 0, 397, 471, 399, 400, 313, 313]), (7, [448, 0, 449, 74, 451, 452, 448, 0, 0, 460, 472, 454, 455, 456, 473, 473]), (0, [0, 0, 474, 75, 475, 476, 477, 0, 78, 478, 418, 479, 480, 481, 431, 431]), (2, [174, 401, 0, 0, 0, 175, 76, 402, 403, 404, 482, 77, 177, 178, 401, 401]), (11, [179, 406, 406, 164, 406, 0, 0, 407, 408, 409, 164, 0, 180, 181, 406, 406]), (4, [182, 410, 410, 169, 0, 0, 183, 411, 412, 413, 169, 0, 184, 185, 410, 410]), (2, [174, 483, 0, 0, 0, 175, 79, 484, 485, 486, 487, 80, 177, 178, 483, 483]), (11, [179, 488, 488, 164, 488, 0, 0, 489, 490, 491, 164, 0, 180, 181, 488, 488]), (4, [182, 492, 492, 169, 0, 0, 183, 493, 494, 495, 169, 0, 184, 185, 492, 492]), (2, [189, 189, 0, 0, 0, 320, 496, 189, 189, 189, 496, 497, 323, 324, 189, 189]), (7, [448, 0, 449, 498, 451, 452, 448, 0, 0, 83, 499, 454, 455, 456, 500, 85]), (8, [501, 502, 0, 502, 84, 503, 504, 501, 0, 0, 502, 505, 506, 507, 502, 502]), (2, [351, 508, 0, 0, 0, 353, 509, 351, 351, 510, 511, 512, 360, 361, 508, 508]), (15, [0, 0, 263, 86, 264, 265, 266, 513, 514, 515, 87, 270, 271, 272, 438, 0]), (1, [516, 0, 0, 0, 517, 518, 516, 519, 274, 520, 279, 521, 522, 523, 283, 283]), (2, [351, 352, 0, 0, 0, 353, 524, 355, 356, 356, 356, 525, 360, 361, 356, 356]), (6, [0, 526, 292, 527, 365, 89, 0, 293, 294, 528, 529, 146, 90, 91, 0, 530]), (11, [369, 369, 369, 369, 369, 0, 0, 369, 369, 369, 369, 0, 370, 371, 369, 369]), (5, [372, 372, 372, 372, 372, 0, 0, 372, 372, 372, 372, 372, 0, 373, 372, 372]), (12, [374, 374, 374, 374, 374, 374, 0, 374, 374, 374, 374, 374, 0, 0, 374, 374]), (13, [0, 531, 93, 531, 100, 253, 0, 107, 119, 532, 531, 126, 531, 0, 531, 531]), (6, [0, 94, 533, 95, 534, 535, 0, 536, 537, 538, 96, 146, 97, 98, 0, 99]), (5, [539, 540, 539, 540, 539, 0, 0, 539, 539, 541, 540, 539, 0, 542, 540, 540]), (5, [543, 540, 543, 540, 543, 0, 0, 543, 543, 541, 540, 543, 0, 544, 540, 540])]
private def br_3 : List (Nat × List Nat) := [(5, [545, 540, 545, 540, 545, 0, 0, 545, 545, 541, 540, 545, 0, 546, 540, 540]), (5, [372, 372, 372, 372, 372, 0, 0, 372, 372, 372, 372, 372, 0, 373, 372, 372]), (12, [374, 374, 374, 374, 374, 374, 0, 374, 374, 374, 374, 374, 0, 0, 374, 374]), (5, [547, 540, 547, 540, 547, 0, 0, 547, 547, 541, 540, 547, 0, 548, 540, 540]), (6, [0, 101, 533, 102, 534, 535, 0, 536, 537, 538, 103, 146, 104, 105, 0, 106]), (5, [539, 540, 539, 540, 539, 0, 0, 539, 539, 541, 540, 539, 0, 542, 540, 540]), (2, [549, 174, 0, 0, 0, 175, 549, 549, 549, 550, 551, 552, 177, 178, 174, 174]), (5, [545, 540, 545, 540, 545, 0, 0, 545, 545, 541, 540, 545, 0, 546, 540, 540]), (5, [372, 372, 372, 372, 372, 0, 0, 372, 372, 372, 372, 372, 0, 373, 372, 372]), (12, [374, 374, 374, 374, 374, 374, 0, 374, 374, 374, 374, 374, 0, 0, 374, 374]), (5, [547, 540, 547, 540, 547, 0, 0, 547, 547, 541, 540, 547, 0, 548, 540, 540]), (0, [0, 0, 553, 108, 554, 555, 228, 0, 556, 557, 110, 232, 112, 114, 116, 117]), (5, [109, 558, 558, 540, 558, 0, 0, 559, 560, 561, 540, 558, 0, 562, 558, 558]), (6, [0, 563, 533, 543, 534, 535, 0, 564, 537, 565, 545, 146, 372, 566, 0, 567]), (5, [111, 540, 568, 540, 568, 0, 0, 569, 570, 541, 540, 568, 0, 571, 540, 540]), (6, [0, 572, 573, 574, 534, 535, 0, 575, 576, 577, 545, 146, 372, 566, 0, 578]), (5, [113, 579, 579, 579, 579, 0, 0, 580, 581, 582, 579, 579, 0, 583, 579, 579]), (6, [0, 584, 585, 586, 534, 535, 0, 587, 588, 589, 590, 146, 372, 566, 0, 591]), (6, [0, 592, 593, 594, 534, 535, 0, 595, 596, 597, 598, 146, 599, 115, 0, 600]), (12, [374, 374, 374, 374, 374, 374, 0, 374, 374, 374, 374, 374, 0, 0, 374, 374]), (6, [0, 429, 430, 431, 534, 535, 0, 601, 433, 434, 435, 146, 602, 603, 0, 436]), (6, [0, 429, 430, 431, 534, 535, 0, 601, 433, 434, 435, 146, 602, 603, 0, 118]), (5, [547, 540, 547, 540, 547, 0, 0, 547, 547, 541, 540, 547, 0, 548, 540, 540]), (6, [0, 120, 533, 121, 534, 535, 0, 536, 537, 538, 122, 146, 123, 124, 0, 125]), (5, [539, 540, 539, 540, 539, 0, 0, 539, 539, 541, 540, 539, 0, 542, 540, 540]), (5, [543, 540, 543, 540, 543, 0, 0, 543, 543, 541, 540, 543, 0, 544, 540, 540]), (5, [545, 540, 545, 540, 545, 0, 0, 545, 545, 541, 540, 545, 0, 546, 540, 540]), (5, [372, 372, 372, 372, 372, 0, 0, 372, 372, 372, 372, 372, 0, 373, 372, 372]), (12, [374, 374, 374, 374, 374, 374, 0, 374, 374, 374, 374, 374, 0, 0, 374, 374]), (5, [547, 540, 547, 540, 547, 0, 0, 547, 547, 541, 540, 547, 0, 548, 540, 540]), (11, [127, 604, 128, 604, 129, 0, 0, 130, 131, 605, 604, 0, 604, 604, 604, 604]), (6, [0, 163, 606, 179, 607, 370, 0, 608, 609, 610, 186, 146, 611, 612, 0, 613])]
private def br_4 : List (Nat × List Nat) := [(6, [0, 163, 533, 179, 607, 370, 0, 536, 537, 610, 186, 146, 611, 612, 0, 613]), (6, [0, 163, 533, 179, 534, 370, 0, 536, 537, 610, 186, 146, 611, 612, 0, 613]), (6, [0, 163, 606, 179, 607, 370, 0, 536, 609, 610, 186, 146, 611, 612, 0, 613]), (6, [0, 163, 606, 179, 607, 370, 0, 536, 537, 610, 186, 146, 611, 612, 0, 613]), (6, [0, 133, 614, 134, 615, 616, 0, 617, 618, 619, 135, 146, 620, 136, 0, 137]), (12, [621, 622, 621, 622, 621, 622, 0, 621, 621, 623, 622, 621, 0, 0, 622, 622]), (12, [624, 622, 624, 622, 624, 622, 0, 624, 624, 623, 622, 624, 0, 0, 622, 622]), (12, [625, 622, 625, 622, 625, 622, 0, 625, 625, 623, 622, 625, 0, 0, 622, 622]), (12, [374, 374, 374, 374, 374, 374, 0, 374, 374, 374, 374, 374, 0, 0, 374, 374]), (12, [626, 622, 626, 622, 626, 622, 0, 626, 626, 623, 622, 626, 0, 0, 622, 622])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(501, 50186), (501, 50698), (116, 51083), (112, 51087), (96, 51087), (500, 50187), (372, 50315), (628, 50315), (2112, 63423), (4160, 51087), (8256, 51087), (122, 50053), (2138, 62373), (122, 51077), (122, 62341), (122, 58245), (961, 49158), (1993, 49158), (1009, 49158), (993, 49158), (1985, 49158), (3009, 49158), (5057, 49158), (9153, 49158), (70, 50049), (1130, 52117), (453, 52250), (453, 52762), (1130, 64405), (1130, 60309), (1130, 50069), (2501, 50202)]
private def lf_1 : List (Nat × Nat) := [(90, 64421), (2501, 50714), (1130, 62357), (1130, 58261), (120, 50055), (2136, 62375), (120, 51079), (120, 62343), (120, 58247), (1128, 52119), (1128, 64407), (1128, 60311), (1128, 50071), (88, 64423), (1128, 62359), (1128, 58263), (1120, 52127), (1120, 64415), (1120, 60319), (1120, 50055), (485, 52250), (965, 52250), (4549, 52250), (8645, 52250), (1120, 50063), (1477, 49162), (3152, 62383), (1477, 49674), (1120, 62351), (1120, 58255), (1120, 50051), (461, 52242)]
private def lf_2 : List (Nat × Nat) := [(3152, 62371), (461, 49666), (1120, 62339), (1120, 58243), (461, 49154), (1120, 50079), (1477, 49178), (1477, 49690), (1120, 62367), (1120, 58271), (961, 52254), (969, 52246), (993, 52254), (1104, 64417), (5057, 52254), (9153, 52254), (1104, 50049), (469, 62506), (977, 62510), (1477, 63546), (469, 63018), (469, 64554), (85, 63402), (73, 65462), (81, 63406), (97, 52254), (65, 65470), (341, 62634), (593, 62894), (1089, 64446), (2113, 63422), (4161, 52254)]
private def lf_3 : List (Nat × Nat) := [(8257, 52254), (1104, 49153), (193, 65342), (213, 63274), (201, 65334), (209, 63278), (225, 52254), (721, 62766), (1217, 64318), (2241, 63294), (4289, 52254), (8385, 52254), (1104, 49281), (1985, 63550), (1601, 63934), (1729, 63806), (3009, 50206), (3025, 62510), (1477, 64058), (2517, 62506), (1093, 64442), (2129, 63406), (1349, 63674), (1605, 63674), (1221, 64314), (2257, 63278), (2769, 62766), (1104, 64431), (1104, 64423), (32884, 18315), (32880, 18319), (32864, 18319)]
private def lf_4 : List (Nat × Nat) := [(32832, 32703), (33268, 17419), (33140, 17547), (33396, 17547), (34880, 30655), (36928, 18319), (41024, 18319), (1103, 49152), (32888, 17283), (32882, 18317), (32866, 18317), (32834, 32701), (1485, 49666), (32888, 18307), (34882, 30653), (36930, 18317), (41026, 18317), (1485, 49154), (33888, 17295), (501, 49162), (35920, 29615), (32842, 31669), (501, 49674), (34890, 29621), (33888, 29583), (33888, 25487), (2132, 63403), (2516, 62507), (2388, 62635), (2644, 62635), (961, 50190), (2134, 63401)]
private def lf_5 : List (Nat × Nat) := [(1009, 50190), (993, 50190), (2142, 63393), (3009, 50190), (5057, 50190), (9153, 50190), (1102, 50049), (120, 50051), (1100, 64435), (2136, 62371), (2136, 63395), (1100, 64419), (120, 62339), (120, 58243), (2136, 63393), (120, 50049), (1017, 49158), (1017, 50182), (2025, 51222), (2025, 49174), (984, 63527), (856, 63655), (3152, 62375), (1092, 64443), (3140, 62395), (1120, 62343), (1120, 58247), (34902, 30633), (34910, 30625), (33870, 17281), (449, 50190), (34902, 30121)]
private def lf_6 : List (Nat × Nat) := [(497, 50190), (481, 50190), (34910, 30113), (2497, 50190), (4545, 50190), (8641, 50190), (33870, 16769), (34900, 30635), (1103, 50048), (1103, 49920), (1103, 49664), (67, 50188), (115, 50188), (99, 50188), (195, 50188), (323, 50188), (579, 50188), (34904, 30627), (2115, 50188), (4163, 50188), (8259, 50188), (32890, 17285), (33888, 17287), (34906, 29605), (33860, 31675), (123, 51076), (123, 50948), (123, 50692), (123, 50180), (35908, 29627), (32890, 29573), (32890, 25477)]
private def lf_7 : List (Nat × Nat) := [(835, 50188), (1098, 64437), (1096, 64439), (2128, 63407), (1610, 63925), (1088, 64447), (33866, 31669), (96, 53151), (96, 65439), (96, 61343), (4160, 53183), (4160, 61375), (8256, 57279), (117, 51082), (113, 51086), (97, 51086), (65, 51086), (373, 50314), (629, 50314), (2113, 51086), (4161, 51086), (8257, 51086), (2134, 62505), (2262, 62505), (2646, 62505), (34902, 29737), (1484, 63539), (121, 50050), (121, 49922), (121, 49666), (121, 51074), (1484, 63523)]
private def lf_8 : List (Nat × Nat) := [(121, 49154), (1992, 63543), (2136, 62369), (120, 51073), (4040, 61495), (120, 62337), (120, 58241), (121, 49158), (121, 50054), (121, 49926), (121, 49670), (121, 51078), (1129, 51222), (1129, 52118), (1129, 51990), (1129, 51734), (1129, 49174), (1129, 50070), (1129, 49942), (1129, 49686), (1218, 63545), (3266, 61497), (2142, 62497), (2140, 62497), (2136, 62497), (2270, 62497), (2396, 62497), (2654, 62497), (34910, 29729), (1121, 49158), (1476, 63547), (1121, 50054)]
private def lf_9 : List (Nat × Nat) := [(1121, 49926), (1121, 49670), (3524, 61499), (126, 49153), (124, 49153), (120, 49153), (1230, 49153), (380, 49153), (638, 49153), (1120, 49153), (32894, 16385), (35284, 29739), (127, 49152), (67, 51084), (115, 51084), (99, 51084), (579, 50572), (2115, 51084), (4163, 51084), (8259, 51084), (34244, 30779), (36292, 28731), (193, 50958), (245, 50954), (2134, 62633), (241, 50958), (225, 50958), (2142, 62625), (2241, 50958), (4289, 50958), (8385, 50958), (126, 49281)]
private def lf_10 : List (Nat × Nat) := [(705, 50446), (118, 51081), (753, 50446), (737, 50446), (126, 50049), (126, 51073), (2753, 50446), (4801, 50446), (8897, 50446), (1356, 63667), (120, 51075), (1356, 63651), (1864, 63671), (3912, 61623), (2136, 62625), (120, 49281), (117, 50954), (113, 50958), (97, 50958), (65, 50958), (625, 50446), (2113, 50958), (4161, 50958), (8257, 50958), (121, 50950), (249, 49158), (881, 49286), (249, 49926), (249, 49670), (249, 50950), (1257, 51222), (325, 52378)]
private def lf_11 : List (Nat × Nat) := [(1257, 51990), (1257, 51734), (1257, 49174), (2373, 50330), (1257, 49942), (1257, 49686), (1348, 63675), (3396, 61627), (34902, 29865), (34910, 29857), (32894, 16513), (32894, 16769), (757, 50442), (34910, 29089), (34122, 31413), (36170, 29365), (32894, 29057), (32894, 24961), (497, 49158), (32838, 31153), (497, 49670), (32890, 18309), (34886, 29105), (127, 49280), (35156, 29867), (35412, 29867), (67, 50956), (115, 50956), (99, 50956), (195, 50956), (579, 50444), (2115, 50956)]
private def lf_12 : List (Nat × Nat) := [(4163, 50956), (8259, 50956), (34116, 30907), (36164, 28859), (3146, 62389), (3144, 62391), (3658, 61877), (3136, 62399), (35914, 29621), (501, 62474), (501, 62986), (116, 63371), (112, 63375), (96, 63375), (500, 62475), (372, 62603), (628, 62603), (5194, 52149), (2517, 50218), (2517, 50730), (5194, 60341), (5192, 52151), (5192, 60343), (5184, 52159), (5184, 60351), (37962, 19381), (37962, 27573), (453, 64570), (965, 64570), (120, 63367), (2501, 62522), (117, 63370)]
private def lf_13 : List (Nat × Nat) := [(113, 63374), (97, 63374), (373, 62602), (629, 62602), (5193, 51254), (5193, 52150), (5193, 52022), (5193, 51766), (5193, 60342), (118, 62473), (246, 62473), (630, 62473), (8256, 53183), (32886, 29705), (5185, 51262), (5185, 52158), (5185, 52030), (5185, 60350), (126, 62465), (124, 62465), (120, 62465), (254, 62465), (380, 62465), (638, 62465), (32894, 29697), (4161, 52286), (4161, 53182), (4161, 53054), (4161, 52798), (4161, 61374), (126, 61441), (124, 61441)]
private def lf_14 : List (Nat × Nat) := [(120, 61441), (254, 61441), (380, 61441), (638, 61441), (1120, 61441), (32894, 28673), (126, 57345), (124, 57345), (120, 57345), (254, 57345), (380, 57345), (638, 57345), (1120, 57345), (4160, 57345), (32894, 24577), (254, 49153), (4160, 49153), (8256, 49153), (501, 64522), (501, 65034), (116, 65419), (112, 65423), (500, 64523), (372, 64651), (1642, 51605), (4160, 53151), (8256, 53151), (33898, 19349), (116, 59275), (112, 59279), (96, 59279), (500, 58379)]
private def lf_15 : List (Nat × Nat) := [(372, 58507), (628, 58507), (4160, 59279), (9290, 56245), (2517, 54314), (2517, 54826), (9288, 56247), (9280, 56255), (42058, 23477)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 138 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 138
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

private def g_s1 : Graph := extend g_0 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 6 (extend g_s1 6 3) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 6 10

private def g_s3 : Graph := extend g_s2 11 10

private def g_s4 : Graph := extend g_s3 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 12 (extend g_s4 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 28 (extend g_s4 3 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1120) (b := 50063) sub' (by decide)
  · exact good_sound (a := 1477) (b := 49162) sub' (by decide)
  · exact good_sound (a := 1120) (b := 50063) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3152) (b := 62383) sub' (by decide)
  · exact sound deg 6 12 _ sub' cert_2
  · exact good_sound (a := 1120) (b := 50063) sub' (by decide)
  · exact good_sound (a := 1120) (b := 50063) sub' (by decide)
  · exact good_sound (a := 1477) (b := 49674) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 28 _ sub' cert_3
  · exact good_sound (a := 1120) (b := 62351) sub' (by decide)
  · exact good_sound (a := 1120) (b := 58255) sub' (by decide)
  · exact good_sound (a := 1477) (b := 49162) sub' (by decide)
  · exact good_sound (a := 1477) (b := 49162) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 29 (extend g_s3 2 11) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 453) (b := 52250) sub' (by decide)
  · exact good_sound (a := 1120) (b := 50055) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 485) (b := 52250) sub' (by decide)
  · exact good_sound (a := 453) (b := 52250) sub' (by decide)
  · exact good_sound (a := 453) (b := 52250) sub' (by decide)
  · exact good_sound (a := 453) (b := 52250) sub' (by decide)
  · exact good_sound (a := 965) (b := 52250) sub' (by decide)
  · exact node_4 deg sub'
  · exact sound deg 2 29 _ sub' cert_4
  · exact good_sound (a := 4549) (b := 52250) sub' (by decide)
  · exact good_sound (a := 8645) (b := 52250) sub' (by decide)
  · exact good_sound (a := 1120) (b := 50055) sub' (by decide)
  · exact good_sound (a := 1120) (b := 50055) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1120) (b := 52127) sub' (by decide)
  · exact good_sound (a := 1120) (b := 52127) sub' (by decide)
  · exact good_sound (a := 1120) (b := 52127) sub' (by decide)
  · exact good_sound (a := 1120) (b := 52127) sub' (by decide)
  · exact good_sound (a := 1120) (b := 52127) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1120) (b := 52127) sub' (by decide)
  · exact good_sound (a := 1120) (b := 52127) sub' (by decide)
  · exact good_sound (a := 1120) (b := 52127) sub' (by decide)
  · exact node_3 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 1120) (b := 64415) sub' (by decide)
  · exact good_sound (a := 1120) (b := 60319) sub' (by decide)
  · exact good_sound (a := 1120) (b := 52127) sub' (by decide)
  · exact good_sound (a := 1120) (b := 52127) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 30 (extend g_s1 6 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 116) (b := 51083) sub' (by decide)
  · exact sound deg 3 6 _ sub' cert_1
  · exact good_sound (a := 112) (b := 51087) sub' (by decide)
  · exact good_sound (a := 96) (b := 51087) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 500) (b := 50187) sub' (by decide)
  · exact good_sound (a := 372) (b := 50315) sub' (by decide)
  · exact good_sound (a := 628) (b := 50315) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2112) (b := 63423) sub' (by decide)
  · exact good_sound (a := 4160) (b := 51087) sub' (by decide)
  · exact good_sound (a := 8256) (b := 51087) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 30 _ sub' cert_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 33 (extend g_0 10 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 49 (extend g_0 10 6) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 10 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 54 (extend g_s5 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 61 (extend g_s5 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 63 (extend g_s5 0 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 64 (extend g_s5 0 15) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 117) (b := 51082) sub' (by decide)
  · exact sound deg 6 54 _ sub' cert_8
  · exact good_sound (a := 113) (b := 51086) sub' (by decide)
  · exact good_sound (a := 97) (b := 51086) sub' (by decide)
  · exact good_sound (a := 65) (b := 51086) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 373) (b := 50314) sub' (by decide)
  · exact good_sound (a := 629) (b := 50314) sub' (by decide)
  · exact sound deg 3 61 _ sub' cert_9
  · exact good_sound (a := 2113) (b := 51086) sub' (by decide)
  · exact good_sound (a := 4161) (b := 51086) sub' (by decide)
  · exact good_sound (a := 8257) (b := 51086) sub' (by decide)
  · exact sound deg 2 63 _ sub' cert_10
  · exact sound deg 4 64 _ sub' cert_11

private def g_s6 : Graph := extend g_0 10 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 69 (extend g_s6 6 1) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 72 (extend g_s7 1 6) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 120) (b := 50051) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1356) (b := 63667) sub' (by decide)
  · exact good_sound (a := 2136) (b := 62371) sub' (by decide)
  · exact sound deg 6 72 _ sub' cert_13
  · exact good_sound (a := 120) (b := 50051) sub' (by decide)
  · exact good_sound (a := 120) (b := 50051) sub' (by decide)
  · exact good_sound (a := 1485) (b := 49666) sub' (by decide)
  · exact good_sound (a := 120) (b := 51075) sub' (by decide)
  · exact good_sound (a := 1356) (b := 63651) sub' (by decide)
  · exact good_sound (a := 120) (b := 62339) sub' (by decide)
  · exact good_sound (a := 120) (b := 58243) sub' (by decide)
  · exact good_sound (a := 1485) (b := 49154) sub' (by decide)
  · exact good_sound (a := 1485) (b := 49154) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 81 (extend g_s6 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 82 (extend g_s6 6 15) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 69 _ sub' cert_12
  · exact good_sound (a := 116) (b := 51083) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 112) (b := 51087) sub' (by decide)
  · exact good_sound (a := 96) (b := 51087) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2516) (b := 62507) sub' (by decide)
  · exact good_sound (a := 2388) (b := 62635) sub' (by decide)
  · exact good_sound (a := 2644) (b := 62635) sub' (by decide)
  · exact sound deg 2 81 _ sub' cert_14
  · exact good_sound (a := 2112) (b := 63423) sub' (by decide)
  · exact good_sound (a := 4160) (b := 51087) sub' (by decide)
  · exact good_sound (a := 8256) (b := 51087) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 82 _ sub' cert_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 88 (extend g_0 10 11) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_0 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 93 (extend g_s8 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 100 (extend g_s8 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 4 107 (extend g_s8 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 119 (extend g_s8 13 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 126 (extend g_s8 13 11) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 501) (b := 62474) sub' (by decide)
  · exact sound deg 3 93 _ sub' cert_17
  · exact good_sound (a := 501) (b := 62474) sub' (by decide)
  · exact sound deg 3 100 _ sub' cert_18
  · exact good_sound (a := 2517) (b := 62506) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 107 _ sub' cert_19
  · exact sound deg 3 119 _ sub' cert_20
  · exact good_sound (a := 501) (b := 62986) sub' (by decide)
  · exact good_sound (a := 501) (b := 62474) sub' (by decide)
  · exact sound deg 3 126 _ sub' cert_21
  · exact good_sound (a := 501) (b := 62474) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 501) (b := 62474) sub' (by decide)
  · exact good_sound (a := 501) (b := 62474) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 132 (extend g_0 10 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 501) (b := 50186) sub' (by decide)
  · exact sound deg 6 33 _ sub' cert_6
  · exact good_sound (a := 501) (b := 50186) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 49 _ sub' cert_7
  · exact node_5 deg sub'
  · exact node_6 deg sub'
  · exact good_sound (a := 501) (b := 50698) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 88 _ sub' cert_16
  · exact node_8 deg sub'
  · exact sound deg 3 132 _ sub' cert_22
  · exact good_sound (a := 501) (b := 50186) sub' (by decide)
  · exact good_sound (a := 501) (b := 50186) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30403

theorem PEqualNP.Outside.L_lib_30403 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 10], [5, 11], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [4, 5], [5, 6], [6, 13], [0, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 6 ∧ q 0 = 14 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30403.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
