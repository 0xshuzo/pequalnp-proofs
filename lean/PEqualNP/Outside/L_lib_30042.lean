import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30042

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [2, 9], [3, 4], [5, 12], [3, 5], [11, 14], [1, 7], [2, 8], [1, 2], [2, 10], [2, 4], [0, 1], [5, 13], [5, 11], [11, 15], [0, 11]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 11 ∧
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
  a.testBit 3 && b.testBit 11 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 11 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [1, 141, 32, 0, 0, 0, 38, 54, 142, 141, 141, 141, 143, 144, 86, 110]), (13, [145, 2, 146, 147, 6, 0, 148, 149, 150, 9, 20, 0, 147, 0, 151, 152]), (8, [153, 0, 0, 3, 154, 155, 153, 153, 0, 156, 157, 153, 4, 5, 158, 159]), (2, [160, 161, 0, 0, 0, 162, 160, 160, 160, 161, 161, 161, 163, 164, 165, 166]), (15, [0, 167, 168, 169, 170, 169, 171, 172, 173, 174, 175, 0, 176, 177, 169, 0]), (15, [0, 178, 179, 180, 181, 180, 171, 172, 173, 182, 183, 0, 184, 177, 180, 0]), (10, [185, 186, 0, 7, 0, 187, 185, 185, 188, 186, 0, 186, 189, 190, 191, 192]), (15, [0, 193, 194, 195, 8, 195, 171, 172, 173, 196, 197, 0, 176, 177, 195, 0]), (2, [198, 198, 0, 0, 0, 199, 198, 198, 198, 198, 198, 198, 200, 201, 202, 203]), (1, [204, 0, 0, 10, 205, 206, 204, 204, 207, 0, 208, 209, 210, 211, 212, 213]), (15, [0, 214, 194, 195, 11, 195, 171, 172, 215, 12, 17, 0, 176, 177, 195, 0]), (2, [198, 198, 0, 0, 0, 216, 198, 198, 198, 198, 198, 198, 200, 201, 217, 218]), (2, [219, 219, 0, 0, 0, 216, 219, 219, 219, 13, 15, 219, 220, 221, 217, 218]), (8, [161, 0, 0, 161, 222, 161, 161, 161, 0, 14, 223, 224, 225, 226, 161, 161]), (10, [227, 186, 0, 196, 0, 196, 228, 229, 188, 186, 0, 186, 189, 190, 196, 196]), (8, [161, 0, 0, 161, 222, 161, 161, 161, 0, 16, 230, 224, 225, 226, 161, 161]), (9, [231, 232, 0, 233, 234, 233, 231, 231, 235, 0, 0, 232, 236, 237, 233, 233]), (2, [238, 238, 0, 0, 0, 216, 238, 238, 238, 238, 18, 238, 239, 240, 217, 218]), (8, [161, 0, 0, 161, 222, 161, 161, 161, 0, 19, 241, 242, 225, 226, 161, 161]), (9, [231, 232, 0, 231, 234, 231, 231, 231, 235, 0, 0, 232, 236, 237, 231, 231]), (9, [243, 232, 0, 21, 244, 245, 243, 243, 235, 0, 0, 232, 236, 237, 246, 247]), (1, [248, 0, 0, 22, 249, 250, 248, 248, 207, 0, 27, 209, 210, 211, 251, 252]), (15, [0, 214, 194, 195, 23, 195, 171, 172, 215, 253, 24, 0, 176, 177, 195, 0]), (2, [198, 198, 0, 0, 0, 254, 198, 198, 198, 198, 198, 198, 200, 201, 255, 256]), (2, [238, 238, 0, 0, 0, 254, 238, 238, 238, 238, 25, 238, 239, 240, 255, 256]), (8, [161, 0, 0, 161, 222, 161, 161, 161, 0, 231, 26, 242, 225, 226, 161, 161]), (10, [257, 186, 0, 197, 0, 197, 258, 259, 188, 186, 0, 186, 189, 190, 197, 197]), (15, [0, 260, 194, 195, 28, 195, 171, 172, 173, 233, 29, 0, 176, 177, 195, 0]), (2, [198, 198, 0, 0, 0, 254, 198, 198, 198, 198, 198, 198, 200, 201, 255, 256]), (2, [238, 238, 0, 0, 0, 254, 238, 238, 238, 238, 30, 238, 239, 240, 255, 256]), (8, [161, 0, 0, 161, 222, 161, 161, 161, 0, 231, 31, 242, 225, 226, 161, 161]), (10, [257, 186, 0, 197, 0, 197, 258, 259, 188, 186, 0, 186, 189, 190, 197, 197])]
private def br_1 : List (Nat × List Nat) := [(8, [261, 0, 0, 261, 33, 261, 261, 261, 0, 35, 36, 37, 262, 263, 261, 261]), (13, [145, 154, 146, 147, 34, 0, 148, 149, 150, 264, 265, 0, 147, 0, 151, 152]), (2, [266, 222, 0, 0, 0, 199, 266, 266, 266, 222, 222, 222, 267, 268, 202, 203]), (10, [269, 186, 0, 269, 0, 269, 269, 269, 188, 186, 0, 186, 189, 190, 269, 269]), (10, [270, 186, 0, 270, 0, 270, 270, 270, 188, 186, 0, 186, 189, 190, 270, 270]), (13, [145, 153, 146, 147, 271, 0, 148, 149, 150, 272, 273, 0, 147, 0, 151, 152]), (0, [0, 0, 274, 275, 39, 275, 0, 276, 277, 41, 48, 53, 278, 279, 275, 275]), (13, [145, 280, 146, 147, 40, 0, 281, 149, 150, 282, 283, 0, 147, 0, 151, 152]), (2, [266, 284, 0, 0, 0, 199, 285, 286, 287, 284, 284, 284, 288, 289, 202, 203]), (10, [290, 186, 0, 290, 0, 290, 42, 45, 188, 186, 0, 186, 189, 190, 290, 290]), (13, [145, 291, 146, 147, 185, 0, 292, 149, 150, 43, 44, 0, 147, 0, 151, 152]), (8, [272, 0, 0, 293, 264, 294, 272, 272, 0, 293, 241, 272, 293, 293, 295, 296]), (1, [248, 0, 0, 297, 298, 250, 299, 300, 207, 0, 301, 209, 210, 211, 251, 252]), (13, [145, 291, 146, 147, 185, 0, 292, 149, 150, 46, 47, 0, 147, 0, 151, 152]), (8, [302, 0, 0, 302, 264, 302, 272, 302, 0, 302, 302, 272, 303, 304, 302, 302]), (1, [248, 0, 0, 305, 298, 250, 299, 300, 207, 0, 301, 209, 210, 211, 251, 252]), (10, [306, 186, 0, 306, 0, 306, 49, 51, 188, 186, 0, 186, 189, 190, 306, 306]), (13, [145, 307, 146, 147, 185, 0, 308, 149, 150, 309, 50, 0, 147, 0, 151, 152]), (8, [273, 0, 0, 310, 265, 311, 273, 273, 0, 293, 310, 273, 310, 310, 312, 313]), (13, [145, 307, 146, 147, 185, 0, 308, 149, 150, 309, 52, 0, 147, 0, 151, 152]), (8, [314, 0, 0, 314, 265, 314, 273, 314, 0, 302, 314, 273, 315, 316, 314, 314]), (13, [145, 317, 146, 147, 318, 0, 319, 149, 150, 320, 321, 0, 147, 0, 151, 152]), (13, [145, 55, 146, 147, 57, 0, 148, 149, 150, 64, 71, 0, 147, 0, 151, 152]), (6, [322, 0, 323, 322, 324, 322, 0, 0, 56, 325, 326, 327, 328, 329, 322, 322]), (8, [330, 0, 0, 330, 154, 330, 330, 153, 0, 156, 157, 153, 331, 332, 330, 330]), (10, [185, 186, 0, 58, 0, 187, 185, 185, 188, 186, 0, 186, 189, 190, 191, 192]), (2, [266, 266, 0, 0, 0, 199, 266, 266, 266, 266, 266, 266, 59, 62, 202, 203]), (3, [333, 334, 335, 0, 336, 0, 337, 338, 339, 340, 341, 60, 0, 342, 343, 344]), (6, [345, 0, 323, 345, 346, 345, 0, 0, 61, 347, 348, 349, 328, 329, 345, 345]), (7, [350, 351, 0, 350, 352, 350, 350, 0, 0, 353, 354, 351, 355, 356, 350, 350]), (6, [357, 0, 323, 357, 358, 357, 0, 0, 63, 359, 360, 349, 361, 329, 357, 357]), (7, [362, 351, 0, 362, 363, 362, 362, 0, 0, 364, 365, 351, 366, 356, 362, 362])]
private def br_2 : List (Nat × List Nat) := [(1, [204, 0, 0, 65, 205, 206, 204, 204, 207, 0, 208, 209, 210, 211, 212, 213]), (11, [0, 0, 367, 66, 367, 368, 369, 367, 367, 370, 371, 0, 372, 373, 374, 375]), (6, [322, 0, 323, 322, 376, 322, 0, 0, 67, 69, 377, 378, 328, 329, 322, 322]), (7, [379, 351, 0, 68, 351, 380, 379, 0, 0, 351, 351, 351, 355, 356, 381, 382]), (2, [383, 384, 0, 0, 0, 216, 383, 383, 385, 384, 384, 384, 350, 362, 217, 218]), (10, [386, 186, 0, 386, 0, 386, 386, 70, 188, 186, 0, 186, 189, 190, 386, 386]), (8, [272, 0, 0, 387, 264, 294, 272, 272, 0, 387, 241, 272, 387, 387, 295, 296]), (9, [243, 232, 0, 72, 244, 245, 243, 243, 235, 0, 0, 232, 236, 237, 246, 247]), (1, [248, 0, 0, 73, 249, 250, 248, 248, 207, 0, 80, 209, 210, 211, 251, 252]), (11, [0, 0, 367, 74, 367, 388, 369, 367, 367, 370, 371, 0, 389, 390, 391, 392]), (6, [322, 0, 323, 322, 393, 322, 0, 0, 75, 394, 77, 395, 328, 329, 322, 322]), (7, [396, 351, 0, 76, 351, 397, 396, 0, 0, 351, 351, 351, 355, 356, 398, 399]), (2, [400, 384, 0, 0, 0, 254, 400, 400, 385, 384, 384, 384, 350, 362, 255, 256]), (2, [400, 401, 0, 0, 0, 254, 400, 402, 403, 401, 78, 401, 404, 405, 255, 256]), (8, [161, 0, 0, 161, 222, 161, 161, 161, 0, 231, 79, 273, 225, 226, 161, 161]), (10, [406, 186, 0, 406, 0, 406, 406, 407, 188, 186, 0, 186, 189, 190, 406, 406]), (6, [322, 0, 323, 322, 393, 322, 0, 0, 81, 408, 83, 395, 328, 329, 322, 322]), (7, [396, 351, 0, 82, 351, 397, 396, 0, 0, 351, 351, 351, 355, 356, 398, 399]), (2, [400, 384, 0, 0, 0, 254, 400, 400, 385, 384, 384, 384, 350, 362, 255, 256]), (2, [400, 401, 0, 0, 0, 254, 400, 402, 403, 401, 84, 401, 404, 405, 255, 256]), (8, [161, 0, 0, 161, 222, 161, 161, 161, 0, 231, 85, 273, 225, 226, 161, 161]), (10, [406, 186, 0, 406, 0, 406, 406, 407, 188, 186, 0, 186, 189, 190, 406, 406]), (5, [409, 87, 410, 411, 91, 0, 412, 413, 414, 93, 104, 0, 415, 416, 0, 417]), (8, [418, 0, 0, 88, 419, 90, 418, 418, 0, 420, 421, 418, 422, 423, 424, 425]), (2, [426, 161, 0, 0, 0, 89, 426, 426, 426, 161, 161, 426, 427, 428, 429, 430]), (13, [145, 162, 146, 147, 199, 0, 148, 149, 431, 216, 254, 0, 147, 0, 151, 152]), (13, [145, 155, 146, 147, 432, 0, 148, 149, 150, 294, 311, 0, 147, 0, 151, 152]), (2, [433, 433, 0, 0, 0, 92, 433, 433, 433, 433, 433, 433, 434, 435, 436, 437]), (13, [145, 162, 146, 147, 199, 0, 148, 149, 150, 216, 254, 0, 147, 0, 151, 152]), (1, [438, 0, 0, 94, 439, 101, 438, 438, 438, 0, 440, 438, 441, 442, 443, 444]), (2, [445, 445, 0, 0, 0, 95, 445, 445, 445, 96, 99, 445, 446, 447, 448, 449]), (13, [145, 450, 146, 147, 199, 0, 148, 149, 451, 216, 254, 0, 147, 0, 151, 152])]
private def br_3 : List (Nat × List Nat) := [(8, [452, 0, 0, 161, 453, 161, 452, 452, 0, 97, 454, 452, 455, 456, 457, 458]), (10, [459, 460, 0, 461, 0, 461, 462, 463, 464, 461, 0, 186, 465, 466, 98, 467]), (13, [145, 450, 146, 147, 202, 0, 148, 149, 451, 468, 400, 0, 147, 0, 151, 152]), (8, [452, 0, 0, 161, 453, 161, 452, 452, 0, 100, 454, 452, 455, 456, 457, 458]), (9, [469, 470, 0, 471, 472, 471, 473, 474, 475, 0, 0, 232, 476, 477, 231, 478]), (13, [145, 102, 146, 147, 479, 0, 148, 149, 150, 206, 250, 0, 147, 0, 151, 152]), (8, [452, 0, 0, 103, 453, 156, 452, 452, 0, 156, 454, 452, 455, 456, 457, 458]), (2, [445, 445, 0, 0, 0, 162, 445, 445, 445, 161, 161, 445, 446, 447, 448, 449]), (2, [480, 480, 0, 0, 0, 105, 480, 480, 480, 480, 106, 480, 481, 482, 483, 484]), (13, [145, 162, 146, 147, 199, 0, 148, 149, 150, 216, 254, 0, 147, 0, 151, 152]), (8, [485, 0, 0, 161, 486, 161, 485, 485, 0, 107, 108, 485, 487, 488, 489, 490]), (9, [491, 491, 0, 231, 492, 231, 491, 491, 491, 0, 0, 491, 493, 494, 495, 496]), (10, [497, 460, 0, 498, 0, 498, 499, 500, 501, 461, 0, 186, 502, 503, 109, 504]), (13, [145, 157, 146, 147, 202, 0, 148, 149, 150, 241, 505, 0, 147, 0, 151, 152]), (13, [145, 111, 146, 147, 115, 0, 148, 149, 150, 118, 129, 0, 147, 0, 151, 152]), (8, [153, 0, 0, 112, 154, 155, 153, 153, 0, 156, 157, 153, 113, 114, 158, 159]), (2, [160, 161, 0, 0, 0, 162, 160, 160, 160, 161, 161, 161, 163, 164, 165, 166]), (14, [506, 507, 508, 509, 510, 509, 511, 512, 513, 514, 515, 0, 516, 517, 0, 0]), (14, [506, 518, 519, 520, 521, 520, 511, 512, 513, 522, 523, 0, 524, 517, 0, 0]), (10, [185, 186, 0, 116, 0, 187, 185, 185, 188, 186, 0, 186, 189, 190, 191, 192]), (14, [506, 525, 526, 527, 117, 527, 511, 512, 513, 528, 529, 0, 516, 517, 0, 0]), (2, [530, 530, 0, 0, 0, 199, 530, 530, 530, 530, 530, 530, 531, 532, 202, 533]), (1, [204, 0, 0, 119, 205, 206, 204, 204, 207, 0, 208, 209, 210, 211, 212, 213]), (14, [506, 534, 526, 527, 120, 527, 511, 512, 535, 121, 126, 0, 516, 517, 0, 0]), (2, [530, 530, 0, 0, 0, 216, 530, 530, 530, 530, 530, 530, 531, 532, 217, 533]), (2, [536, 536, 0, 0, 0, 216, 536, 536, 536, 122, 124, 536, 537, 538, 217, 539]), (8, [540, 0, 0, 161, 541, 161, 540, 540, 0, 123, 542, 540, 514, 522, 161, 543]), (10, [544, 525, 0, 528, 0, 528, 545, 546, 547, 528, 0, 186, 548, 549, 528, 550]), (8, [540, 0, 0, 161, 541, 161, 540, 540, 0, 125, 542, 540, 514, 522, 161, 543]), (9, [551, 552, 0, 553, 554, 553, 555, 556, 557, 0, 0, 232, 558, 559, 553, 231]), (2, [560, 560, 0, 0, 0, 216, 560, 560, 560, 560, 127, 560, 561, 562, 217, 563]), (8, [564, 0, 0, 161, 565, 161, 564, 564, 0, 128, 241, 564, 515, 523, 161, 566])]
private def br_4 : List (Nat × List Nat) := [(9, [567, 567, 0, 231, 568, 231, 567, 567, 567, 0, 0, 567, 569, 570, 231, 571]), (9, [243, 232, 0, 130, 244, 245, 243, 243, 235, 0, 0, 232, 236, 237, 246, 247]), (1, [248, 0, 0, 131, 249, 250, 248, 248, 207, 0, 136, 209, 210, 211, 251, 252]), (14, [506, 534, 526, 527, 132, 527, 511, 512, 535, 572, 133, 0, 516, 517, 0, 0]), (2, [530, 530, 0, 0, 0, 254, 530, 530, 530, 530, 530, 530, 531, 532, 255, 533]), (2, [560, 560, 0, 0, 0, 254, 560, 560, 560, 560, 134, 560, 561, 562, 255, 563]), (8, [564, 0, 0, 161, 565, 161, 564, 564, 0, 231, 135, 564, 515, 523, 161, 566]), (10, [573, 574, 0, 529, 0, 529, 575, 576, 577, 528, 0, 186, 578, 579, 529, 580]), (14, [506, 581, 526, 527, 137, 527, 511, 512, 513, 553, 138, 0, 516, 517, 0, 0]), (2, [530, 530, 0, 0, 0, 254, 530, 530, 530, 530, 530, 530, 531, 532, 255, 533]), (2, [560, 560, 0, 0, 0, 254, 560, 560, 560, 560, 139, 560, 561, 562, 255, 563]), (8, [564, 0, 0, 161, 565, 161, 564, 564, 0, 231, 140, 564, 515, 523, 161, 566]), (10, [573, 574, 0, 529, 0, 529, 575, 576, 577, 528, 0, 186, 578, 579, 529, 580])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(49389, 3602), (49389, 3858), (49389, 15890), (49389, 11794), (12493, 52786), (12300, 53235), (12296, 53239), (12492, 52787), (12428, 52851), (12556, 52851), (61645, 3634), (45261, 20018), (12302, 2497), (12302, 51697), (12302, 51681), (12302, 53233), (12302, 52721), (12302, 51649), (12302, 35265), (13850, 2501), (49641, 3590), (13850, 51685), (49641, 15878), (49641, 11782), (13850, 51653), (13850, 35269), (49198, 14785), (49196, 16339), (49192, 16343), (49208, 14785), (49388, 3603), (49324, 3667)]
private def lf_1 : List (Nat × Nat) := [(49452, 3667), (49708, 14785), (50220, 14785), (53288, 4055), (57384, 4055), (49198, 10689), (49196, 12243), (49192, 12247), (49208, 10689), (49708, 10689), (50220, 10689), (53288, 12247), (12312, 4035), (49389, 3586), (12312, 53219), (49389, 3842), (49389, 15874), (49389, 11778), (12312, 53187), (12312, 36803), (50730, 2517), (49196, 4051), (49192, 4055), (50728, 2519), (50216, 3031), (49208, 4039), (12312, 53223), (49208, 16327), (49208, 12231), (12312, 53191), (12312, 36807), (12812, 2499)]
private def lf_2 : List (Nat × Nat) := [(12812, 51699), (12812, 51683), (49389, 2306), (12812, 52723), (49389, 2050), (49389, 14338), (49389, 10242), (12812, 51651), (12812, 35267), (49194, 2517), (49450, 2261), (13848, 51687), (13848, 51655), (13848, 35271), (50744, 2503), (50744, 14791), (50744, 10695), (49657, 3590), (50681, 2566), (49708, 2497), (53737, 3590), (57833, 3590), (14281, 51254), (51176, 2071), (51112, 2135), (49708, 3537), (50153, 3078), (49389, 2562), (49704, 3543), (50169, 3078), (49389, 2818), (49389, 14850)]
private def lf_3 : List (Nat × Nat) := [(49389, 10754), (50232, 3015), (50232, 15303), (50232, 11207), (12812, 52721), (50220, 2497), (13324, 3011), (13324, 52211), (13324, 52195), (13324, 52163), (13324, 35779), (13324, 2499), (13324, 51699), (13324, 51683), (13324, 51651), (13324, 35267), (49704, 2519), (13336, 52199), (13336, 52167), (13336, 35783), (13769, 51766), (50664, 2583), (50600, 2647), (49706, 2517), (49641, 3606), (53737, 3606), (57833, 3606), (12812, 51697), (13324, 51697), (12312, 4039), (49657, 15878), (49657, 11782)]
private def lf_4 : List (Nat × Nat) := [(51177, 2070), (50665, 2582), (12312, 2497), (12812, 2497), (13324, 2497), (49197, 4050), (49193, 4054), (49325, 3666), (49453, 3666), (53289, 4054), (57385, 4054), (12302, 51249), (12366, 51249), (12812, 51249), (13324, 51249), (49209, 3590), (49209, 4038), (49209, 3974), (49209, 3846), (49209, 15878), (49209, 11782), (50729, 2518), (12302, 52785), (12366, 52785), (14280, 51255), (12812, 51681), (12812, 51649), (12812, 35265), (13386, 51765), (49709, 2514), (49709, 2498), (49709, 2434)]
private def lf_5 : List (Nat × Nat) := [(49709, 3538), (51113, 2134), (55209, 2134), (59305, 2134), (13706, 51765), (50217, 3030), (12302, 52273), (12366, 52273), (12812, 52273), (13768, 51767), (13324, 51681), (13324, 51649), (13324, 35265), (50601, 2646), (54697, 2646), (58793, 2646), (12302, 2049), (12312, 2049), (12366, 2049), (12812, 2049), (13324, 2049), (49257, 3990), (49261, 3986), (12302, 51313), (12302, 52849), (12302, 52337), (12302, 2113), (53353, 3990), (57449, 3990), (49513, 3734), (53609, 3734), (57705, 3734)]
private def lf_6 : List (Nat × Nat) := [(205, 52786), (1546, 63989), (12, 53235), (24, 65511), (204, 52787), (140, 52851), (268, 52851), (1544, 63991), (1032, 64503), (8216, 57319), (49357, 3634), (32973, 20018), (49257, 16278), (49273, 15878), (50793, 14742), (50281, 15254), (12312, 2113), (49385, 15878), (49517, 3730), (49401, 15878), (50921, 14342), (50409, 14854), (49517, 16018), (49517, 11922), (49257, 12182), (49273, 11782), (50793, 10646), (50281, 11158), (53353, 12182), (49385, 11782), (49401, 11782), (50921, 10246)]
private def lf_7 : List (Nat × Nat) := [(50409, 10758), (53481, 11782), (49195, 2452), (12812, 51232), (49195, 2516), (49195, 3988), (49195, 3476), (49195, 16276), (49195, 12180), (12812, 51200), (12812, 34816), (12812, 51313), (12812, 52337), (12812, 2113), (12812, 2241), (12812, 51425), (12812, 51393), (12812, 35009), (13848, 2503), (49385, 3590), (49385, 3846), (50793, 2454), (14216, 51319), (13324, 51232), (49195, 15764), (49195, 11668), (13324, 51200), (13324, 34816), (13324, 51313), (49769, 2454), (13324, 2113), (13324, 2241)]
private def lf_8 : List (Nat × Nat) := [(13324, 51425), (13324, 51393), (13324, 35009), (13336, 3015), (50297, 2566), (50297, 2950), (50297, 2822), (50297, 14854), (50297, 10758), (50281, 2966), (13704, 51831), (49769, 3478), (237, 52754), (44, 53203), (40, 53207), (236, 52755), (172, 52819), (300, 52819), (4136, 53207), (8232, 53207), (33005, 19986), (46, 2497), (46, 51665), (46, 53201), (46, 52689), (46, 14785), (46, 10689), (46, 51649), (46, 35265), (1594, 2501), (1594, 14789), (1594, 10693)]
private def lf_9 : List (Nat × Nat) := [(1594, 51653), (1594, 35269), (12552, 52983), (12312, 51681), (56, 4039), (56, 16327), (56, 12231), (56, 53191), (56, 36807), (556, 2499), (556, 51667), (556, 52691), (556, 14787), (556, 10691), (556, 51651), (556, 35267), (1592, 2503), (1592, 14791), (1592, 10695), (1592, 51655), (1592, 35271), (12298, 53237), (12554, 52981), (556, 2497), (556, 51665), (556, 52689), (556, 14785), (556, 10689), (556, 51649), (556, 35265), (2025, 51222), (1578, 51669)]
private def lf_10 : List (Nat × Nat) := [(1576, 51671), (2024, 51223), (1960, 51287), (1832, 51415), (5672, 51671), (9768, 51671), (34793, 18454), (63433, 2102), (1001, 52246), (554, 52693), (552, 52695), (568, 3527), (1000, 52247), (936, 52311), (808, 52439), (4648, 52695), (8744, 52695), (33769, 19478), (12312, 51683), (1080, 3015), (1080, 15303), (1080, 11207), (1080, 52167), (1080, 35783), (1068, 2497), (1068, 51665), (1068, 14785), (1068, 10689), (1068, 51649), (1068, 35265), (1068, 3011), (1068, 52179)]
private def lf_11 : List (Nat × Nat) := [(1068, 15299), (1068, 11203), (1068, 52163), (1068, 35779), (1513, 51734), (1064, 52183), (1512, 51735), (1448, 51799), (1320, 51927), (5160, 52183), (9256, 52183), (34281, 18966), (62921, 2614), (16621, 36370), (16430, 14785), (16428, 49107), (16424, 49111), (16440, 14785), (16620, 36371), (16556, 36435), (16684, 36435), (16940, 14785), (17452, 14785), (20520, 36823), (24616, 36823), (16430, 10689), (16428, 45011), (16424, 45015), (16440, 10689), (16940, 10689), (17452, 10689), (20520, 45015)]
private def lf_12 : List (Nat × Nat) := [(17962, 35285), (16428, 36819), (16424, 36823), (17960, 35287), (17448, 35799), (16440, 4039), (16440, 16327), (16440, 12231), (16440, 36807), (16426, 35285), (16682, 35029), (17976, 2503), (17976, 14791), (17976, 10695), (17976, 35271), (16940, 2497), (16940, 35281), (16940, 36305), (16940, 35265), (18409, 34838), (18408, 34839), (18344, 34903), (18216, 35031), (22056, 35287), (26152, 35287), (47049, 18486), (17385, 35862), (16938, 36309), (16936, 36311), (16952, 3527), (17384, 35863), (17320, 35927)]
private def lf_13 : List (Nat × Nat) := [(17192, 36055), (21032, 36311), (25128, 36311), (17464, 3015), (17464, 15303), (17464, 11207), (17464, 35783), (17452, 2497), (17452, 35281), (17452, 35265), (17452, 3011), (17452, 35795), (17452, 15299), (17452, 11203), (17452, 35779), (16936, 35287), (17897, 35350), (17450, 35285), (17896, 35351), (17832, 35415), (17704, 35543), (21544, 35799), (25640, 35799), (46537, 18998), (16938, 35285)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 141 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 141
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

private def g_s1 : Graph := extend g_0 4 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 6 (extend g_s1 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 9 (extend g_s1 13 9) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 13 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 21 (extend g_s2 9 3) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13324) (b := 3011) sub' (by decide)
  · exact good_sound (a := 49389) (b := 2562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 21 _ sub' cert_3
  · exact good_sound (a := 13324) (b := 52211) sub' (by decide)
  · exact good_sound (a := 13324) (b := 52195) sub' (by decide)
  · exact good_sound (a := 13324) (b := 3011) sub' (by decide)
  · exact good_sound (a := 13324) (b := 3011) sub' (by decide)
  · exact good_sound (a := 49389) (b := 2818) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 49389) (b := 2562) sub' (by decide)
  · exact good_sound (a := 49389) (b := 14850) sub' (by decide)
  · exact good_sound (a := 49389) (b := 10754) sub' (by decide)
  · exact good_sound (a := 13324) (b := 52163) sub' (by decide)
  · exact good_sound (a := 13324) (b := 35779) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12493) (b := 52786) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 12300) (b := 53235) sub' (by decide)
  · exact good_sound (a := 12296) (b := 53239) sub' (by decide)
  · exact sound deg 4 6 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact good_sound (a := 12492) (b := 52787) sub' (by decide)
  · exact good_sound (a := 12428) (b := 52851) sub' (by decide)
  · exact good_sound (a := 12556) (b := 52851) sub' (by decide)
  · exact sound deg 6 9 _ sub' cert_2
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 12296) (b := 53239) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 61645) (b := 3634) sub' (by decide)
  · exact good_sound (a := 45261) (b := 20018) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 32 (extend g_0 4 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 38 (extend g_0 4 6) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 4 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 55 (extend g_s3 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 57 (extend g_s3 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 64 (extend g_s3 13 9) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 13 10

private def g_s5 : Graph := extend g_s4 9 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 73 (extend g_s5 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 80 (extend g_s5 1 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13324) (b := 2499) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 73 _ sub' cert_9
  · exact good_sound (a := 13324) (b := 51699) sub' (by decide)
  · exact good_sound (a := 13324) (b := 51683) sub' (by decide)
  · exact good_sound (a := 13324) (b := 2499) sub' (by decide)
  · exact good_sound (a := 13324) (b := 2499) sub' (by decide)
  · exact good_sound (a := 49389) (b := 2306) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 80 _ sub' cert_10
  · exact good_sound (a := 49389) (b := 2050) sub' (by decide)
  · exact good_sound (a := 49389) (b := 14338) sub' (by decide)
  · exact good_sound (a := 49389) (b := 10242) sub' (by decide)
  · exact good_sound (a := 13324) (b := 51651) sub' (by decide)
  · exact good_sound (a := 13324) (b := 35267) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13324) (b := 3011) sub' (by decide)
  · exact good_sound (a := 49389) (b := 2562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 13324) (b := 52211) sub' (by decide)
  · exact good_sound (a := 13324) (b := 52195) sub' (by decide)
  · exact good_sound (a := 13324) (b := 3011) sub' (by decide)
  · exact good_sound (a := 13324) (b := 3011) sub' (by decide)
  · exact good_sound (a := 49389) (b := 2818) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 49389) (b := 2562) sub' (by decide)
  · exact good_sound (a := 49389) (b := 14850) sub' (by decide)
  · exact good_sound (a := 49389) (b := 10754) sub' (by decide)
  · exact good_sound (a := 13324) (b := 52163) sub' (by decide)
  · exact good_sound (a := 13324) (b := 35779) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12493) (b := 52786) sub' (by decide)
  · exact sound deg 3 55 _ sub' cert_6
  · exact good_sound (a := 12300) (b := 53235) sub' (by decide)
  · exact good_sound (a := 12296) (b := 53239) sub' (by decide)
  · exact sound deg 6 57 _ sub' cert_7
  · exact absurd (by decide) hn
  · exact good_sound (a := 12492) (b := 52787) sub' (by decide)
  · exact good_sound (a := 12428) (b := 52851) sub' (by decide)
  · exact good_sound (a := 12556) (b := 52851) sub' (by decide)
  · exact sound deg 6 64 _ sub' cert_8
  · exact node_4 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 12296) (b := 53239) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 61645) (b := 3634) sub' (by decide)
  · exact good_sound (a := 45261) (b := 20018) sub' (by decide)

private def g_s6 : Graph := extend g_0 4 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 4 87 (extend g_s6 5 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 91 (extend g_s6 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 93 (extend g_s6 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 5 104 (extend g_s6 5 10) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 237) (b := 52754) sub' (by decide)
  · exact sound deg 4 87 _ sub' cert_11
  · exact good_sound (a := 44) (b := 53203) sub' (by decide)
  · exact good_sound (a := 40) (b := 53207) sub' (by decide)
  · exact sound deg 3 91 _ sub' cert_12
  · exact absurd rfl hne
  · exact good_sound (a := 236) (b := 52755) sub' (by decide)
  · exact good_sound (a := 172) (b := 52819) sub' (by decide)
  · exact good_sound (a := 300) (b := 52819) sub' (by decide)
  · exact sound deg 6 93 _ sub' cert_13
  · exact sound deg 5 104 _ sub' cert_14
  · exact absurd (by decide) hn
  · exact good_sound (a := 4136) (b := 53207) sub' (by decide)
  · exact good_sound (a := 8232) (b := 53207) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 33005) (b := 19986) sub' (by decide)

private def g_s7 : Graph := extend g_0 4 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 111 (extend g_s7 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 115 (extend g_s7 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 118 (extend g_s7 13 9) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 13 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 130 (extend g_s8 9 3) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13324) (b := 3011) sub' (by decide)
  · exact good_sound (a := 49389) (b := 2562) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 130 _ sub' cert_18
  · exact good_sound (a := 13324) (b := 52211) sub' (by decide)
  · exact good_sound (a := 13324) (b := 52195) sub' (by decide)
  · exact good_sound (a := 13324) (b := 3011) sub' (by decide)
  · exact good_sound (a := 13324) (b := 3011) sub' (by decide)
  · exact good_sound (a := 49389) (b := 2818) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 49389) (b := 2562) sub' (by decide)
  · exact good_sound (a := 49389) (b := 14850) sub' (by decide)
  · exact good_sound (a := 49389) (b := 10754) sub' (by decide)
  · exact good_sound (a := 13324) (b := 52163) sub' (by decide)
  · exact good_sound (a := 13324) (b := 35779) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12493) (b := 52786) sub' (by decide)
  · exact sound deg 3 111 _ sub' cert_15
  · exact good_sound (a := 12300) (b := 53235) sub' (by decide)
  · exact good_sound (a := 12296) (b := 53239) sub' (by decide)
  · exact sound deg 4 115 _ sub' cert_16
  · exact absurd (by decide) hn
  · exact good_sound (a := 12492) (b := 52787) sub' (by decide)
  · exact good_sound (a := 12428) (b := 52851) sub' (by decide)
  · exact good_sound (a := 12556) (b := 52851) sub' (by decide)
  · exact sound deg 6 118 _ sub' cert_17
  · exact node_8 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 12296) (b := 53239) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 61645) (b := 3634) sub' (by decide)
  · exact good_sound (a := 45261) (b := 20018) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 49389) (b := 3602) sub' (by decide)
  · exact sound deg 4 32 _ sub' cert_4
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 38 _ sub' cert_5
  · exact node_3 deg sub'
  · exact good_sound (a := 49389) (b := 3858) sub' (by decide)
  · exact good_sound (a := 49389) (b := 3602) sub' (by decide)
  · exact good_sound (a := 49389) (b := 3602) sub' (by decide)
  · exact good_sound (a := 49389) (b := 3602) sub' (by decide)
  · exact good_sound (a := 49389) (b := 15890) sub' (by decide)
  · exact good_sound (a := 49389) (b := 11794) sub' (by decide)
  · exact node_6 deg sub'
  · exact node_7 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30042

theorem PEqualNP.Outside.L_lib_30042 : let N : List (List ℕ) := [[1, 6], [2, 9], [3, 4], [5, 12], [3, 5], [11, 14], [1, 7], [2, 8], [1, 2], [2, 10], [2, 4], [0, 1], [5, 13], [5, 11], [11, 15], [0, 11]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 11 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30042.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
