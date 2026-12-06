import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30283

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [2, 3], [4, 5], [2, 4], [6, 11], [4, 6], [7, 12], [0, 14], [1, 9], [3, 10], [1, 3], [6, 7], [7, 13], [0, 7], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 5 ∧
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
  a.testBit 2 && b.testBit 5 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [135, 0, 1, 0, 3, 135, 135, 21, 135, 135, 0, 55, 135, 135, 98]), (2, [136, 137, 0, 2, 0, 0, 138, 139, 140, 141, 142, 143, 144, 145, 146]), (1, [147, 0, 0, 0, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147, 147]), (3, [148, 4, 0, 0, 0, 148, 148, 10, 148, 148, 148, 13, 148, 148, 16]), (11, [149, 5, 150, 7, 150, 8, 0, 0, 151, 152, 153, 0, 154, 155, 9]), (14, [0, 0, 156, 6, 156, 157, 157, 157, 158, 159, 160, 156, 157, 157, 0]), (2, [161, 137, 0, 162, 0, 0, 163, 139, 164, 165, 166, 167, 168, 169, 146]), (2, [170, 137, 0, 162, 0, 0, 171, 172, 173, 174, 166, 175, 176, 177, 146]), (2, [178, 137, 0, 162, 0, 0, 179, 180, 181, 182, 166, 143, 183, 184, 146]), (7, [0, 185, 186, 185, 186, 187, 187, 0, 188, 189, 190, 186, 187, 187, 0]), (11, [149, 191, 150, 11, 150, 12, 0, 0, 151, 152, 153, 0, 154, 155, 192]), (2, [170, 137, 0, 162, 0, 0, 171, 172, 173, 174, 166, 175, 176, 177, 146]), (2, [178, 137, 0, 162, 0, 0, 179, 180, 181, 182, 166, 143, 183, 184, 146]), (4, [193, 194, 195, 14, 0, 15, 0, 196, 197, 198, 199, 0, 200, 201, 202]), (2, [203, 137, 0, 162, 0, 0, 204, 205, 206, 207, 166, 208, 209, 210, 146]), (2, [211, 137, 0, 162, 0, 0, 212, 213, 214, 215, 166, 216, 217, 218, 146]), (11, [149, 191, 150, 17, 150, 18, 0, 0, 151, 152, 153, 0, 154, 155, 19]), (2, [170, 137, 0, 162, 0, 0, 171, 172, 173, 174, 166, 175, 176, 177, 146]), (2, [178, 137, 0, 162, 0, 0, 179, 180, 181, 182, 166, 143, 183, 184, 146]), (7, [0, 219, 220, 20, 220, 187, 187, 0, 221, 222, 223, 220, 187, 187, 0]), (2, [224, 137, 0, 162, 0, 0, 225, 226, 227, 228, 166, 229, 230, 231, 146]), (2, [22, 137, 0, 162, 0, 0, 26, 139, 27, 28, 166, 143, 29, 38, 146]), (13, [0, 232, 23, 233, 234, 234, 234, 0, 235, 236, 237, 234, 234, 0, 238]), (11, [24, 239, 240, 170, 178, 178, 0, 0, 241, 242, 243, 0, 244, 245, 246]), (14, [0, 0, 25, 161, 247, 247, 247, 247, 248, 249, 250, 247, 247, 247, 0]), (1, [251, 0, 0, 0, 252, 252, 252, 252, 251, 251, 253, 252, 252, 252, 252]), (11, [254, 255, 240, 256, 240, 179, 0, 0, 257, 258, 259, 0, 260, 261, 262]), (14, [0, 0, 263, 164, 264, 264, 264, 264, 263, 265, 266, 264, 264, 264, 0]), (14, [0, 0, 267, 165, 268, 268, 268, 268, 263, 267, 269, 268, 268, 268, 0]), (6, [270, 271, 30, 272, 273, 274, 0, 0, 275, 276, 277, 273, 0, 278, 279]), (11, [280, 255, 240, 256, 240, 183, 0, 0, 281, 282, 283, 0, 31, 284, 262]), (4, [285, 286, 287, 288, 0, 217, 0, 32, 289, 290, 291, 0, 35, 292, 293])]
private def br_1 : List (Nat × List Nat) := [(13, [0, 294, 244, 295, 244, 296, 296, 0, 33, 34, 297, 298, 296, 0, 299]), (0, [0, 0, 300, 301, 302, 303, 303, 304, 0, 305, 306, 307, 303, 303, 304]), (8, [308, 0, 309, 310, 311, 308, 308, 312, 0, 0, 313, 314, 308, 308, 312]), (13, [0, 294, 244, 295, 244, 315, 315, 0, 36, 37, 297, 244, 315, 0, 299]), (0, [0, 0, 300, 301, 302, 316, 316, 304, 0, 305, 306, 317, 316, 316, 304]), (8, [318, 0, 309, 310, 311, 318, 318, 312, 0, 0, 313, 319, 318, 318, 312]), (12, [320, 321, 39, 322, 323, 324, 324, 0, 325, 326, 327, 323, 0, 0, 328]), (11, [329, 255, 240, 256, 240, 184, 0, 0, 330, 331, 332, 0, 333, 40, 262]), (4, [334, 286, 287, 288, 0, 218, 0, 41, 335, 336, 337, 0, 338, 48, 293]), (6, [339, 340, 42, 341, 342, 343, 0, 0, 344, 345, 346, 347, 0, 45, 348]), (13, [0, 349, 350, 351, 245, 296, 296, 0, 43, 44, 352, 298, 296, 0, 353]), (0, [0, 0, 354, 355, 356, 303, 303, 357, 0, 358, 359, 307, 303, 303, 357]), (8, [308, 0, 360, 361, 362, 308, 308, 363, 0, 0, 364, 314, 308, 308, 363]), (13, [0, 349, 350, 351, 245, 296, 296, 0, 46, 47, 352, 298, 296, 0, 353]), (0, [0, 0, 354, 355, 356, 303, 303, 357, 0, 358, 359, 307, 303, 303, 357]), (8, [308, 0, 360, 361, 362, 308, 308, 363, 0, 0, 364, 314, 308, 308, 363]), (6, [339, 340, 49, 341, 342, 274, 0, 0, 344, 345, 346, 365, 0, 52, 348]), (13, [0, 349, 350, 351, 366, 315, 315, 0, 50, 51, 352, 245, 315, 0, 353]), (0, [0, 0, 354, 355, 356, 316, 316, 357, 0, 358, 359, 367, 316, 316, 357]), (8, [318, 0, 360, 361, 362, 318, 318, 363, 0, 0, 364, 368, 318, 318, 363]), (13, [0, 349, 350, 351, 366, 315, 315, 0, 53, 54, 352, 245, 315, 0, 353]), (0, [0, 0, 354, 355, 356, 316, 316, 357, 0, 358, 359, 367, 316, 316, 357]), (8, [318, 0, 360, 361, 362, 318, 318, 363, 0, 0, 364, 368, 318, 318, 363]), (3, [148, 56, 0, 0, 0, 148, 148, 62, 148, 148, 148, 65, 148, 148, 93]), (11, [149, 57, 150, 59, 150, 60, 0, 0, 151, 152, 153, 0, 154, 155, 61]), (14, [0, 0, 156, 58, 156, 157, 157, 157, 158, 159, 160, 156, 157, 157, 0]), (2, [161, 137, 0, 162, 0, 0, 163, 139, 164, 165, 166, 167, 168, 169, 146]), (2, [170, 137, 0, 162, 0, 0, 171, 172, 173, 174, 166, 143, 176, 177, 146]), (2, [178, 137, 0, 162, 0, 0, 179, 180, 181, 182, 166, 143, 183, 184, 146]), (7, [0, 185, 186, 185, 186, 187, 187, 0, 188, 189, 190, 186, 187, 187, 0]), (11, [149, 191, 150, 63, 150, 64, 0, 0, 151, 152, 153, 0, 154, 155, 192]), (2, [170, 137, 0, 162, 0, 0, 171, 172, 173, 174, 166, 143, 176, 177, 146])]
private def br_2 : List (Nat × List Nat) := [(2, [178, 137, 0, 162, 0, 0, 179, 180, 181, 182, 166, 143, 183, 184, 146]), (2, [66, 137, 0, 162, 0, 0, 70, 139, 71, 72, 166, 143, 73, 79, 146]), (13, [0, 369, 67, 233, 234, 234, 234, 0, 235, 236, 237, 234, 234, 0, 370]), (4, [68, 371, 195, 203, 0, 211, 0, 372, 373, 374, 375, 0, 376, 377, 378]), (14, [0, 0, 69, 161, 247, 247, 247, 247, 248, 249, 250, 247, 247, 247, 0]), (1, [251, 0, 0, 0, 252, 252, 252, 252, 251, 251, 253, 252, 252, 252, 252]), (4, [379, 194, 195, 380, 0, 212, 0, 196, 381, 382, 383, 0, 384, 385, 202]), (14, [0, 0, 386, 164, 264, 264, 264, 264, 386, 265, 266, 264, 264, 264, 0]), (14, [0, 0, 387, 165, 268, 268, 268, 268, 386, 387, 269, 268, 268, 268, 0]), (4, [285, 194, 195, 380, 0, 217, 0, 196, 289, 290, 383, 0, 74, 292, 202]), (6, [388, 389, 75, 390, 273, 274, 0, 0, 391, 392, 393, 394, 0, 395, 396]), (5, [397, 397, 76, 397, 0, 0, 0, 397, 397, 397, 397, 397, 398, 399, 397]), (11, [280, 77, 400, 176, 183, 183, 0, 0, 281, 282, 283, 0, 400, 284, 78]), (14, [0, 0, 401, 402, 403, 157, 157, 157, 404, 405, 406, 407, 157, 157, 0]), (7, [0, 408, 409, 410, 411, 187, 187, 0, 412, 413, 414, 415, 187, 187, 0]), (12, [320, 416, 80, 322, 323, 324, 324, 0, 325, 326, 327, 323, 0, 0, 417]), (4, [334, 194, 195, 380, 0, 218, 0, 196, 335, 336, 383, 0, 418, 81, 202]), (5, [419, 419, 82, 419, 0, 0, 0, 419, 419, 419, 419, 419, 89, 420, 419]), (6, [421, 422, 83, 423, 342, 274, 0, 0, 424, 425, 426, 365, 0, 86, 427]), (11, [428, 84, 428, 177, 184, 184, 0, 0, 330, 331, 332, 0, 400, 428, 85]), (14, [0, 0, 429, 430, 431, 157, 157, 157, 432, 433, 434, 435, 157, 157, 0]), (7, [0, 436, 437, 438, 439, 187, 187, 0, 440, 441, 442, 443, 187, 187, 0]), (11, [428, 87, 428, 177, 184, 184, 0, 0, 330, 331, 332, 0, 400, 428, 88]), (14, [0, 0, 429, 430, 431, 157, 157, 157, 432, 433, 434, 435, 157, 157, 0]), (7, [0, 436, 437, 438, 439, 187, 187, 0, 440, 441, 442, 443, 187, 187, 0]), (6, [421, 444, 398, 445, 398, 274, 0, 0, 424, 425, 446, 365, 0, 90, 447]), (11, [448, 91, 428, 448, 184, 448, 0, 0, 448, 448, 448, 0, 448, 448, 92]), (14, [0, 0, 449, 450, 449, 451, 449, 449, 452, 453, 454, 455, 451, 157, 0]), (7, [0, 456, 457, 458, 457, 459, 457, 0, 460, 461, 462, 463, 459, 187, 0]), (11, [149, 191, 150, 94, 150, 95, 0, 0, 151, 152, 153, 0, 154, 155, 96]), (2, [170, 137, 0, 162, 0, 0, 171, 172, 173, 174, 166, 143, 176, 177, 146]), (2, [178, 137, 0, 162, 0, 0, 179, 180, 181, 182, 166, 143, 183, 184, 146])]
private def br_3 : List (Nat × List Nat) := [(7, [0, 219, 220, 97, 220, 187, 187, 0, 221, 222, 223, 220, 187, 187, 0]), (2, [224, 137, 0, 162, 0, 0, 225, 226, 227, 228, 166, 143, 230, 231, 146]), (2, [99, 137, 0, 162, 0, 0, 100, 139, 102, 103, 166, 143, 104, 117, 146]), (7, [0, 464, 465, 224, 466, 466, 466, 0, 467, 468, 469, 466, 466, 466, 0]), (11, [254, 255, 240, 256, 240, 179, 0, 0, 257, 258, 259, 0, 260, 261, 101]), (7, [0, 470, 465, 471, 465, 187, 187, 0, 472, 473, 474, 465, 187, 187, 0]), (14, [0, 0, 475, 164, 264, 264, 264, 264, 475, 265, 266, 264, 264, 264, 0]), (14, [0, 0, 476, 165, 268, 268, 268, 268, 475, 476, 269, 268, 268, 268, 0]), (6, [270, 477, 105, 272, 273, 274, 0, 0, 275, 276, 277, 273, 0, 278, 116]), (7, [0, 470, 465, 471, 465, 411, 411, 0, 478, 479, 480, 465, 106, 114, 0]), (11, [481, 255, 240, 256, 240, 482, 0, 0, 483, 484, 485, 0, 107, 486, 187]), (4, [487, 286, 287, 288, 0, 488, 0, 108, 489, 490, 491, 0, 111, 492, 493]), (13, [0, 294, 244, 295, 244, 296, 296, 0, 109, 110, 297, 298, 296, 0, 494]), (0, [0, 0, 300, 301, 302, 303, 303, 304, 0, 305, 306, 307, 303, 303, 304]), (8, [308, 0, 309, 310, 311, 308, 308, 312, 0, 0, 313, 314, 308, 308, 312]), (13, [0, 294, 244, 295, 244, 315, 315, 0, 112, 113, 297, 244, 315, 0, 494]), (0, [0, 0, 300, 301, 302, 316, 316, 304, 0, 305, 306, 317, 316, 316, 304]), (8, [318, 0, 309, 310, 311, 318, 318, 312, 0, 0, 313, 319, 318, 318, 312]), (11, [481, 255, 240, 256, 240, 495, 0, 0, 483, 484, 485, 0, 115, 284, 187]), (12, [496, 497, 498, 499, 500, 501, 501, 0, 496, 496, 496, 500, 0, 0, 496]), (7, [0, 470, 465, 471, 465, 411, 411, 0, 478, 479, 502, 465, 503, 504, 0]), (7, [0, 470, 465, 471, 465, 439, 439, 0, 505, 506, 507, 465, 439, 118, 0]), (12, [496, 508, 119, 509, 510, 501, 501, 0, 496, 496, 496, 510, 0, 0, 496]), (11, [481, 255, 240, 256, 240, 511, 0, 0, 483, 484, 485, 0, 500, 120, 187]), (4, [487, 286, 287, 288, 0, 512, 0, 121, 489, 490, 491, 0, 513, 128, 493]), (6, [514, 515, 122, 516, 517, 518, 0, 0, 514, 514, 514, 519, 0, 125, 514]), (13, [0, 349, 350, 351, 245, 296, 296, 0, 123, 124, 352, 298, 296, 0, 520]), (0, [0, 0, 354, 355, 356, 303, 303, 357, 0, 358, 359, 307, 303, 303, 357]), (8, [308, 0, 360, 361, 362, 308, 308, 363, 0, 0, 364, 314, 308, 308, 363]), (13, [0, 349, 350, 351, 245, 296, 296, 0, 126, 127, 352, 298, 296, 0, 520]), (0, [0, 0, 354, 355, 356, 303, 303, 357, 0, 358, 359, 307, 303, 303, 357]), (8, [308, 0, 360, 361, 362, 308, 308, 363, 0, 0, 364, 314, 308, 308, 363])]
private def br_4 : List (Nat × List Nat) := [(6, [504, 515, 129, 516, 517, 521, 0, 0, 504, 504, 504, 519, 0, 132, 504]), (13, [0, 349, 350, 351, 366, 315, 315, 0, 130, 131, 352, 245, 315, 0, 520]), (0, [0, 0, 354, 355, 356, 316, 316, 357, 0, 358, 359, 367, 316, 316, 357]), (8, [318, 0, 360, 361, 362, 318, 318, 363, 0, 0, 364, 368, 318, 318, 363]), (13, [0, 349, 350, 351, 366, 315, 315, 0, 133, 134, 352, 245, 315, 0, 520]), (0, [0, 0, 354, 355, 356, 316, 316, 357, 0, 358, 359, 367, 316, 316, 357]), (8, [318, 0, 360, 361, 362, 318, 318, 363, 0, 0, 364, 368, 318, 318, 363])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(18582, 14177), (1797, 30970), (6, 32761), (14149, 18618), (16518, 16249), (1796, 30971), (1540, 31227), (1028, 31739), (18566, 14201), (14085, 18682), (9989, 22778), (16390, 16377), (12, 32755), (18582, 14185), (3861, 28906), (2068, 30699), (3860, 28907), (3604, 29163), (3092, 29675), (16149, 16618), (12053, 20714), (18580, 14187), (2070, 28896), (20372, 12395), (20116, 12651), (19604, 13163), (7, 30968), (12, 32753), (12359, 18616), (262, 30968), (1542, 30968), (1030, 31737)]
private def lf_1 : List (Nat × Nat) := [(2054, 30713), (12295, 18680), (8199, 22776), (7, 2104), (199, 2104), (135, 2104), (262, 2104), (1542, 2104), (2060, 30705), (4231, 2104), (8199, 2104), (7, 2096), (199, 2096), (135, 2096), (262, 2096), (524, 2096), (4231, 2096), (8199, 2096), (20245, 12522), (2196, 14187), (18454, 12512), (3988, 12395), (3732, 12651), (3220, 13163), (2070, 30697), (18454, 14313), (1813, 30954), (22, 32745), (20, 32747), (16534, 16233), (1812, 30955), (1556, 31211)]
private def lf_2 : List (Nat × Nat) := [(1044, 31723), (14101, 18666), (10005, 22762), (16406, 16361), (7, 56), (199, 56), (135, 56), (262, 56), (1542, 56), (2247, 56), (4231, 56), (8199, 56), (7, 48), (199, 48), (135, 48), (262, 48), (524, 48), (2247, 48), (4231, 48), (8199, 48), (2198, 30569), (2196, 30571), (3988, 28779), (3732, 29035), (3220, 29547), (7, 14584), (204, 20273), (140, 32625), (262, 14584), (1542, 14584), (2188, 14193), (4236, 20273)]
private def lf_3 : List (Nat × Nat) := [(8199, 6392), (1925, 14458), (7, 14456), (7, 14448), (7, 16248), (7, 15992), (7, 15480), (1925, 30842), (1925, 2106), (2068, 30689), (7, 3896), (7, 3640), (7, 3128), (14356, 18401), (10260, 22497), (1925, 18490), (7, 30960), (7, 32760), (7, 32504), (7, 31992), (18580, 14179), (781, 30962), (781, 31986), (16582, 3897), (2070, 30689), (2076, 30689), (199, 3896), (199, 3640), (199, 3128), (16582, 16185), (16582, 12089), (18454, 14305)]
private def lf_4 : List (Nat × Nat) := [(18308, 14459), (262, 30960), (262, 32504), (262, 31992), (18052, 14715), (524, 30960), (524, 31984), (20614, 3961), (6021, 2170), (4231, 2168), (4231, 2160), (2199, 96), (4231, 3960), (4231, 3704), (4231, 3192), (20614, 12153), (6021, 18554), (20614, 3897), (4231, 3896), (4231, 3640), (4231, 3128), (20614, 12089), (20614, 1849), (22, 30689), (20, 30689), (28, 30689), (4231, 1848), (4231, 1592), (4231, 1080), (20614, 10041), (16406, 14305), (14358, 18401)]
private def lf_5 : List (Nat × Nat) := [(14364, 18401), (151, 12384), (13318, 19449), (151, 14432), (30742, 2017), (12293, 18682), (12550, 18681), (12550, 18673), (16534, 12385), (14614, 16609), (14614, 18145), (14614, 17633), (16534, 14433), (16534, 12641), (12549, 18682), (13830, 18937), (12812, 18929), (14876, 16865), (14876, 17889), (16534, 14689), (2199, 12384), (18582, 12385), (12566, 18657), (18582, 12641), (12828, 18913), (24710, 8057), (10117, 6266), (8199, 6264), (8199, 6256), (2199, 4192), (8199, 8056), (8199, 7800)]
private def lf_6 : List (Nat × Nat) := [(8199, 7288), (10117, 22650), (24710, 3897), (8199, 3896), (8199, 3640), (8199, 3128), (6164, 18401), (24710, 1849), (8199, 1848), (8199, 1592), (8199, 1080), (4116, 18401), (24710, 3961), (10117, 2170), (8199, 2168), (8199, 2160), (151, 96), (8199, 3960), (8199, 3704), (8199, 3192), (151, 2144), (10117, 18554), (10262, 22497), (8196, 24571), (10268, 22497), (9222, 23545), (26646, 6113), (8197, 22778), (8454, 22777), (8454, 22769), (10518, 20705), (10518, 22241)]
private def lf_7 : List (Nat × Nat) := [(10518, 21729), (8453, 22778), (9734, 23033), (8716, 23025), (10780, 20961), (10780, 21985), (8215, 2144), (8212, 22497), (8470, 22753), (8732, 23009), (3973, 12410), (3973, 28794), (3973, 58), (16197, 16570), (7, 1848), (7, 1592), (7, 1080), (12308, 20459), (8212, 24555), (3973, 16442), (16582, 1849), (28, 32737), (199, 1848), (199, 1592), (1046, 31721), (16582, 14137), (16582, 10041), (20356, 12411), (20100, 12667), (20630, 3945), (8069, 122), (4247, 2152)]
private def lf_8 : List (Nat × Nat) := [(4247, 3944), (4247, 3688), (4247, 3176), (4247, 2144), (20630, 12137), (8069, 16506), (84, 20395), (84, 32683), (84, 28587), (16133, 16634), (20612, 2106), (12311, 18664), (12295, 18672), (12311, 20456), (12311, 20200), (12311, 19688), (12311, 18656), (4230, 20281), (4228, 20283), (12311, 2280), (12295, 2288), (12311, 4072), (12311, 3816), (12311, 3304), (12311, 2272), (12165, 4218), (12165, 20602), (4116, 20459), (4180, 20395), (4180, 28587), (24726, 3945), (12165, 122)]
private def lf_9 : List (Nat × Nat) := [(8215, 2152), (8215, 3944), (8215, 3688), (8215, 3176), (12165, 16506), (12037, 20730), (24708, 2106), (8215, 22760), (8199, 22768), (8215, 24552), (8215, 24296), (8215, 23784), (8215, 22752), (28421, 4346), (8324, 20283), (8215, 6376), (8199, 6384), (8215, 8168), (8215, 7912), (8215, 7400), (8215, 6368), (86, 32681), (92, 32673), (1110, 31657), (16470, 16297), (16598, 16169), (16596, 16171), (8279, 22696), (8279, 20640), (8279, 24488), (8279, 24232), (8279, 23720)]
private def lf_10 : List (Nat × Nat) := [(8279, 22688), (214, 32553), (212, 32555), (220, 32545), (8279, 4256), (8279, 8104), (8279, 7848), (1238, 31529), (8279, 6304), (18181, 14586), (2196, 30561), (7, 14576), (7, 16376), (7, 16120), (7, 15608), (2198, 30561), (2204, 30561), (12359, 4024), (12359, 3768), (1222, 19257), (18180, 14587), (17924, 14843), (22405, 2170), (12295, 4088), (12295, 3832), (12295, 3320), (2071, 12512), (4228, 2096), (2326, 12512), (2588, 12512), (3094, 12512), (10263, 4320)]
private def lf_11 : List (Nat × Nat) := [(23, 12512), (4228, 48), (278, 12512), (540, 12512), (1046, 12512), (8215, 4320), (16406, 12512), (28678, 4089), (12420, 2096), (10388, 22369), (6166, 26593), (4100, 28667), (6172, 26593), (6164, 26593), (10388, 4192), (5254, 19321), (6292, 18273), (10388, 18273), (8199, 8184), (8199, 7928), (8199, 7416), (8324, 6266), (8324, 6264), (8324, 6256), (8324, 2096), (8324, 48), (4116, 26593), (8340, 18273), (8324, 2170), (8324, 2168), (8324, 2160), (8340, 96)]
private def lf_12 : List (Nat × Nat) := [(8340, 2144), (24582, 8185), (10388, 96)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 135 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 135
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
private theorem cert_0 : check 3 1 (extend g_0 10 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 3 (extend g_0 10 4) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 22 (extend g_s1 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 26 (extend g_s1 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 27 (extend g_s1 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 28 (extend g_s1 2 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 29 (extend g_s1 2 12) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 2 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 39 (extend g_s2 12 2) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24710) (b := 8057) sub' (by decide)
  · exact good_sound (a := 10117) (b := 6266) sub' (by decide)
  · exact sound deg 6 39 _ sub' cert_7
  · exact good_sound (a := 8199) (b := 6264) sub' (by decide)
  · exact good_sound (a := 8199) (b := 6256) sub' (by decide)
  · exact good_sound (a := 2199) (b := 4192) sub' (by decide)
  · exact good_sound (a := 2199) (b := 4192) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8199) (b := 8056) sub' (by decide)
  · exact good_sound (a := 8199) (b := 7800) sub' (by decide)
  · exact good_sound (a := 8199) (b := 7288) sub' (by decide)
  · exact good_sound (a := 8199) (b := 6256) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10117) (b := 22650) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 22 _ sub' cert_2
  · exact good_sound (a := 6) (b := 32761) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12) (b := 32753) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 26 _ sub' cert_3
  · exact good_sound (a := 16518) (b := 16249) sub' (by decide)
  · exact sound deg 2 27 _ sub' cert_4
  · exact sound deg 2 28 _ sub' cert_5
  · exact good_sound (a := 1030) (b := 31737) sub' (by decide)
  · exact good_sound (a := 18566) (b := 14201) sub' (by decide)
  · exact sound deg 6 29 _ sub' cert_6
  · exact node_2 deg sub'
  · exact good_sound (a := 16390) (b := 16377) sub' (by decide)

private def g_s3 : Graph := extend g_0 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 56 (extend g_s3 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 62 (extend g_s3 3 7) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 66 (extend g_s4 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 70 (extend g_s4 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 71 (extend g_s4 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 72 (extend g_s4 2 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 73 (extend g_s4 2 12) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 2 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 80 (extend g_s5 12 2) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24710) (b := 8057) sub' (by decide)
  · exact good_sound (a := 12165) (b := 4218) sub' (by decide)
  · exact sound deg 6 80 _ sub' cert_15
  · exact good_sound (a := 8199) (b := 6264) sub' (by decide)
  · exact good_sound (a := 8199) (b := 6256) sub' (by decide)
  · exact good_sound (a := 2199) (b := 4192) sub' (by decide)
  · exact good_sound (a := 2199) (b := 4192) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8199) (b := 8056) sub' (by decide)
  · exact good_sound (a := 8199) (b := 7800) sub' (by decide)
  · exact good_sound (a := 8199) (b := 7288) sub' (by decide)
  · exact good_sound (a := 8199) (b := 6256) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 12165) (b := 20602) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 5 66 _ sub' cert_10
  · exact good_sound (a := 6) (b := 32761) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12) (b := 32753) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 70 _ sub' cert_11
  · exact good_sound (a := 16518) (b := 16249) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_12
  · exact sound deg 2 72 _ sub' cert_13
  · exact good_sound (a := 1030) (b := 31737) sub' (by decide)
  · exact good_sound (a := 18566) (b := 14201) sub' (by decide)
  · exact sound deg 6 73 _ sub' cert_14
  · exact node_5 deg sub'
  · exact good_sound (a := 16390) (b := 16377) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 93 (extend g_s3 3 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18582) (b := 14185) sub' (by decide)
  · exact sound deg 4 56 _ sub' cert_8
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 18582) (b := 14185) sub' (by decide)
  · exact good_sound (a := 18582) (b := 14185) sub' (by decide)
  · exact sound deg 3 62 _ sub' cert_9
  · exact good_sound (a := 18582) (b := 14185) sub' (by decide)
  · exact good_sound (a := 18582) (b := 14185) sub' (by decide)
  · exact good_sound (a := 18582) (b := 14185) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 18582) (b := 14185) sub' (by decide)
  · exact good_sound (a := 18582) (b := 14185) sub' (by decide)
  · exact sound deg 4 93 _ sub' cert_16

private def g_s6 : Graph := extend g_0 10 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 99 (extend g_s6 2 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 100 (extend g_s6 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 102 (extend g_s6 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 103 (extend g_s6 2 9) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 2 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 105 (extend g_s7 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 116 (extend g_s7 6 14) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 20614) (b := 3961) sub' (by decide)
  · exact good_sound (a := 22405) (b := 2170) sub' (by decide)
  · exact sound deg 6 105 _ sub' cert_21
  · exact good_sound (a := 4231) (b := 2168) sub' (by decide)
  · exact good_sound (a := 4231) (b := 2160) sub' (by decide)
  · exact good_sound (a := 2199) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4231) (b := 3960) sub' (by decide)
  · exact good_sound (a := 4231) (b := 3704) sub' (by decide)
  · exact good_sound (a := 4231) (b := 3192) sub' (by decide)
  · exact good_sound (a := 4231) (b := 2160) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 20614) (b := 12153) sub' (by decide)
  · exact sound deg 2 116 _ sub' cert_22

private def g_s8 : Graph := extend g_s6 2 13

private def g_s9 : Graph := extend g_s8 7 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 6 119 (extend g_s9 12 2) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10388) (b := 22369) sub' (by decide)
  · exact good_sound (a := 8324) (b := 6266) sub' (by decide)
  · exact sound deg 6 119 _ sub' cert_23
  · exact good_sound (a := 8324) (b := 6264) sub' (by decide)
  · exact good_sound (a := 8324) (b := 6256) sub' (by decide)
  · exact good_sound (a := 10388) (b := 4192) sub' (by decide)
  · exact good_sound (a := 10388) (b := 4192) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10388) (b := 22369) sub' (by decide)
  · exact good_sound (a := 10388) (b := 22369) sub' (by decide)
  · exact good_sound (a := 10388) (b := 22369) sub' (by decide)
  · exact good_sound (a := 8324) (b := 6256) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 10388) (b := 22369) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2198) (b := 30561) sub' (by decide)
  · exact good_sound (a := 2196) (b := 30561) sub' (by decide)
  · exact good_sound (a := 2204) (b := 30561) sub' (by decide)
  · exact good_sound (a := 2196) (b := 30561) sub' (by decide)
  · exact good_sound (a := 8199) (b := 6384) sub' (by decide)
  · exact good_sound (a := 8199) (b := 6384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8199) (b := 8184) sub' (by decide)
  · exact good_sound (a := 8199) (b := 7928) sub' (by decide)
  · exact good_sound (a := 8199) (b := 7416) sub' (by decide)
  · exact good_sound (a := 2196) (b := 30561) sub' (by decide)
  · exact good_sound (a := 8199) (b := 6384) sub' (by decide)
  · exact node_9 deg sub'
  · exact absurd (by decide) hn

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 99 _ sub' cert_17
  · exact good_sound (a := 6) (b := 32761) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12) (b := 32753) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 100 _ sub' cert_18
  · exact good_sound (a := 16518) (b := 16249) sub' (by decide)
  · exact sound deg 2 102 _ sub' cert_19
  · exact sound deg 2 103 _ sub' cert_20
  · exact good_sound (a := 1030) (b := 31737) sub' (by decide)
  · exact good_sound (a := 18566) (b := 14201) sub' (by decide)
  · exact node_7 deg sub'
  · exact node_8 deg sub'
  · exact good_sound (a := 16390) (b := 16377) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 18582) (b := 14177) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 1 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact sound deg 5 3 _ sub' cert_1
  · exact good_sound (a := 18582) (b := 14177) sub' (by decide)
  · exact good_sound (a := 18582) (b := 14177) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 18582) (b := 14177) sub' (by decide)
  · exact good_sound (a := 18582) (b := 14177) sub' (by decide)
  · exact absurd rfl hne
  · exact node_3 deg sub'
  · exact good_sound (a := 18582) (b := 14177) sub' (by decide)
  · exact good_sound (a := 18582) (b := 14177) sub' (by decide)
  · exact node_6 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30283

theorem PEqualNP.Outside.L_lib_30283 : let N : List (List ℕ) := [[1, 8], [2, 3], [4, 5], [2, 4], [6, 11], [4, 6], [7, 12], [0, 14], [1, 9], [3, 10], [1, 3], [6, 7], [7, 13], [0, 7], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30283.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
