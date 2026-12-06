import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29804

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 13], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 14 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 14 ∧ st.testBit v = true}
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
  a.testBit 7 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 0, 157, 1, 157, 42, 0, 72, 157, 73, 118, 157, 157, 157]), (7, [158, 0, 2, 159, 3, 160, 19, 0, 0, 161, 162, 26, 38, 40]), (10, [163, 164, 0, 0, 165, 166, 167, 164, 168, 164, 0, 169, 170, 171]), (11, [172, 173, 174, 0, 0, 175, 176, 4, 174, 173, 173, 0, 177, 178]), (10, [163, 164, 0, 0, 5, 166, 179, 164, 180, 164, 0, 181, 182, 183]), (13, [184, 185, 186, 6, 186, 0, 0, 185, 186, 185, 185, 186, 186, 0]), (2, [187, 188, 0, 0, 7, 189, 190, 13, 191, 188, 188, 0, 192, 193]), (3, [8, 194, 195, 0, 0, 0, 196, 9, 195, 194, 194, 195, 197, 198]), (5, [0, 199, 200, 201, 200, 0, 0, 202, 200, 203, 204, 200, 200, 200]), (5, [0, 199, 205, 201, 205, 0, 0, 10, 205, 199, 199, 205, 205, 205]), (0, [0, 0, 206, 207, 206, 206, 206, 0, 206, 11, 12, 206, 206, 206]), (1, [208, 0, 0, 209, 210, 211, 212, 213, 214, 0, 215, 216, 217, 218]), (9, [219, 220, 0, 221, 222, 223, 224, 220, 225, 0, 0, 226, 227, 228]), (3, [14, 194, 195, 0, 0, 0, 196, 15, 195, 194, 194, 195, 197, 198]), (5, [0, 199, 200, 201, 200, 0, 0, 202, 200, 203, 204, 200, 200, 200]), (5, [0, 199, 205, 201, 205, 0, 0, 16, 205, 199, 199, 205, 205, 205]), (0, [0, 0, 206, 207, 206, 206, 206, 0, 206, 17, 18, 206, 206, 206]), (1, [208, 0, 0, 209, 210, 211, 212, 213, 214, 0, 215, 216, 217, 218]), (9, [219, 220, 0, 221, 222, 223, 224, 220, 225, 0, 0, 226, 227, 228]), (3, [20, 229, 229, 0, 0, 0, 230, 230, 229, 229, 229, 229, 231, 232]), (5, [0, 233, 200, 233, 200, 0, 0, 21, 200, 233, 233, 200, 200, 200]), (13, [234, 235, 236, 235, 236, 0, 0, 22, 236, 235, 235, 236, 236, 0]), (10, [163, 164, 0, 0, 185, 237, 23, 164, 238, 164, 0, 239, 240, 241]), (0, [0, 0, 242, 242, 242, 242, 243, 0, 242, 24, 25, 242, 242, 242]), (1, [208, 0, 0, 244, 245, 211, 212, 213, 246, 0, 247, 248, 249, 250]), (9, [219, 220, 0, 251, 252, 223, 224, 220, 253, 0, 0, 254, 255, 256]), (2, [257, 258, 0, 0, 259, 260, 261, 27, 191, 258, 258, 0, 262, 263]), (10, [163, 164, 0, 0, 264, 166, 265, 164, 266, 164, 0, 28, 267, 268]), (13, [269, 239, 186, 29, 186, 0, 0, 239, 186, 239, 239, 186, 186, 0]), (8, [30, 0, 0, 270, 270, 270, 270, 31, 0, 271, 272, 273, 270, 270]), (0, [0, 0, 274, 275, 275, 275, 275, 0, 276, 277, 278, 279, 275, 275]), (9, [219, 280, 0, 32, 281, 282, 283, 280, 284, 0, 0, 35, 285, 286])]
private def br_1 : List (Nat × List Nat) := [(11, [287, 181, 288, 0, 0, 289, 290, 291, 288, 181, 292, 0, 33, 34]), (4, [293, 294, 295, 296, 0, 0, 297, 294, 295, 294, 298, 295, 0, 299]), (12, [300, 301, 302, 303, 302, 0, 304, 301, 302, 301, 305, 302, 0, 0]), (11, [287, 306, 174, 0, 0, 289, 290, 291, 174, 306, 181, 0, 36, 37]), (4, [293, 294, 307, 296, 0, 0, 297, 294, 307, 294, 294, 307, 0, 299]), (12, [300, 301, 308, 303, 308, 0, 304, 301, 308, 301, 301, 308, 0, 0]), (3, [39, 309, 309, 0, 0, 0, 310, 231, 309, 309, 309, 309, 231, 311]), (5, [0, 312, 200, 312, 200, 0, 0, 313, 200, 312, 312, 200, 200, 200]), (3, [41, 314, 314, 0, 0, 0, 315, 232, 314, 314, 314, 314, 231, 232]), (5, [0, 316, 200, 316, 200, 0, 0, 317, 200, 316, 316, 200, 200, 200]), (3, [318, 319, 43, 0, 0, 0, 45, 319, 55, 319, 319, 56, 70, 71]), (7, [158, 0, 44, 159, 194, 160, 229, 0, 0, 161, 162, 320, 309, 314]), (10, [163, 164, 0, 0, 195, 321, 322, 164, 323, 164, 0, 324, 325, 326]), (7, [158, 0, 327, 159, 328, 160, 46, 0, 0, 161, 162, 329, 310, 315]), (5, [0, 233, 330, 233, 330, 0, 0, 47, 330, 233, 233, 330, 330, 330]), (13, [331, 235, 332, 235, 332, 0, 0, 48, 332, 235, 235, 332, 332, 0]), (10, [163, 164, 0, 0, 185, 49, 52, 164, 238, 164, 0, 239, 240, 241]), (0, [0, 0, 333, 333, 333, 334, 333, 0, 333, 50, 51, 333, 333, 333]), (1, [208, 0, 0, 244, 245, 211, 212, 213, 246, 0, 335, 248, 249, 250]), (9, [219, 220, 0, 251, 252, 223, 224, 220, 253, 0, 0, 254, 255, 256]), (0, [0, 0, 242, 242, 242, 242, 243, 0, 242, 53, 54, 242, 242, 242]), (1, [208, 0, 0, 244, 245, 211, 212, 213, 246, 0, 247, 248, 249, 250]), (9, [219, 220, 0, 251, 252, 223, 224, 220, 253, 0, 0, 254, 255, 256]), (7, [158, 0, 336, 159, 194, 160, 229, 0, 0, 161, 162, 320, 309, 314]), (7, [158, 0, 57, 159, 194, 160, 229, 0, 0, 161, 162, 58, 309, 314]), (10, [163, 164, 0, 0, 195, 321, 322, 164, 337, 164, 0, 169, 325, 326]), (2, [338, 339, 0, 0, 340, 341, 341, 59, 342, 339, 339, 0, 343, 344]), (10, [163, 164, 0, 0, 195, 321, 322, 164, 345, 164, 0, 60, 325, 326]), (13, [269, 239, 186, 61, 186, 0, 0, 239, 186, 239, 239, 186, 186, 0]), (8, [62, 0, 0, 273, 273, 346, 346, 63, 0, 271, 272, 273, 273, 273]), (0, [0, 0, 274, 279, 279, 347, 347, 0, 276, 277, 278, 279, 279, 279]), (9, [219, 280, 0, 64, 348, 349, 283, 280, 350, 0, 0, 67, 351, 352])]
private def br_2 : List (Nat × List Nat) := [(11, [287, 181, 288, 0, 0, 353, 353, 291, 288, 181, 292, 0, 65, 66]), (4, [354, 355, 295, 355, 0, 0, 356, 355, 295, 355, 357, 295, 0, 358]), (12, [359, 360, 302, 360, 360, 0, 361, 360, 302, 360, 362, 302, 0, 0]), (11, [287, 306, 174, 0, 0, 363, 363, 291, 174, 306, 181, 0, 68, 69]), (4, [364, 357, 307, 357, 0, 0, 356, 357, 307, 357, 357, 307, 0, 365]), (12, [366, 362, 308, 362, 362, 0, 361, 362, 308, 362, 362, 308, 0, 0]), (13, [367, 368, 186, 368, 186, 0, 0, 368, 186, 368, 368, 186, 186, 0]), (13, [369, 370, 186, 370, 186, 0, 0, 370, 186, 370, 370, 186, 186, 0]), (7, [158, 0, 371, 159, 372, 160, 373, 0, 0, 161, 162, 374, 375, 376]), (1, [377, 0, 0, 378, 74, 379, 80, 380, 82, 0, 381, 83, 101, 111]), (3, [75, 78, 382, 0, 0, 0, 383, 79, 382, 384, 385, 382, 386, 387]), (5, [0, 76, 388, 388, 200, 0, 0, 77, 388, 389, 390, 388, 200, 200]), (0, [0, 0, 391, 391, 243, 392, 245, 0, 391, 393, 394, 391, 395, 396]), (0, [0, 0, 391, 391, 243, 392, 245, 0, 391, 393, 394, 391, 395, 396]), (0, [0, 0, 392, 392, 206, 392, 206, 0, 392, 210, 397, 392, 206, 206]), (0, [0, 0, 392, 392, 206, 392, 206, 0, 392, 210, 397, 392, 206, 206]), (0, [0, 0, 398, 398, 398, 398, 81, 0, 398, 212, 399, 398, 398, 398]), (5, [0, 243, 400, 400, 400, 0, 0, 243, 400, 401, 402, 400, 400, 400]), (7, [158, 0, 403, 404, 405, 160, 246, 0, 0, 406, 407, 408, 409, 410]), (13, [411, 412, 186, 84, 186, 0, 0, 412, 186, 89, 96, 186, 186, 0]), (2, [85, 86, 0, 0, 413, 414, 415, 87, 191, 416, 417, 0, 418, 419]), (7, [158, 0, 420, 421, 421, 160, 235, 0, 0, 422, 423, 424, 425, 426]), (7, [158, 0, 427, 428, 188, 160, 235, 0, 0, 429, 430, 258, 431, 432]), (7, [158, 0, 433, 159, 434, 160, 235, 0, 0, 435, 436, 88, 437, 438]), (10, [439, 440, 0, 0, 264, 441, 442, 440, 266, 440, 0, 443, 267, 268]), (2, [90, 91, 0, 0, 413, 92, 415, 93, 191, 416, 417, 0, 418, 419]), (7, [158, 0, 420, 421, 421, 160, 235, 0, 0, 422, 423, 424, 425, 444]), (7, [158, 0, 427, 428, 188, 160, 235, 0, 0, 429, 430, 258, 431, 445]), (3, [446, 447, 448, 0, 0, 0, 449, 447, 448, 450, 451, 447, 452, 453]), (7, [158, 0, 433, 159, 434, 160, 235, 0, 0, 435, 436, 94, 437, 438]), (10, [454, 266, 0, 0, 264, 95, 265, 443, 266, 266, 0, 443, 267, 268]), (3, [455, 320, 321, 0, 0, 0, 449, 456, 321, 450, 457, 321, 452, 453])]
private def br_3 : List (Nat × List Nat) := [(2, [97, 98, 0, 0, 413, 458, 415, 99, 191, 416, 417, 0, 418, 419]), (7, [158, 0, 420, 421, 421, 160, 235, 0, 0, 459, 423, 424, 425, 444]), (7, [158, 0, 427, 428, 188, 160, 235, 0, 0, 429, 430, 258, 431, 445]), (7, [158, 0, 433, 159, 434, 160, 235, 0, 0, 460, 436, 100, 437, 438]), (9, [461, 462, 0, 463, 281, 464, 465, 462, 284, 0, 0, 466, 285, 286]), (0, [0, 0, 467, 467, 467, 467, 102, 0, 467, 468, 469, 467, 105, 108]), (3, [103, 206, 470, 0, 0, 0, 471, 206, 470, 206, 206, 470, 104, 472]), (5, [0, 243, 200, 243, 200, 0, 0, 243, 200, 243, 243, 200, 200, 200]), (7, [158, 0, 473, 474, 475, 160, 476, 0, 0, 477, 478, 479, 476, 476]), (3, [106, 206, 470, 0, 0, 0, 334, 206, 470, 206, 206, 470, 107, 480]), (5, [0, 243, 200, 243, 200, 0, 0, 243, 200, 243, 243, 200, 200, 200]), (7, [158, 0, 473, 474, 475, 160, 476, 0, 0, 477, 478, 479, 476, 476]), (3, [109, 206, 470, 0, 0, 0, 334, 206, 470, 206, 206, 470, 110, 472]), (5, [0, 243, 200, 243, 200, 0, 0, 243, 200, 243, 243, 200, 200, 200]), (7, [158, 0, 473, 474, 475, 160, 476, 0, 0, 477, 478, 479, 476, 476]), (0, [0, 0, 481, 481, 481, 481, 112, 0, 481, 482, 483, 481, 481, 115]), (5, [0, 243, 484, 243, 484, 0, 0, 243, 484, 243, 243, 484, 484, 113]), (7, [158, 0, 485, 486, 487, 160, 233, 0, 0, 488, 489, 490, 491, 114]), (3, [200, 206, 492, 0, 0, 0, 330, 206, 492, 206, 206, 492, 476, 493]), (5, [0, 243, 484, 243, 484, 0, 0, 243, 484, 243, 243, 484, 484, 116]), (7, [158, 0, 485, 486, 487, 160, 233, 0, 0, 488, 489, 490, 491, 117]), (3, [200, 206, 492, 0, 0, 0, 334, 206, 492, 206, 206, 492, 476, 493]), (9, [494, 495, 0, 496, 119, 497, 131, 495, 136, 0, 0, 137, 148, 153]), (13, [498, 499, 186, 120, 499, 0, 0, 499, 186, 499, 124, 500, 499, 0]), (7, [158, 0, 501, 159, 121, 160, 235, 0, 0, 161, 502, 281, 122, 123]), (10, [439, 440, 0, 0, 503, 441, 442, 440, 180, 440, 0, 504, 182, 183]), (3, [505, 309, 348, 0, 0, 0, 506, 507, 348, 309, 508, 348, 509, 510]), (3, [511, 314, 348, 0, 0, 0, 506, 512, 348, 513, 508, 348, 509, 510]), (7, [158, 0, 501, 159, 125, 160, 235, 0, 0, 161, 502, 281, 129, 130]), (10, [514, 180, 0, 0, 515, 126, 179, 515, 180, 180, 0, 504, 182, 183]), (3, [516, 194, 348, 0, 0, 0, 506, 127, 348, 194, 508, 348, 509, 510]), (0, [0, 0, 517, 517, 206, 517, 206, 0, 517, 128, 222, 517, 206, 206])]
private def br_4 : List (Nat × List Nat) := [(1, [518, 0, 0, 209, 210, 519, 212, 213, 405, 0, 215, 520, 468, 482]), (3, [521, 309, 348, 0, 0, 0, 506, 522, 348, 309, 508, 348, 509, 510]), (3, [523, 314, 348, 0, 0, 0, 506, 524, 348, 314, 508, 348, 509, 510]), (7, [158, 0, 525, 526, 527, 160, 132, 0, 0, 161, 528, 529, 530, 531]), (3, [133, 229, 532, 0, 0, 0, 533, 533, 532, 229, 534, 532, 522, 524]), (5, [0, 233, 535, 535, 535, 0, 0, 134, 535, 233, 536, 535, 535, 535]), (0, [0, 0, 537, 537, 537, 537, 243, 0, 537, 135, 224, 537, 537, 537]), (1, [518, 0, 0, 538, 245, 211, 212, 213, 246, 0, 539, 248, 249, 540]), (7, [158, 0, 541, 542, 543, 160, 253, 0, 0, 161, 544, 284, 545, 546]), (13, [547, 500, 186, 138, 186, 0, 0, 500, 186, 500, 143, 186, 186, 0]), (11, [548, 549, 174, 0, 0, 550, 551, 549, 174, 549, 139, 0, 141, 142]), (7, [158, 0, 552, 553, 173, 160, 235, 0, 0, 161, 554, 140, 555, 556]), (10, [439, 440, 0, 0, 264, 441, 442, 440, 266, 440, 0, 557, 267, 268]), (4, [558, 559, 307, 560, 0, 0, 561, 559, 307, 559, 562, 307, 0, 563]), (12, [564, 565, 308, 566, 308, 0, 567, 565, 308, 565, 568, 308, 0, 0]), (11, [548, 549, 174, 0, 0, 550, 569, 549, 174, 549, 144, 0, 146, 147]), (7, [158, 0, 552, 553, 173, 160, 235, 0, 0, 161, 554, 145, 555, 570]), (10, [571, 266, 0, 0, 264, 572, 265, 573, 266, 266, 0, 573, 267, 268]), (4, [558, 559, 307, 560, 0, 0, 561, 559, 307, 559, 562, 307, 0, 563]), (12, [564, 565, 308, 566, 308, 0, 567, 565, 308, 565, 568, 308, 0, 0]), (13, [574, 575, 186, 149, 186, 0, 0, 575, 186, 575, 150, 186, 186, 0]), (3, [576, 577, 351, 0, 0, 0, 578, 577, 351, 577, 579, 351, 577, 580]), (7, [158, 0, 581, 582, 583, 160, 235, 0, 0, 161, 584, 285, 151, 152]), (3, [585, 309, 351, 0, 0, 0, 578, 522, 351, 309, 579, 351, 522, 580]), (3, [586, 314, 351, 0, 0, 0, 578, 524, 351, 314, 579, 351, 522, 580]), (7, [158, 0, 587, 588, 589, 160, 154, 0, 0, 161, 590, 286, 591, 155]), (12, [592, 593, 308, 594, 308, 0, 595, 596, 308, 593, 597, 308, 0, 0]), (3, [156, 314, 352, 0, 0, 0, 598, 524, 352, 314, 599, 352, 522, 524]), (5, [0, 316, 200, 600, 200, 0, 0, 317, 200, 601, 602, 200, 200, 200])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(1707, 14676), (129, 16254), (169, 16214), (161, 16222), (1705, 14678), (1193, 15190), (1667, 14716), (1666, 14716), (173, 14162), (1699, 14684), (189, 1858), (189, 1794), (173, 16210), (189, 14146), (189, 10050), (248, 3847), (177, 3846), (1723, 2308), (12504, 3879), (177, 3910), (177, 16198), (177, 12102), (177, 1858), (177, 1794), (3714, 12668), (177, 14146), (177, 10050), (13971, 2412), (13970, 2412), (1707, 14612), (248, 1799), (177, 1798)]
private def lf_1 : List (Nat × Nat) := [(12440, 1895), (177, 1862), (1723, 260), (177, 14150), (177, 10054), (177, 3854), (1715, 2316), (1715, 2380), (1715, 14668), (1715, 10572), (12497, 3886), (1675, 14644), (14034, 2348), (176, 3855), (1712, 2319), (1200, 2831), (1674, 14644), (1674, 14709), (14034, 2349), (131, 14716), (138, 16245), (12498, 3885), (162, 16221), (194, 16189), (130, 16253), (176, 258), (1162, 15221), (2178, 14205), (12426, 3957), (8330, 8053), (643, 14716), (642, 15741)]
private def lf_2 : List (Nat × Nat) := [(650, 15733), (13010, 3373), (674, 15709), (706, 15677), (176, 770), (2690, 13693), (12938, 3445), (8842, 7541), (193, 3854), (200, 16183), (12488, 3895), (8392, 7991), (193, 16190), (232, 16151), (193, 16158), (1675, 14612), (1698, 14684), (193, 1794), (16018, 364), (13954, 2428), (9858, 6524), (1730, 14653), (1706, 14677), (170, 16213), (178, 3917), (193, 258), (1218, 15165), (2226, 1869), (4258, 3917), (8322, 8061), (682, 15701), (690, 3405)]
private def lf_3 : List (Nat × Nat) := [(193, 770), (2738, 1357), (4770, 3405), (8834, 7549), (2296, 1799), (2233, 1798), (2217, 14166), (14552, 1831), (2233, 1862), (2233, 14150), (2233, 10054), (2217, 14162), (2233, 1858), (2233, 1794), (2233, 14146), (2233, 10050), (16019, 364), (134, 12664), (134, 16248), (134, 15736), (134, 14712), (16082, 301), (134, 12665), (134, 257), (134, 16249), (134, 15737), (134, 14713), (642, 14716), (2217, 13138), (675, 14684), (706, 14620), (2233, 770)]
private def lf_4 : List (Nat × Nat) := [(2233, 13122), (2233, 9026), (3715, 12668), (699, 2308), (3747, 12636), (3778, 12572), (2176, 14207), (699, 3332), (3731, 364), (3730, 364), (683, 2324), (7843, 284), (7843, 348), (683, 3348), (7843, 8540), (7827, 364), (7826, 364), (683, 6420), (11970, 4380), (11939, 4444), (683, 7444), (2690, 12668), (1707, 2324), (1707, 6420), (4257, 3854), (4257, 3918), (4257, 12110), (12481, 3902), (4256, 3855), (8353, 3854), (8353, 3918), (8385, 7998)]
private def lf_5 : List (Nat × Nat) := [(8352, 3855), (1675, 14708), (1674, 14708), (2225, 1806), (1699, 2316), (1730, 2316), (140, 1794), (3763, 268), (5795, 2316), (9922, 2316), (2229, 1866), (177, 3918), (2225, 1870), (1738, 14644), (224, 16159), (1706, 14612), (1698, 14685), (1738, 14645), (1186, 15197), (2229, 1802), (2188, 1794), (2184, 1799), (2184, 1798), (3722, 12660), (3722, 356), (3722, 260), (3722, 12644), (3722, 8548), (2184, 1794), (134, 352), (134, 353), (691, 2316)]
private def lf_6 : List (Nat × Nat) := [(675, 14620), (2184, 770), (4771, 2316), (8898, 2316), (12954, 2404), (667, 14692), (666, 14692), (6305, 1886), (1690, 14692), (8858, 6500), (4763, 10596), (4762, 10596), (10401, 5982), (5786, 10596), (13978, 2404), (1691, 14692), (9882, 6500), (5787, 10596), (13963, 2420), (13962, 2420), (9867, 6516), (9866, 6516), (14548, 1835), (12496, 3887), (192, 16191), (14544, 1839), (12480, 3903), (8384, 7999), (131, 16252), (171, 16212), (163, 16220), (130, 16252)]
private def lf_7 : List (Nat × Nat) := [(1195, 15188), (179, 2316), (179, 3916), (179, 3852), (179, 3340), (179, 16204), (179, 12108), (12498, 2348), (12498, 3884), (12498, 3372), (178, 2317), (12498, 2349), (178, 3853), (178, 3341), (178, 16205), (178, 12109), (12498, 3373), (194, 14653), (194, 15677), (194, 14652), (194, 16188), (194, 15676), (189, 258), (185, 258), (177, 258), (701, 258), (1213, 258), (2233, 258), (4257, 258), (8353, 258), (14483, 1900), (14482, 1900)]
private def lf_8 : List (Nat × Nat) := [(2219, 14164), (14490, 1892), (2235, 1860), (2235, 1796), (2235, 1284), (2235, 14148), (2235, 10052), (133, 16250), (1784, 263), (645, 14714), (1157, 14714), (3832, 263), (5864, 263), (12440, 1799), (173, 14674), (185, 1798), (685, 14674), (1197, 14674), (4257, 1798), (12440, 1798), (132, 16251), (13012, 2347), (644, 14715), (1156, 14715), (12996, 2363), (8900, 6459), (1667, 14620), (1666, 14620), (1699, 14620), (1730, 14620), (16080, 303), (9960, 263)]
private def lf_9 : List (Nat × Nat) := [(8353, 1798), (2187, 1892), (2186, 1892), (2227, 268), (2227, 1868), (2227, 1804), (3210, 868), (2227, 14156), (2227, 10060), (16017, 366), (2185, 1890), (2184, 1891), (2227, 1292), (15514, 868), (645, 15738), (644, 15739), (643, 15644), (642, 15644), (683, 15636), (675, 15644), (706, 15644), (15056, 303), (12482, 2365), (12482, 3901), (12482, 3389), (4259, 2316), (4259, 3916), (4259, 12108), (189, 12610), (185, 12610), (177, 16206), (14024, 2359)]
private def lf_10 : List (Nat × Nat) := [(701, 12610), (1213, 12610), (2233, 12610), (9930, 6453), (8386, 6461), (8386, 7997), (8386, 7485), (8386, 6460), (189, 8514), (185, 8514), (177, 8514), (701, 8514), (1213, 8514), (2233, 8514), (4257, 8514), (8354, 2316), (9928, 6455), (643, 15740), (642, 15740), (683, 15700), (675, 15708), (12947, 3436), (12946, 3436), (14994, 1388), (173, 13138), (1197, 13138), (13520, 2863), (15568, 815), (12425, 3958), (691, 3404), (12424, 3959), (691, 3340)]
private def lf_11 : List (Nat × Nat) := [(691, 15692), (691, 11596), (8329, 8054), (8328, 8055), (9864, 6519), (13457, 2926), (13456, 2927), (1264, 2831), (13010, 2349), (131, 15740), (163, 15708), (14546, 1837), (13453, 882), (13512, 2871), (9357, 4978), (9416, 6967), (189, 834), (185, 834), (177, 834), (1213, 834), (2233, 834), (4257, 834), (8353, 834), (706, 2316), (1224, 15159), (706, 3340), (706, 14652), (706, 15676), (706, 14653), (139, 15732), (1194, 15189), (8354, 3917)]
private def lf_12 : List (Nat × Nat) := [(189, 770), (185, 770), (177, 770), (1213, 770), (4257, 770), (8353, 770), (14995, 1388), (2691, 13692), (2690, 13692), (2723, 13660), (2754, 12572), (173, 15186), (185, 3846), (1197, 15186), (4257, 3846), (12440, 3846), (3714, 12572), (2707, 1388), (2706, 1388), (6819, 284), (6819, 1372), (6819, 1308), (6819, 9564), (6803, 1388), (6802, 1388), (10946, 4380), (10915, 5468), (10946, 5404), (2754, 13596), (8353, 3846), (15505, 878), (3233, 13150)]
private def lf_13 : List (Nat × Nat) := [(3200, 13183), (12931, 3452), (12930, 3452), (12939, 3444), (12938, 3444), (4771, 3404), (4771, 3340), (4771, 11596), (189, 13122), (185, 13122), (177, 13122), (1213, 13122), (13449, 2934), (9357, 4962), (189, 9026), (185, 9026), (177, 9026), (1213, 9026), (4257, 9026), (1256, 6935), (193, 7966), (8898, 6428), (8867, 7516), (5340, 8995), (8898, 7452), (8867, 3404), (8898, 3340), (8898, 6460), (8864, 2319), (8898, 7484)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 157 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 157
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 14) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 14, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 14, w ≠ v → w ∉ g v →
      (∀ u < 14, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (14, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 2 (extend g_s1 7 2) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 7 4

private def g_s3 : Graph := extend g_s2 11 7

private def g_s4 : Graph := extend g_s3 10 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 6 (extend g_s4 13 3) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13971) (b := 2412) sub' (by decide)
  · exact good_sound (a := 13970) (b := 2412) sub' (by decide)
  · exact good_sound (a := 1707) (b := 14612) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_1
  · exact good_sound (a := 1707) (b := 14612) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13970) (b := 2412) sub' (by decide)
  · exact good_sound (a := 1707) (b := 14612) sub' (by decide)
  · exact good_sound (a := 13970) (b := 2412) sub' (by decide)
  · exact good_sound (a := 13970) (b := 2412) sub' (by decide)
  · exact good_sound (a := 1707) (b := 14612) sub' (by decide)
  · exact good_sound (a := 1707) (b := 14612) sub' (by decide)
  · exact absurd rfl hne

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1667) (b := 14716) sub' (by decide)
  · exact good_sound (a := 1666) (b := 14716) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 1699) (b := 14684) sub' (by decide)
  · exact good_sound (a := 177) (b := 1858) sub' (by decide)
  · exact good_sound (a := 1666) (b := 14716) sub' (by decide)
  · exact good_sound (a := 177) (b := 1794) sub' (by decide)
  · exact good_sound (a := 1666) (b := 14716) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3714) (b := 12668) sub' (by decide)
  · exact good_sound (a := 177) (b := 14146) sub' (by decide)
  · exact good_sound (a := 177) (b := 10050) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 248) (b := 3847) sub' (by decide)
  · exact good_sound (a := 177) (b := 3846) sub' (by decide)
  · exact good_sound (a := 1723) (b := 2308) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12504) (b := 3879) sub' (by decide)
  · exact good_sound (a := 177) (b := 3910) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 1723) (b := 2308) sub' (by decide)
  · exact good_sound (a := 177) (b := 3846) sub' (by decide)
  · exact good_sound (a := 177) (b := 3846) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 177) (b := 16198) sub' (by decide)
  · exact good_sound (a := 177) (b := 12102) sub' (by decide)

private def g_s5 : Graph := extend g_s1 7 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 20 (extend g_s5 3 0) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 20 _ sub' cert_2
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 200) (b := 16183) sub' (by decide)
  · exact good_sound (a := 200) (b := 16183) sub' (by decide)
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact good_sound (a := 12488) (b := 3895) sub' (by decide)
  · exact good_sound (a := 8392) (b := 7991) sub' (by decide)

private def g_s6 : Graph := extend g_s1 7 11

private def g_s7 : Graph := extend g_s6 2 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 28 (extend g_s7 10 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1667) (b := 14716) sub' (by decide)
  · exact good_sound (a := 1666) (b := 14716) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2217) (b := 14162) sub' (by decide)
  · exact good_sound (a := 1699) (b := 14684) sub' (by decide)
  · exact good_sound (a := 2233) (b := 1858) sub' (by decide)
  · exact good_sound (a := 1666) (b := 14716) sub' (by decide)
  · exact good_sound (a := 2233) (b := 1794) sub' (by decide)
  · exact good_sound (a := 1666) (b := 14716) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 28 _ sub' cert_3
  · exact good_sound (a := 2233) (b := 14146) sub' (by decide)
  · exact good_sound (a := 2233) (b := 10050) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2296) (b := 1799) sub' (by decide)
  · exact good_sound (a := 2233) (b := 1798) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2217) (b := 14166) sub' (by decide)
  · exact good_sound (a := 14552) (b := 1831) sub' (by decide)
  · exact good_sound (a := 2233) (b := 1862) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 1723) (b := 260) sub' (by decide)
  · exact good_sound (a := 2233) (b := 1798) sub' (by decide)
  · exact good_sound (a := 2233) (b := 1798) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2233) (b := 14150) sub' (by decide)
  · exact good_sound (a := 2233) (b := 10054) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 38 (extend g_s1 7 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 40 (extend g_s1 7 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 16254) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 2 _ sub' cert_0
  · exact good_sound (a := 169) (b := 16214) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 161) (b := 16222) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1705) (b := 14678) sub' (by decide)
  · exact good_sound (a := 1193) (b := 15190) sub' (by decide)
  · exact node_6 deg sub'
  · exact sound deg 3 38 _ sub' cert_4
  · exact sound deg 3 40 _ sub' cert_5

private def g_s8 : Graph := extend g_0 6 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 43 (extend g_s8 3 2) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 3 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 46 (extend g_s9 7 6) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 16254) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2229) (b := 1866) sub' (by decide)
  · exact good_sound (a := 169) (b := 16214) sub' (by decide)
  · exact good_sound (a := 177) (b := 3918) sub' (by decide)
  · exact good_sound (a := 161) (b := 16222) sub' (by decide)
  · exact sound deg 6 46 _ sub' cert_7
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1705) (b := 14678) sub' (by decide)
  · exact good_sound (a := 1193) (b := 15190) sub' (by decide)
  · exact good_sound (a := 2225) (b := 1870) sub' (by decide)
  · exact good_sound (a := 4257) (b := 3918) sub' (by decide)
  · exact good_sound (a := 8353) (b := 3918) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 55 (extend g_s8 3 8) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s8 3 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 57 (extend g_s10 7 2) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 7 11

private def g_s12 : Graph := extend g_s11 2 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 60 (extend g_s12 10 11) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1667) (b := 14716) sub' (by decide)
  · exact good_sound (a := 1666) (b := 14716) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1715) (b := 2316) sub' (by decide)
  · exact good_sound (a := 1699) (b := 2316) sub' (by decide)
  · exact good_sound (a := 1730) (b := 2316) sub' (by decide)
  · exact good_sound (a := 1666) (b := 14716) sub' (by decide)
  · exact good_sound (a := 2184) (b := 1794) sub' (by decide)
  · exact good_sound (a := 1666) (b := 14716) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 60 _ sub' cert_10
  · exact good_sound (a := 5795) (b := 2316) sub' (by decide)
  · exact good_sound (a := 9922) (b := 2316) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 2184) (b := 1799) sub' (by decide)
  · exact good_sound (a := 2184) (b := 1798) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3722) (b := 12660) sub' (by decide)
  · exact good_sound (a := 3722) (b := 356) sub' (by decide)
  · exact good_sound (a := 3722) (b := 356) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 3722) (b := 260) sub' (by decide)
  · exact good_sound (a := 2184) (b := 1798) sub' (by decide)
  · exact good_sound (a := 2184) (b := 1798) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3722) (b := 12644) sub' (by decide)
  · exact good_sound (a := 3722) (b := 8548) sub' (by decide)

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 16254) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 57 _ sub' cert_9
  · exact good_sound (a := 169) (b := 16214) sub' (by decide)
  · exact good_sound (a := 177) (b := 3854) sub' (by decide)
  · exact good_sound (a := 161) (b := 16222) sub' (by decide)
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1705) (b := 14678) sub' (by decide)
  · exact good_sound (a := 1193) (b := 15190) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 4257) (b := 3854) sub' (by decide)
  · exact good_sound (a := 8353) (b := 3854) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 70 (extend g_s8 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 71 (extend g_s8 3 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1675) (b := 14708) sub' (by decide)
  · exact good_sound (a := 1674) (b := 14708) sub' (by decide)
  · exact sound deg 3 43 _ sub' cert_6
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 1674) (b := 14708) sub' (by decide)
  · exact sound deg 2 55 _ sub' cert_8
  · exact good_sound (a := 1674) (b := 14708) sub' (by decide)
  · exact good_sound (a := 1674) (b := 14708) sub' (by decide)
  · exact node_10 deg sub'
  · exact sound deg 2 70 _ sub' cert_11
  · exact sound deg 2 71 _ sub' cert_12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 72 (extend g_0 6 7) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_0 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 4 74 (extend g_s13 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 80 (extend g_s13 1 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 82 (extend g_s13 1 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 83 (extend g_s13 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 4 101 (extend g_s13 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 5 111 (extend g_s13 1 13) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 131) (b := 16252) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 171) (b := 16212) sub' (by decide)
  · exact sound deg 4 74 _ sub' cert_14
  · exact good_sound (a := 163) (b := 16220) sub' (by decide)
  · exact sound deg 3 80 _ sub' cert_15
  · exact good_sound (a := 130) (b := 16252) sub' (by decide)
  · exact sound deg 2 82 _ sub' cert_16
  · exact absurd (by decide) hn
  · exact good_sound (a := 1195) (b := 15188) sub' (by decide)
  · exact sound deg 6 83 _ sub' cert_17
  · exact sound deg 4 101 _ sub' cert_18
  · exact sound deg 5 111 _ sub' cert_19

private def g_s14 : Graph := extend g_0 6 10

private def g_s15 : Graph := extend g_s14 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 120 (extend g_s15 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 124 (extend g_s15 13 10) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12947) (b := 3436) sub' (by decide)
  · exact good_sound (a := 12946) (b := 3436) sub' (by decide)
  · exact good_sound (a := 1707) (b := 14612) sub' (by decide)
  · exact sound deg 3 120 _ sub' cert_20
  · exact good_sound (a := 12946) (b := 3436) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12946) (b := 3436) sub' (by decide)
  · exact good_sound (a := 1707) (b := 14612) sub' (by decide)
  · exact good_sound (a := 12946) (b := 3436) sub' (by decide)
  · exact sound deg 6 124 _ sub' cert_21
  · exact good_sound (a := 14994) (b := 1388) sub' (by decide)
  · exact good_sound (a := 12946) (b := 3436) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 6 131 (extend g_s14 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 136 (extend g_s14 9 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 5 137 (extend g_s14 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 4 148 (extend g_s14 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 4 153 (extend g_s14 9 13) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 643) (b := 15740) sub' (by decide)
  · exact good_sound (a := 642) (b := 15740) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 683) (b := 15700) sub' (by decide)
  · exact node_15 deg sub'
  · exact good_sound (a := 675) (b := 15708) sub' (by decide)
  · exact sound deg 6 131 _ sub' cert_22
  · exact good_sound (a := 642) (b := 15740) sub' (by decide)
  · exact sound deg 2 136 _ sub' cert_23
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 137 _ sub' cert_24
  · exact sound deg 4 148 _ sub' cert_25
  · exact sound deg 4 153 _ sub' cert_26

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1707) (b := 14676) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 1707) (b := 14676) sub' (by decide)
  · exact node_8 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 72 _ sub' cert_13
  · exact good_sound (a := 1707) (b := 14676) sub' (by decide)
  · exact node_13 deg sub'
  · exact node_14 deg sub'
  · exact good_sound (a := 1707) (b := 14676) sub' (by decide)
  · exact good_sound (a := 1707) (b := 14676) sub' (by decide)
  · exact good_sound (a := 1707) (b := 14676) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29804

theorem PEqualNP.Outside.L_lib_29804 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 13], [5, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29804.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
