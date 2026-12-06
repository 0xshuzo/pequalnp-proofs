import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30469

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 5], [5, 12], [6, 13], [0, 15], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [5, 6], [6, 14], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 4 ∧ q 0 = 12 ∧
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
  a.testBit 4 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 4 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 133, 0, 0, 18, 20, 133, 67, 83, 134, 133, 0, 133, 101, 114, 133]), (4, [135, 2, 136, 137, 0, 0, 4, 138, 139, 140, 5, 6, 0, 141, 142, 7]), (9, [143, 0, 0, 144, 3, 143, 143, 143, 143, 0, 145, 146, 143, 143, 143, 143]), (2, [147, 148, 0, 0, 0, 147, 147, 147, 147, 147, 148, 148, 147, 147, 147, 147]), (14, [0, 149, 150, 151, 152, 152, 0, 153, 154, 155, 156, 157, 158, 152, 0, 159]), (9, [160, 0, 0, 161, 162, 160, 160, 160, 160, 0, 162, 163, 160, 160, 160, 160]), (9, [164, 0, 0, 165, 166, 164, 164, 164, 164, 0, 162, 166, 164, 164, 164, 164]), (6, [0, 167, 168, 169, 8, 170, 0, 171, 172, 173, 174, 175, 176, 170, 170, 0]), (14, [0, 177, 150, 151, 152, 152, 0, 153, 154, 155, 178, 179, 180, 152, 0, 9]), (9, [181, 0, 0, 182, 10, 183, 181, 181, 181, 0, 184, 185, 181, 183, 183, 11]), (2, [186, 148, 0, 0, 0, 187, 148, 186, 186, 186, 148, 148, 148, 187, 187, 148]), (13, [12, 188, 189, 190, 191, 191, 0, 192, 193, 194, 195, 196, 197, 0, 0, 15]), (15, [0, 0, 198, 199, 200, 201, 202, 203, 204, 205, 13, 14, 202, 201, 206, 0]), (1, [207, 0, 0, 208, 209, 210, 211, 207, 207, 212, 0, 213, 211, 214, 215, 211]), (10, [216, 217, 0, 218, 219, 220, 217, 216, 216, 221, 0, 0, 217, 222, 223, 217]), (15, [0, 0, 198, 199, 200, 224, 225, 226, 227, 228, 16, 17, 225, 224, 201, 0]), (1, [207, 0, 0, 208, 209, 210, 229, 207, 207, 230, 0, 213, 229, 231, 232, 229]), (10, [216, 233, 0, 218, 219, 220, 233, 216, 216, 234, 0, 0, 233, 235, 236, 233]), (4, [135, 237, 136, 19, 0, 0, 238, 138, 139, 140, 239, 240, 0, 141, 142, 241]), (2, [242, 242, 0, 0, 0, 242, 242, 242, 242, 242, 242, 242, 242, 242, 242, 242]), (3, [21, 243, 24, 0, 0, 0, 243, 47, 52, 244, 243, 243, 243, 61, 64, 243]), (14, [0, 245, 246, 22, 247, 247, 0, 248, 249, 250, 251, 252, 23, 247, 0, 253]), (4, [254, 255, 136, 137, 0, 0, 256, 257, 139, 140, 258, 259, 0, 260, 261, 262]), (4, [263, 264, 136, 137, 0, 0, 158, 265, 139, 140, 266, 267, 0, 141, 142, 180]), (9, [268, 0, 0, 25, 268, 268, 26, 268, 268, 0, 269, 270, 31, 268, 268, 32]), (4, [135, 144, 136, 137, 0, 0, 271, 138, 139, 140, 161, 165, 0, 141, 142, 182]), (4, [135, 143, 136, 137, 0, 0, 27, 138, 139, 140, 160, 164, 0, 141, 142, 183]), (12, [272, 273, 274, 274, 28, 0, 0, 275, 276, 277, 278, 279, 0, 280, 281, 282]), (14, [0, 283, 284, 285, 247, 247, 0, 29, 30, 286, 287, 252, 158, 247, 0, 181]), (0, [0, 0, 288, 288, 289, 289, 290, 0, 291, 292, 293, 294, 290, 289, 289, 290]), (7, [295, 0, 296, 296, 295, 295, 297, 0, 0, 298, 299, 300, 297, 295, 295, 297]), (4, [135, 143, 136, 137, 0, 0, 301, 138, 139, 140, 160, 164, 0, 141, 142, 183])]
private def br_1 : List (Nat × List Nat) := [(4, [135, 143, 136, 137, 0, 0, 33, 138, 139, 140, 160, 164, 0, 141, 142, 38]), (12, [272, 302, 274, 274, 34, 0, 0, 275, 276, 277, 303, 304, 0, 280, 281, 37]), (14, [0, 283, 284, 285, 247, 247, 0, 35, 36, 286, 287, 252, 158, 247, 0, 253]), (0, [0, 0, 288, 288, 289, 289, 290, 0, 291, 292, 293, 294, 290, 289, 289, 290]), (7, [295, 0, 296, 296, 295, 295, 297, 0, 0, 298, 299, 300, 297, 295, 295, 297]), (6, [0, 305, 306, 307, 308, 309, 0, 310, 311, 312, 313, 314, 176, 315, 316, 0]), (6, [0, 317, 318, 318, 39, 170, 0, 310, 311, 319, 320, 321, 176, 170, 170, 0]), (12, [309, 322, 323, 323, 40, 0, 0, 309, 309, 309, 324, 325, 0, 326, 327, 309]), (8, [328, 41, 0, 329, 328, 328, 330, 328, 0, 0, 331, 332, 330, 328, 328, 44]), (14, [0, 283, 284, 285, 247, 247, 0, 42, 43, 286, 287, 252, 180, 247, 0, 253]), (0, [0, 0, 288, 288, 289, 289, 290, 0, 291, 292, 293, 294, 290, 289, 289, 290]), (7, [295, 0, 333, 333, 295, 295, 297, 0, 0, 298, 299, 300, 297, 295, 295, 297]), (14, [0, 283, 284, 285, 247, 247, 0, 45, 46, 334, 287, 252, 180, 247, 0, 253]), (0, [0, 0, 288, 288, 289, 289, 290, 0, 291, 292, 293, 294, 290, 289, 289, 290]), (7, [295, 0, 296, 296, 295, 295, 297, 0, 0, 298, 299, 300, 297, 295, 295, 297]), (14, [0, 245, 246, 48, 247, 247, 0, 49, 249, 250, 251, 252, 51, 247, 0, 253]), (4, [254, 255, 136, 137, 0, 0, 256, 257, 139, 140, 258, 259, 0, 260, 261, 262]), (0, [0, 0, 335, 50, 336, 336, 290, 0, 337, 338, 339, 340, 290, 336, 336, 290]), (4, [341, 342, 136, 137, 0, 0, 343, 344, 139, 140, 345, 346, 0, 347, 348, 349]), (4, [263, 264, 136, 137, 0, 0, 158, 265, 139, 140, 266, 267, 0, 141, 142, 180]), (14, [0, 245, 246, 53, 247, 247, 0, 54, 55, 286, 251, 252, 60, 247, 0, 253]), (4, [254, 255, 136, 137, 0, 0, 256, 257, 139, 140, 258, 259, 0, 260, 261, 262]), (0, [0, 0, 350, 351, 352, 352, 290, 0, 351, 351, 353, 354, 290, 352, 352, 290]), (7, [355, 0, 356, 56, 355, 355, 297, 0, 0, 57, 357, 358, 297, 355, 355, 297]), (4, [359, 360, 136, 137, 0, 0, 361, 362, 139, 140, 363, 364, 0, 365, 366, 367]), (9, [368, 0, 0, 58, 368, 368, 298, 368, 59, 0, 369, 370, 298, 368, 368, 298]), (4, [371, 144, 136, 137, 0, 0, 372, 373, 374, 140, 161, 165, 0, 141, 142, 375]), (4, [376, 143, 136, 137, 0, 0, 377, 378, 374, 140, 160, 164, 0, 141, 142, 379]), (4, [263, 264, 136, 137, 0, 0, 158, 265, 139, 140, 266, 267, 0, 141, 142, 180]), (5, [380, 381, 382, 62, 383, 0, 0, 384, 385, 386, 387, 388, 63, 0, 389, 390]), (4, [391, 392, 136, 137, 0, 0, 393, 394, 139, 140, 395, 396, 0, 397, 398, 399]), (4, [400, 401, 136, 137, 0, 0, 402, 403, 139, 140, 404, 405, 0, 406, 407, 408])]
private def br_2 : List (Nat × List Nat) := [(13, [409, 410, 411, 65, 412, 412, 0, 413, 414, 415, 416, 417, 66, 0, 0, 418]), (4, [419, 420, 136, 137, 0, 0, 421, 422, 139, 140, 423, 424, 0, 425, 426, 427]), (4, [428, 429, 136, 137, 0, 0, 430, 431, 139, 140, 432, 433, 0, 141, 434, 197]), (0, [0, 0, 435, 436, 437, 437, 68, 0, 438, 439, 70, 73, 75, 437, 437, 76]), (4, [135, 440, 136, 137, 0, 0, 69, 441, 139, 140, 442, 443, 0, 141, 142, 444]), (14, [0, 445, 150, 151, 152, 152, 0, 290, 154, 155, 446, 447, 448, 152, 0, 449]), (4, [135, 450, 136, 137, 0, 0, 451, 452, 139, 140, 71, 72, 0, 141, 142, 453]), (9, [160, 0, 0, 161, 454, 160, 160, 160, 160, 0, 454, 163, 160, 160, 160, 160]), (1, [455, 0, 0, 456, 457, 455, 229, 458, 459, 230, 0, 460, 229, 455, 455, 229]), (4, [135, 461, 136, 137, 0, 0, 462, 463, 139, 140, 464, 74, 0, 141, 142, 465]), (9, [164, 0, 0, 165, 466, 164, 164, 164, 164, 0, 454, 466, 164, 164, 164, 164]), (4, [135, 440, 136, 137, 0, 0, 467, 441, 139, 140, 442, 443, 0, 141, 142, 444]), (4, [135, 440, 136, 137, 0, 0, 77, 441, 139, 140, 442, 443, 0, 141, 142, 78]), (14, [0, 445, 150, 151, 152, 152, 0, 290, 154, 155, 446, 447, 468, 152, 0, 159]), (6, [0, 469, 470, 471, 79, 472, 0, 469, 469, 469, 469, 469, 473, 472, 472, 0]), (14, [0, 445, 150, 151, 152, 152, 0, 290, 154, 155, 446, 447, 474, 152, 0, 80]), (9, [181, 0, 0, 182, 81, 183, 181, 181, 181, 0, 184, 185, 181, 183, 183, 82]), (2, [186, 148, 0, 0, 0, 187, 148, 186, 186, 186, 148, 148, 148, 187, 187, 148]), (15, [0, 0, 198, 199, 200, 201, 225, 226, 227, 228, 475, 476, 225, 201, 201, 0]), (4, [135, 84, 136, 137, 0, 0, 86, 138, 139, 140, 90, 91, 0, 141, 142, 92]), (7, [477, 0, 478, 360, 479, 477, 477, 0, 0, 85, 480, 481, 477, 477, 477, 477]), (8, [482, 483, 0, 484, 483, 482, 482, 482, 0, 0, 485, 486, 482, 482, 482, 482]), (14, [0, 149, 150, 151, 152, 152, 0, 87, 88, 487, 156, 157, 158, 152, 0, 159]), (0, [0, 0, 488, 489, 490, 490, 290, 0, 491, 492, 451, 462, 290, 490, 490, 290]), (7, [479, 0, 493, 494, 479, 479, 297, 0, 0, 89, 495, 496, 297, 479, 479, 297]), (8, [497, 498, 0, 499, 500, 501, 498, 502, 0, 0, 498, 498, 498, 501, 501, 498]), (9, [160, 0, 0, 161, 503, 160, 160, 160, 160, 0, 503, 163, 160, 160, 160, 160]), (9, [164, 0, 0, 165, 504, 164, 164, 164, 164, 0, 503, 504, 164, 164, 164, 164]), (7, [479, 0, 493, 494, 479, 479, 505, 0, 0, 93, 506, 507, 505, 479, 479, 94]), (8, [330, 498, 0, 329, 508, 330, 498, 330, 0, 0, 498, 498, 498, 330, 330, 498]), (6, [0, 509, 510, 511, 95, 512, 0, 100, 509, 509, 509, 509, 176, 512, 512, 0]), (9, [183, 0, 0, 182, 96, 183, 183, 183, 183, 0, 513, 514, 183, 183, 183, 97])]
private def br_3 : List (Nat × List Nat) := [(2, [187, 148, 0, 0, 0, 187, 148, 187, 187, 187, 148, 148, 148, 187, 187, 148]), (14, [0, 283, 150, 151, 152, 152, 0, 98, 297, 515, 287, 516, 517, 152, 0, 99]), (0, [0, 0, 488, 489, 490, 490, 290, 0, 291, 292, 518, 519, 290, 490, 490, 290]), (15, [0, 0, 198, 199, 200, 201, 225, 226, 227, 228, 520, 521, 225, 201, 201, 0]), (0, [0, 0, 435, 436, 437, 437, 444, 0, 522, 523, 453, 465, 444, 437, 437, 469]), (4, [135, 102, 136, 137, 0, 0, 104, 138, 139, 140, 105, 106, 0, 141, 142, 107]), (9, [143, 0, 0, 144, 103, 143, 143, 143, 143, 0, 145, 146, 143, 143, 143, 143]), (2, [147, 148, 0, 0, 0, 147, 147, 147, 147, 147, 148, 148, 147, 147, 147, 147]), (5, [524, 525, 526, 527, 528, 0, 0, 529, 530, 531, 532, 533, 402, 0, 534, 535]), (9, [160, 0, 0, 161, 536, 160, 160, 160, 160, 0, 536, 163, 160, 160, 160, 160]), (9, [164, 0, 0, 165, 537, 164, 164, 164, 164, 0, 536, 537, 164, 164, 164, 164]), (5, [524, 538, 526, 527, 528, 0, 0, 529, 530, 531, 539, 540, 408, 0, 534, 108]), (6, [0, 541, 542, 169, 109, 170, 0, 543, 544, 545, 546, 547, 176, 548, 549, 0]), (9, [550, 0, 0, 182, 110, 183, 550, 550, 550, 0, 551, 552, 550, 553, 554, 111]), (2, [555, 148, 0, 0, 0, 187, 148, 555, 555, 555, 148, 148, 148, 556, 557, 148]), (14, [0, 283, 284, 285, 558, 558, 0, 112, 113, 559, 287, 560, 180, 558, 0, 561]), (0, [0, 0, 562, 349, 563, 444, 290, 0, 291, 292, 564, 565, 290, 566, 567, 290]), (7, [297, 0, 568, 367, 569, 505, 297, 0, 0, 298, 570, 571, 297, 572, 573, 297]), (4, [135, 115, 136, 137, 0, 0, 117, 138, 139, 140, 118, 119, 0, 141, 142, 120]), (9, [143, 0, 0, 144, 116, 143, 143, 143, 143, 0, 145, 146, 143, 143, 143, 143]), (2, [147, 148, 0, 0, 0, 147, 147, 147, 147, 147, 148, 148, 147, 147, 147, 147]), (13, [574, 575, 576, 577, 578, 578, 0, 579, 580, 581, 582, 583, 430, 0, 0, 584]), (9, [160, 0, 0, 161, 585, 160, 160, 160, 160, 0, 585, 163, 160, 160, 160, 160]), (9, [164, 0, 0, 165, 586, 164, 164, 164, 164, 0, 585, 586, 164, 164, 164, 164]), (6, [0, 167, 587, 169, 121, 170, 0, 588, 589, 590, 174, 175, 176, 170, 170, 0]), (13, [574, 591, 576, 577, 578, 578, 0, 579, 580, 581, 592, 593, 197, 0, 0, 122]), (5, [594, 538, 595, 596, 597, 0, 0, 598, 599, 600, 539, 540, 408, 0, 123, 128]), (9, [601, 0, 0, 182, 124, 183, 601, 601, 601, 0, 602, 603, 601, 183, 604, 125]), (2, [605, 148, 0, 0, 0, 187, 148, 605, 605, 605, 148, 148, 148, 606, 607, 148]), (14, [0, 283, 284, 285, 608, 608, 0, 126, 127, 559, 287, 560, 180, 558, 0, 609]), (0, [0, 0, 562, 349, 563, 444, 290, 0, 291, 292, 610, 611, 290, 612, 613, 290]), (7, [297, 0, 568, 367, 569, 505, 297, 0, 0, 298, 614, 615, 297, 616, 617, 297])]
private def br_4 : List (Nat × List Nat) := [(9, [601, 0, 0, 182, 129, 183, 601, 601, 601, 0, 602, 603, 601, 553, 604, 130]), (2, [605, 148, 0, 0, 0, 187, 148, 605, 605, 605, 148, 148, 148, 556, 607, 148]), (14, [0, 283, 284, 285, 558, 558, 0, 131, 132, 559, 287, 560, 180, 558, 0, 609]), (0, [0, 0, 562, 349, 563, 444, 290, 0, 291, 292, 610, 611, 290, 566, 613, 290]), (7, [297, 0, 568, 367, 569, 505, 297, 0, 0, 298, 614, 615, 297, 572, 617, 297])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(25013, 40002), (25013, 40514), (405, 64618), (20, 65515), (24, 65507), (404, 64619), (276, 64747), (532, 64747), (24981, 40042), (16789, 48234), (22, 62433), (22, 62441), (22, 65513), (22, 64489), (3098, 62437), (25521, 40006), (469, 31786), (24628, 40899), (24632, 40899), (24624, 40899), (25012, 40003), (24884, 40131), (25140, 40131), (87, 31784), (87, 30760), (87, 28704), (469, 64554), (1044, 62433), (1044, 62441), (3985, 61550), (1044, 64489), (2068, 62433)]
private def lf_1 : List (Nat × Nat) := [(2068, 62441), (2961, 62574), (33173, 31850), (35859, 28780), (32791, 28776), (32791, 28768), (35859, 29676), (35859, 29548), (35859, 29292), (32791, 31848), (32791, 30824), (24631, 4160), (33173, 31786), (32791, 31784), (32791, 30760), (32791, 28704), (57398, 5057), (32790, 29673), (32790, 29665), (57398, 8129), (57398, 7105), (60474, 5061), (35866, 29669), (8246, 37825), (8244, 40899), (8248, 40899), (8240, 40899), (8628, 40003), (8500, 40131), (8756, 40131), (9268, 37825), (10292, 37825)]
private def lf_2 : List (Nat × Nat) := [(32791, 12320), (57396, 8131), (57400, 8131), (32784, 32751), (57392, 8131), (8247, 36928), (8247, 37824), (8247, 37696), (8247, 37440), (8247, 53312), (58420, 5059), (33812, 29675), (32786, 29677), (33812, 29667), (8629, 36930), (8629, 37442), (58420, 7107), (57362, 5101), (8629, 53314), (59444, 6083), (8629, 37954), (34836, 30699), (33810, 29677), (34836, 30691), (8629, 38466), (58386, 5101), (8629, 54338), (41008, 8131), (24631, 36928), (24631, 37824), (24631, 37696), (24631, 37440)]
private def lf_3 : List (Nat × Nat) := [(25013, 36930), (25013, 37442), (40978, 5101), (42036, 21443), (25013, 37954), (25013, 38466), (42002, 5101), (43060, 22467), (3090, 62445), (35922, 29613), (3088, 62447), (2064, 63471), (35858, 29677), (24, 65511), (25013, 40010), (25013, 40522), (27698, 37837), (24628, 40907), (24624, 40911), (25012, 40011), (24884, 40139), (25140, 40139), (27696, 37839), (26672, 38863), (60466, 5069), (23, 28712), (22, 28712), (87, 28712), (150, 28712), (1044, 28712), (2068, 28712), (24600, 40931)]
private def lf_4 : List (Nat × Nat) := [(16408, 49123), (32791, 28712), (23, 28704), (22, 28704), (150, 28704), (1044, 28704), (2068, 28704), (25521, 40014), (28593, 36942), (27569, 37966), (32854, 29609), (35954, 5005), (1009, 7182), (3187, 4108), (3187, 5004), (3187, 4876), (3187, 4620), (1009, 7180), (1009, 6156), (35954, 29581), (35954, 21389), (1009, 39950), (24630, 37825), (24628, 37825), (24632, 37825), (28210, 37325), (25652, 37825), (27826, 36941), (24625, 40014), (24758, 36929), (24758, 37697), (24758, 37441)]
private def lf_5 : List (Nat × Nat) := [(27697, 36942), (26673, 37966), (24753, 40014), (28466, 37069), (24884, 37057), (24884, 37569), (27825, 36942), (26801, 37966), (32854, 29601), (33777, 7182), (33777, 7180), (33777, 6156), (118, 37761), (116, 37761), (120, 37761), (80, 65455), (112, 40847), (27699, 5068), (27699, 4940), (3698, 37261), (1140, 37761), (2160, 38799), (8304, 40847), (16496, 40847), (58289, 7246), (27699, 4172), (27699, 4684), (58289, 7244), (58289, 6220), (112, 7182), (112, 4108), (112, 7180)]
private def lf_6 : List (Nat × Nat) := [(112, 6156), (112, 65423), (112, 57231), (25009, 40014), (32790, 29161), (32790, 29153), (28081, 36942), (27057, 37966), (27954, 37069), (25140, 37313), (24629, 40906), (24625, 40910), (24885, 40138), (25141, 40138), (27697, 37838), (26673, 38862), (25, 65506), (22, 61545), (89, 32674), (150, 61545), (1044, 61545), (2068, 61545), (24601, 40034), (16409, 48226), (32793, 32674), (24629, 40778), (27826, 37709), (24625, 40782), (27697, 37710), (26673, 38734), (24753, 40782), (24757, 40778)]
private def lf_7 : List (Nat × Nat) := [(27825, 37710), (26801, 38734), (153, 65378), (22, 61673), (217, 32546), (152, 65379), (1044, 61673), (2068, 61673), (24729, 40034), (16537, 48226), (32921, 32546), (25265, 40270), (28337, 37198), (27313, 38222), (23, 29480), (87, 29480), (150, 29480), (276, 65259), (32791, 29480), (23, 29472), (87, 29472), (150, 29472), (32791, 29472), (437, 64586), (3122, 62413), (52, 65483), (48, 65487), (436, 64587), (308, 64715), (564, 64715), (3120, 62415), (2096, 63439)]
private def lf_8 : List (Nat × Nat) := [(16821, 48202), (35890, 29645), (23, 4136), (22, 4136), (87, 4136), (150, 4136), (1044, 4136), (2068, 4136), (8279, 4136), (16407, 4136), (32791, 4136), (23, 4128), (22, 4128), (87, 4128), (150, 4128), (1044, 4128), (2068, 4128), (8279, 4128), (16407, 4128), (32791, 4128), (8629, 56394), (11314, 54221), (8244, 57291), (8240, 57295), (8628, 56395), (8500, 56523), (8756, 56523), (11312, 54223), (10288, 55247), (44082, 21453), (23, 12328), (22, 12328)]
private def lf_9 : List (Nat × Nat) := [(87, 12328), (150, 12328), (1044, 12328), (2068, 12328), (8216, 40931), (16407, 12328), (32791, 12328), (23, 12320), (22, 12320), (87, 12320), (150, 12320), (1044, 12320), (2068, 12320), (16407, 12320), (24629, 40898), (24633, 40898), (24625, 40898), (24885, 40130), (25141, 40130), (22, 61537), (150, 61537), (1044, 61537), (2068, 61537), (32790, 28769), (24630, 36929), (25652, 36929), (26676, 36929), (81, 28704), (57398, 4161), (22, 64617), (32854, 31785), (150, 64617)]
private def lf_10 : List (Nat × Nat) := [(32790, 31849), (3984, 61551), (2068, 62435), (2068, 62443), (2194, 62573), (25653, 37826), (25653, 37698), (25653, 39874), (22, 63593), (32854, 30761), (150, 63593), (1044, 63593), (32790, 30825), (2960, 62575), (32854, 28705), (32849, 28704), (57393, 8130), (32785, 28780), (32785, 28776), (32785, 28768), (57393, 4160), (32785, 28704), (24631, 40896), (24631, 39872), (22, 61665), (3858, 61677), (24753, 40770), (22, 64745), (22, 63721), (22, 61921), (3346, 62189), (22, 61929)]
private def lf_11 : List (Nat × Nat) := [(22, 65001), (22, 63977), (469, 32298), (24629, 40770), (24633, 40770), (24625, 40770), (341, 31914), (597, 31914), (24757, 40770), (24761, 40770), (32854, 31913), (32854, 30889), (32854, 29089), (25269, 40258), (87, 28968), (36178, 29357), (87, 28960), (87, 29088), (3856, 61679), (2832, 62703), (32790, 28897), (32790, 31977), (32790, 30953), (36114, 29421), (57521, 8002), (32913, 28780), (32913, 28776), (32913, 28768), (32790, 32745), (32790, 31721), (25140, 37057), (26676, 37825)]
private def lf_12 : List (Nat × Nat) := [(32913, 28704), (24758, 40769), (24758, 39745), (24631, 40768), (24631, 39744), (33045, 31978), (33301, 31978), (437, 64578), (469, 7210), (52, 65475), (56, 65475), (48, 65475), (436, 64579), (308, 64707), (564, 64707), (87, 7208), (87, 6184), (16821, 48194), (469, 39978), (28561, 36974), (27537, 37998), (33173, 7210), (32791, 7208), (32791, 6184), (33205, 31810), (60435, 4204), (60435, 5100), (60435, 4972), (33205, 32322), (32823, 31808), (32823, 30784), (32823, 28736)]
private def lf_13 : List (Nat × Nat) := [(32823, 20544), (32822, 5057), (32822, 32705), (32822, 31681), (32822, 29633), (32822, 21441), (35898, 5061), (35898, 29637), (35898, 21445), (24624, 37825), (33173, 32298), (26672, 37825), (60434, 5101), (32789, 32682), (32785, 32686), (32822, 31809), (32822, 30785), (32822, 28737), (32822, 20545), (32917, 32554), (32913, 32558), (32822, 31937), (32822, 30913), (32822, 28865), (32822, 20673), (8629, 56386), (469, 15402), (8244, 57283), (8248, 57283), (8240, 57283), (8628, 56387), (8500, 56515)]
private def lf_14 : List (Nat × Nat) := [(8756, 56515), (87, 15400), (87, 14376), (469, 48170), (20369, 45166), (19345, 46190), (52243, 12396), (52243, 13292), (52243, 13164), (52243, 12908), (33173, 15402), (32791, 15400), (32791, 14376), (437, 56386), (52, 57283), (56, 57283), (48, 57283), (436, 56387), (308, 56515), (564, 56515), (41014, 5057), (41014, 24513), (41014, 23489), (41014, 21441), (44090, 5061), (17329, 48198), (44090, 21445), (16432, 37825), (52242, 13293), (41014, 23617), (41014, 22593), (16566, 45121)]
private def lf_15 : List (Nat × Nat) := [(41014, 20545), (41014, 23745), (41014, 22721), (16692, 45249), (41014, 20673)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 133 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 133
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

private def g_s1 : Graph := extend g_0 11 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 4 (extend g_s1 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 5 (extend g_s1 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 6 (extend g_s1 4 11) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 4 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 8 (extend g_s2 6 4) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 33173) (b := 31850) sub' (by decide)
  · exact good_sound (a := 35859) (b := 28780) sub' (by decide)
  · exact good_sound (a := 32791) (b := 28776) sub' (by decide)
  · exact sound deg 6 8 _ sub' cert_4
  · exact good_sound (a := 32791) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 35859) (b := 29676) sub' (by decide)
  · exact good_sound (a := 35859) (b := 29548) sub' (by decide)
  · exact good_sound (a := 35859) (b := 29292) sub' (by decide)
  · exact good_sound (a := 32791) (b := 31848) sub' (by decide)
  · exact good_sound (a := 32791) (b := 30824) sub' (by decide)
  · exact good_sound (a := 24631) (b := 4160) sub' (by decide)
  · exact good_sound (a := 32791) (b := 28768) sub' (by decide)
  · exact good_sound (a := 32791) (b := 28768) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 405) (b := 64618) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 20) (b := 65515) sub' (by decide)
  · exact good_sound (a := 24) (b := 65507) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 4 _ sub' cert_1
  · exact good_sound (a := 404) (b := 64619) sub' (by decide)
  · exact good_sound (a := 276) (b := 64747) sub' (by decide)
  · exact good_sound (a := 532) (b := 64747) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_2
  · exact sound deg 2 6 _ sub' cert_3
  · exact absurd (by decide) hn
  · exact good_sound (a := 24981) (b := 40042) sub' (by decide)
  · exact good_sound (a := 16789) (b := 48234) sub' (by decide)
  · exact node_2 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 18 (extend g_0 11 4) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 11 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 21 (extend g_s3 3 0) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 3 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 25 (extend g_s4 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 26 (extend g_s4 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 31 (extend g_s4 9 12) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 9 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 33 (extend g_s5 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 38 (extend g_s5 4 15) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 405) (b := 64618) sub' (by decide)
  · exact good_sound (a := 22) (b := 62433) sub' (by decide)
  · exact good_sound (a := 20) (b := 65515) sub' (by decide)
  · exact good_sound (a := 24) (b := 65507) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 33 _ sub' cert_10
  · exact good_sound (a := 404) (b := 64619) sub' (by decide)
  · exact good_sound (a := 276) (b := 64747) sub' (by decide)
  · exact good_sound (a := 532) (b := 64747) sub' (by decide)
  · exact good_sound (a := 1044) (b := 62433) sub' (by decide)
  · exact good_sound (a := 2068) (b := 62433) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 24981) (b := 40042) sub' (by decide)
  · exact good_sound (a := 16789) (b := 48234) sub' (by decide)
  · exact sound deg 6 38 _ sub' cert_11

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 25521) (b := 40014) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 25 _ sub' cert_7
  · exact good_sound (a := 25521) (b := 40014) sub' (by decide)
  · exact good_sound (a := 25521) (b := 40014) sub' (by decide)
  · exact sound deg 5 26 _ sub' cert_8
  · exact good_sound (a := 25521) (b := 40014) sub' (by decide)
  · exact good_sound (a := 25521) (b := 40014) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28593) (b := 36942) sub' (by decide)
  · exact good_sound (a := 27569) (b := 37966) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_9
  · exact good_sound (a := 25521) (b := 40014) sub' (by decide)
  · exact good_sound (a := 25521) (b := 40014) sub' (by decide)
  · exact node_5 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 47 (extend g_s3 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 52 (extend g_s3 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 61 (extend g_s3 3 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 64 (extend g_s3 3 14) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 21 _ sub' cert_6
  · exact good_sound (a := 25013) (b := 40010) sub' (by decide)
  · exact node_4 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 25013) (b := 40010) sub' (by decide)
  · exact sound deg 4 47 _ sub' cert_12
  · exact sound deg 5 52 _ sub' cert_13
  · exact good_sound (a := 25013) (b := 40522) sub' (by decide)
  · exact good_sound (a := 25013) (b := 40010) sub' (by decide)
  · exact good_sound (a := 25013) (b := 40010) sub' (by decide)
  · exact good_sound (a := 25013) (b := 40010) sub' (by decide)
  · exact sound deg 3 61 _ sub' cert_14
  · exact sound deg 3 64 _ sub' cert_15
  · exact good_sound (a := 25013) (b := 40010) sub' (by decide)

private def g_s6 : Graph := extend g_0 11 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 3 68 (extend g_s6 0 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 70 (extend g_s6 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 73 (extend g_s6 0 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 75 (extend g_s6 0 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 76 (extend g_s6 0 15) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 24629) (b := 40898) sub' (by decide)
  · exact good_sound (a := 24633) (b := 40898) sub' (by decide)
  · exact good_sound (a := 24625) (b := 40898) sub' (by decide)
  · exact good_sound (a := 24625) (b := 40898) sub' (by decide)
  · exact sound deg 3 68 _ sub' cert_16
  · exact absurd (by decide) hn
  · exact good_sound (a := 24885) (b := 40130) sub' (by decide)
  · exact good_sound (a := 25141) (b := 40130) sub' (by decide)
  · exact sound deg 3 70 _ sub' cert_17
  · exact sound deg 3 73 _ sub' cert_18
  · exact sound deg 2 75 _ sub' cert_19
  · exact good_sound (a := 24625) (b := 40898) sub' (by decide)
  · exact good_sound (a := 24625) (b := 40898) sub' (by decide)
  · exact sound deg 6 76 _ sub' cert_20

private def g_s7 : Graph := extend g_0 11 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 84 (extend g_s7 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 4 86 (extend g_s7 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 90 (extend g_s7 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 91 (extend g_s7 4 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 6 92 (extend g_s7 4 15) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 405) (b := 64618) sub' (by decide)
  · exact sound deg 3 84 _ sub' cert_21
  · exact good_sound (a := 20) (b := 65515) sub' (by decide)
  · exact good_sound (a := 24) (b := 65507) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 86 _ sub' cert_22
  · exact good_sound (a := 404) (b := 64619) sub' (by decide)
  · exact good_sound (a := 276) (b := 64747) sub' (by decide)
  · exact good_sound (a := 532) (b := 64747) sub' (by decide)
  · exact sound deg 2 90 _ sub' cert_23
  · exact sound deg 2 91 _ sub' cert_24
  · exact absurd (by decide) hn
  · exact good_sound (a := 24981) (b := 40042) sub' (by decide)
  · exact good_sound (a := 16789) (b := 48234) sub' (by decide)
  · exact sound deg 6 92 _ sub' cert_25

private def g_s8 : Graph := extend g_0 11 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 102 (extend g_s8 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 104 (extend g_s8 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 105 (extend g_s8 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 106 (extend g_s8 4 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 6 107 (extend g_s8 4 15) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 405) (b := 64618) sub' (by decide)
  · exact sound deg 3 102 _ sub' cert_26
  · exact good_sound (a := 20) (b := 65515) sub' (by decide)
  · exact good_sound (a := 24) (b := 65507) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 104 _ sub' cert_27
  · exact good_sound (a := 404) (b := 64619) sub' (by decide)
  · exact good_sound (a := 276) (b := 64747) sub' (by decide)
  · exact good_sound (a := 532) (b := 64747) sub' (by decide)
  · exact sound deg 2 105 _ sub' cert_28
  · exact sound deg 2 106 _ sub' cert_29
  · exact absurd (by decide) hn
  · exact good_sound (a := 24981) (b := 40042) sub' (by decide)
  · exact good_sound (a := 16789) (b := 48234) sub' (by decide)
  · exact sound deg 6 107 _ sub' cert_30

private def g_s9 : Graph := extend g_0 11 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 115 (extend g_s9 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 117 (extend g_s9 4 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 118 (extend g_s9 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 119 (extend g_s9 4 11) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 4 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 6 121 (extend g_s10 6 4) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 33173) (b := 31850) sub' (by decide)
  · exact good_sound (a := 52243) (b := 12396) sub' (by decide)
  · exact good_sound (a := 32791) (b := 28776) sub' (by decide)
  · exact sound deg 6 121 _ sub' cert_35
  · exact good_sound (a := 32791) (b := 28768) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 52243) (b := 13292) sub' (by decide)
  · exact good_sound (a := 52243) (b := 13164) sub' (by decide)
  · exact good_sound (a := 52243) (b := 12908) sub' (by decide)
  · exact good_sound (a := 32791) (b := 31848) sub' (by decide)
  · exact good_sound (a := 32791) (b := 30824) sub' (by decide)
  · exact good_sound (a := 24631) (b := 4160) sub' (by decide)
  · exact good_sound (a := 32791) (b := 28768) sub' (by decide)
  · exact good_sound (a := 32791) (b := 28768) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 405) (b := 64618) sub' (by decide)
  · exact sound deg 3 115 _ sub' cert_31
  · exact good_sound (a := 20) (b := 65515) sub' (by decide)
  · exact good_sound (a := 24) (b := 65507) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 117 _ sub' cert_32
  · exact good_sound (a := 404) (b := 64619) sub' (by decide)
  · exact good_sound (a := 276) (b := 64747) sub' (by decide)
  · exact good_sound (a := 532) (b := 64747) sub' (by decide)
  · exact sound deg 2 118 _ sub' cert_33
  · exact sound deg 2 119 _ sub' cert_34
  · exact absurd (by decide) hn
  · exact good_sound (a := 24981) (b := 40042) sub' (by decide)
  · exact good_sound (a := 16789) (b := 48234) sub' (by decide)
  · exact node_10 deg sub'

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 25013) (b := 40002) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 18 _ sub' cert_5
  · exact node_3 deg sub'
  · exact good_sound (a := 25013) (b := 40002) sub' (by decide)
  · exact node_6 deg sub'
  · exact node_7 deg sub'
  · exact good_sound (a := 25013) (b := 40514) sub' (by decide)
  · exact good_sound (a := 25013) (b := 40002) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 25013) (b := 40002) sub' (by decide)
  · exact node_8 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 25013) (b := 40002) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30469

theorem PEqualNP.Outside.L_lib_30469 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 5], [5, 12], [6, 13], [0, 15], [1, 8], [2, 9], [1, 2], [2, 11], [2, 3], [5, 6], [6, 14], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 4 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30469.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
