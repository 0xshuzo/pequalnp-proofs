import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30064

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 5], [2, 3], [3, 4], [4, 11], [6, 12], [1, 8], [7, 14], [0, 10], [2, 9], [1, 2], [0, 1], [4, 6], [6, 13], [6, 7], [0, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 10 ∧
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
  a.testBit 5 && b.testBit 10 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 10 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(13, [139, 1, 140, 33, 140, 140, 0, 0, 140, 141, 49, 123, 140, 0, 142]), (10, [0, 0, 143, 144, 145, 2, 146, 147, 148, 149, 0, 150, 151, 152, 153]), (9, [154, 0, 0, 155, 3, 156, 157, 158, 156, 0, 4, 159, 31, 32, 160]), (2, [161, 162, 0, 0, 0, 163, 164, 165, 163, 166, 162, 167, 168, 169, 170]), (0, [0, 0, 5, 171, 10, 0, 172, 173, 174, 175, 176, 177, 18, 29, 178]), (11, [6, 179, 7, 179, 0, 179, 0, 180, 181, 182, 183, 0, 184, 185, 9]), (14, [0, 186, 187, 186, 187, 186, 186, 0, 188, 189, 190, 186, 191, 192, 0]), (1, [193, 0, 0, 0, 194, 195, 196, 197, 198, 199, 193, 8, 200, 201, 202]), (3, [203, 204, 203, 0, 0, 204, 205, 206, 207, 208, 203, 0, 209, 210, 211]), (6, [212, 213, 214, 213, 214, 213, 0, 0, 215, 216, 217, 213, 218, 219, 0]), (2, [161, 220, 0, 0, 0, 220, 164, 165, 221, 222, 11, 167, 223, 224, 170]), (8, [225, 12, 0, 226, 227, 228, 229, 230, 0, 0, 15, 231, 232, 233, 234]), (11, [13, 235, 235, 235, 0, 235, 0, 180, 236, 237, 183, 0, 238, 239, 14]), (14, [0, 240, 240, 240, 187, 240, 240, 0, 241, 242, 190, 240, 191, 192, 0]), (6, [212, 243, 243, 243, 214, 243, 0, 0, 244, 245, 217, 243, 218, 219, 0]), (11, [16, 235, 235, 235, 0, 235, 0, 180, 236, 237, 183, 0, 238, 239, 17]), (14, [0, 240, 240, 240, 187, 240, 240, 0, 241, 242, 190, 240, 191, 192, 0]), (6, [212, 243, 243, 243, 214, 243, 0, 0, 244, 245, 217, 243, 218, 219, 0]), (2, [161, 246, 0, 0, 0, 246, 164, 165, 247, 248, 19, 167, 28, 249, 170]), (4, [250, 251, 251, 252, 0, 251, 0, 20, 253, 254, 21, 255, 0, 256, 257]), (14, [0, 258, 258, 258, 258, 258, 258, 0, 259, 260, 261, 262, 263, 264, 0]), (8, [225, 22, 0, 226, 227, 228, 229, 230, 0, 0, 25, 231, 265, 266, 234]), (11, [23, 267, 267, 267, 0, 267, 0, 180, 268, 269, 183, 0, 270, 271, 24]), (14, [0, 258, 258, 258, 258, 258, 258, 0, 259, 260, 190, 262, 191, 192, 0]), (6, [212, 272, 272, 272, 272, 272, 0, 0, 273, 274, 217, 275, 218, 219, 0]), (11, [26, 267, 267, 267, 0, 267, 0, 180, 268, 269, 183, 0, 270, 271, 27]), (14, [0, 258, 258, 258, 258, 258, 258, 0, 259, 260, 190, 262, 191, 192, 0]), (6, [212, 272, 272, 272, 272, 272, 0, 0, 273, 274, 217, 275, 218, 219, 0]), (4, [250, 251, 251, 252, 0, 251, 0, 276, 253, 254, 277, 255, 0, 256, 257]), (14, [0, 278, 278, 278, 278, 278, 278, 0, 279, 280, 190, 281, 282, 30, 0]), (11, [192, 283, 283, 283, 0, 283, 0, 180, 284, 285, 183, 0, 270, 286, 287]), (4, [250, 288, 289, 288, 0, 289, 0, 290, 289, 291, 288, 288, 0, 292, 257])]
private def br_1 : List (Nat × List Nat) := [(12, [293, 294, 295, 294, 295, 295, 0, 296, 295, 297, 294, 294, 0, 0, 298]), (1, [299, 0, 0, 0, 300, 34, 301, 302, 35, 303, 304, 305, 306, 307, 308]), (0, [0, 0, 195, 309, 309, 0, 310, 311, 312, 313, 314, 309, 309, 309, 315]), (10, [0, 0, 143, 316, 145, 36, 146, 147, 148, 149, 0, 150, 151, 152, 153]), (0, [0, 0, 198, 317, 317, 0, 172, 173, 37, 43, 176, 177, 317, 317, 178]), (5, [318, 0, 319, 320, 321, 0, 322, 323, 0, 38, 39, 324, 325, 326, 327]), (8, [328, 329, 0, 330, 331, 228, 332, 333, 0, 0, 328, 334, 335, 336, 337]), (2, [338, 40, 0, 0, 0, 163, 339, 340, 338, 338, 338, 341, 41, 42, 342]), (9, [343, 0, 0, 344, 344, 156, 345, 346, 343, 0, 343, 344, 344, 344, 347]), (4, [250, 348, 289, 348, 0, 348, 0, 276, 289, 349, 277, 350, 0, 351, 257]), (12, [293, 352, 295, 352, 352, 352, 0, 353, 295, 354, 355, 356, 0, 0, 298]), (5, [318, 0, 319, 320, 321, 0, 322, 323, 0, 44, 45, 324, 325, 326, 327]), (8, [225, 357, 0, 330, 331, 358, 229, 230, 0, 0, 329, 359, 335, 336, 234]), (2, [360, 46, 0, 0, 0, 361, 362, 363, 338, 360, 360, 364, 47, 48, 365]), (9, [366, 0, 0, 367, 367, 156, 368, 369, 343, 0, 366, 367, 367, 367, 370]), (4, [250, 371, 372, 371, 0, 371, 0, 276, 372, 291, 277, 373, 0, 374, 257]), (12, [293, 375, 376, 375, 375, 375, 0, 353, 376, 297, 355, 377, 0, 0, 298]), (9, [154, 0, 0, 155, 50, 156, 157, 158, 156, 0, 51, 159, 121, 122, 160]), (2, [161, 162, 0, 0, 0, 163, 164, 165, 163, 166, 162, 167, 168, 169, 170]), (7, [0, 52, 378, 54, 378, 378, 57, 0, 378, 379, 0, 65, 378, 378, 69]), (0, [0, 0, 380, 381, 382, 0, 383, 53, 384, 385, 386, 387, 388, 389, 390]), (14, [0, 391, 391, 391, 391, 391, 391, 0, 392, 393, 190, 394, 395, 396, 0]), (0, [0, 0, 380, 55, 382, 0, 383, 56, 384, 385, 386, 387, 388, 389, 390]), (1, [397, 0, 0, 0, 398, 309, 399, 302, 317, 400, 397, 401, 402, 403, 404]), (1, [397, 0, 0, 0, 398, 309, 399, 302, 317, 400, 397, 401, 402, 403, 404]), (11, [405, 405, 58, 405, 0, 61, 0, 180, 64, 406, 405, 0, 407, 408, 409]), (0, [0, 0, 380, 59, 235, 0, 410, 410, 411, 412, 413, 60, 267, 283, 410]), (1, [193, 0, 0, 0, 414, 195, 415, 415, 198, 199, 193, 416, 417, 418, 419]), (2, [420, 421, 0, 0, 0, 421, 422, 422, 423, 424, 420, 420, 425, 426, 427]), (0, [0, 0, 179, 62, 235, 0, 410, 410, 411, 412, 413, 63, 267, 283, 410]), (1, [193, 0, 0, 0, 428, 309, 429, 429, 317, 400, 193, 430, 431, 432, 433]), (3, [434, 435, 436, 0, 0, 435, 437, 437, 438, 439, 434, 0, 440, 441, 442])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 0, 380, 443, 236, 0, 444, 444, 384, 385, 386, 445, 388, 389, 390]), (0, [0, 0, 380, 66, 382, 0, 446, 67, 447, 448, 449, 68, 450, 451, 452]), (1, [453, 0, 0, 0, 398, 309, 416, 416, 317, 400, 304, 416, 454, 455, 456]), (3, [457, 435, 436, 0, 0, 435, 458, 459, 438, 439, 460, 0, 461, 462, 463]), (3, [457, 435, 436, 0, 0, 435, 458, 459, 438, 439, 460, 0, 461, 462, 463]), (2, [161, 70, 0, 0, 0, 163, 164, 165, 163, 166, 71, 167, 119, 120, 170]), (0, [0, 0, 464, 465, 220, 0, 466, 467, 343, 366, 468, 421, 246, 469, 467]), (5, [470, 0, 72, 471, 472, 0, 473, 474, 0, 87, 102, 475, 476, 477, 478]), (8, [225, 73, 0, 226, 227, 228, 229, 230, 0, 0, 80, 231, 232, 233, 234]), (11, [479, 480, 74, 480, 0, 76, 0, 481, 482, 483, 480, 0, 484, 485, 79]), (0, [0, 0, 486, 75, 235, 0, 410, 487, 411, 412, 413, 488, 267, 283, 487]), (1, [489, 0, 0, 0, 490, 195, 419, 491, 492, 199, 489, 456, 493, 494, 491]), (0, [0, 0, 179, 77, 235, 0, 410, 487, 411, 412, 413, 78, 267, 283, 487]), (1, [489, 0, 0, 0, 495, 309, 433, 496, 497, 400, 489, 430, 498, 499, 496]), (3, [500, 435, 436, 0, 0, 435, 442, 501, 438, 439, 502, 0, 503, 504, 501]), (6, [505, 506, 507, 506, 507, 507, 0, 0, 214, 508, 506, 506, 509, 510, 0]), (11, [479, 480, 81, 480, 0, 83, 0, 481, 482, 483, 480, 0, 484, 485, 86]), (0, [0, 0, 486, 82, 235, 0, 410, 487, 411, 412, 413, 488, 267, 283, 487]), (1, [489, 0, 0, 0, 490, 195, 419, 491, 198, 199, 489, 456, 493, 494, 491]), (0, [0, 0, 179, 84, 235, 0, 410, 487, 411, 412, 413, 85, 267, 283, 487]), (1, [489, 0, 0, 0, 495, 309, 433, 496, 317, 400, 489, 430, 498, 499, 496]), (3, [500, 435, 436, 0, 0, 435, 442, 501, 438, 439, 502, 0, 503, 504, 501]), (6, [505, 506, 507, 506, 507, 507, 0, 0, 214, 508, 506, 506, 509, 510, 0]), (8, [225, 88, 0, 226, 227, 228, 229, 230, 0, 0, 95, 231, 232, 233, 234]), (11, [511, 183, 89, 183, 0, 91, 0, 180, 512, 513, 183, 0, 270, 286, 94]), (0, [0, 0, 486, 90, 235, 0, 410, 487, 411, 412, 413, 488, 267, 283, 487]), (1, [193, 0, 0, 0, 490, 195, 419, 491, 492, 199, 193, 456, 493, 494, 491]), (0, [0, 0, 179, 92, 235, 0, 410, 487, 411, 412, 413, 93, 267, 283, 487]), (1, [193, 0, 0, 0, 428, 309, 433, 496, 497, 400, 193, 430, 431, 432, 496]), (3, [514, 435, 436, 0, 0, 435, 442, 501, 438, 439, 460, 0, 461, 462, 501]), (6, [212, 217, 214, 217, 214, 214, 0, 0, 214, 515, 217, 217, 218, 219, 0]), (11, [511, 183, 96, 183, 0, 98, 0, 180, 512, 513, 183, 0, 270, 286, 101])]
private def br_3 : List (Nat × List Nat) := [(0, [0, 0, 486, 97, 235, 0, 410, 487, 411, 412, 413, 488, 267, 283, 487]), (1, [193, 0, 0, 0, 490, 195, 419, 491, 198, 199, 193, 456, 493, 494, 491]), (0, [0, 0, 179, 99, 235, 0, 410, 487, 411, 412, 413, 100, 267, 283, 487]), (1, [193, 0, 0, 0, 428, 309, 433, 496, 317, 400, 193, 430, 431, 432, 496]), (3, [514, 435, 436, 0, 0, 435, 442, 501, 438, 439, 460, 0, 461, 462, 501]), (6, [212, 217, 214, 217, 214, 214, 0, 0, 214, 515, 217, 217, 218, 219, 0]), (8, [225, 103, 0, 226, 227, 228, 229, 230, 0, 0, 111, 231, 232, 233, 234]), (11, [511, 183, 104, 183, 0, 106, 0, 180, 109, 513, 183, 0, 270, 286, 110]), (0, [0, 0, 486, 105, 235, 0, 410, 487, 411, 412, 413, 488, 267, 283, 487]), (1, [193, 0, 0, 0, 490, 195, 419, 491, 492, 199, 193, 456, 493, 494, 491]), (0, [0, 0, 179, 107, 235, 0, 410, 487, 411, 412, 413, 108, 267, 283, 487]), (1, [193, 0, 0, 0, 428, 309, 433, 496, 497, 400, 193, 430, 431, 432, 496]), (3, [514, 435, 436, 0, 0, 435, 442, 501, 438, 439, 460, 0, 461, 462, 501]), (0, [0, 0, 486, 516, 236, 0, 444, 517, 518, 519, 520, 521, 522, 523, 517]), (6, [212, 217, 214, 217, 214, 214, 0, 0, 214, 515, 217, 217, 218, 219, 0]), (11, [511, 183, 112, 183, 0, 114, 0, 180, 117, 513, 183, 0, 270, 286, 118]), (0, [0, 0, 486, 113, 235, 0, 410, 487, 411, 412, 413, 488, 267, 283, 487]), (1, [193, 0, 0, 0, 490, 195, 419, 491, 198, 199, 193, 456, 493, 494, 491]), (0, [0, 0, 179, 115, 235, 0, 410, 487, 411, 412, 413, 116, 267, 283, 487]), (1, [193, 0, 0, 0, 428, 309, 433, 496, 317, 400, 193, 430, 431, 432, 496]), (3, [514, 435, 436, 0, 0, 435, 442, 501, 438, 439, 460, 0, 461, 462, 501]), (0, [0, 0, 486, 516, 236, 0, 444, 517, 518, 519, 520, 521, 522, 523, 517]), (6, [212, 217, 214, 217, 214, 214, 0, 0, 214, 515, 217, 217, 218, 219, 0]), (4, [250, 277, 289, 277, 0, 289, 0, 276, 289, 291, 277, 277, 0, 524, 257]), (12, [293, 355, 295, 355, 295, 295, 0, 353, 295, 297, 355, 355, 0, 0, 298]), (4, [250, 288, 289, 288, 0, 289, 0, 290, 289, 291, 288, 288, 0, 292, 257]), (12, [293, 294, 295, 294, 295, 295, 0, 296, 295, 297, 294, 294, 0, 0, 298]), (1, [525, 0, 0, 0, 300, 124, 526, 302, 125, 303, 304, 138, 306, 307, 527]), (0, [0, 0, 195, 309, 528, 0, 310, 311, 312, 313, 314, 528, 528, 528, 315]), (10, [0, 0, 143, 316, 145, 126, 529, 147, 148, 149, 0, 530, 151, 152, 531]), (0, [0, 0, 198, 317, 532, 0, 533, 534, 127, 135, 535, 532, 532, 532, 536]), (3, [537, 538, 128, 0, 0, 538, 539, 459, 129, 540, 460, 0, 541, 542, 543])]
private def br_4 : List (Nat × List Nat) := [(9, [544, 0, 0, 545, 546, 156, 547, 548, 544, 0, 544, 546, 546, 546, 549]), (5, [318, 0, 319, 320, 550, 0, 322, 323, 0, 130, 131, 551, 552, 553, 327]), (8, [554, 329, 0, 555, 331, 228, 556, 557, 0, 0, 554, 558, 335, 336, 559]), (2, [560, 132, 0, 0, 0, 163, 561, 562, 560, 560, 560, 563, 133, 134, 564]), (9, [343, 0, 0, 344, 565, 156, 345, 346, 343, 0, 343, 565, 565, 565, 347]), (4, [250, 566, 289, 566, 0, 566, 0, 276, 289, 567, 277, 350, 0, 568, 257]), (11, [569, 570, 571, 570, 0, 570, 0, 180, 571, 572, 183, 0, 573, 574, 575]), (3, [576, 577, 136, 0, 0, 577, 578, 459, 137, 579, 460, 0, 541, 542, 580]), (9, [581, 0, 0, 545, 582, 156, 583, 584, 544, 0, 581, 582, 582, 582, 585]), (9, [586, 0, 0, 587, 588, 156, 589, 590, 591, 0, 586, 588, 588, 588, 592]), (3, [593, 460, 594, 0, 0, 594, 595, 596, 594, 597, 460, 0, 541, 542, 598])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(12597, 19658), (12596, 19659), (13108, 19659), (28981, 3274), (18539, 13460), (12342, 19656), (18543, 13456), (12350, 17600), (16511, 1152), (18539, 14228), (18539, 13972), (12350, 19648), (16511, 13440), (16511, 9344), (12350, 17536), (801, 31966), (3049, 13334), (800, 31967), (993, 15390), (929, 15390), (3041, 13342), (17185, 15582), (293, 31962), (1009, 1030), (292, 31963), (485, 15386), (421, 15386), (804, 31963), (2533, 13338), (1009, 13318), (1009, 9222), (16677, 15578)]
private def lf_1 : List (Nat × Nat) := [(12342, 19657), (12350, 17601), (12350, 1153), (12350, 1793), (12350, 1537), (12350, 1025), (12350, 19649), (12350, 17537), (2090, 29909), (16757, 3210), (2858, 29909), (2602, 29909), (501, 3082), (14378, 17621), (10282, 21717), (18538, 13461), (16756, 3083), (19306, 13461), (19050, 13461), (12725, 19530), (20852, 3083), (24948, 3083), (2348, 1027), (12338, 19661), (34, 31965), (2348, 17603), (2348, 1155), (802, 31965), (546, 31965), (12322, 19677), (8226, 23773), (2348, 17539)]
private def lf_2 : List (Nat × Nat) := [(14386, 1037), (42, 29909), (14386, 17613), (14386, 1165), (810, 29909), (554, 29909), (12330, 17621), (8234, 21717), (14386, 17549), (373, 19594), (2154, 13461), (372, 19595), (2922, 13461), (2666, 13461), (12725, 3146), (4468, 19595), (8564, 19595), (38, 29905), (294, 29905), (550, 29905), (12326, 17617), (8230, 21713), (289, 31966), (505, 1030), (497, 1030), (288, 31967), (481, 15390), (417, 15390), (2545, 1030), (4577, 1030), (8673, 1030), (16673, 15582)]
private def lf_3 : List (Nat × Nat) := [(2094, 29905), (2350, 29905), (2606, 29905), (14382, 17617), (10286, 21713), (18542, 13457), (18798, 13457), (19054, 13457), (2158, 13457), (2414, 13457), (2670, 13457), (38, 29889), (294, 29889), (550, 29889), (8230, 21697), (309, 19658), (54, 29889), (62, 29889), (318, 29889), (574, 29889), (2110, 29889), (8254, 21697), (16693, 3274), (16510, 13441), (16766, 13441), (17022, 13441), (437, 19530), (18558, 13441), (437, 31818), (437, 27722), (4577, 3102), (8673, 3102)]
private def lf_4 : List (Nat × Nat) := [(2094, 29889), (2350, 29889), (2606, 29889), (501, 15370), (10286, 21697), (126, 13441), (382, 13441), (638, 13441), (2174, 13441), (20837, 3226), (4581, 3098), (16510, 9345), (16766, 9345), (17022, 9345), (18558, 9345), (20606, 9345), (2094, 25793), (2350, 25793), (2606, 25793), (501, 11274), (501, 27658), (5089, 3102), (308, 19659), (21345, 3230), (820, 19659), (5089, 11294), (4405, 19658), (9185, 7198), (4404, 19659), (25441, 7326), (4916, 19659), (20789, 3274)]
private def lf_5 : List (Nat × Nat) := [(12604, 1027), (18797, 13458), (12604, 17603), (16765, 1154), (509, 1538), (509, 1026), (12604, 19651), (16765, 13442), (16765, 9346), (12604, 17539), (34, 31961), (34, 17601), (34, 1153), (34, 32733), (34, 32477), (34, 1025), (34, 17537), (802, 31960), (802, 31961), (33, 32734), (253, 1794), (249, 1794), (241, 1794), (225, 16158), (161, 16158), (2289, 1794), (4321, 1794), (12344, 1795), (16417, 16350), (12350, 1281), (765, 1282), (18793, 13462)]
private def lf_6 : List (Nat × Nat) := [(19053, 13714), (12350, 17857), (12350, 1409), (12350, 19905), (17021, 13698), (17021, 9602), (12350, 17793), (12346, 1797), (12346, 18373), (12346, 1925), (12346, 20421), (12346, 18309), (38, 1793), (38, 32729), (38, 18369), (38, 1921), (38, 18305), (58, 30661), (570, 30149), (2106, 30661), (8250, 22469), (4154, 26565), (24933, 7322), (4666, 26053), (8677, 7194), (6202, 26565), (290, 32477), (288, 32479), (2529, 13342), (12346, 1541), (292, 32475), (12346, 18117)]
private def lf_7 : List (Nat × Nat) := [(12346, 1669), (12346, 20165), (12346, 18053), (38, 1537), (38, 32473), (38, 18113), (38, 1665), (38, 18049), (58, 30405), (308, 20171), (2106, 30405), (8250, 22213), (4154, 26309), (4404, 20171), (6202, 26309), (12724, 19531), (13236, 19531), (2282, 13333), (12470, 19529), (2286, 13329), (12478, 17473), (254, 1793), (254, 1537), (254, 1025), (12478, 19521), (254, 13313), (254, 9217), (254, 17409), (16510, 1153), (16766, 1153), (17022, 1153), (18558, 1153)]
private def lf_8 : List (Nat × Nat) := [(20606, 1153), (24702, 1153), (508, 1027), (2540, 13331), (12732, 17475), (546, 31961), (12732, 19523), (508, 13315), (508, 9219), (508, 17411), (500, 3083), (500, 3595), (500, 15371), (500, 11275), (500, 19467), (2094, 17601), (2094, 1793), (2094, 1537), (2094, 1025), (242, 3085), (226, 15389), (2274, 13337), (4322, 3085), (8418, 3085), (16610, 15389), (250, 3077), (38, 31953), (230, 15377), (294, 31953), (550, 31953), (250, 15365), (250, 11269)]
private def lf_9 : List (Nat × Nat) := [(16614, 15377), (2348, 29907), (226, 15385), (2082, 29913), (2348, 29891), (2348, 25795), (16610, 15385), (500, 1035), (42, 31953), (46, 31953), (238, 15377), (302, 31953), (558, 31953), (500, 13323), (500, 9227), (16622, 15377), (246, 3849), (2350, 17601), (254, 3841), (14526, 17473), (2302, 1793), (2302, 1537), (2302, 1025), (2302, 13313), (2302, 9217), (2302, 17409), (2556, 1027), (509, 13314), (509, 9218), (18658, 13337), (2548, 1035), (14772, 17483)]
private def lf_10 : List (Nat × Nat) := [(16757, 1162), (501, 1034), (501, 13322), (501, 9226), (2548, 17419), (18666, 13333), (38, 31961), (38, 17601), (38, 17537), (38, 1025), (38, 25793), (33, 31966), (249, 1030), (241, 1030), (225, 15390), (161, 15390), (2289, 1030), (4321, 1030), (8417, 1030), (16417, 15582), (16628, 3083), (245, 3082), (16501, 3210), (245, 3850), (245, 3594), (245, 15370), (245, 11274), (16634, 1029), (2094, 17537), (16634, 3077), (2092, 1027), (16626, 3085)]
private def lf_11 : List (Nat × Nat) := [(16546, 15389), (290, 31965), (20706, 3085), (24802, 3085), (2092, 29907), (16546, 15385), (290, 31961), (2092, 29891), (2092, 25795), (16628, 1035), (16558, 15377), (245, 1034), (245, 13322), (245, 9226), (117, 19594), (12469, 3146), (116, 19595), (628, 19595), (4212, 19595), (8308, 19595), (16884, 3083), (757, 3338), (501, 3594), (16884, 1035), (884, 19595), (16630, 3849), (2350, 17537), (16638, 1793), (16638, 1537), (16638, 1025), (16638, 3841), (16638, 13313)]
private def lf_12 : List (Nat × Nat) := [(16638, 9217), (4581, 11290), (14652, 1027), (14652, 17603), (14652, 17539), (34, 31953), (14398, 17600), (802, 31952), (14398, 17536), (802, 31953), (14398, 17601), (14398, 1153), (14398, 1025), (14398, 17537), (14644, 1035), (42, 32725), (14644, 17611), (554, 32213), (16757, 13450), (16757, 9354), (14644, 17547), (46, 1793), (19305, 13462), (46, 32721), (46, 18369), (46, 1921), (46, 18305), (241, 1806), (2289, 1806), (4321, 1806), (8417, 1806), (14398, 1281)]
private def lf_13 : List (Nat × Nat) := [(14390, 1289), (14398, 17857), (14398, 1409), (18785, 13470), (14398, 17793), (14394, 1797), (14394, 18373), (14394, 1925), (18789, 13466), (14394, 18309), (38, 32721), (58, 32709), (570, 32197), (10298, 22469), (10533, 21722), (2090, 30677), (10532, 21723), (2602, 30165), (14378, 18389), (10282, 22485), (26917, 5338), (14644, 1547), (42, 32469), (14644, 18123), (501, 1546), (14644, 18059), (46, 1537), (46, 32465), (46, 18113), (46, 1665), (46, 18049), (302, 1537)]
private def lf_14 : List (Nat × Nat) := [(14390, 1801), (302, 32465), (302, 18113), (302, 1665), (14398, 1793), (302, 18049), (301, 31954), (300, 31955), (493, 15378), (429, 15378), (812, 31955), (16685, 15570)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 139 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 139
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

private def g_s2 : Graph := extend g_s1 10 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 3 (extend g_s2 9 4) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 5 (extend g_s3 0 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 10 (extend g_s3 0 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 18 (extend g_s3 0 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 29 (extend g_s3 0 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 5 _ sub' cert_1
  · exact good_sound (a := 12342) (b := 19657) sub' (by decide)
  · exact sound deg 5 10 _ sub' cert_2
  · exact absurd (by decide) hn
  · exact good_sound (a := 12350) (b := 17601) sub' (by decide)
  · exact good_sound (a := 12350) (b := 1153) sub' (by decide)
  · exact good_sound (a := 12350) (b := 1793) sub' (by decide)
  · exact good_sound (a := 12350) (b := 1537) sub' (by decide)
  · exact good_sound (a := 12350) (b := 1025) sub' (by decide)
  · exact good_sound (a := 12350) (b := 19649) sub' (by decide)
  · exact sound deg 6 18 _ sub' cert_3
  · exact sound deg 3 29 _ sub' cert_4
  · exact good_sound (a := 12350) (b := 17537) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 31 (extend g_s2 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 32 (extend g_s2 9 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 801) (b := 31966) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3049) (b := 13334) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_0
  · exact good_sound (a := 800) (b := 31967) sub' (by decide)
  · exact good_sound (a := 993) (b := 15390) sub' (by decide)
  · exact good_sound (a := 929) (b := 15390) sub' (by decide)
  · exact good_sound (a := 800) (b := 31967) sub' (by decide)
  · exact absurd rfl hne
  · exact node_3 deg sub'
  · exact good_sound (a := 3041) (b := 13342) sub' (by decide)
  · exact sound deg 2 31 _ sub' cert_5
  · exact sound deg 2 32 _ sub' cert_6
  · exact good_sound (a := 17185) (b := 15582) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18539) (b := 13460) sub' (by decide)
  · exact good_sound (a := 12342) (b := 19656) sub' (by decide)
  · exact good_sound (a := 18543) (b := 13456) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 12350) (b := 17600) sub' (by decide)
  · exact good_sound (a := 16511) (b := 1152) sub' (by decide)
  · exact good_sound (a := 18539) (b := 14228) sub' (by decide)
  · exact good_sound (a := 18539) (b := 13972) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12350) (b := 19648) sub' (by decide)
  · exact good_sound (a := 16511) (b := 13440) sub' (by decide)
  · exact good_sound (a := 16511) (b := 9344) sub' (by decide)
  · exact good_sound (a := 12350) (b := 17536) sub' (by decide)

private def g_s4 : Graph := extend g_0 13 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 34 (extend g_s4 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 35 (extend g_s4 1 8) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12604) (b := 1027) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18797) (b := 13458) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_7
  · exact good_sound (a := 12604) (b := 17603) sub' (by decide)
  · exact good_sound (a := 16765) (b := 1154) sub' (by decide)
  · exact sound deg 6 35 _ sub' cert_8
  · exact good_sound (a := 509) (b := 1538) sub' (by decide)
  · exact good_sound (a := 509) (b := 1026) sub' (by decide)
  · exact good_sound (a := 12604) (b := 19651) sub' (by decide)
  · exact good_sound (a := 16765) (b := 13442) sub' (by decide)
  · exact good_sound (a := 16765) (b := 9346) sub' (by decide)
  · exact good_sound (a := 12604) (b := 17539) sub' (by decide)

private def g_s5 : Graph := extend g_0 13 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 50 (extend g_s5 9 4) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 9 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 52 (extend g_s6 7 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 54 (extend g_s6 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 57 (extend g_s6 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 65 (extend g_s6 7 11) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 7 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 70 (extend g_s7 2 1) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s7 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 5 72 (extend g_s8 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 5 87 (extend g_s8 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 5 102 (extend g_s8 5 10) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 33) (b := 31966) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 72 _ sub' cert_15
  · exact good_sound (a := 249) (b := 1030) sub' (by decide)
  · exact good_sound (a := 241) (b := 1030) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 225) (b := 15390) sub' (by decide)
  · exact good_sound (a := 161) (b := 15390) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 87 _ sub' cert_16
  · exact sound deg 5 102 _ sub' cert_17
  · exact good_sound (a := 2289) (b := 1030) sub' (by decide)
  · exact good_sound (a := 4321) (b := 1030) sub' (by decide)
  · exact good_sound (a := 8417) (b := 1030) sub' (by decide)
  · exact good_sound (a := 16417) (b := 15582) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 119 (extend g_s7 2 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 120 (extend g_s7 2 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 293) (b := 31962) sub' (by decide)
  · exact sound deg 2 70 _ sub' cert_14
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 292) (b := 31963) sub' (by decide)
  · exact good_sound (a := 485) (b := 15386) sub' (by decide)
  · exact good_sound (a := 421) (b := 15386) sub' (by decide)
  · exact good_sound (a := 292) (b := 31963) sub' (by decide)
  · exact good_sound (a := 804) (b := 31963) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 2533) (b := 13338) sub' (by decide)
  · exact sound deg 2 119 _ sub' cert_18
  · exact sound deg 2 120 _ sub' cert_19
  · exact good_sound (a := 16677) (b := 15578) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact sound deg 3 52 _ sub' cert_10
  · exact good_sound (a := 12724) (b := 19531) sub' (by decide)
  · exact sound deg 3 54 _ sub' cert_11
  · exact good_sound (a := 12724) (b := 19531) sub' (by decide)
  · exact good_sound (a := 12724) (b := 19531) sub' (by decide)
  · exact sound deg 4 57 _ sub' cert_12
  · exact absurd rfl hne
  · exact good_sound (a := 12724) (b := 19531) sub' (by decide)
  · exact good_sound (a := 13236) (b := 19531) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 65 _ sub' cert_13
  · exact good_sound (a := 12724) (b := 19531) sub' (by decide)
  · exact good_sound (a := 12724) (b := 19531) sub' (by decide)
  · exact node_7 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 121 (extend g_s5 9 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 122 (extend g_s5 9 13) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 801) (b := 31966) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3049) (b := 13334) sub' (by decide)
  · exact sound deg 2 50 _ sub' cert_9
  · exact good_sound (a := 800) (b := 31967) sub' (by decide)
  · exact good_sound (a := 993) (b := 15390) sub' (by decide)
  · exact good_sound (a := 929) (b := 15390) sub' (by decide)
  · exact good_sound (a := 800) (b := 31967) sub' (by decide)
  · exact absurd rfl hne
  · exact node_6 deg sub'
  · exact good_sound (a := 3041) (b := 13342) sub' (by decide)
  · exact sound deg 2 121 _ sub' cert_20
  · exact sound deg 2 122 _ sub' cert_21
  · exact good_sound (a := 17185) (b := 15582) sub' (by decide)

private def g_s9 : Graph := extend g_0 13 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 124 (extend g_s9 1 5) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 1 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 6 126 (extend g_s10 10 5) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18539) (b := 13460) sub' (by decide)
  · exact good_sound (a := 802) (b := 31960) sub' (by decide)
  · exact good_sound (a := 18543) (b := 13456) sub' (by decide)
  · exact sound deg 6 126 _ sub' cert_23
  · exact good_sound (a := 14398) (b := 17600) sub' (by decide)
  · exact good_sound (a := 16511) (b := 1152) sub' (by decide)
  · exact good_sound (a := 18539) (b := 14228) sub' (by decide)
  · exact good_sound (a := 18539) (b := 13972) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 802) (b := 31952) sub' (by decide)
  · exact good_sound (a := 16511) (b := 13440) sub' (by decide)
  · exact good_sound (a := 16511) (b := 9344) sub' (by decide)
  · exact good_sound (a := 14398) (b := 17536) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 138 (extend g_s9 1 11) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 14652) (b := 1027) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 18797) (b := 13458) sub' (by decide)
  · exact sound deg 2 124 _ sub' cert_22
  · exact good_sound (a := 14652) (b := 17603) sub' (by decide)
  · exact good_sound (a := 16765) (b := 1154) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 509) (b := 1538) sub' (by decide)
  · exact good_sound (a := 509) (b := 1026) sub' (by decide)
  · exact sound deg 2 138 _ sub' cert_24
  · exact good_sound (a := 16765) (b := 13442) sub' (by decide)
  · exact good_sound (a := 16765) (b := 9346) sub' (by decide)
  · exact good_sound (a := 14652) (b := 17539) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12597) (b := 19658) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 12596) (b := 19659) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 12596) (b := 19659) sub' (by decide)
  · exact good_sound (a := 12596) (b := 19659) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12596) (b := 19659) sub' (by decide)
  · exact good_sound (a := 13108) (b := 19659) sub' (by decide)
  · exact node_5 deg sub'
  · exact node_9 deg sub'
  · exact good_sound (a := 12596) (b := 19659) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28981) (b := 3274) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30064

theorem PEqualNP.Outside.L_lib_30064 : let N : List (List ℕ) := [[1, 5], [2, 3], [3, 4], [4, 11], [6, 12], [1, 8], [7, 14], [0, 10], [2, 9], [1, 2], [0, 1], [4, 6], [6, 13], [6, 7], [0, 7]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 10 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30064.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
