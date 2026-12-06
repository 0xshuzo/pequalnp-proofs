import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30459

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [3, 10], [1, 9], [4, 11], [6, 12], [3, 4], [7, 13], [8, 14], [0, 15], [1, 3], [3, 5], [4, 6], [6, 7], [7, 8], [0, 8], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 5 ∧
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
  a.testBit 2 && b.testBit 5 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [1, 148, 2, 0, 0, 0, 149, 132, 150, 133, 151, 152, 146, 153, 147, 154]), (14, [0, 155, 156, 156, 157, 157, 156, 157, 0, 156, 158, 159, 157, 160, 0, 161]), (12, [3, 162, 4, 35, 163, 163, 0, 0, 164, 99, 165, 129, 0, 166, 131, 167]), (14, [0, 155, 168, 168, 157, 157, 168, 157, 0, 168, 158, 168, 157, 169, 0, 161]), (13, [170, 5, 171, 171, 6, 16, 171, 0, 0, 171, 20, 171, 30, 0, 172, 34]), (15, [0, 0, 173, 173, 174, 174, 173, 174, 174, 173, 175, 173, 174, 173, 174, 0]), (11, [176, 177, 177, 177, 0, 7, 0, 178, 179, 180, 181, 0, 182, 15, 183, 184]), (10, [185, 186, 186, 0, 187, 0, 188, 189, 190, 191, 0, 8, 192, 193, 194, 195]), (1, [196, 0, 197, 0, 198, 9, 199, 200, 201, 202, 0, 12, 203, 204, 205, 206]), (3, [207, 208, 208, 0, 0, 209, 10, 210, 211, 212, 213, 0, 214, 11, 215, 216]), (0, [0, 0, 0, 217, 218, 218, 217, 218, 217, 219, 220, 221, 218, 217, 218, 217]), (0, [0, 0, 0, 222, 223, 223, 224, 223, 222, 225, 226, 227, 223, 222, 223, 222]), (3, [207, 208, 208, 0, 0, 209, 13, 210, 211, 212, 213, 0, 214, 14, 215, 216]), (0, [0, 0, 0, 217, 218, 218, 217, 218, 217, 219, 220, 221, 218, 217, 218, 217]), (0, [0, 0, 0, 222, 223, 223, 224, 223, 222, 225, 226, 227, 223, 222, 223, 222]), (6, [228, 229, 230, 230, 231, 231, 0, 0, 232, 230, 233, 230, 231, 0, 234, 235]), (11, [176, 177, 177, 177, 0, 17, 0, 178, 179, 180, 181, 0, 182, 19, 183, 184]), (10, [185, 186, 186, 0, 236, 0, 188, 189, 190, 191, 0, 18, 192, 237, 194, 195]), (3, [207, 208, 208, 0, 0, 209, 238, 210, 211, 212, 213, 0, 214, 239, 215, 216]), (6, [228, 229, 230, 230, 231, 231, 0, 0, 232, 230, 233, 230, 231, 0, 234, 235]), (15, [0, 0, 173, 173, 240, 240, 173, 240, 240, 173, 21, 173, 240, 173, 240, 0]), (8, [0, 22, 241, 241, 242, 242, 241, 242, 0, 241, 26, 241, 242, 241, 242, 0]), (1, [243, 0, 244, 0, 245, 246, 23, 247, 248, 249, 0, 24, 250, 25, 251, 252]), (11, [253, 254, 254, 254, 0, 255, 0, 256, 257, 258, 259, 0, 260, 261, 262, 263]), (3, [264, 265, 265, 0, 0, 266, 267, 268, 269, 270, 271, 0, 272, 273, 274, 275]), (6, [276, 277, 277, 277, 278, 278, 0, 0, 279, 280, 281, 277, 278, 0, 282, 283]), (1, [243, 0, 244, 0, 245, 246, 27, 284, 285, 249, 0, 28, 250, 29, 251, 286]), (11, [253, 254, 254, 254, 0, 199, 0, 287, 288, 258, 289, 0, 260, 290, 262, 291]), (3, [264, 265, 265, 0, 0, 266, 267, 292, 293, 270, 271, 0, 272, 273, 274, 294]), (6, [276, 277, 277, 277, 295, 295, 0, 0, 279, 280, 296, 277, 295, 0, 282, 297]), (11, [176, 177, 177, 177, 0, 31, 0, 178, 179, 180, 181, 0, 298, 299, 183, 184]), (10, [185, 186, 186, 0, 187, 0, 188, 189, 190, 191, 0, 32, 300, 301, 194, 195])]
private def br_1 : List (Nat × List Nat) := [(3, [207, 208, 208, 0, 0, 209, 33, 210, 211, 212, 213, 0, 302, 303, 215, 216]), (0, [0, 0, 0, 217, 218, 218, 217, 218, 217, 219, 220, 221, 218, 217, 218, 217]), (8, [0, 304, 241, 241, 305, 305, 241, 305, 0, 241, 306, 241, 305, 241, 305, 0]), (9, [307, 0, 308, 0, 309, 36, 310, 311, 312, 0, 98, 313, 314, 315, 316, 317]), (1, [318, 0, 319, 0, 37, 58, 320, 321, 322, 323, 0, 324, 79, 325, 326, 327]), (10, [328, 329, 329, 0, 38, 0, 330, 331, 332, 333, 0, 334, 49, 335, 336, 337]), (2, [338, 0, 0, 39, 339, 44, 340, 341, 342, 0, 343, 344, 345, 346, 347, 348]), (11, [349, 40, 350, 351, 0, 351, 0, 352, 41, 353, 354, 0, 355, 42, 356, 43]), (15, [0, 0, 357, 358, 359, 359, 359, 359, 359, 360, 254, 358, 359, 359, 359, 0]), (13, [361, 362, 363, 364, 179, 179, 179, 0, 0, 365, 288, 364, 179, 0, 366, 367]), (6, [368, 369, 370, 371, 231, 231, 0, 0, 372, 373, 233, 371, 231, 0, 374, 375]), (8, [0, 376, 377, 378, 379, 379, 379, 379, 0, 380, 291, 378, 379, 379, 379, 0]), (11, [381, 45, 382, 351, 0, 351, 0, 383, 46, 353, 354, 0, 355, 47, 384, 48]), (15, [0, 0, 173, 358, 359, 359, 359, 359, 359, 360, 254, 358, 359, 359, 359, 0]), (13, [170, 385, 171, 364, 179, 179, 179, 0, 0, 365, 288, 364, 179, 0, 172, 386]), (6, [228, 229, 230, 371, 231, 231, 0, 0, 232, 373, 233, 371, 231, 0, 234, 235]), (8, [0, 387, 241, 378, 379, 379, 379, 379, 0, 380, 291, 378, 379, 379, 379, 0]), (2, [338, 0, 0, 50, 339, 54, 340, 341, 342, 0, 388, 344, 345, 346, 347, 348]), (13, [361, 51, 363, 364, 389, 364, 364, 0, 0, 390, 391, 364, 52, 0, 366, 53]), (15, [0, 0, 357, 358, 174, 174, 358, 174, 174, 392, 175, 358, 174, 358, 174, 0]), (4, [393, 394, 394, 395, 0, 396, 0, 397, 398, 399, 400, 395, 0, 401, 402, 403]), (8, [0, 404, 377, 378, 305, 305, 378, 305, 0, 405, 306, 378, 305, 378, 305, 0]), (13, [170, 55, 171, 364, 389, 364, 364, 0, 0, 390, 391, 364, 56, 0, 172, 57]), (15, [0, 0, 173, 358, 174, 174, 358, 174, 174, 392, 175, 358, 174, 358, 174, 0]), (4, [393, 394, 394, 395, 0, 396, 0, 397, 398, 399, 400, 395, 0, 406, 402, 403]), (8, [0, 304, 241, 378, 305, 305, 378, 305, 0, 405, 306, 378, 305, 378, 305, 0]), (10, [328, 329, 329, 0, 59, 0, 330, 331, 332, 333, 0, 334, 70, 335, 336, 337]), (2, [338, 0, 0, 60, 339, 65, 340, 341, 342, 0, 343, 344, 345, 346, 347, 348]), (11, [349, 61, 350, 407, 0, 407, 0, 352, 62, 408, 409, 0, 410, 63, 356, 64]), (15, [0, 0, 357, 411, 359, 359, 359, 359, 359, 360, 254, 411, 359, 359, 359, 0]), (13, [361, 362, 363, 412, 179, 179, 179, 0, 0, 365, 288, 412, 179, 0, 366, 367]), (6, [368, 369, 370, 413, 231, 231, 0, 0, 372, 373, 233, 413, 231, 0, 374, 375])]
private def br_2 : List (Nat × List Nat) := [(8, [0, 376, 377, 414, 379, 379, 379, 379, 0, 380, 291, 414, 379, 379, 379, 0]), (11, [381, 66, 382, 407, 0, 407, 0, 383, 67, 408, 415, 0, 410, 68, 384, 69]), (15, [0, 0, 173, 411, 359, 359, 359, 359, 359, 360, 254, 411, 359, 359, 359, 0]), (13, [170, 385, 171, 412, 179, 179, 179, 0, 0, 365, 288, 412, 179, 0, 172, 386]), (6, [228, 229, 230, 413, 231, 231, 0, 0, 232, 373, 233, 413, 231, 0, 234, 235]), (8, [0, 387, 241, 414, 379, 379, 379, 379, 0, 380, 291, 414, 379, 379, 379, 0]), (2, [338, 0, 0, 71, 339, 75, 340, 341, 342, 0, 388, 344, 345, 346, 347, 348]), (13, [361, 72, 363, 389, 389, 389, 389, 0, 0, 416, 417, 389, 73, 0, 366, 74]), (15, [0, 0, 357, 418, 174, 174, 418, 174, 174, 392, 175, 418, 174, 418, 174, 0]), (11, [176, 177, 177, 177, 0, 419, 0, 178, 179, 180, 181, 0, 420, 421, 183, 184]), (8, [0, 404, 377, 422, 305, 305, 422, 305, 0, 405, 306, 422, 305, 422, 305, 0]), (13, [170, 76, 171, 389, 389, 389, 389, 0, 0, 416, 246, 389, 77, 0, 172, 78]), (15, [0, 0, 173, 418, 174, 174, 418, 174, 174, 392, 175, 418, 174, 418, 174, 0]), (11, [176, 177, 177, 177, 0, 419, 0, 178, 179, 180, 181, 0, 298, 299, 183, 184]), (8, [0, 304, 241, 422, 305, 305, 422, 305, 0, 405, 306, 422, 305, 422, 305, 0]), (10, [328, 329, 329, 0, 80, 0, 330, 331, 332, 333, 0, 334, 89, 335, 336, 337]), (2, [338, 0, 0, 81, 339, 85, 340, 341, 342, 0, 343, 344, 345, 346, 347, 348]), (13, [361, 82, 363, 412, 423, 412, 412, 0, 0, 424, 425, 412, 83, 0, 366, 84]), (15, [0, 0, 357, 411, 174, 174, 411, 174, 174, 392, 175, 411, 174, 411, 174, 0]), (4, [426, 427, 427, 428, 0, 396, 0, 429, 430, 399, 400, 428, 0, 401, 431, 432]), (8, [0, 404, 377, 414, 305, 305, 414, 305, 0, 405, 306, 414, 305, 414, 305, 0]), (13, [170, 86, 171, 412, 423, 412, 412, 0, 0, 424, 425, 412, 87, 0, 172, 88]), (15, [0, 0, 173, 411, 174, 174, 411, 174, 174, 392, 175, 411, 174, 411, 174, 0]), (4, [426, 427, 427, 428, 0, 396, 0, 429, 430, 399, 400, 428, 0, 406, 431, 432]), (8, [0, 304, 241, 414, 305, 305, 414, 305, 0, 405, 306, 414, 305, 414, 305, 0]), (2, [338, 0, 0, 90, 339, 94, 340, 341, 342, 0, 388, 344, 345, 346, 347, 348]), (13, [361, 91, 363, 389, 389, 389, 389, 0, 0, 416, 425, 389, 92, 0, 366, 93]), (15, [0, 0, 357, 418, 174, 174, 418, 174, 174, 392, 175, 418, 174, 418, 174, 0]), (11, [176, 177, 177, 177, 0, 419, 0, 178, 179, 180, 181, 0, 420, 421, 183, 184]), (8, [0, 404, 377, 422, 305, 305, 422, 305, 0, 405, 306, 422, 305, 422, 305, 0]), (13, [170, 95, 171, 389, 389, 389, 389, 0, 0, 416, 425, 389, 96, 0, 172, 97]), (15, [0, 0, 173, 418, 174, 174, 418, 174, 174, 392, 175, 418, 174, 418, 174, 0])]
private def br_3 : List (Nat × List Nat) := [(11, [176, 177, 177, 177, 0, 419, 0, 178, 179, 180, 181, 0, 298, 299, 183, 184]), (8, [0, 304, 241, 422, 305, 305, 422, 305, 0, 405, 306, 422, 305, 422, 305, 0]), (10, [328, 329, 329, 0, 433, 0, 330, 331, 332, 333, 0, 334, 434, 335, 336, 337]), (2, [435, 0, 0, 436, 339, 100, 437, 438, 439, 0, 128, 440, 345, 441, 442, 443]), (1, [444, 0, 445, 0, 101, 116, 446, 447, 448, 122, 0, 449, 123, 450, 451, 452]), (0, [0, 0, 0, 453, 223, 223, 453, 223, 453, 102, 226, 453, 223, 453, 223, 453]), (14, [0, 454, 454, 455, 157, 157, 455, 157, 0, 103, 158, 455, 157, 455, 0, 456]), (7, [104, 457, 457, 458, 459, 459, 458, 0, 0, 110, 460, 458, 459, 458, 0, 461]), (15, [0, 0, 173, 462, 105, 462, 462, 462, 462, 463, 464, 462, 109, 462, 462, 0]), (10, [465, 466, 466, 0, 106, 0, 467, 468, 469, 470, 0, 471, 472, 473, 474, 475]), (9, [476, 0, 308, 0, 477, 477, 107, 478, 479, 0, 480, 108, 477, 481, 482, 483]), (11, [484, 485, 485, 485, 0, 486, 0, 487, 488, 489, 490, 0, 491, 492, 493, 494]), (3, [495, 496, 496, 0, 0, 497, 498, 499, 500, 501, 502, 0, 503, 504, 505, 506]), (11, [507, 359, 359, 359, 0, 486, 0, 508, 509, 489, 510, 0, 511, 512, 513, 514]), (15, [0, 0, 173, 462, 111, 462, 462, 462, 462, 515, 464, 462, 115, 462, 462, 0]), (10, [465, 466, 466, 0, 112, 0, 516, 517, 469, 470, 0, 518, 472, 519, 474, 475]), (9, [476, 0, 308, 0, 520, 520, 113, 478, 521, 0, 522, 114, 520, 523, 524, 525]), (11, [484, 485, 485, 485, 0, 526, 0, 527, 488, 489, 490, 0, 491, 492, 493, 494]), (3, [495, 496, 496, 0, 0, 528, 529, 530, 500, 501, 502, 0, 503, 531, 505, 506]), (11, [507, 359, 359, 359, 0, 526, 0, 527, 532, 489, 510, 0, 533, 534, 513, 535]), (9, [307, 0, 308, 0, 520, 520, 117, 536, 118, 0, 522, 119, 520, 120, 316, 121]), (11, [381, 537, 382, 382, 0, 538, 0, 383, 539, 382, 415, 0, 298, 540, 384, 541]), (13, [170, 542, 171, 171, 543, 543, 171, 0, 0, 171, 246, 171, 543, 0, 172, 544]), (3, [545, 546, 546, 0, 0, 547, 529, 548, 549, 550, 551, 0, 552, 531, 553, 554]), (6, [228, 555, 230, 230, 556, 556, 0, 0, 557, 230, 558, 230, 556, 0, 234, 559]), (8, [0, 560, 241, 241, 561, 561, 241, 561, 0, 241, 562, 241, 561, 241, 561, 0]), (15, [0, 0, 173, 563, 563, 563, 563, 563, 563, 173, 249, 563, 563, 563, 563, 0]), (0, [0, 0, 0, 564, 223, 223, 564, 223, 564, 124, 226, 564, 223, 564, 223, 564]), (4, [565, 566, 125, 567, 0, 396, 0, 568, 569, 570, 400, 567, 0, 406, 571, 572]), (14, [0, 573, 573, 574, 157, 157, 574, 157, 0, 126, 158, 574, 157, 574, 0, 575]), (15, [0, 0, 173, 576, 576, 576, 576, 576, 576, 577, 578, 576, 127, 576, 576, 0]), (11, [507, 359, 359, 359, 0, 579, 0, 580, 581, 489, 510, 0, 298, 582, 513, 583])]
private def br_4 : List (Nat × List Nat) := [(1, [444, 0, 445, 0, 584, 584, 446, 447, 448, 584, 0, 449, 584, 450, 451, 452]), (3, [585, 586, 586, 0, 0, 130, 587, 588, 589, 590, 591, 0, 592, 593, 594, 595]), (10, [328, 329, 329, 0, 596, 0, 330, 331, 332, 333, 0, 209, 597, 335, 336, 337]), (7, [598, 599, 600, 600, 459, 459, 600, 0, 0, 600, 460, 600, 459, 601, 0, 602]), (12, [603, 162, 604, 604, 163, 163, 0, 0, 164, 604, 165, 605, 0, 166, 606, 167]), (2, [435, 0, 0, 607, 608, 134, 609, 610, 611, 0, 140, 612, 613, 614, 442, 615]), (9, [307, 0, 308, 0, 309, 616, 135, 536, 136, 0, 617, 137, 314, 138, 316, 139]), (11, [381, 537, 382, 382, 0, 538, 0, 383, 539, 382, 618, 0, 619, 540, 384, 541]), (13, [170, 542, 171, 171, 543, 543, 171, 0, 0, 171, 620, 171, 543, 0, 172, 544]), (3, [621, 622, 550, 0, 0, 623, 624, 625, 626, 550, 627, 0, 592, 628, 629, 630]), (6, [228, 555, 230, 230, 556, 556, 0, 0, 557, 230, 631, 230, 556, 0, 234, 559]), (8, [0, 560, 241, 241, 561, 561, 241, 561, 0, 241, 632, 241, 561, 241, 561, 0]), (9, [307, 0, 308, 0, 309, 616, 141, 536, 142, 0, 617, 143, 314, 144, 316, 145]), (11, [381, 537, 382, 382, 0, 538, 0, 383, 539, 382, 618, 0, 619, 540, 384, 541]), (13, [170, 542, 171, 171, 543, 543, 171, 0, 0, 171, 620, 171, 543, 0, 172, 544]), (3, [621, 622, 550, 0, 0, 623, 624, 625, 626, 550, 627, 0, 592, 628, 629, 630]), (6, [228, 555, 230, 230, 556, 556, 0, 0, 557, 230, 631, 230, 556, 0, 234, 559]), (8, [0, 560, 241, 241, 561, 561, 241, 561, 0, 241, 632, 241, 561, 241, 561, 0]), (4, [633, 566, 634, 634, 0, 396, 0, 635, 569, 634, 400, 636, 0, 406, 637, 572]), (7, [638, 599, 639, 639, 459, 459, 639, 0, 0, 639, 460, 640, 459, 641, 0, 602])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(989, 1058), (21149, 42338), (17117, 34082), (479, 1056), (21149, 44386), (17117, 42274), (989, 33826), (11085, 21682), (17116, 1059), (10575, 20656), (10575, 21680), (19164, 1059), (25308, 1059), (11085, 54450), (3021, 5170), (2511, 4144), (19149, 38194), (2511, 5168), (19149, 46386), (3021, 37938), (19148, 5171), (27340, 5171), (10829, 54706), (10828, 54707), (27213, 38322), (43852, 21683), (10318, 53680), (10318, 54704), (2063, 12400), (2062, 12400), (2447, 12400), (2319, 12400)]
private def lf_1 : List (Nat × Nat) := [(2574, 12400), (3086, 12400), (6158, 8304), (18447, 12400), (34830, 12400), (1031, 14456), (1030, 14456), (5142, 2088), (1479, 2088), (1415, 14456), (1287, 14456), (1542, 14456), (5126, 10360), (9302, 2088), (17415, 14456), (33798, 14456), (7, 14456), (6, 14456), (4118, 2088), (455, 2088), (391, 14456), (263, 14456), (518, 14456), (4102, 10360), (8278, 2088), (16391, 14456), (32774, 14456), (15, 12400), (14, 12400), (7190, 40), (399, 12400), (271, 12400)]
private def lf_2 : List (Nat × Nat) := [(526, 12400), (1038, 12400), (4110, 8304), (16399, 12400), (32782, 12400), (7190, 57833), (41294, 20657), (7190, 58345), (41294, 23729), (41294, 22705), (7190, 57769), (43342, 20657), (41230, 20721), (7190, 58281), (43342, 21681), (41230, 22769), (2637, 54706), (11149, 5234), (2636, 54707), (10639, 4208), (27277, 38258), (10639, 5232), (19021, 38322), (11149, 38002), (5142, 10344), (9607, 2088), (7190, 8296), (7190, 8232), (11342, 53680), (11084, 21683), (11342, 20912), (7, 65016)]
private def lf_3 : List (Nat × Nat) := [(6, 65016), (4118, 60904), (11852, 53683), (390, 15480), (262, 15480), (518, 65016), (4102, 60920), (16391, 48632), (32774, 15480), (2063, 62960), (2062, 62960), (454, 2088), (2446, 13424), (2318, 13424), (2574, 62960), (454, 3112), (6158, 58864), (454, 11304), (18447, 46576), (34830, 13424), (15, 62960), (14, 62960), (6166, 40), (6166, 58856), (398, 13424), (270, 13424), (526, 62960), (6166, 1064), (4110, 58864), (6166, 58792), (16399, 46576), (32782, 13424)]
private def lf_4 : List (Nat × Nat) := [(2127, 54704), (2126, 54704), (8454, 6264), (24711, 40312), (2638, 54704), (8454, 7288), (18511, 38320), (8454, 40056), (391, 15480), (263, 15480), (32774, 32248), (2447, 13424), (2319, 13424), (455, 3112), (455, 11304), (34830, 30192), (399, 13424), (271, 13424), (32782, 30192), (8583, 6264), (8583, 7288), (34894, 21936), (6668, 58867), (14860, 50675), (5126, 2088), (13318, 2088), (4620, 60915), (12812, 52723), (43597, 21938), (43086, 20912), (43086, 21936), (517, 65018)]
private def lf_5 : List (Nat × Nat) := [(516, 65019), (21141, 44394), (965, 6200), (901, 6200), (773, 6200), (3013, 4152), (21125, 44410), (9093, 6200), (16901, 48634), (33285, 6200), (7, 6200), (6, 6200), (455, 6200), (391, 6200), (263, 6200), (518, 6200), (2503, 4152), (8583, 6200), (16391, 6200), (32774, 6200), (1031, 6200), (1030, 6200), (1479, 6200), (1415, 6200), (1287, 6200), (1542, 6200), (3527, 4152), (9607, 6200), (17415, 6200), (33798, 6200), (5, 65018), (20629, 44394)]
private def lf_6 : List (Nat × Nat) := [(453, 6200), (389, 6200), (261, 6200), (21653, 43370), (2501, 4152), (20613, 44410), (8581, 6200), (16389, 48634), (32773, 6200), (2061, 62962), (2060, 62963), (471, 2088), (18573, 46450), (471, 2600), (471, 3112), (471, 6184), (18445, 46578), (43340, 21683), (20631, 43368), (2062, 61936), (2062, 62448), (10317, 54706), (2317, 13426), (10316, 54707), (4503, 10344), (2319, 12912), (26701, 38322), (2317, 46194), (2125, 54706), (10637, 5234), (2124, 54707), (4503, 2152)]
private def lf_7 : List (Nat × Nat) := [(26765, 38258), (10639, 4720), (18509, 38322), (10637, 38002), (34829, 30194), (10572, 21683), (20631, 10600), (34830, 29168), (34830, 29680), (2573, 62962), (2572, 62963), (19085, 46450), (18957, 46578), (2829, 13426), (2829, 46194), (35341, 30194), (21637, 43386), (5511, 10360), (4503, 10856), (4503, 11368), (10318, 54192), (23, 14440), (22, 14440), (13382, 2104), (2511, 48), (407, 14440), (279, 14440), (2511, 560), (2511, 1072), (18637, 42290), (16407, 14440), (32790, 14440)]
private def lf_8 : List (Nat × Nat) := [(43085, 21938), (43086, 21424), (19149, 42290), (1495, 2088), (1495, 2600), (3084, 61939), (1495, 6184), (21655, 43368), (5527, 10344), (5527, 2152), (21655, 10600), (3596, 61939), (5511, 10872), (11340, 53683), (21639, 43384), (13382, 2088), (6156, 58867), (14348, 50675), (21639, 10616), (4487, 10360), (5527, 10856), (4487, 11384), (1047, 14440), (1046, 14440), (12358, 2104), (1431, 14440), (1303, 14440), (17431, 14440), (33814, 14440), (22165, 43370), (22149, 43386), (5, 65530)]
private def lf_9 : List (Nat × Nat) := [(2509, 5682), (453, 7738), (389, 7738), (261, 7738), (2501, 5690), (8581, 7738), (16389, 49146), (32773, 7738), (7, 6712), (6, 6712), (455, 6712), (391, 6712), (263, 6712), (2503, 4664), (8583, 6712), (16391, 6712), (32774, 6712), (4630, 59881), (20630, 43881), (4630, 26856), (53398, 11113), (4246, 43881), (4630, 10472), (10575, 4272), (10575, 5296), (37014, 11113), (4630, 59880), (4247, 43880), (4630, 60904), (1031, 64504), (1030, 64505), (1223, 6712)]
private def lf_10 : List (Nat × Nat) := [(1159, 47992), (1287, 31480), (1542, 63992), (3271, 4664), (5638, 59896), (9351, 6712), (17415, 48120), (33798, 31737), (35278, 4657), (2255, 4656), (10575, 21168), (2255, 37680), (2255, 5680), (2255, 45872), (2255, 54064), (2255, 37424), (2063, 62448), (2062, 62449), (215, 2088), (2191, 45936), (2319, 29424), (2574, 61936), (3086, 62449), (6670, 57840), (10511, 21232), (18447, 46064), (34830, 29681), (15, 64496), (14, 64497), (215, 40), (207, 6704), (143, 47984)]
private def lf_11 : List (Nat × Nat) := [(271, 31472), (526, 61936), (1038, 64497), (4622, 57840), (8335, 6704), (16399, 48112), (32782, 31729), (2063, 61936), (2191, 45424), (215, 39720), (3086, 61936), (215, 6696), (215, 47912), (18447, 45552), (215, 39464), (20631, 43880), (1479, 6712), (1670, 47480), (3527, 4664), (9607, 6712), (2511, 4656), (18639, 37680), (2511, 5680), (18639, 45872), (2511, 21040), (2511, 37424), (726, 2088), (2702, 45424), (726, 40), (463, 6704), (654, 45424), (8591, 6704)]
private def lf_12 : List (Nat × Nat) := [(16599, 39720), (471, 6696), (16599, 47912), (471, 39464), (17029, 48506), (965, 3114), (965, 2088), (17093, 36138), (17093, 44330), (965, 35882), (773, 15482), (773, 14456), (773, 48250), (15, 6704), (14, 6704), (6676, 40), (399, 6704), (271, 6704), (524, 62963), (1038, 6704), (4620, 58867), (16399, 6704), (32782, 6704), (9093, 7290), (9093, 6264), (25221, 40314), (3660, 53683), (9093, 40058), (33285, 32250), (33285, 31224), (12108, 20659), (518, 63992)]
private def lf_13 : List (Nat × Nat) := [(4614, 59897), (37318, 2617), (3021, 1074), (4614, 2104), (45382, 19129), (19149, 34098), (4551, 2616), (37318, 19001), (3021, 33842), (20614, 43897), (4614, 26872), (53382, 11129), (4614, 59896), (20615, 43896), (4614, 60920), (4614, 2088), (18575, 45424), (39692, 25843), (47884, 17651), (39436, 26099), (3533, 4658), (15, 6192), (14, 6192), (463, 6192), (399, 6192), (271, 6192), (526, 6192), (1038, 6192), (21133, 42354), (8591, 6192), (16399, 6192), (32782, 6192)]
private def lf_14 : List (Nat × Nat) := [(1495, 40), (5575, 40), (2765, 54578), (11085, 5298), (2764, 54579), (10956, 54579), (11085, 38066), (4637, 50594), (4636, 50595), (6684, 50595), (21021, 34210), (477, 1570), (469, 1570), (453, 1570), (389, 1570), (261, 1570), (2517, 1570), (4549, 1570), (8581, 1570), (32773, 1570), (479, 544), (479, 1568), (965, 3112), (23181, 42354), (773, 15480), (525, 62962), (3029, 1066), (3029, 40), (23189, 42346), (17037, 46450), (19157, 34090), (3029, 1064)]
private def lf_15 : List (Nat × Nat) := [(19157, 42282), (16909, 46578), (3029, 33834), (9093, 7288), (33285, 32248), (541, 62946), (540, 62947), (17053, 46434), (2588, 62947), (16925, 46562), (733, 50466), (732, 50467), (2780, 50467), (8924, 50467)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 148 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 148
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 1 (extend g_0 5 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 3 (extend g_s1 12 0) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 12 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 5 (extend g_s2 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 6 (extend g_s2 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 16 (extend g_s2 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 20 (extend g_s2 13 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 30 (extend g_s2 13 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 34 (extend g_s2 13 15) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10829) (b := 54706) sub' (by decide)
  · exact sound deg 2 5 _ sub' cert_2
  · exact good_sound (a := 10828) (b := 54707) sub' (by decide)
  · exact good_sound (a := 10828) (b := 54707) sub' (by decide)
  · exact sound deg 6 6 _ sub' cert_3
  · exact sound deg 4 16 _ sub' cert_4
  · exact good_sound (a := 10828) (b := 54707) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10828) (b := 54707) sub' (by decide)
  · exact sound deg 5 20 _ sub' cert_5
  · exact good_sound (a := 10828) (b := 54707) sub' (by decide)
  · exact sound deg 5 30 _ sub' cert_6
  · exact absurd rfl hne
  · exact good_sound (a := 27213) (b := 38322) sub' (by decide)
  · exact sound deg 2 34 _ sub' cert_7

private def g_s3 : Graph := extend g_s1 12 3

private def g_s4 : Graph := extend g_s3 9 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 37 (extend g_s4 1 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 5 58 (extend g_s4 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 79 (extend g_s4 1 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 6200) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6) (b := 6200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 37 _ sub' cert_8
  · exact sound deg 5 58 _ sub' cert_9
  · exact good_sound (a := 455) (b := 6200) sub' (by decide)
  · exact good_sound (a := 391) (b := 6200) sub' (by decide)
  · exact good_sound (a := 263) (b := 6200) sub' (by decide)
  · exact good_sound (a := 518) (b := 6200) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2503) (b := 4152) sub' (by decide)
  · exact sound deg 5 79 _ sub' cert_10
  · exact good_sound (a := 8583) (b := 6200) sub' (by decide)
  · exact good_sound (a := 16391) (b := 6200) sub' (by decide)
  · exact good_sound (a := 32774) (b := 6200) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 98 (extend g_s3 9 10) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 517) (b := 65018) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 516) (b := 65019) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 21141) (b := 44394) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 965) (b := 6200) sub' (by decide)
  · exact good_sound (a := 901) (b := 6200) sub' (by decide)
  · exact good_sound (a := 773) (b := 6200) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 98 _ sub' cert_11
  · exact good_sound (a := 3013) (b := 4152) sub' (by decide)
  · exact good_sound (a := 21125) (b := 44410) sub' (by decide)
  · exact good_sound (a := 9093) (b := 6200) sub' (by decide)
  · exact good_sound (a := 16901) (b := 48634) sub' (by decide)
  · exact good_sound (a := 33285) (b := 6200) sub' (by decide)

private def g_s5 : Graph := extend g_s1 12 9

private def g_s6 : Graph := extend g_s5 2 5

private def g_s7 : Graph := extend g_s6 1 4

private def g_s8 : Graph := extend g_s7 0 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 103 (extend g_s8 14 9) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 20630) (b := 43881) sub' (by decide)
  · exact good_sound (a := 20630) (b := 43881) sub' (by decide)
  · exact good_sound (a := 4630) (b := 26856) sub' (by decide)
  · exact good_sound (a := 10575) (b := 20656) sub' (by decide)
  · exact good_sound (a := 10575) (b := 20656) sub' (by decide)
  · exact good_sound (a := 4630) (b := 26856) sub' (by decide)
  · exact good_sound (a := 10575) (b := 20656) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 103 _ sub' cert_12
  · exact good_sound (a := 10575) (b := 21680) sub' (by decide)
  · exact good_sound (a := 4630) (b := 26856) sub' (by decide)
  · exact good_sound (a := 10575) (b := 20656) sub' (by decide)
  · exact good_sound (a := 4630) (b := 26856) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 53398) (b := 11113) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4630) (b := 59881) sub' (by decide)
  · exact good_sound (a := 43342) (b := 20657) sub' (by decide)
  · exact good_sound (a := 43342) (b := 20657) sub' (by decide)
  · exact good_sound (a := 4630) (b := 59881) sub' (by decide)
  · exact good_sound (a := 43342) (b := 20657) sub' (by decide)
  · exact good_sound (a := 4630) (b := 59881) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 43342) (b := 21681) sub' (by decide)
  · exact good_sound (a := 4630) (b := 59881) sub' (by decide)
  · exact good_sound (a := 43342) (b := 20657) sub' (by decide)
  · exact good_sound (a := 4630) (b := 59881) sub' (by decide)
  · exact good_sound (a := 43342) (b := 20657) sub' (by decide)
  · exact good_sound (a := 4630) (b := 59881) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 116 (extend g_s6 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 122 (extend g_s6 1 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 123 (extend g_s6 1 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 6712) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 6) (b := 6712) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact sound deg 3 116 _ sub' cert_13
  · exact good_sound (a := 455) (b := 6712) sub' (by decide)
  · exact good_sound (a := 391) (b := 6712) sub' (by decide)
  · exact good_sound (a := 263) (b := 6712) sub' (by decide)
  · exact sound deg 2 122 _ sub' cert_14
  · exact absurd (by decide) hn
  · exact good_sound (a := 2503) (b := 4664) sub' (by decide)
  · exact sound deg 6 123 _ sub' cert_15
  · exact good_sound (a := 8583) (b := 6712) sub' (by decide)
  · exact good_sound (a := 16391) (b := 6712) sub' (by decide)
  · exact good_sound (a := 32774) (b := 6712) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 128 (extend g_s5 2 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 65530) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 2509) (b := 5682) sub' (by decide)
  · exact good_sound (a := 20629) (b := 44394) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 453) (b := 7738) sub' (by decide)
  · exact good_sound (a := 389) (b := 7738) sub' (by decide)
  · exact good_sound (a := 261) (b := 7738) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 128 _ sub' cert_16
  · exact good_sound (a := 2501) (b := 5690) sub' (by decide)
  · exact good_sound (a := 20613) (b := 44410) sub' (by decide)
  · exact good_sound (a := 8581) (b := 7738) sub' (by decide)
  · exact good_sound (a := 16389) (b := 49146) sub' (by decide)
  · exact good_sound (a := 32773) (b := 7738) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 129 (extend g_s1 12 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 131 (extend g_s1 12 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 3 _ sub' cert_1
  · exact good_sound (a := 3021) (b := 5170) sub' (by decide)
  · exact node_2 deg sub'
  · exact node_3 deg sub'
  · exact good_sound (a := 2511) (b := 4144) sub' (by decide)
  · exact good_sound (a := 2511) (b := 4144) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19149) (b := 38194) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 2511) (b := 5168) sub' (by decide)
  · exact sound deg 3 129 _ sub' cert_17
  · exact absurd rfl hne
  · exact good_sound (a := 19149) (b := 46386) sub' (by decide)
  · exact sound deg 2 131 _ sub' cert_18
  · exact good_sound (a := 3021) (b := 37938) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 132 (extend g_0 5 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 4 133 (extend g_0 5 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 146 (extend g_0 5 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 147 (extend g_0 5 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 1 _ sub' cert_0
  · exact good_sound (a := 989) (b := 1058) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact absurd rfl hne
  · exact good_sound (a := 21149) (b := 42338) sub' (by decide)
  · exact sound deg 2 132 _ sub' cert_19
  · exact good_sound (a := 17117) (b := 34082) sub' (by decide)
  · exact sound deg 4 133 _ sub' cert_20
  · exact good_sound (a := 479) (b := 1056) sub' (by decide)
  · exact good_sound (a := 21149) (b := 44386) sub' (by decide)
  · exact sound deg 2 146 _ sub' cert_21
  · exact good_sound (a := 17117) (b := 42274) sub' (by decide)
  · exact sound deg 2 147 _ sub' cert_22
  · exact good_sound (a := 989) (b := 33826) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30459

theorem PEqualNP.Outside.L_lib_30459 : let N : List (List ℕ) := [[1, 2], [3, 10], [1, 9], [4, 11], [6, 12], [3, 4], [7, 13], [8, 14], [0, 15], [1, 3], [3, 5], [4, 6], [6, 7], [7, 8], [0, 8], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30459.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
