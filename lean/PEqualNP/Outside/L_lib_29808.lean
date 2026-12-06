import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29808

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 4], [4, 5], [5, 10], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [5, 11], [5, 6], [6, 13], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 12 ∧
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
  a.testBit 0 && b.testBit 12 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [148, 1, 0, 0, 0, 34, 38, 148, 148, 149, 66, 104, 118, 150]), (11, [151, 2, 151, 24, 151, 0, 0, 151, 151, 152, 151, 0, 33, 153]), (13, [0, 154, 3, 155, 156, 157, 0, 8, 14, 158, 159, 160, 161, 0]), (9, [162, 0, 0, 163, 164, 165, 166, 162, 162, 0, 167, 168, 4, 169]), (6, [0, 0, 5, 170, 171, 172, 0, 173, 174, 175, 176, 177, 178, 178]), (1, [179, 0, 0, 0, 180, 6, 181, 182, 183, 184, 185, 186, 7, 187]), (3, [188, 188, 189, 0, 0, 0, 190, 191, 192, 193, 194, 195, 189, 196]), (5, [197, 197, 198, 197, 199, 0, 0, 200, 201, 202, 203, 204, 0, 205]), (0, [0, 0, 206, 207, 208, 209, 210, 0, 211, 212, 213, 214, 9, 215]), (9, [162, 0, 0, 216, 217, 218, 10, 219, 219, 0, 220, 221, 219, 219]), (6, [0, 0, 11, 222, 223, 224, 0, 173, 173, 173, 225, 226, 173, 173]), (1, [227, 0, 0, 0, 228, 12, 229, 182, 183, 230, 231, 232, 13, 187]), (3, [233, 233, 234, 0, 0, 0, 235, 191, 192, 236, 237, 238, 234, 196]), (5, [239, 239, 198, 239, 199, 0, 0, 200, 201, 240, 203, 204, 0, 205]), (9, [162, 0, 0, 241, 242, 243, 15, 219, 244, 0, 245, 246, 244, 244]), (6, [0, 0, 16, 247, 248, 249, 0, 173, 174, 174, 250, 251, 174, 174]), (7, [252, 0, 253, 254, 255, 256, 257, 0, 0, 258, 259, 260, 17, 261]), (0, [0, 0, 262, 263, 264, 265, 266, 0, 18, 267, 268, 269, 21, 215]), (1, [270, 0, 0, 0, 271, 19, 272, 273, 183, 274, 275, 276, 20, 187]), (3, [277, 277, 278, 0, 0, 0, 279, 280, 192, 281, 282, 283, 278, 196]), (5, [284, 284, 198, 284, 199, 0, 0, 285, 201, 286, 203, 204, 0, 205]), (1, [270, 0, 0, 0, 271, 22, 272, 273, 183, 274, 275, 276, 23, 187]), (3, [277, 277, 278, 0, 0, 0, 279, 280, 192, 281, 282, 283, 278, 196]), (5, [284, 284, 198, 284, 199, 0, 0, 285, 201, 286, 203, 204, 0, 205]), (9, [162, 0, 0, 287, 287, 25, 26, 162, 162, 0, 287, 287, 30, 169]), (13, [0, 154, 165, 155, 155, 157, 0, 218, 243, 288, 155, 155, 161, 0]), (6, [0, 0, 27, 170, 170, 172, 0, 173, 174, 175, 170, 170, 178, 178]), (13, [0, 154, 166, 155, 155, 157, 0, 28, 29, 158, 155, 155, 161, 0]), (1, [227, 0, 0, 0, 289, 290, 229, 182, 183, 230, 291, 292, 293, 187]), (1, [270, 0, 0, 0, 294, 295, 272, 273, 183, 274, 296, 297, 293, 187]), (6, [0, 0, 31, 170, 170, 172, 0, 173, 174, 175, 170, 170, 178, 178]), (13, [0, 154, 32, 155, 155, 157, 0, 219, 244, 298, 155, 155, 161, 0])]
private def br_1 : List (Nat × List Nat) := [(1, [179, 0, 0, 0, 299, 300, 181, 182, 183, 184, 301, 302, 293, 187]), (13, [0, 154, 303, 155, 156, 157, 0, 304, 305, 306, 159, 160, 161, 0]), (11, [151, 35, 151, 36, 151, 0, 0, 151, 151, 152, 151, 0, 37, 153]), (13, [0, 154, 307, 308, 309, 310, 0, 311, 312, 313, 309, 309, 314, 0]), (13, [0, 154, 307, 315, 316, 310, 0, 311, 312, 313, 316, 316, 314, 0]), (13, [0, 154, 317, 315, 318, 319, 0, 320, 321, 322, 323, 324, 314, 0]), (11, [151, 39, 151, 54, 151, 0, 0, 151, 151, 152, 151, 0, 65, 153]), (6, [0, 0, 325, 326, 40, 327, 0, 328, 329, 330, 43, 50, 331, 331]), (3, [332, 332, 333, 0, 0, 0, 41, 334, 335, 336, 337, 338, 42, 339]), (5, [340, 340, 340, 340, 341, 0, 0, 342, 343, 344, 345, 346, 0, 347]), (5, [340, 340, 340, 340, 341, 0, 0, 342, 343, 344, 345, 346, 0, 347]), (4, [348, 348, 348, 349, 0, 0, 44, 350, 351, 352, 0, 353, 49, 354]), (5, [355, 355, 355, 355, 356, 0, 0, 357, 358, 359, 45, 47, 0, 360]), (3, [361, 361, 362, 0, 0, 0, 345, 363, 364, 365, 46, 366, 345, 367]), (13, [0, 368, 369, 370, 371, 372, 0, 373, 374, 375, 372, 372, 376, 0]), (3, [361, 361, 362, 0, 0, 0, 346, 363, 364, 365, 48, 366, 346, 367]), (10, [377, 378, 379, 380, 381, 0, 382, 383, 384, 385, 0, 0, 382, 382]), (13, [0, 368, 386, 370, 371, 387, 0, 388, 389, 390, 372, 391, 376, 0]), (5, [392, 392, 392, 392, 393, 0, 0, 394, 395, 396, 397, 51, 0, 398]), (3, [399, 399, 400, 0, 0, 0, 346, 401, 402, 403, 52, 53, 346, 404]), (10, [405, 405, 405, 405, 406, 0, 378, 407, 408, 409, 0, 0, 378, 410]), (13, [0, 368, 411, 370, 371, 391, 0, 412, 413, 414, 372, 391, 376, 0]), (9, [162, 0, 0, 287, 287, 55, 56, 162, 162, 0, 287, 287, 63, 169]), (13, [0, 368, 415, 370, 370, 387, 0, 416, 417, 418, 370, 370, 376, 0]), (13, [0, 368, 419, 370, 370, 387, 0, 57, 61, 420, 370, 370, 376, 0]), (0, [0, 0, 421, 422, 422, 209, 210, 0, 423, 424, 425, 214, 58, 215]), (1, [426, 0, 0, 0, 289, 290, 229, 59, 60, 427, 291, 292, 293, 293]), (6, [0, 0, 182, 428, 428, 429, 0, 430, 273, 431, 428, 428, 432, 432]), (6, [0, 0, 328, 433, 433, 434, 0, 430, 430, 430, 433, 433, 430, 430]), (1, [435, 0, 0, 0, 294, 295, 272, 436, 62, 437, 296, 297, 293, 293]), (6, [0, 0, 329, 433, 433, 438, 0, 430, 439, 439, 433, 433, 439, 439]), (13, [0, 368, 64, 370, 370, 387, 0, 440, 441, 442, 370, 370, 376, 0])]
private def br_2 : List (Nat × List Nat) := [(1, [443, 0, 0, 0, 299, 300, 181, 444, 445, 446, 301, 302, 293, 293]), (13, [0, 368, 303, 370, 371, 387, 0, 304, 305, 306, 372, 391, 376, 0]), (11, [151, 67, 151, 85, 151, 0, 0, 151, 151, 152, 151, 0, 103, 153]), (10, [447, 68, 447, 73, 448, 0, 78, 447, 447, 449, 0, 0, 83, 450]), (13, [0, 154, 69, 451, 452, 453, 0, 70, 71, 158, 72, 454, 455, 0]), (4, [456, 456, 386, 456, 0, 0, 457, 458, 459, 460, 0, 461, 386, 386]), (4, [462, 462, 388, 462, 0, 0, 463, 388, 388, 464, 0, 465, 388, 388]), (4, [466, 466, 389, 466, 0, 0, 467, 468, 389, 469, 0, 470, 389, 389]), (3, [471, 471, 472, 0, 0, 0, 473, 474, 475, 476, 477, 478, 477, 477]), (13, [0, 154, 74, 308, 479, 480, 0, 75, 76, 158, 77, 481, 482, 0]), (1, [443, 0, 0, 0, 483, 484, 181, 444, 445, 446, 485, 486, 487, 487]), (4, [462, 462, 388, 462, 0, 0, 463, 388, 388, 464, 0, 465, 388, 388]), (4, [466, 466, 389, 466, 0, 0, 467, 468, 389, 469, 0, 470, 389, 389]), (1, [488, 0, 0, 0, 489, 490, 491, 492, 493, 494, 495, 496, 487, 487]), (13, [0, 497, 79, 498, 499, 500, 0, 80, 81, 501, 82, 502, 314, 0]), (4, [456, 456, 386, 456, 0, 0, 457, 458, 459, 460, 0, 461, 386, 386]), (4, [462, 462, 388, 462, 0, 0, 463, 388, 388, 464, 0, 465, 388, 388]), (4, [466, 466, 389, 466, 0, 0, 467, 468, 389, 469, 0, 470, 389, 389]), (3, [471, 471, 472, 0, 0, 0, 473, 474, 475, 476, 477, 478, 477, 477]), (13, [0, 154, 503, 308, 504, 310, 0, 505, 506, 507, 508, 84, 314, 0]), (3, [509, 509, 510, 0, 0, 0, 511, 512, 513, 514, 477, 515, 515, 515]), (10, [447, 86, 447, 91, 448, 0, 96, 447, 447, 449, 0, 0, 101, 450]), (13, [0, 154, 87, 451, 452, 453, 0, 88, 89, 158, 90, 516, 455, 0]), (1, [443, 0, 0, 0, 517, 300, 181, 444, 445, 446, 518, 302, 293, 293]), (4, [462, 462, 388, 462, 0, 0, 463, 388, 388, 464, 0, 465, 388, 388]), (4, [466, 466, 389, 466, 0, 0, 467, 468, 389, 469, 0, 470, 389, 389]), (1, [488, 0, 0, 0, 519, 520, 491, 492, 493, 494, 521, 522, 521, 521]), (13, [0, 154, 92, 315, 523, 480, 0, 93, 94, 158, 95, 481, 482, 0]), (1, [443, 0, 0, 0, 299, 300, 181, 444, 445, 446, 301, 302, 487, 487]), (4, [462, 462, 388, 462, 0, 0, 463, 388, 388, 464, 0, 465, 388, 388]), (4, [466, 466, 389, 466, 0, 0, 467, 468, 389, 469, 0, 470, 389, 389]), (3, [471, 471, 472, 0, 0, 0, 473, 474, 475, 476, 524, 478, 524, 524])]
private def br_3 : List (Nat × List Nat) := [(13, [0, 497, 97, 498, 499, 500, 0, 98, 99, 501, 100, 502, 314, 0]), (1, [443, 0, 0, 0, 525, 300, 181, 444, 445, 446, 526, 302, 293, 293]), (4, [462, 462, 388, 462, 0, 0, 463, 388, 388, 464, 0, 465, 388, 388]), (4, [466, 466, 389, 466, 0, 0, 467, 468, 389, 469, 0, 470, 389, 389]), (3, [471, 471, 472, 0, 0, 0, 473, 474, 475, 476, 524, 478, 524, 524]), (13, [0, 154, 503, 315, 504, 310, 0, 505, 506, 507, 508, 102, 314, 0]), (3, [509, 509, 510, 0, 0, 0, 511, 512, 513, 514, 524, 527, 527, 527]), (13, [0, 154, 528, 315, 318, 319, 0, 529, 530, 531, 323, 324, 314, 0]), (11, [532, 105, 532, 111, 151, 0, 0, 532, 532, 152, 151, 0, 117, 153]), (10, [448, 106, 448, 107, 448, 0, 108, 448, 448, 449, 0, 0, 109, 450]), (6, [0, 0, 533, 534, 535, 536, 0, 537, 538, 539, 540, 406, 541, 541]), (6, [0, 0, 533, 534, 534, 536, 0, 537, 538, 539, 534, 406, 541, 541]), (13, [0, 497, 542, 543, 544, 545, 0, 546, 547, 548, 549, 502, 550, 0]), (13, [0, 154, 551, 543, 544, 545, 0, 552, 553, 554, 549, 110, 550, 0]), (3, [509, 509, 510, 0, 0, 0, 511, 512, 513, 514, 477, 515, 515, 515]), (10, [448, 112, 448, 113, 448, 0, 114, 448, 448, 449, 0, 0, 115, 450]), (13, [0, 154, 555, 556, 557, 480, 0, 558, 559, 560, 561, 481, 482, 0]), (13, [0, 154, 555, 315, 562, 480, 0, 558, 559, 560, 562, 481, 482, 0]), (13, [0, 497, 542, 498, 557, 500, 0, 546, 547, 548, 561, 502, 314, 0]), (13, [0, 154, 551, 315, 504, 310, 0, 552, 553, 554, 508, 116, 314, 0]), (3, [509, 509, 510, 0, 0, 0, 511, 512, 513, 514, 524, 527, 527, 527]), (13, [0, 154, 563, 315, 318, 319, 0, 564, 565, 566, 323, 324, 314, 0]), (11, [151, 119, 151, 137, 151, 0, 0, 151, 151, 152, 151, 0, 147, 153]), (6, [0, 0, 325, 326, 120, 327, 0, 328, 329, 330, 123, 133, 331, 331]), (3, [332, 332, 333, 0, 0, 0, 121, 334, 335, 336, 337, 338, 122, 339]), (5, [340, 340, 340, 340, 341, 0, 0, 342, 343, 344, 345, 346, 0, 347]), (5, [340, 340, 340, 340, 341, 0, 0, 342, 343, 344, 345, 346, 0, 347]), (4, [348, 348, 348, 349, 0, 0, 124, 350, 351, 352, 0, 353, 128, 354]), (13, [0, 567, 568, 569, 125, 570, 0, 571, 572, 573, 574, 575, 576, 0]), (1, [577, 0, 0, 0, 489, 126, 578, 579, 580, 581, 582, 583, 489, 584]), (3, [332, 332, 333, 0, 0, 0, 585, 334, 335, 336, 586, 338, 127, 367]), (5, [587, 587, 340, 340, 356, 0, 0, 357, 358, 359, 345, 346, 0, 360])]
private def br_4 : List (Nat × List Nat) := [(5, [355, 355, 355, 355, 356, 0, 0, 357, 358, 359, 129, 131, 0, 360]), (3, [361, 361, 362, 0, 0, 0, 345, 363, 364, 365, 130, 366, 345, 367]), (13, [0, 477, 588, 308, 589, 310, 0, 590, 591, 592, 477, 477, 314, 0]), (3, [361, 361, 362, 0, 0, 0, 346, 363, 364, 365, 132, 366, 346, 367]), (10, [377, 378, 379, 380, 381, 0, 382, 383, 384, 385, 0, 0, 382, 382]), (5, [392, 392, 392, 392, 393, 0, 0, 394, 395, 396, 397, 134, 0, 398]), (3, [399, 399, 400, 0, 0, 0, 346, 401, 402, 403, 135, 136, 346, 404]), (10, [405, 405, 405, 405, 406, 0, 378, 407, 408, 409, 0, 0, 378, 410]), (13, [0, 515, 411, 308, 593, 594, 0, 412, 413, 414, 478, 515, 595, 0]), (9, [162, 0, 0, 287, 287, 138, 139, 162, 162, 0, 287, 287, 140, 169]), (13, [0, 154, 588, 315, 596, 310, 0, 597, 598, 599, 596, 596, 314, 0]), (13, [0, 154, 588, 315, 600, 310, 0, 590, 591, 592, 600, 600, 314, 0]), (13, [0, 154, 588, 315, 141, 310, 0, 601, 602, 603, 145, 146, 314, 0]), (1, [488, 0, 0, 0, 142, 520, 491, 492, 493, 494, 604, 605, 293, 293]), (3, [606, 606, 607, 0, 0, 0, 585, 608, 609, 610, 586, 593, 143, 611]), (5, [612, 144, 612, 612, 341, 0, 0, 612, 612, 613, 345, 346, 0, 614]), (6, [0, 0, 197, 615, 340, 327, 0, 616, 617, 618, 340, 340, 340, 340]), (3, [471, 471, 472, 0, 0, 0, 473, 474, 475, 476, 524, 478, 524, 524]), (3, [509, 509, 510, 0, 0, 0, 511, 512, 513, 514, 524, 527, 527, 527]), (13, [0, 154, 588, 315, 318, 319, 0, 590, 591, 592, 323, 324, 314, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4]

private def lf_0 : List (Nat × Nat) := [(389, 15482), (901, 15482), (8581, 7290), (3477, 12394), (3989, 12394), (11669, 4202), (3541, 12330), (7, 15416), (7, 15408), (7, 12320), (3541, 12842), (7, 15392), (7, 14368), (7, 12288), (897, 15486), (1017, 12294), (1009, 12294), (993, 15390), (961, 15422), (2017, 12294), (3009, 13374), (9089, 7294), (7, 15480), (7, 15472), (7, 12384), (7, 13248), (7, 13120), (7, 12864), (7, 15456), (7, 14432), (7, 12352), (3, 15484)]
private def lf_1 : List (Nat × Nat) := [(3091, 12396), (67, 15420), (131, 15484), (771, 15484), (515, 15484), (3075, 12412), (2051, 13436), (8195, 7292), (11, 15476), (99, 12300), (75, 15412), (139, 15476), (779, 15476), (523, 15476), (3083, 12404), (2059, 13428), (8203, 7284), (43, 15444), (429, 12354), (445, 12354), (171, 15444), (811, 15444), (555, 15444), (1469, 12354), (2493, 12354), (8235, 7252), (3157, 13226), (121, 13190), (113, 13190), (97, 16286), (65, 16318), (3413, 12458)]
private def lf_2 : List (Nat × Nat) := [(3669, 12458), (1121, 13190), (2113, 14270), (8193, 7294), (7, 16312), (7, 16304), (7, 13216), (7, 13184), (7, 16288), (7, 15264), (7, 16376), (7, 16368), (7, 13280), (7, 16352), (7, 15328), (3, 16380), (3091, 13292), (67, 16316), (515, 15868), (3075, 13308), (2051, 14332), (11, 16372), (99, 13196), (75, 16308), (523, 15860), (3083, 13300), (2059, 14324), (43, 16340), (555, 15828), (7, 16184), (7, 16176), (7, 13088)]
private def lf_3 : List (Nat × Nat) := [(7, 13056), (7, 16160), (7, 15136), (7, 16248), (7, 16240), (7, 13152), (7, 16224), (7, 15200), (129, 16254), (3285, 13098), (249, 13062), (241, 13062), (225, 16158), (193, 16190), (705, 15678), (1249, 13062), (2241, 14142), (8321, 7294), (3157, 13098), (121, 13062), (113, 13062), (97, 16158), (65, 16190), (577, 15678), (1121, 13062), (2113, 14142), (3, 16252), (3091, 13164), (67, 16188), (131, 16252), (515, 15740), (3075, 13180)]
private def lf_4 : List (Nat × Nat) := [(2051, 14204), (11, 16244), (99, 13068), (75, 16180), (139, 16244), (523, 15732), (3083, 13172), (2059, 14196), (43, 16212), (171, 16212), (555, 15700), (3993, 12358), (7, 12832), (3155, 13228), (99, 16284), (3139, 13244), (2115, 14268), (3485, 12354), (3155, 13100), (99, 16156), (3139, 13116), (2115, 14140), (7, 12800), (3155, 12332), (99, 15388), (3139, 12348), (2115, 13372), (107, 15380), (107, 16276), (107, 16148), (107, 15892), (3099, 12324)]
private def lf_5 : List (Nat × Nat) := [(3095, 12328), (485, 15386), (3103, 12320), (3099, 13220), (3099, 13092), (3099, 12836), (127, 12288), (3159, 12328), (103, 15384), (3163, 12324), (111, 15376), (3167, 12320), (3163, 13220), (3163, 13092), (3163, 12836), (127, 15360), (127, 14336), (3099, 12356), (3095, 12392), (3103, 12384), (3099, 13252), (3099, 13124), (3099, 12868), (3103, 12352), (11, 15472), (15, 15472), (143, 15472), (271, 15472), (527, 15472), (3087, 12400), (2063, 13424), (8207, 7280)]
private def lf_6 : List (Nat × Nat) := [(47, 15440), (437, 12362), (175, 15440), (303, 15440), (559, 15440), (1461, 12362), (2485, 12362), (8239, 7248), (23, 15456), (31, 15456), (159, 15456), (287, 15456), (543, 15456), (2079, 13408), (8223, 7264), (47, 15424), (63, 15424), (191, 15424), (319, 15424), (575, 15424), (8255, 7232), (11, 15456), (15, 15456), (143, 15456), (271, 15456), (527, 15456), (2063, 13408), (8207, 7264), (453, 15418), (3083, 12340), (71, 15416), (71, 15408)]
private def lf_7 : List (Nat × Nat) := [(71, 15392), (3083, 13236), (3083, 13108), (3083, 12852), (71, 12288), (1429, 14442), (2485, 13386), (2107, 13380), (2103, 13384), (2095, 13392), (2111, 13376), (2107, 14276), (2107, 14148), (2107, 13892), (107, 12308), (71, 12320), (107, 13204), (107, 13076), (107, 12820), (71, 14368), (47, 14400), (63, 14400), (191, 14400), (319, 14400), (575, 14400), (1087, 14400), (8255, 6208), (11, 14432), (15, 14432), (143, 14432), (271, 14432), (527, 14432)]
private def lf_8 : List (Nat × Nat) := [(8207, 6240), (1039, 14432), (1055, 14432), (1183, 14432), (1311, 14432), (1567, 14432), (9247, 6240), (2059, 13364), (2059, 14260), (2059, 14132), (2059, 13876), (993, 15388), (71, 13216), (71, 13088), (71, 12832), (961, 15420), (453, 15930), (69, 16314), (3097, 13254), (325, 15546), (577, 15806), (3137, 13246), (3, 16316), (515, 15804), (131, 15480), (131, 12384), (3103, 13248), (131, 15996), (131, 12352), (771, 15480), (3103, 13280), (3, 16188)]
private def lf_9 : List (Nat × Nat) := [(131, 16188), (515, 15676), (3103, 13152), (3103, 13120), (71, 13184), (71, 13056), (71, 12800), (3, 15420), (131, 15420), (771, 15420), (515, 15420), (1413, 12410), (1429, 12394), (1941, 12394), (9621, 4202), (1031, 12344), (1031, 12336), (1031, 12320), (1031, 14368), (1031, 12288), (27, 15396), (91, 15396), (155, 15396), (795, 15396), (539, 15396), (2075, 13348), (27, 16292), (91, 16292), (539, 15780), (2075, 14244), (27, 16164), (91, 16164)]
private def lf_10 : List (Nat × Nat) := [(155, 16164), (539, 15652), (2075, 14116), (11, 15392), (15, 15392), (79, 15392), (143, 15392), (271, 15392), (527, 15392), (501, 15370), (2063, 13344), (3079, 12336), (1055, 12320), (1055, 14368), (1055, 12288), (3091, 12332), (99, 13340), (3075, 12348), (2051, 13372), (1437, 12354), (3, 15416), (493, 15378), (99, 13336), (67, 15416), (131, 15416), (771, 15416), (515, 15416), (509, 15362), (2051, 13368), (1493, 12330), (1111, 12328), (1095, 12336)]
private def lf_11 : List (Nat × Nat) := [(1119, 12320), (1493, 12842), (1119, 14368), (123, 13316), (111, 13328), (123, 14212), (123, 14084), (123, 13828), (127, 13312), (11, 14368), (15, 14368), (79, 14368), (143, 14368), (271, 14368), (527, 14368), (501, 14346), (1031, 14392), (1043, 12332), (1027, 12348), (493, 13330), (99, 15384), (509, 13314), (2115, 13344), (3143, 12336), (119, 15368), (1107, 12332), (1091, 12348), (119, 14344), (123, 15364), (123, 16260), (123, 16132), (123, 15876)]
private def lf_12 : List (Nat × Nat) := [(2437, 13434), (1051, 14436), (2055, 13432), (2055, 13424), (2055, 12384), (1051, 15332), (1051, 15204), (1051, 14948), (2055, 13408), (2055, 12352), (1115, 14372), (2055, 13368), (2055, 13360), (2055, 12320), (1115, 15268), (1115, 15140), (1115, 14884), (2055, 13344), (2055, 12288), (107, 13332), (107, 14228), (107, 14100), (107, 13844), (1051, 14372), (1047, 12328), (2119, 13360), (1051, 15268), (1051, 15140), (1051, 14884), (2119, 13344), (2119, 13368), (123, 14340)]
private def lf_13 : List (Nat × Nat) := [(123, 15236), (123, 15108), (123, 14852), (469, 12330), (91, 12292), (87, 12328), (95, 12320), (91, 13188), (91, 13060), (91, 12804), (95, 15392), (95, 14368), (95, 12288), (3, 15472), (67, 15408), (131, 15472), (771, 15472), (515, 15472), (3075, 12336), (2051, 13424), (8195, 7264), (79, 15408), (3087, 12336), (35, 15440), (123, 12292), (111, 12304), (123, 13188), (123, 13060), (123, 12804), (2063, 13360), (2063, 12320), (2063, 12288)]
private def lf_14 : List (Nat × Nat) := [(993, 15384), (3103, 13216), (3103, 13088), (3103, 12832), (961, 15416), (127, 13184), (127, 13056), (127, 12800), (3139, 12336), (2115, 13360), (11, 15408), (15, 15408), (143, 15408), (271, 15408), (527, 15408), (8589, 7282), (429, 15442), (941, 15442), (8621, 7250), (55, 12360), (47, 16336), (47, 16208), (47, 15952)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 148 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 148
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

private def g_s1 : Graph := extend g_0 2 1

private def g_s2 : Graph := extend g_s1 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 3 (extend g_s2 13 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 8 (extend g_s2 13 7) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 13 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 15 (extend g_s3 9 6) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 15486) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7) (b := 16184) sub' (by decide)
  · exact good_sound (a := 7) (b := 16176) sub' (by decide)
  · exact good_sound (a := 7) (b := 13088) sub' (by decide)
  · exact sound deg 6 15 _ sub' cert_2
  · exact good_sound (a := 7) (b := 13184) sub' (by decide)
  · exact good_sound (a := 7) (b := 13056) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 7) (b := 16160) sub' (by decide)
  · exact good_sound (a := 7) (b := 15136) sub' (by decide)
  · exact good_sound (a := 7) (b := 13056) sub' (by decide)
  · exact good_sound (a := 7) (b := 13056) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 3541) (b := 12330) sub' (by decide)
  · exact sound deg 5 3 _ sub' cert_0
  · exact good_sound (a := 7) (b := 15416) sub' (by decide)
  · exact good_sound (a := 7) (b := 15408) sub' (by decide)
  · exact good_sound (a := 7) (b := 12320) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 8 _ sub' cert_1
  · exact node_3 deg sub'
  · exact good_sound (a := 3541) (b := 12842) sub' (by decide)
  · exact good_sound (a := 7) (b := 15392) sub' (by decide)
  · exact good_sound (a := 7) (b := 14368) sub' (by decide)
  · exact good_sound (a := 7) (b := 12288) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 24 (extend g_s1 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 33 (extend g_s1 11 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact sound deg 5 24 _ sub' cert_3
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3989) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 33 _ sub' cert_4
  · exact good_sound (a := 11669) (b := 4202) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 34 (extend g_0 2 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 2 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 39 (extend g_s4 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 6 54 (extend g_s4 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 65 (extend g_s4 11 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact sound deg 6 39 _ sub' cert_6
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact sound deg 6 54 _ sub' cert_7
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3989) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 65 _ sub' cert_8
  · exact good_sound (a := 11669) (b := 4202) sub' (by decide)

private def g_s5 : Graph := extend g_0 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 67 (extend g_s5 11 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 85 (extend g_s5 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 103 (extend g_s5 11 12) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact sound deg 4 67 _ sub' cert_9
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact sound deg 4 85 _ sub' cert_10
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3989) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 103 _ sub' cert_11
  · exact good_sound (a := 11669) (b := 4202) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 5 104 (extend g_0 2 11) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_0 2 12

private def g_s7 : Graph := extend g_s6 11 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 3 120 (extend g_s7 6 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 123 (extend g_s7 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 133 (extend g_s7 6 11) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3099) (b := 12356) sub' (by decide)
  · exact good_sound (a := 3095) (b := 12392) sub' (by decide)
  · exact sound deg 3 120 _ sub' cert_13
  · exact good_sound (a := 3103) (b := 12384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3099) (b := 13252) sub' (by decide)
  · exact good_sound (a := 3099) (b := 13124) sub' (by decide)
  · exact good_sound (a := 3099) (b := 12868) sub' (by decide)
  · exact sound deg 6 123 _ sub' cert_14
  · exact sound deg 4 133 _ sub' cert_15
  · exact good_sound (a := 3103) (b := 12352) sub' (by decide)
  · exact good_sound (a := 3103) (b := 12352) sub' (by decide)

private def g_s8 : Graph := extend g_s6 11 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 138 (extend g_s8 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 139 (extend g_s8 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 140 (extend g_s8 9 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 897) (b := 15486) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3993) (b := 12358) sub' (by decide)
  · exact good_sound (a := 3993) (b := 12358) sub' (by decide)
  · exact sound deg 2 138 _ sub' cert_16
  · exact sound deg 2 139 _ sub' cert_17
  · exact good_sound (a := 897) (b := 15486) sub' (by decide)
  · exact good_sound (a := 897) (b := 15486) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3993) (b := 12358) sub' (by decide)
  · exact good_sound (a := 3993) (b := 12358) sub' (by decide)
  · exact sound deg 6 140 _ sub' cert_18
  · exact good_sound (a := 9089) (b := 7294) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 147 (extend g_s6 11 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3989) (b := 12394) sub' (by decide)
  · exact good_sound (a := 3477) (b := 12394) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 147 _ sub' cert_19
  · exact good_sound (a := 11669) (b := 4202) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 389) (b := 15482) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 3 34 _ sub' cert_5
  · exact node_4 deg sub'
  · exact good_sound (a := 389) (b := 15482) sub' (by decide)
  · exact good_sound (a := 389) (b := 15482) sub' (by decide)
  · exact good_sound (a := 901) (b := 15482) sub' (by decide)
  · exact node_5 deg sub'
  · exact sound deg 5 104 _ sub' cert_12
  · exact node_6 deg sub'
  · exact good_sound (a := 8581) (b := 7290) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29808

theorem PEqualNP.Outside.L_lib_29808 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 4], [4, 5], [5, 10], [6, 12], [0, 1], [1, 8], [2, 9], [1, 2], [5, 11], [5, 6], [6, 13], [0, 6]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29808.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
