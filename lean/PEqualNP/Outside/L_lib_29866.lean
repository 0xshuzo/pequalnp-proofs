import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29866

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 6], [2, 3], [3, 4], [4, 7], [7, 8], [0, 6], [1, 2], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [5, 13], [0, 5]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 6 ∧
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
  a.testBit 5 && b.testBit 6 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 1, 192, 72, 193, 0, 0, 95, 194, 135, 195, 160, 196, 191]), (2, [197, 2, 0, 0, 0, 10, 198, 199, 69, 200, 70, 201, 71, 202]), (0, [0, 0, 3, 203, 204, 205, 0, 206, 207, 208, 209, 210, 211, 212]), (6, [213, 0, 0, 214, 215, 4, 0, 216, 217, 218, 219, 220, 221, 222]), (1, [5, 0, 0, 0, 223, 224, 225, 6, 226, 7, 227, 8, 228, 9]), (13, [0, 229, 230, 230, 230, 0, 230, 230, 230, 230, 230, 230, 230, 0]), (3, [231, 232, 233, 0, 0, 234, 233, 0, 235, 236, 237, 238, 239, 240]), (7, [241, 242, 243, 243, 243, 244, 243, 0, 0, 0, 245, 246, 247, 248]), (9, [249, 250, 251, 251, 251, 252, 251, 251, 251, 0, 0, 0, 253, 254]), (11, [255, 256, 257, 257, 257, 258, 257, 257, 257, 257, 257, 0, 0, 0]), (4, [259, 11, 260, 18, 0, 20, 260, 0, 0, 261, 67, 262, 68, 263]), (0, [0, 0, 264, 265, 12, 266, 0, 267, 268, 269, 270, 271, 272, 273]), (6, [215, 0, 0, 214, 215, 13, 0, 215, 215, 215, 215, 215, 215, 215]), (3, [14, 274, 274, 0, 0, 234, 274, 0, 235, 15, 237, 16, 239, 17]), (13, [0, 275, 276, 275, 276, 0, 276, 276, 276, 276, 276, 276, 276, 0]), (7, [277, 278, 279, 278, 279, 244, 279, 0, 0, 0, 245, 280, 247, 281]), (9, [282, 283, 284, 283, 284, 252, 284, 284, 284, 0, 0, 0, 253, 285]), (11, [286, 287, 288, 287, 288, 258, 288, 288, 288, 288, 288, 0, 0, 0]), (1, [289, 0, 0, 0, 223, 224, 19, 290, 291, 292, 293, 294, 295, 296]), (0, [0, 0, 264, 297, 297, 266, 0, 267, 268, 269, 270, 271, 272, 273]), (8, [298, 21, 299, 27, 299, 29, 299, 62, 0, 0, 0, 300, 66, 301]), (0, [0, 0, 302, 303, 304, 305, 0, 306, 22, 307, 308, 309, 310, 311]), (6, [217, 0, 0, 214, 215, 23, 0, 216, 217, 217, 217, 217, 217, 217]), (7, [24, 312, 312, 312, 312, 244, 312, 0, 0, 0, 245, 25, 247, 26]), (13, [0, 313, 314, 313, 314, 0, 314, 313, 314, 314, 314, 314, 314, 0]), (9, [315, 316, 317, 316, 317, 252, 317, 316, 317, 0, 0, 0, 253, 318]), (11, [319, 320, 321, 320, 321, 258, 321, 320, 321, 321, 321, 0, 0, 0]), (1, [322, 0, 0, 0, 323, 224, 28, 324, 226, 325, 326, 327, 328, 329]), (0, [0, 0, 302, 297, 304, 305, 0, 330, 331, 307, 308, 309, 310, 311]), (6, [213, 0, 0, 214, 215, 30, 0, 216, 217, 218, 219, 220, 221, 222]), (10, [332, 31, 333, 35, 333, 37, 333, 55, 333, 58, 0, 0, 0, 334]), (0, [0, 0, 335, 336, 337, 338, 0, 339, 340, 341, 32, 342, 343, 344])]
private def br_1 : List (Nat × List Nat) := [(9, [33, 345, 345, 345, 345, 252, 345, 345, 345, 0, 0, 0, 253, 34]), (13, [0, 346, 347, 346, 347, 0, 347, 346, 347, 346, 347, 347, 347, 0]), (11, [348, 349, 350, 349, 350, 258, 350, 349, 350, 349, 350, 0, 0, 0]), (1, [351, 0, 0, 0, 352, 224, 36, 353, 354, 355, 227, 356, 357, 358]), (0, [0, 0, 335, 297, 337, 338, 0, 359, 340, 360, 361, 342, 343, 344]), (12, [362, 38, 363, 41, 363, 0, 363, 43, 363, 46, 363, 50, 0, 0]), (0, [0, 0, 364, 365, 366, 367, 0, 368, 369, 370, 371, 372, 39, 373]), (11, [40, 374, 374, 374, 374, 258, 374, 374, 374, 374, 374, 0, 0, 0]), (13, [0, 375, 375, 375, 375, 0, 375, 375, 375, 375, 375, 375, 376, 0]), (1, [377, 0, 0, 0, 378, 224, 42, 379, 380, 381, 382, 383, 228, 384]), (0, [0, 0, 364, 297, 366, 367, 0, 359, 369, 385, 371, 386, 387, 373]), (1, [377, 0, 0, 0, 378, 224, 44, 45, 380, 381, 382, 383, 228, 384]), (0, [0, 0, 364, 297, 366, 367, 0, 359, 369, 385, 371, 386, 387, 373]), (3, [388, 388, 389, 0, 0, 388, 389, 0, 390, 391, 392, 393, 239, 394]), (1, [377, 0, 0, 0, 378, 224, 47, 48, 380, 49, 382, 383, 228, 384]), (0, [0, 0, 364, 297, 366, 367, 0, 359, 369, 385, 371, 386, 387, 373]), (3, [388, 388, 389, 0, 0, 388, 389, 0, 390, 395, 392, 393, 395, 394]), (7, [396, 396, 397, 396, 397, 396, 397, 0, 0, 0, 398, 399, 247, 400]), (1, [377, 0, 0, 0, 378, 224, 51, 52, 380, 53, 382, 54, 228, 384]), (0, [0, 0, 364, 297, 366, 367, 0, 359, 369, 385, 371, 386, 387, 373]), (3, [388, 388, 389, 0, 0, 388, 389, 0, 390, 395, 392, 401, 401, 394]), (7, [396, 396, 397, 396, 397, 396, 397, 0, 0, 0, 398, 402, 402, 400]), (9, [403, 403, 251, 403, 251, 403, 251, 403, 251, 0, 0, 0, 253, 404]), (1, [351, 0, 0, 0, 352, 224, 56, 57, 354, 355, 227, 356, 357, 358]), (0, [0, 0, 335, 297, 337, 338, 0, 359, 340, 405, 361, 342, 343, 344]), (3, [406, 406, 389, 0, 0, 406, 389, 0, 407, 408, 237, 409, 410, 411]), (1, [351, 0, 0, 0, 352, 224, 59, 60, 354, 61, 227, 356, 357, 358]), (0, [0, 0, 335, 297, 337, 338, 0, 359, 340, 385, 385, 342, 343, 344]), (3, [406, 406, 389, 0, 0, 406, 389, 0, 407, 412, 412, 409, 410, 411]), (7, [413, 413, 397, 413, 397, 413, 397, 0, 0, 0, 245, 414, 415, 416]), (6, [213, 0, 0, 417, 418, 63, 0, 419, 419, 218, 219, 220, 221, 222]), (1, [322, 0, 0, 0, 323, 224, 64, 65, 226, 325, 326, 327, 328, 329])]
private def br_2 : List (Nat × List Nat) := [(0, [0, 0, 302, 297, 304, 305, 0, 359, 359, 307, 308, 309, 310, 311]), (3, [420, 420, 389, 0, 0, 420, 389, 0, 235, 421, 422, 423, 424, 425]), (10, [332, 426, 333, 426, 333, 426, 333, 426, 333, 426, 0, 0, 0, 334]), (8, [298, 427, 299, 427, 299, 427, 299, 427, 0, 0, 0, 300, 428, 301]), (10, [332, 429, 333, 429, 333, 429, 333, 429, 333, 430, 0, 0, 0, 334]), (4, [259, 431, 260, 431, 0, 431, 260, 0, 0, 261, 432, 262, 433, 263]), (8, [298, 434, 299, 434, 299, 434, 299, 435, 0, 0, 0, 300, 436, 301]), (10, [332, 437, 333, 437, 333, 437, 333, 437, 333, 438, 0, 0, 0, 334]), (2, [439, 440, 0, 0, 0, 73, 198, 441, 92, 442, 93, 443, 94, 444]), (4, [445, 446, 260, 74, 0, 87, 260, 0, 0, 447, 90, 448, 91, 449]), (1, [289, 0, 0, 0, 75, 289, 450, 290, 291, 292, 293, 294, 295, 296]), (6, [451, 0, 0, 452, 452, 76, 0, 453, 454, 455, 456, 457, 458, 459]), (0, [0, 0, 264, 77, 82, 266, 0, 267, 268, 269, 270, 271, 272, 273]), (3, [78, 234, 460, 0, 0, 461, 460, 0, 462, 79, 463, 80, 464, 81]), (13, [0, 465, 465, 466, 465, 0, 465, 465, 465, 465, 465, 465, 465, 0]), (7, [467, 468, 279, 469, 279, 470, 279, 0, 0, 0, 471, 472, 473, 474]), (9, [475, 476, 284, 477, 284, 478, 284, 284, 284, 0, 0, 0, 479, 480]), (11, [481, 482, 288, 483, 288, 484, 288, 288, 288, 288, 288, 0, 0, 0]), (3, [83, 274, 460, 0, 0, 461, 460, 0, 462, 84, 463, 85, 464, 86]), (13, [0, 275, 276, 466, 276, 0, 276, 276, 276, 276, 276, 276, 276, 0]), (7, [467, 278, 279, 469, 279, 470, 279, 0, 0, 0, 471, 472, 473, 474]), (9, [475, 283, 284, 477, 284, 478, 284, 284, 284, 0, 0, 0, 479, 480]), (11, [481, 287, 288, 483, 288, 484, 288, 288, 288, 288, 288, 0, 0, 0]), (1, [485, 0, 0, 0, 88, 89, 450, 486, 487, 488, 489, 490, 491, 492]), (12, [493, 494, 378, 378, 363, 0, 378, 378, 378, 378, 378, 378, 0, 0]), (12, [493, 494, 377, 377, 377, 0, 377, 377, 377, 377, 377, 377, 0, 0]), (8, [495, 427, 299, 496, 299, 496, 299, 496, 0, 0, 0, 497, 498, 499]), (10, [500, 430, 333, 501, 333, 501, 333, 501, 333, 502, 0, 0, 0, 503]), (4, [445, 431, 260, 504, 0, 504, 260, 0, 0, 447, 505, 448, 506, 449]), (8, [495, 435, 299, 507, 299, 507, 299, 508, 0, 0, 0, 497, 509, 499]), (10, [500, 438, 333, 510, 333, 510, 333, 510, 333, 511, 0, 0, 0, 503]), (4, [512, 513, 260, 513, 0, 96, 260, 0, 0, 514, 133, 515, 134, 516])]
private def br_3 : List (Nat × List Nat) := [(10, [517, 518, 333, 518, 333, 97, 333, 104, 333, 128, 0, 0, 0, 519]), (8, [520, 521, 522, 521, 522, 98, 522, 101, 0, 0, 0, 523, 524, 525]), (3, [526, 527, 527, 0, 0, 99, 527, 0, 100, 528, 529, 530, 531, 532]), (12, [533, 534, 388, 534, 388, 0, 388, 388, 388, 388, 388, 388, 0, 0]), (12, [533, 534, 390, 534, 390, 0, 390, 390, 363, 390, 390, 390, 0, 0]), (2, [535, 536, 0, 0, 0, 102, 537, 538, 538, 539, 540, 541, 542, 543]), (3, [420, 420, 527, 0, 0, 420, 527, 0, 103, 544, 545, 423, 424, 425]), (12, [533, 534, 363, 534, 363, 0, 363, 546, 363, 546, 363, 546, 0, 0]), (3, [406, 406, 547, 0, 0, 406, 547, 0, 105, 408, 127, 409, 410, 411]), (8, [407, 407, 522, 407, 522, 407, 522, 106, 0, 0, 0, 548, 549, 550]), (2, [535, 536, 0, 0, 0, 107, 537, 551, 551, 551, 551, 541, 542, 543]), (6, [552, 0, 0, 553, 554, 108, 0, 555, 555, 555, 555, 556, 557, 558]), (1, [351, 0, 0, 0, 352, 351, 559, 109, 118, 325, 326, 356, 357, 358]), (0, [0, 0, 335, 560, 337, 338, 0, 110, 114, 307, 308, 342, 343, 344]), (7, [111, 561, 562, 470, 562, 563, 562, 0, 0, 0, 564, 112, 565, 113]), (13, [0, 566, 566, 566, 566, 0, 566, 567, 566, 566, 566, 566, 566, 0]), (9, [568, 569, 317, 570, 317, 571, 317, 572, 317, 0, 0, 0, 573, 574]), (11, [575, 576, 321, 577, 321, 578, 321, 579, 321, 321, 321, 0, 0, 0]), (7, [115, 312, 562, 312, 562, 563, 562, 0, 0, 0, 564, 116, 565, 117]), (13, [0, 313, 580, 580, 580, 0, 580, 567, 580, 580, 580, 580, 580, 0]), (9, [568, 316, 317, 570, 317, 571, 317, 572, 317, 0, 0, 0, 573, 574]), (11, [575, 320, 321, 577, 321, 578, 321, 579, 321, 321, 321, 0, 0, 0]), (0, [0, 0, 335, 560, 337, 338, 0, 119, 123, 307, 308, 342, 343, 344]), (7, [120, 244, 562, 581, 562, 563, 562, 0, 0, 0, 564, 121, 565, 122]), (13, [0, 566, 566, 566, 566, 0, 566, 567, 566, 566, 566, 566, 566, 0]), (9, [568, 569, 317, 582, 317, 571, 317, 572, 317, 0, 0, 0, 573, 574]), (11, [575, 576, 321, 583, 321, 578, 321, 579, 321, 321, 321, 0, 0, 0]), (7, [124, 312, 562, 581, 562, 563, 562, 0, 0, 0, 564, 125, 565, 126]), (13, [0, 313, 314, 584, 314, 0, 314, 567, 314, 314, 314, 314, 314, 0]), (9, [568, 316, 317, 582, 317, 571, 317, 572, 317, 0, 0, 0, 573, 574]), (11, [575, 320, 321, 583, 321, 578, 321, 579, 321, 321, 321, 0, 0, 0]), (8, [520, 521, 522, 521, 522, 529, 522, 422, 0, 0, 0, 523, 585, 525])]
private def br_4 : List (Nat × List Nat) := [(2, [586, 587, 0, 0, 0, 129, 537, 551, 588, 589, 589, 590, 591, 592]), (6, [593, 0, 0, 553, 554, 130, 0, 555, 594, 595, 595, 596, 597, 598]), (3, [406, 406, 599, 0, 0, 406, 599, 0, 131, 600, 132, 409, 410, 411]), (7, [413, 413, 601, 413, 601, 563, 601, 0, 0, 0, 602, 414, 415, 416]), (7, [413, 413, 603, 413, 603, 563, 603, 0, 0, 0, 602, 414, 415, 416]), (8, [604, 427, 299, 496, 299, 605, 299, 605, 0, 0, 0, 606, 607, 608]), (10, [517, 430, 333, 502, 333, 609, 333, 609, 333, 610, 0, 0, 0, 519]), (10, [611, 612, 333, 612, 333, 136, 333, 612, 333, 140, 0, 0, 0, 613]), (8, [614, 615, 522, 615, 522, 137, 522, 615, 0, 0, 0, 616, 617, 618]), (7, [619, 620, 620, 620, 620, 138, 620, 0, 0, 0, 139, 621, 622, 623]), (12, [624, 625, 396, 625, 396, 0, 396, 625, 396, 396, 396, 396, 0, 0]), (12, [624, 625, 398, 625, 398, 0, 398, 625, 398, 398, 363, 398, 0, 0]), (7, [413, 413, 620, 413, 620, 413, 620, 0, 0, 0, 141, 414, 415, 416]), (9, [142, 252, 626, 478, 626, 627, 626, 571, 626, 0, 0, 0, 628, 159]), (11, [143, 258, 629, 484, 629, 630, 629, 578, 629, 631, 629, 0, 0, 0]), (8, [614, 615, 632, 615, 632, 144, 632, 615, 0, 0, 0, 616, 617, 618]), (4, [633, 634, 635, 634, 0, 145, 635, 0, 0, 636, 636, 637, 638, 639]), (2, [640, 641, 0, 0, 0, 146, 537, 551, 588, 589, 589, 642, 643, 644]), (6, [645, 0, 0, 553, 554, 147, 0, 555, 594, 595, 595, 646, 647, 648]), (12, [624, 625, 403, 625, 403, 0, 403, 625, 403, 148, 403, 403, 0, 0]), (3, [388, 388, 649, 0, 0, 388, 649, 0, 390, 149, 154, 650, 410, 394]), (1, [377, 0, 0, 0, 378, 377, 651, 395, 380, 150, 152, 652, 357, 384]), (13, [0, 151, 653, 653, 653, 0, 653, 653, 653, 654, 653, 653, 653, 0]), (0, [0, 0, 655, 656, 657, 658, 0, 659, 660, 661, 346, 662, 375, 373]), (13, [0, 153, 663, 664, 663, 0, 663, 663, 663, 654, 663, 663, 663, 0]), (0, [0, 0, 655, 656, 657, 658, 0, 659, 660, 661, 346, 662, 375, 373]), (1, [377, 0, 0, 0, 378, 377, 651, 395, 380, 155, 157, 652, 357, 384]), (13, [0, 156, 653, 653, 653, 0, 653, 653, 653, 654, 653, 653, 653, 0]), (0, [0, 0, 655, 656, 657, 658, 0, 659, 660, 661, 346, 662, 375, 373]), (13, [0, 158, 347, 664, 347, 0, 347, 665, 347, 654, 347, 347, 347, 0]), (0, [0, 0, 655, 656, 657, 658, 0, 659, 660, 661, 346, 662, 375, 373]), (11, [666, 667, 350, 667, 350, 630, 350, 667, 350, 631, 350, 0, 0, 0])]
private def br_5 : List (Nat × List Nat) := [(12, [668, 669, 363, 669, 363, 0, 363, 669, 363, 669, 363, 161, 0, 0]), (10, [670, 671, 333, 671, 333, 162, 333, 671, 333, 671, 0, 0, 0, 672]), (9, [403, 403, 673, 403, 673, 403, 673, 403, 673, 0, 0, 0, 163, 404]), (11, [164, 258, 674, 484, 674, 675, 674, 578, 674, 630, 674, 0, 0, 0]), (8, [676, 677, 522, 677, 522, 165, 522, 677, 0, 0, 0, 678, 678, 679]), (4, [680, 681, 635, 681, 0, 166, 635, 0, 0, 682, 683, 684, 684, 685]), (2, [686, 687, 0, 0, 0, 167, 537, 688, 689, 690, 691, 692, 692, 693]), (6, [694, 0, 0, 695, 696, 168, 0, 697, 698, 699, 700, 701, 701, 702]), (7, [396, 396, 703, 396, 703, 396, 703, 0, 0, 0, 398, 169, 180, 400]), (3, [388, 388, 704, 0, 0, 388, 704, 0, 390, 705, 392, 170, 175, 394]), (1, [377, 0, 0, 0, 378, 377, 706, 401, 380, 402, 382, 171, 173, 384]), (13, [0, 172, 707, 707, 707, 0, 707, 707, 707, 707, 707, 708, 707, 0]), (0, [0, 0, 655, 709, 657, 658, 0, 710, 660, 711, 712, 662, 375, 373]), (13, [0, 174, 713, 713, 713, 0, 713, 713, 713, 713, 713, 713, 714, 0]), (0, [0, 0, 655, 709, 657, 658, 0, 710, 660, 711, 712, 662, 375, 373]), (1, [377, 0, 0, 0, 378, 377, 706, 401, 380, 402, 382, 176, 178, 384]), (13, [0, 177, 707, 707, 707, 0, 707, 707, 707, 707, 707, 715, 707, 0]), (0, [0, 0, 655, 709, 657, 658, 0, 710, 660, 711, 712, 662, 375, 373]), (13, [0, 179, 713, 713, 713, 0, 713, 713, 713, 713, 713, 713, 716, 0]), (0, [0, 0, 655, 709, 657, 658, 0, 710, 660, 711, 712, 662, 375, 373]), (3, [388, 388, 704, 0, 0, 388, 704, 0, 390, 705, 392, 181, 186, 394]), (1, [377, 0, 0, 0, 378, 377, 706, 401, 380, 402, 382, 182, 184, 384]), (13, [0, 183, 707, 707, 707, 0, 707, 707, 707, 707, 707, 717, 707, 0]), (0, [0, 0, 655, 709, 657, 658, 0, 710, 660, 711, 712, 662, 375, 373]), (13, [0, 185, 713, 713, 713, 0, 713, 713, 713, 713, 713, 713, 714, 0]), (0, [0, 0, 655, 709, 657, 658, 0, 710, 660, 711, 712, 662, 375, 373]), (1, [377, 0, 0, 0, 378, 377, 706, 401, 380, 402, 382, 187, 189, 384]), (13, [0, 188, 707, 707, 707, 0, 707, 707, 707, 707, 707, 715, 707, 0]), (0, [0, 0, 655, 709, 657, 658, 0, 710, 660, 711, 712, 662, 375, 373]), (13, [0, 190, 713, 713, 713, 0, 713, 713, 713, 713, 713, 713, 376, 0]), (0, [0, 0, 655, 709, 657, 658, 0, 710, 660, 711, 712, 662, 375, 373]), (12, [718, 719, 719, 719, 719, 0, 719, 719, 719, 719, 719, 719, 0, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(5428, 10955), (5424, 10959), (5408, 10975), (5152, 11231), (4128, 12255), (6074, 69), (6075, 68), (5434, 10949), (5562, 10821), (6074, 10309), (6074, 8261), (6073, 70), (6065, 70), (33, 70), (6049, 70), (5921, 70), (5665, 70), (5153, 70), (6177, 70), (4129, 70), (8225, 70), (38, 65), (38, 16345), (38, 16337), (38, 16321), (38, 16193), (38, 15937), (38, 15425), (38, 14401), (38, 12353), (38, 8257), (5426, 10957)]
private def lf_1 : List (Nat × Nat) := [(34, 16349), (6077, 66), (5410, 10973), (5154, 11229), (4130, 12253), (5429, 10954), (35, 16348), (6050, 77), (6069, 74), (6051, 76), (42, 16341), (5418, 10965), (5538, 10829), (5162, 11221), (6050, 10317), (4138, 12245), (6050, 8269), (5666, 221), (5941, 202), (5667, 220), (170, 16213), (5290, 11093), (5666, 10461), (4266, 12117), (5666, 8413), (6178, 989), (5429, 714), (6179, 988), (682, 15701), (4778, 11605), (6178, 9181), (8226, 4061)]
private def lf_2 : List (Nat × Nat) := [(5429, 2762), (8227, 4060), (2730, 13653), (6058, 85), (6059, 84), (5546, 10837), (6058, 10325), (6058, 8277), (37, 90), (6057, 86), (33, 94), (6049, 94), (5921, 94), (5665, 94), (5153, 94), (6177, 94), (4129, 94), (8225, 94), (6065, 78), (5425, 10958), (43, 16340), (5674, 213), (5937, 206), (5675, 212), (5674, 10453), (5674, 8405), (6186, 981), (5425, 718), (6187, 980), (6186, 9173), (8234, 4053), (5425, 2766)]
private def lf_3 : List (Nat × Nat) := [(8235, 4052), (35, 92), (6051, 92), (5923, 92), (5667, 92), (5155, 92), (6179, 92), (4131, 92), (8227, 92), (57, 66), (5802, 341), (5803, 340), (5802, 10581), (5802, 8533), (37, 474), (5801, 342), (49, 462), (33, 478), (5793, 350), (5665, 478), (5153, 478), (6177, 478), (4129, 478), (8225, 478), (5921, 222), (5409, 10974), (171, 16212), (6314, 853), (5409, 734), (6315, 852), (6314, 9045), (8362, 3925)]
private def lf_4 : List (Nat × Nat) := [(5409, 2782), (8363, 3924), (35, 476), (51, 460), (5795, 348), (5667, 476), (5155, 476), (6179, 476), (4131, 476), (8227, 476), (425, 66), (313, 66), (6826, 1365), (6827, 1364), (6826, 9557), (37, 2010), (6825, 1366), (49, 1998), (33, 2014), (6817, 1374), (289, 1758), (6689, 1502), (6177, 2014), (4129, 2014), (8225, 2014), (5153, 990), (5153, 11230), (683, 15700), (8874, 3413), (5153, 3038), (8875, 3412), (35, 2012)]
private def lf_5 : List (Nat × Nat) := [(51, 1996), (6819, 1372), (291, 1756), (6691, 1500), (6179, 2012), (4131, 2012), (8227, 2012), (417, 66), (5665, 66), (5153, 66), (10922, 5461), (10923, 5460), (37, 8154), (10921, 5462), (49, 8142), (33, 8158), (10913, 5470), (289, 7902), (10785, 5598), (1057, 7134), (10273, 6110), (8225, 8158), (4129, 4062), (4129, 12254), (2731, 13652), (35, 8156), (51, 8140), (10915, 5468), (291, 7900), (10787, 5596), (1059, 7132), (10275, 6108)]
private def lf_6 : List (Nat × Nat) := [(8227, 8156), (1569, 66), (6177, 66), (4129, 66), (43, 8148), (419, 76), (299, 7892), (10795, 5588), (1067, 7124), (10283, 6100), (8235, 8148), (419, 7756), (171, 8020), (1571, 220), (1195, 6996), (10411, 5972), (8363, 8020), (419, 6220), (1571, 6364), (683, 7508), (8875, 7508), (1697, 66), (43, 2004), (299, 1748), (6699, 1492), (6187, 2004), (4139, 2004), (8235, 2004), (419, 1612), (171, 1876), (6315, 1876), (4267, 1876)]
private def lf_7 : List (Nat × Nat) := [(8363, 1876), (39, 472), (39, 464), (39, 448), (43, 468), (5675, 468), (5163, 468), (6187, 468), (4139, 468), (8235, 468), (1706, 12629), (426, 15445), (4522, 11349), (1450, 12373), (1962, 12373), (58, 16197), (5178, 11077), (4154, 12101), (314, 15429), (442, 15429), (4538, 11333), (1466, 12357), (1978, 12357), (6072, 71), (6072, 70), (5432, 10951), (5560, 10823), (6072, 10311), (6072, 8263), (6056, 87), (6056, 86), (5544, 10839)]
private def lf_8 : List (Nat × Nat) := [(6056, 10327), (6056, 8279), (56, 66), (56, 65), (39, 88), (56, 16321), (56, 16193), (56, 15937), (56, 15425), (56, 14401), (56, 12353), (56, 8257), (6067, 76), (40, 16343), (5416, 10967), (5160, 11223), (4136, 12247), (41, 16342), (5427, 10956), (5672, 215), (5673, 214), (5939, 204), (168, 16215), (5288, 11095), (5672, 10455), (4264, 12119), (5672, 8407), (6184, 983), (6185, 982), (5427, 716), (680, 15703), (4776, 11607)]
private def lf_9 : List (Nat × Nat) := [(6184, 9175), (8232, 4055), (8233, 4054), (5427, 2764), (2728, 13655), (56, 67), (56, 16323), (56, 16195), (56, 15939), (56, 15427), (56, 14403), (56, 12355), (56, 8259), (10920, 5463), (10920, 5462), (5800, 343), (424, 15447), (5800, 10583), (4520, 11351), (5800, 8535), (6824, 1367), (1448, 12375), (1960, 12375), (6824, 9559), (56, 16199), (5176, 11079), (4152, 12103), (312, 15431), (440, 15431), (4536, 11335), (1464, 12359), (1976, 12359)]
private def lf_10 : List (Nat × Nat) := [(6048, 95), (6048, 94), (5536, 10847), (6048, 10335), (6048, 8287), (6816, 1375), (6816, 1374), (6816, 9567), (1696, 351), (1696, 350), (1707, 340), (1696, 14687), (1696, 12639), (1696, 8543), (416, 79), (416, 78), (416, 15951), (416, 15439), (416, 14415), (416, 12367), (416, 8271), (10912, 5471), (10912, 5470), (416, 71), (416, 70), (59, 68), (59, 452), (416, 15943), (416, 15431), (416, 14407), (416, 12359), (416, 8263)]
private def lf_11 : List (Nat × Nat) := [(1579, 468), (1067, 468), (1323, 6868), (1440, 78), (6443, 1748), (4395, 1748), (8491, 1748), (59, 1988), (416, 65), (39, 2008), (39, 2000), (39, 1984), (416, 14401), (416, 12353), (416, 8257), (416, 66), (57, 1986), (162, 16221), (5931, 212), (160, 16223), (6955, 1236), (4256, 12127), (161, 16222), (5419, 10964), (6304, 863), (6305, 862), (6307, 860), (672, 15711), (5419, 724), (4768, 11615), (6304, 9055), (8352, 3935)]
private def lf_12 : List (Nat × Nat) := [(8353, 3934), (8355, 3932), (2720, 13663), (5419, 2772), (163, 16220), (5923, 220), (5411, 732), (5411, 2780), (5411, 10972), (4512, 11343), (1952, 71), (1952, 70), (59, 1860), (59, 1604), (1952, 14407), (1952, 12359), (1952, 8263), (1952, 65), (39, 1856), (39, 1600), (1952, 14401), (1952, 12353), (1952, 8257), (1952, 78), (5536, 10831), (1835, 212), (5280, 11103), (1579, 212), (5792, 351), (416, 15455), (5792, 10591), (4512, 11359)]
private def lf_13 : List (Nat × Nat) := [(5792, 8543), (1440, 12383), (1952, 12383), (6688, 1503), (6688, 1502), (6688, 9695), (1568, 479), (1568, 478), (1568, 14815), (1568, 12767), (1568, 8671), (1568, 223), (1568, 222), (1568, 14559), (1568, 12511), (1568, 8415), (10784, 5599), (10784, 5598), (5291, 852), (544, 15839), (4640, 11743), (683, 3412), (2592, 13791), (5291, 2900), (683, 340), (1568, 95), (1568, 94), (427, 84), (427, 1620), (1568, 14431), (1568, 12383), (1568, 8287)]
private def lf_14 : List (Nat × Nat) := [(1568, 71), (1568, 70), (1568, 14407), (1568, 12359), (1568, 8263), (1568, 65), (1568, 14401), (1568, 12353), (1568, 8257), (1568, 78), (2091, 6100), (1568, 66), (2083, 6108), (547, 15836), (5291, 11092), (37, 16346), (57, 15938), (49, 16334), (33, 16350), (417, 15950), (289, 16094), (545, 15838), (2081, 14302), (555, 15828), (5155, 11228), (5163, 11220), (8736, 3551), (8736, 3550), (10272, 6111), (10272, 6110), (6176, 2015), (6176, 2014)]
private def lf_15 : List (Nat × Nat) := [(6176, 10207), (6176, 990), (4779, 3412), (2080, 14303), (6176, 479), (6176, 478), (1707, 6484), (6176, 8671), (6176, 95), (6176, 94), (427, 7764), (427, 7252), (427, 6228), (6176, 8287), (6176, 71), (6176, 70), (59, 8132), (59, 8004), (59, 7748), (59, 7236), (59, 6212), (6176, 8263), (6176, 65), (39, 8152), (39, 8144), (39, 8128), (39, 8000), (39, 7744), (39, 7232), (39, 6208), (6176, 8257), (6176, 222)]
private def lf_16 : List (Nat × Nat) := [(6176, 78), (1579, 6356), (6176, 66), (2083, 14300), (4779, 11604), (57, 14402), (417, 14414), (1569, 14558), (1057, 15326), (4131, 12252), (2091, 14292), (4139, 12244), (2219, 14164), (4267, 12116), (8224, 8159), (8224, 8158)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 192 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 192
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

private def g_s1 : Graph := extend g_0 5 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 2 (extend g_s1 2 1) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_s1 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 11 (extend g_s2 4 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 18 (extend g_s2 4 3) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 4 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 21 (extend g_s3 8 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 3 27 (extend g_s3 8 3) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 8 5

private def g_s5 : Graph := extend g_s4 6 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 31 (extend g_s5 10 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 35 (extend g_s5 10 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 37 (extend g_s5 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 55 (extend g_s5 10 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 58 (extend g_s5 10 9) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6826) (b := 1365) sub' (by decide)
  · exact sound deg 4 31 _ sub' cert_5
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact sound deg 3 35 _ sub' cert_6
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact sound deg 5 37 _ sub' cert_7
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact sound deg 3 55 _ sub' cert_8
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact sound deg 3 58 _ sub' cert_9
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6826) (b := 9557) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 38) (b := 65) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 38) (b := 16345) sub' (by decide)
  · exact good_sound (a := 38) (b := 16337) sub' (by decide)
  · exact node_5 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 38) (b := 16321) sub' (by decide)
  · exact good_sound (a := 38) (b := 16193) sub' (by decide)
  · exact good_sound (a := 38) (b := 15937) sub' (by decide)
  · exact good_sound (a := 38) (b := 15425) sub' (by decide)
  · exact good_sound (a := 38) (b := 14401) sub' (by decide)
  · exact good_sound (a := 38) (b := 12353) sub' (by decide)
  · exact good_sound (a := 38) (b := 8257) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 62 (extend g_s3 8 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 66 (extend g_s3 8 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5802) (b := 341) sub' (by decide)
  · exact sound deg 5 21 _ sub' cert_3
  · exact good_sound (a := 5803) (b := 340) sub' (by decide)
  · exact sound deg 3 27 _ sub' cert_4
  · exact good_sound (a := 5803) (b := 340) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 5803) (b := 340) sub' (by decide)
  · exact sound deg 4 62 _ sub' cert_10
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5802) (b := 10581) sub' (by decide)
  · exact sound deg 2 66 _ sub' cert_11
  · exact good_sound (a := 5802) (b := 8533) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 67 (extend g_s2 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 68 (extend g_s2 4 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6058) (b := 85) sub' (by decide)
  · exact sound deg 5 11 _ sub' cert_1
  · exact good_sound (a := 6059) (b := 84) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_2
  · exact absurd rfl hne
  · exact node_3 deg sub'
  · exact good_sound (a := 6059) (b := 84) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5546) (b := 10837) sub' (by decide)
  · exact sound deg 2 67 _ sub' cert_12
  · exact good_sound (a := 6058) (b := 10325) sub' (by decide)
  · exact sound deg 2 68 _ sub' cert_13
  · exact good_sound (a := 6058) (b := 8277) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 69 (extend g_s1 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 70 (extend g_s1 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 71 (extend g_s1 2 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6074) (b := 69) sub' (by decide)
  · exact sound deg 5 2 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 6075) (b := 68) sub' (by decide)
  · exact good_sound (a := 5434) (b := 10949) sub' (by decide)
  · exact sound deg 2 69 _ sub' cert_14
  · exact good_sound (a := 5562) (b := 10821) sub' (by decide)
  · exact sound deg 2 70 _ sub' cert_15
  · exact good_sound (a := 6074) (b := 10309) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_16
  · exact good_sound (a := 6074) (b := 8261) sub' (by decide)

private def g_s6 : Graph := extend g_0 5 3

private def g_s7 : Graph := extend g_s6 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 74 (extend g_s7 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 87 (extend g_s7 4 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 90 (extend g_s7 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 91 (extend g_s7 4 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6056) (b := 87) sub' (by decide)
  · exact good_sound (a := 6056) (b := 86) sub' (by decide)
  · exact good_sound (a := 6059) (b := 84) sub' (by decide)
  · exact sound deg 6 74 _ sub' cert_17
  · exact absurd rfl hne
  · exact sound deg 3 87 _ sub' cert_18
  · exact good_sound (a := 6059) (b := 84) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5544) (b := 10839) sub' (by decide)
  · exact sound deg 2 90 _ sub' cert_19
  · exact good_sound (a := 6056) (b := 10327) sub' (by decide)
  · exact sound deg 2 91 _ sub' cert_20
  · exact good_sound (a := 6056) (b := 8279) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 92 (extend g_s6 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 93 (extend g_s6 2 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 94 (extend g_s6 2 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6072) (b := 71) sub' (by decide)
  · exact good_sound (a := 6072) (b := 70) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 6075) (b := 68) sub' (by decide)
  · exact good_sound (a := 5432) (b := 10951) sub' (by decide)
  · exact sound deg 2 92 _ sub' cert_21
  · exact good_sound (a := 5560) (b := 10823) sub' (by decide)
  · exact sound deg 2 93 _ sub' cert_22
  · exact good_sound (a := 6072) (b := 10311) sub' (by decide)
  · exact sound deg 2 94 _ sub' cert_23
  · exact good_sound (a := 6072) (b := 8263) sub' (by decide)

private def g_s8 : Graph := extend g_0 5 7

private def g_s9 : Graph := extend g_s8 4 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 5 97 (extend g_s9 10 5) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 10 7

private def g_s11 : Graph := extend g_s10 3 8

private def g_s12 : Graph := extend g_s11 8 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 6 107 (extend g_s12 2 5) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 416) (b := 71) sub' (by decide)
  · exact good_sound (a := 416) (b := 70) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 107 _ sub' cert_25
  · exact good_sound (a := 59) (b := 68) sub' (by decide)
  · exact good_sound (a := 59) (b := 1988) sub' (by decide)
  · exact good_sound (a := 59) (b := 1988) sub' (by decide)
  · exact good_sound (a := 59) (b := 1988) sub' (by decide)
  · exact good_sound (a := 59) (b := 1988) sub' (by decide)
  · exact good_sound (a := 416) (b := 14407) sub' (by decide)
  · exact good_sound (a := 416) (b := 12359) sub' (by decide)
  · exact good_sound (a := 416) (b := 8263) sub' (by decide)

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 299) (b := 1748) sub' (by decide)
  · exact good_sound (a := 299) (b := 1748) sub' (by decide)
  · exact good_sound (a := 1707) (b := 340) sub' (by decide)
  · exact good_sound (a := 299) (b := 1748) sub' (by decide)
  · exact good_sound (a := 1707) (b := 340) sub' (by decide)
  · exact good_sound (a := 299) (b := 1748) sub' (by decide)
  · exact good_sound (a := 1707) (b := 340) sub' (by decide)
  · exact node_12 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6443) (b := 1748) sub' (by decide)
  · exact good_sound (a := 4395) (b := 1748) sub' (by decide)
  · exact good_sound (a := 8491) (b := 1748) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 127 (extend g_s10 3 10) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 43) (b := 2004) sub' (by decide)
  · exact good_sound (a := 43) (b := 2004) sub' (by decide)
  · exact good_sound (a := 1440) (b := 78) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 43) (b := 2004) sub' (by decide)
  · exact good_sound (a := 1440) (b := 78) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 6699) (b := 1492) sub' (by decide)
  · exact sound deg 2 127 _ sub' cert_26
  · exact good_sound (a := 6187) (b := 2004) sub' (by decide)
  · exact good_sound (a := 4139) (b := 2004) sub' (by decide)
  · exact good_sound (a := 8235) (b := 2004) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 5 128 (extend g_s9 10 9) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6816) (b := 1375) sub' (by decide)
  · exact good_sound (a := 6816) (b := 1374) sub' (by decide)
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact good_sound (a := 6816) (b := 1374) sub' (by decide)
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact sound deg 5 97 _ sub' cert_24
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact sound deg 5 128 _ sub' cert_27
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6816) (b := 9567) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 133 (extend g_s8 4 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 134 (extend g_s8 4 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6048) (b := 95) sub' (by decide)
  · exact good_sound (a := 6048) (b := 94) sub' (by decide)
  · exact good_sound (a := 6059) (b := 84) sub' (by decide)
  · exact good_sound (a := 6048) (b := 94) sub' (by decide)
  · exact absurd rfl hne
  · exact node_9 deg sub'
  · exact good_sound (a := 6059) (b := 84) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 5536) (b := 10847) sub' (by decide)
  · exact sound deg 2 133 _ sub' cert_28
  · exact good_sound (a := 6048) (b := 10335) sub' (by decide)
  · exact sound deg 2 134 _ sub' cert_29
  · exact good_sound (a := 6048) (b := 8287) sub' (by decide)

private def g_s13 : Graph := extend g_0 5 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 4 136 (extend g_s13 10 5) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 10 9

private def g_s15 : Graph := extend g_s14 7 10

private def g_s16 : Graph := extend g_s15 9 0

private def g_s17 : Graph := extend g_s16 11 0

private def g_s18 : Graph := extend g_s17 8 5

private def g_s19 : Graph := extend g_s18 4 5

private def g_s20 : Graph := extend g_s19 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 6 147 (extend g_s20 6 5) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1568) (b := 65) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39) (b := 2008) sub' (by decide)
  · exact good_sound (a := 39) (b := 2000) sub' (by decide)
  · exact sound deg 6 147 _ sub' cert_31
  · exact absurd rfl hne
  · exact good_sound (a := 39) (b := 1984) sub' (by decide)
  · exact good_sound (a := 39) (b := 1856) sub' (by decide)
  · exact good_sound (a := 39) (b := 1600) sub' (by decide)
  · exact good_sound (a := 39) (b := 1600) sub' (by decide)
  · exact good_sound (a := 1568) (b := 14401) sub' (by decide)
  · exact good_sound (a := 1568) (b := 12353) sub' (by decide)
  · exact good_sound (a := 1568) (b := 8257) sub' (by decide)

private theorem node_19 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1568) (b := 71) sub' (by decide)
  · exact good_sound (a := 1568) (b := 70) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_20 deg sub'
  · exact good_sound (a := 59) (b := 68) sub' (by decide)
  · exact good_sound (a := 59) (b := 1988) sub' (by decide)
  · exact good_sound (a := 59) (b := 1860) sub' (by decide)
  · exact good_sound (a := 59) (b := 1604) sub' (by decide)
  · exact good_sound (a := 59) (b := 1604) sub' (by decide)
  · exact good_sound (a := 1568) (b := 14407) sub' (by decide)
  · exact good_sound (a := 1568) (b := 12359) sub' (by decide)
  · exact good_sound (a := 1568) (b := 8263) sub' (by decide)

private theorem node_18 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1568) (b := 95) sub' (by decide)
  · exact good_sound (a := 1568) (b := 94) sub' (by decide)
  · exact good_sound (a := 427) (b := 84) sub' (by decide)
  · exact good_sound (a := 1568) (b := 94) sub' (by decide)
  · exact absurd rfl hne
  · exact node_19 deg sub'
  · exact good_sound (a := 427) (b := 84) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 427) (b := 1620) sub' (by decide)
  · exact good_sound (a := 427) (b := 1620) sub' (by decide)
  · exact good_sound (a := 1568) (b := 14431) sub' (by decide)
  · exact good_sound (a := 1568) (b := 12383) sub' (by decide)
  · exact good_sound (a := 1568) (b := 8287) sub' (by decide)

private theorem node_17 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1568) (b := 479) sub' (by decide)
  · exact good_sound (a := 1568) (b := 478) sub' (by decide)
  · exact good_sound (a := 683) (b := 340) sub' (by decide)
  · exact good_sound (a := 1568) (b := 478) sub' (by decide)
  · exact good_sound (a := 683) (b := 340) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 683) (b := 340) sub' (by decide)
  · exact good_sound (a := 1568) (b := 478) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1568) (b := 14815) sub' (by decide)
  · exact good_sound (a := 1568) (b := 12767) sub' (by decide)
  · exact good_sound (a := 1568) (b := 8671) sub' (by decide)

private theorem node_16 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_17 deg sub'
  · exact good_sound (a := 2730) (b := 13653) sub' (by decide)
  · exact good_sound (a := 683) (b := 3412) sub' (by decide)
  · exact good_sound (a := 2728) (b := 13655) sub' (by decide)
  · exact good_sound (a := 683) (b := 3412) sub' (by decide)
  · exact good_sound (a := 2592) (b := 13791) sub' (by decide)
  · exact good_sound (a := 683) (b := 3412) sub' (by decide)
  · exact good_sound (a := 2720) (b := 13663) sub' (by decide)
  · exact good_sound (a := 683) (b := 3412) sub' (by decide)
  · exact good_sound (a := 5291) (b := 2900) sub' (by decide)
  · exact good_sound (a := 683) (b := 3412) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 159 (extend g_s15 9 13) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_16 deg sub'
  · exact good_sound (a := 682) (b := 15701) sub' (by decide)
  · exact good_sound (a := 5291) (b := 852) sub' (by decide)
  · exact good_sound (a := 680) (b := 15703) sub' (by decide)
  · exact good_sound (a := 5291) (b := 852) sub' (by decide)
  · exact good_sound (a := 544) (b := 15839) sub' (by decide)
  · exact good_sound (a := 5291) (b := 852) sub' (by decide)
  · exact good_sound (a := 672) (b := 15711) sub' (by decide)
  · exact good_sound (a := 5291) (b := 852) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4640) (b := 11743) sub' (by decide)
  · exact sound deg 2 159 _ sub' cert_32

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 171) (b := 1876) sub' (by decide)
  · exact good_sound (a := 171) (b := 1876) sub' (by decide)
  · exact good_sound (a := 1568) (b := 222) sub' (by decide)
  · exact good_sound (a := 171) (b := 1876) sub' (by decide)
  · exact good_sound (a := 1568) (b := 222) sub' (by decide)
  · exact good_sound (a := 171) (b := 1876) sub' (by decide)
  · exact good_sound (a := 1568) (b := 222) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_15 deg sub'
  · exact good_sound (a := 6315) (b := 1876) sub' (by decide)
  · exact good_sound (a := 4267) (b := 1876) sub' (by decide)
  · exact good_sound (a := 8363) (b := 1876) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6688) (b := 1503) sub' (by decide)
  · exact good_sound (a := 6688) (b := 1502) sub' (by decide)
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact good_sound (a := 6688) (b := 1502) sub' (by decide)
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact sound deg 4 136 _ sub' cert_30
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact good_sound (a := 6688) (b := 1502) sub' (by decide)
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact node_14 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6688) (b := 9695) sub' (by decide)

private def g_s21 : Graph := extend g_0 5 11

private def g_s22 : Graph := extend g_s21 12 11

private def g_s23 : Graph := extend g_s22 10 5

private def g_s24 : Graph := extend g_s23 9 12

private def g_s25 : Graph := extend g_s24 11 0

private def g_s26 : Graph := extend g_s25 8 5

private def g_s27 : Graph := extend g_s26 4 5

private def g_s28 : Graph := extend g_s27 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 6 168 (extend g_s28 6 5) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6176) (b := 65) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 39) (b := 8152) sub' (by decide)
  · exact good_sound (a := 39) (b := 8144) sub' (by decide)
  · exact sound deg 6 168 _ sub' cert_33
  · exact absurd rfl hne
  · exact good_sound (a := 39) (b := 8128) sub' (by decide)
  · exact good_sound (a := 39) (b := 8000) sub' (by decide)
  · exact good_sound (a := 39) (b := 7744) sub' (by decide)
  · exact good_sound (a := 39) (b := 7232) sub' (by decide)
  · exact good_sound (a := 39) (b := 6208) sub' (by decide)
  · exact good_sound (a := 39) (b := 6208) sub' (by decide)
  · exact good_sound (a := 6176) (b := 8257) sub' (by decide)

private theorem node_27 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6176) (b := 71) sub' (by decide)
  · exact good_sound (a := 6176) (b := 70) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_28 deg sub'
  · exact good_sound (a := 59) (b := 68) sub' (by decide)
  · exact good_sound (a := 59) (b := 8132) sub' (by decide)
  · exact good_sound (a := 59) (b := 8004) sub' (by decide)
  · exact good_sound (a := 59) (b := 7748) sub' (by decide)
  · exact good_sound (a := 59) (b := 7236) sub' (by decide)
  · exact good_sound (a := 59) (b := 6212) sub' (by decide)
  · exact good_sound (a := 59) (b := 6212) sub' (by decide)
  · exact good_sound (a := 6176) (b := 8263) sub' (by decide)

private theorem node_26 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6176) (b := 95) sub' (by decide)
  · exact good_sound (a := 6176) (b := 94) sub' (by decide)
  · exact good_sound (a := 427) (b := 84) sub' (by decide)
  · exact good_sound (a := 6176) (b := 94) sub' (by decide)
  · exact absurd rfl hne
  · exact node_27 deg sub'
  · exact good_sound (a := 427) (b := 84) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 427) (b := 7764) sub' (by decide)
  · exact good_sound (a := 427) (b := 7252) sub' (by decide)
  · exact good_sound (a := 427) (b := 6228) sub' (by decide)
  · exact good_sound (a := 427) (b := 6228) sub' (by decide)
  · exact good_sound (a := 6176) (b := 8287) sub' (by decide)

private theorem node_25 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6176) (b := 479) sub' (by decide)
  · exact good_sound (a := 6176) (b := 478) sub' (by decide)
  · exact good_sound (a := 1707) (b := 340) sub' (by decide)
  · exact good_sound (a := 6176) (b := 478) sub' (by decide)
  · exact good_sound (a := 1707) (b := 340) sub' (by decide)
  · exact node_26 deg sub'
  · exact good_sound (a := 1707) (b := 340) sub' (by decide)
  · exact good_sound (a := 6176) (b := 478) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1707) (b := 6484) sub' (by decide)
  · exact good_sound (a := 1707) (b := 6484) sub' (by decide)
  · exact good_sound (a := 6176) (b := 8671) sub' (by decide)

private theorem node_24 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_25 deg sub'
  · exact good_sound (a := 2730) (b := 13653) sub' (by decide)
  · exact good_sound (a := 4779) (b := 3412) sub' (by decide)
  · exact good_sound (a := 2728) (b := 13655) sub' (by decide)
  · exact good_sound (a := 4779) (b := 3412) sub' (by decide)
  · exact good_sound (a := 2080) (b := 14303) sub' (by decide)
  · exact good_sound (a := 4779) (b := 3412) sub' (by decide)
  · exact good_sound (a := 2720) (b := 13663) sub' (by decide)
  · exact good_sound (a := 4779) (b := 3412) sub' (by decide)
  · exact good_sound (a := 2592) (b := 13791) sub' (by decide)
  · exact good_sound (a := 4779) (b := 3412) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn

private theorem node_23 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 683) (b := 7508) sub' (by decide)
  · exact good_sound (a := 683) (b := 7508) sub' (by decide)
  · exact good_sound (a := 6176) (b := 990) sub' (by decide)
  · exact good_sound (a := 683) (b := 7508) sub' (by decide)
  · exact good_sound (a := 6176) (b := 990) sub' (by decide)
  · exact good_sound (a := 683) (b := 7508) sub' (by decide)
  · exact good_sound (a := 6176) (b := 990) sub' (by decide)
  · exact good_sound (a := 683) (b := 7508) sub' (by decide)
  · exact good_sound (a := 6176) (b := 990) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_24 deg sub'
  · exact good_sound (a := 8875) (b := 7508) sub' (by decide)

private theorem node_22 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 6176) (b := 2015) sub' (by decide)
  · exact good_sound (a := 6176) (b := 2014) sub' (by decide)
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact good_sound (a := 6176) (b := 2014) sub' (by decide)
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact node_23 deg sub'
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact good_sound (a := 6176) (b := 2014) sub' (by decide)
  · exact good_sound (a := 6827) (b := 1364) sub' (by decide)
  · exact good_sound (a := 6176) (b := 2014) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6176) (b := 10207) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 10272) (b := 6111) sub' (by decide)
  · exact good_sound (a := 10272) (b := 6110) sub' (by decide)
  · exact good_sound (a := 10923) (b := 5460) sub' (by decide)
  · exact good_sound (a := 10272) (b := 6110) sub' (by decide)
  · exact good_sound (a := 10923) (b := 5460) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 10923) (b := 5460) sub' (by decide)
  · exact good_sound (a := 10272) (b := 6110) sub' (by decide)
  · exact good_sound (a := 10923) (b := 5460) sub' (by decide)
  · exact good_sound (a := 10272) (b := 6110) sub' (by decide)
  · exact good_sound (a := 10923) (b := 5460) sub' (by decide)
  · exact node_22 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 191 (extend g_0 5 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 5428) (b := 10955) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 5424) (b := 10959) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 5408) (b := 10975) sub' (by decide)
  · exact node_13 deg sub'
  · exact good_sound (a := 5152) (b := 11231) sub' (by decide)
  · exact node_21 deg sub'
  · exact good_sound (a := 4128) (b := 12255) sub' (by decide)
  · exact sound deg 2 191 _ sub' cert_34

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29866

theorem PEqualNP.Outside.L_lib_29866 : let N : List (List ℕ) := [[1, 6], [2, 3], [3, 4], [4, 7], [7, 8], [0, 6], [1, 2], [8, 9], [9, 10], [10, 11], [11, 12], [12, 13], [5, 13], [0, 5]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29866.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
