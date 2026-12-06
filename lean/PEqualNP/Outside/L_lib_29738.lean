import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29738

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 15], [3, 8], [5, 11], [4, 5], [2, 5], [6, 7], [0, 7], [0, 13], [3, 9], [4, 10], [3, 4], [6, 12], [5, 6], [0, 14], [0, 1], [1, 3]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 2 ∧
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
  a.testBit 0 && b.testBit 2 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 2 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [162, 1, 16, 162, 17, 0, 0, 0, 21, 25, 163, 39, 164, 43, 146, 162]), (6, [0, 165, 166, 2, 167, 10, 0, 0, 168, 169, 170, 166, 166, 171, 172, 14]), (3, [173, 3, 174, 0, 0, 0, 174, 175, 7, 8, 176, 174, 174, 177, 178, 179]), (15, [180, 0, 4, 0, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 0]), (14, [0, 0, 192, 5, 193, 192, 192, 192, 194, 195, 196, 192, 192, 192, 0, 197]), (4, [198, 198, 0, 6, 0, 0, 199, 200, 198, 198, 201, 202, 203, 204, 205, 206]), (10, [207, 207, 208, 0, 0, 209, 210, 211, 207, 207, 0, 212, 213, 214, 215, 216]), (1, [217, 0, 218, 0, 219, 220, 218, 221, 0, 222, 223, 218, 224, 225, 226, 227]), (8, [228, 228, 229, 0, 230, 231, 229, 232, 0, 0, 9, 229, 233, 234, 235, 236]), (9, [237, 237, 238, 238, 0, 239, 238, 240, 237, 0, 0, 238, 241, 242, 243, 244]), (3, [245, 245, 11, 0, 0, 0, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]), (12, [12, 256, 257, 258, 259, 0, 0, 260, 261, 262, 263, 257, 0, 264, 265, 266]), (4, [267, 267, 0, 267, 0, 0, 13, 268, 269, 270, 271, 272, 273, 274, 275, 276]), (14, [0, 0, 277, 278, 279, 280, 277, 277, 281, 282, 283, 277, 277, 277, 0, 284]), (15, [180, 0, 285, 0, 286, 15, 285, 287, 288, 289, 290, 285, 285, 291, 292, 0]), (3, [293, 293, 179, 0, 0, 0, 179, 294, 295, 296, 297, 179, 179, 298, 299, 179]), (4, [300, 300, 0, 300, 0, 0, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310]), (3, [311, 311, 18, 0, 0, 0, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321]), (6, [0, 165, 322, 174, 323, 19, 0, 0, 324, 325, 326, 322, 322, 171, 172, 179]), (10, [327, 327, 328, 0, 0, 20, 329, 330, 327, 327, 0, 331, 332, 333, 334, 335]), (4, [267, 267, 0, 267, 0, 0, 336, 268, 269, 270, 271, 337, 338, 274, 275, 276]), (1, [339, 0, 340, 0, 341, 22, 342, 343, 0, 344, 345, 346, 347, 348, 349, 350]), (3, [351, 351, 23, 0, 0, 0, 352, 353, 218, 354, 355, 356, 357, 358, 359, 360]), (6, [0, 165, 361, 362, 323, 24, 0, 0, 324, 325, 326, 361, 361, 171, 172, 363]), (4, [267, 267, 0, 267, 0, 0, 364, 268, 269, 270, 271, 365, 366, 274, 275, 276]), (3, [367, 367, 26, 0, 0, 0, 368, 369, 370, 31, 371, 372, 373, 374, 375, 376]), (6, [0, 165, 361, 174, 323, 27, 0, 0, 324, 325, 326, 361, 361, 171, 172, 179]), (12, [28, 256, 377, 258, 378, 0, 0, 260, 379, 380, 381, 377, 0, 264, 265, 266]), (4, [267, 267, 0, 267, 0, 0, 29, 268, 269, 270, 271, 272, 273, 274, 275, 276]), (8, [228, 228, 382, 0, 383, 382, 384, 232, 0, 0, 30, 385, 386, 234, 235, 236]), (10, [387, 387, 388, 0, 0, 388, 389, 390, 391, 388, 0, 388, 388, 392, 393, 394]), (8, [395, 395, 396, 0, 397, 229, 384, 398, 0, 0, 32, 385, 399, 400, 401, 402])]
private def br_1 : List (Nat × List Nat) := [(1, [403, 0, 404, 0, 405, 354, 406, 407, 0, 33, 36, 408, 409, 410, 411, 412]), (6, [0, 165, 361, 34, 323, 249, 0, 0, 324, 325, 326, 361, 361, 171, 172, 35]), (9, [413, 413, 414, 414, 0, 239, 414, 240, 237, 0, 0, 414, 241, 242, 243, 244]), (9, [415, 415, 416, 416, 0, 417, 416, 418, 419, 0, 0, 416, 420, 421, 422, 416]), (6, [0, 165, 361, 37, 323, 249, 0, 0, 324, 325, 326, 361, 361, 171, 172, 38]), (9, [237, 237, 414, 414, 0, 239, 414, 240, 237, 0, 0, 414, 241, 242, 243, 244]), (9, [419, 419, 416, 416, 0, 417, 416, 418, 419, 0, 0, 416, 420, 421, 422, 416]), (3, [423, 423, 40, 0, 0, 0, 424, 425, 426, 427, 428, 251, 252, 429, 430, 431]), (6, [0, 165, 361, 432, 323, 41, 0, 0, 324, 325, 326, 361, 361, 171, 172, 433]), (12, [42, 256, 377, 434, 378, 0, 0, 260, 379, 380, 381, 377, 0, 264, 265, 435]), (4, [267, 267, 0, 267, 0, 0, 301, 268, 269, 270, 271, 272, 273, 274, 275, 276]), (6, [0, 165, 361, 44, 323, 49, 0, 0, 324, 325, 326, 361, 361, 171, 172, 52]), (7, [0, 436, 437, 45, 438, 47, 437, 0, 439, 440, 441, 437, 437, 0, 442, 48]), (4, [443, 443, 0, 46, 0, 0, 444, 200, 443, 443, 445, 446, 447, 448, 449, 450]), (10, [451, 451, 208, 0, 0, 452, 453, 211, 451, 451, 0, 454, 455, 456, 457, 458]), (3, [459, 459, 432, 0, 0, 0, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469]), (15, [180, 0, 470, 0, 471, 472, 470, 470, 473, 474, 475, 470, 470, 476, 477, 0]), (3, [245, 245, 50, 0, 0, 0, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]), (7, [0, 436, 437, 478, 438, 51, 437, 0, 439, 440, 441, 437, 437, 0, 442, 479]), (4, [480, 480, 0, 480, 0, 0, 481, 268, 482, 483, 484, 485, 486, 487, 488, 489]), (12, [53, 256, 377, 99, 378, 0, 0, 260, 379, 380, 381, 377, 0, 264, 265, 100]), (4, [490, 490, 0, 54, 0, 0, 63, 491, 490, 490, 492, 493, 494, 495, 496, 64]), (10, [497, 497, 208, 0, 0, 498, 208, 499, 497, 497, 0, 500, 501, 502, 503, 55]), (7, [0, 436, 480, 458, 438, 480, 480, 0, 439, 440, 441, 480, 480, 0, 442, 56]), (9, [504, 504, 505, 57, 0, 506, 507, 418, 504, 0, 0, 508, 509, 510, 511, 60]), (15, [180, 0, 512, 0, 513, 512, 512, 512, 514, 515, 516, 512, 512, 58, 59, 0]), (14, [0, 0, 517, 216, 518, 517, 517, 517, 519, 520, 521, 517, 517, 517, 0, 517]), (14, [0, 0, 517, 216, 522, 517, 517, 517, 519, 520, 521, 517, 517, 517, 0, 517]), (15, [180, 0, 512, 0, 513, 512, 512, 512, 514, 515, 516, 512, 512, 61, 62, 0]), (14, [0, 0, 517, 523, 518, 517, 517, 517, 519, 520, 521, 517, 517, 517, 0, 517]), (14, [0, 0, 517, 523, 522, 517, 517, 517, 519, 520, 521, 517, 517, 517, 0, 517]), (7, [0, 436, 481, 444, 438, 481, 437, 0, 439, 440, 441, 481, 481, 0, 442, 524])]
private def br_2 : List (Nat × List Nat) := [(7, [0, 436, 489, 450, 438, 489, 489, 0, 439, 440, 441, 489, 489, 0, 442, 65]), (10, [525, 525, 208, 0, 0, 498, 526, 499, 525, 525, 0, 527, 528, 529, 530, 66]), (9, [504, 504, 505, 67, 0, 506, 507, 418, 504, 0, 0, 508, 509, 510, 511, 83]), (0, [0, 0, 68, 531, 532, 533, 534, 535, 81, 82, 536, 537, 538, 539, 540, 0]), (8, [541, 541, 542, 0, 69, 543, 544, 545, 0, 0, 73, 546, 547, 548, 549, 77]), (14, [0, 0, 550, 551, 552, 550, 550, 550, 70, 553, 554, 550, 550, 550, 0, 71]), (1, [555, 0, 556, 0, 557, 363, 558, 559, 0, 560, 561, 562, 563, 564, 565, 566]), (15, [180, 0, 567, 0, 513, 72, 567, 470, 568, 569, 570, 567, 567, 571, 572, 0]), (3, [197, 197, 573, 0, 0, 0, 574, 575, 576, 577, 578, 579, 580, 581, 582, 573]), (14, [0, 0, 550, 206, 552, 550, 550, 550, 74, 583, 584, 550, 550, 550, 0, 75]), (1, [555, 0, 556, 0, 557, 363, 558, 559, 0, 585, 561, 562, 563, 564, 565, 566]), (15, [180, 0, 567, 0, 513, 76, 567, 470, 568, 569, 570, 567, 567, 571, 572, 0]), (3, [197, 197, 433, 0, 0, 0, 574, 575, 576, 577, 578, 579, 580, 581, 582, 433]), (14, [0, 0, 550, 586, 587, 550, 550, 550, 78, 588, 589, 550, 550, 550, 0, 79]), (1, [555, 0, 556, 0, 557, 363, 558, 559, 0, 560, 561, 562, 563, 564, 565, 566]), (15, [180, 0, 567, 0, 513, 80, 567, 470, 568, 569, 570, 567, 567, 571, 572, 0]), (3, [197, 197, 433, 0, 0, 0, 574, 575, 576, 577, 578, 579, 580, 581, 582, 433]), (1, [590, 0, 591, 0, 592, 363, 593, 594, 0, 595, 596, 597, 598, 564, 565, 599]), (8, [541, 541, 600, 0, 601, 543, 544, 545, 0, 0, 602, 546, 547, 548, 549, 603]), (0, [0, 0, 84, 531, 532, 533, 534, 535, 97, 98, 604, 537, 538, 539, 540, 0]), (8, [541, 541, 542, 0, 85, 543, 544, 545, 0, 0, 89, 546, 547, 548, 549, 93]), (14, [0, 0, 550, 551, 605, 550, 550, 550, 86, 553, 554, 550, 550, 550, 0, 87]), (1, [555, 0, 556, 0, 557, 363, 558, 559, 0, 606, 561, 562, 563, 564, 565, 566]), (15, [180, 0, 567, 0, 513, 88, 567, 470, 568, 569, 570, 567, 567, 571, 572, 0]), (3, [197, 197, 573, 0, 0, 0, 574, 575, 576, 607, 578, 579, 580, 581, 582, 573]), (14, [0, 0, 550, 523, 605, 550, 550, 550, 90, 608, 609, 550, 550, 550, 0, 91]), (1, [555, 0, 556, 0, 557, 363, 558, 559, 0, 610, 561, 562, 563, 564, 565, 566]), (15, [180, 0, 567, 0, 513, 92, 567, 470, 568, 569, 570, 567, 567, 571, 572, 0]), (3, [197, 197, 433, 0, 0, 0, 574, 575, 576, 607, 578, 579, 580, 581, 582, 433]), (14, [0, 0, 550, 586, 587, 550, 550, 550, 94, 588, 589, 550, 550, 550, 0, 95]), (1, [555, 0, 556, 0, 557, 363, 558, 559, 0, 606, 561, 562, 563, 564, 565, 566]), (15, [180, 0, 567, 0, 513, 96, 567, 470, 568, 569, 570, 567, 567, 571, 572, 0])]
private def br_3 : List (Nat × List Nat) := [(3, [197, 197, 433, 0, 0, 0, 574, 575, 576, 607, 578, 579, 580, 581, 582, 433]), (1, [590, 0, 591, 0, 592, 363, 593, 594, 0, 595, 596, 597, 598, 564, 565, 599]), (8, [541, 541, 611, 0, 612, 543, 544, 545, 0, 0, 613, 546, 547, 548, 549, 611]), (15, [180, 0, 567, 0, 513, 614, 567, 615, 616, 617, 618, 567, 567, 619, 620, 0]), (7, [0, 436, 437, 101, 438, 102, 437, 0, 439, 440, 441, 437, 437, 0, 442, 103]), (15, [180, 0, 621, 0, 622, 623, 567, 615, 624, 625, 626, 621, 621, 627, 628, 0]), (3, [459, 459, 435, 0, 0, 0, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469]), (10, [525, 525, 104, 0, 0, 629, 526, 499, 525, 525, 0, 527, 630, 529, 530, 105]), (4, [631, 631, 0, 208, 0, 0, 524, 491, 631, 631, 632, 633, 634, 635, 636, 208]), (4, [631, 631, 0, 106, 0, 0, 524, 491, 631, 631, 632, 633, 634, 635, 636, 113]), (9, [504, 504, 505, 107, 0, 637, 507, 418, 504, 0, 0, 508, 638, 510, 511, 110]), (15, [180, 0, 512, 0, 622, 512, 512, 512, 514, 515, 516, 512, 512, 108, 109, 0]), (14, [0, 0, 517, 216, 639, 517, 517, 517, 519, 520, 521, 517, 517, 517, 0, 517]), (14, [0, 0, 517, 216, 640, 517, 517, 517, 519, 520, 521, 517, 517, 517, 0, 517]), (15, [180, 0, 512, 0, 622, 512, 512, 512, 514, 515, 516, 512, 512, 111, 112, 0]), (14, [0, 0, 517, 523, 639, 517, 517, 517, 519, 520, 521, 517, 517, 517, 0, 517]), (14, [0, 0, 517, 523, 640, 517, 517, 517, 519, 520, 521, 517, 517, 517, 0, 517]), (9, [504, 504, 505, 114, 0, 637, 507, 418, 504, 0, 0, 508, 638, 510, 511, 130]), (0, [0, 0, 115, 641, 642, 643, 534, 535, 128, 129, 644, 537, 645, 539, 540, 0]), (8, [541, 541, 542, 0, 116, 646, 544, 545, 0, 0, 120, 546, 647, 548, 549, 124]), (14, [0, 0, 550, 551, 552, 550, 550, 550, 117, 553, 554, 550, 550, 550, 0, 118]), (1, [555, 0, 556, 0, 557, 648, 558, 559, 0, 560, 561, 562, 649, 564, 565, 566]), (15, [180, 0, 621, 0, 622, 119, 567, 650, 651, 652, 653, 621, 621, 654, 655, 0]), (3, [197, 197, 656, 0, 0, 0, 574, 575, 576, 577, 578, 579, 657, 581, 582, 656]), (14, [0, 0, 550, 206, 552, 550, 550, 550, 121, 583, 584, 550, 550, 550, 0, 122]), (1, [555, 0, 556, 0, 557, 648, 558, 559, 0, 585, 561, 562, 649, 564, 565, 566]), (15, [180, 0, 621, 0, 622, 123, 567, 650, 651, 652, 653, 621, 621, 654, 655, 0]), (3, [197, 197, 435, 0, 0, 0, 574, 575, 576, 577, 578, 579, 657, 581, 582, 435]), (14, [0, 0, 550, 586, 587, 550, 550, 550, 125, 588, 589, 550, 550, 550, 0, 126]), (1, [555, 0, 556, 0, 557, 648, 558, 559, 0, 560, 561, 562, 649, 564, 565, 566]), (15, [180, 0, 621, 0, 622, 127, 567, 650, 651, 652, 653, 621, 621, 654, 655, 0]), (3, [197, 197, 435, 0, 0, 0, 574, 575, 576, 577, 578, 579, 657, 581, 582, 435])]
private def br_4 : List (Nat × List Nat) := [(1, [590, 0, 591, 0, 658, 648, 593, 594, 0, 659, 660, 597, 661, 564, 565, 662]), (8, [541, 541, 600, 0, 663, 646, 544, 545, 0, 0, 664, 546, 647, 548, 549, 665]), (0, [0, 0, 131, 641, 642, 643, 534, 535, 144, 145, 666, 537, 645, 539, 540, 0]), (8, [541, 541, 542, 0, 132, 646, 544, 545, 0, 0, 136, 546, 647, 548, 549, 140]), (14, [0, 0, 550, 551, 605, 550, 550, 550, 133, 553, 554, 550, 550, 550, 0, 134]), (1, [555, 0, 556, 0, 557, 648, 558, 559, 0, 606, 561, 562, 649, 564, 565, 566]), (15, [180, 0, 621, 0, 622, 135, 567, 650, 651, 652, 653, 621, 621, 654, 655, 0]), (3, [197, 197, 656, 0, 0, 0, 574, 575, 576, 607, 578, 579, 657, 581, 582, 656]), (14, [0, 0, 550, 523, 605, 550, 550, 550, 137, 608, 609, 550, 550, 550, 0, 138]), (1, [555, 0, 556, 0, 557, 648, 558, 559, 0, 610, 561, 562, 649, 564, 565, 566]), (15, [180, 0, 621, 0, 622, 139, 567, 650, 651, 652, 653, 621, 621, 654, 655, 0]), (3, [197, 197, 435, 0, 0, 0, 574, 575, 576, 607, 578, 579, 657, 581, 582, 435]), (14, [0, 0, 550, 586, 587, 550, 550, 550, 141, 588, 589, 550, 550, 550, 0, 142]), (1, [555, 0, 556, 0, 557, 648, 558, 559, 0, 606, 561, 562, 649, 564, 565, 566]), (15, [180, 0, 621, 0, 622, 143, 567, 650, 651, 652, 653, 621, 621, 654, 655, 0]), (3, [197, 197, 435, 0, 0, 0, 574, 575, 576, 607, 578, 579, 657, 581, 582, 435]), (1, [590, 0, 591, 0, 658, 648, 593, 594, 0, 659, 660, 597, 661, 564, 565, 662]), (8, [541, 541, 667, 0, 668, 646, 544, 545, 0, 0, 669, 546, 647, 548, 549, 667]), (6, [0, 165, 361, 147, 323, 151, 0, 0, 324, 325, 326, 361, 361, 171, 172, 155]), (10, [670, 670, 148, 0, 0, 452, 149, 211, 670, 670, 0, 150, 671, 214, 215, 672]), (4, [673, 673, 0, 208, 0, 0, 336, 200, 673, 673, 674, 337, 338, 204, 205, 675]), (13, [0, 676, 677, 678, 679, 680, 677, 677, 681, 682, 683, 677, 677, 0, 0, 684]), (13, [0, 676, 677, 685, 679, 686, 677, 677, 681, 682, 683, 677, 677, 0, 0, 687]), (3, [245, 245, 152, 0, 0, 0, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]), (12, [153, 256, 377, 434, 378, 0, 0, 260, 379, 380, 381, 377, 0, 264, 265, 435]), (4, [267, 267, 0, 267, 0, 0, 154, 268, 269, 270, 271, 272, 273, 274, 275, 276]), (13, [0, 688, 689, 690, 679, 689, 677, 689, 691, 692, 693, 689, 689, 0, 0, 694]), (15, [180, 0, 567, 0, 513, 156, 567, 695, 616, 617, 618, 567, 567, 696, 157, 0]), (3, [293, 293, 433, 0, 0, 0, 433, 294, 295, 296, 297, 433, 433, 298, 299, 433]), (13, [0, 697, 677, 698, 679, 699, 677, 677, 691, 692, 693, 677, 677, 0, 0, 158]), (4, [700, 700, 0, 159, 0, 0, 694, 491, 700, 700, 701, 702, 703, 495, 704, 161]), (10, [705, 705, 208, 0, 0, 498, 684, 499, 705, 705, 0, 687, 706, 502, 707, 160])]
private def br_5 : List (Nat × List Nat) := [(14, [0, 0, 517, 216, 522, 517, 517, 517, 519, 520, 521, 517, 517, 517, 0, 517]), (14, [0, 0, 550, 206, 522, 550, 550, 550, 708, 709, 710, 550, 550, 550, 0, 572])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3, br_4, br_5]

private def lf_0 : List (Nat × Nat) := [(32809, 32726), (33833, 31702), (36905, 28630), (32937, 8022), (43, 6212), (43, 6228), (43, 8020), (43, 7764), (43, 7252), (32937, 32598), (32937, 24406), (32777, 32758), (819, 6220), (32905, 7990), (819, 7244), (40969, 7990), (49161, 7990), (819, 38988), (32769, 32766), (32945, 8014), (32929, 8030), (32833, 32702), (32897, 8062), (33713, 6222), (33457, 6478), (33969, 6478), (34881, 26558), (36929, 26558), (40961, 8062), (49153, 8062), (11, 30948), (11, 30964)]
private def lf_1 : List (Nat × Nat) := [(11, 32756), (11, 32500), (11, 31988), (11, 63716), (787, 30956), (851, 30892), (915, 6252), (1811, 30956), (2899, 24748), (4947, 24748), (8979, 6252), (17171, 6252), (33555, 30956), (1795, 30972), (32793, 32742), (1827, 30940), (1859, 30908), (1923, 6268), (3907, 24764), (5923, 26844), (9987, 6268), (18179, 6268), (34563, 30972), (3, 8060), (33033, 30950), (51, 8012), (35, 8028), (131, 8060), (563, 6476), (1075, 6476), (4131, 3932), (8195, 8060)]
private def lf_2 : List (Nat × Nat) := [(16387, 8060), (32771, 8060), (259, 7804), (34313, 31206), (307, 7756), (291, 7772), (387, 7804), (4387, 3676), (8451, 7804), (16643, 7804), (33027, 7804), (771, 6268), (1331, 6732), (803, 6236), (899, 6268), (4899, 2140), (8963, 6268), (17155, 6268), (33539, 6268), (11, 6244), (32841, 32694), (139, 6244), (267, 6244), (1547, 6244), (1035, 6244), (34889, 26550), (36937, 26550), (8203, 6244), (16395, 6244), (32779, 6244), (32873, 7958), (43, 6148)]
private def lf_3 : List (Nat × Nat) := [(819, 6156), (43, 6164), (32873, 32662), (43, 7956), (43, 7700), (43, 7188), (32873, 32534), (32873, 24342), (819, 38924), (27, 6244), (155, 6244), (283, 6244), (539, 6244), (1051, 6244), (6171, 100), (4123, 2148), (8219, 6244), (16411, 6244), (32795, 6244), (43, 30916), (819, 30924), (43, 30932), (91, 30884), (43, 32724), (43, 32468), (43, 31956), (819, 63692), (43, 38980), (43, 38996), (32897, 7998), (43, 40788), (43, 40532)]
private def lf_4 : List (Nat × Nat) := [(43, 40020), (40961, 7998), (49153, 7998), (11, 39012), (139, 39012), (267, 39012), (1547, 39012), (1035, 39012), (8203, 39012), (16395, 39012), (27, 6180), (91, 6180), (155, 6180), (283, 6180), (539, 6180), (1051, 6180), (2139, 36), (4187, 36), (8219, 6180), (16411, 6180), (32795, 6180), (11, 6196), (75, 6196), (139, 6196), (267, 6196), (1547, 6196), (1035, 6196), (2123, 52), (4171, 52), (8203, 6196), (16395, 6196), (32779, 6196)]
private def lf_5 : List (Nat × Nat) := [(59, 6212), (171, 6228), (171, 8020), (171, 7764), (171, 7252), (1795, 6260), (32825, 32710), (1859, 6196), (1923, 6260), (3907, 52), (5955, 52), (9987, 6260), (18179, 6260), (34563, 6260), (32857, 32678), (34905, 26534), (36953, 26534), (3, 7996), (33081, 30918), (33065, 30934), (67, 7996), (131, 7996), (33065, 32470), (33065, 31958), (2115, 1852), (4163, 1852), (8195, 7996), (16387, 7996), (32771, 7996), (11, 7988), (75, 7988), (139, 7988)]
private def lf_6 : List (Nat × Nat) := [(34313, 30950), (1035, 6964), (2123, 1844), (4171, 1844), (8203, 7988), (16395, 7988), (32779, 7988), (187, 6212), (163, 6236), (163, 39004), (32857, 30886), (34905, 24742), (36953, 24742), (11, 7732), (75, 7732), (139, 7732), (267, 7732), (1035, 6708), (2123, 1588), (4171, 1588), (8203, 7732), (16395, 7732), (32779, 7732), (123, 6148), (107, 6164), (107, 7956), (107, 7700), (107, 7188), (32857, 31142), (339, 7724), (323, 7740), (2371, 1596)]
private def lf_7 : List (Nat × Nat) := [(4355, 3708), (1283, 6772), (91, 7716), (1347, 6708), (1923, 6244), (91, 7972), (9987, 6244), (18179, 6244), (34563, 6244), (259, 7740), (33337, 31174), (34345, 31190), (387, 7740), (4419, 1596), (8451, 7740), (16643, 7740), (33027, 7740), (3, 7740), (33337, 30918), (34345, 30934), (67, 7740), (131, 7740), (2115, 1596), (4163, 1596), (8195, 7740), (16387, 7740), (32771, 7740), (515, 6268), (1459, 6732), (515, 39036), (1459, 39500), (803, 39004)]
private def lf_8 : List (Nat × Nat) := [(899, 39036), (771, 39036), (4899, 34908), (8963, 39036), (17155, 39036), (11, 6180), (75, 6180), (139, 6180), (267, 6180), (1547, 6180), (1035, 6180), (8203, 6180), (16395, 6180), (32779, 6180), (947, 6220), (947, 38988), (883, 6156), (883, 38924), (41001, 8150), (8251, 6340), (8235, 6356), (8235, 8148), (8235, 7892), (8235, 7380), (41001, 24534), (787, 6380), (851, 6316), (1811, 6380), (2899, 172), (4947, 172), (8979, 6380), (17171, 6380)]
private def lf_9 : List (Nat × Nat) := [(33555, 6380), (1795, 6396), (1955, 6236), (1859, 6332), (3907, 188), (5955, 188), (9987, 6396), (18179, 6396), (34563, 6396), (11, 6372), (75, 6308), (32905, 32566), (267, 6372), (1547, 6372), (1035, 6372), (2123, 164), (4171, 164), (8203, 6372), (16395, 6372), (32779, 6372), (8251, 39108), (8235, 39124), (32929, 6236), (8235, 40916), (8235, 40660), (8235, 40148), (40961, 6268), (49153, 6268), (9011, 6348), (9011, 39116), (27, 6372), (91, 6308)]
private def lf_10 : List (Nat × Nat) := [(283, 6372), (539, 6372), (1051, 6372), (2139, 164), (4187, 164), (8219, 6372), (16411, 6372), (32795, 6372), (787, 39020), (915, 39020), (1811, 39020), (6931, 32876), (4883, 34924), (8979, 39020), (17171, 39020), (1795, 39036), (1955, 39004), (1923, 39036), (7939, 32892), (5891, 34940), (9987, 39036), (18179, 39036), (771, 39164), (32793, 31718), (931, 39004), (835, 39100), (2883, 32956), (4867, 35068), (8963, 39164), (17155, 39164), (27, 39140), (171, 38996)]
private def lf_11 : List (Nat × Nat) := [(27, 40932), (27, 40676), (27, 40164), (27, 63716), (171, 63572), (27, 65508), (27, 65252), (27, 64740), (171, 55380), (33539, 30972), (851, 39084), (1795, 39164), (1859, 39100), (3907, 32956), (5891, 35068), (9987, 39164), (18179, 39164), (185, 40774), (177, 40774), (161, 40798), (65, 65470), (129, 65406), (1193, 39766), (2113, 59326), (4097, 61438), (8193, 40958), (16385, 40958), (259, 39164), (32793, 31206), (419, 39004), (323, 39100), (387, 39036)]
private def lf_12 : List (Nat × Nat) := [(2371, 32956), (4355, 35068), (8451, 39164), (16643, 39164), (32795, 30948), (33043, 30956), (34563, 30964), (33043, 32492), (33043, 31980), (3, 65532), (32793, 30950), (32787, 32748), (67, 65468), (131, 65404), (33299, 31212), (33795, 31740), (2115, 59324), (4099, 61436), (8195, 39164), (16387, 39164), (32771, 32764), (187, 38980), (187, 40772), (187, 40516), (187, 40004), (187, 63556), (187, 55364), (435, 38988), (75, 63652), (139, 63588), (267, 63716), (523, 63716)]
private def lf_13 : List (Nat × Nat) := [(1035, 63716), (2123, 57508), (4107, 59620), (8203, 39140), (16395, 39140), (34051, 31484), (33555, 31980), (33299, 32236), (33027, 30972), (33027, 30964), (33027, 32508), (33027, 31996), (3, 39164), (33049, 30950), (425, 38998), (67, 39100), (131, 39036), (441, 40518), (441, 40006), (2115, 32956), (4099, 35068), (441, 38982), (33305, 31206), (681, 39254), (697, 40262), (697, 39238), (1209, 39750), (33539, 30964), (33283, 31228), (1547, 63716), (34051, 31476), (33539, 31996)]
private def lf_14 : List (Nat × Nat) := [(33283, 32252), (689, 39238), (1705, 39254), (689, 40262), (32865, 6172), (32897, 32574), (171, 40788), (171, 40532), (171, 40020), (40961, 6172), (49153, 6172), (123, 38916), (107, 38932), (40993, 6364), (107, 40724), (107, 40468), (107, 39956), (40961, 6396), (49153, 6396), (1891, 38940), (5955, 32956), (787, 39148), (1811, 39148), (2899, 32940), (4947, 32940), (8979, 39148), (17171, 39148), (867, 38940), (4931, 32956), (107, 63508), (107, 55316), (121, 40710)]
private def lf_15 : List (Nat × Nat) := [(113, 40710), (97, 40734), (1129, 39702), (4161, 59326), (355, 38940), (4419, 32956), (99, 38940), (4163, 59324), (123, 63620), (123, 40708), (123, 40452), (123, 39940), (123, 63492), (123, 55300), (371, 38924), (4171, 57508), (361, 38934), (377, 40454), (377, 39942), (4163, 32956), (377, 38918), (617, 39190), (633, 40198), (633, 39174), (1145, 39686), (625, 39174), (1641, 39190), (625, 40198), (1795, 6268), (6051, 2140), (34563, 6268), (787, 6252)]
private def lf_16 : List (Nat × Nat) := [(1811, 6252), (33555, 6252), (49209, 16326), (16443, 14532), (1859, 14524), (16427, 14548), (1859, 14500), (16443, 16324), (16443, 16068), (16443, 15556), (1859, 47292), (3907, 8380), (3907, 8356), (3907, 41148), (49193, 16342), (91, 14500), (851, 14508), (16427, 16340), (16427, 16084), (16427, 15572), (851, 47276), (32897, 24382), (40961, 24382), (49153, 16382), (49153, 14588), (49153, 14564), (787, 47340), (1811, 47340), (2899, 41132), (4947, 41132), (17171, 47340), (1795, 47356)]
private def lf_17 : List (Nat × Nat) := [(5955, 41148), (18179, 47356), (171, 57172), (171, 56916), (171, 56404)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15, lf_16, lf_17]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 162 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 162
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

private def g_s1 : Graph := extend g_0 5 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 5 10 (extend g_s1 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 14 (extend g_s1 6 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 32937) (b := 8022) sub' (by decide)
  · exact good_sound (a := 43) (b := 6212) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 43) (b := 6228) sub' (by decide)
  · exact sound deg 5 10 _ sub' cert_1
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 43) (b := 8020) sub' (by decide)
  · exact good_sound (a := 43) (b := 7764) sub' (by decide)
  · exact good_sound (a := 43) (b := 7252) sub' (by decide)
  · exact good_sound (a := 43) (b := 6212) sub' (by decide)
  · exact good_sound (a := 43) (b := 6212) sub' (by decide)
  · exact good_sound (a := 32937) (b := 32598) sub' (by decide)
  · exact good_sound (a := 32937) (b := 24406) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 16 (extend g_0 5 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 5 17 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 21 (extend g_0 5 8) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 5 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 26 (extend g_s2 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 31 (extend g_s2 3 9) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 11) (b := 7732) sub' (by decide)
  · exact good_sound (a := 11) (b := 7732) sub' (by decide)
  · exact sound deg 6 26 _ sub' cert_6
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 75) (b := 7732) sub' (by decide)
  · exact good_sound (a := 139) (b := 7732) sub' (by decide)
  · exact good_sound (a := 267) (b := 7732) sub' (by decide)
  · exact sound deg 5 31 _ sub' cert_7
  · exact good_sound (a := 1035) (b := 6708) sub' (by decide)
  · exact good_sound (a := 2123) (b := 1588) sub' (by decide)
  · exact good_sound (a := 4171) (b := 1588) sub' (by decide)
  · exact good_sound (a := 8203) (b := 7732) sub' (by decide)
  · exact good_sound (a := 16395) (b := 7732) sub' (by decide)
  · exact good_sound (a := 32779) (b := 7732) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 39 (extend g_0 5 11) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_0 5 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 44 (extend g_s3 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 49 (extend g_s3 6 5) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 6 15

private def g_s5 : Graph := extend g_s4 12 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 54 (extend g_s5 4 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 63 (extend g_s5 4 6) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 4 15

private def g_s7 : Graph := extend g_s6 7 15

private def g_s8 : Graph := extend g_s7 10 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 67 (extend g_s8 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 6 83 (extend g_s8 9 15) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 771) (b := 39164) sub' (by decide)
  · exact good_sound (a := 771) (b := 39164) sub' (by decide)
  · exact good_sound (a := 32793) (b := 31718) sub' (by decide)
  · exact sound deg 6 67 _ sub' cert_13
  · exact absurd (by decide) hn
  · exact good_sound (a := 931) (b := 39004) sub' (by decide)
  · exact good_sound (a := 835) (b := 39100) sub' (by decide)
  · exact good_sound (a := 899) (b := 39036) sub' (by decide)
  · exact good_sound (a := 771) (b := 39164) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2883) (b := 32956) sub' (by decide)
  · exact good_sound (a := 4867) (b := 35068) sub' (by decide)
  · exact good_sound (a := 8963) (b := 39164) sub' (by decide)
  · exact good_sound (a := 17155) (b := 39164) sub' (by decide)
  · exact sound deg 6 83 _ sub' cert_14

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1795) (b := 39164) sub' (by decide)
  · exact good_sound (a := 1795) (b := 39164) sub' (by decide)
  · exact good_sound (a := 32793) (b := 32742) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1955) (b := 39004) sub' (by decide)
  · exact good_sound (a := 1859) (b := 39100) sub' (by decide)
  · exact good_sound (a := 1923) (b := 39036) sub' (by decide)
  · exact good_sound (a := 1795) (b := 39164) sub' (by decide)
  · exact good_sound (a := 1795) (b := 39164) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3907) (b := 32956) sub' (by decide)
  · exact good_sound (a := 5891) (b := 35068) sub' (by decide)
  · exact good_sound (a := 9987) (b := 39164) sub' (by decide)
  · exact good_sound (a := 18179) (b := 39164) sub' (by decide)
  · exact node_8 deg sub'

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 41001) (b := 8150) sub' (by decide)
  · exact good_sound (a := 32795) (b := 6372) sub' (by decide)
  · exact good_sound (a := 33555) (b := 6380) sub' (by decide)
  · exact good_sound (a := 8235) (b := 6356) sub' (by decide)
  · exact good_sound (a := 32795) (b := 6372) sub' (by decide)
  · exact good_sound (a := 32795) (b := 6372) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8235) (b := 8148) sub' (by decide)
  · exact good_sound (a := 8235) (b := 7892) sub' (by decide)
  · exact good_sound (a := 8235) (b := 7380) sub' (by decide)
  · exact good_sound (a := 32795) (b := 6372) sub' (by decide)
  · exact good_sound (a := 32795) (b := 6372) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 41001) (b := 24534) sub' (by decide)
  · exact node_7 deg sub'

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 787) (b := 39020) sub' (by decide)
  · exact good_sound (a := 787) (b := 39020) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 54 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 63 _ sub' cert_12
  · exact good_sound (a := 915) (b := 39020) sub' (by decide)
  · exact good_sound (a := 787) (b := 39020) sub' (by decide)
  · exact good_sound (a := 787) (b := 39020) sub' (by decide)
  · exact good_sound (a := 1811) (b := 39020) sub' (by decide)
  · exact good_sound (a := 6931) (b := 32876) sub' (by decide)
  · exact good_sound (a := 4883) (b := 34924) sub' (by decide)
  · exact good_sound (a := 8979) (b := 39020) sub' (by decide)
  · exact good_sound (a := 17171) (b := 39020) sub' (by decide)
  · exact node_6 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 2 99 (extend g_s4 12 3) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s4 12 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 101 (extend g_s9 7 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 102 (extend g_s9 7 5) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 7 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 104 (extend g_s10 10 2) = true := by
  decide +kernel

private def g_s11 : Graph := extend g_s10 10 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 4 106 (extend g_s11 4 3) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 4 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 114 (extend g_s12 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 130 (extend g_s12 9 15) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 771) (b := 39164) sub' (by decide)
  · exact good_sound (a := 771) (b := 39164) sub' (by decide)
  · exact good_sound (a := 32793) (b := 31718) sub' (by decide)
  · exact sound deg 6 114 _ sub' cert_20
  · exact absurd (by decide) hn
  · exact good_sound (a := 867) (b := 38940) sub' (by decide)
  · exact good_sound (a := 835) (b := 39100) sub' (by decide)
  · exact good_sound (a := 899) (b := 39036) sub' (by decide)
  · exact good_sound (a := 771) (b := 39164) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2883) (b := 32956) sub' (by decide)
  · exact good_sound (a := 4931) (b := 32956) sub' (by decide)
  · exact good_sound (a := 8963) (b := 39164) sub' (by decide)
  · exact good_sound (a := 17155) (b := 39164) sub' (by decide)
  · exact sound deg 6 130 _ sub' cert_21

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 787) (b := 39148) sub' (by decide)
  · exact good_sound (a := 787) (b := 39148) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 4 106 _ sub' cert_19
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 851) (b := 39084) sub' (by decide)
  · exact good_sound (a := 915) (b := 39020) sub' (by decide)
  · exact good_sound (a := 787) (b := 39148) sub' (by decide)
  · exact good_sound (a := 787) (b := 39148) sub' (by decide)
  · exact good_sound (a := 1811) (b := 39148) sub' (by decide)
  · exact good_sound (a := 2899) (b := 32940) sub' (by decide)
  · exact good_sound (a := 4947) (b := 32940) sub' (by decide)
  · exact good_sound (a := 8979) (b := 39148) sub' (by decide)
  · exact good_sound (a := 17171) (b := 39148) sub' (by decide)
  · exact node_12 deg sub'

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1795) (b := 39164) sub' (by decide)
  · exact good_sound (a := 1795) (b := 39164) sub' (by decide)
  · exact sound deg 2 104 _ sub' cert_18
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1891) (b := 38940) sub' (by decide)
  · exact good_sound (a := 1859) (b := 39100) sub' (by decide)
  · exact good_sound (a := 1923) (b := 39036) sub' (by decide)
  · exact good_sound (a := 1795) (b := 39164) sub' (by decide)
  · exact good_sound (a := 1795) (b := 39164) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3907) (b := 32956) sub' (by decide)
  · exact good_sound (a := 5955) (b := 32956) sub' (by decide)
  · exact good_sound (a := 9987) (b := 39164) sub' (by decide)
  · exact good_sound (a := 18179) (b := 39164) sub' (by decide)
  · exact node_11 deg sub'

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 41001) (b := 8150) sub' (by decide)
  · exact good_sound (a := 8251) (b := 6340) sub' (by decide)
  · exact sound deg 2 101 _ sub' cert_16
  · exact good_sound (a := 8235) (b := 6356) sub' (by decide)
  · exact sound deg 2 102 _ sub' cert_17
  · exact good_sound (a := 8251) (b := 6340) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 8235) (b := 8148) sub' (by decide)
  · exact good_sound (a := 8235) (b := 7892) sub' (by decide)
  · exact good_sound (a := 8235) (b := 7380) sub' (by decide)
  · exact good_sound (a := 8251) (b := 6340) sub' (by decide)
  · exact good_sound (a := 8251) (b := 6340) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 41001) (b := 24534) sub' (by decide)
  · exact node_10 deg sub'

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_5 deg sub'
  · exact good_sound (a := 32873) (b := 7958) sub' (by decide)
  · exact good_sound (a := 123) (b := 6148) sub' (by decide)
  · exact sound deg 2 99 _ sub' cert_15
  · exact good_sound (a := 107) (b := 6164) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 32873) (b := 32662) sub' (by decide)
  · exact good_sound (a := 107) (b := 7956) sub' (by decide)
  · exact good_sound (a := 107) (b := 7700) sub' (by decide)
  · exact good_sound (a := 107) (b := 7188) sub' (by decide)
  · exact good_sound (a := 123) (b := 6148) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 32873) (b := 32534) sub' (by decide)
  · exact good_sound (a := 32873) (b := 24342) sub' (by decide)
  · exact node_9 deg sub'

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 32937) (b := 8022) sub' (by decide)
  · exact good_sound (a := 187) (b := 6212) sub' (by decide)
  · exact sound deg 4 44 _ sub' cert_9
  · exact good_sound (a := 171) (b := 6228) sub' (by decide)
  · exact sound deg 4 49 _ sub' cert_10
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 171) (b := 8020) sub' (by decide)
  · exact good_sound (a := 171) (b := 7764) sub' (by decide)
  · exact good_sound (a := 171) (b := 7252) sub' (by decide)
  · exact good_sound (a := 187) (b := 6212) sub' (by decide)
  · exact good_sound (a := 187) (b := 6212) sub' (by decide)
  · exact good_sound (a := 32937) (b := 32598) sub' (by decide)
  · exact good_sound (a := 32937) (b := 24406) sub' (by decide)
  · exact node_4 deg sub'

private def g_s13 : Graph := extend g_0 5 14

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 147 (extend g_s13 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 5 151 (extend g_s13 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 6 155 (extend g_s13 6 15) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 32937) (b := 8022) sub' (by decide)
  · exact good_sound (a := 187) (b := 6212) sub' (by decide)
  · exact sound deg 3 147 _ sub' cert_22
  · exact good_sound (a := 171) (b := 6228) sub' (by decide)
  · exact sound deg 5 151 _ sub' cert_23
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 171) (b := 8020) sub' (by decide)
  · exact good_sound (a := 171) (b := 7764) sub' (by decide)
  · exact good_sound (a := 171) (b := 7252) sub' (by decide)
  · exact good_sound (a := 187) (b := 6212) sub' (by decide)
  · exact good_sound (a := 187) (b := 6212) sub' (by decide)
  · exact good_sound (a := 32937) (b := 32598) sub' (by decide)
  · exact good_sound (a := 32937) (b := 24406) sub' (by decide)
  · exact sound deg 6 155 _ sub' cert_24

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 32809) (b := 32726) sub' (by decide)
  · exact node_1 deg sub'
  · exact sound deg 2 16 _ sub' cert_3
  · exact good_sound (a := 32809) (b := 32726) sub' (by decide)
  · exact sound deg 5 17 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 5 21 _ sub' cert_5
  · exact node_2 deg sub'
  · exact good_sound (a := 33833) (b := 31702) sub' (by decide)
  · exact sound deg 5 39 _ sub' cert_8
  · exact good_sound (a := 36905) (b := 28630) sub' (by decide)
  · exact node_3 deg sub'
  · exact node_13 deg sub'
  · exact good_sound (a := 32809) (b := 32726) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29738

theorem PEqualNP.Outside.L_lib_29738 : let N : List (List ℕ) := [[1, 15], [3, 8], [5, 11], [4, 5], [2, 5], [6, 7], [0, 7], [0, 13], [3, 9], [4, 10], [3, 4], [6, 12], [5, 6], [0, 14], [0, 1], [1, 3]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29738.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
