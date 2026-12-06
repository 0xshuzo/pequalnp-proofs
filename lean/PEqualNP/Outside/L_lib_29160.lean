import Mathlib

namespace PEqualNP.Outside.L_lib_29160

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 4], [4, 5], [5, 11], [6, 12], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [5, 6], [6, 13], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 7 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 14).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 14) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 14) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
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
  a.testBit 2 && b.testBit 7 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 2 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 7 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(12, [640, 641, 642, 642, 449, 643, 0, 643, 644, 645, 646, 643, 0, 0]), (5, [632, 633, 634, 634, 634, 0, 0, 635, 636, 637, 638, 635, 0, 639]), (11, [622, 3, 376, 624, 625, 0, 0, 626, 627, 628, 629, 0, 630, 631]), (6, [0, 0, 373, 618, 373, 373, 0, 462, 623, 620, 621, 462, 374, 375]), (6, [0, 0, 121, 618, 405, 121, 0, 462, 619, 620, 621, 462, 126, 127]), (13, [0, 612, 613, 613, 403, 614, 0, 614, 615, 616, 617, 614, 614, 0]), (11, [372, 451, 452, 452, 378, 0, 0, 379, 379, 453, 454, 0, 610, 611]), (6, [0, 0, 343, 605, 343, 606, 0, 459, 225, 607, 608, 462, 609, 10]), (6, [0, 0, 343, 593, 343, 594, 0, 459, 225, 595, 596, 462, 9, 10]), (5, [597, 598, 599, 599, 599, 0, 0, 286, 600, 601, 602, 603, 0, 604]), (12, [586, 587, 588, 588, 588, 588, 0, 351, 589, 590, 591, 592, 0, 0]), (9, [141, 310, 0, 584, 312, 585, 12, 310, 316, 0, 0, 317, 531, 532]), (0, [0, 0, 231, 146, 231, 146, 231, 0, 233, 13, 177, 231, 579, 146]), (1, [152, 0, 0, 234, 278, 155, 156, 157, 158, 0, 240, 279, 161, 162]), (1, [130, 0, 0, 581, 261, 582, 15, 270, 271, 0, 583, 273, 520, 521]), (0, [0, 0, 231, 134, 231, 134, 231, 0, 233, 156, 167, 231, 579, 134]), (9, [163, 244, 0, 245, 246, 176, 177, 244, 249, 0, 0, 250, 578, 252]), (1, [151, 0, 0, 234, 235, 155, 156, 238, 239, 0, 240, 241, 576, 243]), (10, [128, 254, 0, 0, 255, 256, 253, 254, 200, 254, 0, 257, 580, 259]), (0, [0, 0, 231, 253, 231, 253, 231, 0, 233, 21, 20, 231, 579, 253]), (9, [163, 244, 0, 245, 246, 577, 177, 244, 249, 0, 0, 250, 578, 252]), (1, [151, 0, 0, 234, 235, 575, 156, 238, 239, 0, 240, 241, 576, 243]), (9, [23, 173, 0, 571, 572, 573, 177, 173, 178, 0, 0, 574, 180, 181]), (6, [0, 0, 163, 163, 163, 163, 0, 459, 225, 24, 141, 462, 286, 541]), (1, [130, 0, 0, 567, 568, 569, 167, 168, 169, 0, 537, 570, 171, 172]), (1, [26, 0, 0, 564, 278, 565, 156, 157, 158, 0, 566, 279, 161, 162]), (6, [0, 0, 151, 151, 151, 151, 0, 459, 225, 130, 152, 462, 286, 541]), (9, [141, 557, 0, 538, 144, 558, 559, 557, 560, 0, 0, 561, 562, 563]), (1, [130, 0, 0, 535, 132, 550, 551, 552, 553, 0, 537, 554, 555, 556]), (10, [128, 542, 0, 0, 543, 544, 545, 542, 546, 542, 0, 547, 548, 549]), (6, [0, 0, 128, 128, 128, 128, 0, 533, 534, 32, 31, 540, 286, 541]), (9, [141, 142, 0, 538, 144, 539, 146, 142, 147, 0, 0, 148, 149, 150])],
    [(1, [130, 0, 0, 535, 132, 536, 134, 135, 136, 0, 537, 138, 139, 140]), (9, [141, 310, 0, 522, 312, 523, 34, 310, 316, 0, 0, 317, 531, 532]), (0, [0, 0, 524, 524, 525, 526, 231, 0, 527, 35, 481, 528, 529, 530]), (1, [152, 0, 0, 234, 469, 470, 471, 472, 473, 0, 240, 475, 476, 477]), (1, [130, 0, 0, 512, 261, 513, 37, 270, 271, 0, 519, 273, 520, 521]), (0, [0, 0, 514, 514, 514, 514, 231, 0, 515, 497, 516, 517, 134, 518]), (9, [163, 504, 0, 505, 506, 176, 507, 504, 508, 0, 0, 509, 510, 511]), (1, [151, 0, 0, 495, 496, 155, 497, 498, 499, 0, 500, 501, 502, 503]), (10, [128, 489, 0, 0, 490, 256, 466, 489, 491, 489, 0, 492, 493, 494]), (0, [0, 0, 465, 465, 466, 467, 231, 0, 468, 43, 42, 486, 487, 488]), (9, [163, 478, 0, 245, 479, 480, 481, 478, 482, 0, 0, 483, 484, 485]), (1, [151, 0, 0, 234, 469, 470, 471, 472, 473, 0, 474, 475, 476, 477]), (6, [0, 0, 343, 457, 343, 458, 0, 459, 225, 460, 461, 462, 463, 464]), (11, [450, 451, 452, 452, 378, 0, 0, 378, 378, 453, 454, 0, 455, 456]), (12, [442, 443, 444, 444, 445, 445, 0, 445, 446, 447, 448, 449, 0, 0]), (5, [435, 410, 209, 411, 209, 0, 0, 436, 437, 438, 439, 440, 0, 441]), (4, [425, 426, 427, 427, 0, 0, 428, 429, 430, 431, 432, 0, 433, 434]), (6, [0, 0, 121, 422, 405, 121, 0, 225, 225, 423, 424, 228, 126, 127]), (6, [0, 0, 121, 417, 405, 418, 0, 405, 123, 419, 420, 405, 421, 127]), (5, [409, 410, 411, 411, 412, 0, 0, 412, 185, 413, 414, 415, 0, 416]), (9, [53, 173, 0, 174, 175, 176, 177, 173, 178, 0, 0, 179, 180, 181]), (6, [0, 0, 163, 163, 163, 163, 0, 405, 123, 107, 141, 405, 126, 127]), (1, [55, 0, 0, 153, 154, 155, 156, 157, 158, 0, 159, 160, 161, 162]), (6, [0, 0, 151, 151, 151, 151, 0, 405, 123, 130, 152, 405, 126, 127]), (6, [0, 0, 128, 128, 128, 128, 0, 408, 129, 112, 111, 408, 126, 127]), (6, [0, 0, 121, 404, 405, 121, 0, 405, 123, 406, 407, 405, 126, 127]), (13, [0, 397, 398, 398, 399, 399, 0, 399, 400, 401, 402, 403, 399, 0]), (12, [391, 392, 393, 393, 221, 394, 0, 394, 394, 395, 396, 394, 0, 0]), (5, [384, 385, 386, 386, 386, 0, 0, 387, 387, 388, 389, 387, 0, 390]), (11, [372, 62, 376, 377, 378, 0, 0, 379, 379, 380, 381, 0, 382, 383]), (6, [0, 0, 373, 366, 373, 373, 0, 228, 228, 367, 368, 228, 374, 375]), (6, [0, 0, 369, 366, 369, 369, 0, 228, 228, 367, 368, 228, 370, 371])],
    [(6, [0, 0, 121, 366, 123, 121, 0, 228, 228, 367, 368, 228, 126, 127]), (13, [0, 361, 362, 362, 120, 363, 0, 363, 363, 364, 365, 363, 363, 0]), (6, [0, 0, 222, 356, 222, 357, 0, 225, 225, 358, 359, 228, 360, 68]), (6, [0, 0, 343, 344, 343, 345, 0, 225, 225, 346, 347, 228, 85, 68]), (12, [348, 349, 350, 350, 350, 350, 0, 351, 352, 353, 354, 355, 0, 0]), (5, [283, 284, 341, 341, 341, 0, 0, 286, 342, 288, 289, 290, 0, 291]), (9, [141, 310, 0, 337, 312, 338, 339, 310, 316, 0, 0, 317, 340, 319]), (1, [130, 0, 0, 332, 261, 333, 334, 270, 271, 0, 335, 273, 336, 275]), (6, [0, 0, 200, 200, 200, 200, 0, 225, 225, 330, 331, 228, 203, 204]), (3, [320, 321, 322, 0, 0, 0, 323, 324, 198, 325, 326, 327, 328, 329]), (9, [141, 310, 0, 311, 312, 313, 75, 310, 316, 0, 0, 317, 318, 319]), (0, [0, 0, 292, 146, 292, 146, 292, 0, 293, 76, 177, 292, 146, 301]), (1, [152, 0, 0, 294, 278, 304, 156, 157, 158, 0, 296, 279, 314, 315]), (1, [130, 0, 0, 306, 261, 307, 78, 270, 271, 0, 308, 273, 309, 275]), (0, [0, 0, 292, 134, 292, 134, 292, 0, 293, 156, 167, 292, 134, 301]), (9, [163, 244, 0, 298, 246, 305, 177, 244, 249, 0, 0, 250, 300, 252]), (1, [151, 0, 0, 294, 235, 304, 156, 238, 239, 0, 296, 241, 297, 243]), (10, [128, 254, 0, 0, 255, 302, 253, 254, 200, 254, 0, 257, 303, 259]), (0, [0, 0, 292, 253, 292, 253, 292, 0, 293, 84, 83, 292, 253, 301]), (9, [163, 244, 0, 298, 246, 299, 177, 244, 249, 0, 0, 250, 300, 252]), (1, [151, 0, 0, 294, 235, 295, 156, 238, 239, 0, 296, 241, 297, 243]), (5, [283, 284, 285, 285, 285, 0, 0, 286, 287, 288, 289, 290, 0, 291]), (13, [0, 276, 264, 264, 264, 264, 0, 87, 280, 281, 282, 266, 264, 0]), (0, [0, 0, 231, 277, 231, 277, 231, 0, 233, 88, 248, 231, 277, 146]), (1, [152, 0, 0, 234, 278, 155, 237, 157, 158, 0, 240, 279, 161, 162]), (1, [130, 0, 0, 260, 261, 262, 90, 270, 271, 0, 272, 273, 274, 275]), (0, [0, 0, 263, 263, 263, 263, 91, 0, 267, 237, 268, 269, 263, 134]), (13, [0, 231, 264, 231, 264, 231, 0, 231, 265, 231, 231, 266, 231, 0]), (9, [163, 244, 0, 245, 246, 176, 248, 244, 249, 0, 0, 250, 251, 252]), (1, [151, 0, 0, 234, 235, 155, 237, 238, 239, 0, 240, 241, 242, 243]), (10, [128, 254, 0, 0, 255, 256, 232, 254, 200, 254, 0, 257, 258, 259]), (0, [0, 0, 231, 232, 231, 232, 231, 0, 233, 97, 96, 231, 232, 253])],
    [(9, [163, 244, 0, 245, 246, 247, 248, 244, 249, 0, 0, 250, 251, 252]), (1, [151, 0, 0, 234, 235, 236, 237, 238, 239, 0, 240, 241, 242, 243]), (6, [0, 0, 222, 223, 222, 224, 0, 225, 225, 226, 227, 228, 229, 230]), (12, [215, 216, 217, 217, 218, 218, 0, 218, 218, 219, 220, 221, 0, 0]), (5, [208, 183, 209, 184, 209, 0, 0, 210, 210, 211, 212, 213, 0, 214]), (10, [195, 196, 0, 0, 197, 198, 199, 196, 102, 196, 0, 205, 206, 207]), (6, [0, 0, 200, 200, 200, 200, 0, 123, 123, 201, 202, 123, 203, 204]), (6, [0, 0, 121, 190, 123, 191, 0, 123, 123, 192, 193, 123, 194, 127]), (5, [182, 183, 184, 184, 185, 0, 0, 185, 185, 186, 187, 188, 0, 189]), (9, [106, 173, 0, 174, 175, 176, 177, 173, 178, 0, 0, 179, 180, 181]), (6, [0, 0, 163, 163, 163, 163, 0, 123, 123, 107, 141, 123, 126, 127]), (1, [130, 0, 0, 164, 165, 166, 167, 168, 169, 0, 137, 170, 171, 172]), (1, [109, 0, 0, 153, 154, 155, 156, 157, 158, 0, 159, 160, 161, 162]), (6, [0, 0, 151, 151, 151, 151, 0, 123, 123, 130, 152, 123, 126, 127]), (6, [0, 0, 128, 128, 128, 128, 0, 129, 129, 112, 111, 129, 126, 127]), (9, [141, 142, 0, 143, 144, 145, 146, 142, 147, 0, 0, 148, 149, 150]), (1, [130, 0, 0, 131, 132, 133, 134, 135, 136, 0, 137, 138, 139, 140]), (6, [0, 0, 121, 122, 123, 121, 0, 123, 123, 124, 125, 123, 126, 127]), (13, [0, 115, 116, 116, 117, 117, 0, 117, 117, 118, 119, 120, 117, 0])]]

def leaves : List (List (Nat × Nat)) := [
  [(12334, 2513), (12332, 2513), (15, 12720), (12844, 2513), (13356, 2513), (15, 14768), (116, 1674), (12327, 2520), (12335, 2512), (12327, 4056), (12327, 3544), (4212, 1674), (8308, 1674), (124, 1667), (12333, 2512), (636, 131), (628, 138), (109, 2194), (2141, 12450), (12349, 194), (125, 130), (125, 386), (628, 1162), (125, 2178), (125, 12418), (125, 8322), (1148, 643), (125, 642), (1140, 650), (109, 2706), (2141, 12962), (12349, 706)],
  [(125, 898), (125, 2690), (125, 12930), (125, 8834), (124, 131), (1148, 131), (629, 138), (12845, 2258), (2653, 12450), (12861, 194), (637, 130), (637, 386), (629, 1162), (12861, 2242), (637, 12418), (637, 8322), (124, 643), (1141, 138), (13357, 2258), (3165, 12450), (13373, 194), (1149, 130), (1149, 386), (13373, 2242), (1149, 12418), (1149, 8322), (1149, 642), (1141, 650), (13357, 2770), (3165, 12962), (13373, 706), (1149, 898)],
  [(13373, 2754), (1149, 12930), (1149, 8834), (4166, 433), (46, 2513), (44, 2513), (4167, 432), (4167, 1976), (4167, 1464), (4167, 2480), (4167, 8624), (8199, 2520), (8199, 496), (8199, 4056), (8199, 3544), (8199, 4592), (268, 1667), (268, 1666), (268, 1778), (268, 1762), (268, 1730), (124, 1922), (12335, 4048), (12335, 3536), (4220, 1922), (8316, 1922), (268, 3810), (268, 5826), (268, 9859), (4174, 433), (52, 5834), (4175, 432)],
  [(556, 2513), (1068, 2513), (4175, 2480), (4174, 8625), (8270, 4529), (4142, 2513), (4140, 2513), (8207, 4528), (4652, 2513), (5164, 2513), (8207, 6576), (2132, 13995), (2071, 488), (2079, 480), (12351, 448), (2071, 2024), (2071, 1512), (12351, 2496), (2079, 4544), (2079, 8640), (2133, 13994), (4157, 1730), (2389, 13994), (2645, 12458), (108, 2194), (2140, 4259), (4669, 194), (124, 130), (124, 386), (2645, 13482), (124, 2178), (124, 4227)],
  [(124, 8322), (124, 642), (3157, 12970), (108, 2706), (2140, 4771), (5181, 706), (124, 898), (124, 2690), (124, 4739), (124, 8834), (12349, 1730), (124, 1666), (108, 3730), (2141, 13986), (124, 3714), (124, 5763), (124, 9858), (2644, 4267), (620, 2194), (2652, 4259), (4157, 194), (12348, 449), (2133, 14250), (14396, 449), (4413, 194), (5181, 194), (6205, 194), (636, 130), (636, 386), (2644, 5291), (636, 2178), (636, 4227)],
  [(636, 8323), (12350, 449), (4157, 706), (621, 2194), (637, 2178), (12604, 706), (12860, 449), (13372, 449), (63, 4544), (62, 449), (60, 449), (6228, 1706), (6228, 1962), (572, 4544), (1084, 4544), (2108, 4544), (8255, 4544), (2133, 5802), (2389, 5802), (2645, 4266), (2140, 4258), (2645, 5290), (124, 4226), (3157, 4778), (2140, 4770), (124, 4738), (10325, 5802), (2141, 5794), (124, 5762), (2653, 4258), (3165, 4770), (2644, 4266)],
  [(2652, 4258), (2644, 5290), (636, 4226), (1148, 642), (3156, 4778), (1132, 2706), (3164, 4770), (637, 4226), (1148, 8323), (1148, 898), (1148, 2690), (1148, 4738), (1148, 8835), (4404, 1675), (14, 449), (12, 1762), (4404, 1738), (4404, 1674), (524, 449), (1036, 449), (4404, 3722), (4364, 1762), (4404, 9867), (12351, 1984), (12351, 1472), (628, 4490), (2652, 4514), (4412, 194), (636, 5506), (636, 4482), (1140, 5002), (3164, 5026)],
  [(4412, 706), (1148, 4994), (60, 5826), (316, 13955), (2132, 13994), (14359, 488), (14367, 480), (14359, 2024), (14359, 1512), (4159, 8640), (4158, 8640), (4156, 8640), (10324, 5802), (10324, 6058), (4668, 8640), (5180, 8640), (6204, 8640), (10263, 488), (10271, 480), (10263, 2024), (10263, 1512), (10271, 4544), (12350, 2497), (12348, 2497), (15, 14752), (12860, 2497), (13372, 2497), (12343, 2504), (12343, 4040), (12343, 3528), (116, 1930), (4212, 1930)],
  [(8308, 1930), (126, 2433), (116, 3722), (4212, 3722), (8308, 3722), (2068, 1770), (119, 2440), (111, 2448), (127, 2432), (119, 3976), (119, 3464), (126, 14721), (126, 10625), (4174, 2465), (62, 2497), (60, 2497), (4175, 2464), (572, 2497), (1084, 2497), (4174, 10657), (8270, 6561), (4158, 2497), (4156, 2497), (8207, 6560), (4668, 2497), (5180, 2497), (12334, 2257), (12332, 2257), (15, 12464), (12588, 2257), (12844, 2257), (13356, 2257)],
  [(15, 14512), (12327, 2264), (12335, 2256), (12327, 3800), (12327, 3288), (12333, 2256), (4166, 177), (46, 2257), (44, 2257), (4167, 176), (4167, 1720), (4167, 1208), (4167, 2224), (4167, 8368), (8199, 2264), (8199, 240), (8199, 3800), (8199, 3288), (8199, 4336), (12343, 456), (12343, 1992), (12343, 1480), (31, 14752), (30, 2529), (28, 2529), (95, 14752), (111, 144), (276, 1674), (540, 14752), (1052, 14752), (111, 12432), (111, 8336)],
  [(4174, 177), (4175, 176), (300, 2257), (556, 2257), (1068, 2257), (4175, 2224), (4174, 8369), (8270, 4273), (4142, 2257), (4140, 2257), (8207, 4272), (4396, 2257), (4652, 2257), (5164, 2257), (8207, 6320), (110, 2449), (2078, 193), (2076, 193), (2588, 193), (3100, 193), (111, 14736), (111, 10640), (2071, 232), (2079, 224), (12351, 192), (2071, 1768), (2071, 1256), (12351, 2240), (2079, 4288), (2079, 8384), (13, 1730), (61, 1730)],
  [(45, 1730), (269, 1730), (525, 242), (525, 226), (525, 194), (525, 130), (525, 386), (525, 1218), (525, 2178), (525, 4290), (525, 8322), (1037, 642), (1037, 754), (1037, 738), (1037, 706), (1037, 898), (1037, 2690), (1037, 4802), (1037, 8834), (2093, 1730), (12301, 1730), (8205, 1730), (61, 1666), (45, 3730), (61, 1922), (61, 3714), (61, 5826), (61, 9858), (565, 202), (557, 2194), (573, 194), (573, 130)],
  [(573, 386), (565, 1226), (573, 2178), (573, 4290), (573, 8322), (1085, 642), (1077, 714), (1069, 2706), (1085, 706), (1085, 898), (1085, 2690), (1085, 4802), (1085, 8834), (2644, 171), (2652, 163), (61, 194), (317, 194), (1085, 194), (2109, 194), (8253, 194), (2644, 1195), (636, 12418), (636, 8322), (1140, 651), (3164, 675), (13, 706), (61, 706), (45, 706), (269, 706), (2093, 706), (12301, 706), (8205, 706)],
  [(1148, 12930), (1148, 8834), (12349, 192), (12349, 448), (2644, 170), (2141, 162), (2644, 1194), (3156, 682), (2141, 674), (12349, 2240), (10324, 1706), (109, 1666), (109, 3730), (2140, 1698), (12333, 1730), (109, 1922), (109, 3714), (109, 13954), (109, 9858), (2652, 162), (12333, 194), (109, 130), (109, 386), (109, 2178), (109, 12418), (109, 8322), (109, 642), (3164, 674), (12333, 706), (109, 898), (109, 2690), (109, 12930)],
  [(109, 8834), (2645, 170), (2653, 162), (2645, 1194), (3157, 170), (1133, 2194), (3165, 162), (1149, 2178), (3157, 682), (1133, 2706), (3165, 674), (1149, 2690), (2140, 12450), (124, 12418), (2140, 12962), (124, 12930), (6229, 9898), (124, 13954), (2644, 12458), (2652, 12450), (2644, 13482), (3156, 12970), (3164, 12962), (4159, 8384), (4158, 8384), (4156, 8384), (4412, 8384), (4668, 8384), (5180, 8384), (6204, 8384), (14359, 232), (14367, 224)],
  [(14359, 1768), (14359, 1256), (63, 4288), (62, 193), (60, 193), (316, 4288), (572, 4288), (1084, 4288), (2108, 4288), (8255, 4288), (10263, 232), (10271, 224), (10263, 1768), (10263, 1256), (10271, 4288), (127, 14720), (127, 10624), (12350, 2241), (12348, 2241), (15, 14496), (12604, 2241), (12860, 2241), (13372, 2241), (12343, 2248), (372, 1674), (12343, 3784), (12343, 3272), (126, 2177), (372, 3722), (119, 2184), (111, 2192), (127, 2176)],
  [(2324, 1770), (119, 3720), (119, 3208), (126, 14465), (126, 10369), (4174, 2209), (62, 2241), (60, 2241), (4175, 2208), (316, 2241), (572, 2241), (1084, 2241), (4174, 10401), (8270, 6305), (4158, 2241), (4156, 2241), (8207, 6304), (4412, 2241), (4668, 2241), (5180, 2241)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 115 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 115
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

private def g_s1 : Graph := extend g_0 7 2

private def g_s2 : Graph := extend g_s1 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 114 (extend g_s2 3 0) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 3 7

private def g_s4 : Graph := extend g_s3 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 113 (extend g_s4 2 5) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 2 7

private def g_s6 : Graph := extend g_s5 0 3

private def g_s7 : Graph := extend g_s6 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 110 (extend g_s7 11 1) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 110) (b := 2449) sub' (by decide)
  · exact sound deg 3 110 _ sub' cert_2
  · exact good_sound (a := 2068) (b := 1674) sub' (by decide)
  · exact good_sound (a := 2076) (b := 1667) sub' (by decide)
  · exact good_sound (a := 109) (b := 2448) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 109) (b := 2448) sub' (by decide)
  · exact good_sound (a := 109) (b := 2448) sub' (by decide)
  · exact good_sound (a := 110) (b := 3985) sub' (by decide)
  · exact good_sound (a := 110) (b := 3473) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 109) (b := 14736) sub' (by decide)
  · exact good_sound (a := 109) (b := 10640) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_7 deg sub'
  · exact good_sound (a := 125) (b := 1666) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12333) (b := 3794) sub' (by decide)
  · exact good_sound (a := 2141) (b := 13986) sub' (by decide)
  · exact good_sound (a := 12349) (b := 1730) sub' (by decide)
  · exact good_sound (a := 125) (b := 1666) sub' (by decide)
  · exact good_sound (a := 125) (b := 1922) sub' (by decide)
  · exact good_sound (a := 125) (b := 1666) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12349) (b := 3778) sub' (by decide)
  · exact good_sound (a := 125) (b := 13954) sub' (by decide)
  · exact good_sound (a := 125) (b := 9858) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 108 (extend g_s5 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 105 (extend g_s5 0 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 117) (b := 1674) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 117) (b := 1674) sub' (by decide)
  · exact good_sound (a := 117) (b := 1674) sub' (by decide)
  · exact good_sound (a := 117) (b := 1674) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 373) (b := 1674) sub' (by decide)
  · exact sound deg 3 108 _ sub' cert_3
  · exact sound deg 4 105 _ sub' cert_4
  · exact good_sound (a := 2165) (b := 1674) sub' (by decide)
  · exact good_sound (a := 4213) (b := 1674) sub' (by decide)
  · exact good_sound (a := 8309) (b := 1674) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 104 (extend g_s4 2 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 103 (extend g_s4 2 13) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 12720) sub' (by decide)
  · exact good_sound (a := 6) (b := 497) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 113 _ sub' cert_1
  · exact good_sound (a := 71) (b := 12720) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 260) (b := 1674) sub' (by decide)
  · exact good_sound (a := 516) (b := 12720) sub' (by decide)
  · exact good_sound (a := 1028) (b := 12720) sub' (by decide)
  · exact good_sound (a := 2119) (b := 12720) sub' (by decide)
  · exact sound deg 2 104 _ sub' cert_5
  · exact sound deg 2 103 _ sub' cert_6

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12334) (b := 2513) sub' (by decide)
  · exact good_sound (a := 12332) (b := 2513) sub' (by decide)
  · exact good_sound (a := 12332) (b := 2513) sub' (by decide)
  · exact good_sound (a := 12340) (b := 1674) sub' (by decide)
  · exact good_sound (a := 12332) (b := 2513) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 12596) (b := 1674) sub' (by decide)
  · exact good_sound (a := 12844) (b := 2513) sub' (by decide)
  · exact good_sound (a := 13356) (b := 2513) sub' (by decide)
  · exact good_sound (a := 14388) (b := 1674) sub' (by decide)
  · exact good_sound (a := 12332) (b := 2513) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 101 (extend g_s2 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 100 (extend g_s2 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 99 (extend g_s2 3 13) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 114 _ sub' cert_0
  · exact good_sound (a := 14) (b := 497) sub' (by decide)
  · exact good_sound (a := 12) (b := 497) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 78) (b := 12721) sub' (by decide)
  · exact node_3 deg sub'
  · exact sound deg 3 101 _ sub' cert_7
  · exact good_sound (a := 524) (b := 12721) sub' (by decide)
  · exact good_sound (a := 1036) (b := 12721) sub' (by decide)
  · exact good_sound (a := 2126) (b := 12721) sub' (by decide)
  · exact sound deg 2 100 _ sub' cert_8
  · exact sound deg 2 99 _ sub' cert_9

private def g_s8 : Graph := extend g_s1 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 98 (extend g_s8 11 0) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 11 7

private def g_s10 : Graph := extend g_s9 12 0

private def g_s11 : Graph := extend g_s10 6 3

private def g_s12 : Graph := extend g_s11 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 3 95 (extend g_s12 13 7) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12350) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 95 _ sub' cert_11
  · exact good_sound (a := 12604) (b := 1730) sub' (by decide)
  · exact good_sound (a := 12860) (b := 449) sub' (by decide)
  · exact good_sound (a := 13372) (b := 449) sub' (by decide)
  · exact good_sound (a := 14396) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact absurd rfl hne

private theorem node_11 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 124) (b := 1667) sub' (by decide)
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 108) (b := 3730) sub' (by decide)
  · exact good_sound (a := 2140) (b := 5795) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact good_sound (a := 124) (b := 1922) sub' (by decide)
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 124) (b := 3714) sub' (by decide)
  · exact good_sound (a := 124) (b := 5763) sub' (by decide)
  · exact good_sound (a := 124) (b := 9859) sub' (by decide)

private def g_s13 : Graph := extend g_s10 6 5

private def g_s14 : Graph := extend g_s13 3 6

private def g_s15 : Graph := extend g_s14 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 94 (extend g_s15 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 93 (extend g_s15 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 92 (extend g_s15 0 10) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2133) (b := 13994) sub' (by decide)
  · exact sound deg 2 94 _ sub' cert_12
  · exact good_sound (a := 2133) (b := 13994) sub' (by decide)
  · exact good_sound (a := 4149) (b := 1738) sub' (by decide)
  · exact good_sound (a := 2133) (b := 13994) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2389) (b := 13994) sub' (by decide)
  · exact sound deg 2 93 _ sub' cert_13
  · exact sound deg 2 92 _ sub' cert_14
  · exact good_sound (a := 2133) (b := 13994) sub' (by decide)
  · exact good_sound (a := 4149) (b := 1738) sub' (by decide)
  · exact good_sound (a := 12341) (b := 1738) sub' (by decide)

private theorem node_14 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12350) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_15 deg sub'
  · exact good_sound (a := 12596) (b := 1738) sub' (by decide)
  · exact good_sound (a := 12860) (b := 449) sub' (by decide)
  · exact good_sound (a := 13372) (b := 449) sub' (by decide)
  · exact good_sound (a := 14396) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact absurd rfl hne

private theorem node_13 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 480) sub' (by decide)
  · exact good_sound (a := 14) (b := 449) sub' (by decide)
  · exact good_sound (a := 12) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 116) (b := 1674) sub' (by decide)
  · exact good_sound (a := 116) (b := 1930) sub' (by decide)
  · exact good_sound (a := 524) (b := 480) sub' (by decide)
  · exact good_sound (a := 1036) (b := 480) sub' (by decide)
  · exact good_sound (a := 116) (b := 3722) sub' (by decide)
  · exact good_sound (a := 116) (b := 5771) sub' (by decide)
  · exact good_sound (a := 116) (b := 9867) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 89 (extend g_s10 6 9) = true := by
  decide +kernel

private def g_s16 : Graph := extend g_s10 6 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 4 86 (extend g_s16 9 6) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1148) (b := 643) sub' (by decide)
  · exact good_sound (a := 1148) (b := 642) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3156) (b := 4779) sub' (by decide)
  · exact good_sound (a := 1132) (b := 2706) sub' (by decide)
  · exact good_sound (a := 3164) (b := 4771) sub' (by decide)
  · exact sound deg 4 86 _ sub' cert_16
  · exact good_sound (a := 1148) (b := 642) sub' (by decide)
  · exact good_sound (a := 1148) (b := 898) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1148) (b := 2690) sub' (by decide)
  · exact good_sound (a := 1148) (b := 4739) sub' (by decide)
  · exact good_sound (a := 1148) (b := 8835) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 85 (extend g_s10 6 12) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2132) (b := 5803) sub' (by decide)
  · exact node_11 deg sub'
  · exact good_sound (a := 2132) (b := 5803) sub' (by decide)
  · exact node_13 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 4159) (b := 448) sub' (by decide)
  · exact good_sound (a := 4159) (b := 448) sub' (by decide)
  · exact sound deg 4 89 _ sub' cert_15
  · exact node_16 deg sub'
  · exact good_sound (a := 4159) (b := 2496) sub' (by decide)
  · exact sound deg 2 85 _ sub' cert_17
  · exact good_sound (a := 4159) (b := 8640) sub' (by decide)

private def g_s17 : Graph := extend g_s9 12 7

private def g_s18 : Graph := extend g_s17 6 3

private def g_s19 : Graph := extend g_s18 10 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 3 82 (extend g_s19 13 7) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12350) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 1730) sub' (by decide)
  · exact good_sound (a := 12348) (b := 1730) sub' (by decide)
  · exact good_sound (a := 12348) (b := 1730) sub' (by decide)
  · exact good_sound (a := 12348) (b := 1730) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 82 _ sub' cert_18
  · exact good_sound (a := 12604) (b := 1730) sub' (by decide)
  · exact good_sound (a := 12860) (b := 449) sub' (by decide)
  · exact good_sound (a := 13372) (b := 449) sub' (by decide)
  · exact good_sound (a := 14396) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 1730) sub' (by decide)
  · exact absurd rfl hne

private theorem node_18 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 124) (b := 1667) sub' (by decide)
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 108) (b := 3730) sub' (by decide)
  · exact good_sound (a := 2140) (b := 5794) sub' (by decide)
  · exact node_19 deg sub'
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact good_sound (a := 124) (b := 1922) sub' (by decide)
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 124) (b := 3714) sub' (by decide)
  · exact good_sound (a := 124) (b := 5762) sub' (by decide)
  · exact good_sound (a := 124) (b := 9859) sub' (by decide)

private def g_s20 : Graph := extend g_s17 6 5

private def g_s21 : Graph := extend g_s20 3 6

private def g_s22 : Graph := extend g_s21 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 81 (extend g_s22 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 2 80 (extend g_s22 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 2 79 (extend g_s22 0 10) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2133) (b := 5802) sub' (by decide)
  · exact sound deg 2 81 _ sub' cert_19
  · exact good_sound (a := 2133) (b := 5802) sub' (by decide)
  · exact good_sound (a := 12341) (b := 1738) sub' (by decide)
  · exact good_sound (a := 2133) (b := 5802) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2389) (b := 5802) sub' (by decide)
  · exact sound deg 2 80 _ sub' cert_20
  · exact sound deg 2 79 _ sub' cert_21
  · exact good_sound (a := 2133) (b := 5802) sub' (by decide)
  · exact good_sound (a := 12341) (b := 1738) sub' (by decide)
  · exact good_sound (a := 10325) (b := 5802) sub' (by decide)

private theorem node_21 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12350) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_22 deg sub'
  · exact good_sound (a := 12596) (b := 1738) sub' (by decide)
  · exact good_sound (a := 12860) (b := 449) sub' (by decide)
  · exact good_sound (a := 13372) (b := 449) sub' (by decide)
  · exact good_sound (a := 14396) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact absurd rfl hne

private theorem node_20 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 480) sub' (by decide)
  · exact good_sound (a := 14) (b := 449) sub' (by decide)
  · exact good_sound (a := 12) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_21 deg sub'
  · exact good_sound (a := 116) (b := 1674) sub' (by decide)
  · exact good_sound (a := 116) (b := 1930) sub' (by decide)
  · exact good_sound (a := 524) (b := 480) sub' (by decide)
  · exact good_sound (a := 1036) (b := 480) sub' (by decide)
  · exact good_sound (a := 116) (b := 3722) sub' (by decide)
  · exact good_sound (a := 116) (b := 5770) sub' (by decide)
  · exact good_sound (a := 116) (b := 9867) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 3 77 (extend g_s17 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 4 74 (extend g_s17 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 85 (extend g_s17 6 12) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2132) (b := 5802) sub' (by decide)
  · exact node_18 deg sub'
  · exact good_sound (a := 2132) (b := 5802) sub' (by decide)
  · exact node_20 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 12351) (b := 448) sub' (by decide)
  · exact good_sound (a := 12351) (b := 448) sub' (by decide)
  · exact sound deg 3 77 _ sub' cert_22
  · exact sound deg 4 74 _ sub' cert_23
  · exact good_sound (a := 12351) (b := 2496) sub' (by decide)
  · exact sound deg 2 85 _ sub' cert_24
  · exact good_sound (a := 10324) (b := 5802) sub' (by decide)

private def g_s23 : Graph := extend g_s9 12 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 73 (extend g_s23 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 2 72 (extend g_s23 10 8) = true := by
  decide +kernel

private def g_s24 : Graph := extend g_s23 10 12

private def g_s25 : Graph := extend g_s24 3 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 71 (extend g_s25 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 70 (extend g_s25 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 69 (extend g_s25 6 12) = true := by
  decide +kernel

private theorem node_25 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 124) (b := 6018) sub' (by decide)
  · exact good_sound (a := 124) (b := 6018) sub' (by decide)
  · exact good_sound (a := 124) (b := 6018) sub' (by decide)
  · exact good_sound (a := 124) (b := 6018) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12351) (b := 448) sub' (by decide)
  · exact good_sound (a := 12351) (b := 448) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_27
  · exact sound deg 2 70 _ sub' cert_28
  · exact good_sound (a := 12351) (b := 2496) sub' (by decide)
  · exact sound deg 2 69 _ sub' cert_29
  · exact good_sound (a := 8316) (b := 6018) sub' (by decide)

private theorem node_24 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4404) (b := 1675) sub' (by decide)
  · exact good_sound (a := 14) (b := 449) sub' (by decide)
  · exact good_sound (a := 12) (b := 5826) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4404) (b := 1738) sub' (by decide)
  · exact good_sound (a := 4404) (b := 1674) sub' (by decide)
  · exact good_sound (a := 268) (b := 5826) sub' (by decide)
  · exact good_sound (a := 524) (b := 449) sub' (by decide)
  · exact good_sound (a := 1036) (b := 449) sub' (by decide)
  · exact good_sound (a := 4404) (b := 3722) sub' (by decide)
  · exact node_25 deg sub'
  · exact good_sound (a := 4404) (b := 9867) sub' (by decide)

private theorem node_23 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4412) (b := 1667) sub' (by decide)
  · exact good_sound (a := 4412) (b := 1666) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4396) (b := 3730) sub' (by decide)
  · exact sound deg 2 73 _ sub' cert_25
  · exact good_sound (a := 4412) (b := 1730) sub' (by decide)
  · exact good_sound (a := 4412) (b := 1666) sub' (by decide)
  · exact sound deg 2 72 _ sub' cert_26
  · exact good_sound (a := 4412) (b := 1666) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4412) (b := 3714) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 4412) (b := 9859) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_10 deg sub'
  · exact good_sound (a := 4158) (b := 449) sub' (by decide)
  · exact good_sound (a := 4156) (b := 449) sub' (by decide)
  · exact good_sound (a := 4156) (b := 449) sub' (by decide)
  · exact good_sound (a := 4156) (b := 449) sub' (by decide)
  · exact good_sound (a := 4156) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_17 deg sub'
  · exact node_23 deg sub'
  · exact good_sound (a := 4668) (b := 449) sub' (by decide)
  · exact good_sound (a := 5180) (b := 449) sub' (by decide)
  · exact good_sound (a := 6204) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn

private def g_s26 : Graph := extend g_s8 11 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 3 67 (extend g_s26 13 7) = true := by
  decide +kernel

private theorem node_26 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12350) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 67 _ sub' cert_30
  · exact good_sound (a := 14612) (b := 1770) sub' (by decide)
  · exact good_sound (a := 12860) (b := 449) sub' (by decide)
  · exact good_sound (a := 13372) (b := 449) sub' (by decide)
  · exact good_sound (a := 14396) (b := 449) sub' (by decide)
  · exact good_sound (a := 12348) (b := 449) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 3 66 (extend g_s8 11 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 98 _ sub' cert_10
  · exact good_sound (a := 2078) (b := 449) sub' (by decide)
  · exact good_sound (a := 2076) (b := 449) sub' (by decide)
  · exact good_sound (a := 2076) (b := 449) sub' (by decide)
  · exact good_sound (a := 2076) (b := 449) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_9 deg sub'
  · exact good_sound (a := 2324) (b := 1770) sub' (by decide)
  · exact good_sound (a := 2588) (b := 449) sub' (by decide)
  · exact good_sound (a := 3100) (b := 449) sub' (by decide)
  · exact absurd rfl hne
  · exact node_26 deg sub'
  · exact sound deg 3 66 _ sub' cert_31

private def g_s27 : Graph := extend g_s1 8 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 2 65 (extend g_s27 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 2 64 (extend g_s27 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 63 (extend g_s27 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 3 61 (extend g_s27 3 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 60 (extend g_s27 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 59 (extend g_s27 3 13) = true := by
  decide +kernel

private theorem node_27 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 65 _ sub' cert_32
  · exact good_sound (a := 14) (b := 2529) sub' (by decide)
  · exact good_sound (a := 12) (b := 2529) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 78) (b := 14753) sub' (by decide)
  · exact sound deg 2 64 _ sub' cert_33
  · exact sound deg 2 63 _ sub' cert_34
  · exact good_sound (a := 524) (b := 14753) sub' (by decide)
  · exact good_sound (a := 1036) (b := 14753) sub' (by decide)
  · exact sound deg 3 61 _ sub' cert_35
  · exact sound deg 2 60 _ sub' cert_36
  · exact sound deg 2 59 _ sub' cert_37

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2134) (b := 12713) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2142) (b := 12705) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 127) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2134) (b := 14249) sub' (by decide)
  · exact good_sound (a := 2134) (b := 13737) sub' (by decide)
  · exact node_27 deg sub'
  · exact good_sound (a := 126) (b := 12673) sub' (by decide)
  · exact good_sound (a := 126) (b := 8577) sub' (by decide)

private def g_s28 : Graph := extend g_0 7 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 2 58 (extend g_s28 3 0) = true := by
  decide +kernel

private def g_s29 : Graph := extend g_s28 3 7

private def g_s30 : Graph := extend g_s29 13 7

private def g_s31 : Graph := extend g_s30 8 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 2 57 (extend g_s31 2 5) = true := by
  decide +kernel

private def g_s32 : Graph := extend g_s31 2 7

private def g_s33 : Graph := extend g_s32 0 3

private def g_s34 : Graph := extend g_s33 10 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 3 56 (extend g_s34 11 1) = true := by
  decide +kernel

private theorem node_34 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 110) (b := 2193) sub' (by decide)
  · exact sound deg 3 56 _ sub' cert_40
  · exact good_sound (a := 2068) (b := 1674) sub' (by decide)
  · exact good_sound (a := 2076) (b := 1667) sub' (by decide)
  · exact good_sound (a := 109) (b := 2192) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 109) (b := 2192) sub' (by decide)
  · exact good_sound (a := 109) (b := 2448) sub' (by decide)
  · exact good_sound (a := 110) (b := 3729) sub' (by decide)
  · exact good_sound (a := 110) (b := 3217) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 109) (b := 14480) sub' (by decide)
  · exact good_sound (a := 109) (b := 10384) sub' (by decide)

private theorem node_33 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_34 deg sub'
  · exact good_sound (a := 125) (b := 1666) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12333) (b := 3794) sub' (by decide)
  · exact good_sound (a := 2141) (b := 13986) sub' (by decide)
  · exact good_sound (a := 12349) (b := 1730) sub' (by decide)
  · exact good_sound (a := 125) (b := 1666) sub' (by decide)
  · exact good_sound (a := 125) (b := 1922) sub' (by decide)
  · exact good_sound (a := 125) (b := 1666) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 12349) (b := 3778) sub' (by decide)
  · exact good_sound (a := 125) (b := 13954) sub' (by decide)
  · exact good_sound (a := 125) (b := 9858) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 3 54 (extend g_s32 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 4 52 (extend g_s32 0 10) = true := by
  decide +kernel

private theorem node_32 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 117) (b := 1674) sub' (by decide)
  · exact node_33 deg sub'
  · exact good_sound (a := 117) (b := 1674) sub' (by decide)
  · exact good_sound (a := 117) (b := 1674) sub' (by decide)
  · exact good_sound (a := 117) (b := 1674) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 373) (b := 1674) sub' (by decide)
  · exact sound deg 3 54 _ sub' cert_41
  · exact sound deg 4 52 _ sub' cert_42
  · exact good_sound (a := 2165) (b := 1674) sub' (by decide)
  · exact good_sound (a := 4213) (b := 1674) sub' (by decide)
  · exact good_sound (a := 8309) (b := 1674) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 2 51 (extend g_s31 2 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 2 50 (extend g_s31 2 13) = true := by
  decide +kernel

private theorem node_31 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 7) (b := 12464) sub' (by decide)
  · exact good_sound (a := 6) (b := 241) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 57 _ sub' cert_39
  · exact good_sound (a := 71) (b := 12464) sub' (by decide)
  · exact node_32 deg sub'
  · exact good_sound (a := 260) (b := 12464) sub' (by decide)
  · exact good_sound (a := 516) (b := 12464) sub' (by decide)
  · exact good_sound (a := 1028) (b := 12464) sub' (by decide)
  · exact good_sound (a := 2119) (b := 12464) sub' (by decide)
  · exact sound deg 2 51 _ sub' cert_43
  · exact sound deg 2 50 _ sub' cert_44

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 2 49 (extend g_s30 8 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 2 48 (extend g_s30 8 11) = true := by
  decide +kernel

private theorem node_30 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 119) (b := 392) sub' (by decide)
  · exact node_31 deg sub'
  · exact good_sound (a := 2143) (b := 12704) sub' (by decide)
  · exact sound deg 2 49 _ sub' cert_45
  · exact good_sound (a := 127) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 119) (b := 1928) sub' (by decide)
  · exact good_sound (a := 119) (b := 1416) sub' (by decide)
  · exact sound deg 2 48 _ sub' cert_46
  · exact good_sound (a := 127) (b := 12672) sub' (by decide)
  · exact good_sound (a := 127) (b := 8576) sub' (by decide)

private theorem node_29 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12334) (b := 2257) sub' (by decide)
  · exact good_sound (a := 12332) (b := 2257) sub' (by decide)
  · exact good_sound (a := 12332) (b := 2257) sub' (by decide)
  · exact good_sound (a := 12340) (b := 1674) sub' (by decide)
  · exact good_sound (a := 12332) (b := 2257) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_30 deg sub'
  · exact good_sound (a := 12588) (b := 2257) sub' (by decide)
  · exact good_sound (a := 12844) (b := 2257) sub' (by decide)
  · exact good_sound (a := 13356) (b := 2257) sub' (by decide)
  · exact good_sound (a := 14388) (b := 1674) sub' (by decide)
  · exact good_sound (a := 12332) (b := 2257) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 2 47 (extend g_s28 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 46 (extend g_s28 3 13) = true := by
  decide +kernel

private theorem node_28 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 58 _ sub' cert_38
  · exact good_sound (a := 14) (b := 241) sub' (by decide)
  · exact good_sound (a := 12) (b := 241) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 78) (b := 12465) sub' (by decide)
  · exact node_29 deg sub'
  · exact good_sound (a := 268) (b := 12465) sub' (by decide)
  · exact good_sound (a := 524) (b := 12465) sub' (by decide)
  · exact good_sound (a := 1036) (b := 12465) sub' (by decide)
  · exact good_sound (a := 2126) (b := 12465) sub' (by decide)
  · exact sound deg 2 47 _ sub' cert_47
  · exact sound deg 2 46 _ sub' cert_48

private def g_s35 : Graph := extend g_0 7 6

private def g_s36 : Graph := extend g_s35 13 7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 2 45 (extend g_s36 8 4) = true := by
  decide +kernel

private def g_s37 : Graph := extend g_s36 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 2 44 (extend g_s37 11 0) = true := by
  decide +kernel

private def g_s38 : Graph := extend g_s37 11 7

private def g_s39 : Graph := extend g_s38 5 0

private def g_s40 : Graph := extend g_s39 6 3

private def g_s41 : Graph := extend g_s40 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 3 41 (extend g_s41 10 6) = true := by
  decide +kernel

private theorem node_41 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s41 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s41 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 124) (b := 1667) sub' (by decide)
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 108) (b := 3730) sub' (by decide)
  · exact good_sound (a := 2140) (b := 1699) sub' (by decide)
  · exact sound deg 3 41 _ sub' cert_51
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact good_sound (a := 124) (b := 1922) sub' (by decide)
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 124) (b := 3714) sub' (by decide)
  · exact good_sound (a := 124) (b := 13954) sub' (by decide)
  · exact good_sound (a := 124) (b := 9858) sub' (by decide)

private theorem node_40 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s40 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s40 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_41 deg sub'
  · exact good_sound (a := 14) (b := 193) sub' (by decide)
  · exact good_sound (a := 12) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 55) (b := 200) sub' (by decide)
  · exact good_sound (a := 55) (b := 200) sub' (by decide)
  · exact good_sound (a := 55) (b := 456) sub' (by decide)
  · exact good_sound (a := 55) (b := 1736) sub' (by decide)
  · exact good_sound (a := 55) (b := 1224) sub' (by decide)
  · exact good_sound (a := 55) (b := 2248) sub' (by decide)
  · exact good_sound (a := 55) (b := 4296) sub' (by decide)
  · exact good_sound (a := 55) (b := 8392) sub' (by decide)

private def g_s42 : Graph := extend g_s39 6 5

private def g_s43 : Graph := extend g_s42 3 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_52 : check 2 40 (extend g_s43 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_53 : check 2 39 (extend g_s43 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_54 : check 2 38 (extend g_s43 0 10) = true := by
  decide +kernel

private theorem node_43 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s43 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s43 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 53) (b := 1738) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_52
  · exact good_sound (a := 53) (b := 1738) sub' (by decide)
  · exact good_sound (a := 53) (b := 1738) sub' (by decide)
  · exact good_sound (a := 2133) (b := 13994) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 309) (b := 1738) sub' (by decide)
  · exact sound deg 2 39 _ sub' cert_53
  · exact sound deg 2 38 _ sub' cert_54
  · exact good_sound (a := 2101) (b := 1738) sub' (by decide)
  · exact good_sound (a := 12341) (b := 1738) sub' (by decide)
  · exact good_sound (a := 8245) (b := 1738) sub' (by decide)

private theorem node_42 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s42 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s42 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 224) sub' (by decide)
  · exact good_sound (a := 14) (b := 193) sub' (by decide)
  · exact good_sound (a := 12) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_43 deg sub'
  · exact good_sound (a := 116) (b := 1674) sub' (by decide)
  · exact good_sound (a := 268) (b := 224) sub' (by decide)
  · exact good_sound (a := 524) (b := 224) sub' (by decide)
  · exact good_sound (a := 1036) (b := 224) sub' (by decide)
  · exact good_sound (a := 116) (b := 3722) sub' (by decide)
  · exact good_sound (a := 12303) (b := 224) sub' (by decide)
  · exact good_sound (a := 8207) (b := 224) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_55 : check 3 36 (extend g_s39 6 9) = true := by
  decide +kernel

private def g_s44 : Graph := extend g_s39 6 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_56 : check 4 33 (extend g_s44 3 0) = true := by
  decide +kernel

private theorem node_44 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s44 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s44 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 33 _ sub' cert_56
  · exact good_sound (a := 14) (b := 193) sub' (by decide)
  · exact good_sound (a := 12) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 55) (b := 1224) sub' (by decide)
  · exact good_sound (a := 55) (b := 1224) sub' (by decide)
  · exact good_sound (a := 55) (b := 1480) sub' (by decide)
  · exact good_sound (a := 55) (b := 1736) sub' (by decide)
  · exact good_sound (a := 55) (b := 1224) sub' (by decide)
  · exact good_sound (a := 55) (b := 3272) sub' (by decide)
  · exact good_sound (a := 55) (b := 5320) sub' (by decide)
  · exact good_sound (a := 55) (b := 9416) sub' (by decide)

private theorem node_39 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s39 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s39 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2132) (b := 1707) sub' (by decide)
  · exact node_40 deg sub'
  · exact good_sound (a := 47) (b := 2256) sub' (by decide)
  · exact node_42 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 63) (b := 192) sub' (by decide)
  · exact good_sound (a := 63) (b := 448) sub' (by decide)
  · exact sound deg 3 36 _ sub' cert_55
  · exact node_44 deg sub'
  · exact good_sound (a := 63) (b := 2240) sub' (by decide)
  · exact good_sound (a := 63) (b := 4288) sub' (by decide)
  · exact good_sound (a := 63) (b := 8384) sub' (by decide)

private def g_s45 : Graph := extend g_s38 5 7

private def g_s46 : Graph := extend g_s45 0 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_57 : check 3 30 (extend g_s46 10 0) = true := by
  decide +kernel

private theorem node_46 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s46 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s46 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 30 _ sub' cert_57
  · exact good_sound (a := 125) (b := 1666) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 109) (b := 3730) sub' (by decide)
  · exact good_sound (a := 2141) (b := 1698) sub' (by decide)
  · exact good_sound (a := 12349) (b := 1730) sub' (by decide)
  · exact good_sound (a := 125) (b := 1666) sub' (by decide)
  · exact good_sound (a := 125) (b := 1922) sub' (by decide)
  · exact good_sound (a := 125) (b := 1666) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 125) (b := 3714) sub' (by decide)
  · exact good_sound (a := 125) (b := 13954) sub' (by decide)
  · exact good_sound (a := 125) (b := 9858) sub' (by decide)

private def g_s47 : Graph := extend g_s45 0 5

private def g_s48 : Graph := extend g_s47 3 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_58 : check 2 29 (extend g_s48 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_59 : check 2 28 (extend g_s48 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_60 : check 2 27 (extend g_s48 6 10) = true := by
  decide +kernel

private theorem node_48 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s48 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s48 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2132) (b := 1706) sub' (by decide)
  · exact sound deg 2 29 _ sub' cert_58
  · exact good_sound (a := 15) (b := 240) sub' (by decide)
  · exact good_sound (a := 15) (b := 224) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15) (b := 192) sub' (by decide)
  · exact good_sound (a := 15) (b := 448) sub' (by decide)
  · exact sound deg 2 28 _ sub' cert_59
  · exact sound deg 2 27 _ sub' cert_60
  · exact good_sound (a := 15) (b := 2240) sub' (by decide)
  · exact good_sound (a := 15) (b := 4288) sub' (by decide)
  · exact good_sound (a := 15) (b := 8384) sub' (by decide)

private theorem node_47 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s47 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s47 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_48 deg sub'
  · exact good_sound (a := 14) (b := 193) sub' (by decide)
  · exact good_sound (a := 12) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 12341) (b := 1738) sub' (by decide)
  · exact good_sound (a := 117) (b := 1674) sub' (by decide)
  · exact good_sound (a := 268) (b := 193) sub' (by decide)
  · exact good_sound (a := 524) (b := 193) sub' (by decide)
  · exact good_sound (a := 1036) (b := 193) sub' (by decide)
  · exact good_sound (a := 117) (b := 3722) sub' (by decide)
  · exact good_sound (a := 117) (b := 13962) sub' (by decide)
  · exact good_sound (a := 117) (b := 9866) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_61 : check 3 25 (extend g_s45 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_62 : check 4 22 (extend g_s45 0 10) = true := by
  decide +kernel

private theorem node_45 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s45 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s45 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2133) (b := 1706) sub' (by decide)
  · exact node_46 deg sub'
  · exact good_sound (a := 2133) (b := 1706) sub' (by decide)
  · exact node_47 deg sub'
  · exact good_sound (a := 2133) (b := 1706) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2389) (b := 1706) sub' (by decide)
  · exact sound deg 3 25 _ sub' cert_61
  · exact sound deg 4 22 _ sub' cert_62
  · exact good_sound (a := 2133) (b := 1706) sub' (by decide)
  · exact good_sound (a := 6229) (b := 1706) sub' (by decide)
  · exact good_sound (a := 10325) (b := 1706) sub' (by decide)

private def g_s49 : Graph := extend g_s38 5 13

private def g_s50 : Graph := extend g_s49 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_63 : check 3 19 (extend g_s50 10 6) = true := by
  decide +kernel

private theorem node_50 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s50 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s50 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 124) (b := 1667) sub' (by decide)
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 108) (b := 3730) sub' (by decide)
  · exact good_sound (a := 2140) (b := 13986) sub' (by decide)
  · exact sound deg 3 19 _ sub' cert_63
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact good_sound (a := 124) (b := 1922) sub' (by decide)
  · exact good_sound (a := 124) (b := 1666) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 124) (b := 3714) sub' (by decide)
  · exact good_sound (a := 124) (b := 13954) sub' (by decide)
  · exact good_sound (a := 124) (b := 9858) sub' (by decide)

private def g_s51 : Graph := extend g_s49 6 5

private def g_s52 : Graph := extend g_s51 3 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_64 : check 2 18 (extend g_s52 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_65 : check 2 17 (extend g_s52 0 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_66 : check 2 16 (extend g_s52 0 10) = true := by
  decide +kernel

private theorem node_52 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s52 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s52 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2133) (b := 13994) sub' (by decide)
  · exact sound deg 2 18 _ sub' cert_64
  · exact good_sound (a := 2133) (b := 13994) sub' (by decide)
  · exact good_sound (a := 12341) (b := 1738) sub' (by decide)
  · exact good_sound (a := 2133) (b := 13994) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2389) (b := 13994) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_65
  · exact sound deg 2 16 _ sub' cert_66
  · exact good_sound (a := 2133) (b := 13994) sub' (by decide)
  · exact good_sound (a := 6229) (b := 9898) sub' (by decide)
  · exact good_sound (a := 12341) (b := 1738) sub' (by decide)

private theorem node_51 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s51 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s51 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 224) sub' (by decide)
  · exact good_sound (a := 14) (b := 193) sub' (by decide)
  · exact good_sound (a := 12) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_52 deg sub'
  · exact good_sound (a := 116) (b := 1674) sub' (by decide)
  · exact good_sound (a := 116) (b := 1930) sub' (by decide)
  · exact good_sound (a := 524) (b := 224) sub' (by decide)
  · exact good_sound (a := 1036) (b := 224) sub' (by decide)
  · exact good_sound (a := 116) (b := 3722) sub' (by decide)
  · exact good_sound (a := 116) (b := 13962) sub' (by decide)
  · exact good_sound (a := 116) (b := 9866) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_67 : check 3 14 (extend g_s49 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_68 : check 4 11 (extend g_s49 6 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_69 : check 2 10 (extend g_s49 6 13) = true := by
  decide +kernel

private theorem node_49 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s49 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s49 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2132) (b := 13994) sub' (by decide)
  · exact node_50 deg sub'
  · exact good_sound (a := 2132) (b := 13994) sub' (by decide)
  · exact node_51 deg sub'
  · exact absurd rfl hne
  · exact good_sound (a := 12351) (b := 192) sub' (by decide)
  · exact good_sound (a := 12351) (b := 448) sub' (by decide)
  · exact sound deg 3 14 _ sub' cert_67
  · exact sound deg 4 11 _ sub' cert_68
  · exact good_sound (a := 12351) (b := 2240) sub' (by decide)
  · exact good_sound (a := 8255) (b := 4288) sub' (by decide)
  · exact sound deg 2 10 _ sub' cert_69

private theorem node_38 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s38 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s38 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_39 deg sub'
  · exact good_sound (a := 62) (b := 193) sub' (by decide)
  · exact good_sound (a := 60) (b := 193) sub' (by decide)
  · exact good_sound (a := 60) (b := 193) sub' (by decide)
  · exact good_sound (a := 60) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_45 deg sub'
  · exact good_sound (a := 316) (b := 193) sub' (by decide)
  · exact good_sound (a := 572) (b := 193) sub' (by decide)
  · exact good_sound (a := 1084) (b := 193) sub' (by decide)
  · exact good_sound (a := 2108) (b := 193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_49 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_70 : check 3 8 (extend g_s37 11 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_71 : check 3 7 (extend g_s37 11 13) = true := by
  decide +kernel

private theorem node_37 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s37 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s37 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 44 _ sub' cert_50
  · exact good_sound (a := 2078) (b := 193) sub' (by decide)
  · exact good_sound (a := 2076) (b := 193) sub' (by decide)
  · exact good_sound (a := 2076) (b := 193) sub' (by decide)
  · exact good_sound (a := 2076) (b := 193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_38 deg sub'
  · exact good_sound (a := 2332) (b := 193) sub' (by decide)
  · exact good_sound (a := 2588) (b := 193) sub' (by decide)
  · exact good_sound (a := 3100) (b := 193) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 8 _ sub' cert_70
  · exact sound deg 3 7 _ sub' cert_71

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_72 : check 2 6 (extend g_s36 8 11) = true := by
  decide +kernel

private theorem node_36 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s36 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s36 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 385) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2135) (b := 12712) sub' (by decide)
  · exact sound deg 2 45 _ sub' cert_49
  · exact good_sound (a := 2143) (b := 12704) sub' (by decide)
  · exact node_37 deg sub'
  · exact good_sound (a := 127) (b := 384) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2135) (b := 14248) sub' (by decide)
  · exact good_sound (a := 2135) (b := 13736) sub' (by decide)
  · exact sound deg 2 6 _ sub' cert_72
  · exact good_sound (a := 127) (b := 12672) sub' (by decide)
  · exact good_sound (a := 127) (b := 8576) sub' (by decide)

private theorem node_35 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s35 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s35 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 12350) (b := 193) sub' (by decide)
  · exact good_sound (a := 12348) (b := 193) sub' (by decide)
  · exact good_sound (a := 12348) (b := 193) sub' (by decide)
  · exact good_sound (a := 12348) (b := 193) sub' (by decide)
  · exact good_sound (a := 12348) (b := 193) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_36 deg sub'
  · exact good_sound (a := 12604) (b := 193) sub' (by decide)
  · exact good_sound (a := 12860) (b := 193) sub' (by decide)
  · exact good_sound (a := 13372) (b := 193) sub' (by decide)
  · exact good_sound (a := 14396) (b := 193) sub' (by decide)
  · exact good_sound (a := 12348) (b := 193) sub' (by decide)
  · exact absurd rfl hne

private def g_s53 : Graph := extend g_0 7 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_73 : check 2 5 (extend g_s53 3 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_74 : check 2 4 (extend g_s53 3 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_75 : check 3 2 (extend g_s53 3 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_76 : check 2 1 (extend g_s53 3 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_77 : check 2 0 (extend g_s53 3 13) = true := by
  decide +kernel

private theorem node_53 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s53 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s53 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 5 _ sub' cert_73
  · exact good_sound (a := 14) (b := 2273) sub' (by decide)
  · exact good_sound (a := 12) (b := 2273) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 78) (b := 14497) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_74
  · exact good_sound (a := 268) (b := 14497) sub' (by decide)
  · exact good_sound (a := 524) (b := 14497) sub' (by decide)
  · exact good_sound (a := 1036) (b := 14497) sub' (by decide)
  · exact sound deg 3 2 _ sub' cert_75
  · exact sound deg 2 1 _ sub' cert_76
  · exact sound deg 2 0 _ sub' cert_77

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 126) (b := 129) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 2134) (b := 12457) sub' (by decide)
  · exact node_28 deg sub'
  · exact good_sound (a := 2142) (b := 12449) sub' (by decide)
  · exact node_35 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 2134) (b := 13993) sub' (by decide)
  · exact good_sound (a := 2134) (b := 13481) sub' (by decide)
  · exact node_53 deg sub'
  · exact good_sound (a := 126) (b := 12417) sub' (by decide)
  · exact good_sound (a := 126) (b := 8321) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29160

theorem PEqualNP.Outside.L_lib_29160 :
  let N : List (List ℕ) := [[1, 7], [2, 9], [3, 4], [4, 5], [5, 11], [6, 12], [0, 1], [1, 8], [1, 2], [2, 10], [2, 3], [5, 6], [6, 13], [0, 6]]
  ∀ M : List (List ℕ), M.length = 14 →
    (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 7 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29160.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
