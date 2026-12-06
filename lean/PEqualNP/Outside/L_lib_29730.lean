import Mathlib

namespace PEqualNP.Outside.L_lib_29730

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 8], [3, 4], [4, 10], [5, 6], [6, 11], [7, 13], [0, 15], [3, 9], [2, 3], [4, 5], [6, 12], [6, 7], [7, 14], [0, 7], [0, 2]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i, p (i+1) ∈ m (p i) ∧ q (i+1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph} (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i+1) ∈ m (p i)) ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

def branches : List (List (Nat × List Nat)) := [
    [(0, [0, 0, 0, 651, 633, 652, 635, 636, 653, 654, 655, 656, 657, 642, 643, 130]), (0, [0, 0, 0, 644, 633, 645, 635, 636, 646, 647, 648, 649, 650, 642, 643, 129]), (0, [0, 0, 0, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 127]), (0, [0, 0, 0, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 126]), (0, [0, 0, 0, 632, 633, 634, 635, 636, 637, 638, 639, 640, 641, 642, 643, 125]), (0, [0, 0, 0, 620, 105, 621, 107, 7, 627, 628, 629, 630, 631, 122, 123, 6]), (7, [0, 124, 125, 124, 126, 124, 127, 0, 124, 128, 124, 124, 124, 129, 619, 0]), (14, [0, 622, 623, 622, 624, 622, 108, 0, 622, 625, 622, 622, 622, 608, 0, 626]), (0, [0, 0, 0, 606, 105, 607, 107, 10, 613, 614, 615, 616, 617, 122, 123, 9]), (7, [0, 124, 125, 124, 126, 124, 127, 0, 124, 128, 124, 124, 124, 618, 619, 0]), (14, [0, 608, 609, 608, 610, 608, 108, 0, 608, 611, 608, 608, 608, 608, 0, 612]), (4, [602, 497, 497, 603, 0, 0, 0, 258, 499, 500, 501, 598, 602, 604, 605, 276]), (4, [598, 467, 467, 599, 0, 0, 0, 257, 469, 470, 471, 598, 473, 600, 601, 275]), (10, [573, 154, 574, 575, 0, 0, 576, 577, 153, 193, 0, 15, 14, 595, 596, 597]), (11, [587, 588, 588, 589, 588, 588, 0, 590, 591, 592, 587, 0, 0, 494, 593, 594]), (5, [578, 579, 579, 580, 579, 0, 0, 581, 582, 583, 578, 0, 584, 465, 585, 586]), (4, [569, 555, 305, 570, 0, 0, 0, 255, 555, 555, 319, 548, 555, 571, 572, 273]), (4, [565, 548, 305, 566, 0, 0, 0, 255, 548, 548, 308, 548, 548, 567, 568, 273]), (3, [539, 165, 539, 0, 0, 562, 541, 542, 165, 169, 0, 563, 564, 545, 546, 209]), (10, [532, 154, 194, 154, 0, 0, 533, 534, 154, 158, 0, 560, 561, 537, 538, 201]), (4, [554, 555, 549, 556, 0, 0, 0, 254, 555, 555, 557, 548, 555, 558, 559, 272]), (4, [547, 548, 549, 550, 0, 0, 0, 254, 548, 548, 551, 548, 548, 552, 553, 272]), (3, [539, 165, 539, 0, 0, 540, 541, 542, 165, 169, 0, 543, 544, 545, 546, 174]), (10, [532, 154, 155, 154, 0, 0, 533, 534, 154, 158, 0, 535, 536, 537, 538, 163]), (13, [527, 485, 485, 528, 485, 408, 485, 0, 529, 530, 531, 411, 412, 0, 0, 431]), (6, [521, 522, 522, 523, 522, 521, 0, 0, 524, 525, 526, 346, 347, 0, 403, 391]), (14, [0, 515, 516, 515, 516, 515, 515, 0, 515, 517, 515, 518, 519, 515, 0, 520]), (2, [506, 132, 0, 0, 0, 507, 508, 509, 136, 137, 510, 511, 512, 513, 514, 143]), (0, [0, 0, 0, 430, 250, 431, 252, 253, 482, 483, 432, 433, 434, 259, 260, 261]), (11, [487, 185, 487, 185, 487, 185, 0, 488, 185, 189, 185, 0, 0, 30, 490, 491]), (0, [0, 0, 0, 492, 250, 493, 252, 253, 372, 374, 494, 495, 31, 259, 260, 261]), (4, [496, 497, 496, 496, 0, 0, 0, 498, 499, 500, 501, 502, 503, 504, 505, 276])],
    [(11, [487, 185, 487, 185, 487, 185, 0, 488, 185, 189, 185, 0, 0, 489, 490, 491]), (0, [0, 0, 0, 445, 250, 485, 252, 253, 450, 451, 452, 453, 486, 259, 260, 261]), (0, [0, 0, 0, 430, 446, 447, 448, 449, 482, 483, 432, 433, 484, 455, 456, 457]), (5, [458, 176, 458, 458, 458, 0, 0, 477, 176, 179, 176, 0, 478, 479, 480, 481]), (5, [458, 176, 458, 458, 458, 0, 0, 459, 176, 179, 176, 0, 460, 37, 462, 463]), (0, [0, 0, 0, 464, 446, 447, 448, 449, 368, 370, 465, 38, 476, 455, 456, 457]), (4, [466, 467, 466, 466, 0, 0, 0, 468, 469, 470, 471, 472, 473, 474, 475, 275]), (5, [458, 176, 458, 458, 458, 0, 0, 459, 176, 179, 176, 0, 460, 461, 462, 463]), (0, [0, 0, 0, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457]), (3, [440, 165, 440, 0, 0, 441, 300, 442, 165, 169, 0, 443, 444, 366, 442, 442]), (10, [436, 154, 436, 154, 0, 0, 294, 437, 154, 158, 0, 438, 439, 360, 437, 437]), (0, [0, 0, 0, 143, 332, 152, 333, 334, 335, 435, 225, 232, 238, 337, 338, 261]), (13, [409, 424, 409, 424, 424, 425, 424, 0, 424, 426, 427, 428, 429, 0, 0, 45]), (0, [0, 0, 0, 430, 250, 431, 252, 253, 284, 285, 432, 433, 434, 259, 260, 261]), (6, [400, 383, 400, 383, 400, 384, 0, 0, 383, 385, 386, 387, 388, 0, 48, 47]), (0, [0, 0, 0, 390, 250, 391, 252, 253, 284, 285, 394, 395, 396, 259, 260, 261]), (0, [0, 0, 0, 419, 250, 420, 252, 253, 284, 285, 421, 422, 423, 259, 260, 261]), (0, [0, 0, 0, 135, 250, 146, 252, 253, 284, 285, 220, 227, 234, 259, 260, 261]), (0, [0, 0, 0, 268, 250, 269, 270, 271, 272, 418, 274, 275, 276, 277, 278, 261]), (13, [407, 408, 407, 408, 409, 408, 408, 0, 408, 410, 408, 411, 412, 0, 0, 52]), (0, [0, 0, 0, 413, 250, 414, 252, 253, 284, 285, 415, 416, 417, 259, 260, 261]), (6, [399, 342, 399, 342, 400, 401, 0, 0, 342, 345, 342, 346, 347, 0, 55, 54]), (0, [0, 0, 0, 349, 250, 350, 252, 253, 284, 285, 353, 354, 355, 259, 260, 261]), (0, [0, 0, 0, 402, 250, 403, 252, 253, 284, 285, 404, 405, 406, 259, 260, 261]), (0, [0, 0, 0, 249, 250, 251, 252, 253, 284, 285, 256, 257, 258, 259, 260, 261]), (0, [0, 0, 0, 132, 239, 144, 240, 241, 242, 397, 218, 226, 233, 339, 398, 246]), (6, [343, 383, 343, 383, 343, 384, 0, 0, 383, 385, 386, 387, 388, 0, 389, 59]), (0, [0, 0, 0, 390, 250, 391, 252, 253, 392, 393, 394, 395, 396, 259, 260, 261]), (8, [375, 323, 375, 0, 376, 377, 330, 378, 0, 0, 379, 380, 381, 378, 382, 378]), (0, [0, 0, 0, 136, 281, 147, 282, 283, 63, 62, 221, 228, 235, 286, 287, 288]), (11, [371, 185, 214, 185, 215, 185, 0, 216, 185, 189, 185, 0, 0, 374, 373, 217]), (11, [371, 185, 186, 185, 187, 185, 0, 188, 185, 189, 185, 0, 0, 372, 373, 192])],
    [(0, [0, 0, 0, 136, 281, 147, 282, 283, 66, 65, 221, 228, 235, 286, 287, 288]), (5, [367, 176, 367, 367, 367, 0, 0, 211, 176, 179, 176, 0, 212, 370, 369, 213]), (5, [367, 176, 367, 367, 367, 0, 0, 178, 176, 179, 176, 0, 180, 368, 369, 183]), (3, [361, 165, 361, 0, 0, 362, 299, 363, 165, 169, 0, 364, 365, 363, 366, 363]), (10, [356, 154, 356, 154, 0, 0, 293, 357, 154, 158, 0, 358, 359, 357, 360, 357]), (6, [341, 342, 341, 342, 343, 344, 0, 0, 342, 345, 342, 346, 347, 0, 348, 70]), (0, [0, 0, 0, 349, 250, 350, 252, 253, 351, 352, 353, 354, 355, 259, 260, 261]), (0, [0, 0, 0, 132, 239, 144, 240, 241, 242, 243, 218, 226, 233, 339, 340, 246]), (0, [0, 0, 0, 143, 332, 152, 333, 334, 335, 336, 225, 232, 238, 337, 338, 261]), (8, [322, 323, 322, 0, 324, 325, 326, 326, 0, 0, 327, 328, 329, 330, 331, 326]), (0, [0, 0, 0, 136, 281, 147, 282, 283, 76, 75, 221, 228, 235, 286, 287, 288]), (4, [316, 305, 316, 316, 0, 0, 0, 255, 317, 318, 319, 309, 310, 320, 321, 273]), (11, [313, 185, 186, 185, 187, 185, 0, 188, 185, 189, 185, 0, 0, 314, 315, 192]), (0, [0, 0, 0, 136, 281, 147, 282, 283, 79, 78, 221, 228, 235, 286, 287, 288]), (4, [304, 305, 304, 304, 0, 0, 0, 255, 306, 307, 308, 309, 310, 311, 312, 273]), (5, [301, 176, 301, 301, 301, 0, 0, 178, 176, 179, 176, 0, 180, 302, 303, 183]), (3, [164, 165, 164, 0, 0, 295, 296, 296, 165, 169, 0, 297, 298, 299, 300, 296]), (10, [289, 154, 289, 154, 0, 0, 290, 290, 154, 158, 0, 291, 292, 293, 294, 290]), (0, [0, 0, 0, 136, 281, 147, 282, 283, 284, 285, 221, 228, 235, 286, 287, 288]), (0, [0, 0, 0, 135, 250, 146, 252, 253, 279, 280, 220, 227, 234, 259, 260, 261]), (4, [247, 248, 247, 248, 0, 0, 0, 86, 248, 262, 263, 264, 265, 266, 267, 85]), (0, [0, 0, 0, 268, 250, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 261]), (0, [0, 0, 0, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261]), (0, [0, 0, 0, 132, 239, 144, 240, 241, 242, 243, 218, 226, 233, 244, 245, 246]), (2, [131, 233, 0, 0, 0, 145, 134, 234, 235, 236, 149, 230, 237, 141, 142, 238]), (2, [131, 226, 0, 0, 0, 145, 134, 227, 228, 229, 149, 230, 231, 141, 142, 232]), (2, [131, 218, 0, 0, 0, 219, 134, 220, 221, 222, 149, 223, 224, 141, 142, 225]), (11, [184, 185, 214, 185, 215, 185, 0, 216, 185, 189, 185, 0, 0, 190, 191, 217]), (5, [175, 176, 175, 175, 210, 0, 0, 211, 176, 179, 176, 0, 212, 181, 182, 213]), (3, [164, 165, 164, 0, 0, 202, 203, 204, 165, 169, 0, 205, 206, 207, 208, 209]), (10, [193, 154, 194, 154, 0, 0, 195, 196, 154, 158, 0, 197, 198, 199, 200, 201]), (11, [184, 185, 186, 185, 187, 185, 0, 188, 185, 189, 185, 0, 0, 190, 191, 192])],
    [(5, [175, 176, 175, 175, 177, 0, 0, 178, 176, 179, 176, 0, 180, 181, 182, 183]), (3, [164, 165, 164, 0, 0, 166, 167, 168, 165, 169, 0, 170, 171, 172, 173, 174]), (10, [153, 154, 155, 154, 0, 0, 156, 157, 154, 158, 0, 159, 160, 161, 162, 163]), (2, [131, 144, 0, 0, 0, 145, 134, 146, 147, 148, 149, 150, 151, 141, 142, 152]), (2, [131, 132, 0, 0, 0, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]), (0, [0, 0, 0, 104, 105, 106, 107, 103, 117, 118, 119, 120, 121, 122, 123, 102]), (7, [0, 124, 125, 124, 126, 124, 127, 0, 124, 128, 124, 124, 124, 129, 130, 0]), (14, [0, 108, 108, 109, 108, 110, 108, 0, 111, 112, 113, 114, 115, 108, 0, 116])]]

def leaves : List (List (Nat × Nat)) := [
  [(7209, 32982), (24657, 40110), (6177, 32982), (24641, 40110), (129, 24662), (129, 24670), (129, 24702), (129, 25430), (129, 25174), (129, 25694), (129, 26750), (129, 28798), (129, 57430), (7465, 32982), (7721, 32982), (7201, 32982), (6145, 32982), (4097, 32982), (24577, 40110), (16385, 40110), (24661, 7594), (32769, 7342), (32769, 6334), (32769, 214), (24661, 8106), (32769, 8406), (32769, 16598), (5, 33274), (249, 6), (217, 6182), (24645, 39354), (24697, 32902)],
  [(249, 774), (249, 518), (217, 7206), (249, 6150), (249, 4102), (24581, 39354), (16389, 39354), (249, 32774), (225, 6), (6181, 33242), (24673, 32902), (225, 774), (225, 518), (7205, 33242), (225, 6150), (225, 4102), (225, 32774), (1289, 6198), (245, 1290), (993, 1038), (1481, 6198), (1417, 6198), (245, 1802), (993, 7182), (993, 5134), (9609, 6198), (17673, 6198), (993, 33806), (13, 34802), (245, 266), (2001, 6190), (457, 6198)],
  [(393, 6198), (245, 778), (2033, 6158), (2033, 4110), (8585, 6198), (16649, 6198), (2033, 32782), (1069, 35794), (213, 1322), (3009, 62), (27457, 33966), (213, 1834), (3009, 5166), (25645, 35794), (17453, 35794), (3009, 33838), (3117, 37842), (213, 3370), (5057, 3118), (5057, 2110), (29505, 36014), (213, 3882), (27693, 37842), (19501, 37842), (5057, 35886), (1545, 6198), (737, 1038), (1737, 6198), (1673, 6198), (737, 7182), (737, 5134), (9865, 6198)],
  [(17929, 6198), (737, 33806), (1745, 6190), (713, 6198), (649, 6198), (1777, 6158), (1777, 4110), (8841, 6198), (16905, 6198), (1777, 32782), (2753, 314), (27201, 33966), (2753, 5166), (2753, 33838), (4801, 3118), (4801, 2362), (29249, 36014), (4801, 35886), (1265, 6), (1233, 6182), (25713, 32902), (1265, 774), (1265, 518), (1265, 6150), (1265, 4102), (1265, 32774), (2241, 6), (26689, 32902), (2241, 774), (2241, 518), (6149, 33242), (2241, 4102)],
  [(2241, 32774), (4289, 6), (28737, 32902), (4289, 774), (4289, 518), (4101, 33242), (4289, 32774), (241, 6), (193, 6), (129, 6), (505, 6), (761, 6), (24577, 33242), (16385, 33242), (32769, 6), (21, 34282), (197, 282), (25705, 32918), (209, 7214), (24673, 32918), (193, 7214), (129, 7214), (25961, 32918), (26217, 32918), (25697, 32918), (26689, 32918), (28737, 32918), (8321, 7214), (16385, 7214), (32769, 7214), (197, 794), (197, 1306)],
  [(6165, 34282), (4117, 34282), (24597, 34282), (16405, 34282), (1257, 32790), (225, 32790), (193, 32790), (129, 32790), (1513, 32790), (1769, 32790), (1249, 32790), (2241, 32790), (4289, 32790), (8321, 32790), (16385, 32790), (24953, 32902), (25209, 32902), (241, 774), (193, 774), (129, 774), (769, 7214), (513, 7214), (8321, 774), (16385, 774), (32769, 774), (1037, 33762), (6197, 34250), (7181, 33762), (5133, 33762), (6197, 42442), (6197, 50634), (6189, 34770)],
  [(6197, 33226), (6157, 34770), (4109, 34770), (6197, 41418), (6197, 49610), (61, 35778), (24637, 35778), (16445, 35778), (29, 35778), (1769, 22), (2753, 286), (533, 36298), (2753, 1306), (1769, 6166), (1769, 4118), (24605, 35778), (16413, 35778), (2109, 37826), (26685, 37826), (18493, 37826), (29, 37826), (4801, 286), (533, 34282), (4801, 1306), (24605, 37826), (16413, 37826), (261, 33498), (253, 258), (7213, 33234), (6437, 33498), (6205, 33218), (7461, 33498)],
  [(6405, 33498), (4357, 33498), (6205, 41410), (6205, 49602), (241, 32774), (193, 32774), (129, 32774), (505, 32774), (761, 32774), (8321, 32774), (16385, 32774), (8321, 6), (16385, 41434), (69, 41370), (8341, 1386), (85, 48554), (101, 41370), (8341, 1898), (8341, 3434), (8341, 5482), (16453, 41370), (6329, 32838), (6305, 32838), (6585, 32838), (6841, 32838), (7345, 32838), (6273, 32838), (4225, 32838), (1037, 48034), (6197, 42378), (7181, 41954), (5133, 41954)],
  [(6197, 58762), (13, 42994), (6189, 42962), (6197, 41354), (6157, 42962), (4109, 42962), (6197, 57738), (61, 43970), (25897, 32982), (16445, 48002), (26153, 32982), (2109, 45954), (27945, 32982), (18493, 45954), (28201, 32982), (261, 48810), (7213, 41426), (6437, 41690), (6205, 41346), (7461, 41690), (6405, 41690), (4357, 41690), (6205, 57730), (8325, 346), (8325, 378), (8325, 858), (8325, 1370), (8325, 2426), (8325, 4474), (16469, 48554), (7337, 32854), (6305, 32854)],
  [(7593, 32854), (7849, 32854), (7329, 32854), (6273, 32854), (4225, 32854), (513, 49626), (16385, 6), (69, 57754), (85, 56746), (101, 57754), (17513, 41110), (16481, 41110), (17505, 41110), (18497, 41110), (20545, 41110), (8261, 49562), (16405, 9578), (8277, 56746), (16405, 10090), (16405, 11626), (16405, 13674), (6329, 41030), (6305, 41030), (7345, 41030), (6273, 41030), (4225, 41030), (513, 32790), (16505, 41094), (16481, 41094), (17521, 41094), (18497, 41094), (20545, 41094)],
  [(16389, 8538), (16389, 8570), (16389, 9050), (16389, 9562), (16389, 10618), (16389, 12666), (7337, 41046), (6305, 41046), (7329, 41046), (6273, 41046), (4225, 41046), (513, 32774), (1037, 56226), (6197, 50570), (7181, 50146), (5133, 50146), (13, 51186), (6189, 51154), (6197, 49546), (6157, 51154), (4109, 51154), (7337, 8278), (241, 7182), (225, 7182), (193, 7182), (129, 7182), (7593, 8278), (7849, 8278), (7329, 8278), (6273, 8278), (4225, 11342), (8321, 7182)],
  [(16385, 7182), (32769, 7182), (61, 52162), (189, 11074), (4157, 11074), (213, 9514), (16445, 11074), (32829, 11074), (25641, 32982), (25633, 32982), (29, 52162), (2241, 22), (157, 11074), (2241, 790), (2241, 534), (2241, 1054), (6165, 58794), (2241, 4118), (14357, 50666), (16413, 11074), (4225, 10366), (189, 15170), (4157, 52162), (12349, 52162), (16445, 15170), (32829, 15170), (7593, 41046), (7849, 41046), (4225, 44110), (6305, 8278), (4225, 8278), (2109, 13122)],
  [(2237, 13122), (213, 11562), (18493, 13122), (34877, 13122), (27689, 32982), (26657, 32982), (27681, 32982), (26625, 32982), (29, 54210), (4289, 22), (157, 13122), (4289, 790), (4289, 534), (4289, 1054), (6165, 50666), (4117, 60842), (12309, 50666), (16413, 13122), (5, 6458), (24665, 39078), (197, 6458), (133, 6458), (24665, 40102), (24697, 39046), (24697, 36998), (8325, 6458), (16389, 6458), (21, 25962), (6305, 24662), (21, 26474), (21, 28010), (21, 30058)],
  [(6305, 57430), (97, 41110), (6305, 86), (1129, 41110), (6305, 854), (6305, 598), (6309, 1370), (8289, 49302), (6309, 8538), (6305, 9046), (6305, 8790), (6309, 9562), (1037, 6962), (1229, 6962), (1165, 6962), (25441, 40078), (25441, 38030), (9357, 6962), (17421, 6962), (13, 7986), (26449, 39086), (205, 7986), (141, 7986), (26481, 39054), (26481, 37006), (8333, 7986), (16397, 7986), (6929, 34030), (1261, 6930), (1513, 22), (3009, 30), (3009, 1054)],
  [(31505, 34030), (23313, 34030), (4881, 34030), (1261, 4882), (5057, 30), (5057, 1054), (29457, 34030), (21265, 34030), (25185, 40078), (25185, 38030), (26193, 39086), (26225, 39054), (26225, 37006), (6673, 34030), (2753, 282), (31249, 34030), (23057, 34030), (4625, 34030), (4801, 282), (29201, 34030), (21009, 34030), (1025, 33014), (1029, 6458), (1033, 33014), (1217, 6198), (1153, 6198), (1057, 32982), (3265, 54), (1065, 32982), (27713, 32950), (3265, 822), (3265, 566)],
  [(3265, 4150), (17441, 32982), (3265, 32822), (3105, 32982), (5313, 2102), (3113, 32982), (29761, 34998), (5313, 2870), (5313, 2614), (19489, 32982), (5313, 34870), (9345, 6198), (17409, 6198), (33793, 6198), (6161, 34030), (2241, 30), (30737, 34030), (22545, 34030), (4113, 34030), (4289, 30), (28689, 34030), (20497, 34030), (31785, 32982), (30753, 32982), (213, 32042), (129, 31790), (129, 30782), (213, 32554), (129, 64558), (32041, 32982), (32297, 32982), (31777, 32982)],
  [(30721, 32982), (28673, 32982), (32769, 8446), (32769, 16638), (23593, 32982), (22561, 32982), (213, 23850), (129, 23598), (129, 22590), (213, 24362), (129, 56366), (23849, 32982), (24105, 32982), (23585, 32982), (22529, 32982), (20481, 32982), (39977, 214), (209, 39982), (38945, 214), (193, 39982), (129, 39982), (40233, 214), (40489, 214), (39969, 214), (38913, 214), (36865, 214), (8321, 39982), (16385, 39982), (39977, 8406), (38945, 8406), (40233, 8406), (40489, 8406)],
  [(39969, 8406), (38913, 8406), (36865, 8406), (39977, 16598), (38945, 16598), (40233, 16598), (40489, 16598), (39969, 16598), (38913, 16598), (36865, 16598)]]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d+1, idx, g =>
    if idx < 104 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 104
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
private theorem cert_0 : check 3 101 (extend g_0 12 0) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 12 2

private def g_s2 : Graph := extend g_s1 15 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 100 (extend g_s2 0 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 99 (extend g_s2 0 5) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 0 8

private def g_s4 : Graph := extend g_s3 2 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 98 (extend g_s4 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 97 (extend g_s4 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 96 (extend g_s4 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 95 (extend g_s4 9 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 769) (b := 7214) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 977) (b := 7214) sub' (by decide)
  · exact sound deg 2 98 _ sub' cert_3
  · exact good_sound (a := 961) (b := 7214) sub' (by decide)
  · exact good_sound (a := 897) (b := 7214) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 97 _ sub' cert_4
  · exact sound deg 2 96 _ sub' cert_5
  · exact sound deg 2 95 _ sub' cert_6
  · exact good_sound (a := 9089) (b := 7214) sub' (by decide)
  · exact good_sound (a := 17153) (b := 7214) sub' (by decide)
  · exact good_sound (a := 33537) (b := 7214) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 33274) sub' (by decide)
  · exact good_sound (a := 505) (b := 6) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 473) (b := 6182) sub' (by decide)
  · exact good_sound (a := 24645) (b := 39354) sub' (by decide)
  · exact good_sound (a := 24953) (b := 32902) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 505) (b := 518) sub' (by decide)
  · exact good_sound (a := 473) (b := 7206) sub' (by decide)
  · exact good_sound (a := 505) (b := 6150) sub' (by decide)
  · exact good_sound (a := 505) (b := 4102) sub' (by decide)
  · exact good_sound (a := 24581) (b := 39354) sub' (by decide)
  · exact good_sound (a := 16389) (b := 39354) sub' (by decide)
  · exact good_sound (a := 505) (b := 32774) sub' (by decide)

private def g_s5 : Graph := extend g_s2 0 9

private def g_s6 : Graph := extend g_s5 2 8

private def g_s7 : Graph := extend g_s6 8 0

private def g_s8 : Graph := extend g_s7 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 94 (extend g_s8 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 93 (extend g_s8 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 92 (extend g_s8 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 91 (extend g_s8 9 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 513) (b := 7214) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 721) (b := 7214) sub' (by decide)
  · exact sound deg 2 94 _ sub' cert_7
  · exact good_sound (a := 705) (b := 7214) sub' (by decide)
  · exact good_sound (a := 641) (b := 7214) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 93 _ sub' cert_8
  · exact sound deg 2 92 _ sub' cert_9
  · exact sound deg 2 91 _ sub' cert_10
  · exact good_sound (a := 8833) (b := 7214) sub' (by decide)
  · exact good_sound (a := 16897) (b := 7214) sub' (by decide)
  · exact good_sound (a := 33281) (b := 7214) sub' (by decide)

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_8 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 261) (b := 39098) sub' (by decide)
  · exact good_sound (a := 261) (b := 39090) sub' (by decide)
  · exact good_sound (a := 261) (b := 39090) sub' (by decide)
  · exact good_sound (a := 7213) (b := 32978) sub' (by decide)
  · exact good_sound (a := 261) (b := 39090) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 261) (b := 39610) sub' (by decide)
  · exact good_sound (a := 261) (b := 40114) sub' (by decide)
  · exact good_sound (a := 261) (b := 39090) sub' (by decide)
  · exact good_sound (a := 261) (b := 39090) sub' (by decide)
  · exact good_sound (a := 261) (b := 47282) sub' (by decide)
  · exact good_sound (a := 261) (b := 55474) sub' (by decide)
  · exact good_sound (a := 261) (b := 39090) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_7 deg sub'
  · exact good_sound (a := 253) (b := 258) sub' (by decide)
  · exact good_sound (a := 761) (b := 262) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 7213) (b := 33234) sub' (by decide)
  · exact good_sound (a := 729) (b := 6438) sub' (by decide)
  · exact good_sound (a := 7213) (b := 33234) sub' (by decide)
  · exact good_sound (a := 25209) (b := 33158) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 729) (b := 7462) sub' (by decide)
  · exact good_sound (a := 761) (b := 6406) sub' (by decide)
  · exact good_sound (a := 761) (b := 4358) sub' (by decide)
  · exact good_sound (a := 7213) (b := 41426) sub' (by decide)
  · exact good_sound (a := 7213) (b := 49618) sub' (by decide)
  · exact good_sound (a := 761) (b := 33030) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 33274) sub' (by decide)
  · exact good_sound (a := 761) (b := 6) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 729) (b := 6182) sub' (by decide)
  · exact good_sound (a := 24645) (b := 39354) sub' (by decide)
  · exact good_sound (a := 25209) (b := 32902) sub' (by decide)
  · exact node_6 deg sub'
  · exact good_sound (a := 517) (b := 39354) sub' (by decide)
  · exact good_sound (a := 729) (b := 7206) sub' (by decide)
  · exact good_sound (a := 761) (b := 6150) sub' (by decide)
  · exact good_sound (a := 761) (b := 4102) sub' (by decide)
  · exact good_sound (a := 24581) (b := 39354) sub' (by decide)
  · exact good_sound (a := 16389) (b := 39354) sub' (by decide)
  · exact good_sound (a := 761) (b := 32774) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 90 (extend g_s2 0 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 89 (extend g_s2 0 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 88 (extend g_s2 0 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 100 _ sub' cert_1
  · exact good_sound (a := 209) (b := 7214) sub' (by decide)
  · exact sound deg 2 99 _ sub' cert_2
  · exact good_sound (a := 193) (b := 7214) sub' (by decide)
  · exact good_sound (a := 129) (b := 7214) sub' (by decide)
  · exact node_3 deg sub'
  · exact node_5 deg sub'
  · exact sound deg 2 90 _ sub' cert_11
  · exact sound deg 2 89 _ sub' cert_12
  · exact sound deg 2 88 _ sub' cert_13
  · exact good_sound (a := 8321) (b := 7214) sub' (by decide)
  · exact good_sound (a := 16385) (b := 7214) sub' (by decide)
  · exact good_sound (a := 32769) (b := 7214) sub' (by decide)

private def g_s9 : Graph := extend g_s1 15 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 87 (extend g_s9 2 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 84 (extend g_s9 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 2 83 (extend g_s9 2 7) = true := by
  decide +kernel

private def g_s10 : Graph := extend g_s9 2 8

private def g_s11 : Graph := extend g_s10 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 82 (extend g_s11 9 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 81 (extend g_s11 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 80 (extend g_s11 9 10) = true := by
  decide +kernel

private def g_s12 : Graph := extend g_s11 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 3 77 (extend g_s12 10 11) = true := by
  decide +kernel

private theorem node_12 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1037) (b := 35778) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact good_sound (a := 1037) (b := 35778) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6197) (b := 34250) sub' (by decide)
  · exact good_sound (a := 6197) (b := 34250) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact good_sound (a := 245) (b := 1802) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 77 _ sub' cert_20
  · exact good_sound (a := 5133) (b := 35778) sub' (by decide)
  · exact good_sound (a := 25613) (b := 35778) sub' (by decide)
  · exact good_sound (a := 17421) (b := 35778) sub' (by decide)
  · exact good_sound (a := 6197) (b := 34250) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 3 74 (extend g_s11 9 12) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 82 _ sub' cert_17
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7213) (b := 33746) sub' (by decide)
  · exact sound deg 2 81 _ sub' cert_18
  · exact good_sound (a := 6205) (b := 33730) sub' (by decide)
  · exact good_sound (a := 6205) (b := 33730) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 80 _ sub' cert_19
  · exact node_12 deg sub'
  · exact sound deg 3 74 _ sub' cert_21
  · exact good_sound (a := 6205) (b := 41922) sub' (by decide)
  · exact good_sound (a := 6205) (b := 50114) sub' (by decide)
  · exact good_sound (a := 6205) (b := 33730) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 73 (extend g_s10 1 9) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_11 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 773) (b := 32986) sub' (by decide)
  · exact good_sound (a := 7213) (b := 32978) sub' (by decide)
  · exact good_sound (a := 773) (b := 32994) sub' (by decide)
  · exact good_sound (a := 6205) (b := 32962) sub' (by decide)
  · exact good_sound (a := 6205) (b := 32962) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 73 _ sub' cert_22
  · exact good_sound (a := 773) (b := 34002) sub' (by decide)
  · exact good_sound (a := 773) (b := 35010) sub' (by decide)
  · exact good_sound (a := 773) (b := 37058) sub' (by decide)
  · exact good_sound (a := 6205) (b := 41154) sub' (by decide)
  · exact good_sound (a := 6205) (b := 49346) sub' (by decide)
  · exact good_sound (a := 6205) (b := 32962) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 2 72 (extend g_s9 2 15) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 33274) sub' (by decide)
  · exact sound deg 2 87 _ sub' cert_14
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6181) (b := 33242) sub' (by decide)
  · exact sound deg 3 84 _ sub' cert_15
  · exact sound deg 2 83 _ sub' cert_16
  · exact node_10 deg sub'
  · exact good_sound (a := 517) (b := 33242) sub' (by decide)
  · exact good_sound (a := 7205) (b := 33242) sub' (by decide)
  · exact good_sound (a := 6149) (b := 33242) sub' (by decide)
  · exact good_sound (a := 4101) (b := 33242) sub' (by decide)
  · exact good_sound (a := 24581) (b := 33242) sub' (by decide)
  · exact good_sound (a := 16389) (b := 33242) sub' (by decide)
  · exact sound deg 2 72 _ sub' cert_23

private def g_s13 : Graph := extend g_s1 15 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 2 71 (extend g_s13 2 1) = true := by
  decide +kernel

private def g_s14 : Graph := extend g_s13 2 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 86 (extend g_s14 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 69 (extend g_s14 4 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 2 85 (extend g_s14 4 15) = true := by
  decide +kernel

private theorem node_14 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21) (b := 42474) sub' (by decide)
  · exact good_sound (a := 197) (b := 282) sub' (by decide)
  · exact good_sound (a := 21) (b := 42474) sub' (by decide)
  · exact good_sound (a := 197) (b := 282) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 86 _ sub' cert_25
  · exact good_sound (a := 197) (b := 282) sub' (by decide)
  · exact good_sound (a := 197) (b := 794) sub' (by decide)
  · exact good_sound (a := 197) (b := 1306) sub' (by decide)
  · exact good_sound (a := 6165) (b := 42474) sub' (by decide)
  · exact good_sound (a := 4117) (b := 42474) sub' (by decide)
  · exact sound deg 3 69 _ sub' cert_26
  · exact good_sound (a := 16405) (b := 48554) sub' (by decide)
  · exact sound deg 2 85 _ sub' cert_27

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_28 : check 2 83 (extend g_s13 2 7) = true := by
  decide +kernel

private def g_s15 : Graph := extend g_s13 2 8

private def g_s16 : Graph := extend g_s15 1 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_29 : check 2 82 (extend g_s16 9 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_30 : check 2 68 (extend g_s16 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_31 : check 2 67 (extend g_s16 9 10) = true := by
  decide +kernel

private def g_s17 : Graph := extend g_s16 9 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_32 : check 3 64 (extend g_s17 10 11) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1037) (b := 48002) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact good_sound (a := 1037) (b := 48002) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6197) (b := 42442) sub' (by decide)
  · exact good_sound (a := 6197) (b := 42378) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact good_sound (a := 245) (b := 1802) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 64 _ sub' cert_32
  · exact good_sound (a := 5133) (b := 43970) sub' (by decide)
  · exact good_sound (a := 6197) (b := 42378) sub' (by decide)
  · exact good_sound (a := 17421) (b := 48002) sub' (by decide)
  · exact good_sound (a := 6197) (b := 42378) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_33 : check 3 61 (extend g_s16 9 12) = true := by
  decide +kernel

private theorem node_16 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 82 _ sub' cert_29
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7213) (b := 41938) sub' (by decide)
  · exact sound deg 2 68 _ sub' cert_30
  · exact good_sound (a := 6205) (b := 41922) sub' (by decide)
  · exact good_sound (a := 6205) (b := 41858) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 67 _ sub' cert_31
  · exact node_17 deg sub'
  · exact sound deg 3 61 _ sub' cert_33
  · exact good_sound (a := 6205) (b := 41858) sub' (by decide)
  · exact good_sound (a := 6205) (b := 58242) sub' (by decide)
  · exact good_sound (a := 6205) (b := 41858) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_34 : check 2 60 (extend g_s15 1 9) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_16 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 773) (b := 48298) sub' (by decide)
  · exact good_sound (a := 773) (b := 47282) sub' (by decide)
  · exact good_sound (a := 773) (b := 47266) sub' (by decide)
  · exact good_sound (a := 6205) (b := 41154) sub' (by decide)
  · exact good_sound (a := 6205) (b := 41090) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 60 _ sub' cert_34
  · exact good_sound (a := 773) (b := 48290) sub' (by decide)
  · exact good_sound (a := 773) (b := 47234) sub' (by decide)
  · exact good_sound (a := 773) (b := 45186) sub' (by decide)
  · exact good_sound (a := 6205) (b := 41090) sub' (by decide)
  · exact good_sound (a := 6205) (b := 57474) sub' (by decide)
  · exact good_sound (a := 6205) (b := 41090) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_35 : check 3 58 (extend g_s13 2 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_36 : check 2 72 (extend g_s13 2 15) = true := by
  decide +kernel

private theorem node_13 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 41466) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_24
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6181) (b := 41434) sub' (by decide)
  · exact node_14 deg sub'
  · exact sound deg 2 83 _ sub' cert_28
  · exact node_15 deg sub'
  · exact good_sound (a := 517) (b := 48554) sub' (by decide)
  · exact good_sound (a := 7205) (b := 41434) sub' (by decide)
  · exact good_sound (a := 6149) (b := 41434) sub' (by decide)
  · exact good_sound (a := 4101) (b := 41434) sub' (by decide)
  · exact sound deg 3 58 _ sub' cert_35
  · exact good_sound (a := 16389) (b := 48554) sub' (by decide)
  · exact sound deg 2 72 _ sub' cert_36

private def g_s18 : Graph := extend g_s1 15 14

private def g_s19 : Graph := extend g_s18 9 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_37 : check 2 57 (extend g_s19 2 1) = true := by
  decide +kernel

private def g_s20 : Graph := extend g_s19 2 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_38 : check 2 56 (extend g_s20 4 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_39 : check 3 53 (extend g_s20 4 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_40 : check 3 51 (extend g_s20 4 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_41 : check 2 50 (extend g_s20 4 15) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 21) (b := 50666) sub' (by decide)
  · exact good_sound (a := 197) (b := 282) sub' (by decide)
  · exact good_sound (a := 21) (b := 50666) sub' (by decide)
  · exact good_sound (a := 197) (b := 282) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 56 _ sub' cert_38
  · exact good_sound (a := 197) (b := 282) sub' (by decide)
  · exact good_sound (a := 197) (b := 794) sub' (by decide)
  · exact good_sound (a := 197) (b := 1306) sub' (by decide)
  · exact good_sound (a := 6165) (b := 50666) sub' (by decide)
  · exact good_sound (a := 4117) (b := 50666) sub' (by decide)
  · exact sound deg 3 53 _ sub' cert_39
  · exact sound deg 3 51 _ sub' cert_40
  · exact sound deg 2 50 _ sub' cert_41

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_42 : check 2 49 (extend g_s19 2 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_43 : check 2 82 (extend g_s19 2 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_44 : check 3 46 (extend g_s19 2 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_45 : check 3 44 (extend g_s19 2 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_46 : check 2 43 (extend g_s19 2 15) = true := by
  decide +kernel

private theorem node_19 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 49658) sub' (by decide)
  · exact sound deg 2 57 _ sub' cert_37
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6181) (b := 49626) sub' (by decide)
  · exact node_20 deg sub'
  · exact sound deg 2 49 _ sub' cert_42
  · exact sound deg 2 82 _ sub' cert_43
  · exact good_sound (a := 517) (b := 56746) sub' (by decide)
  · exact good_sound (a := 7205) (b := 49626) sub' (by decide)
  · exact good_sound (a := 6149) (b := 49626) sub' (by decide)
  · exact good_sound (a := 4101) (b := 49626) sub' (by decide)
  · exact sound deg 3 46 _ sub' cert_44
  · exact sound deg 3 44 _ sub' cert_45
  · exact sound deg 2 43 _ sub' cert_46

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_47 : check 2 42 (extend g_s18 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_48 : check 2 41 (extend g_s18 9 10) = true := by
  decide +kernel

private def g_s21 : Graph := extend g_s18 9 11

private def g_s22 : Graph := extend g_s21 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_49 : check 2 40 (extend g_s22 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_50 : check 2 39 (extend g_s22 13 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_51 : check 4 36 (extend g_s22 13 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_52 : check 2 35 (extend g_s22 13 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_53 : check 2 34 (extend g_s22 13 15) = true := by
  decide +kernel

private theorem node_22 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s22 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s22 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8317) (b := 56194) sub' (by decide)
  · exact sound deg 2 40 _ sub' cert_49
  · exact good_sound (a := 8317) (b := 56194) sub' (by decide)
  · exact good_sound (a := 8317) (b := 56194) sub' (by decide)
  · exact good_sound (a := 8317) (b := 56194) sub' (by decide)
  · exact good_sound (a := 8317) (b := 56194) sub' (by decide)
  · exact good_sound (a := 8317) (b := 56194) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 39 _ sub' cert_50
  · exact good_sound (a := 8821) (b := 56714) sub' (by decide)
  · exact good_sound (a := 9341) (b := 56194) sub' (by decide)
  · exact sound deg 4 36 _ sub' cert_51
  · exact sound deg 2 35 _ sub' cert_52
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 34 _ sub' cert_53

private theorem node_21 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s21 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s21 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1037) (b := 56194) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact good_sound (a := 1037) (b := 56194) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6197) (b := 50634) sub' (by decide)
  · exact good_sound (a := 6197) (b := 50570) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact good_sound (a := 245) (b := 1802) sub' (by decide)
  · exact absurd rfl hne
  · exact node_22 deg sub'
  · exact good_sound (a := 5133) (b := 52162) sub' (by decide)
  · exact good_sound (a := 6197) (b := 58762) sub' (by decide)
  · exact good_sound (a := 6197) (b := 50570) sub' (by decide)
  · exact good_sound (a := 6197) (b := 50570) sub' (by decide)

private def g_s23 : Graph := extend g_s18 9 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_54 : check 2 33 (extend g_s23 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_55 : check 2 32 (extend g_s23 13 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_56 : check 4 29 (extend g_s23 13 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_57 : check 2 28 (extend g_s23 13 15) = true := by
  decide +kernel

private theorem node_23 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s23 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s23 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8317) (b := 54146) sub' (by decide)
  · exact sound deg 2 33 _ sub' cert_54
  · exact good_sound (a := 8317) (b := 54146) sub' (by decide)
  · exact good_sound (a := 8317) (b := 54146) sub' (by decide)
  · exact good_sound (a := 8317) (b := 54146) sub' (by decide)
  · exact good_sound (a := 8317) (b := 54146) sub' (by decide)
  · exact good_sound (a := 8317) (b := 54146) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 32 _ sub' cert_55
  · exact good_sound (a := 8789) (b := 56746) sub' (by decide)
  · exact good_sound (a := 9341) (b := 54146) sub' (by decide)
  · exact good_sound (a := 10365) (b := 54146) sub' (by decide)
  · exact sound deg 4 29 _ sub' cert_56
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 2 28 _ sub' cert_57

private theorem node_18 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_19 deg sub'
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7213) (b := 50130) sub' (by decide)
  · exact sound deg 2 42 _ sub' cert_47
  · exact good_sound (a := 6205) (b := 50114) sub' (by decide)
  · exact good_sound (a := 6205) (b := 50050) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 41 _ sub' cert_48
  · exact node_21 deg sub'
  · exact node_23 deg sub'
  · exact good_sound (a := 6205) (b := 58242) sub' (by decide)
  · exact good_sound (a := 6205) (b := 50050) sub' (by decide)
  · exact good_sound (a := 6205) (b := 50050) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 24661) (b := 40362) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 24661) (b := 40362) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 24661) (b := 40362) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 24661) (b := 40362) sub' (by decide)
  · exact good_sound (a := 24661) (b := 40362) sub' (by decide)
  · exact good_sound (a := 24661) (b := 40874) sub' (by decide)
  · exact good_sound (a := 24661) (b := 40362) sub' (by decide)
  · exact good_sound (a := 24661) (b := 40362) sub' (by decide)
  · exact good_sound (a := 24661) (b := 40362) sub' (by decide)
  · exact node_13 deg sub'
  · exact node_18 deg sub'
  · exact absurd rfl hne

private def g_s24 : Graph := extend g_0 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_58 : check 2 27 (extend g_s24 0 3) = true := by
  decide +kernel

private def g_s25 : Graph := extend g_s24 0 5

private def g_s26 : Graph := extend g_s25 10 0

private def g_s27 : Graph := extend g_s26 2 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_59 : check 2 26 (extend g_s27 4 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_60 : check 2 25 (extend g_s27 4 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_61 : check 2 24 (extend g_s27 4 14) = true := by
  decide +kernel

private theorem node_27 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s27 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s27 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 26 _ sub' cert_59
  · exact good_sound (a := 225) (b := 22) sub' (by decide)
  · exact good_sound (a := 225) (b := 22) sub' (by decide)
  · exact good_sound (a := 229) (b := 282) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24673) (b := 32918) sub' (by decide)
  · exact good_sound (a := 225) (b := 790) sub' (by decide)
  · exact good_sound (a := 225) (b := 534) sub' (by decide)
  · exact good_sound (a := 229) (b := 1306) sub' (by decide)
  · exact good_sound (a := 225) (b := 6166) sub' (by decide)
  · exact good_sound (a := 225) (b := 4118) sub' (by decide)
  · exact sound deg 2 25 _ sub' cert_60
  · exact sound deg 2 24 _ sub' cert_61
  · exact good_sound (a := 225) (b := 32790) sub' (by decide)

private theorem node_26 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s26 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s26 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 6458) sub' (by decide)
  · exact good_sound (a := 225) (b := 6) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_27 deg sub'
  · exact good_sound (a := 197) (b := 6458) sub' (by decide)
  · exact good_sound (a := 133) (b := 6458) sub' (by decide)
  · exact good_sound (a := 225) (b := 774) sub' (by decide)
  · exact good_sound (a := 225) (b := 518) sub' (by decide)
  · exact good_sound (a := 1029) (b := 6458) sub' (by decide)
  · exact good_sound (a := 24673) (b := 39046) sub' (by decide)
  · exact good_sound (a := 24673) (b := 36998) sub' (by decide)
  · exact good_sound (a := 8325) (b := 6458) sub' (by decide)
  · exact good_sound (a := 16389) (b := 6458) sub' (by decide)
  · exact good_sound (a := 225) (b := 32774) sub' (by decide)

private theorem node_25 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s25 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s25 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_26 deg sub'
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact good_sound (a := 225) (b := 1038) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6193) (b := 33998) sub' (by decide)
  · exact good_sound (a := 24673) (b := 33934) sub' (by decide)
  · exact good_sound (a := 245) (b := 1290) sub' (by decide)
  · exact good_sound (a := 245) (b := 1802) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24673) (b := 40078) sub' (by decide)
  · exact good_sound (a := 24673) (b := 38030) sub' (by decide)
  · exact good_sound (a := 6193) (b := 42126) sub' (by decide)
  · exact good_sound (a := 6193) (b := 50318) sub' (by decide)
  · exact good_sound (a := 225) (b := 33806) sub' (by decide)

private def g_s28 : Graph := extend g_s24 0 8

private def g_s29 : Graph := extend g_s28 2 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_62 : check 2 23 (extend g_s29 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_63 : check 2 22 (extend g_s29 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_64 : check 2 21 (extend g_s29 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_65 : check 2 20 (extend g_s29 9 12) = true := by
  decide +kernel

private theorem node_29 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s29 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s29 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 769) (b := 6206) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 25425) (b := 40110) sub' (by decide)
  · exact sound deg 2 23 _ sub' cert_62
  · exact good_sound (a := 961) (b := 6206) sub' (by decide)
  · exact good_sound (a := 897) (b := 6206) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 22 _ sub' cert_63
  · exact sound deg 2 21 _ sub' cert_64
  · exact sound deg 2 20 _ sub' cert_65
  · exact good_sound (a := 9089) (b := 6206) sub' (by decide)
  · exact good_sound (a := 17153) (b := 6206) sub' (by decide)
  · exact good_sound (a := 33537) (b := 6206) sub' (by decide)

private theorem node_28 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s28 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s28 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 6458) sub' (by decide)
  · exact good_sound (a := 505) (b := 6) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 24921) (b := 39078) sub' (by decide)
  · exact good_sound (a := 197) (b := 6458) sub' (by decide)
  · exact good_sound (a := 133) (b := 6458) sub' (by decide)
  · exact node_29 deg sub'
  · exact good_sound (a := 505) (b := 518) sub' (by decide)
  · exact good_sound (a := 24921) (b := 40102) sub' (by decide)
  · exact good_sound (a := 24953) (b := 39046) sub' (by decide)
  · exact good_sound (a := 24953) (b := 36998) sub' (by decide)
  · exact good_sound (a := 8325) (b := 6458) sub' (by decide)
  · exact good_sound (a := 16389) (b := 6458) sub' (by decide)
  · exact good_sound (a := 505) (b := 32774) sub' (by decide)

private def g_s30 : Graph := extend g_s24 0 9

private def g_s31 : Graph := extend g_s30 2 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_66 : check 2 19 (extend g_s31 9 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_67 : check 2 18 (extend g_s31 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_68 : check 2 17 (extend g_s31 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_69 : check 2 16 (extend g_s31 9 12) = true := by
  decide +kernel

private theorem node_31 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s31 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s31 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 513) (b := 6458) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 25169) (b := 40110) sub' (by decide)
  · exact sound deg 2 19 _ sub' cert_66
  · exact good_sound (a := 705) (b := 6458) sub' (by decide)
  · exact good_sound (a := 641) (b := 6458) sub' (by decide)
  · exact good_sound (a := 253) (b := 770) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 18 _ sub' cert_67
  · exact sound deg 2 17 _ sub' cert_68
  · exact sound deg 2 16 _ sub' cert_69
  · exact good_sound (a := 8833) (b := 6458) sub' (by decide)
  · exact good_sound (a := 16897) (b := 6458) sub' (by decide)
  · exact good_sound (a := 33281) (b := 6458) sub' (by decide)

private theorem node_30 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s30 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s30 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 6458) sub' (by decide)
  · exact good_sound (a := 761) (b := 6) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 25177) (b := 39078) sub' (by decide)
  · exact good_sound (a := 197) (b := 6458) sub' (by decide)
  · exact good_sound (a := 133) (b := 6458) sub' (by decide)
  · exact node_31 deg sub'
  · exact good_sound (a := 517) (b := 6458) sub' (by decide)
  · exact good_sound (a := 25177) (b := 40102) sub' (by decide)
  · exact good_sound (a := 25209) (b := 39046) sub' (by decide)
  · exact good_sound (a := 25209) (b := 36998) sub' (by decide)
  · exact good_sound (a := 8325) (b := 6458) sub' (by decide)
  · exact good_sound (a := 16389) (b := 6458) sub' (by decide)
  · exact good_sound (a := 761) (b := 32774) sub' (by decide)

private def g_s32 : Graph := extend g_s24 0 10

private def g_s33 : Graph := extend g_s32 2 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_70 : check 3 13 (extend g_s33 3 0) = true := by
  decide +kernel

private theorem node_33 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s33 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s33 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 13 _ sub' cert_70
  · exact good_sound (a := 245) (b := 266) sub' (by decide)
  · exact good_sound (a := 1265) (b := 14) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 25681) (b := 39086) sub' (by decide)
  · exact good_sound (a := 7217) (b := 32974) sub' (by decide)
  · exact good_sound (a := 25713) (b := 32910) sub' (by decide)
  · exact good_sound (a := 245) (b := 266) sub' (by decide)
  · exact good_sound (a := 245) (b := 778) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 25713) (b := 39054) sub' (by decide)
  · exact good_sound (a := 25713) (b := 37006) sub' (by decide)
  · exact good_sound (a := 7217) (b := 41102) sub' (by decide)
  · exact good_sound (a := 7217) (b := 49294) sub' (by decide)
  · exact good_sound (a := 1265) (b := 32782) sub' (by decide)

private theorem node_32 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s32 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s32 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 6458) sub' (by decide)
  · exact good_sound (a := 1265) (b := 6) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 25681) (b := 39078) sub' (by decide)
  · exact good_sound (a := 197) (b := 6458) sub' (by decide)
  · exact good_sound (a := 133) (b := 6458) sub' (by decide)
  · exact good_sound (a := 1265) (b := 774) sub' (by decide)
  · exact good_sound (a := 1265) (b := 518) sub' (by decide)
  · exact node_33 deg sub'
  · exact good_sound (a := 25713) (b := 39046) sub' (by decide)
  · exact good_sound (a := 25713) (b := 36998) sub' (by decide)
  · exact good_sound (a := 8325) (b := 6458) sub' (by decide)
  · exact good_sound (a := 16389) (b := 6458) sub' (by decide)
  · exact good_sound (a := 1265) (b := 32774) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_71 : check 2 12 (extend g_s24 0 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_72 : check 2 11 (extend g_s24 0 12) = true := by
  decide +kernel

private theorem node_24 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s24 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s24 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 27 _ sub' cert_58
  · exact good_sound (a := 24657) (b := 40110) sub' (by decide)
  · exact node_25 deg sub'
  · exact good_sound (a := 193) (b := 6206) sub' (by decide)
  · exact good_sound (a := 129) (b := 6206) sub' (by decide)
  · exact node_28 deg sub'
  · exact node_30 deg sub'
  · exact node_32 deg sub'
  · exact sound deg 2 12 _ sub' cert_71
  · exact sound deg 2 11 _ sub' cert_72
  · exact good_sound (a := 8321) (b := 6206) sub' (by decide)
  · exact good_sound (a := 16385) (b := 6206) sub' (by decide)
  · exact good_sound (a := 32769) (b := 6206) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_73 : check 3 8 (extend g_0 12 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_74 : check 3 5 (extend g_0 12 14) = true := by
  decide +kernel

private def g_s34 : Graph := extend g_0 12 15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_75 : check 2 4 (extend g_s34 7 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_76 : check 2 3 (extend g_s34 7 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_77 : check 2 2 (extend g_s34 7 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_78 : check 2 1 (extend g_s34 7 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_79 : check 2 0 (extend g_s34 7 14) = true := by
  decide +kernel

private theorem node_34 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s34 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s34 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 24661) (b := 7594) sub' (by decide)
  · exact sound deg 2 4 _ sub' cert_75
  · exact good_sound (a := 24661) (b := 7594) sub' (by decide)
  · exact sound deg 2 3 _ sub' cert_76
  · exact good_sound (a := 24661) (b := 7594) sub' (by decide)
  · exact sound deg 2 2 _ sub' cert_77
  · exact absurd rfl hne
  · exact good_sound (a := 24661) (b := 7594) sub' (by decide)
  · exact good_sound (a := 24661) (b := 8106) sub' (by decide)
  · exact good_sound (a := 24661) (b := 7594) sub' (by decide)
  · exact good_sound (a := 24661) (b := 7594) sub' (by decide)
  · exact good_sound (a := 24661) (b := 7594) sub' (by decide)
  · exact sound deg 2 1 _ sub' cert_78
  · exact sound deg 2 0 _ sub' cert_79
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 101 _ sub' cert_0
  · exact good_sound (a := 213) (b := 7466) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 213) (b := 7466) sub' (by decide)
  · exact node_24 deg sub'
  · exact good_sound (a := 213) (b := 7466) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 213) (b := 7466) sub' (by decide)
  · exact good_sound (a := 213) (b := 7978) sub' (by decide)
  · exact good_sound (a := 213) (b := 7466) sub' (by decide)
  · exact good_sound (a := 213) (b := 7466) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 3 8 _ sub' cert_73
  · exact sound deg 3 5 _ sub' cert_74
  · exact node_34 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29730

theorem PEqualNP.Outside.L_lib_29730 :
  let N : List (List ℕ) := [[1, 2], [2, 8], [3, 4], [4, 10], [5, 6], [6, 11], [7, 13], [0, 15], [3, 9], [2, 3], [4, 5], [6, 12], [6, 7], [7, 14], [0, 7], [0, 2]]
  ∀ M : List (List ℕ), M.length = 16 →
    (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
      (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29730.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
