import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30045

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 8], [2, 12], [3, 4], [4, 14], [6, 15], [6, 7], [0, 7], [0, 9], [1, 10], [0, 1], [2, 11], [1, 2], [2, 13], [2, 3], [4, 6], [5, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 9 ∧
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
  a.testBit 5 && b.testBit 9 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 9 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(6, [0, 111, 1, 111, 30, 35, 0, 0, 36, 111, 55, 112, 111, 111, 111, 110]), (14, [113, 114, 2, 114, 0, 23, 0, 115, 113, 114, 113, 116, 114, 114, 0, 27]), (3, [117, 118, 3, 0, 0, 11, 13, 119, 117, 118, 117, 120, 118, 118, 0, 21]), (11, [121, 0, 0, 4, 122, 121, 121, 123, 121, 124, 121, 0, 9, 10, 125, 126]), (7, [0, 127, 128, 5, 129, 130, 131, 0, 132, 0, 133, 134, 135, 136, 137, 138]), (13, [139, 140, 0, 0, 141, 6, 142, 143, 139, 140, 139, 144, 140, 0, 145, 146]), (2, [147, 148, 0, 0, 0, 7, 149, 150, 147, 148, 147, 147, 148, 148, 151, 8]), (15, [152, 152, 153, 152, 152, 0, 0, 154, 152, 152, 152, 152, 152, 152, 152, 0]), (4, [155, 156, 157, 156, 0, 158, 0, 159, 155, 156, 155, 160, 156, 156, 156, 0]), (13, [161, 140, 0, 0, 162, 161, 161, 143, 161, 140, 161, 144, 140, 0, 163, 164]), (13, [165, 140, 0, 0, 166, 165, 165, 143, 165, 140, 165, 144, 140, 0, 167, 168]), (7, [0, 169, 128, 170, 129, 130, 131, 0, 132, 0, 133, 171, 172, 173, 12, 138]), (2, [174, 174, 0, 0, 0, 175, 176, 175, 174, 174, 174, 174, 174, 174, 175, 177]), (11, [121, 0, 0, 14, 122, 121, 121, 123, 121, 124, 121, 0, 19, 20, 178, 126]), (7, [0, 127, 128, 15, 129, 130, 131, 0, 132, 0, 133, 134, 135, 136, 179, 138]), (13, [139, 140, 0, 0, 180, 16, 181, 143, 139, 140, 139, 144, 140, 0, 182, 183]), (15, [184, 185, 185, 17, 185, 0, 0, 186, 184, 185, 184, 184, 185, 185, 187, 0]), (2, [188, 189, 0, 0, 0, 152, 152, 190, 188, 189, 188, 191, 189, 189, 192, 18]), (4, [155, 156, 193, 156, 0, 158, 0, 159, 155, 156, 155, 160, 156, 156, 156, 0]), (13, [161, 140, 0, 0, 162, 161, 161, 143, 161, 140, 161, 144, 140, 0, 194, 164]), (13, [165, 140, 0, 0, 166, 165, 165, 143, 165, 140, 165, 144, 140, 0, 195, 168]), (7, [0, 196, 128, 197, 129, 130, 131, 0, 132, 0, 133, 198, 199, 200, 22, 138]), (2, [174, 174, 0, 0, 0, 175, 176, 175, 174, 174, 174, 174, 174, 174, 175, 177]), (5, [201, 202, 203, 204, 205, 0, 0, 0, 206, 24, 207, 208, 209, 210, 211, 212]), (7, [0, 213, 128, 214, 215, 130, 25, 0, 132, 0, 133, 216, 217, 218, 219, 220]), (11, [221, 0, 0, 222, 223, 224, 26, 225, 221, 221, 221, 0, 226, 227, 228, 229]), (15, [230, 230, 230, 230, 230, 0, 0, 231, 230, 230, 230, 230, 230, 230, 230, 0]), (5, [201, 232, 203, 233, 205, 0, 0, 0, 206, 28, 207, 234, 235, 236, 237, 212]), (7, [0, 238, 128, 239, 215, 130, 29, 0, 132, 0, 133, 240, 241, 242, 243, 220]), (15, [230, 230, 230, 230, 230, 0, 0, 244, 230, 230, 230, 230, 230, 230, 230, 0]), (2, [245, 245, 0, 0, 0, 246, 31, 247, 245, 245, 245, 245, 245, 245, 34, 248]), (5, [201, 249, 203, 250, 205, 0, 0, 0, 206, 32, 207, 251, 252, 253, 254, 212])]
private def br_1 : List (Nat × List Nat) := [(7, [0, 255, 128, 256, 215, 130, 33, 0, 132, 0, 133, 257, 258, 259, 176, 220]), (15, [230, 230, 230, 230, 230, 0, 0, 260, 230, 230, 230, 230, 230, 230, 230, 0]), (14, [261, 261, 261, 261, 0, 262, 0, 263, 261, 261, 261, 261, 261, 261, 0, 264]), (15, [265, 265, 265, 265, 265, 0, 0, 266, 265, 265, 265, 265, 265, 265, 265, 0]), (0, [0, 0, 267, 37, 268, 269, 41, 270, 0, 271, 272, 273, 44, 48, 52, 274]), (2, [38, 275, 0, 0, 0, 39, 276, 277, 278, 275, 279, 280, 275, 275, 281, 40]), (7, [0, 282, 128, 147, 283, 130, 284, 0, 285, 0, 133, 286, 287, 288, 174, 289]), (15, [290, 291, 291, 188, 291, 0, 0, 292, 293, 291, 294, 295, 291, 291, 188, 0]), (4, [296, 297, 297, 156, 0, 298, 0, 299, 300, 297, 301, 302, 297, 297, 156, 0]), (5, [201, 303, 304, 305, 205, 0, 0, 0, 306, 42, 307, 308, 309, 310, 311, 212]), (7, [0, 312, 313, 314, 215, 130, 43, 0, 315, 0, 316, 317, 318, 319, 320, 220]), (15, [230, 321, 321, 321, 321, 0, 0, 322, 323, 321, 324, 325, 321, 321, 321, 0]), (1, [326, 0, 0, 327, 45, 46, 328, 329, 330, 331, 332, 333, 0, 334, 335, 47]), (2, [336, 337, 0, 0, 0, 338, 339, 340, 341, 337, 342, 343, 336, 336, 344, 345]), (15, [346, 347, 347, 346, 347, 0, 0, 348, 349, 347, 350, 351, 346, 346, 346, 0]), (4, [352, 353, 353, 352, 0, 354, 0, 355, 356, 353, 357, 358, 352, 352, 352, 0]), (12, [359, 360, 0, 361, 49, 50, 362, 363, 364, 360, 365, 366, 0, 0, 367, 51]), (2, [368, 369, 0, 0, 0, 370, 371, 372, 373, 369, 374, 375, 369, 368, 376, 377]), (15, [378, 379, 379, 378, 379, 0, 0, 380, 381, 379, 382, 383, 379, 378, 378, 0]), (4, [384, 385, 385, 384, 0, 386, 0, 387, 388, 385, 389, 390, 385, 384, 384, 0]), (3, [391, 392, 392, 0, 0, 53, 393, 394, 395, 392, 396, 397, 392, 392, 0, 54]), (15, [398, 399, 399, 399, 399, 0, 0, 400, 401, 399, 402, 403, 399, 399, 398, 0]), (4, [404, 405, 405, 405, 0, 406, 0, 407, 408, 405, 409, 410, 405, 405, 404, 0]), (14, [411, 114, 56, 114, 0, 88, 0, 115, 411, 114, 93, 116, 114, 114, 0, 107]), (3, [412, 118, 57, 0, 0, 68, 70, 119, 412, 118, 81, 120, 118, 118, 0, 86]), (7, [0, 58, 128, 59, 129, 130, 131, 0, 132, 0, 133, 134, 62, 65, 137, 138]), (11, [121, 0, 0, 127, 122, 121, 121, 123, 121, 413, 121, 0, 414, 415, 125, 126]), (13, [416, 140, 0, 0, 141, 60, 142, 143, 416, 140, 416, 144, 140, 0, 145, 146]), (8, [417, 0, 418, 418, 419, 417, 417, 420, 0, 421, 0, 61, 422, 423, 424, 425]), (10, [426, 427, 0, 428, 429, 430, 430, 431, 426, 432, 0, 0, 433, 434, 435, 436]), (1, [437, 0, 0, 438, 439, 63, 440, 441, 437, 442, 437, 443, 0, 444, 445, 446]), (8, [417, 0, 447, 447, 419, 417, 417, 420, 0, 448, 0, 64, 449, 450, 424, 425])]
private def br_2 : List (Nat × List Nat) := [(10, [426, 451, 0, 428, 429, 430, 430, 431, 426, 452, 0, 0, 428, 428, 435, 436]), (12, [453, 454, 0, 455, 456, 66, 457, 458, 453, 454, 453, 459, 0, 0, 460, 461]), (8, [417, 0, 462, 462, 419, 417, 417, 420, 0, 463, 0, 67, 464, 465, 424, 425]), (10, [426, 466, 0, 428, 429, 430, 430, 431, 426, 467, 0, 0, 468, 428, 435, 436]), (7, [0, 169, 128, 170, 129, 130, 131, 0, 132, 0, 133, 171, 172, 173, 69, 138]), (2, [174, 174, 0, 0, 0, 175, 176, 175, 174, 174, 174, 174, 174, 174, 175, 177]), (7, [0, 71, 128, 72, 129, 130, 131, 0, 132, 0, 133, 134, 75, 78, 179, 138]), (11, [121, 0, 0, 127, 122, 121, 121, 123, 121, 413, 121, 0, 414, 415, 469, 126]), (13, [470, 140, 0, 0, 180, 73, 181, 143, 470, 140, 470, 144, 140, 0, 182, 183]), (8, [417, 0, 418, 418, 419, 417, 417, 420, 0, 471, 0, 74, 422, 423, 418, 425]), (10, [426, 427, 0, 428, 429, 430, 430, 431, 426, 472, 0, 0, 433, 434, 428, 436]), (1, [437, 0, 0, 438, 473, 76, 474, 441, 437, 442, 437, 443, 0, 444, 475, 476]), (8, [417, 0, 447, 447, 419, 417, 417, 420, 0, 448, 0, 77, 449, 450, 447, 425]), (10, [426, 451, 0, 428, 429, 430, 430, 431, 426, 452, 0, 0, 428, 428, 428, 436]), (12, [477, 454, 0, 455, 478, 79, 479, 458, 477, 454, 477, 459, 0, 0, 480, 481]), (8, [417, 0, 462, 462, 419, 417, 417, 420, 0, 482, 0, 80, 464, 465, 462, 425]), (10, [426, 466, 0, 428, 429, 430, 430, 431, 426, 483, 0, 0, 468, 428, 428, 436]), (7, [0, 82, 484, 83, 129, 130, 131, 0, 132, 0, 133, 134, 84, 85, 137, 138]), (11, [121, 0, 0, 485, 122, 121, 121, 123, 121, 486, 121, 0, 487, 488, 469, 126]), (11, [121, 0, 0, 489, 122, 121, 121, 123, 121, 490, 121, 0, 491, 492, 493, 126]), (11, [121, 0, 0, 494, 122, 121, 121, 123, 121, 495, 121, 0, 491, 496, 497, 126]), (11, [121, 0, 0, 498, 122, 121, 121, 123, 121, 499, 121, 0, 491, 492, 500, 126]), (7, [0, 196, 128, 197, 129, 130, 131, 0, 132, 0, 133, 198, 199, 200, 87, 138]), (2, [174, 174, 0, 0, 0, 175, 176, 175, 174, 174, 174, 174, 174, 174, 175, 177]), (5, [201, 202, 203, 204, 205, 0, 0, 0, 206, 89, 207, 208, 209, 210, 211, 212]), (7, [0, 213, 128, 214, 215, 130, 90, 0, 132, 0, 133, 216, 217, 218, 219, 220]), (15, [230, 230, 230, 230, 230, 0, 0, 91, 230, 230, 230, 230, 230, 230, 230, 0]), (8, [501, 0, 502, 503, 504, 505, 505, 506, 0, 501, 0, 92, 507, 508, 509, 510]), (11, [221, 0, 0, 511, 512, 513, 513, 514, 221, 221, 221, 0, 515, 516, 517, 518]), (7, [0, 94, 519, 96, 129, 130, 131, 0, 132, 0, 133, 134, 100, 104, 106, 138]), (8, [520, 0, 521, 522, 523, 520, 520, 524, 0, 525, 0, 95, 526, 527, 528, 529]), (11, [530, 0, 0, 531, 532, 530, 530, 533, 530, 486, 486, 0, 534, 535, 536, 537])]
private def br_3 : List (Nat × List Nat) := [(11, [490, 0, 0, 538, 97, 538, 539, 538, 490, 490, 490, 0, 540, 541, 542, 543]), (13, [544, 545, 0, 0, 546, 98, 181, 547, 544, 545, 544, 548, 545, 0, 549, 550]), (8, [520, 0, 521, 99, 523, 520, 520, 524, 0, 551, 0, 532, 552, 553, 554, 529]), (15, [555, 556, 556, 557, 556, 0, 0, 503, 555, 556, 558, 559, 556, 556, 557, 0]), (1, [560, 0, 0, 561, 562, 101, 563, 329, 560, 331, 560, 333, 0, 564, 565, 566]), (9, [0, 0, 567, 567, 568, 102, 568, 569, 570, 0, 567, 567, 571, 572, 567, 568]), (11, [495, 0, 0, 573, 103, 540, 574, 540, 495, 495, 495, 0, 540, 575, 576, 577]), (2, [287, 578, 0, 0, 0, 579, 258, 580, 287, 578, 287, 287, 578, 578, 581, 582]), (11, [499, 0, 0, 583, 105, 541, 584, 541, 499, 499, 499, 0, 540, 541, 585, 586]), (2, [288, 578, 0, 0, 0, 587, 259, 580, 288, 578, 288, 288, 578, 578, 588, 589]), (2, [174, 174, 0, 0, 0, 590, 176, 590, 174, 174, 174, 174, 174, 174, 590, 591]), (5, [201, 232, 203, 233, 205, 0, 0, 0, 206, 108, 207, 234, 235, 236, 237, 212]), (7, [0, 238, 128, 239, 215, 130, 109, 0, 132, 0, 133, 240, 241, 242, 243, 220]), (15, [230, 230, 230, 230, 230, 0, 0, 244, 230, 230, 230, 230, 230, 230, 230, 0]), (4, [592, 592, 592, 592, 0, 593, 0, 594, 592, 592, 592, 592, 592, 592, 592, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(34229, 29258), (34229, 31306), (116, 32523), (1397, 29194), (1397, 29322), (1397, 31242), (116, 16139), (1397, 12810), (1397, 12938), (1397, 14858), (3425, 29198), (3441, 29198), (3553, 29198), (108, 3841), (19809, 12814), (36193, 29198), (32950, 20297), (32948, 32587), (240, 32527), (160, 65375), (224, 32527), (34228, 29259), (33972, 29515), (34996, 29515), (37044, 20297), (41140, 20297), (16608, 16143), (32992, 32527), (108, 16131), (1389, 12802), (172, 48979), (172, 16195)]
private def lf_1 : List (Nat × Nat) := [(1389, 12930), (1389, 14850), (172, 65363), (172, 48963), (248, 16135), (3449, 12806), (36281, 12870), (3449, 12934), (3449, 29190), (100, 65307), (19817, 45590), (100, 65435), (32868, 32539), (34149, 29210), (19817, 12822), (3513, 45638), (34149, 29338), (34149, 31258), (15713, 16910), (15729, 16910), (32097, 526), (48481, 16910), (11617, 21006), (11633, 21006), (28001, 4622), (44385, 21006), (12458, 36693), (168, 48983), (14506, 34645), (12456, 36695), (8360, 40791), (16608, 16135)]
private def lf_2 : List (Nat × Nat) := [(16548, 48987), (49328, 16199), (49316, 16219), (52657, 12878), (49332, 16203), (16556, 48979), (32952, 16195), (32952, 32579), (16556, 48963), (232, 48919), (3433, 45590), (3433, 45718), (3433, 61974), (1381, 61978), (3433, 12806), (1509, 61978), (3429, 61978), (17765, 45594), (3433, 12822), (64945, 590), (60849, 4686), (45226, 3925), (32936, 16215), (47274, 1877), (45224, 3927), (41128, 8023), (34101, 29386), (28714, 36821), (32820, 32715), (16424, 49111), (32816, 32719), (34100, 29387)]
private def lf_3 : List (Nat × Nat) := [(33844, 29643), (30762, 34773), (28712, 36823), (24616, 40919), (16416, 49119), (32800, 32735), (28842, 36693), (16552, 48983), (32944, 32591), (30890, 34645), (28840, 36695), (24744, 40791), (16544, 48991), (32928, 32607), (224, 3841), (19881, 45654), (36273, 29262), (3489, 62046), (116, 3969), (32169, 33366), (28073, 37462), (19873, 45662), (36257, 29278), (224, 65311), (3425, 62110), (61482, 4053), (49192, 16343), (63530, 2005), (61480, 4055), (57384, 8151), (49184, 16351), (61610, 3925)]
private def lf_4 : List (Nat × Nat) := [(49320, 16215), (63658, 1877), (61608, 3927), (57512, 8023), (49312, 16223), (1397, 62090), (112, 16135), (1445, 62042), (112, 16263), (34213, 29274), (45114, 4037), (32824, 16327), (47162, 1989), (45112, 4039), (41016, 8135), (49200, 16327), (45242, 3909), (32952, 16199), (47290, 1861), (45240, 3911), (41144, 8007), (1381, 62106), (112, 32527), (17829, 45658), (112, 32655), (50597, 12890), (96, 65311), (96, 65439), (32949, 32586), (32945, 32590), (161, 65374), (374, 641)]
private def lf_5 : List (Nat × Nat) := [(374, 513), (33973, 29514), (34997, 29514), (32929, 32606), (121, 12806), (32953, 16198), (121, 12934), (121, 16134), (121, 15878), (121, 14854), (32953, 32582), (12538, 3845), (240, 16135), (224, 16135), (33206, 16969), (14586, 1797), (12536, 3847), (8440, 7943), (32992, 16135), (358, 49689), (16489, 45590), (16489, 45718), (16489, 48918), (16489, 48662), (16489, 47638), (33126, 16921), (16489, 12822), (185, 48966), (16489, 12950), (16489, 16150), (16489, 15894), (16489, 14870)]
private def lf_6 : List (Nat × Nat) := [(32830, 705), (32828, 705), (32824, 705), (33086, 705), (33852, 705), (34878, 705), (36924, 705), (41020, 705), (49200, 705), (32958, 577), (32956, 577), (32952, 577), (33214, 577), (33980, 577), (35006, 577), (37052, 577), (41148, 577), (49328, 577), (97, 61982), (97, 62110), (97, 65310), (97, 65054), (97, 64030), (1396, 515), (37045, 20298), (37053, 3906), (1397, 642), (4213, 3842), (1397, 514), (4213, 3586), (1397, 2562), (37045, 28490)]
private def lf_7 : List (Nat × Nat) := [(37053, 20290), (370, 12805), (12409, 518), (4261, 36690), (45241, 3910), (12409, 646), (12409, 3846), (12409, 3590), (12409, 2566), (45241, 20294), (37029, 3922), (354, 61981), (28777, 33302), (28777, 33430), (28777, 36630), (28777, 36374), (28777, 35350), (33122, 29213), (28777, 534), (4277, 36674), (28777, 662), (28777, 3862), (28777, 3606), (28777, 2582), (1396, 4611), (1397, 4610), (41141, 24394), (41149, 8002), (1397, 4738), (8309, 7938), (8309, 7682), (1397, 6658)]
private def lf_8 : List (Nat × Nat) := [(41149, 24386), (4466, 8709), (8313, 4614), (8357, 40786), (41145, 8006), (8313, 4742), (8313, 7942), (8313, 7686), (8313, 6662), (41145, 24390), (41125, 8018), (4450, 57885), (24681, 37398), (24681, 37526), (24681, 40726), (24681, 40470), (24681, 39446), (37218, 25117), (24681, 4630), (8373, 40770), (24681, 4758), (24681, 7958), (24681, 7702), (24681, 6678), (1396, 12811), (16481, 12814), (49329, 16206), (16481, 12942), (16481, 16142), (16481, 15886), (16481, 14862), (366, 49681)]
private def lf_9 : List (Nat × Nat) := [(16481, 45598), (16481, 45726), (16481, 48926), (16481, 48670), (16481, 47646), (33134, 16913), (16481, 12830), (16561, 48974), (16481, 12958), (16481, 16158), (16481, 15902), (16481, 14878), (1140, 29451), (1140, 13067), (238, 3841), (32950, 32585), (32950, 28489), (236, 16131), (353, 29198), (15458, 17165), (369, 29198), (481, 29198), (236, 769), (12641, 16910), (8545, 21006), (16737, 12814), (33121, 29198), (1377, 29198), (13410, 19213), (35253, 30282), (1393, 29198), (1120, 31503)]
private def lf_10 : List (Nat × Nat) := [(1505, 29198), (236, 1793), (13665, 16910), (9569, 21006), (17761, 12814), (34145, 29198), (4332, 3843), (37044, 20299), (4268, 36691), (4268, 3907), (1389, 642), (1389, 514), (1389, 2562), (37044, 28491), (4268, 53075), (4268, 36675), (3170, 17165), (4332, 769), (3170, 29453), (3170, 25357), (1122, 19213), (4332, 1793), (8428, 7939), (1389, 4610), (41140, 24395), (8364, 40787), (8364, 8003), (1389, 4738), (1389, 6658), (8364, 57171), (8364, 40771), (7266, 17165)]
private def lf_11 : List (Nat × Nat) := [(8428, 769), (4449, 16910), (7266, 25357), (5218, 19213), (8428, 1793), (5473, 16910), (32958, 20289), (232, 16131), (232, 769), (232, 1793), (20652, 36691), (20652, 3907), (37052, 20291), (20652, 36675), (8424, 7939), (24748, 40787), (24748, 8003), (41148, 24387), (24748, 40771), (8424, 769), (8424, 1793), (244, 16139), (246, 3849), (246, 3841), (246, 16137), (246, 12041), (3240, 45911), (248, 3841), (15528, 33623), (11432, 37719), (32952, 20289), (4340, 3849)]
private def lf_12 : List (Nat × Nat) := [(4340, 3841), (4340, 12041), (37052, 20289), (8436, 3849), (8436, 3841), (41148, 20289), (224, 769), (31850, 33685), (16745, 45718), (17516, 33681), (353, 62110), (1140, 897), (29033, 33430), (24937, 37526), (16737, 45726), (1140, 33665), (19817, 45718), (17516, 35729), (2401, 62110), (1140, 2945), (32105, 33430), (28009, 37526), (19809, 45726), (1140, 35713), (244, 32523), (353, 32270), (373, 32266), (32950, 17225), (369, 32270), (481, 32270), (246, 769), (32950, 29513)]
private def lf_13 : List (Nat × Nat) := [(32950, 25417), (32958, 17217), (33121, 32270), (2401, 30222), (246, 20233), (2417, 30222), (2529, 30222), (246, 32521), (246, 28425), (246, 20225), (35169, 30222), (19624, 45911), (32952, 3905), (31912, 33623), (27816, 37719), (248, 20225), (52392, 13143), (248, 16131), (1397, 12802), (17580, 45907), (1397, 12930), (1397, 14850), (248, 32515), (17580, 45891), (248, 769), (12641, 19982), (8545, 24078), (32952, 17217), (16616, 48919), (16745, 45590), (15458, 49945), (16745, 48662)]
private def lf_14 : List (Nat × Nat) := [(16745, 47638), (4340, 3843), (4340, 20235), (21676, 33619), (37052, 3907), (4340, 28427), (4340, 20227), (21676, 33603), (99, 19980), (163, 52828), (99, 32396), (99, 20236), (99, 32268), (99, 28172), (4340, 20233), (37052, 3905), (4340, 28425), (4340, 20225), (64680, 855), (3441, 12806), (4260, 36689), (3441, 12934), (12536, 20231), (37028, 3921), (8436, 20233), (41148, 3905), (8436, 20225), (60584, 4951), (8356, 36689), (8440, 24327), (41124, 3921), (17572, 45915)]
private def lf_15 : List (Nat × Nat) := [(50340, 13147), (32864, 32543), (1461, 62026), (32864, 32671)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 111 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 111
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

private def g_s1 : Graph := extend g_0 6 2

private def g_s2 : Graph := extend g_s1 14 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 3 11 (extend g_s2 3 5) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 3 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 14 (extend g_s3 11 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 19 (extend g_s3 11 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 20 (extend g_s3 11 13) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3425) (b := 29198) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 6 14 _ sub' cert_2
  · exact good_sound (a := 3441) (b := 29198) sub' (by decide)
  · exact good_sound (a := 3425) (b := 29198) sub' (by decide)
  · exact good_sound (a := 3425) (b := 29198) sub' (by decide)
  · exact good_sound (a := 3553) (b := 29198) sub' (by decide)
  · exact good_sound (a := 3425) (b := 29198) sub' (by decide)
  · exact good_sound (a := 108) (b := 3841) sub' (by decide)
  · exact good_sound (a := 3425) (b := 29198) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 19 _ sub' cert_3
  · exact sound deg 2 20 _ sub' cert_4
  · exact good_sound (a := 52657) (b := 12878) sub' (by decide)
  · exact good_sound (a := 36193) (b := 29198) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 21 (extend g_s2 3 15) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 116) (b := 16139) sub' (by decide)
  · exact good_sound (a := 1397) (b := 12810) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 11 _ sub' cert_1
  · exact node_3 deg sub'
  · exact good_sound (a := 1397) (b := 12938) sub' (by decide)
  · exact good_sound (a := 116) (b := 16139) sub' (by decide)
  · exact good_sound (a := 1397) (b := 12810) sub' (by decide)
  · exact good_sound (a := 116) (b := 16139) sub' (by decide)
  · exact good_sound (a := 1397) (b := 14858) sub' (by decide)
  · exact good_sound (a := 1397) (b := 12810) sub' (by decide)
  · exact good_sound (a := 1397) (b := 12810) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 21 _ sub' cert_5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 23 (extend g_s1 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 27 (extend g_s1 14 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 116) (b := 32523) sub' (by decide)
  · exact good_sound (a := 1397) (b := 29194) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 1397) (b := 29194) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 5 23 _ sub' cert_6
  · exact absurd (by decide) hn
  · exact good_sound (a := 1397) (b := 29322) sub' (by decide)
  · exact good_sound (a := 116) (b := 32523) sub' (by decide)
  · exact good_sound (a := 1397) (b := 29194) sub' (by decide)
  · exact good_sound (a := 116) (b := 32523) sub' (by decide)
  · exact good_sound (a := 1397) (b := 31242) sub' (by decide)
  · exact good_sound (a := 1397) (b := 29194) sub' (by decide)
  · exact good_sound (a := 1397) (b := 29194) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 27 _ sub' cert_7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 5 30 (extend g_0 6 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 35 (extend g_0 6 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 5 36 (extend g_0 6 8) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 6 10

private def g_s5 : Graph := extend g_s4 14 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 5 57 (extend g_s5 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 3 68 (extend g_s5 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 5 70 (extend g_s5 3 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 3 81 (extend g_s5 3 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 86 (extend g_s5 3 15) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1140) (b := 13067) sub' (by decide)
  · exact good_sound (a := 1397) (b := 12810) sub' (by decide)
  · exact sound deg 5 57 _ sub' cert_11
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 68 _ sub' cert_12
  · exact sound deg 5 70 _ sub' cert_13
  · exact good_sound (a := 1397) (b := 12938) sub' (by decide)
  · exact good_sound (a := 1140) (b := 13067) sub' (by decide)
  · exact good_sound (a := 1397) (b := 12810) sub' (by decide)
  · exact sound deg 3 81 _ sub' cert_14
  · exact good_sound (a := 1397) (b := 14858) sub' (by decide)
  · exact good_sound (a := 1397) (b := 12810) sub' (by decide)
  · exact good_sound (a := 1397) (b := 12810) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 86 _ sub' cert_15

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 88 (extend g_s4 14 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 6 93 (extend g_s4 14 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 4 107 (extend g_s4 14 15) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1140) (b := 29451) sub' (by decide)
  · exact good_sound (a := 1397) (b := 29194) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 1397) (b := 29194) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 6 88 _ sub' cert_16
  · exact absurd (by decide) hn
  · exact good_sound (a := 1397) (b := 29322) sub' (by decide)
  · exact good_sound (a := 1140) (b := 29451) sub' (by decide)
  · exact good_sound (a := 1397) (b := 29194) sub' (by decide)
  · exact sound deg 6 93 _ sub' cert_17
  · exact good_sound (a := 1397) (b := 31242) sub' (by decide)
  · exact good_sound (a := 1397) (b := 29194) sub' (by decide)
  · exact good_sound (a := 1397) (b := 29194) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 107 _ sub' cert_18

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 110 (extend g_0 6 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 34229) (b := 29258) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 34229) (b := 29258) sub' (by decide)
  · exact sound deg 5 30 _ sub' cert_8
  · exact sound deg 2 35 _ sub' cert_9
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 36 _ sub' cert_10
  · exact good_sound (a := 34229) (b := 29258) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 34229) (b := 31306) sub' (by decide)
  · exact good_sound (a := 34229) (b := 29258) sub' (by decide)
  · exact good_sound (a := 34229) (b := 29258) sub' (by decide)
  · exact good_sound (a := 34229) (b := 29258) sub' (by decide)
  · exact sound deg 2 110 _ sub' cert_19

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30045

theorem PEqualNP.Outside.L_lib_30045 : let N : List (List ℕ) := [[1, 8], [2, 12], [3, 4], [4, 14], [6, 15], [6, 7], [0, 7], [0, 9], [1, 10], [0, 1], [2, 11], [1, 2], [2, 13], [2, 3], [4, 6], [5, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 9 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30045.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
