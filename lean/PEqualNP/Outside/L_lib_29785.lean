import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29785

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[7, 8], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 12 ∧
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
  a.testBit 5 && b.testBit 12 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 105, 15, 106, 0, 0, 107, 108, 109, 110, 111, 48, 0, 52, 112]), (10, [2, 113, 0, 0, 114, 113, 113, 115, 116, 117, 0, 118, 4, 119, 113]), (14, [0, 0, 120, 121, 122, 123, 123, 124, 125, 126, 3, 127, 128, 129, 0]), (1, [130, 0, 0, 131, 132, 133, 133, 134, 135, 136, 0, 137, 130, 138, 133]), (14, [0, 0, 120, 121, 122, 123, 123, 124, 125, 126, 5, 127, 6, 129, 0]), (1, [130, 0, 0, 131, 132, 133, 133, 134, 135, 136, 0, 137, 130, 138, 133]), (1, [139, 0, 0, 7, 132, 133, 133, 134, 135, 136, 0, 137, 11, 138, 133]), (3, [140, 140, 141, 0, 0, 140, 8, 140, 142, 143, 144, 145, 0, 140, 10]), (4, [146, 147, 148, 9, 0, 0, 0, 149, 150, 151, 152, 153, 154, 155, 156]), (11, [157, 157, 157, 0, 0, 157, 157, 157, 158, 159, 160, 0, 161, 162, 163]), (6, [0, 164, 165, 166, 167, 168, 0, 169, 170, 171, 172, 173, 174, 175, 0]), (3, [141, 141, 141, 0, 0, 141, 12, 141, 142, 143, 144, 145, 0, 141, 14]), (4, [176, 147, 177, 13, 0, 0, 0, 178, 179, 180, 181, 182, 183, 184, 185]), (11, [157, 157, 157, 0, 0, 157, 157, 157, 158, 159, 160, 0, 186, 162, 163]), (6, [0, 164, 165, 166, 167, 168, 0, 169, 170, 171, 187, 173, 174, 175, 0]), (10, [188, 188, 0, 0, 189, 188, 188, 188, 190, 191, 0, 192, 16, 193, 194]), (1, [195, 0, 0, 17, 196, 195, 195, 195, 197, 198, 0, 199, 36, 200, 201]), (9, [202, 0, 0, 18, 203, 202, 202, 202, 204, 0, 19, 205, 20, 206, 207]), (11, [208, 209, 210, 0, 0, 211, 212, 213, 214, 215, 216, 0, 210, 217, 218]), (11, [219, 220, 210, 0, 0, 211, 221, 222, 223, 224, 216, 0, 210, 225, 226]), (11, [208, 21, 210, 0, 0, 211, 29, 213, 214, 215, 216, 0, 210, 217, 33]), (14, [0, 0, 22, 227, 228, 229, 229, 230, 231, 232, 233, 234, 235, 236, 0]), (2, [237, 23, 0, 0, 26, 238, 239, 240, 241, 242, 243, 0, 244, 245, 246]), (3, [247, 247, 248, 0, 0, 247, 24, 247, 249, 250, 251, 252, 0, 247, 25]), (4, [253, 147, 148, 254, 0, 0, 0, 255, 256, 257, 258, 259, 260, 261, 262]), (6, [0, 164, 263, 264, 167, 168, 0, 265, 266, 267, 268, 173, 269, 175, 0]), (3, [247, 247, 248, 0, 0, 247, 27, 247, 249, 250, 251, 270, 0, 247, 28]), (4, [146, 147, 148, 157, 0, 0, 0, 149, 150, 151, 152, 148, 148, 155, 262]), (6, [0, 164, 263, 264, 167, 168, 0, 271, 272, 273, 268, 173, 274, 175, 0]), (14, [0, 0, 275, 30, 276, 277, 277, 278, 279, 280, 281, 282, 275, 283, 0]), (4, [284, 285, 31, 157, 0, 0, 0, 286, 287, 288, 289, 32, 290, 291, 292]), (3, [148, 148, 248, 0, 0, 148, 148, 148, 293, 294, 177, 252, 0, 295, 296])]
private def br_1 : List (Nat × List Nat) := [(3, [148, 148, 182, 0, 0, 148, 148, 148, 297, 298, 299, 252, 0, 300, 301]), (6, [0, 302, 34, 303, 167, 168, 0, 304, 305, 306, 307, 308, 309, 175, 0]), (3, [310, 310, 248, 0, 0, 310, 35, 310, 311, 312, 313, 252, 0, 310, 263]), (4, [314, 147, 148, 163, 0, 0, 0, 149, 150, 151, 152, 148, 148, 315, 316]), (3, [248, 37, 248, 0, 0, 248, 43, 248, 317, 318, 319, 252, 0, 248, 45]), (14, [0, 0, 251, 38, 228, 229, 229, 320, 321, 322, 323, 324, 141, 236, 0]), (6, [0, 39, 313, 41, 325, 326, 0, 327, 328, 329, 330, 331, 332, 333, 0]), (11, [334, 227, 335, 0, 0, 336, 40, 337, 338, 339, 340, 0, 335, 341, 342]), (4, [343, 285, 177, 157, 0, 0, 0, 178, 179, 180, 181, 182, 183, 344, 292]), (11, [345, 264, 335, 0, 0, 336, 42, 337, 338, 339, 346, 0, 335, 347, 303]), (4, [343, 285, 177, 157, 0, 0, 0, 178, 179, 180, 181, 182, 183, 344, 292]), (4, [176, 147, 177, 44, 0, 0, 0, 178, 179, 180, 181, 182, 183, 184, 316]), (11, [157, 157, 157, 0, 0, 157, 157, 157, 158, 159, 160, 0, 335, 162, 163]), (6, [0, 164, 348, 46, 167, 168, 0, 349, 350, 351, 352, 173, 174, 175, 0]), (11, [345, 264, 353, 0, 0, 354, 47, 355, 356, 357, 346, 0, 353, 347, 303]), (4, [176, 358, 359, 157, 0, 0, 0, 360, 361, 362, 289, 301, 290, 184, 358]), (2, [363, 364, 0, 0, 365, 363, 363, 363, 366, 367, 368, 0, 49, 369, 370]), (10, [371, 371, 0, 0, 372, 371, 371, 371, 373, 374, 0, 50, 51, 375, 376]), (11, [377, 378, 353, 0, 0, 211, 379, 355, 356, 357, 380, 0, 381, 382, 383]), (11, [377, 378, 353, 0, 0, 211, 379, 355, 356, 357, 380, 0, 381, 382, 383]), (10, [53, 384, 0, 0, 385, 384, 384, 386, 387, 388, 0, 389, 57, 89, 384]), (13, [0, 390, 391, 392, 54, 393, 0, 394, 395, 396, 397, 398, 399, 0, 400]), (14, [0, 0, 401, 402, 403, 404, 404, 405, 406, 407, 55, 408, 128, 56, 0]), (1, [409, 0, 0, 410, 411, 412, 412, 413, 414, 415, 0, 416, 409, 409, 412]), (4, [417, 417, 418, 419, 0, 0, 0, 420, 421, 422, 417, 423, 424, 424, 425]), (13, [0, 426, 58, 427, 59, 393, 0, 428, 429, 430, 431, 88, 432, 0, 433]), (9, [434, 0, 0, 435, 436, 434, 434, 434, 437, 0, 438, 439, 440, 440, 441]), (1, [60, 0, 0, 62, 411, 412, 412, 413, 414, 415, 0, 416, 73, 84, 412]), (14, [0, 0, 401, 402, 403, 404, 404, 405, 406, 407, 409, 408, 139, 61, 0]), (4, [417, 417, 442, 443, 0, 0, 0, 444, 445, 446, 447, 448, 449, 449, 450]), (14, [0, 0, 401, 402, 403, 404, 404, 405, 406, 407, 410, 408, 63, 69, 0]), (3, [140, 140, 141, 0, 0, 140, 64, 140, 142, 143, 144, 145, 0, 140, 66])]
private def br_2 : List (Nat × List Nat) := [(4, [155, 451, 452, 65, 0, 0, 0, 453, 454, 455, 456, 457, 458, 458, 459]), (11, [460, 460, 460, 0, 0, 460, 460, 460, 461, 462, 463, 0, 464, 162, 465]), (5, [466, 467, 468, 469, 470, 0, 0, 471, 472, 473, 474, 475, 67, 0, 476]), (6, [0, 164, 477, 478, 479, 480, 0, 481, 482, 483, 484, 485, 174, 68, 0]), (4, [486, 486, 486, 486, 0, 0, 0, 486, 486, 486, 486, 486, 487, 488, 486]), (4, [417, 489, 490, 491, 0, 0, 0, 492, 493, 494, 495, 496, 497, 70, 71]), (3, [458, 458, 498, 0, 0, 458, 458, 458, 499, 500, 501, 502, 0, 248, 488]), (3, [459, 459, 503, 0, 0, 459, 459, 459, 504, 505, 506, 507, 0, 508, 72]), (6, [0, 164, 477, 478, 479, 509, 0, 481, 482, 483, 484, 485, 174, 486, 0]), (14, [0, 0, 401, 402, 403, 404, 404, 405, 406, 407, 409, 408, 74, 80, 0]), (3, [141, 141, 141, 0, 0, 141, 75, 141, 142, 143, 144, 145, 0, 141, 77]), (4, [184, 451, 510, 76, 0, 0, 0, 511, 512, 513, 514, 515, 498, 498, 503]), (11, [460, 460, 460, 0, 0, 460, 460, 460, 461, 462, 463, 0, 516, 162, 465]), (5, [466, 467, 468, 469, 470, 0, 0, 471, 472, 473, 517, 475, 78, 0, 518]), (6, [0, 164, 477, 478, 479, 480, 0, 481, 482, 483, 519, 485, 174, 79, 0]), (4, [486, 486, 486, 486, 0, 0, 0, 486, 486, 486, 486, 486, 487, 488, 486]), (4, [417, 489, 490, 491, 0, 0, 0, 492, 493, 494, 495, 496, 497, 81, 82]), (3, [498, 498, 498, 0, 0, 498, 498, 498, 499, 500, 501, 502, 0, 248, 488]), (3, [503, 503, 503, 0, 0, 503, 503, 503, 504, 505, 506, 507, 0, 508, 83]), (6, [0, 164, 477, 478, 479, 509, 0, 481, 482, 483, 519, 485, 174, 486, 0]), (14, [0, 0, 401, 402, 403, 404, 404, 405, 406, 407, 409, 408, 139, 85, 0]), (4, [417, 489, 520, 521, 0, 0, 0, 522, 523, 524, 525, 526, 527, 86, 87]), (3, [498, 498, 498, 0, 0, 498, 498, 498, 499, 500, 501, 502, 0, 248, 488]), (6, [0, 528, 477, 478, 529, 509, 0, 530, 531, 532, 519, 533, 534, 486, 0]), (2, [535, 536, 0, 0, 537, 535, 535, 535, 538, 539, 540, 0, 541, 541, 542]), (14, [0, 0, 401, 402, 403, 404, 404, 405, 406, 407, 90, 408, 128, 91, 0]), (1, [409, 0, 0, 410, 411, 412, 412, 413, 414, 415, 0, 416, 409, 409, 412]), (4, [417, 489, 543, 544, 0, 0, 0, 545, 546, 547, 495, 548, 549, 92, 104]), (5, [466, 467, 468, 469, 470, 0, 0, 471, 472, 473, 474, 475, 93, 0, 103]), (6, [0, 94, 477, 478, 529, 550, 0, 481, 482, 483, 98, 533, 551, 99, 0]), (9, [552, 0, 0, 553, 95, 554, 96, 552, 552, 0, 555, 97, 552, 552, 556]), (11, [557, 558, 558, 0, 0, 558, 558, 559, 560, 557, 561, 0, 557, 557, 291])]
private def br_3 : List (Nat × List Nat) := [(13, [0, 562, 563, 564, 565, 393, 0, 566, 567, 430, 568, 569, 565, 0, 570]), (2, [571, 572, 0, 0, 573, 572, 572, 574, 575, 571, 576, 0, 571, 571, 577]), (1, [519, 0, 0, 578, 411, 579, 579, 519, 519, 519, 0, 416, 519, 519, 580]), (13, [0, 426, 100, 427, 101, 393, 0, 428, 429, 430, 431, 102, 432, 0, 581]), (9, [563, 0, 0, 435, 436, 563, 563, 563, 582, 0, 438, 439, 440, 440, 583]), (11, [584, 584, 584, 0, 0, 584, 584, 584, 585, 586, 587, 0, 382, 382, 588]), (2, [589, 590, 0, 0, 537, 589, 589, 589, 591, 592, 593, 0, 541, 541, 594]), (6, [0, 595, 477, 478, 529, 550, 0, 481, 482, 483, 596, 533, 551, 597, 0]), (6, [0, 598, 477, 478, 529, 509, 0, 599, 600, 601, 602, 533, 551, 486, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(2293, 5130), (2295, 4104), (10421, 21578), (2421, 5770), (2293, 5898), (2293, 5642), (2295, 5128), (2293, 21514), (17506, 7053), (17522, 7053), (17634, 6925), (17762, 6797), (18018, 6541), (19570, 5005), (25698, 7053), (16508, 6019), (16504, 6019), (16496, 8079), (16480, 8079), (16636, 5891), (16764, 5763), (17020, 5507), (18544, 6031), (9379, 20560), (24672, 8079), (17532, 4995), (19572, 5003), (16498, 7053), (16482, 7053), (16610, 6925), (16738, 6797), (16994, 6541)]
private def lf_1 : List (Nat × Nat) := [(18546, 5005), (24674, 7053), (8355, 20560), (8363, 20560), (8367, 20560), (8623, 20560), (8879, 20560), (9391, 20560), (10415, 20560), (16490, 7061), (237, 5138), (235, 6164), (363, 6804), (235, 6932), (235, 6676), (235, 7188), (235, 6160), (235, 4112), (16490, 15253), (235, 20496), (2279, 4120), (2535, 4120), (2791, 4120), (3303, 4120), (16490, 7045), (10471, 4120), (18663, 4120), (24749, 5202), (124, 6019), (120, 6019), (112, 24463), (96, 24463)]
private def lf_2 : List (Nat × Nat) := [(252, 5891), (380, 5763), (636, 5507), (3188, 21387), (2160, 22415), (24751, 4176), (8288, 24463), (17514, 7061), (1259, 6164), (1387, 6804), (1259, 6932), (1259, 6676), (239, 5136), (239, 6160), (239, 4112), (17514, 15253), (239, 20496), (17514, 7045), (1148, 4995), (1251, 6156), (1267, 6156), (1507, 6156), (1763, 6156), (3315, 4108), (9443, 6156), (17635, 6156), (227, 6156), (243, 6156), (483, 6156), (739, 6156), (2291, 4108), (8419, 6156)]
private def lf_3 : List (Nat × Nat) := [(16611, 6156), (737, 6156), (1009, 6156), (993, 6156), (3057, 4108), (9185, 6156), (17377, 6156), (16506, 7045), (1017, 7174), (251, 6148), (10405, 21594), (9145, 23622), (379, 6788), (251, 6916), (251, 6660), (251, 7172), (16506, 15237), (1017, 23558), (16506, 8069), (2041, 6150), (10169, 22598), (379, 7812), (251, 7940), (251, 7684), (16506, 16261), (2041, 22534), (16504, 7174), (16496, 7182), (16480, 7182), (10535, 21200), (10407, 21328), (10407, 21072)]
private def lf_4 : List (Nat × Nat) := [(17528, 6150), (18544, 4108), (10407, 20560), (24672, 7182), (16506, 4997), (8357, 21594), (8379, 20548), (379, 4740), (251, 4868), (251, 4612), (251, 5124), (251, 4100), (16506, 13189), (251, 20484), (8363, 22612), (8365, 21586), (8619, 22612), (8875, 22612), (9387, 22612), (10413, 21586), (16486, 5009), (231, 4120), (359, 4752), (231, 4880), (231, 4624), (231, 5144), (231, 6168), (231, 4112), (16486, 13201), (235, 22548), (24747, 6228), (120, 7174)]
private def lf_5 : List (Nat × Nat) := [(8487, 4816), (8359, 4944), (8359, 4688), (1144, 6150), (8359, 4176), (10411, 20564), (10535, 4816), (10407, 4944), (10407, 4688), (10407, 4176), (8379, 22596), (16496, 6156), (16480, 6156), (8507, 23236), (8379, 23364), (8379, 23108), (8379, 23620), (18528, 4108), (24672, 6156), (18534, 5009), (2277, 5146), (2407, 4752), (2279, 4880), (2279, 4624), (2279, 5144), (2279, 4112), (18534, 13201), (2279, 20504), (491, 6164), (747, 6164), (8427, 6164), (16619, 6164)]
private def lf_6 : List (Nat × Nat) := [(495, 6160), (751, 6160), (1263, 6160), (8431, 6160), (16623, 6160), (122, 23429), (120, 24455), (250, 23301), (378, 23173), (634, 22917), (1144, 23431), (2160, 4108), (26791, 4176), (8363, 6228), (8619, 6228), (8875, 6228), (9387, 6228), (108, 6035), (108, 14227), (237, 21522), (8621, 21586), (8877, 21586), (9389, 20562), (9515, 23252), (9387, 23380), (9387, 23124), (8367, 21584), (18544, 5134), (112, 7182), (96, 7182), (9515, 6868), (9387, 6996)]
private def lf_7 : List (Nat × Nat) := [(9387, 6740), (8367, 5200), (2160, 5134), (8367, 4176), (8288, 7182), (1130, 7045), (1259, 6148), (10407, 20568), (1387, 6788), (1259, 6916), (1259, 6660), (16504, 7172), (1130, 15237), (1130, 23429), (1130, 7061), (1130, 15253), (120, 8071), (120, 7172), (120, 16263), (25771, 6228), (25899, 6868), (25771, 6996), (25771, 6740), (24751, 5200), (1275, 6148), (10407, 4184), (1403, 6788), (1275, 6916), (1275, 6660), (2277, 21530), (17643, 6164), (17771, 6804)]
private def lf_8 : List (Nat × Nat) := [(17643, 6932), (17643, 6676), (229, 6152), (231, 6152), (247, 6152), (487, 6152), (743, 6152), (1255, 6152), (8423, 6152), (16615, 6152), (1251, 6152), (1267, 6152), (1507, 6152), (1763, 6152), (9443, 6152), (17635, 6152), (17530, 7045), (253, 7170), (8381, 23618), (255, 7168), (255, 6144), (17530, 15237), (253, 23554), (17506, 15245), (17522, 15245), (17634, 15117), (17762, 14989), (18018, 14733), (19570, 13197), (2293, 13322), (1251, 14348), (1251, 12296)]
private def lf_9 : List (Nat × Nat) := [(8224, 24543), (1379, 14988), (1251, 15116), (1251, 14860), (2295, 13320), (1251, 14344), (1251, 12288), (2293, 29706), (16508, 14211), (16504, 14211), (16496, 16271), (16480, 16271), (16636, 14083), (16764, 13955), (17020, 13699), (18544, 14223), (17532, 13187), (19572, 13195), (16498, 15245), (16482, 15245), (16610, 15117), (16738, 14989), (16994, 14733), (18546, 13197), (24672, 8095), (1251, 14364), (1251, 12312), (1379, 15004), (1251, 15132), (1251, 14876), (1251, 14360), (1251, 12304)]
private def lf_10 : List (Nat × Nat) := [(1251, 28688), (253, 13314), (2295, 12296), (381, 13954), (253, 14082), (253, 13826), (255, 13312), (255, 12288), (253, 29698), (737, 14348), (18550, 13193), (1009, 14348), (993, 14348), (16510, 14209), (3057, 12300), (16510, 13185), (17377, 14348), (227, 14364), (227, 12312), (355, 15004), (227, 15132), (227, 14876), (227, 15388), (227, 14360), (227, 12304), (227, 28688), (237, 13330), (235, 14356), (363, 14996), (235, 15124), (235, 14868), (235, 15380)]
private def lf_11 : List (Nat × Nat) := [(235, 14352), (235, 12304), (235, 28688), (2279, 12312), (2535, 12312), (2791, 12312), (3303, 12312), (16490, 15237), (18663, 12312), (191, 28736), (62, 28736), (60, 30659), (56, 30659), (48, 32719), (190, 28736), (318, 28736), (574, 28736), (1084, 28736), (2096, 30671), (16426, 15317), (124, 14211), (120, 14211), (112, 32655), (96, 32655), (252, 14083), (380, 13955), (636, 13699), (3188, 29579), (2160, 30607), (8288, 24479), (8288, 4112), (16623, 12304)]
private def lf_12 : List (Nat × Nat) := [(24672, 7198), (24672, 6172), (24672, 4120), (24672, 8094), (24672, 7966), (24672, 7710), (24672, 7196), (24672, 6168), (24672, 4112), (239, 12304), (495, 12304), (751, 12304), (1263, 12304), (2287, 12304), (239, 28688), (495, 28688), (751, 28688), (1263, 28688), (2287, 28688), (8429, 21522), (96, 32671), (1259, 14356), (1387, 14996), (1259, 15124), (1259, 14868), (239, 13328), (239, 14352), (17514, 15237), (1084, 29635), (17450, 15317), (1148, 13187), (8419, 6172)]
private def lf_13 : List (Nat × Nat) := [(8419, 4120), (8547, 6812), (8419, 6940), (8419, 6684), (8419, 7196), (8419, 6168), (8419, 4112), (8290, 23453), (112, 16271), (8418, 23325), (8546, 23197), (8802, 22941), (2160, 14223), (8355, 4176), (229, 14344), (231, 14344), (247, 14344), (487, 14344), (743, 14344), (1255, 14344), (17530, 13189), (16615, 14344), (9443, 6172), (9443, 4120), (9571, 6812), (9443, 6940), (9443, 6684), (9443, 6168), (9443, 4112), (96, 16287), (9379, 4176), (126, 13185)]
private def lf_14 : List (Nat × Nat) := [(2166, 13193), (8865, 23646), (126, 14209), (126, 29569), (1146, 15237), (2150, 13201), (2278, 13073), (2406, 12945), (3174, 13201), (737, 15390), (737, 14364), (737, 12312), (737, 12304), (865, 15518), (737, 15646), (737, 15388), (737, 14360), (737, 31774), (1146, 13189), (102, 15257), (118, 15241), (230, 15129), (358, 15001), (1126, 15257), (16486, 15257), (3188, 13195), (16482, 15261), (1148, 29571), (255, 28672), (993, 14364), (17377, 14364), (2279, 12304)]
private def lf_15 : List (Nat × Nat) := [(2535, 12304), (2791, 12304), (3303, 12304), (18663, 12304), (229, 14360), (231, 14360), (487, 14360), (743, 14360), (1255, 14360), (16615, 14360), (16573, 13378), (16575, 13376), (16575, 12352), (9314, 23453), (9442, 23325), (9570, 23197), (9826, 22941), (9312, 23455)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13, lf_14, lf_15]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 105 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 105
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

private def g_s1 : Graph := extend g_0 12 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 2 (extend g_s1 10 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 4 (extend g_s1 10 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 2 _ sub' cert_0
  · exact good_sound (a := 17506) (b := 7053) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17522) (b := 7053) sub' (by decide)
  · exact good_sound (a := 17506) (b := 7053) sub' (by decide)
  · exact good_sound (a := 17506) (b := 7053) sub' (by decide)
  · exact good_sound (a := 17634) (b := 6925) sub' (by decide)
  · exact good_sound (a := 17762) (b := 6797) sub' (by decide)
  · exact good_sound (a := 18018) (b := 6541) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 19570) (b := 5005) sub' (by decide)
  · exact sound deg 6 4 _ sub' cert_1
  · exact good_sound (a := 25698) (b := 7053) sub' (by decide)
  · exact good_sound (a := 17506) (b := 7053) sub' (by decide)

private def g_s2 : Graph := extend g_0 12 2

private def g_s3 : Graph := extend g_s2 10 12

private def g_s4 : Graph := extend g_s3 1 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 18 (extend g_s4 9 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 19 (extend g_s4 9 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 20 (extend g_s4 9 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 737) (b := 6156) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact sound deg 2 18 _ sub' cert_2
  · exact good_sound (a := 1009) (b := 6156) sub' (by decide)
  · exact good_sound (a := 737) (b := 6156) sub' (by decide)
  · exact good_sound (a := 737) (b := 6156) sub' (by decide)
  · exact good_sound (a := 737) (b := 6156) sub' (by decide)
  · exact good_sound (a := 993) (b := 6156) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 19 _ sub' cert_3
  · exact good_sound (a := 3057) (b := 4108) sub' (by decide)
  · exact sound deg 6 20 _ sub' cert_4
  · exact good_sound (a := 9185) (b := 6156) sub' (by decide)
  · exact good_sound (a := 17377) (b := 6156) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 36 (extend g_s3 1 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 227) (b := 6156) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 243) (b := 6156) sub' (by decide)
  · exact good_sound (a := 227) (b := 6156) sub' (by decide)
  · exact good_sound (a := 227) (b := 6156) sub' (by decide)
  · exact good_sound (a := 227) (b := 6156) sub' (by decide)
  · exact good_sound (a := 483) (b := 6156) sub' (by decide)
  · exact good_sound (a := 739) (b := 6156) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 2291) (b := 4108) sub' (by decide)
  · exact sound deg 6 36 _ sub' cert_5
  · exact good_sound (a := 8419) (b := 6156) sub' (by decide)
  · exact good_sound (a := 16611) (b := 6156) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1251) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1251) (b := 6156) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1267) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1251) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1251) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1251) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1507) (b := 6156) sub' (by decide)
  · exact good_sound (a := 1763) (b := 6156) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3315) (b := 4108) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 9443) (b := 6156) sub' (by decide)
  · exact good_sound (a := 17635) (b := 6156) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 4 48 (extend g_0 12 11) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 12 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 4 53 (extend g_s5 10 0) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 58 (extend g_s6 13 2) = true := by
  decide +kernel

private def g_s7 : Graph := extend g_s6 13 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 60 (extend g_s7 1 0) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 62 (extend g_s7 1 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 73 (extend g_s7 1 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 84 (extend g_s7 1 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 3 60 _ sub' cert_9
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 6 62 _ sub' cert_10
  · exact good_sound (a := 16498) (b := 15245) sub' (by decide)
  · exact good_sound (a := 16482) (b := 15245) sub' (by decide)
  · exact good_sound (a := 16482) (b := 15245) sub' (by decide)
  · exact good_sound (a := 16610) (b := 15117) sub' (by decide)
  · exact good_sound (a := 16738) (b := 14989) sub' (by decide)
  · exact good_sound (a := 16994) (b := 14733) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 18546) (b := 13197) sub' (by decide)
  · exact sound deg 6 73 _ sub' cert_11
  · exact sound deg 4 84 _ sub' cert_12
  · exact good_sound (a := 16482) (b := 15245) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 88 (extend g_s6 13 11) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 253) (b := 13314) sub' (by decide)
  · exact sound deg 2 58 _ sub' cert_8
  · exact good_sound (a := 2295) (b := 12296) sub' (by decide)
  · exact node_7 deg sub'
  · exact good_sound (a := 8224) (b := 24543) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 381) (b := 13954) sub' (by decide)
  · exact good_sound (a := 253) (b := 14082) sub' (by decide)
  · exact good_sound (a := 253) (b := 13826) sub' (by decide)
  · exact good_sound (a := 255) (b := 13312) sub' (by decide)
  · exact sound deg 2 88 _ sub' cert_13
  · exact good_sound (a := 255) (b := 12288) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 253) (b := 29698) sub' (by decide)

private def g_s8 : Graph := extend g_s5 10 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 90 (extend g_s8 14 10) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 6 91 (extend g_s8 14 13) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16508) (b := 14211) sub' (by decide)
  · exact good_sound (a := 16504) (b := 14211) sub' (by decide)
  · exact good_sound (a := 16496) (b := 16271) sub' (by decide)
  · exact good_sound (a := 16480) (b := 16271) sub' (by decide)
  · exact good_sound (a := 16480) (b := 16271) sub' (by decide)
  · exact good_sound (a := 16636) (b := 14083) sub' (by decide)
  · exact good_sound (a := 16764) (b := 13955) sub' (by decide)
  · exact good_sound (a := 17020) (b := 13699) sub' (by decide)
  · exact sound deg 2 90 _ sub' cert_14
  · exact good_sound (a := 18544) (b := 14223) sub' (by decide)
  · exact good_sound (a := 9379) (b := 20560) sub' (by decide)
  · exact sound deg 6 91 _ sub' cert_15
  · exact absurd rfl hne

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 4 53 _ sub' cert_7
  · exact good_sound (a := 17506) (b := 15245) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 17522) (b := 15245) sub' (by decide)
  · exact good_sound (a := 17506) (b := 15245) sub' (by decide)
  · exact good_sound (a := 17506) (b := 15245) sub' (by decide)
  · exact good_sound (a := 17634) (b := 15117) sub' (by decide)
  · exact good_sound (a := 17762) (b := 14989) sub' (by decide)
  · exact good_sound (a := 18018) (b := 14733) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 19570) (b := 13197) sub' (by decide)
  · exact node_6 deg sub'
  · exact node_8 deg sub'
  · exact good_sound (a := 17506) (b := 15245) sub' (by decide)

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 2293) (b := 5130) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 2295) (b := 4104) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 10421) (b := 21578) sub' (by decide)
  · exact good_sound (a := 2421) (b := 5770) sub' (by decide)
  · exact good_sound (a := 2293) (b := 5898) sub' (by decide)
  · exact good_sound (a := 2293) (b := 5642) sub' (by decide)
  · exact good_sound (a := 2295) (b := 5128) sub' (by decide)
  · exact sound deg 4 48 _ sub' cert_6
  · exact absurd rfl hne
  · exact node_5 deg sub'
  · exact good_sound (a := 2293) (b := 21514) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29785

theorem PEqualNP.Outside.L_lib_29785 : let N : List (List ℕ) := [[7, 8], [2, 10], [3, 11], [4, 12], [5, 6], [6, 13], [0, 14], [1, 2, 8, 9], [1, 2, 9], [1, 2], [2, 3], [3, 4], [4, 5], [0, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29785.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
