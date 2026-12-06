import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29784

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[5, 13], [2, 3], [8, 9], [4, 11], [0, 12], [6, 7], [7, 14], [1, 2], [3, 4, 9, 10], [3, 4, 10], [3, 4], [0, 4], [0, 5], [5, 6], [2, 7]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 1 ∧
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
  a.testBit 0 && b.testBit 1 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 1 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(10, [104, 1, 104, 0, 0, 3, 104, 32, 104, 105, 0, 106, 36, 104, 104]), (7, [107, 0, 0, 108, 109, 107, 110, 0, 111, 112, 2, 113, 114, 115, 116]), (11, [0, 117, 118, 117, 0, 119, 120, 121, 122, 123, 124, 0, 125, 126, 127]), (14, [128, 4, 0, 129, 130, 17, 128, 0, 131, 132, 133, 134, 135, 128, 0]), (11, [0, 117, 5, 117, 0, 136, 137, 138, 122, 123, 124, 0, 139, 140, 141]), (1, [6, 0, 0, 0, 142, 143, 144, 145, 146, 147, 148, 16, 149, 150, 151]), (3, [7, 152, 14, 0, 0, 153, 154, 155, 156, 157, 158, 0, 159, 160, 161]), (6, [162, 8, 11, 163, 164, 162, 0, 0, 165, 166, 167, 168, 169, 170, 0]), (7, [171, 0, 0, 9, 172, 171, 173, 0, 174, 175, 176, 10, 177, 178, 179]), (12, [0, 180, 180, 181, 180, 0, 182, 183, 180, 180, 180, 184, 0, 185, 186]), (12, [0, 187, 187, 187, 187, 0, 188, 183, 187, 187, 187, 181, 0, 189, 190]), (7, [171, 0, 0, 12, 172, 171, 173, 0, 174, 175, 176, 13, 177, 178, 179]), (12, [0, 191, 180, 191, 191, 0, 182, 192, 193, 194, 180, 191, 0, 185, 195]), (12, [0, 191, 187, 191, 191, 0, 188, 192, 193, 194, 187, 191, 0, 189, 195]), (7, [171, 0, 0, 15, 172, 171, 173, 0, 174, 175, 176, 196, 177, 178, 179]), (12, [0, 181, 197, 181, 181, 0, 198, 183, 199, 200, 197, 181, 0, 201, 202]), (3, [203, 152, 203, 0, 0, 153, 154, 155, 156, 157, 158, 0, 159, 160, 161]), (6, [204, 18, 20, 205, 206, 26, 0, 0, 207, 208, 209, 168, 210, 204, 0]), (11, [0, 211, 211, 211, 0, 136, 212, 213, 211, 211, 211, 0, 139, 214, 19]), (5, [215, 216, 217, 216, 218, 0, 0, 0, 219, 220, 221, 216, 222, 223, 216]), (11, [0, 211, 211, 211, 0, 224, 21, 213, 211, 211, 211, 0, 225, 25, 226]), (13, [227, 22, 228, 229, 230, 0, 0, 231, 232, 233, 234, 235, 236, 0, 237]), (12, [0, 238, 238, 238, 238, 0, 23, 239, 238, 238, 238, 238, 0, 240, 195]), (5, [241, 24, 242, 243, 244, 0, 0, 0, 245, 246, 247, 248, 249, 250, 251]), (7, [252, 0, 0, 253, 254, 252, 255, 0, 256, 257, 258, 188, 259, 260, 261]), (13, [227, 262, 262, 262, 263, 0, 0, 264, 262, 262, 262, 262, 265, 0, 266]), (11, [0, 162, 162, 162, 0, 136, 27, 267, 162, 162, 162, 0, 139, 31, 268]), (13, [227, 28, 228, 229, 230, 0, 0, 231, 232, 233, 234, 235, 236, 0, 269]), (12, [0, 270, 270, 270, 270, 0, 29, 271, 270, 270, 270, 270, 0, 272, 273]), (5, [241, 30, 242, 243, 244, 0, 0, 0, 245, 246, 247, 248, 249, 250, 251]), (7, [252, 0, 0, 253, 254, 252, 255, 0, 256, 257, 258, 188, 259, 260, 274]), (13, [227, 275, 275, 275, 263, 0, 0, 276, 275, 275, 275, 275, 265, 0, 277])]
private def br_1 : List (Nat × List Nat) := [(14, [278, 33, 0, 279, 280, 278, 278, 0, 281, 282, 133, 283, 284, 285, 0]), (11, [0, 117, 34, 117, 0, 136, 137, 138, 122, 123, 124, 0, 139, 140, 141]), (5, [286, 287, 35, 288, 289, 0, 0, 0, 290, 291, 292, 293, 294, 295, 296]), (7, [171, 0, 0, 297, 172, 171, 173, 0, 174, 175, 176, 298, 177, 178, 179]), (14, [128, 37, 0, 299, 300, 46, 128, 0, 301, 302, 133, 134, 75, 128, 0]), (11, [0, 117, 38, 117, 0, 136, 137, 138, 122, 123, 124, 0, 139, 140, 141]), (1, [39, 0, 0, 0, 142, 143, 144, 145, 303, 304, 305, 45, 149, 150, 151]), (3, [40, 152, 43, 0, 0, 153, 154, 155, 156, 157, 158, 0, 159, 160, 161]), (4, [0, 306, 41, 306, 0, 307, 308, 309, 310, 311, 42, 306, 0, 312, 313]), (7, [314, 0, 0, 315, 172, 314, 316, 0, 317, 318, 319, 320, 321, 322, 323]), (7, [314, 0, 0, 315, 172, 314, 316, 0, 317, 318, 118, 320, 321, 322, 323]), (7, [171, 0, 0, 44, 172, 171, 173, 0, 174, 175, 118, 196, 177, 178, 179]), (4, [0, 306, 324, 306, 0, 307, 308, 309, 310, 311, 324, 306, 0, 312, 313]), (3, [203, 152, 203, 0, 0, 153, 154, 155, 156, 157, 158, 0, 159, 160, 161]), (4, [0, 325, 325, 325, 0, 307, 47, 326, 325, 325, 325, 325, 0, 55, 74]), (13, [227, 48, 327, 328, 329, 0, 0, 330, 331, 332, 333, 235, 334, 0, 335]), (0, [0, 49, 336, 337, 338, 0, 52, 339, 340, 341, 342, 343, 344, 0, 345]), (5, [346, 50, 347, 348, 51, 0, 0, 0, 349, 350, 351, 352, 353, 354, 355]), (7, [356, 0, 0, 357, 358, 356, 255, 0, 359, 360, 361, 362, 363, 364, 274]), (11, [0, 365, 365, 365, 0, 136, 244, 289, 365, 365, 365, 0, 139, 366, 218]), (5, [346, 53, 347, 348, 54, 0, 0, 0, 349, 350, 351, 352, 353, 354, 355]), (7, [356, 0, 0, 357, 367, 356, 368, 0, 359, 360, 361, 362, 363, 364, 369]), (11, [0, 365, 365, 365, 0, 370, 244, 289, 365, 365, 365, 0, 371, 366, 218]), (13, [227, 372, 372, 372, 372, 0, 0, 373, 372, 372, 372, 372, 56, 0, 73]), (11, [0, 211, 211, 211, 0, 236, 236, 213, 211, 211, 211, 0, 139, 57, 236]), (0, [0, 58, 374, 337, 375, 0, 376, 377, 378, 379, 380, 381, 382, 0, 383]), (3, [59, 384, 384, 0, 0, 385, 385, 386, 384, 384, 384, 0, 159, 66, 385]), (1, [60, 0, 0, 0, 387, 388, 388, 389, 390, 391, 392, 203, 393, 63, 388]), (5, [394, 61, 395, 396, 366, 0, 0, 0, 397, 398, 399, 400, 401, 62, 402]), (7, [403, 0, 0, 404, 405, 403, 255, 0, 406, 407, 408, 409, 410, 255, 274]), (12, [0, 411, 411, 411, 411, 0, 250, 412, 411, 411, 411, 411, 0, 240, 413]), (5, [394, 64, 414, 396, 366, 0, 0, 0, 397, 398, 399, 400, 401, 65, 402])]
private def br_2 : List (Nat × List Nat) := [(7, [403, 0, 0, 404, 405, 403, 255, 0, 406, 407, 408, 409, 410, 255, 274]), (12, [0, 411, 411, 411, 411, 0, 250, 412, 411, 411, 411, 411, 0, 240, 413]), (1, [67, 0, 0, 0, 387, 388, 388, 389, 390, 391, 392, 203, 393, 70, 388]), (5, [394, 68, 395, 415, 366, 0, 0, 0, 416, 417, 418, 400, 401, 69, 402]), (7, [403, 0, 0, 419, 405, 403, 255, 0, 420, 421, 126, 409, 410, 255, 274]), (12, [0, 411, 411, 411, 411, 0, 250, 412, 411, 411, 411, 411, 0, 240, 413]), (5, [394, 71, 395, 422, 366, 0, 0, 0, 416, 417, 418, 400, 401, 72, 402]), (7, [403, 0, 0, 419, 405, 403, 255, 0, 420, 421, 126, 409, 410, 255, 274]), (12, [0, 411, 411, 411, 411, 0, 250, 412, 411, 411, 411, 411, 0, 240, 413]), (6, [423, 424, 425, 426, 424, 423, 0, 0, 427, 428, 429, 430, 431, 424, 0]), (5, [432, 433, 434, 435, 433, 0, 0, 0, 436, 437, 438, 439, 440, 441, 433]), (11, [0, 117, 442, 117, 0, 443, 76, 444, 122, 123, 124, 0, 139, 86, 103]), (13, [227, 77, 445, 328, 446, 0, 0, 447, 448, 449, 450, 235, 451, 0, 452]), (0, [0, 78, 453, 337, 454, 0, 82, 455, 456, 457, 458, 343, 459, 0, 460]), (4, [0, 306, 461, 306, 0, 462, 79, 463, 310, 311, 461, 306, 0, 464, 81]), (5, [346, 80, 242, 348, 244, 0, 0, 0, 245, 246, 465, 352, 353, 354, 466]), (7, [356, 0, 0, 357, 254, 356, 255, 0, 256, 257, 120, 362, 363, 364, 274]), (6, [467, 212, 468, 469, 470, 467, 0, 0, 471, 472, 473, 474, 475, 476, 0]), (4, [0, 306, 461, 306, 0, 477, 83, 463, 310, 311, 461, 306, 0, 464, 85]), (5, [346, 84, 242, 348, 244, 0, 0, 0, 245, 246, 465, 352, 353, 354, 466]), (7, [356, 0, 0, 357, 254, 356, 368, 0, 256, 257, 120, 362, 363, 364, 369]), (6, [478, 212, 468, 469, 479, 467, 0, 0, 471, 472, 473, 474, 475, 476, 0]), (13, [227, 480, 481, 480, 329, 0, 0, 482, 483, 484, 485, 480, 87, 0, 102]), (0, [0, 88, 374, 337, 375, 0, 486, 377, 378, 379, 380, 343, 487, 0, 488]), (4, [0, 306, 461, 306, 0, 334, 489, 463, 310, 311, 461, 306, 0, 89, 490]), (3, [90, 152, 491, 0, 0, 385, 492, 493, 156, 157, 158, 0, 159, 96, 494]), (1, [91, 0, 0, 0, 387, 388, 495, 496, 390, 391, 392, 203, 393, 94, 497]), (5, [394, 92, 395, 396, 366, 0, 0, 0, 397, 398, 399, 400, 401, 93, 498]), (7, [403, 0, 0, 404, 405, 403, 255, 0, 406, 407, 408, 409, 410, 255, 274]), (12, [0, 411, 411, 411, 411, 0, 250, 412, 411, 411, 411, 411, 0, 499, 413]), (12, [0, 500, 95, 499, 501, 0, 502, 503, 504, 505, 506, 507, 0, 500, 508]), (7, [509, 0, 0, 510, 511, 509, 512, 0, 513, 514, 515, 516, 410, 517, 518])]
private def br_3 : List (Nat × List Nat) := [(1, [97, 0, 0, 0, 387, 388, 495, 496, 390, 391, 392, 203, 393, 100, 497]), (5, [394, 98, 395, 415, 366, 0, 0, 0, 416, 417, 418, 400, 401, 99, 498]), (7, [403, 0, 0, 419, 405, 403, 255, 0, 420, 421, 126, 409, 410, 255, 274]), (12, [0, 411, 411, 411, 411, 0, 250, 412, 411, 411, 411, 411, 0, 499, 413]), (12, [0, 499, 101, 499, 519, 0, 520, 521, 522, 523, 524, 499, 0, 499, 525]), (7, [509, 0, 0, 526, 511, 509, 512, 0, 527, 528, 529, 516, 410, 517, 518]), (6, [277, 214, 266, 214, 530, 277, 0, 0, 531, 532, 533, 214, 534, 214, 0]), (5, [215, 535, 217, 535, 218, 0, 0, 0, 219, 220, 536, 535, 222, 223, 535])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(25925, 6330), (26437, 6330), (28485, 4282), (161, 1798), (249, 1798), (241, 1798), (225, 1798), (497, 1542), (753, 1286), (2273, 1798), (4321, 1798), (8417, 1798), (16609, 1798), (501, 2058), (1265, 2830), (24917, 3242), (1201, 19278), (16757, 3210), (757, 3338), (501, 3594), (501, 3082), (24917, 7338), (1201, 27470), (1265, 19214), (24641, 8126), (24665, 1958), (24657, 1958), (24913, 1702), (25169, 1446), (27721, 5046), (26689, 6078), (28737, 1958)]
private def lf_1 : List (Nat × Nat) := [(24917, 2218), (437, 18506), (16757, 2186), (24917, 6314), (437, 26698), (501, 18442), (26957, 4274), (24917, 162), (437, 16450), (16757, 130), (25173, 1442), (24917, 1698), (24917, 1186), (24917, 4258), (437, 24642), (501, 16386), (501, 10), (24917, 170), (437, 16458), (16757, 138), (757, 1290), (501, 1546), (501, 1034), (24917, 4266), (437, 24650), (501, 16394), (97, 3854), (8265, 6070), (113, 3854), (369, 3598), (625, 3342), (1121, 2830)]
private def lf_2 : List (Nat × Nat) := [(10305, 6078), (4193, 3854), (8289, 3854), (161, 3854), (241, 3854), (225, 3854), (497, 3598), (753, 3342), (1249, 2830), (4321, 3854), (8417, 3854), (16609, 3854), (233, 5910), (1509, 6170), (169, 22358), (17765, 6298), (233, 7958), (169, 30550), (233, 22294), (2273, 5918), (2209, 22366), (2209, 30558), (2273, 22302), (1381, 6170), (1381, 6298), (1637, 6426), (1381, 6682), (1381, 22682), (2273, 1806), (2281, 5910), (1445, 22618), (1765, 6426)]
private def lf_3 : List (Nat × Nat) := [(1509, 6682), (1445, 30810), (1509, 22554), (24909, 6322), (8257, 8126), (8281, 1958), (8273, 1958), (8529, 1702), (8785, 1446), (11337, 5046), (12353, 1958), (16481, 3854), (437, 2122), (16481, 3982), (437, 10314), (33, 20366), (8661, 18474), (309, 18570), (49, 20366), (305, 20110), (561, 19854), (1057, 19342), (4129, 20366), (8225, 20366), (8533, 2218), (8533, 6314), (373, 18570), (8193, 24574), (8469, 18666), (8217, 18406), (8209, 20462), (8597, 18538)]
private def lf_4 : List (Nat × Nat) := [(8465, 20206), (8721, 19950), (9233, 19438), (10241, 22526), (12289, 20462), (24853, 2250), (16481, 7966), (16481, 8094), (16481, 16158), (33, 24542), (309, 18634), (2089, 22486), (49, 20430), (305, 20174), (561, 19918), (1057, 23518), (2081, 22494), (4129, 20430), (8225, 24542), (16417, 8158), (161, 24414), (2217, 22358), (177, 20302), (8385, 7998), (433, 20046), (689, 19790), (1185, 23390), (4257, 20302), (8353, 24414), (16545, 8030), (16481, 12046), (8209, 18406)]
private def lf_5 : List (Nat × Nat) := [(16481, 12174), (12289, 18406), (373, 26762), (97, 3982), (97, 20366), (24853, 2282), (97, 7966), (97, 8094), (97, 16158), (97, 24478), (24769, 7998), (97, 12046), (97, 12174), (97, 28558), (16481, 1926), (16505, 1926), (16497, 1926), (16753, 1670), (17009, 1414), (18529, 1926), (20577, 1926), (24673, 1926), (33, 3982), (9669, 6202), (57, 1926), (49, 3982), (305, 3726), (561, 3470), (1073, 2830), (2081, 1926), (4129, 3982), (8225, 3982)]
private def lf_6 : List (Nat × Nat) := [(9669, 22586), (10441, 5942), (10433, 5950), (24665, 6054), (24657, 6054), (24913, 5798), (25169, 5542), (25173, 5538), (24917, 5794), (24917, 5282), (6117, 2074), (30533, 2234), (6053, 18522), (22373, 2202), (5861, 2330), (5605, 2586), (6053, 26714), (6117, 18458), (161, 3870), (233, 1814), (225, 3870), (489, 1558), (745, 1302), (1257, 790), (2273, 1822), (4321, 3870), (8417, 3870), (16609, 3870), (2281, 1814), (16481, 3870), (16481, 3998), (14085, 18682)]
private def lf_7 : List (Nat × Nat) := [(8217, 22502), (8209, 22502), (14213, 18554), (8465, 22246), (8721, 21990), (13313, 19454), (12289, 20478), (30469, 2266), (5893, 18682), (25, 22502), (17, 22502), (6021, 18554), (273, 22246), (529, 21990), (5121, 19454), (2049, 22526), (4097, 20478), (22277, 2266), (33, 20446), (5925, 18650), (2089, 18390), (2345, 18134), (2601, 17878), (5153, 19422), (2081, 18398), (4129, 20446), (8225, 20446), (16417, 4062), (161, 20318), (2217, 18262), (8401, 5926), (2473, 18006)]
private def lf_8 : List (Nat × Nat) := [(2729, 17750), (5281, 19294), (2209, 18270), (4257, 20318), (8353, 20318), (49, 3854), (49, 28622), (209, 5926), (193, 7998), (16577, 7998), (16725, 2218), (16725, 6314), (16481, 12062), (16481, 12190), (277, 30954), (17, 32750), (16725, 14506), (405, 30826), (273, 32494), (529, 32238), (1041, 31726), (2049, 30718), (4097, 28670), (16661, 14570), (16481, 1806), (12289, 18414), (16481, 1934), (24909, 4274), (12289, 16610), (16481, 130), (25165, 5554), (24909, 5810)]
private def lf_9 : List (Nat × Nat) := [(24909, 5298), (24909, 4258), (33, 28638), (309, 26826), (41, 26582), (297, 26326), (553, 26070), (1065, 25558), (2081, 26590), (4129, 28638), (16417, 12254), (161, 28510), (169, 26454), (177, 28494), (425, 26198), (681, 25942), (1193, 25430), (2209, 26462), (4257, 28510), (8225, 7966), (8225, 8094), (8225, 24478), (301, 24770), (2089, 26582), (305, 28366), (561, 28110), (1073, 27598), (2217, 26454), (433, 28238), (689, 27982), (57, 24770), (97, 28574)]
private def lf_10 : List (Nat × Nat) := [(6053, 10330), (5989, 26778), (2153, 26518), (2409, 26262), (2665, 26006), (5217, 27550), (2145, 26526), (4193, 28574), (33, 20382), (14277, 18490), (5925, 18586), (2089, 18326), (2345, 18070), (2601, 17814), (5153, 19358), (2081, 18334), (4129, 20382), (8225, 20382), (20577, 3854), (28737, 4014), (20577, 3982), (8469, 22762), (8209, 24558), (8597, 22634), (8465, 24302), (8721, 24046), (9233, 23534), (12289, 20430), (28673, 4046), (277, 22762), (17, 24558), (405, 22634)]
private def lf_11 : List (Nat × Nat) := [(273, 24302), (529, 24046), (1041, 23534), (4097, 20430), (20481, 4046), (20577, 3870), (28737, 4030), (20577, 3998), (6117, 10266), (1073, 19406), (20513, 4062), (97, 20382), (5989, 18586), (2153, 18326), (8273, 6054), (2409, 18070), (2665, 17814), (5217, 19358), (2145, 18334), (4193, 20382), (8289, 20382), (20545, 4030), (65, 24510), (81, 6054), (501, 10250), (20577, 12046), (20577, 12174), (757, 11530), (501, 11786), (501, 11274), (20545, 12206), (4097, 28654)]
private def lf_12 : List (Nat × Nat) := [(20481, 12270), (12289, 20446), (12289, 20382), (20577, 1806), (12289, 18382), (20577, 1934), (12289, 18318), (12289, 16578), (20577, 130), (12289, 16514), (20513, 12254), (501, 14346), (493, 12290), (493, 12306), (429, 28738), (16749, 12418), (749, 13586), (493, 13842), (493, 13330), (493, 14354), (493, 28674), (161, 32606), (233, 14102), (241, 16142), (225, 16158), (489, 13846), (745, 13590), (1257, 13078), (2273, 14110), (8417, 7966), (16609, 16158), (2541, 12306)]
private def lf_13 : List (Nat × Nat) := [(437, 30794), (16757, 14474), (757, 15626), (501, 15882), (501, 15370), (501, 30730), (249, 14086), (497, 15886), (753, 15630), (1265, 15118), (113, 28558), (369, 28302), (625, 28046), (1137, 27534), (4193, 28558), (8661, 22570), (1073, 19342)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12, lf_13]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 104 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 104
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 3 1 (extend g_0 10 1) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 10 5

private def g_s2 : Graph := extend g_s1 14 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 5 (extend g_s2 11 2) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 501) (b := 2058) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_1
  · exact good_sound (a := 501) (b := 2058) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 24917) (b := 2218) sub' (by decide)
  · exact good_sound (a := 437) (b := 18506) sub' (by decide)
  · exact good_sound (a := 16757) (b := 2186) sub' (by decide)
  · exact good_sound (a := 757) (b := 3338) sub' (by decide)
  · exact good_sound (a := 501) (b := 3594) sub' (by decide)
  · exact good_sound (a := 501) (b := 3082) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24917) (b := 6314) sub' (by decide)
  · exact good_sound (a := 437) (b := 26698) sub' (by decide)
  · exact good_sound (a := 501) (b := 18442) sub' (by decide)

private def g_s3 : Graph := extend g_s1 14 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 3 18 (extend g_s3 6 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 20 (extend g_s3 6 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 26 (extend g_s3 6 5) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8257) (b := 8126) sub' (by decide)
  · exact sound deg 3 18 _ sub' cert_2
  · exact sound deg 6 20 _ sub' cert_3
  · exact good_sound (a := 8281) (b := 1958) sub' (by decide)
  · exact good_sound (a := 8273) (b := 1958) sub' (by decide)
  · exact sound deg 6 26 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 8529) (b := 1702) sub' (by decide)
  · exact good_sound (a := 8785) (b := 1446) sub' (by decide)
  · exact good_sound (a := 11337) (b := 5046) sub' (by decide)
  · exact good_sound (a := 10305) (b := 6078) sub' (by decide)
  · exact good_sound (a := 12353) (b := 1958) sub' (by decide)
  · exact good_sound (a := 8257) (b := 8126) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 24665) (b := 1958) sub' (by decide)
  · exact good_sound (a := 24657) (b := 1958) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 24913) (b := 1702) sub' (by decide)
  · exact good_sound (a := 25169) (b := 1446) sub' (by decide)
  · exact good_sound (a := 27721) (b := 5046) sub' (by decide)
  · exact good_sound (a := 26689) (b := 6078) sub' (by decide)
  · exact good_sound (a := 28737) (b := 1958) sub' (by decide)
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact absurd rfl hne

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 5 32 (extend g_0 10 7) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_0 10 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 37 (extend g_s4 14 1) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 14 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 47 (extend g_s5 4 6) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 4 13

private def g_s7 : Graph := extend g_s6 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 6 57 (extend g_s7 11 13) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16481) (b := 3854) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3854) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3854) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 12289) (b := 20462) sub' (by decide)
  · exact good_sound (a := 12289) (b := 20462) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3982) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3854) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3854) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3854) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24917) (b := 6314) sub' (by decide)
  · exact sound deg 6 57 _ sub' cert_8
  · exact good_sound (a := 12289) (b := 20462) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 73 (extend g_s6 13 14) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8193) (b := 24574) sub' (by decide)
  · exact good_sound (a := 16481) (b := 12062) sub' (by decide)
  · exact good_sound (a := 16481) (b := 12062) sub' (by decide)
  · exact good_sound (a := 16481) (b := 12062) sub' (by decide)
  · exact good_sound (a := 16481) (b := 12062) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16481) (b := 12190) sub' (by decide)
  · exact good_sound (a := 16481) (b := 12062) sub' (by decide)
  · exact good_sound (a := 16481) (b := 12062) sub' (by decide)
  · exact good_sound (a := 16481) (b := 12062) sub' (by decide)
  · exact good_sound (a := 16481) (b := 12062) sub' (by decide)
  · exact node_7 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 73 _ sub' cert_9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 74 (extend g_s5 4 14) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 4 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 16481) (b := 3870) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3870) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3870) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 30533) (b := 2234) sub' (by decide)
  · exact sound deg 5 47 _ sub' cert_7
  · exact good_sound (a := 16481) (b := 3998) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3870) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3870) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3870) sub' (by decide)
  · exact good_sound (a := 16481) (b := 3870) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_6 deg sub'
  · exact sound deg 2 74 _ sub' cert_10

private def g_s8 : Graph := extend g_s4 14 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 76 (extend g_s8 11 6) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s8 11 13

private def g_s10 : Graph := extend g_s9 13 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 6 88 (extend g_s10 0 1) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact sound deg 6 88 _ sub' cert_12
  · exact good_sound (a := 277) (b := 30954) sub' (by decide)
  · exact good_sound (a := 25) (b := 22502) sub' (by decide)
  · exact good_sound (a := 17) (b := 32750) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 20545) (b := 12206) sub' (by decide)
  · exact good_sound (a := 405) (b := 30826) sub' (by decide)
  · exact good_sound (a := 273) (b := 32494) sub' (by decide)
  · exact good_sound (a := 529) (b := 32238) sub' (by decide)
  · exact good_sound (a := 1041) (b := 31726) sub' (by decide)
  · exact good_sound (a := 2049) (b := 22526) sub' (by decide)
  · exact good_sound (a := 4097) (b := 28654) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 20481) (b := 12270) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 2 102 (extend g_s9 13 14) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 8193) (b := 24574) sub' (by decide)
  · exact good_sound (a := 501) (b := 10250) sub' (by decide)
  · exact good_sound (a := 20577) (b := 12046) sub' (by decide)
  · exact good_sound (a := 501) (b := 10250) sub' (by decide)
  · exact good_sound (a := 8209) (b := 22502) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 20577) (b := 12174) sub' (by decide)
  · exact good_sound (a := 757) (b := 11530) sub' (by decide)
  · exact good_sound (a := 501) (b := 11786) sub' (by decide)
  · exact good_sound (a := 501) (b := 11274) sub' (by decide)
  · exact good_sound (a := 501) (b := 10250) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd rfl hne
  · exact sound deg 2 102 _ sub' cert_13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 103 (extend g_s8 11 14) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 501) (b := 2058) sub' (by decide)
  · exact good_sound (a := 20577) (b := 3854) sub' (by decide)
  · exact good_sound (a := 501) (b := 2058) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 28737) (b := 4014) sub' (by decide)
  · exact sound deg 6 76 _ sub' cert_11
  · exact good_sound (a := 20577) (b := 3982) sub' (by decide)
  · exact good_sound (a := 757) (b := 3338) sub' (by decide)
  · exact good_sound (a := 501) (b := 3594) sub' (by decide)
  · exact good_sound (a := 501) (b := 3082) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 24917) (b := 6314) sub' (by decide)
  · exact node_9 deg sub'
  · exact sound deg 2 103 _ sub' cert_14

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact sound deg 6 37 _ sub' cert_6
  · exact absurd (by decide) hn
  · exact good_sound (a := 24665) (b := 6054) sub' (by decide)
  · exact good_sound (a := 24657) (b := 6054) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 24913) (b := 5798) sub' (by decide)
  · exact good_sound (a := 25169) (b := 5542) sub' (by decide)
  · exact good_sound (a := 27721) (b := 5046) sub' (by decide)
  · exact good_sound (a := 26689) (b := 6078) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 24641) (b := 8126) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 25925) (b := 6330) sub' (by decide)
  · exact sound deg 3 1 _ sub' cert_0
  · exact good_sound (a := 25925) (b := 6330) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact node_1 deg sub'
  · exact good_sound (a := 25925) (b := 6330) sub' (by decide)
  · exact sound deg 5 32 _ sub' cert_5
  · exact good_sound (a := 25925) (b := 6330) sub' (by decide)
  · exact good_sound (a := 26437) (b := 6330) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 28485) (b := 4282) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 25925) (b := 6330) sub' (by decide)
  · exact good_sound (a := 25925) (b := 6330) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29784

theorem PEqualNP.Outside.L_lib_29784 : let N : List (List ℕ) := [[5, 13], [2, 3], [8, 9], [4, 11], [0, 12], [6, 7], [7, 14], [1, 2], [3, 4, 9, 10], [3, 4, 10], [3, 4], [0, 4], [0, 5], [5, 6], [2, 7]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 1 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29784.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
