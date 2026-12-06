import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29981

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[2, 9], [7, 8], [3, 10], [4, 5], [5, 11], [6, 12], [0, 1], [0, 2, 8], [0, 2], [2, 3], [3, 4], [5, 6], [1, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 13).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 13) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 13) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 13 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 13 ∧ st.testBit v = true}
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
  a.testBit 0 && b.testBit 5 && closed g a && closed g b &&
    (List.range 13).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 13) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 13) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [117, 1, 0, 0, 118, 22, 119, 120, 121, 0, 122, 123, 106]), (6, [0, 0, 124, 125, 126, 127, 0, 128, 129, 2, 130, 131, 127]), (12, [3, 0, 132, 133, 134, 135, 0, 136, 137, 138, 139, 140, 0]), (0, [0, 141, 0, 4, 142, 7, 143, 144, 145, 0, 146, 147, 148]), (3, [149, 150, 5, 0, 0, 0, 151, 152, 153, 154, 6, 155, 156]), (8, [0, 157, 0, 158, 159, 157, 157, 157, 0, 157, 160, 161, 157]), (2, [162, 163, 0, 0, 164, 165, 165, 166, 167, 165, 0, 168, 169]), (5, [8, 15, 170, 171, 172, 0, 0, 173, 174, 175, 176, 177, 0]), (11, [178, 179, 178, 9, 178, 0, 0, 180, 181, 12, 178, 0, 182]), (10, [183, 184, 183, 0, 0, 185, 185, 186, 187, 10, 0, 11, 188]), (8, [0, 189, 0, 190, 190, 189, 189, 189, 0, 189, 191, 190, 189]), (4, [192, 193, 192, 194, 0, 0, 195, 196, 197, 194, 192, 0, 198]), (10, [183, 184, 183, 0, 0, 185, 185, 186, 187, 13, 0, 14, 188]), (8, [0, 199, 0, 190, 200, 199, 201, 199, 0, 202, 203, 204, 199]), (4, [192, 193, 192, 194, 0, 0, 195, 196, 197, 194, 192, 0, 198]), (11, [178, 179, 178, 16, 178, 0, 0, 180, 181, 19, 178, 0, 182]), (10, [183, 184, 183, 0, 0, 185, 185, 186, 187, 17, 0, 18, 188]), (8, [0, 189, 0, 190, 190, 189, 189, 189, 0, 189, 191, 190, 189]), (4, [192, 193, 192, 194, 0, 0, 195, 196, 197, 194, 192, 0, 198]), (10, [183, 184, 183, 0, 0, 185, 185, 186, 187, 20, 0, 21, 188]), (8, [0, 199, 0, 190, 200, 199, 201, 199, 0, 202, 203, 204, 199]), (4, [192, 193, 192, 194, 0, 0, 195, 196, 197, 194, 192, 0, 198]), (0, [0, 23, 0, 24, 142, 70, 143, 205, 206, 0, 146, 147, 100]), (6, [0, 0, 207, 208, 209, 210, 0, 211, 212, 141, 213, 214, 210]), (2, [25, 215, 0, 0, 26, 215, 47, 215, 215, 216, 0, 52, 215]), (8, [0, 217, 0, 218, 219, 217, 217, 217, 0, 220, 221, 222, 217]), (3, [223, 27, 31, 0, 0, 0, 151, 224, 225, 154, 226, 155, 32]), (6, [0, 0, 227, 28, 228, 229, 0, 230, 231, 232, 233, 234, 229]), (11, [235, 236, 235, 29, 235, 0, 0, 237, 238, 239, 240, 0, 241]), (10, [242, 243, 242, 0, 0, 244, 244, 245, 246, 247, 0, 30, 248]), (4, [249, 250, 249, 251, 0, 0, 252, 253, 254, 255, 256, 0, 257]), (8, [0, 258, 0, 259, 260, 258, 258, 258, 0, 157, 261, 262, 258])]
private def br_1 : List (Nat × List Nat) := [(5, [33, 263, 264, 265, 266, 0, 0, 267, 268, 269, 270, 271, 0]), (6, [0, 0, 272, 34, 273, 274, 0, 275, 276, 277, 278, 279, 37]), (11, [235, 236, 235, 35, 235, 0, 0, 237, 238, 239, 240, 0, 241]), (10, [242, 243, 242, 0, 0, 244, 244, 245, 246, 247, 0, 36, 248]), (4, [249, 250, 249, 251, 0, 0, 252, 253, 254, 255, 256, 0, 257]), (11, [280, 281, 280, 280, 280, 0, 0, 282, 283, 284, 285, 0, 38]), (4, [286, 287, 286, 288, 0, 0, 39, 289, 290, 291, 292, 0, 42]), (10, [293, 294, 293, 0, 0, 295, 40, 296, 297, 298, 0, 252, 295]), (8, [0, 299, 0, 300, 301, 299, 41, 299, 0, 302, 303, 304, 299]), (12, [305, 0, 305, 305, 306, 307, 0, 308, 309, 310, 311, 312, 0]), (10, [293, 294, 293, 0, 0, 313, 43, 296, 297, 298, 0, 45, 313]), (8, [0, 199, 0, 259, 301, 199, 44, 199, 0, 202, 314, 315, 199]), (12, [305, 0, 305, 305, 316, 135, 0, 308, 309, 317, 311, 306, 0]), (12, [318, 0, 46, 319, 320, 135, 0, 321, 322, 317, 323, 324, 0]), (8, [0, 305, 0, 325, 326, 305, 305, 305, 0, 327, 328, 329, 199]), (8, [0, 330, 0, 331, 332, 330, 48, 330, 0, 333, 334, 335, 330]), (3, [223, 49, 258, 0, 0, 0, 151, 336, 225, 337, 338, 155, 51]), (6, [0, 0, 227, 50, 228, 229, 0, 230, 339, 232, 233, 234, 229]), (11, [340, 341, 340, 340, 340, 0, 0, 342, 343, 201, 344, 0, 345]), (12, [305, 0, 305, 346, 347, 348, 0, 349, 350, 351, 352, 353, 0]), (8, [0, 199, 0, 158, 354, 199, 53, 199, 0, 202, 355, 61, 199]), (3, [223, 54, 258, 0, 0, 0, 151, 336, 225, 337, 338, 155, 56]), (6, [0, 0, 227, 55, 228, 229, 0, 230, 339, 232, 233, 234, 229]), (4, [356, 357, 356, 356, 0, 0, 358, 359, 360, 361, 362, 0, 363]), (5, [57, 263, 264, 171, 266, 0, 0, 267, 268, 269, 270, 271, 0]), (12, [305, 0, 305, 305, 364, 135, 0, 349, 350, 317, 365, 58, 0]), (4, [366, 367, 366, 366, 0, 0, 312, 368, 369, 370, 371, 0, 59]), (6, [0, 0, 372, 363, 273, 373, 0, 374, 375, 376, 278, 377, 60]), (11, [378, 281, 378, 340, 340, 0, 0, 342, 283, 201, 344, 0, 306]), (10, [379, 313, 379, 0, 0, 313, 315, 380, 313, 204, 0, 62, 313]), (3, [223, 63, 262, 0, 0, 0, 381, 382, 225, 383, 384, 155, 65]), (6, [0, 0, 227, 64, 228, 229, 0, 230, 385, 232, 233, 234, 229])]
private def br_2 : List (Nat × List Nat) := [(4, [366, 357, 366, 366, 0, 0, 304, 368, 360, 370, 371, 0, 363]), (5, [66, 386, 264, 171, 266, 0, 0, 387, 388, 269, 270, 271, 0]), (12, [329, 0, 329, 329, 320, 135, 0, 389, 350, 317, 390, 67, 0]), (4, [366, 367, 366, 366, 0, 0, 304, 368, 369, 370, 371, 0, 68]), (6, [0, 0, 391, 363, 273, 373, 0, 392, 393, 376, 394, 377, 69]), (11, [395, 281, 395, 280, 280, 0, 0, 282, 283, 284, 285, 0, 324]), (8, [0, 199, 0, 158, 71, 199, 72, 199, 0, 202, 80, 81, 199]), (10, [396, 397, 396, 0, 0, 397, 301, 398, 397, 200, 0, 399, 397]), (3, [258, 73, 258, 0, 0, 0, 400, 336, 401, 337, 338, 402, 75]), (6, [0, 0, 403, 74, 228, 229, 0, 404, 339, 232, 233, 234, 229]), (11, [340, 341, 340, 340, 340, 0, 0, 342, 343, 201, 344, 0, 345]), (5, [76, 405, 406, 171, 266, 0, 0, 407, 408, 269, 270, 271, 0]), (6, [0, 0, 409, 77, 273, 274, 0, 410, 411, 277, 278, 279, 78]), (11, [340, 341, 340, 340, 340, 0, 0, 342, 343, 201, 344, 0, 345]), (11, [340, 281, 340, 340, 340, 0, 0, 342, 283, 201, 344, 0, 79]), (12, [305, 0, 305, 305, 306, 135, 0, 308, 412, 317, 311, 306, 0]), (2, [221, 413, 0, 0, 314, 413, 334, 414, 413, 415, 0, 355, 413]), (2, [222, 413, 0, 0, 82, 413, 335, 416, 413, 417, 0, 91, 413]), (10, [379, 397, 379, 0, 0, 397, 315, 380, 397, 204, 0, 83, 397]), (3, [262, 84, 262, 0, 0, 0, 381, 382, 401, 383, 384, 402, 86]), (6, [0, 0, 403, 85, 228, 229, 0, 404, 385, 232, 233, 234, 229]), (4, [418, 250, 418, 366, 0, 0, 304, 368, 254, 370, 371, 0, 257]), (5, [87, 386, 406, 265, 266, 0, 0, 387, 388, 269, 270, 271, 0]), (12, [329, 0, 329, 329, 320, 135, 0, 389, 412, 317, 390, 88, 0]), (4, [419, 367, 419, 366, 0, 0, 304, 368, 369, 370, 371, 0, 89]), (6, [0, 0, 420, 257, 273, 373, 0, 421, 393, 376, 394, 377, 90]), (11, [280, 281, 280, 280, 280, 0, 0, 282, 283, 284, 285, 0, 422]), (10, [379, 397, 379, 0, 0, 397, 315, 380, 397, 204, 0, 92, 397]), (3, [262, 93, 262, 0, 0, 0, 381, 382, 401, 383, 384, 402, 95]), (6, [0, 0, 403, 94, 228, 229, 0, 404, 385, 232, 233, 234, 229]), (4, [366, 357, 366, 366, 0, 0, 304, 368, 360, 370, 371, 0, 363]), (5, [96, 386, 406, 171, 266, 0, 0, 387, 388, 269, 270, 271, 0])]
private def br_3 : List (Nat × List Nat) := [(12, [329, 0, 329, 329, 320, 135, 0, 389, 412, 317, 390, 97, 0]), (4, [366, 367, 366, 366, 0, 0, 304, 368, 369, 370, 371, 0, 98]), (6, [0, 0, 420, 363, 273, 373, 0, 421, 393, 376, 394, 377, 99]), (11, [395, 281, 395, 280, 280, 0, 0, 282, 283, 284, 285, 0, 422]), (5, [101, 423, 424, 171, 425, 0, 0, 426, 427, 269, 428, 429, 0]), (6, [0, 0, 430, 431, 432, 433, 0, 434, 435, 436, 437, 438, 102]), (3, [439, 229, 439, 0, 0, 0, 400, 440, 441, 442, 443, 402, 103]), (11, [280, 281, 280, 280, 280, 0, 0, 282, 283, 284, 285, 0, 104]), (12, [444, 0, 105, 133, 445, 135, 0, 446, 412, 317, 447, 422, 0]), (8, [0, 305, 0, 158, 326, 305, 305, 305, 0, 327, 328, 329, 199]), (5, [107, 448, 449, 171, 450, 0, 0, 451, 452, 175, 453, 454, 0]), (6, [0, 0, 455, 456, 457, 458, 0, 459, 460, 108, 461, 462, 113]), (3, [463, 232, 463, 0, 0, 0, 400, 464, 465, 154, 466, 402, 109]), (0, [0, 141, 0, 467, 142, 110, 143, 144, 145, 0, 146, 147, 436]), (11, [468, 469, 468, 468, 468, 0, 0, 470, 471, 111, 472, 0, 473]), (12, [474, 0, 112, 133, 475, 135, 0, 446, 412, 317, 476, 422, 0]), (8, [0, 305, 0, 158, 326, 305, 305, 305, 0, 202, 328, 329, 199]), (3, [439, 229, 439, 0, 0, 0, 400, 440, 441, 442, 443, 402, 114]), (11, [280, 281, 280, 280, 280, 0, 0, 282, 283, 284, 285, 0, 115]), (12, [474, 0, 116, 133, 475, 135, 0, 446, 412, 317, 476, 422, 0]), (8, [0, 305, 0, 158, 326, 305, 305, 305, 0, 202, 328, 329, 199])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(513, 7678), (2641, 5550), (577, 7614), (641, 7550), (769, 7422), (3665, 4526), (2625, 5566), (643, 7292), (643, 6264), (643, 6256), (643, 4192), (771, 7420), (643, 7548), (643, 7288), (643, 6240), (643, 7228), (3157, 4136), (643, 6192), (2141, 4128), (771, 7356), (643, 7484), (3157, 4648), (643, 7224), (643, 6176), (131, 7804), (2129, 5550), (65, 7614), (129, 8062), (257, 7934), (3153, 4526), (2113, 5566), (4097, 4094)]
private def lf_1 : List (Nat × Nat) := [(9, 8182), (139, 7796), (73, 7606), (137, 8054), (265, 7926), (521, 7670), (2121, 5558), (4105, 4086), (13, 5090), (3157, 4522), (13, 7154), (13, 8178), (13, 7138), (5, 7800), (135, 7800), (1033, 7158), (1033, 5094), (133, 7800), (261, 7800), (1033, 7142), (4101, 3704), (643, 3132), (3157, 40), (643, 2096), (771, 3260), (643, 3388), (3157, 552), (643, 3128), (643, 2080), (3093, 4712), (3223, 4712), (3221, 4712)]
private def lf_2 : List (Nat × Nat) := [(3349, 4712), (7189, 616), (1029, 6776), (1159, 6776), (2585, 5606), (1157, 6776), (1285, 6776), (5125, 2680), (2077, 5090), (1541, 6650), (2077, 6114), (1045, 4712), (1175, 4712), (537, 7654), (601, 7590), (1173, 4712), (1301, 4712), (5141, 616), (2141, 4514), (1541, 6642), (2589, 4578), (2141, 5026), (2141, 6050), (1541, 6626), (129, 7550), (257, 7422), (131, 7292), (131, 6264), (131, 6256), (131, 4192), (259, 7420), (131, 7548)]
private def lf_3 : List (Nat × Nat) := [(131, 7288), (131, 6240), (2137, 4518), (2137, 5030), (5, 4578), (5, 6650), (5, 6642), (5, 7162), (5, 7674), (5, 6626), (9, 7670), (137, 7542), (265, 7414), (1033, 6646), (139, 7284), (143, 6256), (143, 4192), (267, 7412), (139, 7540), (143, 4704), (143, 7280), (143, 6240), (2069, 4200), (2199, 4200), (2197, 4200), (2325, 4200), (2581, 4200), (3093, 4200), (6295, 104), (1029, 6264), (1159, 6264), (2073, 5606)]
private def lf_4 : List (Nat × Nat) := [(1157, 6264), (1285, 6264), (1541, 6264), (5255, 2168), (21, 4200), (151, 4200), (25, 7654), (89, 7590), (149, 4200), (277, 4200), (533, 4200), (1045, 4200), (4247, 104), (13, 4578), (2133, 4522), (13, 6642), (13, 7666), (13, 6626), (4169, 3510), (4169, 3124), (2133, 40), (4173, 2096), (4169, 3508), (4169, 3380), (2141, 544), (4173, 3120), (4173, 2080), (4235, 3188), (4239, 2160), (4239, 96), (4363, 3316), (4235, 3444)]
private def lf_5 : List (Nat × Nat) := [(4239, 608), (4239, 3184), (4239, 2144), (2077, 4192), (2207, 4192), (2205, 4192), (2333, 4192), (2589, 4192), (3101, 4192), (21, 4192), (159, 4192), (29, 4192), (157, 4192), (285, 4192), (541, 4192), (1053, 4192), (1029, 4192), (1159, 4192), (89, 5542), (1157, 4192), (1285, 4192), (1541, 4192), (93, 4514), (85, 4522), (1093, 6578), (93, 5026), (85, 5546), (93, 6562), (4109, 482), (6173, 482), (93, 4128), (6301, 354)]
private def lf_6 : List (Nat × Nat) := [(6425, 1254), (93, 4640), (7197, 482), (93, 6176), (2137, 5542), (2133, 5546), (1093, 6562), (4125, 482), (2141, 4640), (4105, 3574), (2133, 4136), (3141, 4144), (4249, 3430), (4377, 3302), (2133, 5160), (6153, 1526), (4117, 490), (4109, 2546), (4109, 994), (4109, 3570), (4109, 2530), (69, 4514), (69, 6586), (69, 6578), (69, 7098), (69, 7610), (69, 6562), (141, 4450), (525, 4578), (1037, 4578), (143, 4448), (2077, 4578)]
private def lf_7 : List (Nat × Nat) := [(3223, 4200), (2205, 4450), (3349, 4200), (3101, 4578), (7319, 104), (69, 6200), (69, 6192), (69, 4128), (4237, 354), (4361, 3318), (69, 6712), (69, 7224), (69, 6176), (2117, 4530), (2117, 5562), (29, 4578), (1175, 4200), (89, 6566), (157, 4450), (1301, 4200), (541, 4578), (1053, 4578), (5271, 104), (2117, 4144), (5133, 482), (29, 6626), (159, 6176), (157, 6498), (285, 6176), (541, 6626), (1053, 6626), (4251, 2148)]
private def lf_8 : List (Nat × Nat) := [(4255, 96), (4379, 2276), (4255, 352), (4255, 608), (4255, 2144), (2053, 4578), (1029, 6626), (1157, 6498), (77, 6562), (141, 6498), (525, 6626), (1037, 6626), (143, 6496), (4173, 2466), (4173, 2464), (4173, 2336), (4237, 2402), (5133, 2530), (4251, 3172), (4379, 3300), (4255, 2400), (4255, 3168), (2053, 4192), (1029, 6642), (2649, 5542), (1157, 6514), (3141, 4530), (585, 7606), (777, 7414), (2633, 5558), (651, 7284), (779, 7412)]
private def lf_9 : List (Nat × Nat) := [(4681, 3510), (4681, 3124), (4681, 3508), (4681, 3380), (4747, 3188), (4875, 3316), (4239, 352), (4873, 3318), (2649, 4518), (133, 7546), (517, 7674), (133, 6498), (517, 6626), (21, 6634), (21, 6626), (4763, 3172), (4891, 3300), (6665, 1526), (4161, 3518), (4161, 3132), (4161, 2096), (4161, 3516), (4161, 3388), (4161, 3128), (4161, 2080), (4227, 3196), (4227, 2168), (4227, 2160), (4227, 96), (4355, 3324), (4227, 3452), (4227, 3708)]
private def lf_10 : List (Nat × Nat) := [(4227, 3192), (4227, 2144), (13, 4192), (141, 4192), (269, 4192), (525, 4192), (1037, 4192), (4097, 3582), (6161, 1518), (4745, 3446), (7185, 494), (4673, 3518), (4673, 3132), (4673, 2096), (4673, 3516), (4673, 3388), (4673, 3128), (4673, 2080), (4739, 3196), (4739, 2168), (4739, 2160), (4739, 96), (4867, 3324), (4739, 3452), (4739, 3192), (4739, 2144), (13, 4704), (141, 4704), (269, 4704), (1037, 4704), (4235, 3700), (2077, 4704)]
private def lf_11 : List (Nat × Nat) := [(2207, 4704), (2205, 4704), (2333, 4704), (3101, 4704), (7319, 616), (4609, 3582), (6673, 1518), (7697, 494)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 117 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (13, [])
      decide (v < 13 ∧ (g v).length < 3) && (List.range 13).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 117
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 13) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 13, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 13, w ≠ v → w ∉ g v →
      (∀ u < 13, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 13, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (13, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 9 1

private def g_s2 : Graph := extend g_s1 6 9

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 12 0) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 3 _ sub' cert_0
  · exact absurd (by decide) hn
  · exact good_sound (a := 643) (b := 7228) sub' (by decide)
  · exact good_sound (a := 3157) (b := 4136) sub' (by decide)
  · exact good_sound (a := 643) (b := 6192) sub' (by decide)
  · exact good_sound (a := 2141) (b := 4128) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 771) (b := 7356) sub' (by decide)
  · exact good_sound (a := 643) (b := 7484) sub' (by decide)
  · exact good_sound (a := 3157) (b := 4648) sub' (by decide)
  · exact good_sound (a := 643) (b := 7224) sub' (by decide)
  · exact good_sound (a := 643) (b := 6176) sub' (by decide)
  · exact absurd rfl hne

private theorem node_1 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 643) (b := 7292) sub' (by decide)
  · exact good_sound (a := 643) (b := 6264) sub' (by decide)
  · exact good_sound (a := 643) (b := 6256) sub' (by decide)
  · exact good_sound (a := 643) (b := 4192) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 771) (b := 7420) sub' (by decide)
  · exact good_sound (a := 643) (b := 7548) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 643) (b := 7288) sub' (by decide)
  · exact good_sound (a := 643) (b := 6240) sub' (by decide)
  · exact good_sound (a := 643) (b := 4192) sub' (by decide)

private def g_s3 : Graph := extend g_0 9 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 23 (extend g_s3 0 1) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 0 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 25 (extend g_s4 2 0) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s4 2 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 5 27 (extend g_s5 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 31 (extend g_s5 3 2) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s5 3 12

private def g_s7 : Graph := extend g_s6 5 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 4 34 (extend g_s7 6 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 37 (extend g_s7 6 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4235) (b := 3188) sub' (by decide)
  · exact sound deg 4 34 _ sub' cert_5
  · exact good_sound (a := 4239) (b := 2160) sub' (by decide)
  · exact good_sound (a := 4239) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4363) (b := 3316) sub' (by decide)
  · exact good_sound (a := 4235) (b := 3444) sub' (by decide)
  · exact good_sound (a := 4239) (b := 608) sub' (by decide)
  · exact good_sound (a := 4239) (b := 3184) sub' (by decide)
  · exact good_sound (a := 4239) (b := 2144) sub' (by decide)
  · exact sound deg 6 37 _ sub' cert_6

private theorem node_6 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_7 deg sub'
  · exact good_sound (a := 4169) (b := 3510) sub' (by decide)
  · exact good_sound (a := 4169) (b := 3124) sub' (by decide)
  · exact good_sound (a := 2133) (b := 40) sub' (by decide)
  · exact good_sound (a := 4173) (b := 2096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4169) (b := 3508) sub' (by decide)
  · exact good_sound (a := 4169) (b := 3380) sub' (by decide)
  · exact good_sound (a := 2141) (b := 544) sub' (by decide)
  · exact good_sound (a := 4173) (b := 3120) sub' (by decide)
  · exact good_sound (a := 4173) (b := 2080) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_5 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 7670) sub' (by decide)
  · exact sound deg 5 27 _ sub' cert_3
  · exact sound deg 2 31 _ sub' cert_4
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 73) (b := 7606) sub' (by decide)
  · exact good_sound (a := 137) (b := 7542) sub' (by decide)
  · exact good_sound (a := 265) (b := 7414) sub' (by decide)
  · exact good_sound (a := 521) (b := 7670) sub' (by decide)
  · exact good_sound (a := 1033) (b := 6646) sub' (by decide)
  · exact good_sound (a := 2121) (b := 5558) sub' (by decide)
  · exact node_6 deg sub'

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 47 (extend g_s4 2 6) = true := by
  decide +kernel

private def g_s8 : Graph := extend g_s4 2 11

private def g_s9 : Graph := extend g_s8 8 6

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 54 (extend g_s9 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 56 (extend g_s9 3 12) = true := by
  decide +kernel

private theorem node_9 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 7670) sub' (by decide)
  · exact sound deg 3 54 _ sub' cert_8
  · exact good_sound (a := 13) (b := 4578) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 73) (b := 7606) sub' (by decide)
  · exact good_sound (a := 141) (b := 4450) sub' (by decide)
  · exact good_sound (a := 265) (b := 7414) sub' (by decide)
  · exact good_sound (a := 525) (b := 4578) sub' (by decide)
  · exact good_sound (a := 1037) (b := 4578) sub' (by decide)
  · exact good_sound (a := 2121) (b := 5558) sub' (by decide)
  · exact sound deg 6 56 _ sub' cert_9

private def g_s10 : Graph := extend g_s8 8 11

private def g_s11 : Graph := extend g_s10 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 63 (extend g_s11 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 6 65 (extend g_s11 3 12) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 9) (b := 7670) sub' (by decide)
  · exact sound deg 3 63 _ sub' cert_10
  · exact good_sound (a := 13) (b := 6626) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 77) (b := 6562) sub' (by decide)
  · exact good_sound (a := 141) (b := 6498) sub' (by decide)
  · exact good_sound (a := 265) (b := 7414) sub' (by decide)
  · exact good_sound (a := 525) (b := 6626) sub' (by decide)
  · exact good_sound (a := 1037) (b := 6626) sub' (by decide)
  · exact good_sound (a := 2121) (b := 5558) sub' (by decide)
  · exact sound deg 6 65 _ sub' cert_11

private theorem node_10 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1029) (b := 6626) sub' (by decide)
  · exact good_sound (a := 2137) (b := 5542) sub' (by decide)
  · exact good_sound (a := 1029) (b := 6626) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2137) (b := 5542) sub' (by decide)
  · exact good_sound (a := 1093) (b := 6562) sub' (by decide)
  · exact good_sound (a := 1157) (b := 6498) sub' (by decide)
  · exact good_sound (a := 2137) (b := 5542) sub' (by decide)
  · exact good_sound (a := 1541) (b := 6626) sub' (by decide)
  · exact absurd rfl hne
  · exact node_11 deg sub'
  · exact good_sound (a := 2137) (b := 5542) sub' (by decide)

private theorem node_8 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2141) (b := 4514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3157) (b := 4522) sub' (by decide)
  · exact good_sound (a := 2117) (b := 4530) sub' (by decide)
  · exact good_sound (a := 2141) (b := 4514) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 2141) (b := 4514) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2141) (b := 5026) sub' (by decide)
  · exact good_sound (a := 2117) (b := 5562) sub' (by decide)
  · exact node_10 deg sub'
  · exact good_sound (a := 2141) (b := 4514) sub' (by decide)

private theorem node_4 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 2 25 _ sub' cert_2
  · exact good_sound (a := 2137) (b := 4518) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_5 deg sub'
  · exact good_sound (a := 2137) (b := 4518) sub' (by decide)
  · exact sound deg 5 47 _ sub' cert_7
  · exact good_sound (a := 2137) (b := 4518) sub' (by decide)
  · exact good_sound (a := 2137) (b := 4518) sub' (by decide)
  · exact good_sound (a := 2137) (b := 5030) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_8 deg sub'
  · exact good_sound (a := 2137) (b := 4518) sub' (by decide)

private def g_s12 : Graph := extend g_s3 0 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 2 71 (extend g_s12 8 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 72 (extend g_s12 8 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 80 (extend g_s12 8 10) = true := by
  decide +kernel

private def g_s13 : Graph := extend g_s12 8 11

private def g_s14 : Graph := extend g_s13 2 4

private def g_s15 : Graph := extend g_s14 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 3 84 (extend g_s15 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 86 (extend g_s15 3 12) = true := by
  decide +kernel

private theorem node_15 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s15 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s15 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13) (b := 6626) sub' (by decide)
  · exact sound deg 3 84 _ sub' cert_15
  · exact good_sound (a := 13) (b := 6626) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 77) (b := 6562) sub' (by decide)
  · exact good_sound (a := 141) (b := 6498) sub' (by decide)
  · exact good_sound (a := 777) (b := 7414) sub' (by decide)
  · exact good_sound (a := 525) (b := 6626) sub' (by decide)
  · exact good_sound (a := 1037) (b := 6626) sub' (by decide)
  · exact good_sound (a := 2633) (b := 5558) sub' (by decide)
  · exact sound deg 6 86 _ sub' cert_16

private theorem node_14 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s14 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s14 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1029) (b := 6626) sub' (by decide)
  · exact good_sound (a := 2649) (b := 5542) sub' (by decide)
  · exact good_sound (a := 1029) (b := 6626) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2649) (b := 5542) sub' (by decide)
  · exact good_sound (a := 1093) (b := 6562) sub' (by decide)
  · exact good_sound (a := 1157) (b := 6498) sub' (by decide)
  · exact good_sound (a := 2649) (b := 5542) sub' (by decide)
  · exact good_sound (a := 1541) (b := 6626) sub' (by decide)
  · exact absurd rfl hne
  · exact node_15 deg sub'
  · exact good_sound (a := 2649) (b := 5542) sub' (by decide)

private def g_s16 : Graph := extend g_s13 2 11

private def g_s17 : Graph := extend g_s16 10 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 3 93 (extend g_s17 3 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 6 95 (extend g_s17 3 12) = true := by
  decide +kernel

private theorem node_17 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s17 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s17 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13) (b := 6626) sub' (by decide)
  · exact sound deg 3 93 _ sub' cert_17
  · exact good_sound (a := 13) (b := 6626) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 77) (b := 6562) sub' (by decide)
  · exact good_sound (a := 141) (b := 6498) sub' (by decide)
  · exact good_sound (a := 777) (b := 7414) sub' (by decide)
  · exact good_sound (a := 525) (b := 6626) sub' (by decide)
  · exact good_sound (a := 1037) (b := 6626) sub' (by decide)
  · exact good_sound (a := 2633) (b := 5558) sub' (by decide)
  · exact sound deg 6 95 _ sub' cert_18

private theorem node_16 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s16 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s16 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1029) (b := 6626) sub' (by decide)
  · exact good_sound (a := 2649) (b := 5542) sub' (by decide)
  · exact good_sound (a := 1029) (b := 6626) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2649) (b := 5542) sub' (by decide)
  · exact good_sound (a := 1093) (b := 6562) sub' (by decide)
  · exact good_sound (a := 1157) (b := 6498) sub' (by decide)
  · exact good_sound (a := 2649) (b := 5542) sub' (by decide)
  · exact good_sound (a := 1541) (b := 6626) sub' (by decide)
  · exact absurd rfl hne
  · exact node_17 deg sub'
  · exact good_sound (a := 2649) (b := 5542) sub' (by decide)

private theorem node_13 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s13 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_s13 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5) (b := 6626) sub' (by decide)
  · exact good_sound (a := 2649) (b := 4518) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_14 deg sub'
  · exact good_sound (a := 2649) (b := 4518) sub' (by decide)
  · exact good_sound (a := 69) (b := 6562) sub' (by decide)
  · exact good_sound (a := 133) (b := 6498) sub' (by decide)
  · exact good_sound (a := 2649) (b := 4518) sub' (by decide)
  · exact good_sound (a := 517) (b := 6626) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_16 deg sub'
  · exact good_sound (a := 2649) (b := 4518) sub' (by decide)

private theorem node_12 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s12 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s12 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 2141) (b := 4514) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3157) (b := 4522) sub' (by decide)
  · exact sound deg 2 71 _ sub' cert_12
  · exact good_sound (a := 2141) (b := 4514) sub' (by decide)
  · exact sound deg 6 72 _ sub' cert_13
  · exact good_sound (a := 2141) (b := 4514) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 2141) (b := 5026) sub' (by decide)
  · exact sound deg 2 80 _ sub' cert_14
  · exact node_13 deg sub'
  · exact good_sound (a := 2141) (b := 4514) sub' (by decide)

private def g_s18 : Graph := extend g_s3 0 12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 6 101 (extend g_s18 5 0) = true := by
  decide +kernel

private theorem node_18 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s18 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s18 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact sound deg 6 101 _ sub' cert_19
  · exact good_sound (a := 4161) (b := 3518) sub' (by decide)
  · exact good_sound (a := 4161) (b := 3132) sub' (by decide)
  · exact good_sound (a := 3157) (b := 40) sub' (by decide)
  · exact good_sound (a := 4161) (b := 2096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4161) (b := 3516) sub' (by decide)
  · exact good_sound (a := 4161) (b := 3388) sub' (by decide)
  · exact good_sound (a := 2141) (b := 544) sub' (by decide)
  · exact good_sound (a := 4161) (b := 3128) sub' (by decide)
  · exact good_sound (a := 4161) (b := 2080) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_3 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact sound deg 2 23 _ sub' cert_1
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 2129) (b := 5550) sub' (by decide)
  · exact node_12 deg sub'
  · exact good_sound (a := 65) (b := 7614) sub' (by decide)
  · exact good_sound (a := 129) (b := 7550) sub' (by decide)
  · exact good_sound (a := 257) (b := 7422) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3153) (b := 4526) sub' (by decide)
  · exact good_sound (a := 2113) (b := 5566) sub' (by decide)
  · exact node_18 deg sub'

private def g_s19 : Graph := extend g_0 9 12

private def g_s20 : Graph := extend g_s19 5 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 6 108 (extend g_s20 6 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 5 113 (extend g_s20 6 12) = true := by
  decide +kernel

private theorem node_20 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s20 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s20 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4739) (b := 3196) sub' (by decide)
  · exact good_sound (a := 4739) (b := 2168) sub' (by decide)
  · exact good_sound (a := 4739) (b := 2160) sub' (by decide)
  · exact good_sound (a := 4739) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 4867) (b := 3324) sub' (by decide)
  · exact good_sound (a := 4739) (b := 3452) sub' (by decide)
  · exact sound deg 6 108 _ sub' cert_20
  · exact good_sound (a := 4739) (b := 3192) sub' (by decide)
  · exact good_sound (a := 4739) (b := 2144) sub' (by decide)
  · exact sound deg 5 113 _ sub' cert_21

private theorem node_19 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_s19 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s19 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_20 deg sub'
  · exact good_sound (a := 4673) (b := 3518) sub' (by decide)
  · exact good_sound (a := 4673) (b := 3132) sub' (by decide)
  · exact good_sound (a := 3157) (b := 40) sub' (by decide)
  · exact good_sound (a := 4673) (b := 2096) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 4673) (b := 3516) sub' (by decide)
  · exact good_sound (a := 4673) (b := 3388) sub' (by decide)
  · exact good_sound (a := 3157) (b := 552) sub' (by decide)
  · exact good_sound (a := 4673) (b := 3128) sub' (by decide)
  · exact good_sound (a := 4673) (b := 2080) sub' (by decide)
  · exact absurd (by decide) hn

private theorem node_0 {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 13, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 513) (b := 7678) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 2641) (b := 5550) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 577) (b := 7614) sub' (by decide)
  · exact good_sound (a := 641) (b := 7550) sub' (by decide)
  · exact good_sound (a := 769) (b := 7422) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3665) (b := 4526) sub' (by decide)
  · exact good_sound (a := 2625) (b := 5566) sub' (by decide)
  · exact node_19 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 13, (∀ w ∈ m v, w < 13 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 13, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29981

theorem PEqualNP.Outside.L_lib_29981 : let N : List (List ℕ) := [[2, 9], [7, 8], [3, 10], [4, 5], [5, 11], [6, 12], [0, 1], [0, 2, 8], [0, 2], [2, 3], [3, 4], [5, 6], [1, 6]]
∀ M : List (List ℕ), M.length = 13 →
  (∀ v : ℕ, v < 13 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 13 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29981.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
