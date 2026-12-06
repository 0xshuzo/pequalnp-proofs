import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30201

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 13], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 5 ∧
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
  a.testBit 1 && b.testBit 5 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 1 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 5 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(11, [1, 83, 79, 83, 0, 0, 84, 80, 81, 85, 83, 0, 86, 87, 88]), (5, [0, 2, 89, 90, 91, 0, 0, 92, 93, 94, 95, 96, 97, 98, 78]), (6, [0, 3, 99, 38, 100, 101, 0, 102, 103, 104, 52, 67, 105, 106, 0]), (14, [0, 0, 107, 4, 108, 109, 109, 110, 111, 112, 14, 20, 113, 114, 0]), (10, [115, 116, 0, 0, 117, 5, 118, 119, 120, 121, 0, 122, 123, 124, 125]), (1, [126, 0, 0, 6, 127, 10, 128, 129, 130, 131, 0, 132, 133, 134, 135]), (2, [136, 137, 0, 0, 0, 138, 7, 139, 140, 141, 142, 143, 8, 9, 144]), (13, [145, 146, 146, 147, 146, 0, 0, 148, 149, 150, 151, 152, 146, 0, 153]), (4, [154, 155, 155, 156, 0, 0, 157, 158, 159, 160, 161, 162, 0, 163, 164]), (12, [165, 166, 166, 167, 166, 0, 168, 169, 170, 171, 172, 173, 0, 0, 174]), (2, [136, 137, 0, 0, 0, 175, 11, 139, 140, 141, 142, 143, 12, 13, 176]), (13, [145, 146, 146, 177, 146, 0, 0, 148, 149, 150, 151, 178, 146, 0, 179]), (4, [154, 155, 155, 180, 0, 0, 181, 158, 159, 160, 161, 182, 0, 183, 184]), (12, [165, 166, 166, 185, 166, 0, 186, 169, 170, 171, 172, 187, 0, 0, 188]), (1, [189, 0, 0, 190, 127, 15, 128, 191, 192, 193, 0, 194, 133, 134, 135]), (2, [195, 196, 0, 0, 0, 175, 16, 197, 198, 199, 17, 200, 18, 19, 176]), (13, [201, 202, 202, 177, 202, 0, 0, 203, 204, 205, 177, 178, 202, 0, 179]), (9, [206, 0, 0, 207, 208, 206, 206, 206, 206, 0, 209, 210, 211, 212, 206]), (4, [213, 214, 214, 180, 0, 0, 181, 215, 216, 217, 180, 182, 0, 183, 184]), (12, [218, 219, 219, 185, 219, 0, 186, 220, 221, 222, 185, 187, 0, 0, 188]), (10, [223, 116, 0, 0, 117, 21, 118, 224, 225, 121, 0, 37, 123, 124, 125]), (3, [226, 227, 227, 0, 0, 22, 228, 229, 230, 231, 232, 0, 233, 234, 235]), (1, [236, 0, 0, 23, 127, 30, 128, 237, 238, 131, 0, 239, 133, 134, 135]), (13, [240, 241, 241, 241, 241, 0, 0, 242, 243, 244, 245, 24, 241, 0, 27]), (2, [246, 247, 0, 0, 0, 138, 152, 248, 249, 250, 251, 252, 25, 26, 253]), (4, [254, 255, 255, 256, 0, 0, 257, 258, 259, 260, 261, 162, 0, 163, 262]), (12, [263, 264, 264, 264, 264, 0, 265, 266, 267, 268, 269, 173, 0, 0, 270]), (2, [246, 247, 0, 0, 0, 138, 153, 248, 249, 250, 251, 252, 28, 29, 253]), (4, [254, 255, 255, 256, 0, 0, 271, 258, 259, 260, 261, 162, 0, 163, 164]), (12, [263, 264, 264, 264, 264, 0, 272, 266, 267, 268, 269, 173, 0, 0, 174]), (13, [240, 241, 241, 241, 241, 0, 0, 242, 243, 244, 245, 31, 241, 0, 34]), (2, [246, 247, 0, 0, 0, 175, 178, 248, 249, 250, 251, 273, 32, 33, 274])]
private def br_1 : List (Nat × List Nat) := [(4, [254, 255, 255, 256, 0, 0, 275, 258, 259, 260, 261, 182, 0, 183, 276]), (12, [263, 264, 264, 264, 264, 0, 277, 266, 267, 268, 269, 187, 0, 0, 278]), (2, [246, 247, 0, 0, 0, 175, 179, 248, 249, 250, 251, 273, 35, 36, 274]), (4, [254, 255, 255, 256, 0, 0, 279, 258, 259, 260, 261, 182, 0, 183, 184]), (12, [263, 264, 264, 264, 264, 0, 280, 266, 267, 268, 269, 187, 0, 0, 188]), (3, [226, 227, 227, 0, 0, 281, 228, 229, 230, 231, 232, 0, 233, 234, 235]), (10, [282, 116, 0, 0, 283, 39, 284, 285, 286, 121, 0, 287, 288, 289, 125]), (1, [290, 0, 0, 40, 291, 46, 292, 293, 294, 131, 0, 295, 296, 297, 135]), (13, [298, 299, 299, 41, 299, 0, 0, 300, 301, 302, 303, 45, 299, 0, 304]), (14, [0, 0, 305, 42, 108, 306, 306, 307, 308, 309, 310, 241, 113, 114, 0]), (2, [136, 137, 0, 0, 0, 147, 147, 139, 140, 141, 142, 143, 43, 44, 311]), (4, [154, 155, 155, 156, 0, 0, 157, 158, 159, 160, 161, 162, 0, 312, 313]), (12, [165, 166, 166, 167, 166, 0, 168, 169, 170, 171, 172, 173, 0, 0, 314]), (2, [315, 316, 0, 0, 0, 138, 152, 317, 318, 319, 320, 321, 322, 323, 311]), (13, [298, 299, 299, 47, 299, 0, 0, 300, 301, 302, 303, 51, 299, 0, 304]), (14, [0, 0, 107, 48, 108, 306, 306, 110, 111, 112, 310, 241, 113, 114, 0]), (2, [136, 137, 0, 0, 0, 177, 177, 139, 140, 141, 142, 143, 49, 50, 311]), (4, [154, 155, 155, 180, 0, 0, 181, 158, 159, 160, 161, 182, 0, 324, 313]), (12, [165, 166, 166, 185, 166, 0, 186, 169, 170, 171, 172, 187, 0, 0, 314]), (2, [315, 316, 0, 0, 0, 175, 178, 317, 318, 319, 320, 321, 322, 323, 311]), (1, [325, 0, 0, 326, 291, 53, 292, 327, 328, 193, 0, 329, 296, 297, 330]), (13, [331, 332, 332, 54, 332, 0, 0, 333, 334, 335, 60, 65, 332, 0, 336]), (14, [0, 0, 107, 55, 108, 306, 306, 110, 111, 112, 56, 241, 113, 114, 0]), (10, [115, 116, 0, 0, 337, 338, 338, 119, 120, 121, 0, 339, 340, 341, 125]), (2, [195, 196, 0, 0, 0, 177, 177, 197, 198, 199, 57, 200, 58, 59, 342]), (9, [206, 0, 0, 207, 207, 206, 206, 206, 206, 0, 343, 207, 207, 207, 206]), (4, [213, 214, 214, 180, 0, 0, 181, 215, 216, 217, 180, 182, 0, 324, 344]), (12, [218, 219, 219, 185, 219, 0, 186, 220, 221, 222, 185, 187, 0, 0, 345]), (14, [0, 0, 107, 151, 108, 346, 346, 110, 111, 112, 61, 245, 113, 114, 0]), (2, [195, 196, 0, 0, 0, 177, 177, 197, 198, 199, 62, 200, 63, 64, 342]), (9, [206, 0, 0, 207, 208, 206, 206, 206, 206, 0, 343, 210, 211, 212, 206]), (4, [213, 214, 214, 180, 0, 0, 181, 215, 216, 217, 180, 182, 0, 324, 344])]
private def br_2 : List (Nat × List Nat) := [(12, [218, 219, 219, 185, 219, 0, 186, 220, 221, 222, 185, 187, 0, 0, 345]), (2, [347, 348, 0, 0, 0, 175, 178, 349, 350, 351, 66, 352, 353, 354, 342]), (9, [206, 0, 0, 207, 210, 206, 206, 206, 206, 0, 343, 210, 210, 210, 206]), (3, [355, 356, 356, 0, 0, 68, 357, 358, 359, 360, 361, 0, 362, 363, 364]), (10, [365, 116, 0, 0, 281, 69, 284, 366, 367, 121, 0, 281, 288, 289, 125]), (13, [368, 369, 369, 369, 369, 0, 0, 370, 371, 372, 373, 70, 369, 0, 374]), (14, [0, 0, 107, 375, 108, 376, 376, 110, 111, 112, 377, 71, 113, 114, 0]), (1, [236, 0, 0, 72, 378, 75, 292, 237, 238, 131, 0, 378, 296, 297, 135]), (2, [246, 247, 0, 0, 0, 152, 152, 248, 249, 250, 251, 379, 73, 74, 380]), (4, [254, 255, 255, 256, 0, 0, 381, 258, 259, 260, 261, 162, 0, 382, 383]), (12, [263, 264, 264, 264, 264, 0, 384, 266, 267, 268, 269, 173, 0, 0, 385]), (2, [246, 247, 0, 0, 0, 178, 178, 248, 249, 250, 251, 386, 76, 77, 380]), (4, [254, 255, 255, 256, 0, 0, 387, 258, 259, 260, 261, 182, 0, 388, 383]), (12, [263, 264, 264, 264, 264, 0, 389, 266, 267, 268, 269, 187, 0, 0, 385]), (14, [0, 0, 107, 390, 108, 391, 109, 110, 111, 112, 392, 393, 113, 114, 0]), (9, [394, 0, 0, 395, 396, 394, 394, 394, 394, 0, 343, 397, 398, 399, 394]), (0, [0, 0, 400, 401, 402, 403, 404, 0, 405, 406, 407, 408, 409, 410, 404]), (7, [411, 0, 412, 413, 414, 411, 415, 0, 0, 82, 416, 417, 418, 419, 415]), (9, [420, 0, 0, 395, 421, 420, 422, 420, 420, 0, 343, 397, 423, 424, 422])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(3082, 29685), (19530, 13237), (3594, 29173), (31818, 949), (27722, 5045), (19466, 13301), (3083, 12340), (12375, 2088), (2063, 12336), (3083, 13236), (3083, 13108), (3083, 12852), (12375, 3112), (12383, 2080), (2063, 12320), (2063, 8224), (3083, 12404), (2063, 12400), (2063, 96), (3083, 13300), (3083, 13172), (3083, 12916), (2063, 12384), (2063, 8288), (3083, 28788), (2063, 28784), (2063, 16480), (3083, 29684), (3083, 29556), (3083, 29300), (2063, 28768), (2063, 24672)]
private def lf_1 : List (Nat × Nat) := [(1027, 30840), (1026, 31741), (13394, 2989), (1090, 15293), (1154, 30840), (1794, 30840), (1538, 31229), (3075, 28792), (13378, 3005), (9282, 7101), (17410, 15357), (3, 30840), (12370, 2989), (66, 15293), (130, 30840), (770, 30840), (514, 31229), (2051, 28792), (12354, 3005), (8258, 7101), (16386, 15357), (7, 30840), (6, 30840), (12378, 933), (134, 30840), (262, 30840), (518, 30840), (1030, 30840), (2055, 28792), (12378, 17317), (12311, 18536), (12310, 18536)]
private def lf_2 : List (Nat × Nat) := [(12314, 17381), (12438, 18536), (12566, 18536), (12822, 18536), (13334, 18536), (14362, 17381), (28698, 997), (23, 18536), (22, 18536), (26, 29669), (90, 13221), (150, 18536), (278, 18536), (534, 18536), (1046, 18536), (2074, 29669), (8282, 5029), (16410, 13285), (4119, 18536), (4118, 18536), (4122, 25573), (4186, 9125), (4246, 18536), (4374, 18536), (4630, 18536), (5142, 18536), (6170, 25573), (20506, 9189), (13402, 933), (13402, 17317), (13338, 17381), (15386, 17381)]
private def lf_3 : List (Nat × Nat) := [(29722, 997), (1050, 29669), (1114, 13221), (3098, 29669), (9306, 5029), (17434, 13285), (5146, 25573), (5210, 9125), (7194, 25573), (21530, 9189), (3, 31868), (2059, 29812), (130, 31868), (770, 31868), (514, 32253), (2051, 29820), (7, 31864), (6, 31864), (134, 31864), (262, 31864), (518, 31864), (2055, 29816), (12311, 19560), (12310, 19560), (12438, 19560), (12566, 19560), (12822, 19560), (1030, 17377), (1030, 31737), (1030, 29681), (12374, 4009), (1030, 31729)]
private def lf_4 : List (Nat × Nat) := [(1030, 29665), (1030, 25569), (23, 19560), (22, 19560), (150, 19560), (278, 19560), (534, 19560), (4119, 19560), (4118, 19560), (4246, 19560), (4374, 19560), (4630, 19560), (1027, 30832), (1154, 30832), (1794, 30832), (15, 30832), (14, 30832), (1098, 13237), (142, 30832), (270, 30832), (526, 30832), (1038, 30832), (13386, 949), (9290, 5045), (17418, 13301), (3, 30832), (130, 30832), (770, 30832), (14418, 941), (12319, 18528), (12318, 18528), (12446, 18528)]
private def lf_5 : List (Nat × Nat) := [(12574, 18528), (12830, 18528), (13342, 18528), (7, 30832), (6, 30832), (134, 30832), (262, 30832), (518, 30832), (1030, 30832), (12378, 2981), (12378, 19365), (31, 18528), (22, 18528), (30, 18528), (90, 15269), (158, 18528), (286, 18528), (542, 18528), (1054, 18528), (16410, 15333), (4127, 18528), (4126, 18528), (4186, 11173), (4254, 18528), (4382, 18528), (4638, 18528), (5150, 18528), (20506, 11237), (90, 31653), (4186, 27557), (13402, 2981), (13402, 19365)]
private def lf_6 : List (Nat × Nat) := [(1114, 15269), (17434, 15333), (5210, 11173), (21530, 11237), (1114, 31653), (5210, 27557), (15442, 941), (1027, 14456), (29778, 2989), (17474, 15293), (1154, 14456), (1794, 14456), (3075, 12408), (29762, 3005), (25666, 7101), (3, 14456), (28754, 2989), (16450, 15293), (130, 14456), (770, 14456), (2051, 12408), (28738, 3005), (24642, 7101), (12311, 2152), (12310, 2152), (12438, 2152), (12566, 2152), (12822, 2152), (13334, 2152), (28694, 2152), (2059, 28788), (12318, 16480)]
private def lf_7 : List (Nat × Nat) := [(2059, 29684), (2059, 29556), (2059, 29300), (12318, 17504), (16390, 14456), (8218, 21477), (16406, 2152), (20502, 2152), (7, 14456), (6, 14456), (134, 14456), (262, 14456), (518, 14456), (1030, 14456), (2055, 12408), (14343, 120), (10247, 4216), (9242, 21477), (3, 15484), (2059, 13428), (130, 15484), (770, 15484), (2051, 13436), (16386, 16381), (12311, 3176), (12310, 3176), (12438, 3176), (12566, 3176), (12822, 3176), (28694, 3176), (2063, 13424), (12318, 1120)]
private def lf_8 : List (Nat × Nat) := [(12318, 3168), (2063, 13408), (2063, 9312), (16390, 15480), (28758, 4009), (16406, 3176), (20502, 3176), (13342, 16480), (7, 15480), (6, 15480), (134, 15480), (262, 15480), (518, 15480), (2055, 13432), (14343, 1144), (10247, 5240), (15, 14448), (14, 14448), (17482, 13237), (142, 14448), (270, 14448), (526, 14448), (1038, 14448), (29770, 949), (25674, 5045), (16398, 14448), (1027, 14448), (1154, 14448), (1794, 14448), (12319, 2144), (12318, 2144), (12446, 2144)]
private def lf_9 : List (Nat × Nat) := [(12574, 2144), (12830, 2144), (13342, 2144), (28702, 2144), (14358, 16488), (14366, 16480), (14366, 17504), (14354, 17389), (28762, 2981), (16390, 14448), (2138, 13221), (10266, 21477), (16414, 2144), (6234, 9125), (20510, 2144), (29786, 2981), (3162, 13221), (11290, 21477), (7258, 9125), (12375, 18472), (12383, 16416), (12375, 19496), (12383, 18464), (2062, 17377), (28758, 2985), (2062, 29681), (28766, 2977), (2062, 29665), (2062, 25569), (3210, 28789), (28758, 2089), (2190, 28785)]
private def lf_10 : List (Nat × Nat) := [(28766, 33), (2190, 16481), (3210, 29557), (3210, 29301), (28758, 3113), (28766, 2081), (2190, 28769), (2190, 24673), (28766, 161), (3850, 28917), (28758, 2217), (2318, 28913), (2318, 16609), (28758, 3241), (28766, 2209), (2318, 28897), (2318, 24801), (28766, 929), (2318, 29425), (2318, 17121), (2318, 29409), (2318, 25313)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 83 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 83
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

private def g_s1 : Graph := extend g_0 11 0

private def g_s2 : Graph := extend g_s1 5 1

private def g_s3 : Graph := extend g_s2 6 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 5 4 (extend g_s3 14 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 14 (extend g_s3 14 10) = true := by
  decide +kernel

private def g_s4 : Graph := extend g_s3 14 11

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 21 (extend g_s4 10 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 37 (extend g_s4 10 11) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 30832) sub' (by decide)
  · exact good_sound (a := 1026) (b := 31741) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 13394) (b := 2989) sub' (by decide)
  · exact sound deg 6 21 _ sub' cert_2
  · exact good_sound (a := 1090) (b := 15293) sub' (by decide)
  · exact good_sound (a := 1154) (b := 30832) sub' (by decide)
  · exact good_sound (a := 1794) (b := 30832) sub' (by decide)
  · exact good_sound (a := 1538) (b := 31229) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 2 37 _ sub' cert_3
  · exact good_sound (a := 13378) (b := 3005) sub' (by decide)
  · exact good_sound (a := 9282) (b := 7101) sub' (by decide)
  · exact good_sound (a := 17410) (b := 15357) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 3083) (b := 28788) sub' (by decide)
  · exact sound deg 5 4 _ sub' cert_0
  · exact good_sound (a := 2063) (b := 28784) sub' (by decide)
  · exact good_sound (a := 2063) (b := 16480) sub' (by decide)
  · exact good_sound (a := 2063) (b := 16480) sub' (by decide)
  · exact good_sound (a := 3083) (b := 29684) sub' (by decide)
  · exact good_sound (a := 3083) (b := 29556) sub' (by decide)
  · exact good_sound (a := 3083) (b := 29300) sub' (by decide)
  · exact sound deg 4 14 _ sub' cert_1
  · exact node_4 deg sub'
  · exact good_sound (a := 2063) (b := 28768) sub' (by decide)
  · exact good_sound (a := 2063) (b := 24672) sub' (by decide)
  · exact absurd rfl hne

private def g_s5 : Graph := extend g_s2 6 3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 39 (extend g_s5 10 5) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 14456) sub' (by decide)
  · exact good_sound (a := 1026) (b := 31741) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 29778) (b := 2989) sub' (by decide)
  · exact sound deg 6 39 _ sub' cert_4
  · exact good_sound (a := 17474) (b := 15293) sub' (by decide)
  · exact good_sound (a := 1154) (b := 14456) sub' (by decide)
  · exact good_sound (a := 1794) (b := 14456) sub' (by decide)
  · exact good_sound (a := 1538) (b := 31229) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3075) (b := 12408) sub' (by decide)
  · exact good_sound (a := 29762) (b := 3005) sub' (by decide)
  · exact good_sound (a := 25666) (b := 7101) sub' (by decide)
  · exact good_sound (a := 17410) (b := 15357) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 52 (extend g_s2 6 10) = true := by
  decide +kernel

private def g_s6 : Graph := extend g_s2 6 11

private def g_s7 : Graph := extend g_s6 3 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 6 69 (extend g_s7 10 5) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 10 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1027) (b := 14448) sub' (by decide)
  · exact good_sound (a := 1026) (b := 31741) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15442) (b := 941) sub' (by decide)
  · exact sound deg 6 69 _ sub' cert_6
  · exact good_sound (a := 17474) (b := 15293) sub' (by decide)
  · exact good_sound (a := 1154) (b := 14448) sub' (by decide)
  · exact good_sound (a := 1794) (b := 14448) sub' (by decide)
  · exact good_sound (a := 1538) (b := 31229) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 15442) (b := 941) sub' (by decide)
  · exact good_sound (a := 29762) (b := 3005) sub' (by decide)
  · exact good_sound (a := 25666) (b := 7101) sub' (by decide)
  · exact good_sound (a := 17410) (b := 15357) sub' (by decide)

private theorem node_6 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15) (b := 14448) sub' (by decide)
  · exact good_sound (a := 14) (b := 14448) sub' (by decide)
  · exact good_sound (a := 14) (b := 14448) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 17482) (b := 13237) sub' (by decide)
  · exact good_sound (a := 142) (b := 14448) sub' (by decide)
  · exact good_sound (a := 270) (b := 14448) sub' (by decide)
  · exact good_sound (a := 526) (b := 14448) sub' (by decide)
  · exact good_sound (a := 1038) (b := 14448) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 29770) (b := 949) sub' (by decide)
  · exact good_sound (a := 25674) (b := 5045) sub' (by decide)
  · exact good_sound (a := 16398) (b := 14448) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 6 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 3083) (b := 12404) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 2063) (b := 12400) sub' (by decide)
  · exact good_sound (a := 2063) (b := 96) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3083) (b := 13300) sub' (by decide)
  · exact good_sound (a := 3083) (b := 13172) sub' (by decide)
  · exact good_sound (a := 3083) (b := 12916) sub' (by decide)
  · exact sound deg 6 52 _ sub' cert_5
  · exact node_6 deg sub'
  · exact good_sound (a := 2063) (b := 12384) sub' (by decide)
  · exact good_sound (a := 2063) (b := 8288) sub' (by decide)
  · exact absurd (by decide) hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 78 (extend g_s1 5 14) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact node_2 deg sub'
  · exact good_sound (a := 3083) (b := 12340) sub' (by decide)
  · exact good_sound (a := 12375) (b := 2088) sub' (by decide)
  · exact good_sound (a := 2063) (b := 12336) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3083) (b := 13236) sub' (by decide)
  · exact good_sound (a := 3083) (b := 13108) sub' (by decide)
  · exact good_sound (a := 3083) (b := 12852) sub' (by decide)
  · exact good_sound (a := 12375) (b := 3112) sub' (by decide)
  · exact good_sound (a := 12383) (b := 2080) sub' (by decide)
  · exact good_sound (a := 2063) (b := 12320) sub' (by decide)
  · exact good_sound (a := 2063) (b := 8224) sub' (by decide)
  · exact sound deg 2 78 _ sub' cert_7

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 79 (extend g_0 11 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 2 80 (extend g_0 11 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 3 81 (extend g_0 11 8) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact good_sound (a := 3082) (b := 29685) sub' (by decide)
  · exact sound deg 2 79 _ sub' cert_8
  · exact good_sound (a := 3082) (b := 29685) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 19530) (b := 13237) sub' (by decide)
  · exact sound deg 2 80 _ sub' cert_9
  · exact sound deg 3 81 _ sub' cert_10
  · exact good_sound (a := 3594) (b := 29173) sub' (by decide)
  · exact good_sound (a := 3082) (b := 29685) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 31818) (b := 949) sub' (by decide)
  · exact good_sound (a := 27722) (b := 5045) sub' (by decide)
  · exact good_sound (a := 19466) (b := 13301) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30201

theorem PEqualNP.Outside.L_lib_30201 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 14], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 13], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30201.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
