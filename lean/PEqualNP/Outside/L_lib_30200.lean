import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30200

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 14], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 12 ∧ q 0 = 13 ∧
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
  a.testBit 12 && b.testBit 13 && closed g a && closed g b &&
    (List.range 15).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 15, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 12 < 15) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 15) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(5, [0, 84, 1, 84, 18, 0, 0, 22, 33, 85, 84, 84, 83, 84, 84]), (11, [86, 87, 2, 87, 0, 0, 88, 86, 86, 89, 87, 0, 15, 87, 87]), (3, [90, 91, 3, 0, 0, 8, 92, 90, 90, 93, 91, 0, 13, 91, 91]), (9, [94, 0, 0, 4, 95, 94, 96, 94, 94, 0, 7, 97, 94, 98, 98]), (6, [0, 99, 100, 5, 101, 102, 0, 103, 104, 105, 106, 107, 108, 0, 109]), (2, [110, 111, 0, 0, 0, 112, 113, 110, 110, 110, 111, 114, 6, 111, 111]), (4, [115, 115, 116, 115, 0, 0, 117, 115, 115, 115, 115, 115, 0, 115, 115]), (10, [118, 119, 0, 0, 120, 118, 121, 118, 118, 122, 0, 123, 118, 119, 119]), (9, [94, 0, 0, 9, 95, 94, 96, 94, 94, 0, 12, 124, 94, 98, 98]), (6, [0, 99, 100, 10, 101, 102, 0, 103, 104, 105, 106, 125, 108, 0, 109]), (2, [126, 127, 0, 0, 0, 112, 128, 126, 126, 126, 127, 129, 11, 127, 127]), (4, [115, 115, 130, 115, 0, 0, 117, 115, 115, 115, 115, 115, 0, 115, 115]), (10, [118, 119, 0, 0, 120, 118, 121, 118, 118, 122, 0, 131, 118, 119, 119]), (6, [0, 132, 100, 133, 101, 102, 0, 103, 104, 134, 135, 14, 108, 0, 136]), (2, [137, 137, 0, 0, 0, 138, 139, 137, 137, 137, 137, 139, 139, 137, 137]), (6, [0, 140, 100, 141, 142, 16, 0, 103, 104, 143, 144, 145, 108, 0, 146]), (4, [147, 147, 147, 147, 0, 0, 17, 147, 147, 147, 147, 147, 0, 147, 147]), (9, [148, 0, 0, 149, 150, 151, 152, 148, 148, 0, 153, 154, 151, 148, 148]), (11, [155, 155, 155, 155, 0, 0, 156, 155, 155, 155, 155, 0, 19, 155, 155]), (2, [157, 157, 0, 0, 0, 20, 158, 157, 157, 157, 157, 159, 160, 157, 157]), (6, [0, 161, 100, 162, 142, 21, 0, 103, 104, 163, 164, 145, 108, 0, 165]), (4, [147, 147, 147, 147, 0, 0, 166, 147, 147, 147, 147, 147, 0, 147, 147]), (0, [0, 0, 167, 23, 168, 26, 169, 0, 170, 171, 28, 31, 172, 173, 173]), (2, [24, 174, 0, 0, 0, 175, 176, 177, 178, 179, 174, 180, 25, 174, 174]), (6, [0, 181, 100, 110, 182, 183, 0, 184, 104, 185, 186, 137, 108, 0, 187]), (4, [188, 189, 189, 190, 0, 0, 191, 192, 193, 194, 189, 190, 0, 189, 189]), (4, [27, 195, 195, 195, 0, 0, 196, 197, 198, 199, 195, 195, 0, 195, 195]), (6, [0, 200, 100, 201, 142, 147, 0, 202, 104, 203, 204, 205, 108, 0, 206]), (1, [207, 0, 0, 208, 29, 209, 210, 211, 212, 213, 0, 214, 30, 215, 215]), (2, [216, 217, 0, 0, 0, 218, 219, 220, 221, 222, 216, 223, 224, 217, 217]), (4, [225, 226, 226, 225, 0, 0, 227, 228, 229, 230, 225, 225, 0, 226, 226]), (3, [231, 232, 232, 0, 0, 233, 234, 235, 236, 237, 232, 0, 32, 232, 232])]
private def br_1 : List (Nat × List Nat) := [(4, [238, 239, 239, 239, 0, 0, 240, 241, 242, 243, 239, 238, 0, 239, 239]), (11, [244, 87, 34, 87, 0, 0, 88, 244, 49, 89, 87, 0, 78, 87, 87]), (3, [245, 91, 35, 0, 0, 39, 92, 245, 43, 93, 91, 0, 47, 91, 91]), (7, [246, 0, 247, 36, 248, 246, 249, 0, 0, 37, 38, 250, 246, 251, 251]), (10, [252, 253, 0, 0, 254, 255, 256, 252, 257, 258, 0, 259, 255, 253, 253]), (8, [260, 261, 0, 261, 262, 263, 264, 260, 0, 0, 261, 265, 263, 261, 261]), (1, [266, 0, 0, 267, 268, 269, 270, 266, 271, 272, 0, 273, 269, 274, 274]), (7, [246, 0, 247, 40, 248, 246, 249, 0, 0, 41, 42, 275, 246, 251, 251]), (10, [252, 276, 0, 0, 254, 255, 277, 252, 278, 279, 0, 280, 255, 276, 276]), (8, [260, 261, 0, 261, 262, 263, 264, 260, 0, 0, 261, 261, 263, 261, 261]), (1, [266, 0, 0, 267, 268, 269, 270, 266, 281, 272, 0, 282, 269, 274, 274]), (7, [283, 0, 284, 44, 285, 283, 286, 0, 0, 45, 46, 287, 283, 251, 251]), (10, [252, 288, 0, 0, 254, 255, 289, 252, 290, 291, 0, 280, 255, 288, 288]), (8, [260, 292, 0, 292, 262, 263, 264, 260, 0, 0, 292, 261, 263, 292, 292]), (1, [266, 0, 0, 293, 268, 269, 270, 266, 294, 272, 0, 282, 269, 274, 274]), (6, [0, 132, 100, 133, 101, 102, 0, 103, 104, 134, 135, 48, 108, 0, 136]), (2, [137, 137, 0, 0, 0, 138, 139, 137, 137, 137, 137, 139, 139, 137, 137]), (3, [245, 91, 50, 0, 0, 54, 92, 245, 65, 93, 91, 0, 76, 91, 91]), (7, [283, 0, 295, 51, 285, 283, 286, 0, 0, 52, 53, 250, 283, 251, 251]), (10, [252, 253, 0, 0, 296, 297, 256, 252, 257, 258, 0, 298, 297, 253, 253]), (8, [299, 300, 0, 300, 301, 302, 303, 299, 0, 0, 300, 265, 302, 300, 300]), (1, [266, 0, 0, 304, 305, 306, 270, 266, 271, 272, 0, 307, 306, 274, 274]), (7, [283, 0, 295, 55, 285, 283, 286, 0, 0, 58, 62, 275, 283, 251, 251]), (6, [0, 308, 309, 56, 101, 102, 0, 103, 104, 310, 311, 125, 108, 0, 312]), (2, [126, 313, 0, 0, 0, 314, 315, 126, 316, 317, 313, 318, 57, 313, 313]), (4, [319, 320, 320, 190, 0, 0, 321, 319, 322, 323, 320, 324, 0, 320, 320]), (9, [325, 0, 0, 59, 326, 325, 327, 325, 60, 0, 61, 328, 325, 329, 329]), (6, [0, 330, 309, 331, 101, 102, 0, 103, 332, 105, 333, 125, 108, 0, 334]), (6, [0, 335, 336, 337, 101, 102, 0, 338, 339, 339, 340, 341, 108, 0, 342]), (6, [0, 343, 309, 344, 101, 102, 0, 103, 332, 105, 344, 125, 108, 0, 345]), (10, [346, 119, 0, 0, 347, 346, 121, 346, 63, 122, 0, 348, 346, 119, 119]), (6, [0, 349, 350, 351, 101, 102, 0, 103, 104, 352, 64, 353, 108, 0, 354])]
private def br_2 : List (Nat × List Nat) := [(9, [340, 0, 0, 333, 355, 356, 344, 340, 340, 0, 344, 357, 344, 340, 340]), (7, [283, 0, 295, 66, 285, 283, 286, 0, 0, 69, 73, 287, 283, 251, 251]), (6, [0, 308, 309, 67, 101, 102, 0, 103, 104, 310, 311, 107, 108, 0, 312]), (2, [110, 358, 0, 0, 0, 314, 359, 110, 360, 361, 358, 362, 68, 358, 358]), (4, [201, 363, 363, 190, 0, 0, 364, 201, 365, 366, 363, 190, 0, 363, 363]), (9, [325, 0, 0, 70, 326, 325, 327, 325, 71, 0, 72, 367, 325, 329, 329]), (6, [0, 330, 309, 368, 101, 102, 0, 103, 332, 105, 333, 107, 108, 0, 334]), (6, [0, 369, 309, 370, 101, 102, 0, 338, 339, 339, 371, 107, 108, 0, 372]), (6, [0, 343, 309, 373, 101, 102, 0, 103, 332, 105, 373, 107, 108, 0, 345]), (10, [346, 119, 0, 0, 347, 346, 121, 346, 74, 122, 0, 374, 346, 119, 119]), (6, [0, 349, 309, 375, 101, 102, 0, 103, 104, 352, 75, 107, 108, 0, 354]), (9, [371, 0, 0, 333, 355, 356, 373, 371, 371, 0, 373, 376, 373, 371, 371]), (6, [0, 132, 309, 133, 101, 102, 0, 103, 104, 134, 135, 77, 108, 0, 136]), (2, [137, 137, 0, 0, 0, 138, 377, 137, 137, 137, 137, 377, 377, 137, 137]), (6, [0, 140, 100, 141, 142, 79, 0, 103, 104, 143, 144, 145, 108, 0, 146]), (4, [147, 147, 147, 147, 0, 0, 80, 147, 147, 147, 147, 147, 0, 147, 147]), (2, [183, 183, 0, 0, 0, 166, 81, 183, 183, 183, 183, 378, 166, 183, 183]), (7, [379, 0, 380, 359, 381, 382, 383, 0, 0, 82, 384, 385, 382, 379, 379]), (9, [148, 0, 0, 113, 386, 387, 388, 148, 148, 0, 389, 154, 387, 148, 148]), (4, [390, 390, 390, 390, 0, 0, 391, 390, 390, 390, 390, 390, 0, 390, 390])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2]

private def lf_0 : List (Nat × Nat) := [(4565, 27690), (4565, 28202), (4148, 28555), (4533, 27658), (4533, 27722), (4533, 28170), (4148, 26507), (4533, 25610), (4533, 25674), (4533, 26122), (5025, 27662), (5041, 27662), (5089, 27662), (7073, 25614), (4140, 25473), (4182, 27561), (4180, 28587), (4208, 28559), (4192, 28559), (4564, 27691), (4436, 27819), (4692, 27819), (5204, 27561), (6240, 26511), (4160, 28607), (20566, 11177), (4216, 26503), (5049, 25606), (5081, 25638), (5049, 25670), (5049, 27654), (4132, 28571)]
private def lf_1 : List (Nat × Nat) := [(7081, 25622), (4132, 28635), (6049, 26638), (4525, 25602), (6065, 26638), (4525, 25666), (4525, 26114), (8097, 24590), (7121, 25646), (6224, 26543), (4200, 26503), (5033, 25606), (5033, 25670), (5033, 27654), (5033, 25622), (8145, 24622), (5194, 25525), (4168, 26551), (5706, 25013), (5192, 25527), (21578, 9141), (6240, 26503), (6224, 26535), (6212, 26555), (7242, 25525), (6216, 26551), (4176, 28591), (7754, 25013), (7240, 25527), (6208, 26559), (23626, 9141), (4192, 28575)]
private def lf_2 : List (Nat × Nat) := [(4192, 25473), (7081, 25686), (6188, 25553), (5025, 27742), (4148, 25537), (8105, 24662), (7073, 25694), (4144, 28559), (4144, 28623), (4144, 26503), (4144, 26567), (6597, 25658), (4549, 27706), (5210, 25509), (4184, 26535), (5722, 24997), (5208, 25511), (21594, 9125), (4517, 27738), (4181, 28586), (4177, 28590), (4278, 24641), (4437, 27818), (4693, 27818), (4161, 28606), (4278, 24577), (4153, 25606), (4185, 26534), (4153, 25670), (4153, 26502), (4153, 26374), (4153, 26118)]
private def lf_3 : List (Nat × Nat) := [(4185, 28582), (5242, 25477), (4208, 26503), (4192, 26503), (4310, 26665), (5754, 24965), (5240, 25479), (21626, 9093), (4262, 26649), (6185, 25622), (4517, 27674), (6185, 25686), (6185, 26518), (6185, 26390), (6185, 26134), (4129, 27678), (4129, 27742), (4129, 28574), (4129, 28446), (4129, 28190), (7274, 25493), (6248, 26519), (4310, 24609), (7786, 24981), (7272, 25495), (6240, 26527), (23658, 9109), (4532, 24579), (5205, 27562), (5205, 25506), (4533, 24642), (5173, 25474)]
private def lf_4 : List (Nat × Nat) := [(5173, 25346), (4533, 25090), (5205, 27554), (4533, 24578), (4274, 25605), (5177, 24582), (5209, 25510), (5177, 24646), (5177, 25478), (5177, 25350), (5177, 25094), (5209, 27558), (5189, 25522), (4258, 27677), (7209, 24598), (7209, 24662), (7209, 25494), (7209, 25366), (7209, 25110), (4532, 25611), (6177, 25614), (6225, 26542), (6177, 25678), (6177, 26510), (6177, 26382), (6177, 26126), (4270, 26641), (6177, 25630), (6177, 25694), (6177, 26526), (6177, 26398), (6177, 26142)]
private def lf_5 : List (Nat × Nat) := [(4404, 27787), (4404, 25739), (4257, 27662), (4309, 28458), (4273, 27662), (4321, 27662), (6305, 25614), (4396, 24705), (4396, 25731), (4269, 25602), (5938, 26765), (5922, 26765), (4269, 25666), (4269, 26370), (4269, 26114), (7970, 24717), (4513, 27662), (4821, 27946), (4529, 27662), (4384, 28303), (4577, 27662), (6561, 25614), (4396, 24707), (5333, 27434), (4914, 27789), (4898, 27789), (4525, 24642), (5293, 25346), (4525, 25090), (6946, 25741), (4525, 24578), (6353, 26414)]
private def lf_6 : List (Nat × Nat) := [(4265, 25602), (4265, 25666), (4265, 26370), (4265, 26114), (4313, 28450), (5289, 25346), (5333, 27426), (4257, 28430), (4277, 26378), (4273, 28430), (4321, 28430), (6305, 26382), (4281, 25602), (4281, 25666), (4281, 26370), (4281, 26114), (4789, 25866), (5301, 25354), (5301, 25346), (4277, 28426), (5938, 24717), (5922, 24717), (4269, 28418), (4513, 25614), (4789, 27914), (4529, 25614), (4384, 26255), (4577, 25614), (5301, 27402), (4914, 25741), (4898, 25741), (5293, 27394)]
private def lf_7 : List (Nat × Nat) := [(4182, 26793), (4212, 28555), (4694, 26793), (5204, 26793), (20566, 10409), (4265, 25606), (4313, 26406), (4265, 25670), (4265, 26374), (4265, 26118), (4265, 28422), (4200, 26519), (4265, 25622), (4265, 25686), (4265, 26390), (4265, 26134), (4265, 28438), (4769, 27918), (4785, 27918), (4833, 27918), (6865, 25902), (4396, 25217), (4214, 27529), (6984, 25783), (4436, 28331), (5236, 27529), (20598, 11145), (4206, 25473), (4204, 25473), (4200, 25473), (5056, 27711), (4928, 27839)]
private def lf_8 : List (Nat × Nat) := [(5224, 25473), (6240, 25473), (20590, 9089), (4214, 28553), (8008, 24759), (20598, 12169), (5281, 27406), (5297, 27406), (7377, 25390), (4182, 27817), (4204, 26499), (4200, 26499), (4694, 27817), (6240, 26499), (20566, 11433), (5968, 26799), (5204, 25505), (5224, 27521), (4281, 25606), (4281, 25670), (4281, 26374), (4281, 26118), (4281, 28422), (6313, 25622), (6313, 25686), (6313, 26390), (6313, 26134), (6817, 25870), (4936, 25783), (4214, 25473), (4216, 25473), (5236, 25473)]
private def lf_9 : List (Nat × Nat) := [(20598, 9089), (5960, 24759), (7329, 25358), (4216, 26499), (5236, 27521), (6468, 25787), (6565, 25690), (4192, 24705), (5946, 24773), (4273, 25670), (4257, 27742), (4404, 24769), (5305, 24646), (6305, 25694), (5041, 25670), (4769, 27742), (4404, 25281), (6073, 24646), (4128, 28575), (4128, 28639)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 84 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (15, [])
      decide (v < 15 ∧ (g v).length < 3) && (List.range 15).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 84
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

private def g_s1 : Graph := extend g_0 5 2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 11 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 4 15 (extend g_s1 11 12) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4148) (b := 28555) sub' (by decide)
  · exact good_sound (a := 4533) (b := 27658) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 4533) (b := 27658) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4533) (b := 27722) sub' (by decide)
  · exact good_sound (a := 4148) (b := 28555) sub' (by decide)
  · exact good_sound (a := 4148) (b := 28555) sub' (by decide)
  · exact good_sound (a := 4533) (b := 28170) sub' (by decide)
  · exact good_sound (a := 4533) (b := 27658) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 4 15 _ sub' cert_1
  · exact good_sound (a := 4533) (b := 27658) sub' (by decide)
  · exact good_sound (a := 4533) (b := 27658) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 5 18 (extend g_0 5 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 22 (extend g_0 5 7) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 5 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 34 (extend g_s2 11 2) = true := by
  decide +kernel

private def g_s3 : Graph := extend g_s2 11 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 3 50 (extend g_s3 3 2) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 5 54 (extend g_s3 3 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 5 65 (extend g_s3 3 8) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 76 (extend g_s3 3 12) = true := by
  decide +kernel

private theorem node_3 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4404) (b := 25739) sub' (by decide)
  · exact good_sound (a := 4533) (b := 25610) sub' (by decide)
  · exact sound deg 3 50 _ sub' cert_5
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 5 54 _ sub' cert_6
  · exact good_sound (a := 4533) (b := 25674) sub' (by decide)
  · exact good_sound (a := 4404) (b := 25739) sub' (by decide)
  · exact sound deg 5 65 _ sub' cert_7
  · exact good_sound (a := 4533) (b := 26122) sub' (by decide)
  · exact good_sound (a := 4533) (b := 25610) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 3 76 _ sub' cert_8
  · exact good_sound (a := 4533) (b := 25610) sub' (by decide)
  · exact good_sound (a := 4533) (b := 25610) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 6 78 (extend g_s2 11 12) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 11 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4404) (b := 27787) sub' (by decide)
  · exact good_sound (a := 4533) (b := 27658) sub' (by decide)
  · exact sound deg 4 34 _ sub' cert_4
  · exact good_sound (a := 4533) (b := 27658) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 4533) (b := 27722) sub' (by decide)
  · exact good_sound (a := 4404) (b := 27787) sub' (by decide)
  · exact node_3 deg sub'
  · exact good_sound (a := 4533) (b := 28170) sub' (by decide)
  · exact good_sound (a := 4533) (b := 27658) sub' (by decide)
  · exact absurd rfl hne
  · exact sound deg 6 78 _ sub' cert_9
  · exact good_sound (a := 4533) (b := 27658) sub' (by decide)
  · exact good_sound (a := 4533) (b := 27658) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 2 83 (extend g_0 5 12) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 15, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 4565) (b := 27690) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 4565) (b := 27690) sub' (by decide)
  · exact sound deg 5 18 _ sub' cert_2
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 4 22 _ sub' cert_3
  · exact node_2 deg sub'
  · exact good_sound (a := 4565) (b := 28202) sub' (by decide)
  · exact good_sound (a := 4565) (b := 27690) sub' (by decide)
  · exact good_sound (a := 4565) (b := 27690) sub' (by decide)
  · exact sound deg 2 83 _ sub' cert_10
  · exact good_sound (a := 4565) (b := 27690) sub' (by decide)
  · exact good_sound (a := 4565) (b := 27690) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 15, (∀ w ∈ m v, w < 15 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 15, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30200

theorem PEqualNP.Outside.L_lib_30200 : let N : List (List ℕ) := [[1, 7], [2, 10], [3, 4], [4, 11], [5, 12], [0, 6], [0, 13], [1, 8], [2, 9], [1, 2], [2, 3], [4, 5], [5, 6], [0, 14], [0, 1]]
∀ M : List (List ℕ), M.length = 15 →
  (∀ v : ℕ, v < 15 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 15 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 12 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30200.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
