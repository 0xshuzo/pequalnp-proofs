import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30305

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 13], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 0 ∧ q 0 = 8 ∧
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
  a.testBit 0 && b.testBit 8 && closed g a && closed g b &&
    (List.range 14).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 14, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 0 < 14) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 8 < 14) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(12, [1, 18, 103, 39, 103, 0, 0, 104, 103, 50, 64, 103, 0, 74]), (7, [105, 0, 106, 107, 108, 109, 2, 0, 0, 110, 111, 112, 113, 17]), (5, [0, 114, 114, 114, 114, 0, 0, 3, 114, 114, 114, 114, 114, 115]), (0, [0, 0, 116, 117, 118, 119, 120, 0, 4, 121, 122, 123, 124, 125]), (3, [126, 126, 127, 0, 0, 0, 128, 5, 127, 126, 126, 127, 129, 130]), (10, [131, 131, 0, 0, 132, 133, 134, 6, 135, 131, 0, 136, 137, 138]), (4, [7, 139, 140, 140, 0, 0, 12, 141, 140, 139, 139, 140, 0, 142]), (9, [143, 143, 0, 8, 144, 145, 146, 10, 147, 0, 0, 148, 149, 150]), (13, [0, 0, 151, 152, 151, 153, 151, 154, 151, 9, 155, 151, 151, 0]), (1, [156, 0, 0, 157, 158, 159, 160, 161, 162, 0, 163, 164, 165, 166]), (13, [0, 0, 167, 167, 167, 167, 167, 168, 167, 11, 169, 167, 167, 0]), (1, [156, 0, 0, 157, 158, 159, 160, 161, 162, 0, 163, 164, 165, 166]), (9, [143, 143, 0, 13, 170, 145, 146, 15, 147, 0, 0, 171, 149, 150]), (13, [0, 0, 151, 152, 151, 153, 151, 154, 151, 14, 155, 151, 151, 0]), (1, [156, 0, 0, 157, 172, 159, 160, 161, 162, 0, 163, 173, 165, 166]), (13, [0, 0, 167, 167, 167, 167, 167, 168, 167, 16, 169, 167, 167, 0]), (1, [156, 0, 0, 157, 172, 159, 160, 161, 162, 0, 163, 173, 165, 166]), (6, [0, 174, 175, 174, 175, 174, 0, 176, 175, 174, 174, 175, 175, 0]), (13, [0, 0, 177, 19, 177, 23, 177, 168, 177, 31, 35, 177, 177, 0]), (10, [178, 178, 0, 0, 179, 180, 20, 152, 21, 178, 0, 181, 182, 22]), (7, [105, 0, 183, 107, 184, 109, 185, 0, 0, 186, 187, 188, 189, 190]), (7, [105, 0, 191, 107, 192, 109, 185, 0, 0, 110, 111, 193, 194, 190]), (7, [105, 0, 195, 107, 196, 109, 197, 0, 0, 198, 199, 200, 201, 190]), (7, [105, 0, 24, 107, 26, 109, 185, 0, 0, 110, 111, 27, 30, 190]), (10, [178, 178, 0, 0, 179, 25, 183, 152, 191, 178, 0, 181, 182, 195]), (3, [202, 202, 203, 0, 0, 0, 204, 133, 203, 202, 202, 203, 205, 206]), (3, [202, 202, 207, 0, 0, 0, 208, 209, 207, 202, 202, 207, 205, 210]), (2, [28, 211, 0, 0, 212, 213, 213, 214, 215, 211, 211, 0, 216, 213]), (3, [202, 202, 217, 0, 0, 0, 218, 209, 217, 202, 202, 29, 205, 219]), (10, [178, 178, 0, 0, 220, 203, 221, 152, 222, 178, 0, 181, 182, 223]), (3, [202, 202, 224, 0, 0, 0, 225, 209, 224, 202, 202, 224, 205, 226]), (1, [227, 0, 0, 228, 229, 230, 32, 161, 33, 0, 231, 232, 233, 34])]
private def br_1 : List (Nat × List Nat) := [(7, [105, 0, 234, 107, 235, 109, 185, 0, 0, 236, 237, 238, 239, 190]), (7, [105, 0, 240, 107, 241, 109, 185, 0, 0, 242, 243, 244, 245, 190]), (7, [105, 0, 246, 107, 247, 109, 197, 0, 0, 248, 249, 250, 251, 190]), (9, [252, 252, 0, 253, 254, 255, 36, 169, 37, 0, 0, 256, 257, 38]), (7, [105, 0, 258, 107, 259, 109, 185, 0, 0, 260, 261, 262, 263, 190]), (7, [105, 0, 264, 107, 265, 109, 185, 0, 0, 110, 266, 267, 268, 190]), (7, [105, 0, 269, 107, 270, 109, 197, 0, 0, 271, 272, 273, 274, 190]), (7, [105, 0, 40, 107, 41, 109, 185, 0, 0, 110, 111, 45, 49, 190]), (10, [275, 275, 0, 0, 276, 277, 278, 279, 191, 275, 0, 280, 281, 282]), (11, [42, 283, 284, 0, 0, 285, 286, 287, 284, 283, 283, 0, 288, 289]), (10, [275, 275, 0, 0, 43, 277, 278, 279, 192, 275, 0, 290, 291, 282]), (3, [44, 207, 220, 0, 0, 0, 208, 132, 220, 207, 207, 220, 292, 210]), (5, [0, 293, 294, 295, 294, 0, 0, 126, 294, 293, 293, 294, 294, 296]), (2, [46, 211, 0, 0, 212, 297, 298, 214, 215, 211, 211, 0, 216, 299]), (10, [275, 275, 0, 0, 300, 277, 278, 279, 193, 275, 0, 47, 301, 282]), (11, [290, 290, 284, 0, 0, 302, 303, 287, 284, 290, 290, 0, 48, 304]), (4, [305, 306, 307, 308, 0, 0, 309, 141, 307, 310, 311, 307, 0, 312]), (3, [313, 224, 224, 0, 0, 0, 225, 313, 224, 224, 224, 224, 313, 226]), (1, [314, 0, 0, 315, 51, 316, 317, 318, 55, 0, 319, 56, 62, 320]), (7, [105, 0, 321, 107, 52, 109, 185, 0, 0, 322, 323, 324, 54, 190]), (3, [53, 207, 325, 0, 0, 0, 208, 326, 325, 327, 328, 325, 329, 210]), (5, [0, 293, 330, 330, 294, 0, 0, 331, 330, 332, 333, 330, 294, 296]), (3, [334, 224, 325, 0, 0, 0, 225, 335, 325, 327, 328, 325, 329, 226]), (7, [105, 0, 240, 107, 241, 109, 185, 0, 0, 242, 243, 244, 245, 190]), (7, [105, 0, 336, 107, 57, 109, 185, 0, 0, 337, 338, 58, 61, 190]), (2, [339, 340, 0, 0, 341, 342, 343, 214, 215, 344, 345, 0, 346, 347]), (2, [59, 211, 0, 0, 341, 348, 298, 214, 215, 344, 345, 0, 346, 299]), (10, [349, 193, 0, 0, 300, 60, 188, 349, 193, 193, 0, 349, 301, 200]), (3, [350, 217, 203, 0, 0, 0, 218, 133, 203, 351, 352, 203, 353, 219]), (2, [354, 355, 0, 0, 341, 342, 356, 214, 215, 344, 345, 0, 346, 357]), (7, [105, 0, 358, 107, 359, 109, 185, 0, 0, 360, 361, 362, 63, 190]), (3, [363, 224, 364, 0, 0, 0, 225, 365, 364, 366, 367, 364, 363, 226])]
private def br_2 : List (Nat × List Nat) := [(7, [105, 0, 65, 107, 66, 109, 185, 0, 0, 110, 111, 69, 73, 190]), (9, [368, 368, 0, 369, 370, 371, 372, 373, 264, 0, 0, 374, 375, 376]), (10, [377, 192, 0, 0, 377, 67, 184, 377, 192, 192, 0, 378, 291, 196]), (3, [68, 207, 203, 0, 0, 0, 208, 133, 203, 207, 207, 203, 379, 210]), (5, [0, 293, 294, 293, 294, 0, 0, 126, 294, 293, 293, 294, 294, 296]), (2, [70, 211, 0, 0, 212, 380, 298, 214, 215, 211, 211, 0, 216, 299]), (9, [368, 368, 0, 369, 381, 371, 372, 373, 267, 0, 0, 71, 382, 376]), (10, [378, 193, 0, 0, 300, 72, 188, 378, 193, 193, 0, 378, 301, 200]), (3, [350, 217, 203, 0, 0, 0, 218, 133, 203, 217, 383, 203, 384, 219]), (3, [385, 224, 224, 0, 0, 0, 225, 385, 224, 224, 224, 224, 385, 226]), (13, [0, 0, 177, 75, 177, 81, 177, 168, 177, 87, 97, 177, 177, 0]), (6, [0, 76, 175, 77, 175, 78, 0, 176, 175, 79, 80, 175, 175, 0]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (6, [0, 82, 175, 83, 175, 84, 0, 176, 175, 85, 86, 175, 175, 0]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (1, [227, 0, 0, 228, 88, 230, 390, 161, 90, 0, 231, 91, 93, 95]), (6, [0, 89, 391, 391, 175, 391, 0, 392, 391, 393, 394, 391, 175, 0]), (7, [105, 0, 321, 107, 387, 109, 197, 0, 0, 322, 323, 324, 389, 174]), (7, [105, 0, 240, 107, 241, 109, 197, 0, 0, 242, 243, 244, 245, 395]), (6, [0, 92, 175, 396, 175, 396, 0, 176, 175, 397, 398, 175, 175, 0]), (7, [105, 0, 336, 107, 387, 109, 197, 0, 0, 337, 338, 388, 389, 174]), (6, [0, 94, 175, 399, 175, 399, 0, 176, 175, 400, 401, 175, 175, 0]), (7, [105, 0, 358, 107, 359, 109, 197, 0, 0, 360, 361, 362, 389, 174]), (6, [0, 96, 402, 402, 402, 402, 0, 403, 402, 404, 405, 402, 402, 0])]
private def br_3 : List (Nat × List Nat) := [(7, [105, 0, 246, 107, 247, 109, 197, 0, 0, 248, 249, 250, 251, 174]), (6, [0, 98, 175, 99, 175, 100, 0, 176, 175, 101, 102, 175, 175, 0]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174]), (7, [105, 0, 386, 107, 387, 109, 197, 0, 0, 110, 111, 388, 389, 174])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(1579, 6420), (1579, 6548), (129, 16254), (6293, 10090), (169, 16214), (4241, 12142), (161, 16222), (1705, 14678), (1193, 15190), (6289, 10094), (4225, 12158), (193, 7998), (193, 16190), (6165, 10218), (41, 16214), (4113, 12270), (33, 16222), (65, 8126), (1577, 14678), (1065, 15190), (6161, 10222), (4097, 12286), (8193, 8126), (1547, 6580), (193, 3854), (1611, 6580), (5643, 2484), (9739, 6580), (1539, 6588), (1587, 2444), (1571, 2444), (1603, 6588)]
private def lf_1 : List (Nat × Nat) := [(193, 1794), (3635, 396), (5635, 2492), (9731, 6588), (193, 3870), (1667, 2332), (1579, 2452), (193, 12062), (515, 6588), (531, 2476), (547, 2444), (579, 6588), (193, 770), (2579, 428), (4611, 2492), (8707, 6588), (555, 14676), (1667, 14716), (651, 14708), (555, 14804), (555, 15828), (3, 16380), (43, 16340), (19, 12268), (35, 16348), (67, 6588), (131, 16252), (193, 258), (1155, 15228), (2067, 10220), (4099, 12284), (8195, 6588)]
private def lf_2 : List (Nat × Nat) := [(643, 14716), (1579, 14804), (643, 15740), (563, 2444), (2611, 396), (51, 12236), (2099, 10188), (8321, 8062), (1579, 6484), (1579, 6612), (1579, 14676), (1539, 14716), (5651, 10604), (1571, 14684), (7699, 8556), (5635, 10620), (173, 10050), (177, 10050), (193, 7966), (1729, 6430), (1217, 6942), (2217, 10050), (4257, 10050), (8321, 7966), (173, 1794), (177, 1794), (2217, 1794), (4257, 1794), (173, 9986), (177, 9986), (193, 16158), (9857, 6430)]
private def lf_3 : List (Nat × Nat) := [(9345, 6942), (2217, 9986), (4257, 9986), (1547, 14708), (1571, 2316), (2229, 10058), (5643, 10612), (2229, 9994), (177, 3854), (177, 12110), (1675, 14708), (177, 12046), (2217, 1798), (2217, 14166), (5659, 8548), (1579, 388), (1579, 260), (2217, 14150), (2225, 1806), (2225, 10062), (2225, 9998), (1587, 2316), (1603, 2316), (2185, 1794), (9731, 2316), (4257, 3854), (4257, 12110), (4257, 12046), (3, 16252), (43, 16212), (4115, 12140), (35, 16220)]
private def lf_4 : List (Nat × Nat) := [(1067, 15188), (6163, 10092), (4099, 12156), (173, 8514), (177, 8514), (685, 8514), (1197, 8514), (2217, 8514), (4257, 8514), (173, 258), (177, 258), (685, 258), (1197, 258), (2217, 258), (4257, 258), (173, 8450), (177, 8450), (685, 8450), (1197, 8450), (2217, 8450), (4257, 8450), (515, 15740), (555, 15700), (4627, 11628), (547, 15708), (6675, 9580), (4611, 11644), (173, 9026), (177, 9026), (705, 6430), (1197, 9026), (2217, 9026)]
private def lf_5 : List (Nat × Nat) := [(4257, 9026), (173, 770), (177, 770), (1197, 770), (2217, 770), (4257, 770), (173, 8962), (177, 8962), (8833, 6430), (1197, 8962), (2217, 8962), (4257, 8962), (1539, 6428), (173, 14162), (1571, 6428), (1603, 6428), (1667, 6428), (173, 16210), (173, 14146), (9731, 6428), (177, 3846), (1579, 2308), (4249, 12134), (177, 12102), (1579, 2436), (177, 16198), (177, 12038), (3587, 4380), (177, 14146), (1587, 6412), (4305, 3886), (1547, 6452)]
private def lf_6 : List (Nat × Nat) := [(5715, 2348), (4305, 12078), (6297, 10086), (2217, 10054), (2217, 9990), (2217, 14162), (2217, 14146), (3619, 4380), (3651, 4380), (11779, 4380), (2193, 10094), (6305, 1822), (1579, 2324), (7715, 284), (6305, 10078), (3729, 8558), (3217, 9070), (6305, 10014), (4233, 12150), (3, 7964), (43, 7956), (35, 7964), (67, 7964), (131, 7964), (1067, 6932), (8195, 7964), (173, 12626), (685, 12626), (1197, 12626), (2217, 12626), (51, 2316), (51, 2444)]
private def lf_7 : List (Nat × Nat) := [(51, 3852), (51, 3340), (51, 7948), (4179, 2348), (4179, 2476), (4179, 3884), (4179, 3372), (4749, 8562), (51, 8076), (173, 14674), (685, 14674), (1197, 14674), (4757, 10602), (177, 1798), (2091, 5908), (5785, 8550), (177, 10054), (2091, 1796), (2091, 1284), (2091, 5892), (177, 9990), (7833, 8550), (7825, 8558), (2185, 10082), (2099, 1804), (2099, 1292), (2099, 5900), (4741, 10618), (4257, 1798), (4257, 10054), (4257, 9990), (173, 12610)]
private def lf_8 : List (Nat × Nat) := [(177, 12610), (685, 12610), (1197, 12610), (2217, 12610), (5769, 10614), (4131, 2316), (4131, 2444), (4131, 3852), (4131, 3340), (515, 7452), (555, 7444), (173, 13138), (547, 7452), (579, 7452), (643, 7452), (173, 15186), (173, 13122), (8707, 7452), (5265, 11118), (7313, 9070), (177, 16206), (7321, 9062), (2217, 13138), (2217, 13122), (2611, 1292), (2611, 5388), (5257, 11126), (14485, 1898), (12433, 3950), (14481, 1902), (12417, 3966), (67, 16156)]
private def lf_9 : List (Nat × Nat) := [(12307, 2412), (12307, 2540), (12307, 3948), (12307, 3436), (8321, 258), (14355, 364), (14355, 1900), (14355, 1388), (12291, 2428), (12291, 3964), (12291, 3452), (8195, 6524), (8195, 6652), (8195, 8060), (8195, 7548)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 103 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (14, [])
      decide (v < 14 ∧ (g v).length < 3) && (List.range 14).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 103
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

private def g_s1 : Graph := extend g_0 12 0

private def g_s2 : Graph := extend g_s1 7 6

private def g_s3 : Graph := extend g_s2 5 7

private def g_s4 : Graph := extend g_s3 0 8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 5 (extend g_s4 3 7) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 3 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 1547) (b := 6580) sub' (by decide)
  · exact good_sound (a := 1547) (b := 6580) sub' (by decide)
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1611) (b := 6580) sub' (by decide)
  · exact sound deg 6 5 _ sub' cert_0
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact good_sound (a := 1547) (b := 6580) sub' (by decide)
  · exact good_sound (a := 1547) (b := 6580) sub' (by decide)
  · exact good_sound (a := 193) (b := 3854) sub' (by decide)
  · exact good_sound (a := 5643) (b := 2484) sub' (by decide)
  · exact good_sound (a := 9739) (b := 6580) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 0 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 6165) (b := 10218) sub' (by decide)
  · exact good_sound (a := 41) (b := 16214) sub' (by decide)
  · exact good_sound (a := 4113) (b := 12270) sub' (by decide)
  · exact good_sound (a := 33) (b := 16222) sub' (by decide)
  · exact good_sound (a := 65) (b := 8126) sub' (by decide)
  · exact absurd (by decide) hn
  · exact node_4 deg sub'
  · exact good_sound (a := 1577) (b := 14678) sub' (by decide)
  · exact good_sound (a := 1065) (b := 15190) sub' (by decide)
  · exact good_sound (a := 6161) (b := 10222) sub' (by decide)
  · exact good_sound (a := 4097) (b := 12286) sub' (by decide)
  · exact good_sound (a := 8193) (b := 8126) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 5 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_3 deg sub'
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 7998) sub' (by decide)
  · exact good_sound (a := 193) (b := 16190) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 17 (extend g_s1 7 13) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 7 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 129) (b := 16254) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 6293) (b := 10090) sub' (by decide)
  · exact good_sound (a := 169) (b := 16214) sub' (by decide)
  · exact good_sound (a := 4241) (b := 12142) sub' (by decide)
  · exact good_sound (a := 161) (b := 16222) sub' (by decide)
  · exact node_2 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 1705) (b := 14678) sub' (by decide)
  · exact good_sound (a := 1193) (b := 15190) sub' (by decide)
  · exact good_sound (a := 6289) (b := 10094) sub' (by decide)
  · exact good_sound (a := 4225) (b := 12158) sub' (by decide)
  · exact sound deg 2 17 _ sub' cert_1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 6 18 (extend g_0 12 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 6 39 (extend g_0 12 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 50 (extend g_0 12 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 64 (extend g_0 12 10) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_0 12 13

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 75 (extend g_s5 13 3) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 3 81 (extend g_s5 13 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 4 87 (extend g_s5 13 9) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 3 97 (extend g_s5 13 10) = true := by
  decide +kernel

private theorem node_5 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1579) (b := 14676) sub' (by decide)
  · exact sound deg 3 75 _ sub' cert_6
  · exact good_sound (a := 1579) (b := 14676) sub' (by decide)
  · exact sound deg 3 81 _ sub' cert_7
  · exact good_sound (a := 1579) (b := 14676) sub' (by decide)
  · exact good_sound (a := 1579) (b := 14804) sub' (by decide)
  · exact good_sound (a := 1579) (b := 14676) sub' (by decide)
  · exact sound deg 4 87 _ sub' cert_8
  · exact sound deg 3 97 _ sub' cert_9
  · exact good_sound (a := 1579) (b := 14676) sub' (by decide)
  · exact good_sound (a := 1579) (b := 14676) sub' (by decide)
  · exact absurd rfl hne

private theorem node_0 {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 14, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_1 deg sub'
  · exact sound deg 6 18 _ sub' cert_2
  · exact good_sound (a := 1579) (b := 6420) sub' (by decide)
  · exact sound deg 6 39 _ sub' cert_3
  · exact good_sound (a := 1579) (b := 6420) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 1579) (b := 6548) sub' (by decide)
  · exact good_sound (a := 1579) (b := 6420) sub' (by decide)
  · exact sound deg 6 50 _ sub' cert_4
  · exact sound deg 6 64 _ sub' cert_5
  · exact good_sound (a := 1579) (b := 6420) sub' (by decide)
  · exact absurd rfl hne
  · exact node_5 deg sub'

private theorem root {m : Graph}
    (deg : ∀ v < 14, (∀ w ∈ m v, w < 14 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 14, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30305

theorem PEqualNP.Outside.L_lib_30305 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 5], [5, 12], [0, 6], [0, 13], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 14 →
  (∀ v : ℕ, v < 14 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 14 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 8 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30305.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
