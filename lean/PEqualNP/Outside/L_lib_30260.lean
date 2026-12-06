import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30260

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [6, 13], [0, 6], [0, 15], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 3 ∧ q 0 = 6 ∧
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
  a.testBit 3 && b.testBit 6 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 3 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 6 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(9, [110, 0, 0, 110, 1, 110, 21, 110, 110, 0, 24, 110, 110, 110, 104, 107]), (13, [0, 111, 112, 113, 2, 113, 0, 19, 20, 114, 115, 113, 113, 0, 116, 117]), (1, [118, 0, 0, 0, 119, 3, 118, 118, 118, 118, 120, 13, 17, 18, 118, 118]), (11, [121, 122, 123, 124, 0, 0, 4, 125, 126, 127, 128, 0, 129, 130, 131, 132]), (3, [133, 134, 135, 0, 0, 5, 9, 136, 137, 138, 139, 0, 140, 141, 142, 143]), (4, [144, 6, 145, 146, 0, 0, 0, 147, 148, 149, 150, 151, 152, 153, 7, 8]), (10, [154, 155, 154, 0, 0, 156, 154, 154, 154, 154, 0, 157, 158, 159, 154, 154]), (10, [155, 155, 155, 0, 0, 160, 155, 155, 155, 155, 0, 161, 162, 163, 155, 155]), (10, [155, 155, 155, 0, 0, 164, 155, 155, 155, 155, 0, 161, 165, 166, 155, 155]), (4, [144, 10, 145, 146, 0, 0, 0, 147, 148, 149, 150, 151, 152, 153, 11, 12]), (10, [154, 155, 154, 0, 0, 156, 154, 154, 154, 154, 0, 157, 158, 159, 154, 154]), (10, [155, 155, 155, 0, 0, 160, 155, 155, 155, 155, 0, 161, 162, 163, 155, 155]), (10, [155, 155, 155, 0, 0, 164, 155, 155, 155, 155, 0, 161, 165, 166, 155, 155]), (3, [167, 134, 168, 0, 0, 169, 14, 170, 171, 138, 172, 0, 173, 174, 142, 143]), (11, [175, 175, 176, 124, 0, 0, 175, 175, 175, 175, 177, 0, 15, 16, 175, 175]), (5, [178, 179, 180, 181, 181, 0, 0, 182, 183, 184, 185, 186, 0, 187, 188, 189]), (12, [190, 191, 192, 193, 193, 193, 0, 194, 195, 196, 197, 198, 0, 0, 199, 200]), (5, [201, 179, 202, 203, 203, 0, 0, 204, 205, 206, 207, 208, 0, 209, 188, 189]), (12, [210, 191, 211, 212, 212, 212, 0, 213, 214, 215, 216, 217, 0, 0, 199, 200]), (0, [0, 0, 218, 219, 220, 219, 221, 0, 222, 223, 224, 219, 219, 219, 221, 221]), (7, [225, 0, 226, 227, 228, 227, 225, 0, 0, 229, 230, 227, 227, 227, 225, 225]), (13, [0, 231, 232, 233, 233, 233, 0, 22, 23, 114, 234, 235, 233, 0, 236, 237]), (0, [0, 0, 218, 219, 220, 219, 221, 0, 238, 239, 224, 219, 219, 219, 221, 221]), (7, [225, 0, 226, 227, 228, 227, 225, 0, 0, 240, 230, 227, 227, 227, 225, 225]), (12, [25, 191, 241, 198, 65, 198, 0, 77, 78, 242, 79, 198, 0, 0, 199, 200]), (13, [0, 111, 243, 113, 26, 113, 0, 38, 39, 114, 40, 113, 113, 0, 116, 117]), (1, [118, 0, 0, 0, 244, 27, 118, 118, 118, 118, 245, 31, 37, 210, 118, 118]), (11, [121, 122, 246, 124, 0, 0, 28, 125, 126, 127, 128, 0, 247, 130, 131, 132]), (2, [248, 248, 0, 0, 249, 29, 248, 248, 248, 248, 0, 250, 30, 251, 248, 248]), (4, [144, 252, 145, 253, 0, 0, 0, 147, 148, 254, 255, 256, 257, 258, 259, 260]), (4, [144, 261, 145, 253, 0, 0, 0, 147, 148, 262, 255, 256, 152, 258, 263, 264]), (3, [167, 134, 265, 0, 0, 266, 32, 170, 171, 138, 172, 0, 267, 174, 142, 143])]
private def br_1 : List (Nat × List Nat) := [(11, [175, 175, 268, 124, 0, 0, 175, 175, 175, 175, 33, 0, 36, 190, 175, 175]), (2, [248, 248, 0, 0, 269, 269, 248, 248, 248, 248, 0, 34, 269, 251, 248, 248]), (4, [270, 271, 272, 273, 0, 0, 0, 274, 275, 276, 277, 35, 278, 279, 280, 281]), (10, [282, 282, 282, 0, 0, 283, 282, 282, 282, 282, 0, 161, 284, 285, 282, 282]), (5, [178, 179, 180, 181, 181, 0, 0, 182, 183, 286, 185, 186, 0, 187, 188, 189]), (5, [201, 179, 202, 203, 203, 0, 0, 204, 205, 287, 207, 208, 0, 209, 188, 189]), (0, [0, 0, 218, 288, 220, 288, 221, 0, 222, 223, 224, 288, 288, 219, 221, 221]), (7, [225, 0, 226, 289, 228, 289, 225, 0, 0, 290, 230, 289, 289, 227, 225, 225]), (8, [291, 41, 0, 292, 293, 292, 291, 291, 0, 0, 53, 292, 292, 294, 291, 291]), (1, [295, 0, 0, 0, 244, 42, 296, 295, 295, 297, 245, 46, 52, 210, 296, 296]), (11, [298, 122, 246, 124, 0, 0, 43, 299, 300, 127, 301, 0, 247, 302, 131, 132]), (2, [303, 304, 0, 0, 249, 44, 304, 303, 303, 303, 0, 305, 45, 251, 304, 304]), (4, [144, 252, 145, 253, 0, 0, 0, 147, 148, 254, 255, 256, 306, 307, 259, 260]), (4, [144, 261, 145, 253, 0, 0, 0, 147, 148, 262, 255, 256, 306, 307, 263, 264]), (3, [308, 134, 265, 0, 0, 266, 47, 309, 310, 138, 172, 0, 267, 311, 142, 143]), (11, [312, 313, 268, 124, 0, 0, 313, 312, 312, 314, 48, 0, 51, 190, 313, 313]), (2, [303, 304, 0, 0, 269, 315, 304, 303, 303, 303, 0, 49, 316, 251, 304, 304]), (4, [270, 271, 272, 273, 0, 0, 0, 274, 275, 276, 277, 50, 317, 318, 280, 281]), (10, [282, 282, 282, 0, 0, 283, 282, 282, 282, 282, 0, 319, 284, 285, 282, 282]), (5, [178, 179, 180, 181, 181, 0, 0, 182, 183, 320, 185, 186, 0, 321, 188, 189]), (5, [201, 179, 202, 203, 203, 0, 0, 204, 205, 322, 207, 208, 0, 323, 188, 189]), (1, [295, 0, 0, 0, 244, 54, 296, 295, 295, 297, 245, 58, 64, 210, 296, 296]), (11, [298, 122, 246, 124, 0, 0, 55, 299, 300, 127, 301, 0, 247, 302, 131, 132]), (2, [303, 324, 0, 0, 325, 56, 324, 303, 303, 326, 0, 327, 57, 328, 324, 324]), (4, [144, 252, 145, 253, 0, 0, 0, 147, 148, 254, 255, 256, 306, 307, 259, 260]), (4, [144, 261, 145, 253, 0, 0, 0, 147, 148, 262, 255, 256, 306, 307, 263, 264]), (3, [308, 134, 265, 0, 0, 266, 59, 309, 310, 138, 172, 0, 267, 311, 142, 143]), (11, [312, 313, 268, 124, 0, 0, 313, 312, 312, 314, 60, 0, 63, 190, 313, 313]), (2, [303, 324, 0, 0, 269, 315, 324, 303, 303, 326, 0, 61, 316, 328, 324, 324]), (4, [270, 271, 272, 273, 0, 0, 0, 274, 275, 276, 277, 62, 317, 318, 280, 281]), (10, [282, 282, 282, 0, 0, 283, 282, 282, 282, 282, 0, 319, 284, 285, 282, 282]), (5, [178, 179, 180, 181, 181, 0, 0, 182, 183, 286, 185, 186, 0, 321, 188, 189])]
private def br_2 : List (Nat × List Nat) := [(5, [201, 179, 202, 203, 203, 0, 0, 204, 205, 287, 207, 208, 0, 323, 188, 189]), (1, [329, 0, 0, 0, 119, 66, 329, 329, 329, 329, 120, 70, 76, 212, 329, 329]), (11, [121, 122, 246, 124, 0, 0, 67, 125, 126, 127, 128, 0, 129, 330, 131, 132]), (2, [331, 331, 0, 0, 332, 68, 331, 331, 331, 331, 0, 333, 69, 334, 331, 331]), (4, [144, 252, 145, 253, 0, 0, 0, 147, 148, 254, 255, 256, 335, 336, 259, 260]), (4, [144, 261, 145, 253, 0, 0, 0, 147, 148, 262, 255, 256, 337, 336, 263, 264]), (3, [167, 134, 265, 0, 0, 169, 71, 170, 171, 138, 172, 0, 173, 174, 142, 143]), (11, [338, 338, 268, 124, 0, 0, 338, 338, 338, 338, 72, 0, 75, 193, 338, 338]), (2, [331, 331, 0, 0, 269, 269, 331, 331, 331, 331, 0, 73, 269, 334, 331, 331]), (4, [270, 271, 272, 273, 0, 0, 0, 274, 275, 276, 277, 74, 339, 340, 280, 281]), (10, [282, 282, 282, 0, 0, 283, 282, 282, 282, 282, 0, 341, 284, 285, 282, 282]), (5, [178, 179, 180, 181, 181, 0, 0, 182, 183, 286, 185, 186, 0, 342, 188, 189]), (5, [201, 179, 202, 203, 203, 0, 0, 204, 205, 287, 207, 208, 0, 343, 188, 189]), (0, [0, 0, 344, 219, 345, 219, 346, 0, 347, 348, 349, 219, 219, 350, 346, 346]), (7, [351, 0, 352, 227, 353, 227, 351, 0, 0, 354, 355, 227, 227, 356, 351, 351]), (8, [357, 80, 0, 294, 358, 294, 357, 357, 0, 0, 92, 294, 294, 359, 357, 357]), (1, [360, 0, 0, 0, 361, 81, 360, 360, 360, 360, 120, 85, 91, 216, 360, 360]), (11, [298, 122, 246, 124, 0, 0, 82, 299, 300, 127, 301, 0, 362, 363, 131, 132]), (2, [364, 364, 0, 0, 365, 83, 364, 364, 364, 364, 0, 366, 84, 367, 364, 364]), (4, [144, 252, 145, 253, 0, 0, 0, 147, 148, 254, 255, 256, 368, 336, 259, 260]), (4, [144, 261, 145, 253, 0, 0, 0, 147, 148, 262, 255, 256, 369, 336, 263, 264]), (3, [308, 134, 265, 0, 0, 370, 86, 309, 310, 138, 172, 0, 371, 372, 142, 143]), (11, [373, 373, 268, 124, 0, 0, 373, 373, 373, 373, 87, 0, 90, 197, 373, 373]), (2, [364, 364, 0, 0, 269, 315, 364, 364, 364, 364, 0, 88, 316, 367, 364, 364]), (4, [270, 271, 272, 273, 0, 0, 0, 274, 275, 276, 277, 89, 374, 340, 280, 281]), (10, [282, 282, 282, 0, 0, 283, 282, 282, 282, 282, 0, 375, 284, 285, 282, 282]), (5, [178, 179, 180, 181, 181, 0, 0, 182, 183, 320, 185, 186, 0, 342, 188, 189]), (5, [201, 179, 202, 203, 203, 0, 0, 204, 205, 322, 207, 208, 0, 343, 188, 189]), (1, [360, 0, 0, 0, 361, 93, 360, 360, 360, 360, 120, 97, 103, 216, 360, 360]), (11, [298, 122, 246, 124, 0, 0, 94, 299, 300, 127, 301, 0, 362, 363, 131, 132]), (2, [364, 364, 0, 0, 365, 95, 364, 364, 364, 364, 0, 366, 96, 367, 364, 364]), (4, [144, 252, 145, 253, 0, 0, 0, 147, 148, 254, 255, 256, 368, 336, 259, 260])]
private def br_3 : List (Nat × List Nat) := [(4, [144, 261, 145, 253, 0, 0, 0, 147, 148, 262, 255, 256, 369, 336, 263, 264]), (3, [308, 134, 265, 0, 0, 370, 98, 309, 310, 138, 172, 0, 371, 372, 142, 143]), (11, [373, 373, 268, 124, 0, 0, 373, 373, 373, 373, 99, 0, 102, 197, 373, 373]), (2, [364, 364, 0, 0, 269, 315, 364, 364, 364, 364, 0, 100, 316, 367, 364, 364]), (4, [270, 271, 272, 273, 0, 0, 0, 274, 275, 276, 277, 101, 374, 340, 280, 281]), (10, [282, 282, 282, 0, 0, 283, 282, 282, 282, 282, 0, 375, 284, 285, 282, 282]), (5, [178, 179, 180, 181, 181, 0, 0, 182, 183, 286, 185, 186, 0, 342, 188, 189]), (5, [201, 179, 202, 203, 203, 0, 0, 204, 205, 287, 207, 208, 0, 343, 188, 189]), (13, [0, 231, 232, 233, 233, 233, 0, 105, 106, 114, 234, 235, 233, 0, 116, 237]), (0, [0, 0, 218, 219, 220, 219, 221, 0, 238, 239, 224, 219, 219, 219, 221, 221]), (7, [225, 0, 226, 227, 228, 227, 225, 0, 0, 240, 230, 227, 227, 227, 225, 225]), (13, [0, 231, 232, 233, 233, 233, 0, 108, 109, 114, 234, 235, 233, 0, 116, 117]), (0, [0, 0, 218, 219, 220, 219, 221, 0, 238, 239, 224, 219, 219, 219, 221, 221]), (7, [225, 0, 226, 227, 228, 227, 225, 0, 0, 240, 230, 227, 227, 227, 225, 225])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1, br_2, br_3]

private def lf_0 : List (Nat × Nat) := [(15273, 50262), (14378, 51157), (14380, 50129), (14376, 51159), (14890, 50645), (15400, 50129), (63530, 2005), (47146, 18389), (12344, 50115), (14765, 49234), (14765, 50258), (2445, 61554), (2058, 63477), (2060, 62451), (2056, 63479), (2444, 61555), (2316, 61683), (2570, 62965), (3080, 62451), (14733, 49250), (10637, 53346), (51210, 14325), (34826, 30709), (397, 61554), (10, 63477), (12, 62451), (396, 61555), (268, 61683), (522, 62965), (1032, 62451), (12685, 49250), (8589, 53346)]
private def lf_1 : List (Nat × Nat) := [(49162, 14325), (32778, 30709), (413, 61538), (28, 62435), (24, 62435), (412, 61539), (284, 61667), (536, 61667), (1048, 62435), (2072, 62435), (12312, 50147), (8216, 54243), (26, 51141), (12344, 51143), (26, 63461), (26, 65509), (26, 63429), (26, 59333), (49178, 14309), (12344, 53191), (49178, 14277), (49178, 10181), (32794, 30693), (32794, 30661), (32794, 26565), (397, 63602), (12, 64499), (12717, 51282), (396, 63603), (268, 63731), (1032, 64499), (12685, 51314)]
private def lf_2 : List (Nat × Nat) := [(8589, 55410), (12344, 52163), (2060, 62449), (3080, 62449), (445, 63554), (2090, 51157), (60, 64451), (56, 64451), (444, 63555), (316, 63683), (568, 63683), (1080, 64451), (2088, 51159), (8248, 56259), (51242, 2005), (34858, 18389), (4541, 59458), (6186, 51157), (4156, 60355), (4152, 60355), (4540, 59459), (4412, 59587), (4664, 59587), (5176, 60355), (6184, 51159), (55338, 2005), (38954, 18389), (445, 61506), (60, 62403), (56, 62403), (444, 61507), (316, 61635)]
private def lf_3 : List (Nat × Nat) := [(568, 61635), (1080, 62403), (2104, 62403), (8248, 54211), (4541, 57410), (4156, 58307), (4152, 58307), (4540, 57411), (4412, 57539), (4664, 57539), (5176, 58307), (6200, 58307), (14506, 50261), (14377, 50262), (14506, 49233), (12474, 49217), (14506, 51029), (14506, 50773), (14506, 50257), (12604, 49345), (15146, 50389), (14505, 50262), (14636, 49361), (14636, 49873), (14636, 50385), (12346, 50113), (12348, 50113), (12344, 50113), (13368, 50113), (14392, 50113), (61498, 961), (45114, 17345)]
private def lf_4 : List (Nat × Nat) := [(12474, 49985), (12474, 49729), (12604, 49857), (6188, 51153), (6698, 50645), (14380, 51153), (6573, 49234), (6573, 50258), (2060, 63475), (6541, 49250), (12344, 50119), (8105, 49238), (12344, 52167), (6073, 57414), (26, 62437), (24, 62439), (538, 61925), (1048, 62439), (2072, 62439), (12312, 50151), (8216, 54247), (49178, 13285), (32794, 29669), (26, 62405), (538, 61893), (49178, 13253), (32794, 29637), (12, 65523), (4525, 51282), (4493, 51314), (2060, 63473), (3080, 62455)]
private def lf_5 : List (Nat × Nat) := [(413, 63586), (26, 64485), (28, 64483), (24, 64487), (412, 63587), (284, 63715), (538, 63973), (1048, 64487), (12312, 52199), (8216, 56295), (49178, 15333), (32794, 31717), (2072, 51143), (2072, 63463), (2072, 63431), (2072, 59335), (572, 63683), (572, 61635), (6185, 50262), (6313, 50262), (14636, 50897), (13368, 49601), (6569, 50262), (15400, 49617), (14761, 50262), (13368, 50115), (4541, 49218), (4541, 49730), (2445, 62578), (2444, 62579), (2316, 62707), (3080, 62435)]
private def lf_6 : List (Nat × Nat) := [(11272, 54243), (13368, 50119), (6073, 49222), (6073, 51270), (4509, 49250), (9240, 54247), (397, 64626), (396, 64627), (268, 64755), (9224, 56307), (13368, 52163), (4541, 51266), (4541, 51778), (3080, 62439), (3080, 62407), (4509, 51298), (9240, 56295), (4541, 52290), (572, 63939), (9272, 56259), (572, 61891), (9272, 54211), (5561, 49222), (7593, 49238), (5561, 49734), (5561, 51270), (5561, 57414), (4152, 50115), (10637, 53362), (4152, 50119), (16297, 49238), (4152, 52167)]
private def lf_7 : List (Nat × Nat) := [(4152, 58311), (4120, 50151), (8605, 53346), (4120, 50147), (4152, 52163), (4120, 52199), (8605, 55394), (4152, 53191), (8637, 55362), (8637, 53314), (6314, 50261), (6314, 49233), (4282, 49217), (6314, 51029), (6314, 50773), (6314, 50257), (4282, 57409), (4412, 49345), (6954, 50389), (6444, 49361), (6444, 50897), (6444, 50385), (4412, 57537), (5176, 49601), (7208, 49617), (5176, 57793), (5176, 50115), (7208, 50131), (7176, 50147), (10637, 54386), (5176, 50119), (7208, 50135)]
private def lf_8 : List (Nat × Nat) := [(5176, 52167), (5176, 58311), (5144, 50151), (5144, 50147), (5160, 52179), (5128, 52211), (8589, 56434), (5176, 52163), (5144, 52199), (12733, 52290)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 110 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 110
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

private def g_s1 : Graph := extend g_0 9 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 2 (extend g_s1 13 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 2 19 (extend g_s1 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 20 (extend g_s1 13 8) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 14378) (b := 51157) sub' (by decide)
  · exact good_sound (a := 14380) (b := 50129) sub' (by decide)
  · exact good_sound (a := 14376) (b := 51159) sub' (by decide)
  · exact sound deg 6 2 _ sub' cert_0
  · exact good_sound (a := 14376) (b := 51159) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 19 _ sub' cert_1
  · exact sound deg 2 20 _ sub' cert_2
  · exact good_sound (a := 14890) (b := 50645) sub' (by decide)
  · exact good_sound (a := 15400) (b := 50129) sub' (by decide)
  · exact good_sound (a := 14376) (b := 51159) sub' (by decide)
  · exact good_sound (a := 14376) (b := 51159) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 63530) (b := 2005) sub' (by decide)
  · exact good_sound (a := 47146) (b := 18389) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 3 21 (extend g_0 9 6) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 9 10

private def g_s3 : Graph := extend g_s2 12 0

private def g_s4 : Graph := extend g_s3 13 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 4 27 (extend g_s4 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 6 31 (extend g_s4 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 2 37 (extend g_s4 1 12) = true := by
  decide +kernel

private theorem node_4 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s4 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s4 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 12344) (b := 50115) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6573) (b := 49234) sub' (by decide)
  · exact sound deg 4 27 _ sub' cert_4
  · exact good_sound (a := 12344) (b := 50115) sub' (by decide)
  · exact good_sound (a := 12344) (b := 50115) sub' (by decide)
  · exact good_sound (a := 12344) (b := 50115) sub' (by decide)
  · exact good_sound (a := 12344) (b := 50115) sub' (by decide)
  · exact good_sound (a := 6573) (b := 50258) sub' (by decide)
  · exact sound deg 6 31 _ sub' cert_5
  · exact sound deg 2 37 _ sub' cert_6
  · exact good_sound (a := 4541) (b := 57410) sub' (by decide)
  · exact good_sound (a := 12344) (b := 50115) sub' (by decide)
  · exact good_sound (a := 12344) (b := 50115) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 38 (extend g_s3 13 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 2 39 (extend g_s3 13 8) = true := by
  decide +kernel

private def g_s5 : Graph := extend g_s3 13 10

private def g_s6 : Graph := extend g_s5 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 42 (extend g_s6 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 6 46 (extend g_s6 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_11 : check 2 52 (extend g_s6 1 12) = true := by
  decide +kernel

private theorem node_6 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s6 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s6 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13368) (b := 50115) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6573) (b := 49234) sub' (by decide)
  · exact sound deg 4 42 _ sub' cert_9
  · exact good_sound (a := 4541) (b := 49218) sub' (by decide)
  · exact good_sound (a := 13368) (b := 50115) sub' (by decide)
  · exact good_sound (a := 13368) (b := 50115) sub' (by decide)
  · exact good_sound (a := 4541) (b := 49730) sub' (by decide)
  · exact good_sound (a := 6573) (b := 50258) sub' (by decide)
  · exact sound deg 6 46 _ sub' cert_10
  · exact sound deg 2 52 _ sub' cert_11
  · exact good_sound (a := 4541) (b := 57410) sub' (by decide)
  · exact good_sound (a := 4541) (b := 49218) sub' (by decide)
  · exact good_sound (a := 4541) (b := 49218) sub' (by decide)

private def g_s7 : Graph := extend g_s5 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_12 : check 4 54 (extend g_s7 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_13 : check 6 58 (extend g_s7 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_14 : check 2 64 (extend g_s7 1 12) = true := by
  decide +kernel

private theorem node_7 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s7 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s7 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13368) (b := 50115) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 6573) (b := 49234) sub' (by decide)
  · exact sound deg 4 54 _ sub' cert_12
  · exact good_sound (a := 4541) (b := 49218) sub' (by decide)
  · exact good_sound (a := 13368) (b := 50115) sub' (by decide)
  · exact good_sound (a := 13368) (b := 50115) sub' (by decide)
  · exact good_sound (a := 4541) (b := 49730) sub' (by decide)
  · exact good_sound (a := 6573) (b := 50258) sub' (by decide)
  · exact sound deg 6 58 _ sub' cert_13
  · exact sound deg 2 64 _ sub' cert_14
  · exact good_sound (a := 4541) (b := 57410) sub' (by decide)
  · exact good_sound (a := 4541) (b := 49218) sub' (by decide)
  · exact good_sound (a := 4541) (b := 49218) sub' (by decide)

private theorem node_5 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s5 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s5 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 13368) (b := 49601) sub' (by decide)
  · exact node_6 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 6569) (b := 50262) sub' (by decide)
  · exact good_sound (a := 15400) (b := 49617) sub' (by decide)
  · exact good_sound (a := 6569) (b := 50262) sub' (by decide)
  · exact good_sound (a := 13368) (b := 49601) sub' (by decide)
  · exact good_sound (a := 13368) (b := 49601) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_7 deg sub'
  · exact good_sound (a := 6569) (b := 50262) sub' (by decide)
  · exact good_sound (a := 6569) (b := 50262) sub' (by decide)
  · exact good_sound (a := 14761) (b := 50262) sub' (by decide)
  · exact good_sound (a := 13368) (b := 49601) sub' (by decide)
  · exact good_sound (a := 13368) (b := 49601) sub' (by decide)

private theorem node_3 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s3 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s3 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact good_sound (a := 14378) (b := 51157) sub' (by decide)
  · exact good_sound (a := 14380) (b := 51153) sub' (by decide)
  · exact good_sound (a := 14376) (b := 51159) sub' (by decide)
  · exact node_4 deg sub'
  · exact good_sound (a := 14376) (b := 51159) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 38 _ sub' cert_7
  · exact sound deg 2 39 _ sub' cert_8
  · exact good_sound (a := 14890) (b := 50645) sub' (by decide)
  · exact node_5 deg sub'
  · exact good_sound (a := 14376) (b := 51159) sub' (by decide)
  · exact good_sound (a := 14376) (b := 51159) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 63530) (b := 2005) sub' (by decide)
  · exact good_sound (a := 47146) (b := 18389) sub' (by decide)

private def g_s8 : Graph := extend g_s2 12 4

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_15 : check 4 66 (extend g_s8 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_16 : check 6 70 (extend g_s8 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_17 : check 2 76 (extend g_s8 1 12) = true := by
  decide +kernel

private theorem node_8 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s8 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s8 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 4152) (b := 50115) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 14765) (b := 49234) sub' (by decide)
  · exact sound deg 4 66 _ sub' cert_15
  · exact good_sound (a := 4152) (b := 50115) sub' (by decide)
  · exact good_sound (a := 4152) (b := 50115) sub' (by decide)
  · exact good_sound (a := 4152) (b := 50115) sub' (by decide)
  · exact good_sound (a := 4152) (b := 50115) sub' (by decide)
  · exact good_sound (a := 14765) (b := 50258) sub' (by decide)
  · exact sound deg 6 70 _ sub' cert_16
  · exact sound deg 2 76 _ sub' cert_17
  · exact good_sound (a := 4152) (b := 58307) sub' (by decide)
  · exact good_sound (a := 4152) (b := 50115) sub' (by decide)
  · exact good_sound (a := 4152) (b := 50115) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_18 : check 2 77 (extend g_s2 12 7) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_19 : check 2 78 (extend g_s2 12 8) = true := by
  decide +kernel

private def g_s9 : Graph := extend g_s2 12 10

private def g_s10 : Graph := extend g_s9 8 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_20 : check 4 81 (extend g_s10 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_21 : check 6 85 (extend g_s10 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_22 : check 2 91 (extend g_s10 1 12) = true := by
  decide +kernel

private theorem node_10 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s10 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s10 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7208) (b := 50131) sub' (by decide)
  · exact sound deg 4 81 _ sub' cert_20
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact good_sound (a := 14765) (b := 50258) sub' (by decide)
  · exact sound deg 6 85 _ sub' cert_21
  · exact sound deg 2 91 _ sub' cert_22
  · exact good_sound (a := 5176) (b := 58307) sub' (by decide)
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)

private def g_s11 : Graph := extend g_s9 8 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_23 : check 4 93 (extend g_s11 1 5) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_24 : check 6 97 (extend g_s11 1 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_25 : check 2 103 (extend g_s11 1 12) = true := by
  decide +kernel

private theorem node_11 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s11 u, z ∈ m u) : Apart m := by
  refine step_branch deg 1 (by decide) g_s11 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 7208) (b := 50131) sub' (by decide)
  · exact sound deg 4 93 _ sub' cert_23
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact good_sound (a := 14765) (b := 50258) sub' (by decide)
  · exact sound deg 6 97 _ sub' cert_24
  · exact sound deg 2 103 _ sub' cert_25
  · exact good_sound (a := 5176) (b := 58307) sub' (by decide)
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)
  · exact good_sound (a := 5176) (b := 50115) sub' (by decide)

private theorem node_9 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s9 u, z ∈ m u) : Apart m := by
  refine step_branch deg 8 (by decide) g_s9 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 5176) (b := 49601) sub' (by decide)
  · exact node_10 deg sub'
  · exact absurd (by decide) hn
  · exact good_sound (a := 14761) (b := 50262) sub' (by decide)
  · exact good_sound (a := 7208) (b := 49617) sub' (by decide)
  · exact good_sound (a := 14761) (b := 50262) sub' (by decide)
  · exact good_sound (a := 5176) (b := 49601) sub' (by decide)
  · exact good_sound (a := 5176) (b := 49601) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact node_11 deg sub'
  · exact good_sound (a := 14761) (b := 50262) sub' (by decide)
  · exact good_sound (a := 14761) (b := 50262) sub' (by decide)
  · exact good_sound (a := 5176) (b := 57793) sub' (by decide)
  · exact good_sound (a := 5176) (b := 49601) sub' (by decide)
  · exact good_sound (a := 5176) (b := 49601) sub' (by decide)

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 12 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact node_3 deg sub'
  · exact good_sound (a := 6186) (b := 51157) sub' (by decide)
  · exact good_sound (a := 6188) (b := 51153) sub' (by decide)
  · exact good_sound (a := 6184) (b := 51159) sub' (by decide)
  · exact node_8 deg sub'
  · exact good_sound (a := 6184) (b := 51159) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 77 _ sub' cert_18
  · exact sound deg 2 78 _ sub' cert_19
  · exact good_sound (a := 6698) (b := 50645) sub' (by decide)
  · exact node_9 deg sub'
  · exact good_sound (a := 6184) (b := 51159) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 55338) (b := 2005) sub' (by decide)
  · exact good_sound (a := 38954) (b := 18389) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_26 : check 3 104 (extend g_0 9 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_27 : check 3 107 (extend g_0 9 15) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 15273) (b := 50262) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 15273) (b := 50262) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 15273) (b := 50262) sub' (by decide)
  · exact sound deg 3 21 _ sub' cert_3
  · exact good_sound (a := 15273) (b := 50262) sub' (by decide)
  · exact good_sound (a := 15273) (b := 50262) sub' (by decide)
  · exact absurd rfl hne
  · exact node_2 deg sub'
  · exact good_sound (a := 15273) (b := 50262) sub' (by decide)
  · exact good_sound (a := 15273) (b := 50262) sub' (by decide)
  · exact good_sound (a := 15273) (b := 50262) sub' (by decide)
  · exact sound deg 3 104 _ sub' cert_26
  · exact sound deg 3 107 _ sub' cert_27

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30260

theorem PEqualNP.Outside.L_lib_30260 : let N : List (List ℕ) := [[1, 7], [2, 3], [3, 10], [4, 11], [5, 6], [6, 12], [0, 14], [1, 8], [2, 9], [1, 2], [3, 4], [4, 5], [6, 13], [0, 6], [0, 15], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 3 ∧ q 0 = 6 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30260.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
