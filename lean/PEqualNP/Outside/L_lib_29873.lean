import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_29873

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 9], [3, 11], [4, 12], [5, 14], [0, 6], [0, 15], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 13], [4, 5], [5, 6], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 7 ∧ q 0 = 13 ∧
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
  a.testBit 7 && b.testBit 13 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 7 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 13 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(15, [0, 0, 64, 1, 64, 16, 64, 64, 64, 28, 38, 64, 55, 60, 64, 0]), (14, [65, 66, 66, 2, 66, 0, 0, 66, 67, 68, 69, 66, 9, 12, 0, 15]), (10, [70, 71, 0, 0, 3, 72, 73, 71, 74, 71, 0, 6, 75, 76, 8, 77]), (0, [0, 0, 78, 79, 4, 80, 80, 0, 81, 82, 83, 84, 85, 80, 5, 80]), (12, [86, 87, 87, 87, 0, 88, 89, 87, 90, 91, 92, 93, 0, 0, 94, 95]), (12, [86, 87, 87, 87, 0, 88, 89, 87, 90, 91, 92, 93, 0, 0, 96, 95]), (11, [97, 98, 98, 0, 0, 99, 100, 98, 101, 102, 103, 0, 104, 105, 7, 106]), (4, [107, 108, 108, 109, 0, 0, 110, 108, 111, 112, 113, 108, 114, 115, 0, 116]), (4, [107, 108, 108, 117, 0, 0, 118, 108, 111, 112, 113, 108, 119, 120, 0, 121]), (3, [122, 123, 123, 0, 0, 124, 125, 123, 126, 127, 128, 129, 0, 130, 10, 131]), (0, [0, 0, 132, 79, 133, 134, 134, 0, 135, 82, 83, 136, 137, 134, 11, 134]), (4, [138, 139, 139, 139, 0, 0, 140, 139, 141, 142, 143, 144, 145, 146, 0, 147]), (12, [148, 149, 149, 149, 0, 150, 151, 149, 152, 153, 154, 155, 0, 0, 13, 156]), (10, [70, 71, 0, 0, 157, 72, 158, 71, 74, 71, 0, 159, 160, 161, 14, 162]), (4, [138, 163, 163, 117, 0, 0, 118, 163, 164, 165, 166, 167, 119, 168, 0, 121]), (6, [0, 169, 170, 171, 170, 172, 0, 170, 170, 173, 174, 170, 175, 172, 170, 0]), (14, [176, 177, 177, 177, 177, 0, 0, 177, 178, 179, 180, 181, 182, 17, 0, 27]), (12, [183, 184, 184, 184, 0, 150, 151, 184, 185, 186, 187, 188, 0, 0, 18, 156]), (3, [189, 190, 190, 0, 0, 191, 192, 190, 193, 194, 195, 196, 0, 19, 23, 197]), (4, [198, 199, 199, 199, 0, 0, 20, 199, 200, 201, 202, 203, 204, 168, 0, 22]), (5, [0, 205, 206, 207, 208, 0, 0, 21, 209, 210, 211, 212, 213, 214, 215, 216]), (0, [0, 0, 217, 218, 219, 220, 219, 0, 221, 222, 223, 224, 140, 220, 225, 219]), (6, [0, 226, 170, 227, 170, 228, 0, 170, 170, 229, 230, 170, 231, 228, 232, 0]), (4, [198, 199, 199, 199, 0, 0, 24, 199, 200, 201, 202, 203, 204, 168, 0, 26]), (5, [0, 205, 206, 207, 208, 0, 0, 25, 209, 210, 211, 212, 213, 214, 215, 216]), (0, [0, 0, 217, 218, 219, 220, 219, 0, 221, 222, 223, 224, 140, 220, 225, 219]), (6, [0, 226, 170, 227, 170, 228, 0, 170, 170, 229, 230, 170, 231, 228, 232, 0]), (6, [0, 169, 170, 171, 170, 172, 0, 170, 170, 173, 174, 170, 175, 172, 170, 0]), (1, [233, 0, 0, 234, 29, 235, 31, 236, 237, 0, 238, 32, 239, 240, 35, 36]), (12, [241, 30, 242, 242, 0, 243, 244, 242, 242, 245, 246, 247, 0, 0, 248, 249]), (0, [0, 0, 250, 79, 87, 87, 87, 0, 251, 82, 83, 252, 137, 87, 87, 87]), (14, [253, 254, 254, 255, 254, 0, 0, 254, 256, 257, 258, 254, 259, 260, 0, 261])]
private def br_1 : List (Nat × List Nat) := [(2, [262, 263, 0, 0, 264, 265, 266, 263, 267, 268, 269, 0, 33, 34, 270, 271]), (3, [272, 273, 274, 0, 0, 275, 276, 273, 277, 278, 279, 273, 0, 280, 281, 282]), (12, [283, 284, 285, 284, 0, 286, 287, 284, 288, 289, 290, 284, 0, 0, 291, 292]), (4, [293, 294, 294, 295, 0, 0, 296, 294, 297, 298, 299, 294, 300, 301, 0, 302]), (0, [0, 0, 303, 304, 305, 305, 305, 0, 306, 307, 308, 309, 310, 305, 305, 37]), (6, [0, 311, 312, 313, 314, 314, 0, 311, 315, 316, 317, 318, 319, 314, 314, 0]), (9, [320, 321, 0, 322, 39, 323, 48, 321, 324, 0, 0, 49, 325, 326, 52, 53]), (11, [327, 328, 328, 0, 0, 329, 330, 328, 331, 332, 333, 0, 40, 41, 334, 335]), (12, [336, 337, 337, 338, 0, 339, 340, 337, 341, 342, 343, 337, 0, 0, 344, 345]), (8, [346, 0, 0, 347, 347, 348, 347, 349, 0, 350, 347, 42, 351, 45, 347, 347]), (2, [352, 353, 0, 0, 43, 354, 355, 353, 356, 357, 358, 0, 359, 360, 361, 362]), (12, [363, 44, 338, 338, 0, 364, 340, 338, 338, 365, 343, 366, 0, 0, 344, 345]), (0, [0, 0, 367, 368, 87, 87, 87, 0, 369, 370, 371, 252, 137, 87, 87, 87]), (12, [363, 46, 338, 338, 0, 364, 340, 338, 338, 47, 343, 366, 0, 0, 344, 345]), (0, [0, 0, 367, 79, 87, 87, 87, 0, 372, 370, 83, 252, 137, 87, 87, 87]), (0, [0, 0, 367, 82, 91, 373, 91, 0, 374, 82, 82, 375, 137, 373, 91, 91]), (14, [376, 377, 377, 378, 377, 0, 0, 377, 379, 380, 381, 377, 382, 383, 0, 384]), (2, [352, 353, 0, 0, 385, 354, 386, 353, 356, 357, 387, 0, 50, 51, 388, 389]), (3, [390, 391, 392, 0, 0, 393, 394, 391, 395, 391, 396, 391, 0, 397, 398, 399]), (12, [400, 401, 402, 401, 0, 403, 404, 401, 405, 401, 406, 401, 0, 0, 407, 408]), (4, [409, 410, 410, 411, 0, 0, 412, 410, 413, 414, 415, 410, 416, 417, 0, 418]), (0, [0, 0, 419, 79, 420, 373, 420, 0, 421, 82, 83, 422, 137, 373, 420, 54]), (6, [0, 311, 311, 311, 311, 423, 0, 311, 424, 425, 426, 427, 428, 423, 311, 0]), (3, [429, 430, 430, 0, 0, 431, 56, 430, 432, 433, 434, 435, 0, 436, 57, 58]), (14, [437, 438, 438, 438, 438, 0, 0, 438, 439, 440, 441, 442, 125, 192, 0, 443]), (4, [444, 445, 445, 445, 0, 0, 446, 445, 447, 448, 449, 450, 451, 146, 0, 452]), (0, [0, 0, 453, 79, 454, 454, 454, 0, 455, 82, 83, 456, 457, 454, 454, 59]), (6, [0, 458, 458, 458, 459, 459, 0, 458, 460, 461, 462, 463, 464, 459, 459, 0]), (14, [176, 177, 177, 177, 177, 0, 0, 177, 178, 179, 180, 181, 182, 61, 0, 63]), (12, [183, 184, 184, 184, 0, 465, 151, 184, 185, 186, 187, 188, 0, 0, 62, 156]), (4, [198, 199, 199, 199, 0, 0, 466, 199, 200, 201, 202, 203, 204, 168, 0, 467]), (6, [0, 169, 170, 171, 170, 172, 0, 170, 170, 173, 174, 170, 175, 172, 170, 0])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(51668, 13867), (18583, 45160), (18582, 45160), (18838, 45160), (19094, 45160), (19606, 45160), (1667, 61560), (1666, 61560), (1699, 61528), (1731, 28696), (1922, 61560), (16796, 46691), (16796, 42595), (34434, 28696), (50898, 14381), (51414, 12329), (16542, 41057), (50898, 14637), (51414, 13865), (51414, 13353), (50898, 14377), (16542, 45153), (4493, 58994), (4238, 57457), (4525, 58962), (37070, 24625), (4494, 57457), (4750, 57457), (5262, 57457), (6286, 57457), (20622, 41073), (37006, 24689)]
private def lf_1 : List (Nat × Nat) := [(20876, 42611), (2183, 61560), (2182, 61560), (2215, 61528), (2247, 28696), (2438, 61560), (2694, 61560), (3206, 61560), (16796, 48739), (16796, 44643), (34950, 28696), (2199, 45160), (2198, 45160), (18599, 12312), (18599, 45144), (2454, 45160), (2710, 45160), (3222, 45160), (18599, 12304), (18599, 8208), (18599, 45080), (18083, 12312), (18083, 45144), (18083, 12304), (18083, 8208), (18083, 45080), (143, 28688), (142, 28688), (175, 28688), (207, 28688), (398, 28688), (654, 28688)]
private def lf_2 : List (Nat × Nat) := [(1166, 28688), (2190, 28688), (22678, 41064), (32910, 28688), (50890, 10293), (49358, 8241), (20638, 41057), (50890, 10549), (49358, 10289), (49374, 12321), (2199, 61544), (158, 61537), (32990, 28705), (414, 61537), (670, 61537), (1182, 61537), (2206, 61537), (4254, 57441), (16559, 8208), (32926, 28769), (4239, 24592), (4238, 24592), (4271, 24592), (4303, 24592), (4494, 24592), (4750, 24592), (5262, 24592), (6286, 24592), (37006, 24592), (53708, 9779), (1731, 24592), (53708, 11827)]
private def lf_3 : List (Nat × Nat) := [(49628, 13859), (49628, 9763), (34434, 24592), (2198, 61544), (2454, 61544), (2710, 61544), (3222, 61544), (20655, 10256), (20655, 8208), (51605, 13930), (18900, 13867), (51350, 12392), (49310, 8288), (51350, 13928), (51350, 13416), (49310, 12384), (16543, 41056), (16542, 41056), (16798, 41056), (17054, 41056), (17566, 41056), (18590, 41056), (20638, 41056), (4239, 57456), (4238, 57456), (4494, 57456), (4750, 57456), (5262, 57456), (6286, 57456), (143, 57456), (142, 57456), (175, 24592)]
private def lf_4 : List (Nat × Nat) := [(207, 24592), (398, 57456), (654, 57456), (1166, 57456), (2190, 57456), (32910, 24592), (159, 41056), (158, 41056), (414, 41056), (670, 41056), (1182, 41056), (2206, 41056), (4254, 41056), (2517, 30250), (22219, 10292), (2263, 28712), (20687, 8240), (22219, 10548), (2263, 30248), (2263, 29736), (20687, 10288), (223, 28704), (223, 8224), (223, 24608), (223, 40992), (22186, 43093), (35030, 28713), (20654, 41041), (32990, 8225), (22186, 43349), (35030, 30249), (35030, 29737)]
private def lf_5 : List (Nat × Nat) := [(20654, 43089), (32990, 24609), (35221, 30314), (34966, 28776), (32926, 8288), (34966, 30312), (34966, 29800), (32926, 28768), (32926, 24672), (131, 65148), (52180, 12331), (163, 65116), (130, 65148), (386, 65148), (52180, 13355), (50140, 12323), (50140, 8227), (4493, 57458), (4492, 57459), (4525, 57426), (37836, 24627), (5004, 57459), (5516, 57459), (6540, 57459), (54220, 8243), (37772, 24691), (49362, 14381), (49362, 14637), (4238, 59505), (18583, 46696), (18582, 46696), (195, 28696)]
private def lf_6 : List (Nat × Nat) := [(18838, 46696), (195, 32284), (195, 31772), (195, 28688), (195, 24592), (195, 65052), (135, 63096), (134, 63096), (50132, 14379), (167, 63064), (33732, 30779), (390, 63096), (900, 63611), (1412, 63611), (50116, 14395), (33668, 30843), (2187, 63092), (2186, 63092), (396, 59507), (2219, 63060), (33740, 26675), (2442, 63092), (908, 59507), (3210, 62068), (54228, 10283), (50124, 10291), (33676, 26739), (6283, 58996), (6282, 58996), (4492, 59507), (6315, 58964), (37836, 26675)]
private def lf_7 : List (Nat × Nat) := [(6538, 58996), (5004, 59507), (7306, 57972), (54220, 10291), (37772, 26739), (2199, 46696), (2198, 46696), (16547, 12312), (16547, 48732), (2454, 46696), (16547, 15900), (16547, 15388), (16547, 12304), (16547, 8208), (16547, 48668), (32898, 30845), (32898, 28793), (32898, 24689), (32898, 31101), (32898, 32381), (32898, 31869), (32898, 30841), (32898, 28785), (16606, 40993), (32898, 30844), (32898, 28792), (32898, 24688), (32898, 31100), (32898, 32380), (32898, 31868), (32898, 30840), (32898, 28784)]
private def lf_8 : List (Nat × Nat) := [(643, 64636), (642, 64636), (52692, 12843), (675, 64604), (898, 64636), (50652, 12835), (50652, 8739), (2183, 62584), (2182, 62584), (2215, 62552), (36292, 25139), (2438, 62584), (2694, 62584), (3460, 57971), (52676, 8755), (36228, 25203), (6279, 58488), (6278, 58488), (4492, 57971), (6311, 58456), (38348, 25139), (6534, 58488), (6790, 58488), (5516, 57971), (54732, 8755), (38284, 25203), (385, 65150), (50648, 10791), (417, 65118), (384, 65151), (51160, 10279), (54744, 10791)]
private def lf_9 : List (Nat × Nat) := [(135, 62584), (134, 62584), (167, 62552), (34244, 25139), (390, 62584), (646, 62584), (1412, 57971), (52696, 12839), (52696, 8743), (50628, 8755), (34180, 25203), (4493, 57970), (4525, 57938), (8072, 57463), (6540, 57971), (49874, 14381), (49366, 12329), (4238, 59761), (4238, 57969), (49366, 13353), (4238, 57713), (49374, 8225), (49374, 8481), (49374, 10273), (18583, 46184), (18582, 46184), (707, 28696), (18838, 46184), (19094, 46184), (707, 31772), (707, 28688), (707, 24592)]
private def lf_10 : List (Nat × Nat) := [(707, 64540), (50644, 14891), (34244, 31291), (1412, 64123), (50628, 14907), (34180, 31355), (2699, 62580), (2698, 62580), (396, 60019), (2731, 62548), (34252, 27187), (2954, 62580), (1420, 60019), (54740, 10795), (50636, 10803), (34188, 27251), (6795, 58484), (6794, 58484), (4492, 60019), (6827, 58452), (38348, 27187), (7050, 58484), (5516, 60019), (54732, 10803), (38284, 27251), (2199, 46184), (2198, 46184), (17059, 12312), (17059, 48220), (2454, 46184), (2710, 46184), (17059, 15388)]
private def lf_11 : List (Nat × Nat) := [(17059, 12304), (17059, 8208), (17059, 48156), (33410, 30845), (33410, 24689), (33410, 31101), (33410, 30841), (33410, 24688), (16862, 40993), (17118, 40993), (17630, 40993), (18654, 40993), (20702, 40993), (143, 61552), (142, 61552), (175, 61520), (398, 61552), (654, 61552), (1166, 61552), (2190, 61552), (55764, 9771), (16543, 45152), (16542, 45152), (16798, 45152), (17054, 45152), (17566, 45152), (18590, 45152), (207, 61456), (159, 45152), (158, 45152), (16559, 45136), (414, 45152)]
private def lf_12 : List (Nat × Nat) := [(670, 45152), (1182, 45152), (2206, 45152), (16559, 12304), (16559, 45072), (34442, 26741), (32910, 24689), (34442, 26997), (32910, 26737), (32910, 28785), (16606, 45089), (32910, 24688), (16862, 45089), (17118, 45089), (17630, 45089), (32910, 26736), (32910, 28784), (4271, 57424), (20655, 41040), (20655, 40976)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2, lf_3, lf_4, lf_5, lf_6, lf_7, lf_8, lf_9, lf_10, lf_11, lf_12]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 64 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 64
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
private theorem cert_0 : check 5 1 (extend g_0 15 3) = true := by
  decide +kernel

private def g_s1 : Graph := extend g_0 15 5

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 17 (extend g_s1 14 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 27 (extend g_s1 14 15) = true := by
  decide +kernel

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 16543) (b := 41056) sub' (by decide)
  · exact good_sound (a := 16542) (b := 41056) sub' (by decide)
  · exact good_sound (a := 16542) (b := 41056) sub' (by decide)
  · exact good_sound (a := 16542) (b := 41056) sub' (by decide)
  · exact good_sound (a := 16542) (b := 41056) sub' (by decide)
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 16542) (b := 41056) sub' (by decide)
  · exact good_sound (a := 16798) (b := 41056) sub' (by decide)
  · exact good_sound (a := 17054) (b := 41056) sub' (by decide)
  · exact good_sound (a := 17566) (b := 41056) sub' (by decide)
  · exact good_sound (a := 18590) (b := 41056) sub' (by decide)
  · exact good_sound (a := 20638) (b := 41056) sub' (by decide)
  · exact sound deg 6 17 _ sub' cert_1
  · exact absurd rfl hne
  · exact sound deg 2 27 _ sub' cert_2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 4 28 (extend g_0 15 9) = true := by
  decide +kernel

private def g_s2 : Graph := extend g_0 15 10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 6 39 (extend g_s2 9 4) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_5 : check 2 48 (extend g_s2 9 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_6 : check 3 49 (extend g_s2 9 11) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_7 : check 2 52 (extend g_s2 9 14) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_8 : check 3 53 (extend g_s2 9 15) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 9 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 643) (b := 64636) sub' (by decide)
  · exact good_sound (a := 642) (b := 64636) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 52692) (b := 12843) sub' (by decide)
  · exact sound deg 6 39 _ sub' cert_4
  · exact good_sound (a := 675) (b := 64604) sub' (by decide)
  · exact sound deg 2 48 _ sub' cert_5
  · exact good_sound (a := 642) (b := 64636) sub' (by decide)
  · exact good_sound (a := 898) (b := 64636) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact sound deg 3 49 _ sub' cert_6
  · exact good_sound (a := 50652) (b := 12835) sub' (by decide)
  · exact good_sound (a := 50652) (b := 8739) sub' (by decide)
  · exact sound deg 2 52 _ sub' cert_7
  · exact sound deg 3 53 _ sub' cert_8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_9 : check 4 55 (extend g_0 15 12) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_10 : check 4 60 (extend g_0 15 13) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 15 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact absurd (by decide) hn
  · exact absurd (by decide) hn
  · exact good_sound (a := 51668) (b := 13867) sub' (by decide)
  · exact sound deg 5 1 _ sub' cert_0
  · exact good_sound (a := 51668) (b := 13867) sub' (by decide)
  · exact node_1 deg sub'
  · exact good_sound (a := 51668) (b := 13867) sub' (by decide)
  · exact good_sound (a := 51668) (b := 13867) sub' (by decide)
  · exact good_sound (a := 51668) (b := 13867) sub' (by decide)
  · exact sound deg 4 28 _ sub' cert_3
  · exact node_2 deg sub'
  · exact good_sound (a := 51668) (b := 13867) sub' (by decide)
  · exact sound deg 4 55 _ sub' cert_9
  · exact sound deg 4 60 _ sub' cert_10
  · exact good_sound (a := 51668) (b := 13867) sub' (by decide)
  · exact absurd rfl hne

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_29873

theorem PEqualNP.Outside.L_lib_29873 : let N : List (List ℕ) := [[1, 7], [2, 9], [3, 11], [4, 12], [5, 14], [0, 6], [0, 15], [1, 8], [1, 2], [2, 10], [2, 3], [3, 4], [4, 13], [4, 5], [5, 6], [0, 1]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 7 ∧ q 0 = 13 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_29873.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
